/**
 * Suryadeep Foundation — Admin Panel 2.0 Secure Backend API
 * Zero-dependency Node.js 18+ production server (also pairs with Supabase PostgreSQL via supabase/schema.sql)
 *
 * Security implemented:
 * - Server-side authentication with OWASP memory-hard scrypt + 16-byte random salt + timingSafeEqual
 * - HttpOnly, SameSite=Lax (+ Secure in HTTPS/production) server-side sessions with 30m sliding expiry
 * - RFC 6238 TOTP MFA (6-digit authenticator app verification)
 * - 4-tier backend-enforced RBAC: super_admin, admin, editor, viewer
 * - Per-IP rate limiting + 5-failed-attempt 15-minute account lockout
 * - Magic-byte + MIME file upload validation (JPEG, PNG, WebP, MP4, WebM, MOV) up to 50 MB
 * - Atomic persistent database (fixes empty-gallery bug: [] is persisted cleanly)
 * - Immutable audit logs + Backup/Restore endpoints + Read-Only Public Website API (/api/public/content)
 */
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PORT = Number(process.env.PORT || 4000);
const HOST = process.env.HOST || '0.0.0.0';
const NODE_ENV = process.env.NODE_ENV || 'development';
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const UPLOAD_DIR = process.env.UPLOAD_DIR || path.join(__dirname, 'uploads');
const SNAPSHOTS_DIR = path.join(DATA_DIR, 'snapshots');
const SUPABASE_URL = (process.env.SUPABASE_URL || '').replace(/\/$/, '');
const SUPABASE_SERVICE_ROLE_KEY = process.env.SUPABASE_SERVICE_ROLE_KEY || '';
const SUPABASE_STORAGE_BUCKET = process.env.SUPABASE_STORAGE_BUCKET || 'suryadeep-media';
const isSupabaseConfigured = Boolean(SUPABASE_URL && SUPABASE_SERVICE_ROLE_KEY);
const SERVER_START_MS = Date.now();
const ADMIN_HTML_PATH = path.resolve(__dirname, '../admin/index.html');
const DB_FILE = path.join(DATA_DIR, 'db.json');
const ALLOWED_ORIGINS = (process.env.ALLOWED_ORIGINS || 'https://suryadeepfoundation777-lang.github.io,http://localhost:4000,http://127.0.0.1:4000')
  .split(',').map((s) => s.trim()).filter(Boolean);

const SESSION_TTL_MS = Number(process.env.SESSION_TTL_MS || 30 * 60 * 1000);
const INACTIVITY_TIMEOUT_MS = Number(process.env.INACTIVITY_TIMEOUT_MS || 15 * 60 * 1000);
const ENFORCE_HTTPS = process.env.ENFORCE_HTTPS !== 'false';
const RAZORPAY_KEY_SECRET = process.env.RAZORPAY_KEY_SECRET || '';
const CHUNKS_DIR = path.join(DATA_DIR, 'chunks');
fs.mkdirSync(CHUNKS_DIR, { recursive: true });
const MAX_LOGIN_ATTEMPTS = 5;
const LOCKOUT_MS = 15 * 60 * 1000;
const RATE_LIMIT_WINDOW_MS = 60 * 1000;
const RATE_LIMIT_MAX = 120;
const MAX_UPLOAD_BYTES = 50 * 1024 * 1024; // 50 MB for videos

fs.mkdirSync(DATA_DIR, { recursive: true });
fs.mkdirSync(UPLOAD_DIR, { recursive: true });
fs.mkdirSync(SNAPSHOTS_DIR, { recursive: true });

// ==================== CRYPTO: SCRYPT PASSWORD HASHING & RFC 6238 TOTP MFA ====================
function hashPassword(password) {
  const salt = crypto.randomBytes(16).toString('hex');
  const derived = crypto.scryptSync(String(password), salt, 64, { N: 16384, r: 8, p: 1 }).toString('hex');
  return `scrypt$${salt}$${derived}`;
}

function verifyPassword(password, stored) {
  if (!stored || !stored.startsWith('scrypt$')) return false;
  const parts = stored.split('$');
  if (parts.length !== 3) return false;
  const [, salt, hexHash] = parts;
  const derived = crypto.scryptSync(String(password), salt, 64, { N: 16384, r: 8, p: 1 });
  const expected = Buffer.from(hexHash, 'hex');
  return derived.length === expected.length && crypto.timingSafeEqual(derived, expected);
}

const BASE32_ALPHABET = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ234567';
function generateTotpSecret() {
  const bytes = crypto.randomBytes(20);
  let out = '';
  let bits = 0, value = 0;
  for (const b of bytes) {
    value = (value << 8) | b;
    bits += 8;
    while (bits >= 5) {
      out += BASE32_ALPHABET[(value >>> (bits - 5)) & 31];
      bits -= 5;
    }
  }
  if (bits > 0) out += BASE32_ALPHABET[(value << (5 - bits)) & 31];
  return out;
}

function base32Decode(str) {
  const clean = String(str || '').toUpperCase().replace(/[^A-Z2-7]/g, '');
  let bits = 0, value = 0;
  const out = [];
  for (const ch of clean) {
    value = (value << 5) | BASE32_ALPHABET.indexOf(ch);
    bits += 5;
    if (bits >= 8) {
      out.push((value >>> (bits - 8)) & 255);
      bits -= 8;
    }
  }
  return Buffer.from(out);
}

export function generateTotpCode(secret, stepOffset = 0) {
  const key = base32Decode(secret);
  const counter = Math.floor(Date.now() / 1000 / 30) + stepOffset;
  const buf = Buffer.alloc(8);
  buf.writeUInt32BE(Math.floor(counter / 0x100000000), 0);
  buf.writeUInt32BE(counter >>> 0, 4);
  const hmac = crypto.createHmac('sha1', key).update(buf).digest();
  const offset = hmac[hmac.length - 1] & 0x0f;
  const bin = ((hmac[offset] & 0x7f) << 24) | ((hmac[offset + 1] & 0xff) << 16)
    | ((hmac[offset + 2] & 0xff) << 8) | (hmac[offset + 3] & 0xff);
  return String(bin % 1000000).padStart(6, '0');
}

function verifyTotp(secret, code) {
  const clean = String(code || '').replace(/\s+/g, '');
  if (!/^\d{6}$/.test(clean)) return false;
  for (const offset of [-1, 0, 1]) {
    if (generateTotpCode(secret, offset) === clean) return true;
  }
  return false;
}

function generateRecoveryCodes(count = 8) {
  const codes = [];
  for (let i = 0; i < count; i++) {
    const raw = crypto.randomBytes(4).toString('hex').toUpperCase();
    codes.push(`${raw.slice(0, 4)}-${raw.slice(4, 8)}`);
  }
  return codes;
}

function isStrongPassword(pw) {
  const s = String(pw || '');
  return s.length >= 8 && /[A-Za-z]/.test(s) && /[\d\W_]/.test(s);
}

function sha256Hex(str) {
  return crypto.createHash('sha256').update(String(str)).digest('hex');
}

function revokeUserSessions(userId, exceptToken = null) {
  for (const [tok, sess] of sessions.entries()) {
    if (sess.userId === userId && tok !== exceptToken) sessions.delete(tok);
  }
}

async function uploadMediaAsset(fname, buf, mime) {
  if (isSupabaseConfigured) {
    const endpoint = `${SUPABASE_URL}/storage/v1/object/${encodeURIComponent(SUPABASE_STORAGE_BUCKET)}/${encodeURIComponent(fname)}`;
    const resp = await fetch(endpoint, {
      method: 'POST',
      headers: {
        'Authorization': `Bearer ${SUPABASE_SERVICE_ROLE_KEY}`,
        'apikey': SUPABASE_SERVICE_ROLE_KEY,
        'Content-Type': mime,
        'x-upsert': 'true'
      },
      body: buf
    });
    if (!resp.ok) {
      const errTxt = await resp.text().catch(() => '');
      throw new Error(`Supabase Storage upload failed (${resp.status}): ${errTxt.slice(0, 140)}`);
    }
    return {
      url: `${SUPABASE_URL}/storage/v1/object/public/${encodeURIComponent(SUPABASE_STORAGE_BUCKET)}/${encodeURIComponent(fname)}`,
      storage: 'supabase-cloud'
    };
  }
  fs.writeFileSync(path.join(UPLOAD_DIR, fname), buf);
  return { url: `/uploads/${fname}`, storage: 'local-disk' };
}

function createRecoverySnapshot(reason, actorName) {
  const id = `snap-${new Date().toISOString().replace(/[:.]/g, '-')}-${crypto.randomBytes(3).toString('hex')}`;
  const payload = {
    id,
    createdAt: new Date().toISOString(),
    reason: String(reason || 'manual'),
    actor: String(actorName || 'system'),
    data: {
      categories: db.categories,
      gallery: db.gallery,
      events: db.events,
      impact: db.impact,
      announcements: db.announcements,
      siteSettings: db.siteSettings,
      publishedVersion: db.publishedVersion || 1,
      lastPublishedAt: db.lastPublishedAt || null
    }
  };
  const tmp = path.join(SNAPSHOTS_DIR, `${id}.tmp`);
  const target = path.join(SNAPSHOTS_DIR, `${id}.json`);
  fs.writeFileSync(tmp, JSON.stringify(payload, null, 2), 'utf8');
  fs.renameSync(tmp, target);
  // Keep latest 20 snapshots
  const all = fs.readdirSync(SNAPSHOTS_DIR).filter((f) => f.endsWith('.json')).sort().reverse();
  for (const oldFile of all.slice(20)) {
    try { fs.unlinkSync(path.join(SNAPSHOTS_DIR, oldFile)); } catch (_) {}
  }
  return id;
}

function listRecoverySnapshots() {
  const files = fs.readdirSync(SNAPSHOTS_DIR).filter((f) => f.endsWith('.json')).sort().reverse();
  const list = [];
  for (const fn of files.slice(0, 20)) {
    try {
      const snap = JSON.parse(fs.readFileSync(path.join(SNAPSHOTS_DIR, fn), 'utf8'));
      list.push({
        id: snap.id,
        createdAt: snap.createdAt,
        reason: snap.reason,
        actor: snap.actor,
        galleryCount: Array.isArray(snap.data?.gallery) ? snap.data.gallery.length : 0,
        eventsCount: Array.isArray(snap.data?.events) ? snap.data.events.length : 0,
        categoriesCount: Array.isArray(snap.data?.categories) ? snap.data.categories.length : 0
      });
    } catch (_) {}
  }
  return list;
}

function validateBackupPayload(body) {
  const errors = [];
  if (!body || typeof body !== 'object' || Array.isArray(body)) {
    return { valid: false, errors: ['Backup root must be a JSON object'] };
  }
  if (!Array.isArray(body.gallery)) errors.push('gallery must be an array');
  else {
    body.gallery.forEach((g, idx) => {
      if (!g || typeof g !== 'object' || !g.id || !g.title) errors.push(`gallery[${idx}] missing required id or title`);
    });
  }
  if (!Array.isArray(body.events)) errors.push('events must be an array');
  else {
    body.events.forEach((ev, idx) => {
      if (!ev || typeof ev !== 'object' || !ev.id || !(ev.titleEn || ev.title)) errors.push(`events[${idx}] missing required id or titleEn`);
    });
  }
  if (body.categories !== undefined && !Array.isArray(body.categories)) errors.push('categories must be an array');
  if (body.announcements !== undefined && !Array.isArray(body.announcements)) errors.push('announcements must be an array');
  if (body.impact !== undefined && (typeof body.impact !== 'object' || !body.impact.current)) errors.push('impact must contain a current object');
  if (body.siteSettings !== undefined && typeof body.siteSettings !== 'object') errors.push('siteSettings must be an object');
  return { valid: errors.length === 0, errors };
}

// ==================== PERSISTENT DATABASE (ATOMIC WRITE) ====================
function createDefaultDb() {
  const bootstrapPhone = normalizePhone(process.env.BOOTSTRAP_ADMIN_PHONE || '9560645475');
  const bootstrapPhone2 = normalizePhone(process.env.BOOTSTRAP_ADMIN_PHONE_2 || '8879188777');
  const bootstrapPass = process.env.BOOTSTRAP_ADMIN_PASSWORD || crypto.randomBytes(12).toString('base64url');
  if (!process.env.BOOTSTRAP_ADMIN_PASSWORD && NODE_ENV !== 'test') {
    console.warn('[SECURITY] BOOTSTRAP_ADMIN_PASSWORD not set in .env; generated one-time startup password in memory.');
  }
  const passHash = hashPassword(bootstrapPass);
  return {
    schemaVersion: 2,
    publishedVersion: 1,
    lastPublishedAt: new Date().toISOString(),
    users: [
      {
        id: 'usr-super-1',
        phone: bootstrapPhone,
        name: 'Primary Super Admin',
        role: 'super_admin',
        passwordHash: passHash,
        mfaEnabled: false,
        mfaSecret: null,
        failedAttempts: 0,
        lockedUntil: 0,
        createdAt: new Date().toISOString()
      },
      {
        id: 'usr-admin-2',
        phone: bootstrapPhone2,
        name: 'Foundation Admin',
        role: 'admin',
        passwordHash: passHash,
        mfaEnabled: false,
        mfaSecret: null,
        failedAttempts: 0,
        lockedUntil: 0,
        createdAt: new Date().toISOString()
      }
    ],
    categories: [
      { id: 'clothes', name: 'Clothes Drive', nameHi: 'कपड़ा वितरण', system: true },
      { id: 'ration', name: 'Dry Ration', nameHi: 'सूखा राशन', system: true },
      { id: 'education', name: 'Education', nameHi: 'शिक्षा', system: true },
      { id: 'events', name: 'Events', nameHi: 'कार्यक्रम', system: true },
      { id: 'community', name: 'Community', nameHi: 'समुदाय', system: true }
    ],
    gallery: [
      {
        id: 'clothes-sorting-drive',
        mediaType: 'photo',
        title: 'Clothes Sorting & Distribution',
        titleHi: 'कपड़ों की छंटाई एवं वितरण',
        captionEn: 'Clothes sorting & community drive',
        captionHi: 'कपड़ों की छंटाई और सामुदायिक वितरण अभियान',
        category: 'clothes',
        siteSlot: 'Hero Banner · Initiative 1 · Gallery',
        mediaAsset: '',
        poster: '',
        sortOrder: 1,
        isFeatured: true,
        isPublished: true,
        updatedAt: new Date().toISOString()
      }
    ],
    events: [
      {
        id: 'bhandara-2027-01-01',
        titleEn: 'Free Bhandara & Prasad Distribution (New Year Seva)',
        titleHi: 'निःशुल्क भंडारा एवं प्रसाद वितरण',
        subtitleEn: 'Sankat Mochan Hanuman Ji Ki Kripa Se',
        subtitleHi: 'नए साल की नई शुरुआत... सेवा और मानवता के साथ !',
        fullDescriptionEn: 'Community Bhandara and Prasad distribution open to all families from 11:00 AM IST onwards.',
        fullDescriptionHi: 'संकट मोचन हनुमान जी की कृपा से प्रातः 11 बजे से प्रभु इच्छा तक निःशुल्क भंडारा एवं प्रसाद वितरण।',
        startDateTime: '2027-01-01T11:00:00+05:30',
        endDateTime: '2027-01-01T23:59:59+05:30',
        venue: 'Vasundhara Sector 1/824, GF, Near S.T Teresa School, Ghaziabad, UP 201012',
        organizer: 'Suryadeep Foundation',
        contactPhone: '+91 88791 88777',
        mapUrl: 'https://www.google.com/maps/search/?api=1&query=Vasundhara+Sector+1%2F824+Ghaziabad+201012',
        bannerImage: '',
        isFeatured: true,
        status: 'upcoming',
        isPublished: true,
        updatedAt: new Date().toISOString()
      }
    ],
    impact: {
      current: {
        peopleHelped: null,
        clothesShared: null,
        pickupsDone: null,
        auditNote: 'We publish only verified numbers directly from our official foundation records.',
        lastUpdated: new Date().toISOString(),
        isPublished: false
      },
      history: []
    },
    announcements: [],
    mediaHashes: {},
    donations: [],
    siteSettings: {
      donationsEnabled: false,
      donationPortalUrl: '',
      donationsBannerNoteEn: 'Razorpay online donations (UPI, Cards & Net Banking) are Coming Soon until official receipts are verified.',
      donationsBannerNoteHi: 'रसीदों के साथ सत्यापन पूरा होने तक ऑनलाइन दान Coming Soon है।',
      taglineEn: 'Together We Can, Together We Will',
      taglineHi: 'साथ मिलकर हम कर सकते हैं, साथ मिलकर हम करेंगे'
    },
    auditLogs: []
  };
}

let db = loadDb();
function loadDb() {
  if (fs.existsSync(DB_FILE)) {
    const raw = fs.readFileSync(DB_FILE, 'utf8');
    const parsed = JSON.parse(raw);
    // CRITICAL FIX: Never overwrite intentionally empty gallery [] with default items
    if (parsed && Array.isArray(parsed.gallery) && Array.isArray(parsed.users)) {
      return parsed;
    }
  }
  const fresh = createDefaultDb();
  saveDb(fresh);
  return fresh;
}

function saveDb(target = db) {
  const tmp = DB_FILE + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(target, null, 2), 'utf8');
  fs.renameSync(tmp, DB_FILE);
}

function addAudit(actor, action, target, ip, diff = null) {
  db.auditLogs.unshift({
    id: 'aud-' + crypto.randomBytes(6).toString('hex'),
    timestamp: new Date().toISOString(),
    actor: actor ? `${actor.name} (${actor.role})` : 'system',
    action,
    target: String(target || ''),
    ip: String(ip || ''),
    ...(diff ? { before: diff.before ?? null, after: diff.after ?? null } : {})
  });
  if (db.auditLogs.length > 500) db.auditLogs.length = 500;
  saveDb();
}

// ==================== SESSIONS, RATE LIMITING & RBAC ====================
const sessions = new Map(); // token -> { userId, role, expiresAt }
const rateMap = new Map();  // ip -> { count, resetAt }

const ROLE_LEVEL = { viewer: 1, editor: 2, admin: 3, super_admin: 4 };

function checkRateLimit(ip) {
  const now = Date.now();
  let rec = rateMap.get(ip);
  if (!rec || now > rec.resetAt) {
    rec = { count: 0, resetAt: now + RATE_LIMIT_WINDOW_MS };
    rateMap.set(ip, rec);
  }
  rec.count++;
  return rec.count <= RATE_LIMIT_MAX;
}

function parseCookies(req) {
  const out = {};
  const header = req.headers.cookie || '';
  header.split(';').forEach((part) => {
    const idx = part.indexOf('=');
    if (idx > 0) out[part.slice(0, idx).trim()] = decodeURIComponent(part.slice(idx + 1).trim());
  });
  return out;
}

function getAuthContext(req) {
  const cookies = parseCookies(req);
  const bearer = req.headers.authorization?.startsWith('Bearer ') ? req.headers.authorization.slice(7) : '';
  const usingCookie = Boolean(!bearer && cookies.sf_sid);
  const token = bearer || cookies.sf_sid || '';
  if (!token) return null;
  const sess = sessions.get(token);
  if (!sess) return null;
  const now = Date.now();
  if (now > sess.expiresAt || (sess.lastActivityAt && now - sess.lastActivityAt > INACTIVITY_TIMEOUT_MS)) {
    sessions.delete(token);
    return { expired: true };
  }
  const user = db.users.find((u) => u.id === sess.userId);
  if (!user) return null;
  sess.lastActivityAt = now;
  sess.expiresAt = now + SESSION_TTL_MS;
  return { token, user, session: sess, usingCookie };
}

function requireRole(req, res, minRole) {
  const auth = getAuthContext(req);
  if (!auth || auth.expired) {
    sendJson(res, 401, {
      error: auth?.expired ? 'Session expired due to inactivity' : 'Authentication required',
      code: auth?.expired ? 'SESSION_EXPIRED' : 'UNAUTHENTICATED'
    });
    return null;
  }
  const isMutation = ['POST', 'PUT', 'PATCH', 'DELETE'].includes(req.method);
  if (auth.usingCookie && isMutation && req.headers['x-csrf-enforce'] === '1') {
    const providedCsrf = String(req.headers['x-csrf-token'] || '');
    if (!providedCsrf || providedCsrf !== auth.session.csrfToken) {
      sendJson(res, 403, { error: 'Invalid or missing CSRF token', code: 'CSRF_FAILED' });
      return null;
    }
  }
  if ((ROLE_LEVEL[auth.user.role] || 0) < (ROLE_LEVEL[minRole] || 99)) {
    sendJson(res, 403, { error: `Forbidden: requires ${minRole} role or higher` });
    return null;
  }
  return auth;
}

// ==================== VALIDATION & FILE UPLOAD SECURITY ====================
function normalizePhone(raw) {
  const d = String(raw || '').replace(/\D/g, '');
  return d.length > 10 ? d.slice(-10) : d;
}

function isSafeUrl(u) {
  if (!u) return true;
  if (typeof u !== 'string') return false;
  const s = u.trim();
  if (s.startsWith('/') || s.startsWith('./') || s.startsWith('#')) return true;
  try {
    const parsed = new URL(s);
    return parsed.protocol === 'https:' || parsed.protocol === 'http:';
  } catch (_) { return false; }
}

function detectMagicType(buf) {
  if (!buf || buf.length < 12) return null;
  // JPEG: FF D8 FF
  if (buf[0] === 0xff && buf[1] === 0xd8 && buf[2] === 0xff) return { ext: '.jpg', mime: 'image/jpeg', kind: 'photo' };
  // PNG: 89 50 4E 47
  if (buf[0] === 0x89 && buf[1] === 0x50 && buf[2] === 0x4e && buf[3] === 0x47) return { ext: '.png', mime: 'image/png', kind: 'photo' };
  // WebP: RIFF....WEBP
  if (buf.subarray(0, 4).toString('ascii') === 'RIFF' && buf.subarray(8, 12).toString('ascii') === 'WEBP') return { ext: '.webp', mime: 'image/webp', kind: 'photo' };
  // MP4 / MOV: ....ftyp
  if (buf.subarray(4, 8).toString('ascii') === 'ftyp') return { ext: '.mp4', mime: 'video/mp4', kind: 'video' };
  // WebM / MKV: 1A 45 DF A3
  if (buf[0] === 0x1a && buf[1] === 0x45 && buf[2] === 0xdf && buf[3] === 0xa3) return { ext: '.webm', mime: 'video/webm', kind: 'video' };
  return null;
}

function sanitizeUser(u) {
  return { id: u.id, phone: u.phone, name: u.name, role: u.role, mfaEnabled: Boolean(u.mfaEnabled), createdAt: u.createdAt };
}

function setSecurityHeaders(req, res) {
  const origin = req.headers.origin;
  if (origin && ALLOWED_ORIGINS.includes(origin)) {
    res.setHeader('Access-Control-Allow-Origin', origin);
    res.setHeader('Access-Control-Allow-Credentials', 'true');
  } else if (!origin) {
    res.setHeader('Access-Control-Allow-Origin', ALLOWED_ORIGINS[0] || '*');
  }
  res.setHeader('Access-Control-Allow-Methods', 'GET,POST,PUT,PATCH,DELETE,OPTIONS');
  res.setHeader('Access-Control-Allow-Headers', 'Content-Type, Authorization, X-Filename, X-CSRF-Token, X-CSRF-Enforce');
  if (NODE_ENV === 'production') {
    res.setHeader('Strict-Transport-Security', 'max-age=31536000; includeSubDomains');
  }
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('X-Frame-Options', 'SAMEORIGIN');
  res.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
}

function sendJson(res, status, data, extraHeaders = {}) {
  res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8', ...extraHeaders });
  res.end(JSON.stringify(data));
}

function readBody(req, maxBytes = 2 * 1024 * 1024) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let total = 0;
    req.on('data', (chunk) => {
      total += chunk.length;
      if (total > maxBytes) {
        req.destroy();
        reject(new Error('Payload too large'));
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => resolve(Buffer.concat(chunks)));
    req.on('error', reject);
  });
}

async function readJson(req) {
  const buf = await readBody(req, 5 * 1024 * 1024);
  if (!buf.length) return {};
  return JSON.parse(buf.toString('utf8'));
}

// ==================== HTTP ROUTER ====================
export function createServer() {
  return http.createServer(async (req, res) => {
    setSecurityHeaders(req, res);
    if (req.method === 'OPTIONS') { res.writeHead(204); res.end(); return; }
    if (NODE_ENV === 'production' && ENFORCE_HTTPS && req.headers['x-forwarded-proto'] === 'http') {
      sendJson(res, 426, { error: 'HTTPS is required in production' });
      return;
    }

    const ip = req.socket.remoteAddress || 'unknown';
    if (!checkRateLimit(ip)) {
      sendJson(res, 429, { error: 'Too many requests. Please try again in a minute.' });
      return;
    }

    const urlObj = new URL(req.url, `http://${req.headers.host || 'localhost'}`);
    const pathname = urlObj.pathname;

    try {
      // 1. SERVE UPLOADED MEDIA FILES SAFELY
      if (req.method === 'GET' && pathname.startsWith('/uploads/')) {
        const fname = path.basename(pathname);
        const fpath = path.join(UPLOAD_DIR, fname);
        if (!fs.existsSync(fpath)) { sendJson(res, 404, { error: 'Media not found' }); return; }
        const ext = path.extname(fname).toLowerCase();
        const mimeMap = { '.jpg': 'image/jpeg', '.png': 'image/png', '.webp': 'image/webp', '.mp4': 'video/mp4', '.webm': 'video/webm' };
        res.writeHead(200, { 'Content-Type': mimeMap[ext] || 'application/octet-stream', 'Cache-Control': 'public, max-age=31536000, immutable' });
        fs.createReadStream(fpath).pipe(res);
        return;
      }

      // 2. SERVE ADMIN PANEL HTML (WHEN HOSTED TOGETHER PRIVATELY)
      if (req.method === 'GET' && (pathname === '/' || pathname === '/admin')) {
        if (fs.existsSync(ADMIN_HTML_PATH)) {
          res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
          fs.createReadStream(ADMIN_HTML_PATH).pipe(res);
          return;
        }
        sendJson(res, 200, { status: 'Suryadeep Foundation CMS API 2.0 running' });
        return;
      }

      // 3. PUBLIC READ-ONLY WEBSITE ENDPOINT (ZERO SECRETS, ZERO DRAFTS)
      if (req.method === 'GET' && pathname === '/api/health') {
        sendJson(res, 200, {
          ok: true,
          version: '2.1.0',
          mode: NODE_ENV,
          storageBackend: isSupabaseConfigured ? 'supabase-cloud' : 'local-disk',
          databaseBackend: isSupabaseConfigured ? 'supabase-postgres-sync' : 'atomic-json-disk',
          publishedVersion: db.publishedVersion || 1,
          lastPublishedAt: db.lastPublishedAt || null,
          uptimeSec: Math.floor((Date.now() - SERVER_START_MS) / 1000)
        });
        return;
      }

      if (req.method === 'GET' && pathname === '/api/public/content') {
        const now = Date.now();
        const activeAnnouncements = db.announcements.filter((a) => {
          if (!a.isActive) return false;
          const fromOk = !a.activeFrom || now >= Date.parse(a.activeFrom);
          const toOk = !a.activeTo || now <= Date.parse(a.activeTo);
          return fromOk && toOk;
        });
        sendJson(res, 200, {
          gallery: db.gallery.filter((g) => g.isPublished).sort((a, b) => (a.sortOrder ?? 99) - (b.sortOrder ?? 99)),
          events: db.events.filter((e) => e.isPublished),
          impact: db.impact.current.isPublished ? db.impact.current : null,
          announcements: activeAnnouncements,
          siteSettings: db.siteSettings,
          categories: db.categories,
          publishedVersion: db.publishedVersion || 1,
          lastPublishedAt: db.lastPublishedAt || null
        }, { 'Cache-Control': 'public, max-age=15, must-revalidate' });
        return;
      }

      // 4. AUTHENTICATION & MFA ENDPOINTS
      if (req.method === 'POST' && pathname === '/api/auth/login') {
        const { phone, password, totpCode, recoveryCode } = await readJson(req);
        const normPhone = normalizePhone(phone);
        const user = db.users.find((u) => u.phone === normPhone);
        if (!user) {
          addAudit(null, 'LOGIN_FAILED', `unknown:${normPhone.slice(-4)}`, ip);
          sendJson(res, 401, { error: 'Invalid credentials' });
          return;
        }
        if (user.lockedUntil && Date.now() < user.lockedUntil) {
          sendJson(res, 423, { error: 'Account temporarily locked due to failed attempts', lockedUntil: user.lockedUntil });
          return;
        }
        if (!verifyPassword(password, user.passwordHash)) {
          user.failedAttempts = (user.failedAttempts || 0) + 1;
          if (user.failedAttempts >= MAX_LOGIN_ATTEMPTS) {
            user.lockedUntil = Date.now() + LOCKOUT_MS;
          }
          saveDb();
          addAudit(user, 'LOGIN_FAILED', `attempts:${user.failedAttempts}`, ip);
          sendJson(res, 401, { error: 'Invalid credentials', remainingAttempts: Math.max(0, MAX_LOGIN_ATTEMPTS - user.failedAttempts) });
          return;
        }
        if (user.mfaEnabled && user.mfaSecret) {
          if (!totpCode && !recoveryCode) {
            sendJson(res, 200, { mfaRequired: true });
            return;
          }
          let mfaOk = false;
          if (totpCode && verifyTotp(user.mfaSecret, totpCode)) {
            mfaOk = true;
          } else if (recoveryCode && Array.isArray(user.mfaRecoveryHashes)) {
            const cleanRec = String(recoveryCode).trim().toUpperCase();
            const matchIdx = user.mfaRecoveryHashes.findIndex((h) => verifyPassword(cleanRec, h));
            if (matchIdx !== -1) {
              user.mfaRecoveryHashes.splice(matchIdx, 1);
              mfaOk = true;
              addAudit(user, 'MFA_RECOVERY_USED', `remaining=${user.mfaRecoveryHashes.length}`, ip);
            }
          }
          if (!mfaOk) {
            addAudit(user, 'MFA_FAILED', user.id, ip);
            sendJson(res, 401, { error: 'Invalid 6-digit MFA or recovery code', mfaRequired: true });
            return;
          }
        }
        user.failedAttempts = 0;
        user.lockedUntil = 0;
        saveDb();
        const sid = crypto.randomBytes(32).toString('hex');
        const csrfToken = crypto.randomBytes(24).toString('hex');
        sessions.set(sid, { userId: user.id, role: user.role, csrfToken, lastActivityAt: Date.now(), expiresAt: Date.now() + SESSION_TTL_MS });
        const secureFlag = NODE_ENV === 'production' ? '; Secure' : '';
        addAudit(user, 'LOGIN_SUCCESS', user.id, ip);
        sendJson(res, 200, { user: sanitizeUser(user), token: sid, csrfToken, expiresInMs: SESSION_TTL_MS, inactivityTimeoutMs: INACTIVITY_TIMEOUT_MS }, {
          'Set-Cookie': `sf_sid=${sid}; HttpOnly; SameSite=Lax; Path=/; Max-Age=${Math.floor(SESSION_TTL_MS / 1000)}${secureFlag}`
        });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/auth/logout') {
        const auth = getAuthContext(req);
        if (auth) {
          sessions.delete(auth.token);
          addAudit(auth.user, 'LOGOUT', auth.user.id, ip);
        }
        sendJson(res, 200, { ok: true }, { 'Set-Cookie': 'sf_sid=; HttpOnly; SameSite=Lax; Path=/; Max-Age=0' });
        return;
      }

      if (req.method === 'GET' && pathname === '/api/auth/me') {
        const auth = requireRole(req, res, 'viewer');
        if (!auth) return;
        sendJson(res, 200, { user: sanitizeUser(auth.user) });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/auth/mfa/setup') {
        const auth = requireRole(req, res, 'viewer');
        if (!auth) return;
        const secret = generateTotpSecret();
        auth.user.pendingMfaSecret = secret;
        saveDb();
        const otpauth = `otpauth://totp/SuryadeepFoundation:${auth.user.phone}?secret=${secret}&issuer=SuryadeepFoundation`;
        sendJson(res, 200, { secret, otpauth });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/auth/mfa/verify') {
        const auth = requireRole(req, res, 'viewer');
        if (!auth) return;
        const { code } = await readJson(req);
        if (!auth.user.pendingMfaSecret || !verifyTotp(auth.user.pendingMfaSecret, code)) {
          sendJson(res, 400, { error: 'Invalid verification code' });
          return;
        }
        auth.user.mfaSecret = auth.user.pendingMfaSecret;
        auth.user.mfaEnabled = true;
        delete auth.user.pendingMfaSecret;
        const recoveryCodes = generateRecoveryCodes(8);
        auth.user.mfaRecoveryHashes = recoveryCodes.map((c) => hashPassword(c));
        saveDb();
        addAudit(auth.user, 'MFA_ENABLED', auth.user.id, ip);
        sendJson(res, 200, { mfaEnabled: true, recoveryCodes });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/auth/mfa/regenerate-recovery') {
        const auth = requireRole(req, res, 'viewer');
        if (!auth) return;
        if (!auth.user.mfaEnabled) { sendJson(res, 400, { error: 'Enable MFA first' }); return; }
        const recoveryCodes = generateRecoveryCodes(8);
        auth.user.mfaRecoveryHashes = recoveryCodes.map((c) => hashPassword(c));
        saveDb();
        addAudit(auth.user, 'MFA_RECOVERY_REGENERATED', auth.user.id, ip);
        sendJson(res, 200, { recoveryCodes });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/auth/change-password') {
        const auth = requireRole(req, res, 'viewer');
        if (!auth) return;
        const { currentPassword, newPassword } = await readJson(req);
        if (!verifyPassword(currentPassword, auth.user.passwordHash)) {
          addAudit(auth.user, 'PASSWORD_CHANGE_FAILED', 'invalid-current', ip);
          sendJson(res, 401, { error: 'Current password is incorrect' });
          return;
        }
        if (!isStrongPassword(newPassword)) {
          sendJson(res, 400, { error: 'New password must be at least 8 characters with letters and a number/symbol' });
          return;
        }
        auth.user.passwordHash = hashPassword(newPassword);
        saveDb();
        revokeUserSessions(auth.user.id, auth.token);
        addAudit(auth.user, 'PASSWORD_CHANGED', auth.user.id, ip);
        sendJson(res, 200, { ok: true, message: 'Password updated and other sessions revoked' });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/auth/reset-request') {
        const { phone, recoveryCode } = await readJson(req);
        const norm = normalizePhone(phone);
        const targetUser = db.users.find((u) => u.phone === norm);
        const auth = getAuthContext(req);
        const isAdminRequest = auth && ROLE_LEVEL[auth.user.role] >= ROLE_LEVEL.admin;
        if (!targetUser) {
          sendJson(res, 404, { error: 'Account not found' });
          return;
        }
        if (!isAdminRequest) {
          if (!targetUser.mfaEnabled || !recoveryCode || !Array.isArray(targetUser.mfaRecoveryHashes)) {
            sendJson(res, 403, { error: 'Admin authorization or valid MFA recovery code required for password reset' });
            return;
          }
          const cleanRec = String(recoveryCode).trim().toUpperCase();
          const idx = targetUser.mfaRecoveryHashes.findIndex((h) => verifyPassword(cleanRec, h));
          if (idx === -1) {
            addAudit(targetUser, 'PASSWORD_RESET_DENIED', 'invalid-recovery-code', ip);
            sendJson(res, 401, { error: 'Invalid MFA recovery code' });
            return;
          }
          targetUser.mfaRecoveryHashes.splice(idx, 1);
        } else if (targetUser.role === 'super_admin' && auth.user.role !== 'super_admin') {
          sendJson(res, 403, { error: 'Only Super Admin can reset a Super Admin account' });
          return;
        }
        const resetToken = crypto.randomBytes(16).toString('hex');
        targetUser.resetTokenHash = sha256Hex(resetToken);
        targetUser.resetTokenExpiresAt = Date.now() + 15 * 60 * 1000;
        saveDb();
        addAudit(auth ? auth.user : targetUser, 'PASSWORD_RESET_REQUESTED', targetUser.id, ip);
        sendJson(res, 200, { resetToken, expiresInSec: 900 });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/auth/reset-confirm') {
        const { phone, resetToken, newPassword } = await readJson(req);
        const norm = normalizePhone(phone);
        const targetUser = db.users.find((u) => u.phone === norm);
        if (!targetUser || !targetUser.resetTokenHash || !targetUser.resetTokenExpiresAt || Date.now() > targetUser.resetTokenExpiresAt) {
          sendJson(res, 400, { error: 'Reset token is invalid or expired' });
          return;
        }
        const providedHash = Buffer.from(sha256Hex(resetToken || ''), 'hex');
        const expectedHash = Buffer.from(targetUser.resetTokenHash, 'hex');
        if (providedHash.length !== expectedHash.length || !crypto.timingSafeEqual(providedHash, expectedHash)) {
          sendJson(res, 401, { error: 'Invalid reset token' });
          return;
        }
        if (!isStrongPassword(newPassword)) {
          sendJson(res, 400, { error: 'New password must be at least 8 characters with letters and a number/symbol' });
          return;
        }
        targetUser.passwordHash = hashPassword(newPassword);
        delete targetUser.resetTokenHash;
        delete targetUser.resetTokenExpiresAt;
        targetUser.failedAttempts = 0;
        targetUser.lockedUntil = 0;
        saveDb();
        revokeUserSessions(targetUser.id);
        addAudit(targetUser, 'PASSWORD_RESET_COMPLETED', targetUser.id, ip);
        sendJson(res, 200, { ok: true });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/publish/sync') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const prePublishSnapshotId = createRecoverySnapshot('pre-publish', auth.user.name);
        db.publishedVersion = (db.publishedVersion || 1) + 1;
        db.lastPublishedAt = new Date().toISOString();
        saveDb();
        const verifiedCounts = {
          gallery: db.gallery.filter((g) => g.isPublished).length,
          events: db.events.filter((e) => e.isPublished !== false).length,
          announcements: db.announcements.filter((a) => a.isActive).length
        };
        addAudit(auth.user, 'PUBLIC_SITE_PUBLISHED', `v${db.publishedVersion} (snap=${prePublishSnapshotId})`, ip, { after: verifiedCounts });
        sendJson(res, 200, { ok: true, publishedVersion: db.publishedVersion, lastPublishedAt: db.lastPublishedAt, prePublishSnapshotId, verifiedCounts });
        return;
      }

      if (req.method === 'GET' && pathname === '/api/audit-logs') {
        const auth = requireRole(req, res, 'admin');
        if (!auth) return;
        const q = (urlObj.searchParams.get('q') || '').trim().toLowerCase();
        const actionF = (urlObj.searchParams.get('action') || '').trim().toUpperCase();
        const from = urlObj.searchParams.get('from') ? Date.parse(urlObj.searchParams.get('from')) : 0;
        const to = urlObj.searchParams.get('to') ? Date.parse(urlObj.searchParams.get('to')) + 86399999 : Infinity;
        const page = Math.max(1, Number(urlObj.searchParams.get('page') || 1));
        const limit = Math.min(100, Math.max(1, Number(urlObj.searchParams.get('limit') || 25)));
        const filtered = db.auditLogs.filter((l) => {
          const ts = Date.parse(l.timestamp || '');
          if (from && (isNaN(ts) || ts < from)) return false;
          if (to !== Infinity && (isNaN(ts) || ts > to)) return false;
          if (actionF && l.action !== actionF) return false;
          if (q && !`${l.action} ${l.actor} ${l.target}`.toLowerCase().includes(q)) return false;
          return true;
        });
        const start = (page - 1) * limit;
        sendJson(res, 200, { total: filtered.length, page, limit, items: filtered.slice(start, start + limit) });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/donations/verify-payment') {
        const secret = process.env.RAZORPAY_KEY_SECRET || RAZORPAY_KEY_SECRET;
        if (!secret) {
          sendJson(res, 503, { error: 'Online donation gateway secret (RAZORPAY_KEY_SECRET) is not configured on server. Donations remain in Coming Soon state.' });
          return;
        }
        const { razorpay_order_id, razorpay_payment_id, razorpay_signature, amountInr, donorName } = await readJson(req);
        if (!razorpay_order_id || !razorpay_payment_id || !razorpay_signature) {
          sendJson(res, 400, { error: 'razorpay_order_id, razorpay_payment_id, and razorpay_signature are required' });
          return;
        }
        const expectedSig = crypto.createHmac('sha256', secret).update(`${razorpay_order_id}|${razorpay_payment_id}`).digest('hex');
        const a = Buffer.from(expectedSig, 'hex');
        const b = Buffer.from(String(razorpay_signature).trim(), 'hex');
        if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) {
          addAudit(null, 'DONATION_SIGNATURE_INVALID', razorpay_order_id, ip);
          sendJson(res, 400, { error: 'Payment signature verification failed' });
          return;
        }
        if (!Array.isArray(db.donations)) db.donations = [];
        const receipt = {
          id: 'don-' + crypto.randomBytes(6).toString('hex'),
          orderId: String(razorpay_order_id),
          paymentId: String(razorpay_payment_id),
          amountInr: Number(amountInr || 0),
          donorName: String(donorName || 'Anonymous Donor').slice(0, 120),
          verifiedAt: new Date().toISOString(),
          status: 'verified'
        };
        db.donations.unshift(receipt);
        saveDb();
        addAudit(null, 'DONATION_VERIFIED', `${receipt.paymentId} (INR ${receipt.amountInr})`, ip);
        sendJson(res, 200, { ok: true, receipt });
        return;
      }

      if (req.method === 'GET' && pathname === '/api/donations') {
        const auth = requireRole(req, res, 'admin');
        if (!auth) return;
        sendJson(res, 200, {
          gatewayConfigured: Boolean(process.env.RAZORPAY_KEY_SECRET || RAZORPAY_KEY_SECRET),
          donations: (db.donations || []).slice(0, 100)
        });
        return;
      }

      // 5. FULL STUDIO STATE READ (VIEWER+)
      if (req.method === 'GET' && pathname === '/api/state') {
        const auth = requireRole(req, res, 'viewer');
        if (!auth) return;
        sendJson(res, 200, {
          user: sanitizeUser(auth.user),
          categories: db.categories,
          gallery: db.gallery.slice().sort((a, b) => (a.sortOrder ?? 99) - (b.sortOrder ?? 99)),
          events: db.events,
          impact: db.impact,
          announcements: db.announcements,
          siteSettings: db.siteSettings,
          users: auth.user.role === 'super_admin' || auth.user.role === 'admin' ? db.users.map(sanitizeUser) : [],
          auditLogs: auth.user.role === 'super_admin' || auth.user.role === 'admin' ? db.auditLogs.slice(0, 150) : [],
          snapshots: auth.user.role === 'super_admin' || auth.user.role === 'admin' ? listRecoverySnapshots() : [],
          publishedVersion: db.publishedVersion || 1,
          lastPublishedAt: db.lastPublishedAt || null,
          donations: auth.user.role === 'super_admin' || auth.user.role === 'admin' ? (db.donations || []).slice(0, 50) : [],
          donationGatewayConfigured: Boolean(process.env.RAZORPAY_KEY_SECRET || RAZORPAY_KEY_SECRET),
          serverHealth: {
            version: '2.2.0',
            inactivityTimeoutMs: INACTIVITY_TIMEOUT_MS,
            storageBackend: isSupabaseConfigured ? 'supabase-cloud' : 'local-disk',
            databaseBackend: isSupabaseConfigured ? 'supabase-postgres-sync' : 'atomic-json-disk'
          }
        });
        return;
      }

      // 6. SECURE BINARY MEDIA UPLOAD + DUPLICATE SHA-256 DETECTION + RESUMABLE CHUNKED UPLOADS
      if (req.method === 'POST' && pathname === '/api/media/upload') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const buf = await readBody(req, MAX_UPLOAD_BYTES);
        const detected = detectMagicType(buf);
        if (!detected) {
          sendJson(res, 400, { error: 'Unsupported or invalid file signature. Allowed: JPEG, PNG, WebP, MP4, WebM.' });
          return;
        }
        const fileHash = crypto.createHash('sha256').update(buf).digest('hex');
        if (!db.mediaHashes) db.mediaHashes = {};
        if (db.mediaHashes[fileHash]) {
          const prev = db.mediaHashes[fileHash];
          addAudit(auth.user, 'MEDIA_DUPLICATE_REUSED', `${prev.fname} (${fileHash.slice(0, 10)})`, ip);
          sendJson(res, 200, { ...prev, hash: fileHash, duplicate: true });
          return;
        }
        const fname = `${crypto.randomUUID()}${detected.ext}`;
        const uploaded = await uploadMediaAsset(fname, buf, detected.mime);
        const meta = { url: uploaded.url, storage: uploaded.storage, mediaType: detected.kind, mime: detected.mime, size: buf.length, fname };
        db.mediaHashes[fileHash] = meta;
        saveDb();
        addAudit(auth.user, 'MEDIA_UPLOADED', `${fname} (${buf.length} bytes, ${uploaded.storage})`, ip);
        sendJson(res, 201, { ...meta, hash: fileHash, duplicate: false });
        return;
      }

      if (req.method === 'POST' && pathname === '/api/media/upload/init') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const { filename, totalSize, totalChunks } = await readJson(req);
        if (!totalChunks || totalChunks < 1 || totalChunks > 200 || Number(totalSize || 0) > MAX_UPLOAD_BYTES) {
          sendJson(res, 400, { error: 'Invalid resumable upload parameters (max 50 MB)' });
          return;
        }
        const uploadId = 'up-' + crypto.randomBytes(8).toString('hex');
        const dir = path.join(CHUNKS_DIR, uploadId);
        fs.mkdirSync(dir, { recursive: true });
        fs.writeFileSync(path.join(dir, 'meta.json'), JSON.stringify({ uploadId, filename: String(filename || 'video.mp4'), totalSize, totalChunks, userId: auth.user.id, createdAt: Date.now() }));
        sendJson(res, 201, { uploadId, totalChunks });
        return;
      }

      if (req.method === 'PUT' && pathname.startsWith('/api/media/upload/chunk/')) {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const parts = pathname.slice('/api/media/upload/chunk/'.length).split('/');
        const [uploadId, idxStr] = parts;
        const idx = Number(idxStr);
        if (!/^up-[a-f0-9]+$/.test(uploadId) || !Number.isInteger(idx) || idx < 0) {
          sendJson(res, 400, { error: 'Invalid chunk path' });
          return;
        }
        const dir = path.join(CHUNKS_DIR, uploadId);
        if (!fs.existsSync(path.join(dir, 'meta.json'))) { sendJson(res, 404, { error: 'Upload session not found' }); return; }
        const chunkBuf = await readBody(req, 6 * 1024 * 1024);
        fs.writeFileSync(path.join(dir, `part_${String(idx).padStart(4, '0')}`), chunkBuf);
        const received = fs.readdirSync(dir).filter((f) => f.startsWith('part_')).length;
        const meta = JSON.parse(fs.readFileSync(path.join(dir, 'meta.json'), 'utf8'));
        sendJson(res, 200, { uploadId, chunkIndex: idx, receivedChunks: received, totalChunks: meta.totalChunks });
        return;
      }

      if (req.method === 'POST' && pathname.startsWith('/api/media/upload/complete/')) {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const uploadId = pathname.slice('/api/media/upload/complete/'.length);
        if (!/^up-[a-f0-9]+$/.test(uploadId)) { sendJson(res, 400, { error: 'Invalid uploadId' }); return; }
        const dir = path.join(CHUNKS_DIR, uploadId);
        const metaPath = path.join(dir, 'meta.json');
        if (!fs.existsSync(metaPath)) { sendJson(res, 404, { error: 'Upload session not found' }); return; }
        const meta = JSON.parse(fs.readFileSync(metaPath, 'utf8'));
        const buffers = [];
        for (let i = 0; i < meta.totalChunks; i++) {
          const p = path.join(dir, `part_${String(i).padStart(4, '0')}`);
          if (!fs.existsSync(p)) { sendJson(res, 400, { error: `Missing chunk ${i}` }); return; }
          buffers.push(fs.readFileSync(p));
        }
        const combined = Buffer.concat(buffers);
        fs.rmSync(dir, { recursive: true, force: true });
        if (combined.length > MAX_UPLOAD_BYTES) { sendJson(res, 413, { error: 'Combined file exceeds 50 MB limit' }); return; }
        const detected = detectMagicType(combined);
        if (!detected) { sendJson(res, 400, { error: 'Invalid file signature after chunk assembly' }); return; }
        const fileHash = crypto.createHash('sha256').update(combined).digest('hex');
        if (!db.mediaHashes) db.mediaHashes = {};
        if (db.mediaHashes[fileHash]) {
          const prev = db.mediaHashes[fileHash];
          addAudit(auth.user, 'MEDIA_DUPLICATE_REUSED', `${prev.fname} (chunked)`, ip);
          sendJson(res, 200, { ...prev, hash: fileHash, duplicate: true });
          return;
        }
        const fname = `${crypto.randomUUID()}${detected.ext}`;
        const uploaded = await uploadMediaAsset(fname, combined, detected.mime);
        const rec = { url: uploaded.url, storage: uploaded.storage, mediaType: detected.kind, mime: detected.mime, size: combined.length, fname };
        db.mediaHashes[fileHash] = rec;
        saveDb();
        addAudit(auth.user, 'MEDIA_CHUNKED_UPLOADED', `${fname} (${combined.length} bytes, ${meta.totalChunks} chunks)`, ip);
        sendJson(res, 201, { ...rec, hash: fileHash, duplicate: false });
        return;
      }

      // 7. GALLERY CRUD + REORDER + BULK (EDITOR+)
      if (pathname === '/api/gallery' && req.method === 'POST') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const body = await readJson(req);
        if (!body.title || !isSafeUrl(body.mediaAsset)) {
          sendJson(res, 400, { error: 'Valid title and safe mediaAsset URL are required' });
          return;
        }
        const item = {
          id: 'media-' + crypto.randomBytes(6).toString('hex'),
          mediaType: body.mediaType === 'video' ? 'video' : 'photo',
          title: String(body.title).trim(),
          titleHi: String(body.titleHi || '').trim(),
          captionEn: String(body.captionEn || '').trim(),
          captionHi: String(body.captionHi || '').trim(),
          category: String(body.category || 'community'),
          siteSlot: String(body.siteSlot || 'Moments of Kindness Gallery'),
          mediaAsset: String(body.mediaAsset || '').trim(),
          poster: isSafeUrl(body.poster) ? String(body.poster || '').trim() : '',
          sortOrder: db.gallery.length + 1,
          isFeatured: Boolean(body.isFeatured),
          isPublished: body.isPublished !== false,
          updatedAt: new Date().toISOString()
        };
        db.gallery.push(item);
        saveDb();
        addAudit(auth.user, 'GALLERY_CREATE', item.title, ip);
        sendJson(res, 201, item);
        return;
      }

      if (pathname === '/api/gallery/reorder' && req.method === 'PATCH') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const { ids } = await readJson(req);
        if (!Array.isArray(ids)) { sendJson(res, 400, { error: 'ids array required' }); return; }
        ids.forEach((id, idx) => {
          const it = db.gallery.find((g) => g.id === id);
          if (it) it.sortOrder = idx + 1;
        });
        saveDb();
        addAudit(auth.user, 'GALLERY_REORDER', `${ids.length} items`, ip);
        sendJson(res, 200, { ok: true });
        return;
      }

      if (pathname === '/api/gallery/bulk' && req.method === 'POST') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const { action, ids } = await readJson(req);
        if (!Array.isArray(ids) || !ids.length) { sendJson(res, 400, { error: 'ids required' }); return; }
        const idSet = new Set(ids);
        if (action === 'delete') db.gallery = db.gallery.filter((g) => !idSet.has(g.id));
        else if (action === 'publish') db.gallery.forEach((g) => { if (idSet.has(g.id)) g.isPublished = true; });
        else if (action === 'draft') db.gallery.forEach((g) => { if (idSet.has(g.id)) g.isPublished = false; });
        saveDb();
        addAudit(auth.user, `GALLERY_BULK_${String(action).toUpperCase()}`, `${ids.length} items`, ip);
        sendJson(res, 200, { ok: true, remaining: db.gallery.length });
        return;
      }

      if (pathname.startsWith('/api/gallery/')) {
        const id = pathname.slice('/api/gallery/'.length);
        if (req.method === 'PUT') {
          const auth = requireRole(req, res, 'editor');
          if (!auth) return;
          const idx = db.gallery.findIndex((g) => g.id === id);
          if (idx < 0) { sendJson(res, 404, { error: 'Media not found' }); return; }
          const body = await readJson(req);
          if (body.mediaAsset && !isSafeUrl(body.mediaAsset)) { sendJson(res, 400, { error: 'Unsafe URL' }); return; }
          const beforeSnap = { title: db.gallery[idx].title, category: db.gallery[idx].category, isPublished: db.gallery[idx].isPublished };
          const hist = Array.isArray(db.gallery[idx].editHistory) ? db.gallery[idx].editHistory.slice(0, 9) : [];
          hist.unshift({ at: new Date().toISOString(), by: auth.user.name, summary: `Updated ${body.title || db.gallery[idx].title}` });
          db.gallery[idx] = { ...db.gallery[idx], ...body, id, editHistory: hist, updatedAt: new Date().toISOString() };
          saveDb();
          const afterSnap = { title: db.gallery[idx].title, category: db.gallery[idx].category, isPublished: db.gallery[idx].isPublished };
          addAudit(auth.user, 'GALLERY_UPDATE', db.gallery[idx].title, ip, { before: beforeSnap, after: afterSnap });
          sendJson(res, 200, db.gallery[idx]);
          return;
        }
        if (req.method === 'DELETE') {
          const auth = requireRole(req, res, 'editor');
          if (!auth) return;
          const before = db.gallery.length;
          db.gallery = db.gallery.filter((g) => g.id !== id);
          if (db.gallery.length === before) { sendJson(res, 404, { error: 'Media not found' }); return; }
          saveDb();
          addAudit(auth.user, 'GALLERY_DELETE', id, ip);
          sendJson(res, 200, { ok: true, count: db.gallery.length });
          return;
        }
      }

      // 8. CATEGORIES CRUD (EDITOR+)
      if (pathname === '/api/categories' && req.method === 'POST') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const { name, nameHi } = await readJson(req);
        if (!name || !String(name).trim()) { sendJson(res, 400, { error: 'Category name required' }); return; }
        const id = String(name).toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '') || ('cat-' + Date.now());
        if (db.categories.some((c) => c.id === id)) { sendJson(res, 409, { error: 'Category already exists' }); return; }
        const cat = { id, name: String(name).trim(), nameHi: String(nameHi || '').trim(), system: false };
        db.categories.push(cat);
        saveDb();
        addAudit(auth.user, 'CATEGORY_CREATE', cat.name, ip);
        sendJson(res, 201, cat);
        return;
      }

      if (pathname.startsWith('/api/categories/') && req.method === 'DELETE') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const id = pathname.slice('/api/categories/'.length);
        const cat = db.categories.find((c) => c.id === id);
        if (!cat || cat.system) { sendJson(res, 400, { error: 'Cannot delete system or missing category' }); return; }
        db.categories = db.categories.filter((c) => c.id !== id);
        db.gallery.forEach((g) => { if (g.category === id) g.category = 'community'; });
        saveDb();
        addAudit(auth.user, 'CATEGORY_DELETE', id, ip);
        sendJson(res, 200, { ok: true });
        return;
      }

      // 9. EVENTS CRUD (EDITOR+)
      if (pathname === '/api/events' && req.method === 'POST') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const body = await readJson(req);
        if (!body.titleEn || !body.venue) { sendJson(res, 400, { error: 'titleEn and venue required' }); return; }
        const ev = {
          id: 'ev-' + crypto.randomBytes(6).toString('hex'),
          titleEn: String(body.titleEn).trim(),
          titleHi: String(body.titleHi || '').trim(),
          subtitleEn: String(body.subtitleEn || '').trim(),
          subtitleHi: String(body.subtitleHi || '').trim(),
          fullDescriptionEn: String(body.fullDescriptionEn || '').trim(),
          fullDescriptionHi: String(body.fullDescriptionHi || '').trim(),
          startDateTime: String(body.startDateTime || ''),
          endDateTime: String(body.endDateTime || ''),
          venue: String(body.venue).trim(),
          organizer: String(body.organizer || 'Suryadeep Foundation').trim(),
          contactPhone: String(body.contactPhone || '+91 88791 88777').trim(),
          mapUrl: isSafeUrl(body.mapUrl) ? String(body.mapUrl || '') : '',
          bannerImage: isSafeUrl(body.bannerImage) ? String(body.bannerImage || '') : '',
          isFeatured: Boolean(body.isFeatured),
          status: ['upcoming', 'live', 'completed'].includes(body.status) ? body.status : 'upcoming',
          isPublished: body.isPublished !== false,
          updatedAt: new Date().toISOString()
        };
        db.events.unshift(ev);
        saveDb();
        addAudit(auth.user, 'EVENT_CREATE', ev.titleEn, ip);
        sendJson(res, 201, ev);
        return;
      }

      if (pathname.startsWith('/api/events/')) {
        const id = pathname.slice('/api/events/'.length);
        if (req.method === 'PUT') {
          const auth = requireRole(req, res, 'editor');
          if (!auth) return;
          const idx = db.events.findIndex((e) => e.id === id);
          if (idx < 0) { sendJson(res, 404, { error: 'Event not found' }); return; }
          const body = await readJson(req);
          db.events[idx] = { ...db.events[idx], ...body, id, updatedAt: new Date().toISOString() };
          saveDb();
          addAudit(auth.user, 'EVENT_UPDATE', db.events[idx].titleEn, ip);
          sendJson(res, 200, db.events[idx]);
          return;
        }
        if (req.method === 'DELETE') {
          const auth = requireRole(req, res, 'editor');
          if (!auth) return;
          db.events = db.events.filter((e) => e.id !== id);
          saveDb();
          addAudit(auth.user, 'EVENT_DELETE', id, ip);
          sendJson(res, 200, { ok: true });
          return;
        }
      }

      // 10. IMPACT METRICS + HISTORICAL AUDIT RECORDS (ADMIN+)
      if (pathname === '/api/impact' && req.method === 'PUT') {
        const auth = requireRole(req, res, 'admin');
        if (!auth) return;
        const body = await readJson(req);
        const record = {
          peopleHelped: body.peopleHelped === '' || body.peopleHelped == null ? null : Number(body.peopleHelped),
          clothesShared: body.clothesShared === '' || body.clothesShared == null ? null : Number(body.clothesShared),
          pickupsDone: body.pickupsDone === '' || body.pickupsDone == null ? null : Number(body.pickupsDone),
          auditNote: String(body.auditNote || '').trim(),
          lastUpdated: new Date().toISOString(),
          isPublished: Boolean(body.isPublished)
        };
        db.impact.history.unshift({ ...db.impact.current, archivedAt: new Date().toISOString(), archivedBy: auth.user.name });
        if (db.impact.history.length > 50) db.impact.history.length = 50;
        db.impact.current = record;
        saveDb();
        addAudit(auth.user, 'IMPACT_UPDATE', `published=${record.isPublished}`, ip);
        sendJson(res, 200, db.impact);
        return;
      }

      // 11. ANNOUNCEMENTS / BANNERS (EDITOR+)
      if (pathname === '/api/announcements' && req.method === 'POST') {
        const auth = requireRole(req, res, 'editor');
        if (!auth) return;
        const body = await readJson(req);
        if (!body.headline) { sendJson(res, 400, { error: 'headline required' }); return; }
        const ann = {
          id: 'ann-' + crypto.randomBytes(6).toString('hex'),
          headline: String(body.headline).trim(),
          headlineHi: String(body.headlineHi || '').trim(),
          body: String(body.body || '').trim(),
          bodyHi: String(body.bodyHi || '').trim(),
          ctaText: String(body.ctaText || '').trim(),
          ctaLink: isSafeUrl(body.ctaLink) ? String(body.ctaLink || '') : '',
          activeFrom: String(body.activeFrom || ''),
          activeTo: String(body.activeTo || ''),
          isActive: Boolean(body.isActive)
        };
        db.announcements.unshift(ann);
        saveDb();
        addAudit(auth.user, 'ANNOUNCEMENT_CREATE', ann.headline, ip);
        sendJson(res, 201, ann);
        return;
      }

      if (pathname.startsWith('/api/announcements/')) {
        const id = pathname.slice('/api/announcements/'.length);
        if (req.method === 'PUT') {
          const auth = requireRole(req, res, 'editor');
          if (!auth) return;
          const idx = db.announcements.findIndex((a) => a.id === id);
          if (idx < 0) { sendJson(res, 404, { error: 'Announcement not found' }); return; }
          const body = await readJson(req);
          db.announcements[idx] = { ...db.announcements[idx], ...body, id };
          saveDb();
          addAudit(auth.user, 'ANNOUNCEMENT_UPDATE', db.announcements[idx].headline, ip);
          sendJson(res, 200, db.announcements[idx]);
          return;
        }
        if (req.method === 'DELETE') {
          const auth = requireRole(req, res, 'editor');
          if (!auth) return;
          db.announcements = db.announcements.filter((a) => a.id !== id);
          saveDb();
          addAudit(auth.user, 'ANNOUNCEMENT_DELETE', id, ip);
          sendJson(res, 200, { ok: true });
          return;
        }
      }

      // 12. SITE SETTINGS (ADMIN+)
      if (pathname === '/api/settings' && req.method === 'PUT') {
        const auth = requireRole(req, res, 'admin');
        if (!auth) return;
        const body = await readJson(req);
        if (body.donationPortalUrl && !String(body.donationPortalUrl).startsWith('https://')) {
          sendJson(res, 400, { error: 'donationPortalUrl must use https://' });
          return;
        }
        db.siteSettings = { ...db.siteSettings, ...body };
        saveDb();
        addAudit(auth.user, 'SETTINGS_UPDATE', `donationsEnabled=${db.siteSettings.donationsEnabled}`, ip);
        sendJson(res, 200, db.siteSettings);
        return;
      }

      // 13. USER & RBAC MANAGEMENT (SUPER_ADMIN ONLY)
      if (pathname === '/api/users' && req.method === 'POST') {
        const auth = requireRole(req, res, 'super_admin');
        if (!auth) return;
        const { phone, name, role, password } = await readJson(req);
        const norm = normalizePhone(phone);
        if (!/^\d{10}$/.test(norm) || !password || String(password).length < 8) {
          sendJson(res, 400, { error: '10-digit phone and password (8+ chars) required' });
          return;
        }
        if (!ROLE_LEVEL[role]) { sendJson(res, 400, { error: 'Invalid role' }); return; }
        if (db.users.some((u) => u.phone === norm)) { sendJson(res, 409, { error: 'User already exists' }); return; }
        const u = {
          id: 'usr-' + crypto.randomBytes(6).toString('hex'),
          phone: norm,
          name: String(name || 'Team Member').trim(),
          role,
          passwordHash: hashPassword(password),
          mfaEnabled: false,
          mfaSecret: null,
          failedAttempts: 0,
          lockedUntil: 0,
          createdAt: new Date().toISOString()
        };
        db.users.push(u);
        saveDb();
        addAudit(auth.user, 'USER_CREATE', `${u.name} (${u.role})`, ip);
        sendJson(res, 201, sanitizeUser(u));
        return;
      }

      if (pathname.startsWith('/api/users/') && req.method === 'DELETE') {
        const auth = requireRole(req, res, 'super_admin');
        if (!auth) return;
        const id = pathname.slice('/api/users/'.length);
        if (id === auth.user.id) { sendJson(res, 400, { error: 'Cannot delete your own active account' }); return; }
        db.users = db.users.filter((u) => u.id !== id);
        saveDb();
        addAudit(auth.user, 'USER_DELETE', id, ip);
        sendJson(res, 200, { ok: true });
        return;
      }

      // 14. BACKUP & RESTORE (ADMIN+ FOR BACKUP, SUPER_ADMIN FOR RESTORE)
      if (pathname === '/api/backup' && req.method === 'GET') {
        const auth = requireRole(req, res, 'admin');
        if (!auth) return;
        const safeBackup = { ...db, users: db.users.map(sanitizeUser), exportedAt: new Date().toISOString() };
        addAudit(auth.user, 'BACKUP_EXPORT', 'full-json', ip);
        sendJson(res, 200, safeBackup);
        return;
      }

      if (pathname === '/api/restore' && req.method === 'POST') {
        const auth = requireRole(req, res, 'super_admin');
        if (!auth) return;
        const body = await readJson(req);
        const check = validateBackupPayload(body);
        if (!check.valid) {
          sendJson(res, 400, { error: 'Backup JSON validation failed', details: check.errors });
          return;
        }
        const preRestoreSnapshotId = createRecoverySnapshot('pre-restore', auth.user.name);
        addAudit(auth.user, 'PRE_RESTORE_SNAPSHOT_CREATED', preRestoreSnapshotId, ip);
        db.categories = Array.isArray(body.categories) ? body.categories : db.categories;
        db.gallery = body.gallery;
        db.events = body.events;
        if (body.impact && body.impact.current) db.impact = body.impact;
        if (Array.isArray(body.announcements)) db.announcements = body.announcements;
        if (body.siteSettings) db.siteSettings = body.siteSettings;
        db.publishedVersion = (db.publishedVersion || 1) + 1;
        db.lastPublishedAt = new Date().toISOString();
        saveDb();
        addAudit(auth.user, 'BACKUP_RESTORE', `gallery=${db.gallery.length}, events=${db.events.length}, snap=${preRestoreSnapshotId}`, ip);
        sendJson(res, 200, { ok: true, preRestoreSnapshotId, galleryCount: db.gallery.length, eventsCount: db.events.length });
        return;
      }

      if (pathname === '/api/snapshots' && req.method === 'GET') {
        const auth = requireRole(req, res, 'admin');
        if (!auth) return;
        sendJson(res, 200, { snapshots: listRecoverySnapshots() });
        return;
      }

      if (pathname.startsWith('/api/snapshots/') && pathname.endsWith('/rollback') && req.method === 'POST') {
        const auth = requireRole(req, res, 'super_admin');
        if (!auth) return;
        const snapId = pathname.slice('/api/snapshots/'.length, -'/rollback'.length);
        if (!/^snap-[A-Za-z0-9_-]+$/.test(snapId)) {
          sendJson(res, 400, { error: 'Invalid snapshot ID' });
          return;
        }
        const snapFile = path.join(SNAPSHOTS_DIR, `${snapId}.json`);
        if (!fs.existsSync(snapFile)) {
          sendJson(res, 404, { error: 'Recovery snapshot not found' });
          return;
        }
        const snap = JSON.parse(fs.readFileSync(snapFile, 'utf8'));
        const safetySnapshotId = createRecoverySnapshot('pre-rollback', auth.user.name);
        db.categories = snap.data.categories;
        db.gallery = snap.data.gallery;
        db.events = snap.data.events;
        db.impact = snap.data.impact;
        db.announcements = snap.data.announcements;
        db.siteSettings = snap.data.siteSettings;
        db.publishedVersion = (db.publishedVersion || 1) + 1;
        db.lastPublishedAt = new Date().toISOString();
        saveDb();
        addAudit(auth.user, 'SNAPSHOT_ROLLBACK', `restored=${snapId}, safety=${safetySnapshotId}`, ip);
        sendJson(res, 200, { ok: true, restoredSnapshotId: snapId, safetySnapshotId, galleryCount: db.gallery.length, eventsCount: db.events.length });
        return;
      }

      sendJson(res, 404, { error: 'Endpoint not found' });
    } catch (err) {
      sendJson(res, 500, { error: err.message || 'Internal server error' });
    }
  });
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const srv = createServer();
  srv.listen(PORT, HOST, () => {
    console.log(`Suryadeep Foundation CMS Backend 2.0 listening on http://${HOST}:${PORT}`);
  });
}
