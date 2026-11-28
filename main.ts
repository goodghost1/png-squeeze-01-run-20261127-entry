// main.ts — PNG squeeze entry for png-squeeze-01-run-20261127.
//
// Lossless PNG recompression for 1280x720 RGBA screenshots. For each instance:
//   1. Decode the stored PNG to RGBA (pixel-exact, including fully transparent
//      pixels' colour, which the scorer requires).
//   2. Analyse the pixels and build candidate colour forms: a palette form
//      (colour type 3, when the image holds at most 256 distinct RGBA colours),
//      and a direct form (grey 0 / grey+alpha 4 / RGB 2 / RGBA 6, with a tRNS
//      transparency key when every non-opaque pixel shares one colour).
//   3. Screen each form's filter choices (fixed 0, per-row minimum-sum, per-row
//      fewest-new-byte-pairs) by whole-stream zlib level 6 size, and keep the
//      best (form, filter) per image.
//   4. Compress that stream twice — with the WASM optimal-parsing DEFLATE
//      (shortest-path LZ77 + length-limited Huffman, two cost iterations) and
//      with zlib level 9 — and keep whichever IDAT is smaller. The WASM parse
//      is deterministic (fixed chain, fixed ladder, no clock), so the two
//      grading runs produce byte-identical output.
//   5. Write the PNG: IHDR, PLTE / tRNS when the form has them, one IDAT, IEND.
//
// No network, no clock, no files outside /bot, /input, /output. Only Node
// built-ins are imported; the WASM blob is read from ./deflate.wasm beside
// this file (its AssemblyScript source is deflate.ts in the same repo).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { inflateSync, deflateSync } from 'node:zlib';

// ---------- CRC32 ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// ---------- PNG decode (any accepted colour type; input is stored type 6) ----------
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, width = 0, height = 0, colourType = 0;
  const idat = [];
  let palette = null, trns = null;
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0); height = dv.getUint32(4); colourType = data[9];
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  const bpp = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride, p = o - stride;
    for (let i = 0; i < stride; i++) {
      const x = raw[src + i];
      const a = i >= bpp ? samples[o + i - bpp] : 0;
      const b = y > 0 ? samples[p + i] : 0;
      const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
      let v;
      if (ft === 0) v = x;
      else if (ft === 1) v = x + a;
      else if (ft === 2) v = x + b;
      else if (ft === 3) v = x + ((a + b) >> 1);
      else {
        const pp = a + b - c;
        const pa = Math.abs(pp - a), pb = Math.abs(pp - b), pc = Math.abs(pp - c);
        v = x + (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
      }
      samples[o + i] = v & 0xff;
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i] * 3;
      rgba[d] = palette[e]; rgba[d + 1] = palette[e + 1]; rgba[d + 2] = palette[e + 2];
      rgba[d + 3] = trns !== null && samples[i] < trns.length ? trns[samples[i]] : 255;
    }
  }
  return { rgba, width, height };
}

// ---------- PNG encode ----------
function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width); v.setUint32(4, height);
  d[8] = 8; d[9] = colourType;
  return d;
}

// ---------- PNG filters ----------
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    let p;
    if (type === 1) p = a;
    else if (type === 2) p = b;
    else if (type === 3) p = (a + b) >> 1;
    else p = paeth(a, b, c);
    out[i] = (cur[i] - p) & 0xff;
  }
}
// Sum of |signed byte| over a row: a cheap predictor of how well a filter
// compresses (small residuals cluster near zero).
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
// Number of distinct adjacent byte pairs in a row: a cheap predictor that
// rewards filters producing few distinct bigrams (good for LZ77).
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// Filter a whole image's samples with one choice per image:
//   a number 0..4 = that fixed filter on every row;
//   'minsum' = per row, the filter with the smallest signed sum;
//   'pairs'  = per row, the filter with the fewest distinct byte pairs;
//   'brute'  = per row, the filter whose row (filter byte included) compresses
//     smallest with zlib level 4 over the 32 KiB of filtered data already
//     written before it (as its dictionary) — the kit's own scale.mjs rule,
//     and what the reference compressor screens. It measures the real deflate
//     cost of the row in context instead of a proxy, so it picks filters the
//     proxies miss (notably on grey/alpha images where a row's best filter
//     depends on what the previous rows made matchable).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => { const row = new Uint8Array(stride + 1); row[0] = t; return row; });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = choice === 'brute' ? raw.subarray(Math.max(0, at - 32768), at) : null;
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------- analysis ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}
// If every non-opaque pixel is fully transparent and shares one colour, and no
// opaque pixel uses that colour, the image can use a tRNS key instead of an
// alpha channel. Returns the key (grey value, or packed RGB) or null.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
// Palette form: order entries by count (most frequent first, so the commonest
// colours get the smallest indices) or by luminance (smooth gradients stay
// smooth in index space, which filters better).
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0, tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters: [0, 'minsum', 'brute'] });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'] });
  return forms;
}
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// ---------- Optimal DEFLATE (WASM shortest-path parse + JS Huffman/emit) ----------
// RFC 1951 length / distance tables. Note symbol 284 covers 227..257 only:
// length 258 is symbol 285 alone, so a symbol's max is capped at the next
// symbol's base minus one.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
function lenSym(len) {
  for (let s = 0; s < 29; s++) {
    let max = LEN_BASE[s] + (LEN_EXTRA[s] === 0 ? 0 : (1 << LEN_EXTRA[s]) - 1);
    if (s < 28 && max >= LEN_BASE[s + 1]) max = LEN_BASE[s + 1] - 1;
    if (len <= max) return 257 + s;
  }
  return 285;
}
function distSym(dist) {
  for (let s = 0; s < 30; s++) {
    let max = DIST_BASE[s] + (DIST_EXTRA[s] === 0 ? 0 : (1 << DIST_EXTRA[s]) - 1);
    if (s < 29 && max >= DIST_BASE[s + 1]) max = DIST_BASE[s + 1] - 1;
    if (dist <= max) return s;
  }
  return 29;
}
function fixedLitCost() {
  const c = new Int32Array(288);
  for (let i = 0; i < 144; i++) c[i] = 8;
  for (let i = 144; i < 256; i++) c[i] = 9;
  for (let i = 256; i < 280; i++) c[i] = 7;
  for (let i = 280; i < 288; i++) c[i] = 8;
  return c;
}
function fixedDistCost() { return new Int32Array(32).fill(5); }

// Length-limited Huffman lengths from frequencies (zlib-style: two-queue
// Huffman, then the overflow fix, then reassignment by frequency). Deterministic.
function huffmanLengths(freqs, maxBits) {
  const n = freqs.length;
  const lengths = new Array(n).fill(0);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  const order = [...syms].sort((a, b) => freqs[a] - freqs[b] || a - b);
  const freq = new Array(2 * n).fill(0);
  const parent = new Array(2 * n).fill(-1);
  for (const s of syms) freq[s] = freqs[s];
  let q1 = 0;
  const q2 = [];
  let q2i = 0;
  let next = n;
  const takeSmallest = () => {
    const a = q1 < order.length ? freq[order[q1]] : Infinity;
    const b = q2i < q2.length ? freq[q2[q2i]] : Infinity;
    if (a <= b) return order[q1++];
    return q2[q2i++];
  };
  for (let m = 0; m < syms.length - 1; m++) {
    const x = takeSmallest();
    const y = takeSmallest();
    freq[next] = freq[x] + freq[y];
    parent[x] = next; parent[y] = next;
    q2.push(next);
    next++;
  }
  for (const s of syms) {
    let d = 0, p = s;
    while (parent[p] !== -1) { d++; p = parent[p]; }
    lengths[s] = d;
  }
  // Overflow fix: cap lengths at maxBits, then repair the length multiset until
  // its Kraft sum is exactly 1. Work in scaled integers (Kraft * 2^maxBits):
  // each "move" (one symbol from length b to b+1, plus one overflow symbol
  // removed from maxBits) reduces the scaled Kraft by exactly 1, so repeating
  // it (Kraft - 2^maxBits) times lands exactly on a complete code. (The
  // textbook loop that runs overflow/2 times under-corrects when overflow is
  // odd and leaves the code over-subscribed, which makes the stream undecodable.)
  const blCount = new Array(maxBits + 1).fill(0);
  for (const s of syms) blCount[Math.min(lengths[s], maxBits)]++;
  const target = 1 << maxBits;
  let kraftScaled = 0;
  for (let b = 1; b <= maxBits; b++) kraftScaled += blCount[b] * (1 << (maxBits - b));
  while (kraftScaled > target) {
    let bits = maxBits - 1;
    while (bits > 0 && blCount[bits] === 0) bits--;
    if (bits === 0) break;
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxBits]--;
    kraftScaled--;
  }
  if (kraftScaled === target) {
    // Reassign lengths by frequency: most frequent symbols get the shortest lengths.
    const byFreq = [...syms].sort((a, b) => freqs[b] - freqs[a] || a - b);
    let k = 0;
    for (let b = 1; b <= maxBits; b++) {
      for (let j = 0; j < blCount[b]; j++) lengths[byFreq[k++]] = b;
    }
  }
  return lengths;
}
function canonicalCodes(lengths) {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Array(maxLen + 1).fill(0);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Int32Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (l > 0) codes[s] = nextCode[l]++;
  }
  return codes;
}
class BitWriter {
  constructor() { this.bytes = []; this.bitbuf = 0; this.bitcnt = 0; }
  writeCode(code, len) {
    for (let i = len - 1; i >= 0; i--) {
      this.bitbuf |= ((code >> i) & 1) << this.bitcnt;
      if (++this.bitcnt === 8) { this.bytes.push(this.bitbuf); this.bitbuf = 0; this.bitcnt = 0; }
    }
  }
  writeBits(value, len) {
    for (let i = 0; i < len; i++) {
      this.bitbuf |= ((value >> i) & 1) << this.bitcnt;
      if (++this.bitcnt === 8) { this.bytes.push(this.bitbuf); this.bitbuf = 0; this.bitcnt = 0; }
    }
  }
  finish() {
    if (this.bitcnt > 0) this.bytes.push(this.bitbuf);
    return new Uint8Array(this.bytes);
  }
}
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
// Factor the dynamic-block header construction out of the emitter so the
// block splitter can price a header without emitting it. Returns everything
// the emitter and the pricer need.
function headerInfo(litLens, distLens) {
  let hlit = 257;
  for (let s = 287; s >= 257; s--) if (litLens[s] > 0) { hlit = s + 1; break; }
  let hdist = 1;
  for (let s = 31; s >= 1; s--) if (distLens[s] > 0) { hdist = s + 1; break; }
  const allLens = [...litLens.slice(0, hlit), ...distLens.slice(0, hdist)];
  const items = [];
  const clFreq = new Array(19).fill(0);
  let i = 0;
  while (i < allLens.length) {
    const v = allLens[i];
    let run = 1;
    while (i + run < allLens.length && allLens[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const take = Math.min(left, 138); items.push([18, take - 11, 7]); clFreq[18]++; left -= take; }
      if (left >= 3) { items.push([17, left - 3, 3]); clFreq[17]++; left = 0; }
      for (let k = 0; k < left; k++) { items.push([0, 0, 0]); clFreq[0]++; }
    } else {
      items.push([v, 0, 0]); clFreq[v]++;
      let left = run - 1;
      while (left >= 3) { const take = Math.min(left, 6); items.push([16, take - 3, 2]); clFreq[16]++; left -= take; }
      for (let k = 0; k < left; k++) { items.push([v, 0, 0]); clFreq[v]++; }
    }
    i += run;
  }
  let clLens = huffmanLengths(clFreq, 7);
  const usedCl = clLens.reduce((a, l) => a + (l > 0 ? 1 : 0), 0);
  if (usedCl === 1) {
    const only = clLens.findIndex((l) => l > 0);
    const dummy = only === 0 ? 1 : 0;
    clLens[dummy] = 1;
  }
  const clCodes = canonicalCodes(clLens);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLens[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  const litCodes = canonicalCodes(litLens);
  const distCodes = canonicalCodes(distLens);
  return { hlit, hdist, hclen, clLens, clCodes, items, litCodes, distCodes };
}
// Bit length of the dynamic-block header for these code lengths (BFINAL+BTYPE,
// HLIT/HDIST/HCLEN, the code-length code, the RLE length sequence).
function dynamicHeaderBits(litLens, distLens) {
  const h = headerInfo(litLens, distLens);
  let bits = 3 + 5 + 5 + 4 + h.hclen * 3;
  for (const [sym, , extraBits] of h.items) bits += h.clLens[sym] + extraBits;
  return bits;
}
// Write one dynamic block into a shared BitWriter (blocks share the bit
// stream; only the last has BFINAL set).
function emitBlockInto(w, tokens, litLens, distLens, isFinal) {
  const h = headerInfo(litLens, distLens);
  w.writeBits(isFinal ? 1 : 0, 1);
  w.writeBits(2, 2);
  w.writeBits(h.hlit - 257, 5);
  w.writeBits(h.hdist - 1, 5);
  w.writeBits(h.hclen - 4, 4);
  for (let k = 0; k < h.hclen; k++) w.writeBits(h.clLens[CL_ORDER[k]], 3);
  for (const [sym, extra, extraBits] of h.items) {
    w.writeCode(h.clCodes[sym], h.clLens[sym]);
    if (extraBits > 0) w.writeBits(extra, extraBits);
  }
  for (const tok of tokens) {
    if (tok < 256) {
      w.writeCode(h.litCodes[tok], litLens[tok]);
    } else {
      const len = tok >> 16;
      const dist = tok & 0xffff;
      const ls = lenSym(len);
      w.writeCode(h.litCodes[ls], litLens[ls]);
      if (LEN_EXTRA[ls - 257] > 0) w.writeBits(len - LEN_BASE[ls - 257], LEN_EXTRA[ls - 257]);
      const ds = distSym(dist);
      w.writeCode(h.distCodes[ds], distLens[ds]);
      if (DIST_EXTRA[ds] > 0) w.writeBits(dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeCode(h.litCodes[256], litLens[256]);
}
// Emit one dynamic-Huffman DEFLATE block holding `tokens` (literal < 256, match
// (len << 16) | dist). Returns the raw deflate stream (no zlib wrapper).
function emitDynamic(tokens, litLens, distLens) {
  const w = new BitWriter();
  emitBlockInto(w, tokens, litLens, distLens, true);
  return w.finish();
}
// A dynamic block needs at least one distance code, and a single-code Huffman
// table is degenerate, so give a lone distance symbol a dummy partner (and a
// matchless stream a single dummy distance code).
function fixDistLens(distLens, distFreq) {
  const usedDist = distLens.reduce((a, l) => a + (l > 0 ? 1 : 0), 0);
  if (usedDist === 0) distLens[0] = 1;
  else if (usedDist === 1) {
    const only = distLens.findIndex((l) => l > 0);
    const dummy = distFreq[0] === 0 ? 0 : 1;
    if (dummy !== only) distLens[dummy] = 1;
  }
}
// ---------- adaptive block splitting ----------
// Coarse segment size for the split search (tokens). Split points land on
// segment boundaries; 8192 tokens is ~10-30 KiB of stream, far finer than the
// content regions (text vs photo) the split is meant to separate.
const SEG_TOKENS = 256;
const MAX_SPLIT_DEPTH = 8;
// Prefix sums of per-segment (litFreq, distFreq, extraBits) over the token
// stream, so any segment range's frequencies are an O(alphabet) subtraction.
function buildPrefix(tokens) {
  const n = tokens.length;
  const S = Math.max(1, Math.ceil(n / SEG_TOKENS));
  const prefLit = [new Array(288).fill(0)];
  const prefDist = [new Array(32).fill(0)];
  const prefExtra = [0];
  const lit = new Array(288).fill(0);
  const dist = new Array(32).fill(0);
  let extra = 0;
  for (let t = 0; t < n; t++) {
    const tok = tokens[t];
    if (tok < 256) lit[tok]++;
    else {
      const len = tok >> 16; const d = tok & 0xffff;
      const ls = lenSym(len); const ds = distSym(d);
      lit[ls]++; dist[ds]++;
      extra += LEN_EXTRA[ls - 257] + DIST_EXTRA[ds];
    }
    if ((t + 1) % SEG_TOKENS === 0 || t === n - 1) {
      prefLit.push(lit.slice()); prefDist.push(dist.slice()); prefExtra.push(extra);
    }
  }
  return { prefLit, prefDist, prefExtra, S };
}
// Bit cost of encoding the token range [aSeg, bSeg) (segment indices) as one
// dynamic block under that range's own optimal Huffman lengths, header included.
function rangeCost(pref, aSeg, bSeg) {
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(32).fill(0);
  for (let s = 0; s < 288; s++) litFreq[s] = pref.prefLit[bSeg][s] - pref.prefLit[aSeg][s];
  for (let s = 0; s < 32; s++) distFreq[s] = pref.prefDist[bSeg][s] - pref.prefDist[aSeg][s];
  const extra = pref.prefExtra[bSeg] - pref.prefExtra[aSeg];
  litFreq[256]++; // the block's end-of-block symbol
  const litLens = huffmanLengths(litFreq, 15);
  const distLens = huffmanLengths(distFreq, 15);
  fixDistLens(distLens, distFreq);
  let bits = extra;
  for (let s = 0; s < 288; s++) bits += litFreq[s] * litLens[s];
  for (let s = 0; s < 32; s++) bits += distFreq[s] * distLens[s];
  bits += dynamicHeaderBits(litLens, distLens);
  return { bits, litLens, distLens };
}
// Emit `tokens` as one or more dynamic blocks, splitting (recursively, while
// it reduces the total bit cost) where per-block Huffman tables beat a single
// global table. Returns the raw deflate stream, or null when no split helps.
function emitSplit(tokens) {
  const n = tokens.length;
  if (n < 2 * SEG_TOKENS) return null;
  const pref = buildPrefix(tokens);
  const S = pref.S;
  const cache = new Map();
  const cost = (a, b) => {
    const key = a + ',' + b;
    let c = cache.get(key);
    if (c === undefined) { c = rangeCost(pref, a, b); cache.set(key, c); }
    return c;
  };
  const blocks = [];
  const rec = (a, b, depth) => {
    if (depth === 0 || b - a < 2) { blocks.push([a, b]); return; }
    const whole = cost(a, b).bits;
    let bestK = -1; let bestBits = whole;
    for (let k = a + 1; k < b; k++) {
      const bits = cost(a, k).bits + cost(k, b).bits;
      if (bits < bestBits) { bestBits = bits; bestK = k; }
    }
    if (bestK === -1) { blocks.push([a, b]); return; }
    rec(a, bestK, depth - 1);
    rec(bestK, b, depth - 1);
  };
  rec(0, S, MAX_SPLIT_DEPTH);
  if (blocks.length === 1) return null;
  const w = new BitWriter();
  for (let bi = 0; bi < blocks.length; bi++) {
    const [aSeg, bSeg] = blocks[bi];
    const aTok = aSeg * SEG_TOKENS;
    const bTok = Math.min(n, bSeg * SEG_TOKENS);
    const btokens = tokens.subarray(aTok, bTok);
    const { litLens, distLens } = cost(aSeg, bSeg);
    emitBlockInto(w, btokens, litLens, distLens, bi === blocks.length - 1);
  }
  return w.finish();
}
// Emit `tokens` as a single dynamic block, or as split blocks if that is smaller.
function emitBest(tokens, litLens, distLens) {
  const single = emitDynamic(tokens, litLens, distLens);
  const split = emitSplit(tokens);
  if (split !== null && split.length < single.length) return split;
  return single;
}
function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}
function zlibWrap(deflateBytes, raw) {
  const out = new Uint8Array(2 + deflateBytes.length + 4);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(deflateBytes, 2);
  const ad = adler32(raw);
  out[out.length - 4] = (ad >>> 24) & 0xff;
  out[out.length - 3] = (ad >>> 16) & 0xff;
  out[out.length - 2] = (ad >>> 8) & 0xff;
  out[out.length - 1] = ad & 0xff;
  return out;
}
function tokenFrequencies(tokens) {
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(32).fill(0);
  for (const tok of tokens) {
    if (tok < 256) litFreq[tok]++;
    else {
      litFreq[lenSym(tok >> 16)]++;
      distFreq[distSym(tok & 0xffff)]++;
    }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}
function costsFromLengths(litLens, distLens) {
  const fixedLit = fixedLitCost();
  const fixedDist = fixedDistCost();
  const litCost = new Int32Array(288);
  const distCost = new Int32Array(32);
  for (let s = 0; s < 288; s++) litCost[s] = litLens[s] > 0 ? litLens[s] : fixedLit[s];
  for (let s = 0; s < 32; s++) distCost[s] = distLens[s] > 0 ? distLens[s] : fixedDist[s];
  return { litCost, distCost };
}

// ---------- WASM parse ----------
const wasmInstance = new WebAssembly.Instance(
  new WebAssembly.Module(readFileSync(new URL('./deflate.wasm', import.meta.url))),
  { env: { abort() { throw new Error('wasm abort'); } } },
);
const wasm = wasmInstance.exports;
const wasmMem = wasm.memory;
function wasmLayout(len) {
  const align4 = (x) => (x + 3) & ~3;
  // The module's static data (its StaticArray tables) lives at linear-memory
  // offsets 12..~810, so the layout starts at 65536, safely above it.
  const inPtr = 65536;
  const hashPtr = align4(inPtr + len);
  const prevPtr = hashPtr + 4 * 32768;
  const treeRootPtr = prevPtr + 4 * (len + 1);
  const leftPtr = treeRootPtr + 4 * 32768;
  const rightPtr = leftPtr + 4 * (len + 1);
  const costPtr = rightPtr + 4 * (len + 1);
  const choicePtr = costPtr + 4 * (len + 1);
  const scratchPtr = choicePtr + 4 * (len + 1);
  const tablesPtr = scratchPtr + 2472;
  const tokensPtr = tablesPtr + 4 * (259 + 32769);
  const litCostPtr = tokensPtr + 4 * (len + 1);
  const distCostPtr = litCostPtr + 4 * 288;
  const total = distCostPtr + 4 * 32;
  return { inPtr, hashPtr, prevPtr, treeRootPtr, leftPtr, rightPtr, costPtr, choicePtr, scratchPtr, tablesPtr, tokensPtr, litCostPtr, distCostPtr, total };
}
function parseTokens(data, litCost, distCost, maxChain, breakAt, useHash4, useBT) {
  const len = data.length;
  const L = wasmLayout(len);
  const pages = Math.ceil((L.total + 65536) / 65536);
  const cur = wasmMem.buffer.byteLength / 65536;
  if (pages > cur) wasmMem.grow(pages - cur);
  const u8 = new Uint8Array(wasmMem.buffer);
  const i32 = new Int32Array(wasmMem.buffer);
  u8.set(data, L.inPtr);
  i32.fill(-1, L.hashPtr >> 2, (L.hashPtr >> 2) + 32768);
  i32.fill(-1, L.treeRootPtr >> 2, (L.treeRootPtr >> 2) + 32768);
  i32.set(litCost, L.litCostPtr >> 2);
  i32.set(distCost, L.distCostPtr >> 2);
  const count = wasm.parse(L.inPtr, len, L.litCostPtr, L.distCostPtr, L.hashPtr, L.prevPtr, L.treeRootPtr, L.leftPtr, L.rightPtr, L.costPtr, L.choicePtr, L.scratchPtr, L.tablesPtr, L.tokensPtr, maxChain, breakAt, useHash4, useBT);
  return new Int32Array(wasmMem.buffer.slice(L.tokensPtr, L.tokensPtr + count * 4));
}
// Optimal deflate: parse with fixed-Huffman costs, rebuild the Huffman lengths
// from the parse's frequencies, re-parse with those costs, emit one dynamic
// block. Returns raw deflate bytes (no zlib wrapper).
function deflateOptimal(data, useHash4) {
  let litCost = fixedLitCost();
  let distCost = fixedDistCost();
  let tokens = null;
  const fullChain = useHash4 ? 1024 : 512;
  const fullBreak = useHash4 ? 128 : 192;
  let bestTokens = null, bestLitLens = null, bestDistLens = null, bestSize = Infinity;
  for (let it = 0; it < 2; it++) {
    tokens = parseTokens(data, litCost, distCost, it === 0 ? 128 : fullChain, it === 0 ? 128 : fullBreak, useHash4 ? 1 : 0, it === 0 ? 0 : 1);
    const { litFreq, distFreq } = tokenFrequencies(tokens);
    const litLens = huffmanLengths(litFreq, 15);
    const distLens = huffmanLengths(distFreq, 15);
    fixDistLens(distLens, distFreq);
    if (it === 0) {
      const c = costsFromLengths(litLens, distLens);
      litCost = c.litCost; distCost = c.distCost;
    } else {
      bestTokens = tokens; bestLitLens = litLens; bestDistLens = distLens;
      bestSize = emitDynamic(tokens, litLens, distLens).length;
    }
  }
  // Third pass (chain 256) for the small streams only: keep it only if it
  // compresses smaller than the second pass.
  if (data.length < 1000000) {
    const c = costsFromLengths(bestLitLens, bestDistLens);
    const tokens3 = parseTokens(data, c.litCost, c.distCost, 256, fullBreak, useHash4 ? 1 : 0, 1);
    const { litFreq, distFreq } = tokenFrequencies(tokens3);
    const litLens3 = huffmanLengths(litFreq, 15);
    const distLens3 = huffmanLengths(distFreq, 15);
    fixDistLens(distLens3, distFreq);
    const size3 = emitDynamic(tokens3, litLens3, distLens3).length;
    if (size3 < bestSize) { bestTokens = tokens3; bestLitLens = litLens3; bestDistLens = distLens3; }
  }
  return emitBest(bestTokens, bestLitLens, bestDistLens);
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { rgba, width, height } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  let best = null;
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    let formBest = null;
    for (const choice of form.filters) {
      if (choice === 'brute') continue;
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const size = deflateSync(data, { level: 6, memLevel: 9 }).length + chunks + 25 + 12;
      if (formBest === null || size < formBest.size) formBest = { form, choice, data, size };
    }
    if (formBest !== null && (formBest.choice === 'minsum' || formBest.choice === 'pairs')) {
      const data = filtered(form.samples, width, height, form.bpp, 'brute');
      const size = deflateSync(data, { level: 6, memLevel: 9 }).length + chunks + 25 + 12;
      if (size < formBest.size) formBest = { form, choice: 'brute', data, size };
    }
    if (formBest !== null && (best === null || formBest.size < best.size)) best = formBest;
  }
  // Opaque RGB (rich text) keeps the 3-byte hash; every other winning form
  // (palette, grey, grey+alpha, RGBA) takes the 4-byte hash.
  const useHash4 = best.form.colourType !== 2;
  let idat;
  try {
    const opt = zlibWrap(deflateOptimal(best.data, useHash4), best.data);
    const z6idat = best.size - chunkBytes(best.form) - 37;
    if (opt.length <= z6idat) idat = opt;
    else {
      const z9 = deflateSync(best.data, { level: 9, memLevel: 9 });
      idat = opt.length <= z9.length ? opt : z9;
    }
  } catch {
    idat = deflateSync(best.data, { level: 9, memLevel: 9 });
  }
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), pngOf(chunks));
}
