// png-squeeze: lossless PNG re-encoder.
// Own implementation: decodes the input PNG, picks the narrowest faithful
// colour type (palette / grey / grey+alpha / RGB / RGBA), chooses a PNG row
// filter per row by a compressibility estimate, and compresses with a
// from-scratch DEFLATE encoder (lazy longest-match search over hash chains,
// per-block dynamic Huffman codes built from real symbol frequencies).
// Deterministic: all search budgets are fixed counts, no clock is read.
import { inflateSync } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync, copyFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- checksums ----------
const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c;
}
function crc32(buf, start, end) {
  let c = 0xffffffff;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function adler32(buf) {
  let a = 1, b = 0;
  const n = buf.length;
  let i = 0;
  while (i < n) {
    const end = Math.min(i + 5552, n);
    for (; i < end; i++) { a += buf[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------- PNG decoding ----------
const PNG_SIG = [137, 80, 78, 71, 13, 10, 26, 10];
function readU32(buf, off) {
  return ((buf[off] << 24) | (buf[off + 1] << 16) | (buf[off + 2] << 8) | buf[off + 3]) >>> 0;
}
// Decode any bit-depth-8, non-interlaced PNG into RGBA pixels.
function decodePng(buf) {
  for (let i = 0; i < 8; i++) if (buf[i] !== PNG_SIG[i]) throw new Error('bad PNG signature');
  let off = 8;
  let width = 0, height = 0, bitDepth = 0, colorType = 0;
  let palette = null, trns = null;
  const idat = [];
  while (off + 8 <= buf.length) {
    const len = readU32(buf, off);
    const type = String.fromCharCode(buf[off + 4], buf[off + 5], buf[off + 6], buf[off + 7]);
    const dataStart = off + 8;
    const dataEnd = dataStart + len;
    if (dataEnd + 4 > buf.length) throw new Error('truncated chunk');
    if (type === 'IHDR') {
      width = readU32(buf, dataStart); height = readU32(buf, dataStart + 4);
      bitDepth = buf[dataStart + 8]; colorType = buf[dataStart + 9];
      if (bitDepth !== 8 || buf[dataStart + 12] !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') {
      palette = buf.subarray(dataStart, dataEnd);
    } else if (type === 'tRNS') {
      trns = buf.subarray(dataStart, dataEnd);
    } else if (type === 'IDAT') {
      idat.push(buf.subarray(dataStart, dataEnd));
    } else if (type === 'IEND') {
      break;
    }
    off = dataEnd + 4;
  }
  const channels = colorType === 0 ? 1 : colorType === 2 ? 3 : colorType === 3 ? 1 : colorType === 4 ? 2 : colorType === 6 ? 4 : 0;
  if (!channels || !width || !height) throw new Error('missing IHDR');
  const total = idat.reduce((s, c) => s + c.length, 0);
  const z = new Uint8Array(total);
  let p = 0;
  for (const c of idat) { z.set(c, p); p += c.length; }
  const raw = inflateSync(z);
  const stride = width * channels;
  const rgba = new Uint8Array(width * height * 4);
  let src = 0;
  const prev = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const filter = raw[src++];
    const row = raw.subarray(src, src + stride);
    src += stride;
    const bpp = channels;
    const cur = new Uint8Array(stride);
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev[i];
      const c = i >= bpp ? prev[i - bpp] : 0;
      const v = row[i];
      let r;
      if (filter === 0) r = v;
      else if (filter === 1) r = v + a;
      else if (filter === 2) r = v + b;
      else if (filter === 3) r = v + ((a + b) >> 1);
      else if (filter === 4) {
        const pa = Math.abs(b - c), pb = Math.abs(a - c), pc = Math.abs(a + b - 2 * c);
        r = v + (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
      } else throw new Error('bad filter');
      cur[i] = r & 0xff;
    }
    prev.set(cur);
    for (let x = 0; x < width; x++) {
      const si = y * width * 4 + x * 4;
      const ci = x * channels;
      if (colorType === 6) {
        rgba[si] = cur[ci]; rgba[si + 1] = cur[ci + 1]; rgba[si + 2] = cur[ci + 2]; rgba[si + 3] = cur[ci + 3];
      } else if (colorType === 2) {
        rgba[si] = cur[ci]; rgba[si + 1] = cur[ci + 1]; rgba[si + 2] = cur[ci + 2]; rgba[si + 3] = 255;
      } else if (colorType === 0) {
        rgba[si] = cur[ci]; rgba[si + 1] = cur[ci]; rgba[si + 2] = cur[ci]; rgba[si + 3] = 255;
      } else if (colorType === 4) {
        rgba[si] = cur[ci]; rgba[si + 1] = cur[ci]; rgba[si + 2] = cur[ci]; rgba[si + 3] = cur[ci + 1];
      } else if (colorType === 3) {
        const pi = cur[ci] * 3;
        rgba[si] = palette[pi]; rgba[si + 1] = palette[pi + 1]; rgba[si + 2] = palette[pi + 2];
        rgba[si + 3] = trns && cur[ci] < trns.length ? trns[cur[ci]] : 255;
      }
    }
  }
  return { width, height, rgba };
}

// ---------- analysis + representation ----------
// Returns { colorType, bpp, palette, trns, rows } where rows is the raw
// (unfiltered) pixel data in the chosen representation, one row per entry.
function analyse(rgba, width, height) {
  const n = width * height;
  let grey = true, opaque = true;
  const counts = new Map();
  for (let i = 0; i < n; i++) {
    const r = rgba[i * 4], g = rgba[i * 4 + 1], b = rgba[i * 4 + 2], a = rgba[i * 4 + 3];
    if (r !== g || g !== b) grey = false;
    if (a !== 255) opaque = false;
    const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
    counts.set(key, (counts.get(key) || 0) + 1);
    if (counts.size > 256) break;
  }
  const fullCounts = counts.size <= 256;
  if (!fullCounts) {
    // recount not needed: distinct > 256, but grey/opaque flags may be stale
    // because we stopped early; recompute them in a cheap second pass.
    grey = true; opaque = true;
    for (let i = 0; i < n; i++) {
      const r = rgba[i * 4], g = rgba[i * 4 + 1], b = rgba[i * 4 + 2], a = rgba[i * 4 + 3];
      if (r !== g || g !== b) grey = false;
      if (a !== 255) opaque = false;
    }
  }
  const rows = [];
  if (fullCounts) {
    // Palette, ordered as a greedy nearest-colour chain starting from the
    // most frequent colour: neighbouring palette indices then hold similar
    // colours, so row filters and match search compress far better than
    // with frequency order (worth ~40% on photo-like palette images).
    const sorted = [...counts.entries()].sort((x, y) => (y[1] - x[1]) || (x[0] - y[0]));
    const ordered = [sorted[0]];
    const rest = sorted.slice(1);
    const cd = (a, b) => {
      const dr = ((a >>> 24) & 0xff) - ((b >>> 24) & 0xff);
      const dg = ((a >>> 16) & 0xff) - ((b >>> 16) & 0xff);
      const db = ((a >>> 8) & 0xff) - ((b >>> 8) & 0xff);
      const da = (a & 0xff) - (b & 0xff);
      return dr * dr + dg * dg + db * db + da * da;
    };
    while (rest.length) {
      const last = ordered[ordered.length - 1][0];
      let bi = 0, bd = Infinity;
      for (let i = 0; i < rest.length; i++) {
        const d = cd(last, rest[i][0]);
        if (d < bd) { bd = d; bi = i; }
      }
      ordered.push(rest.splice(bi, 1)[0]);
    }
    const entries = ordered;
    const indexOf = new Map();
    const palette = new Uint8Array(entries.length * 3);
    const trns = new Uint8Array(entries.length);
    let needTrns = false;
    for (let k = 0; k < entries.length; k++) {
      const key = entries[k][0];
      indexOf.set(key, k);
      palette[k * 3] = (key >>> 24) & 0xff;
      palette[k * 3 + 1] = (key >>> 16) & 0xff;
      palette[k * 3 + 2] = (key >>> 8) & 0xff;
      trns[k] = key & 0xff;
      if (trns[k] !== 255) needTrns = true;
    }
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width);
      for (let x = 0; x < width; x++) {
        const i = (y * width + x) * 4;
        const key = ((rgba[i] << 24) | (rgba[i + 1] << 16) | (rgba[i + 2] << 8) | rgba[i + 3]) >>> 0;
        row[x] = indexOf.get(key);
      }
      rows.push(row);
    }
    const rep = { colorType: 3, bpp: 1, palette, trns: needTrns ? trns : null, rows };
    // Alternative representations, ranked cheaply by the caller:
    // (a) frequency-order palette (same colours, plain frequency index
    // order) — the greedy chain is usually better, but not always;
    // (b) plain grey rows when the image is grey — same byte count as
    // palette indices, no PLTE chunk, and filters see real luminance.
    const alts = [];
    const indexOfF = new Map();
    const paletteF = new Uint8Array(entries.length * 3);
    const trnsF = new Uint8Array(entries.length);
    let needTrnsF = false;
    for (let k = 0; k < sorted.length; k++) {
      const key = sorted[k][0];
      indexOfF.set(key, k);
      paletteF[k * 3] = (key >>> 24) & 0xff;
      paletteF[k * 3 + 1] = (key >>> 16) & 0xff;
      paletteF[k * 3 + 2] = (key >>> 8) & 0xff;
      trnsF[k] = key & 0xff;
      if (trnsF[k] !== 255) needTrnsF = true;
    }
    const rowsF = [];
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width);
      for (let x = 0; x < width; x++) {
        const i = (y * width + x) * 4;
        const key = ((rgba[i] << 24) | (rgba[i + 1] << 16) | (rgba[i + 2] << 8) | rgba[i + 3]) >>> 0;
        row[x] = indexOfF.get(key);
      }
      rowsF.push(row);
    }
    alts.push({ colorType: 3, bpp: 1, palette: paletteF, trns: needTrnsF ? trnsF : null, rows: rowsF });
    if (grey) {
      const rowsG = [];
      for (let y = 0; y < height; y++) {
        const row = new Uint8Array(width);
        for (let x = 0; x < width; x++) row[x] = rgba[(y * width + x) * 4];
        rowsG.push(row);
      }
      alts.push({ colorType: 0, bpp: 1, palette: null, trns: null, rows: rowsG });
    }
    rep.alts = alts;
    return rep;
  }
  if (grey && opaque) {
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width);
      for (let x = 0; x < width; x++) row[x] = rgba[(y * width + x) * 4];
      rows.push(row);
    }
    return { colorType: 0, bpp: 1, palette: null, trns: null, rows };
  }
  if (grey) {
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width * 2);
      for (let x = 0; x < width; x++) {
        const i = (y * width + x) * 4;
        row[x * 2] = rgba[i]; row[x * 2 + 1] = rgba[i + 3];
      }
      rows.push(row);
    }
    return { colorType: 4, bpp: 2, palette: null, trns: null, rows };
  }
  if (opaque) {
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width * 3);
      for (let x = 0; x < width; x++) {
        const i = (y * width + x) * 4;
        row[x * 3] = rgba[i]; row[x * 3 + 1] = rgba[i + 1]; row[x * 3 + 2] = rgba[i + 2];
      }
      rows.push(row);
    }
    return { colorType: 2, bpp: 3, palette: null, trns: null, rows };
  }
  for (let y = 0; y < height; y++) {
    rows.push(rgba.subarray(y * width * 4, (y + 1) * width * 4));
  }
  return { colorType: 6, bpp: 4, palette: null, trns: null, rows };
}

// ---------- row filtering ----------
// Per row, try all five filters and keep the one whose filtered bytes look
// most compressible. Two estimates are supported: 'sad' (sum of absolute
// signed-byte values) and 'ent' (the row's zero-order entropy in bits).
const LOG2TAB = new Float64Array(8193);
for (let i = 1; i < 8193; i++) LOG2TAB[i] = Math.log2(i);
function filterRowInto(cur, prev, bpp, rowLen, f, scratch) {
  for (let i = 0; i < rowLen; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev[i];
    const c = i >= bpp ? prev[i - bpp] : 0;
    let v;
    if (f === 0) v = cur[i];
    else if (f === 1) v = cur[i] - a;
    else if (f === 2) v = cur[i] - b;
    else if (f === 3) v = cur[i] - ((a + b) >> 1);
    else {
      const pa = Math.abs(b - c), pb = Math.abs(a - c), pc = Math.abs(a + b - 2 * c);
      v = cur[i] - (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
    }
    scratch[i] = v & 0xff;
  }
}
function filterRows(rep, width, height, mode) {
  const bpp = rep.bpp;
  const rowLen = width * bpp;
  const out = new Uint8Array(height * (rowLen + 1));
  const scratch = new Uint8Array(rowLen);
  const prev = new Uint8Array(rowLen);
  const hist = new Int32Array(256);
  let outPos = 0;
  for (let y = 0; y < height; y++) {
    const cur = rep.rows[y];
    let bestF = 0, bestScore = Infinity;
    for (let f = 0; f < 5; f++) {
      filterRowInto(cur, prev, bpp, rowLen, f, scratch);
      let score;
      if (mode === 'ent') {
        hist.fill(0);
        for (let i = 0; i < rowLen; i++) hist[scratch[i]]++;
        score = rowLen * LOG2TAB[rowLen];
        for (let k = 0; k < 256; k++) { const h = hist[k]; if (h) score -= h * LOG2TAB[h]; }
      } else {
        score = f;
        for (let i = 0; i < rowLen; i++) {
          const s = scratch[i];
          score += s < 128 ? s : 256 - s;
        }
      }
      if (score < bestScore) {
        bestScore = score; bestF = f;
        out[outPos] = f;
        out.set(scratch, outPos + 1);
      }
    }
    prev.set(cur);
    outPos += rowLen + 1;
  }
  return out;
}
// Whole image under one fixed filter.
function filterFixed(rep, width, height, f) {
  const bpp = rep.bpp;
  const rowLen = width * bpp;
  const out = new Uint8Array(height * (rowLen + 1));
  const prev = new Uint8Array(rowLen);
  const scratch = new Uint8Array(rowLen);
  let outPos = 0;
  for (let y = 0; y < height; y++) {
    const cur = rep.rows[y];
    filterRowInto(cur, prev, bpp, rowLen, f, scratch);
    out[outPos] = f;
    out.set(scratch, outPos + 1);
    prev.set(cur);
    outPos += rowLen + 1;
  }
  return out;
}

// ---------- DEFLATE encoder (from scratch) ----------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function lengthCode(len) {
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  if (len === 258) lo = 28;
  return lo;
}
function distCode(dist) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= dist) lo = mid; else hi = mid - 1; }
  return lo;
}

// Huffman code lengths from frequencies: heap Huffman, clamp to 15 bits,
// fix any Kraft oversubscription by lengthening the rarest short codes.
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const len = new Int32Array(n);
  let used = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) used++;
  if (used === 0) { len[0] = 1; return len; }
  if (used === 1) {
    for (let i = 0; i < n; i++) if (freq[i] > 0) len[i] = 1;
    for (let i = 0; i < n; i++) if (freq[i] === 0) { len[i] = 1; break; }
    return len;
  }
  // Heap of tree nodes: [weight, symbol-or-node]. Leaves carry symbol >= 0.
  const heapW = [];
  const heapS = [];
  const heapL = []; // left child node index or -1
  const heapR = [];
  const nodesW = [];
  const nodesSym = [];
  const nodesLeft = [];
  const nodesRight = [];
  function pushNode(w, sym, l, r) {
    const id = nodesW.length;
    nodesW.push(w); nodesSym.push(sym); nodesLeft.push(l); nodesRight.push(r);
    heapW.push(w); heapS.push(id);
    let i = heapW.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heapW[p] <= heapW[i]) break;
      const tw = heapW[p]; heapW[p] = heapW[i]; heapW[i] = tw;
      const ts = heapS[p]; heapS[p] = heapS[i]; heapS[i] = ts;
      i = p;
    }
    return id;
  }
  function popNode() {
    const top = heapS[0];
    const lastW = heapW.pop(), lastS = heapS.pop();
    if (heapW.length > 0) {
      heapW[0] = lastW; heapS[0] = lastS;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heapW.length && heapW[l] < heapW[m]) m = l;
        if (r < heapW.length && heapW[r] < heapW[m]) m = r;
        if (m === i) break;
        const tw = heapW[m]; heapW[m] = heapW[i]; heapW[i] = tw;
        const ts = heapS[m]; heapS[m] = heapS[i]; heapS[i] = ts;
        i = m;
      }
    }
    return top;
  }
  for (let i = 0; i < n; i++) if (freq[i] > 0) pushNode(freq[i], i, -1, -1);
  while (heapW.length > 1) {
    const a = popNode(), b = popNode();
    pushNode(nodesW[a] + nodesW[b], -1, a, b);
  }
  const root = heapS[0];
  const stack = [[root, 0]];
  while (stack.length) {
    const [id, d] = stack.pop();
    if (nodesSym[id] >= 0) len[nodesSym[id]] = d;
    else {
      stack.push([nodesLeft[id], d + 1]);
      stack.push([nodesRight[id], d + 1]);
    }
  }
  // Reassign lengths by frequency (most frequent gets shortest length).
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  syms.sort((a, b) => freq[b] - freq[a]);
  const lens = [];
  for (const s of syms) lens.push(len[s]);
  lens.sort((a, b) => a - b);
  for (let i = 0; i < syms.length; i++) len[syms[i]] = lens[i];
  // Clamp to maxBits and fix Kraft oversubscription.
  for (let i = 0; i < n; i++) if (len[i] > maxBits) len[i] = maxBits;
  const kraft = () => {
    let s = 0;
    for (let i = 0; i < n; i++) if (len[i] > 0) s += 1 << (maxBits - len[i]);
    return s;
  };
  let guard = 0;
  while (kraft() > (1 << maxBits) && guard++ < 10000) {
    // Lengthen the rarest symbol that still has room.
    let worst = -1, worstF = Infinity;
    for (const s of syms) if (len[s] < maxBits && freq[s] < worstF) { worstF = freq[s]; worst = s; }
    if (worst < 0) break;
    len[worst]++;
  }
  // Complete the code (Kraft sum exactly 1): inflate rejects incomplete
  // literal/length and distance codes. Shortening the longest (rarest)
  // code always fits the remaining gap exactly, by divisibility.
  let guard2 = 0;
  while (kraft() < (1 << maxBits) && guard2++ < 10000) {
    let longest = -1, longestLen = 0;
    for (const s of syms) if (len[s] > longestLen) { longestLen = len[s]; longest = s; }
    if (longest < 0 || longestLen <= 1) break;
    len[longest]--;
  }
  return len;
}

function codesFromLengths(len) {
  const maxBits = 15;
  const blCount = new Int32Array(maxBits + 1);
  for (let i = 0; i < len.length; i++) if (len[i] > 0) blCount[len[i]]++;
  const codes = new Int32Array(len.length);
  const next = new Int32Array(maxBits + 1);
  let code = 0;
  for (let b = 1; b <= maxBits; b++) {
    code = (code + blCount[b - 1]) << 1;
    next[b] = code;
  }
  for (let i = 0; i < len.length; i++) {
    if (len[i] > 0) {
      // DEFLATE emits a Huffman code most-significant bit first, while the
      // bit writer packs least-significant bit first, so reverse the code's
      // bits within its length before storing it.
      let c = next[len[i]]++;
      let r = 0;
      for (let b = 0; b < len[i]; b++) { r = (r << 1) | (c & 1); c >>>= 1; }
      codes[i] = r;
    }
  }
  return codes;
}

class BitWriter {
  constructor(cap) {
    this.bytes = new Uint8Array(cap);
    this.pos = 0;
    this.bitBuf = 0;
    this.bitCnt = 0;
  }
  write(bits, len) {
    this.bitBuf |= (bits & ((1 << len) - 1)) << this.bitCnt;
    this.bitCnt += len;
    while (this.bitCnt >= 8) {
      this.bytes[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  align() {
    if (this.bitCnt > 0) {
      this.bytes[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf = 0; this.bitCnt = 0;
    }
  }
}

// Lazy longest-match tokeniser with hash chains. Fixed budgets only.
// Parallel arrays: syms (literal byte or 257+lengthCode), dists (distance or
// -1 for literals), lens (match length or 0 for literals).
function tokenize(data, syms, dists, lens, baseChain) {
  const n = data.length;
  const HASH_BITS = 15, HASH_MASK = (1 << HASH_BITS) - 1;
  const head = new Int32Array(1 << HASH_BITS).fill(-1);
  const prev = new Int32Array(n);
  let pos = 0;
  let prevLen = 0;
  const hashAt = (p) => (((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & HASH_MASK);
  const find = (p, maxLen, chainLimit) => {
    const h = hashAt(p);
    let cand = head[h];
    let best = 0, bestDist = 0;
    let chain = chainLimit;
    const limit = p > 32768 ? p - 32768 : 0;
    while (cand >= limit && cand >= 0 && chain-- > 0) {
      if (best >= 3 && data[cand + best] !== data[p + best]) { cand = prev[cand]; continue; }
      let l = 0;
      while (l < maxLen && data[cand + l] === data[p + l]) l++;
      if (l > best) {
        best = l; bestDist = p - cand;
        if (l >= maxLen) break;
      }
      cand = prev[cand];
    }
    return [best, bestDist, h];
  };
  while (pos < n) {
    if (n - pos >= 3) {
      const maxLen = Math.min(258, n - pos);
      const chainLimit = prevLen >= 32 ? Math.max(8, baseChain >> 2) : prevLen >= 8 ? Math.max(16, baseChain >> 1) : baseChain;
      const [len, dist, h] = find(pos, maxLen, chainLimit);
      prev[pos] = head[h]; head[h] = pos;
      if (len >= 3) {
        if (pos + 1 < n && n - (pos + 1) >= 3) {
          const maxLen2 = Math.min(258, n - pos - 1);
          const [len2] = find(pos + 1, maxLen2, chainLimit);
          if (len2 > len) {
            syms.push(data[pos]); dists.push(-1); lens.push(0);
            prevLen = 0;
            pos++;
            continue;
          }
        }
        const lc = lengthCode(len);
        syms.push(257 + lc); dists.push(dist); lens.push(len);
        for (let k = 1; k < len; k++) {
          const q = pos + k;
          if (n - q >= 3) {
            const hq = hashAt(q);
            prev[q] = head[hq]; head[hq] = q;
          }
        }
        prevLen = len;
        pos += len;
        continue;
      }
      syms.push(data[pos]); dists.push(-1); lens.push(0);
      prevLen = 0;
      pos++;
    } else {
      syms.push(data[pos]); dists.push(-1); lens.push(0);
      prevLen = 0;
      pos++;
    }
  }
}

// Encode one block's tokens with dynamic Huffman codes.
function encodeBlock(bw, syms, dists, lens, from, to, last) {
  const litFreq = new Int32Array(286);
  const distFreq = new Int32Array(30);
  for (let i = from; i < to; i++) {
    litFreq[syms[i]]++;
    if (dists[i] >= 0) distFreq[distCode(dists[i])]++;
  }
  litFreq[256]++;
  const litLen = buildLengths(litFreq, 15);
  const distLen = buildLengths(distFreq, 15);
  let hlit = 286;
  while (hlit > 257 && litFreq[hlit - 1] === 0 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distFreq[hdist - 1] === 0 && distLen[hdist - 1] === 0) hdist--;
  const litCode = codesFromLengths(litLen);
  const distCodeArr = codesFromLengths(distLen);
  // RLE the combined code-length sequence.
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const clFreq = new Int32Array(19);
  const items = [];
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); items.push([18, take]); clFreq[18]++; r -= take; }
      if (r >= 3) { items.push([17, r]); clFreq[17]++; r = 0; }
      while (r-- > 0) { items.push([0, 0]); clFreq[0]++; }
    } else {
      items.push([v, 0]); clFreq[v]++;
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); items.push([16, take]); clFreq[16]++; r -= take; }
      while (r-- > 0) { items.push([v, 0]); clFreq[v]++; }
    }
    i += run;
  }
  const clLen = buildLengths(clFreq, 7);
  const clCode = codesFromLengths(clLen);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  bw.write(last ? 1 : 0, 1);
  bw.write(2, 2); // dynamic Huffman
  bw.write(hlit - 257, 5);
  bw.write(hdist - 1, 5);
  bw.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.write(clLen[CL_ORDER[k]], 3);
  for (const [sym, extra] of items) {
    bw.write(clCode[sym], clLen[sym]);
    if (sym === 16) bw.write(extra - 3, 2);
    else if (sym === 17) bw.write(extra - 3, 3);
    else if (sym === 18) bw.write(extra - 11, 7);
  }
  for (let t = from; t < to; t++) {
    const s = syms[t];
    bw.write(litCode[s], litLen[s]);
    if (s >= 257) {
      const lc = s - 257;
      bw.write(lens[t] - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = distCode(dists[t]);
      bw.write(distCodeArr[dc], distLen[dc]);
      bw.write(dists[t] - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  bw.write(litCode[256], litLen[256]);
}

// DEFLATE stream for the whole input, split into blocks of tokens.
function deflateRaw(data, baseChain) {
  const syms = [], dists = [], lens = [];
  tokenize(data, syms, dists, lens, baseChain);
  const bw = new BitWriter(data.length + 65536);
  const BLOCK_TOKENS = 32768;
  for (let from = 0; from < syms.length || from === 0; from += BLOCK_TOKENS) {
    const to = Math.min(syms.length, from + BLOCK_TOKENS);
    const last = to >= syms.length;
    encodeBlock(bw, syms, dists, lens, from, to, last);
    if (last) break;
  }
  bw.align();
  return bw.bytes.subarray(0, bw.pos);
}

function zlibWrap(rawDeflate, data) {
  const out = new Uint8Array(rawDeflate.length + 6);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(rawDeflate, 2);
  const ad = adler32(data);
  const p = 2 + rawDeflate.length;
  out[p] = (ad >>> 24) & 0xff; out[p + 1] = (ad >>> 16) & 0xff;
  out[p + 2] = (ad >>> 8) & 0xff; out[p + 3] = ad & 0xff;
  return out;
}

// ---------- PNG writing ----------
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  out[0] = (data.length >>> 24) & 0xff; out[1] = (data.length >>> 16) & 0xff;
  out[2] = (data.length >>> 8) & 0xff; out[3] = data.length & 0xff;
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  const c = crc32(out, 4, 8 + data.length);
  const p = 8 + data.length;
  out[p] = (c >>> 24) & 0xff; out[p + 1] = (c >>> 16) & 0xff;
  out[p + 2] = (c >>> 8) & 0xff; out[p + 3] = c & 0xff;
  return out;
}

function encodePng(rep, width, height) {
  // Try several filter strategies and keep the smallest by real encoding:
  // rank with a mid-strength search, then re-encode the winner at full
  // strength. Fixed counts only, so the choice is deterministic.
  const candidates = [
    filterRows(rep, width, height, 'ent'),
    filterFixed(rep, width, height, 0),
    filterFixed(rep, width, height, 4),
  ];
  // Cheaply rank the remaining fixed filters and promote the best one into
  // the main ranking: a fixed filter occasionally wins outright (e.g. Up on
  // photo-like palette images), and the cheap rank only decides among
  // filtered data, where it is reliable.
  let extraBest = null, extraLen = Infinity;
  for (const f of [1, 2, 3]) {
    const filt = filterFixed(rep, width, height, f);
    const raw = deflateRaw(filt, 128);
    if (raw.length < extraLen) { extraLen = raw.length; extraBest = filt; }
  }
  candidates.push(extraBest);
  let best = null, bestLen = Infinity;
  for (const filt of candidates) {
    const raw = deflateRaw(filt, 128);
    if (raw.length < bestLen) { bestLen = raw.length; best = filt; }
  }
  const filtered = best;
  const z = zlibWrap(deflateRaw(filtered, 4096), filtered);
  const ihdr = new Uint8Array(13);
  ihdr[0] = (width >>> 24) & 0xff; ihdr[1] = (width >>> 16) & 0xff;
  ihdr[2] = (width >>> 8) & 0xff; ihdr[3] = width & 0xff;
  ihdr[4] = (height >>> 24) & 0xff; ihdr[5] = (height >>> 16) & 0xff;
  ihdr[6] = (height >>> 8) & 0xff; ihdr[7] = height & 0xff;
  ihdr[8] = 8; ihdr[9] = rep.colorType; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  const parts = [new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr)];
  if (rep.palette) parts.push(chunk('PLTE', rep.palette));
  if (rep.trns) parts.push(chunk('tRNS', rep.trns));
  parts.push(chunk('IDAT', z));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let p = 0;
  for (const part of parts) { out.set(part, p); p += part.length; }
  return out;
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const inPath = join(I, id, 'image.png');
  const outDir = join(O, id);
  mkdirSync(outDir, { recursive: true });
  const outPath = join(outDir, 'image.png');
  let done = false;
  try {
    const input = readFileSync(inPath);
    const image = decodePng(new Uint8Array(input));
    const rep = analyse(image.rgba, image.width, image.height);
    let bestRep = rep;
    if (rep.alts) {
      let bestScore = Infinity;
      for (const cand of [rep, ...rep.alts]) {
        const filt = filterRows(cand, image.width, image.height, 'ent');
        const s = deflateRaw(filt, 128).length;
        if (s < bestScore) { bestScore = s; bestRep = cand; }
      }
    }
    const encoded = encodePng(bestRep, image.width, image.height);
    // Self-check: decode what we wrote and compare every pixel channel.
    const back = decodePng(encoded);
    let ok = back.width === image.width && back.height === image.height;
    if (ok) {
      for (let i = 0; i < image.rgba.length; i++) {
        if (back.rgba[i] !== image.rgba[i]) { ok = false; break; }
      }
    }
    if (ok && encoded.length <= 4194304) {
      writeFileSync(outPath, encoded);
      done = true;
    }
  } catch (e) {
    done = false;
  }
  if (!done) {
    // Safety net: the input itself is a valid exact PNG.
    copyFileSync(inPath, outPath);
  }
}

