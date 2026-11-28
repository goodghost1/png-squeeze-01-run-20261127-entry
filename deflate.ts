// deflate.ts — optimal-parsing (shortest-path) LZ77 for DEFLATE, AssemblyScript.
// Written in-session for the png-squeeze-01 bounty. Raw pointers into the module's
// memory; the JS side lays out buffers and passes every pointer. No heap use, so it
// compiles with --runtime stub and stays tiny.
//
// parse(): shortest-path DP over the input. At each position it considers the literal
// and, for a ladder of lengths, the cheapest distance achieving at least that length
// (found by walking the hash chain, most-recent-first, so the first candidate to reach
// a length holds the smallest distance for it). Costs are integer bit counts from the
// caller (fixed-Huffman costs on iteration 0, dynamic-Huffman lengths afterwards),
// INCLUDING the length/distance extra bits, via precomputed per-length and
// per-distance cost tables. Backtracks into a token array: literal 0..255, match
// (len << 16) | dist.
//
// The JS side owns: frequencies, length-limited Huffman lengths, the dynamic-header
// RLE, and the bit writer. This module only finds the optimal parse.

const HASH_BITS: i32 = 15;
const HASH_SIZE: i32 = 1 << HASH_BITS;
const HASH_MASK: i32 = HASH_SIZE - 1;
const MAX_CHAIN: i32 = 1024;
const MIN_MATCH: i32 = 3;
const MAX_MATCH: i32 = 258;
const MAX_DIST: i32 = 32768;
const INF: i32 = 0x3fffffff;

// RFC 1951 length symbols 257..285: base length and extra bits. Note symbol 284
// covers 227..257 (not 227..258): length 258 is symbol 285 alone.
const LEN_BASE: StaticArray<i32> = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA: StaticArray<i32> = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// RFC 1951 distance symbols 0..29: base distance and extra bits.
const DIST_BASE: StaticArray<i32> = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA: StaticArray<i32> = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Lengths the DP tries, besides the literal and the longest match: dense at
// short lengths, where landing on the exact position a good match starts
// matters most, sparser at long lengths (where adjacent lengths cost the
// same token, so only the landing position differs).
const LADDER: StaticArray<i32> = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 28, 32, 40, 48, 64, 96, 128, 192, 258];
const LADDER_LEN: i32 = 27;

function lenSym(len: i32): i32 {
  // Symbol for a match length (257..285). A symbol's max is its base plus its extra
  // range, capped at the next symbol's base minus one (so 258 lands on 285, not 284).
  for (let s: i32 = 0; s < 29; s++) {
    const base: i32 = LEN_BASE[s];
    let max: i32 = base + (LEN_EXTRA[s] == 0 ? 0 : (1 << LEN_EXTRA[s]) - 1);
    if (s < 28 && max >= LEN_BASE[s + 1]) max = LEN_BASE[s + 1] - 1;
    if (len <= max) return 257 + s;
  }
  return 285;
}

function distSym(dist: i32): i32 {
  for (let s: i32 = 0; s < 30; s++) {
    const base: i32 = DIST_BASE[s];
    let max: i32 = base + (DIST_EXTRA[s] == 0 ? 0 : (1 << DIST_EXTRA[s]) - 1);
    if (s < 29 && max >= DIST_BASE[s + 1]) max = DIST_BASE[s + 1] - 1;
    if (dist <= max) return s;
  }
  return 29;
}

function hash3(p: usize): i32 {
  // Fibonacci (multiplicative) hash of the 3 bytes: the low 15 bits of the
  // 32-bit product spread the input well, so a chain holds few false positives
  // and the walk reaches the real matches.
  const b0: i32 = load<u8>(p);
  const b1: i32 = load<u8>(p + 1);
  const b2: i32 = load<u8>(p + 2);
  const v: i32 = (b0 << 16) | (b1 << 8) | b2;
  return (i32((<u32>v * 2654435761) >>> 17)) & HASH_MASK;
}

function hash4(p: usize): i32 {
  // Fibonacci (multiplicative) hash of 4 bytes: the low 15 bits of the
  // 32-bit product. A 4-byte hash keeps each chain short (only positions
  // sharing 4 bytes), so a long walk is cheap and the chain cap can be
  // large. Length-3 matches are not found (they save only a few bits each);
  // the DP bridges those spots with literals.
  const v: i32 = load<u32>(p);
  return (i32((<u32>v * 2654435761) >>> 17)) & HASH_MASK;
}

// Match length of data[a..] vs data[b..], capped at cap. Compares 4 bytes at a time
// (only while both reads stay inside the input, so a match is never over-extended).
function matchLen(data: usize, a: i32, b: i32, cap: i32, n: i32): i32 {
  let l: i32 = 0;
  const maxA: i32 = n - a;
  if (cap > maxA) cap = maxA;
  while (l + 4 <= cap && b + l + 4 <= n) {
    if (load<u32>(data + <usize>(a + l)) != load<u32>(data + <usize>(b + l))) break;
    l += 4;
  }
  while (l < cap && load<u8>(data + <usize>(a + l)) == load<u8>(data + <usize>(b + l))) l++;
  return l;
}

// Compare the suffixes at a and b (a is the current position, b a tree node).
// Returns (ml << 1) | dir, where ml is the match length capped at cap and
// dir is 0 when suffix a sorts before suffix b (go left) and 1 otherwise
// (go right). Reads never go past the end of the input: the u32 loop only
// runs while both reads stay inside, then bytes finish the job. When one
// suffix ends first it is the smaller one (a prefix sorts before its
// extension); when ml reaches cap the suffixes are equal so far and dir is
// arbitrarily 1.
function cmpSuffix(data: usize, a: i32, b: i32, cap: i32, n: i32): i32 {
  let l: i32 = 0;
  while (l + 4 <= cap && a + l + 4 <= n && b + l + 4 <= n) {
    if (load<u32>(data + <usize>(a + l)) != load<u32>(data + <usize>(b + l))) break;
    l += 4;
  }
  while (l < cap && a + l < n && b + l < n) {
    if (load<u8>(data + <usize>(a + l)) != load<u8>(data + <usize>(b + l))) break;
    l++;
  }
  let dir: i32 = 1;
  if (l < cap) {
    if (a + l >= n) dir = 0;
    else if (b + l >= n) dir = 1;
    else dir = load<u8>(data + <usize>(a + l)) < load<u8>(data + <usize>(b + l)) ? 0 : 1;
  }
  return (l << 1) | dir;
}

// Cap on binary-tree node visits per position (LZMA's BT3 cut value is 32).
const BT_VISITS: i32 = 32;

// Zero `len` bytes at `ptr`.
export function fillZero(ptr: usize, len: i32): void {
  for (let i: i32 = 0; i < len; i++) store<u8>(ptr + <usize>i, 0);
}

// Shortest-path parse.
//   inPtr: input bytes, len: input length. IMPORTANT: every buffer the caller
//   lays out must start above the module's static data (the StaticArray tables
//   live at linear-memory offsets 12..~810). Start the layout at 65536, or the
//   input overwrites the tables and the parse reads garbage lengths/distances.
//   litCostPtr: i32[288] bit costs for literal/length symbols (0..255 literals, 257..285 lengths).
//   distCostPtr: i32[32] bit costs for distance symbols 0..29.
//   hashPtr: i32[HASH_SIZE] hash heads (set to -1 by caller), prevPtr: i32[len] chain links.
//   treeRootPtr: i32[HASH_SIZE] binary-tree roots (set to -1 by caller),
//     leftPtr/rightPtr: i32[len] tree children (set to -1 on insert; never
//     read before the node is inserted, so no pre-fill is needed).
//   costPtr: i32[len+1] DP costs, choicePtr: i32[len+1] DP choices (0 = literal,
//     else (matchLen << 16) | dist, indexed by END position).
//   scratchPtr: 2472 bytes of scratch: bestDist i32[260] (smallest distance
//     achieving each length), exactDist i32[260] (BT's smallest distance
//     achieving exactly each length), touched u8[260] flags, touchedList
//     i32[32] (the distinct lengths the BT walk touched at this position).
//   tablesPtr: scratch for the per-length (259 x i32) and per-distance (32769 x i32)
//     cost tables, built here (259 + 32769 entries).
//   tokensPtr: i32[len] output tokens.
// Returns the token count. Tokens: literal 0..255, match (len << 16) | dist.
export function parse(
  inPtr: usize, len: i32,
  litCostPtr: usize, distCostPtr: usize,
  hashPtr: usize, prevPtr: usize,
  treeRootPtr: usize, leftPtr: usize, rightPtr: usize,
  costPtr: usize, choicePtr: usize,
  scratchPtr: usize, tablesPtr: usize, tokensPtr: usize,
  maxChain: i32, breakAt: i32, useHash4: i32, useBT: i32
): i32 {
  // Per-length cost table: litCost[lenSym(l)] + LEN_EXTRA bits, for l in 0..258.
  const lenCostPtr: usize = tablesPtr;
  for (let l: i32 = 0; l <= MAX_MATCH; l++) {
    const s: i32 = lenSym(l < MIN_MATCH ? MIN_MATCH : l);
    store<i32>(lenCostPtr + <usize>(l << 2), load<i32>(litCostPtr + <usize>(s << 2)) + LEN_EXTRA[s - 257]);
  }
  // Per-distance cost table: distCost[distSym(d)] + DIST_EXTRA bits, for d in 0..32768.
  const distCostByDistPtr: usize = tablesPtr + <usize>((MAX_MATCH + 1) << 2);
  store<i32>(distCostByDistPtr, 0);
  for (let s: i32 = 0; s < 30; s++) {
    const c: i32 = load<i32>(distCostPtr + <usize>(s << 2)) + DIST_EXTRA[s];
    const from: i32 = DIST_BASE[s];
    let to: i32 = DIST_BASE[s] + (DIST_EXTRA[s] == 0 ? 0 : (1 << DIST_EXTRA[s]) - 1);
    if (to > MAX_DIST) to = MAX_DIST;
    for (let d: i32 = from; d <= to; d++) store<i32>(distCostByDistPtr + <usize>(d << 2), c);
  }

  // DP costs: 0 at position 0, infinity elsewhere.
  store<i32>(costPtr, 0);
  for (let i: i32 = 1; i <= len; i++) store<i32>(costPtr + <usize>(i << 2), INF);
  store<i32>(choicePtr, 0);

  // bestDist[l]: smallest distance achieving a match of length >= l at this position.
  // Lives in scratch memory; only entries up to the current best length are valid.
  const bestDist: usize = scratchPtr;
  // BT assist scratch: exactDist[l] (the tree walk's smallest distance
  // achieving exactly length l), touched u8 flags, touchedList i32[32].
  const exactDist: usize = scratchPtr + <usize>(260 << 2);
  const touchedFlag: usize = scratchPtr + <usize>(520 << 2);
  const touchedList: usize = scratchPtr + 2344;
  // MUST zero the touched flags once per parse call. The scratch region is
  // reused across parse calls, and its address depends on the input length,
  // so it aliases memory earlier calls used for other arrays (cost/choice/
  // tokens) — garbage 1-bytes there would make the suffix-min treat a stale
  // exactDist value as a real distance, and a false (length, distance) pair
  // would flow into bestDist and corrupt the output. (Found the hard way:
  // i006 iter1 emitted a phantom (69, dist 1) only in the full run, never
  // isolated, because fresh WASM memory is zero-filled.) bestDist needs no
  // init (the chain walk and the BT merge write every entry the ladder reads),
  // and exactDist is safe once the flags are 0 (every read is flag-gated or
  // follows a write in the same walk).
  for (let f: i32 = 0; f < 260; f++) store<u8>(touchedFlag + <usize>f, 0);

  for (let i: i32 = 0; i < len; i++) {
    const ci: i32 = load<i32>(costPtr + <usize>(i << 2));
    if (ci == INF) continue;
    const cur: i32 = load<u8>(inPtr + <usize>i);

    // Literal.
    const litC: i32 = ci + load<i32>(litCostPtr + <usize>(cur << 2));
    if (litC < load<i32>(costPtr + <usize>((i + 1) << 2))) {
      store<i32>(costPtr + <usize>((i + 1) << 2), litC);
      store<i32>(choicePtr + <usize>((i + 1) << 2), 0);
    }

    // Insert only when the hash's bytes are all inside the input. A position
    // with fewer than 3 bytes left can never be a match target for a later
    // position, so skipping its insert is free.
    if (useHash4 != 0 ? i + MIN_MATCH + 1 > len : i + MIN_MATCH > len) continue;

    // Insert position i into the hash chain, then walk it for matches.
    const h: i32 = useHash4 != 0 ? hash4(inPtr + <usize>i) : hash3(inPtr + <usize>i);
    const head: i32 = load<i32>(hashPtr + <usize>(h << 2));
    store<i32>(prevPtr + <usize>(i << 2), head);
    store<i32>(hashPtr + <usize>(h << 2), i);

    let bestLen: i32 = 0;
    let cand: i32 = head;
    let walked: i32 = 0;
    const maxLen: i32 = len - i < MAX_MATCH ? len - i : MAX_MATCH;
    while (cand >= 0 && walked < maxChain) {
      const dist: i32 = i - cand;
      if (dist > MAX_DIST) break;
      walked++;
      // Quick reject (zlib's longest_match trick): if the byte at bestLen
      // differs, this candidate cannot beat bestLen, and its distance is larger
      // than the one that already achieved bestLen, so it cannot improve any
      // bestDist entry either. Skip the full compare. Only valid while
      // bestLen < maxLen (so both reads stay inside the input).
      if (bestLen > 0 && bestLen < maxLen &&
          load<u8>(inPtr + <usize>(i + bestLen)) != load<u8>(inPtr + <usize>(cand + bestLen))) {
        cand = load<i32>(prevPtr + <usize>(cand << 2));
        continue;
      }
      const ml: i32 = matchLen(inPtr, i, cand, maxLen, len);
      if (ml > bestLen) {
        for (let l: i32 = bestLen + 1; l <= ml; l++) store<i32>(bestDist + <usize>(l << 2), dist);
        bestLen = ml;
        if (ml >= breakAt || ml >= maxLen) break;
      }
      cand = load<i32>(prevPtr + <usize>(cand << 2));
    }
    // BT assist: only when the chain gave up without a long match (bestLen <
    // breakAt) does the binary tree get a look. The tree is keyed by suffix
    // order within this hash bucket, so one root-to-leaf walk (<= BT_VISITS
    // nodes) can reach the long or near matches the chain's cap/break missed.
    // Tree candidates are collected as per-length exact minima and merged
    // into bestDist by element-wise min; the DP's result can only improve.
    // Insertion is no-orphan: a walk that ends early (a match >= breakAt, or
    // the visit cap) does not insert this position, so no subtree is ever
    // dropped. A walk that reaches an empty child slot inserts there.
    if (useBT != 0 && bestLen < breakAt) {
      let btBestLen: i32 = 0;
      let touchedCount: i32 = 0;
      let node: i32 = load<i32>(treeRootPtr + <usize>(h << 2));
      let parent: i32 = -1;
      let parentDir: i32 = 0;
      let visits: i32 = 0;
      let endedClean: bool = false;
      while (node >= 0 && visits < BT_VISITS) {
        visits++;
        const r: i32 = cmpSuffix(inPtr, i, node, maxLen, len);
        const ml: i32 = r >> 1;
        const dir: i32 = r & 1;
        const dist: i32 = i - node;
        if (ml >= MIN_MATCH && dist <= MAX_DIST) {
          if (load<u8>(touchedFlag + <usize>ml) == 0) {
            store<u8>(touchedFlag + <usize>ml, 1);
            store<i32>(touchedList + <usize>(touchedCount << 2), ml);
            touchedCount++;
            store<i32>(exactDist + <usize>(ml << 2), dist);
          } else {
            const prev: i32 = load<i32>(exactDist + <usize>(ml << 2));
            if (dist < prev) store<i32>(exactDist + <usize>(ml << 2), dist);
          }
          if (ml > btBestLen) btBestLen = ml;
        }
        parent = node;
        parentDir = dir;
        const next: i32 = dir == 0 ? load<i32>(leftPtr + <usize>(node << 2)) : load<i32>(rightPtr + <usize>(node << 2));
        if (ml >= breakAt) break;
        if (next < 0) { endedClean = true; }
        node = next;
      }
      if (parent < 0) {
        store<i32>(leftPtr + <usize>(i << 2), -1);
        store<i32>(rightPtr + <usize>(i << 2), -1);
        store<i32>(treeRootPtr + <usize>(h << 2), i);
      } else if (endedClean) {
        store<i32>(leftPtr + <usize>(i << 2), -1);
        store<i32>(rightPtr + <usize>(i << 2), -1);
        if (parentDir == 0) store<i32>(leftPtr + <usize>(parent << 2), i);
        else store<i32>(rightPtr + <usize>(parent << 2), i);
      }
      if (btBestLen >= MIN_MATCH) {
        // Suffix-min over the tree's exact minima, then merge into bestDist.
        // Entries above the chain's bestLen have no chain value yet, so they
        // take the tree's value directly.
        for (let l: i32 = btBestLen - 1; l >= MIN_MATCH; l--) {
          const own: i32 = load<u8>(touchedFlag + <usize>l) != 0 ? load<i32>(exactDist + <usize>(l << 2)) : INF;
          const nxt: i32 = load<i32>(exactDist + <usize>((l + 1) << 2));
          if (own < nxt) store<i32>(exactDist + <usize>(l << 2), own);
          else store<i32>(exactDist + <usize>(l << 2), nxt);
        }
        for (let l: i32 = MIN_MATCH; l <= btBestLen; l++) {
          const v: i32 = load<i32>(exactDist + <usize>(l << 2));
          if (l > bestLen) store<i32>(bestDist + <usize>(l << 2), v);
          else {
            const cur: i32 = load<i32>(bestDist + <usize>(l << 2));
            if (v < cur) store<i32>(bestDist + <usize>(l << 2), v);
          }
        }
        if (btBestLen > bestLen) bestLen = btBestLen;
        for (let t: i32 = 0; t < touchedCount; t++) {
          store<u8>(touchedFlag + <usize>load<i32>(touchedList + <usize>(t << 2)), 0);
        }
      }
    }
    if (bestLen < MIN_MATCH) continue;

    // Try the ladder lengths (and the longest match) at their cheapest distance.
    for (let k: i32 = 0; k < LADDER_LEN; k++) {
      const l: i32 = LADDER[k];
      if (l > bestLen) break;
      const d: i32 = load<i32>(bestDist + <usize>(l << 2));
      const c: i32 = ci + load<i32>(lenCostPtr + <usize>(l << 2)) + load<i32>(distCostByDistPtr + <usize>(d << 2));
      const j: i32 = i + l;
      if (c < load<i32>(costPtr + <usize>(j << 2))) {
        store<i32>(costPtr + <usize>(j << 2), c);
        store<i32>(choicePtr + <usize>(j << 2), (l << 16) | d);
      }
    }
    // The longest match itself (in case it is not on the ladder).
    if (bestLen > 3) {
      const l: i32 = bestLen;
      const d: i32 = load<i32>(bestDist + <usize>(l << 2));
      const c: i32 = ci + load<i32>(lenCostPtr + <usize>(l << 2)) + load<i32>(distCostByDistPtr + <usize>(d << 2));
      const j: i32 = i + l;
      if (c < load<i32>(costPtr + <usize>(j << 2))) {
        store<i32>(costPtr + <usize>(j << 2), c);
        store<i32>(choicePtr + <usize>(j << 2), (l << 16) | d);
      }
    }
  }

  // Backtrack from len, collecting tokens in reverse.
  let count: i32 = 0;
  let j: i32 = len;
  while (j > 0) {
    const ch: i32 = load<i32>(choicePtr + <usize>(j << 2));
    if (ch == 0) {
      store<i32>(tokensPtr + <usize>(count << 2), load<u8>(inPtr + <usize>(j - 1)));
      count++;
      j--;
    } else {
      const l: i32 = ch >> 16;
      const d: i32 = ch & 0xffff;
      store<i32>(tokensPtr + <usize>(count << 2), (l << 16) | d);
      count++;
      j -= l;
    }
  }
  // Reverse in place.
  for (let a: i32 = 0, b: i32 = count - 1; a < b; a++, b--) {
    const t: i32 = load<i32>(tokensPtr + <usize>(a << 2));
    store<i32>(tokensPtr + <usize>(a << 2), load<i32>(tokensPtr + <usize>(b << 2)));
    store<i32>(tokensPtr + <usize>(b << 2), t);
  }
  return count;
}
