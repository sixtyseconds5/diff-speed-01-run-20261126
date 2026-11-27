// A faster drop-in for makefun-diff 1.0.0 (make.fun's own line diff), written from its
// published rule — not from its code. It returns exactly makefun-diff's patch for every
// { old, new } input, and does it with less CPU time.
//
// How it works:
// - Lines are cut after every "\n" only (a "\r" stays part of its line; a last line with
//   no "\n" is a line; the empty text has no lines), exactly as makefun-diff defines
//   them, then hashed once to small integers through one shared Map, so the hot search
//   compares integers, never strings.
// - The common prefix is kept, then the common suffix of what is left, exactly as the
//   rule says. Between them runs Myers's greedy search over the integer arrays, with
//   makefun-diff's own tie-break: on each diagonal the furthest point a path of d edits
//   reaches is one old line past the (d-1)-point on diagonal k-1 (a deletion) or one new
//   line past the (d-1)-point on diagonal k+1 (an insertion), whichever lies further
//   into the old text, the deletion when both reach the same point; a move past the end
//   of either text is no candidate; no edge diagonal is pruned; every run of equal
//   lines is followed as far as it goes; the first path to reach both ends wins.
// - The search stores one Int32Array of furthest-x values per depth (indexed by
//   diagonal, -1 for a diagonal no valid path reaches), so backtracking re-derives the
//   exact same path the forward search took, with the same tie-break at every step.
// - The patch is then written exactly as makefun-diff writes it: header
//   `makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I`, hunk lines
//   `@ os ol ns nl`, `=`/`-`/`+` lines, deletions before insertions in each change
//   run, up to 3 kept lines before and after each run, runs at most 6 kept lines apart
//   sharing a hunk, a line with no trailing newline written with one and followed by
//   a `%` line, and the header line alone for identical texts.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** Run kinds. */
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/**
 * The runs of the edit script of aa into bb: [[kind, count], ...] in order, with the
 * rule's tie-break. aa and bb are the trimmed integer line arrays (common prefix and
 * suffix already removed). The forward search stores every depth's furthest-x values
 * so the backtrack below follows the exact path the search took.
 */
function editRuns(aa, bb) {
  const N = aa.length;
  const M = bb.length;
  if (N === 0 && M === 0) return [];
  const km = N - M;
  /** Vs[d] is the furthest old-lines-consumed x on each diagonal k of depth d, at index k + d; -1 when no valid path reaches that diagonal. */
  const Vs = [];
  // d = 0: the snake from the first lines on diagonal 0.
  let x0 = 0;
  while (x0 < N && x0 < M && aa[x0] === bb[x0]) x0++;
  const v0 = new Int32Array(1);
  v0[0] = x0;
  Vs.push(v0);
  let D = -1;
  if (x0 >= N && x0 >= M) {
    D = 0;
  } else {
    for (let d = 1; d <= N + M; d++) {
      const Vp = Vs[d - 1];
      const Vc = new Int32Array(2 * d + 1);
      Vs.push(Vc);
      let done = false;
      for (let k = -d, j = 0; k <= d; k += 2, j += 2) {
        let xx = -1;
        if (k === -d) {
          // Only the insertion candidate exists (diagonal k - 1 is out of range).
          const xv = Vp[0];
          if (xv !== -1 && xv - k <= M) xx = xv;
        } else if (k === d) {
          // Only the deletion candidate exists (diagonal k + 1 is out of range).
          const xv = Vp[2 * d - 2];
          if (xv !== -1 && xv < N) xx = xv + 1;
        } else {
          // Vp[j - 2] is depth d-1 on diagonal k-1 (the deletion's path), Vp[j] on k+1.
          // Pick the candidate further into the old text, the deletion on a tie, then
          // validate it: a move past the end of either text is no candidate, so an
          // invalid pick falls back to the other candidate. This is exactly the
          // guard-then-pick rule, with the checks only on the path taken.
          const xDel = Vp[j - 2];
          const xIns = Vp[j];
          if (xDel + 1 >= xIns) {
            if (xDel !== -1 && xDel < N) xx = xDel + 1;
            else if (xIns !== -1 && xIns - k <= M) xx = xIns;
          } else {
            if (xIns !== -1 && xIns - k <= M) xx = xIns;
            else if (xDel !== -1 && xDel < N) xx = xDel + 1;
          }
        }
        if (xx === -1) {
          Vc[j] = -1;
          continue;
        }
        // Follow the run of equal lines as far as it goes. y = xx - k, so the snake
        // stops at xx < min(N, M + k).
        const end = N < M + k ? N : M + k;
        let y = xx - k;
        while (xx < end && aa[xx] === bb[y]) {
          xx++;
          y++;
        }
        Vc[j] = xx;
        // Only diagonal N - M can reach both ends.
        if (k === km && xx >= N) {
          D = d;
          done = true;
          break;
        }
      }
      if (done) break;
    }
  }
  if (D === -1) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Backtrack from (D, N - M) to (0, 0), re-deriving each step's move with the same
  // rule the forward search used, then reverse the collected ops into run order.
  const rev = [];
  let d = D;
  let k = km;
  let x = Vs[D][k + D];
  while (d > 0) {
    const Vp = Vs[d - 1];
    let isDel;
    let xs;
    if (k === -d) {
      isDel = false;
      xs = Vp[0];
    } else if (k === d) {
      isDel = true;
      xs = Vp[2 * d - 2] + 1;
    } else {
      // The same pick-then-validate as the forward search.
      const j = k + d;
      const xDel = Vp[j - 2];
      const xIns = Vp[j];
      if (xDel + 1 >= xIns) {
        if (xDel !== -1 && xDel < N) {
          isDel = true;
          xs = xDel + 1;
        } else {
          isDel = false;
          xs = xIns;
        }
      } else {
        if (xIns !== -1 && xIns - k <= M) {
          isDel = false;
          xs = xIns;
        } else {
          isDel = true;
          xs = xDel + 1;
        }
      }
    }
    const snake = x - xs;
    if (snake > 0) rev.push([KEEP, snake]);
    rev.push([isDel ? DELETE : INSERT, 1]);
    if (isDel) {
      k -= 1;
      x = Vp[k + (d - 1)];
    } else {
      k += 1;
      x = Vp[k + (d - 1)];
    }
    d--;
  }
  if (x > 0) rev.push([KEEP, x]);

  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const op = rev[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === op[0]) last[1] += op[1];
    else runs.push([op[0], op[1]]);
  }
  return runs;
}

/** make.fun's own patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aLines = tokenize(input.old);
  const bLines = tokenize(input.new);
  const n = aLines.length;
  const m = bLines.length;

  // Hash both texts' lines to integers through one shared Map, so equal lines in
  // the two texts share one id and the search compares integers.
  const ids = new Map();
  let nextId = 1;
  const a = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = aLines[i];
    let id = ids.get(s);
    if (id === undefined) {
      id = nextId++;
      ids.set(s, id);
    }
    a[i] = id;
  }
  const b = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    const s = bLines[i];
    let id = ids.get(s);
    if (id === undefined) {
      id = nextId++;
      ids.set(s, id);
    }
    b[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const N = n - prefix - suffix;
  const M = m - prefix - suffix;

  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  runs.push(...editRuns(a.subarray(prefix, prefix + N), b.subarray(prefix, prefix + M)));
  if (suffix > 0) runs.push([KEEP, suffix]);

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r[0] === KEEP) {
      o += r[1];
      p += r[1];
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r[0] === DELETE) {
      c.dels += r[1];
      o += r[1];
      deleted += r[1];
    } else {
      c.ins += r[1];
      p += r[1];
      inserted += r[1];
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  // A line as the patch writes it: its op, the line, a newline, and "%" on a line of
  // its own when it had none. Pushed as separate pieces so join('') does the work.
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  const oldBare = n > 0 && !input.old.endsWith('\n');
  const newBare = m > 0 && !input.new.endsWith('\n');
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) {
        const line = aLines[at];
        if (oldBare && at === n - 1) out.push('=', line, '\n%\n');
        else out.push('=', line);
      }
      for (let i = 0; i < c.dels; i++) {
        const line = aLines[c.o + i];
        if (oldBare && c.o + i === n - 1) out.push('-', line, '\n%\n');
        else out.push('-', line);
      }
      for (let i = 0; i < c.ins; i++) {
        const line = bLines[c.p + i];
        if (newBare && c.p + i === m - 1) out.push('+', line, '\n%\n');
        else out.push('+', line);
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) {
      const line = aLines[at];
      if (oldBare && at === n - 1) out.push('=', line, '\n%\n');
      else out.push('=', line);
    }
  }
  return out.join('');
}
