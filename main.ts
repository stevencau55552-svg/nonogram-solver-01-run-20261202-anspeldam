// Nonogram solver: complete line solving (DP over block placements),
// alternating row/column propagation to a fixpoint, probing (try each
// unknown cell both ways; contradictions and common deductions force
// values), then depth-first search branching on the whole placements of
// the line with the fewest valid placements, with deterministic
// randomized restarts (fixed-seed PRNG, growing node caps). The search
// budget is counted in work units (line-solve cells), never by the
// clock, so two executions on the same set write identical bytes.
//
// Input:  /input/<id>/puzzle.txt   ("W H", then H row clues, then W column clues)
// Output: /output/<id>/solution.txt (H lines of W '#' / '.' characters)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell states: 0 unknown, 1 filled, 2 empty.

// Deterministic PRNG (mulberry32) for restart randomization: fixed seeds
// keep two executions byte-identical.
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function shuffle(arr, rng) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(rng() * (i + 1));
    const t = arr[i];
    arr[i] = arr[j];
    arr[j] = t;
  }
}

function parsePuzzle(text) {
  const raw = text.split('\n');
  let idx = 0;
  while (idx < raw.length && raw[idx].trim() === '') idx++;
  const head = raw[idx++].trim().split(/\s+/).map(Number);
  const W = head[0];
  const H = head[1];
  const clues = [];
  for (let i = 0; i < H + W; i++) {
    const line = idx + i < raw.length ? raw[idx + i].trim() : '';
    const blocks = line === ''
      ? []
      : line.split(/\s+/).map(Number).filter((x) => x > 0);
    clues.push(blocks);
  }
  return { W, H, rowClues: clues.slice(0, H), colClues: clues.slice(H) };
}

// Solve one line completely: find every cell that has the same value in
// all placements of the clue blocks consistent with the known cells.
// line: Uint8Array(n), mutated in place; changed: array receiving the
// indices that became known. Returns false on contradiction.
function lineSolve(line, n, clues, changed, work) {
  const k = clues.length;
  work.units += n * (k + 1) + n;
  const fillable = new Uint8Array(n);
  const emptyable = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    fillable[i] = line[i] !== 2 ? 1 : 0;
    emptyable[i] = line[i] !== 1 ? 1 : 0;
  }
  const pf = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) pf[i + 1] = pf[i] + fillable[i];
  const allFill = (s, e) => pf[e] - pf[s] === e - s;

  const W1 = k + 1;
  // F[i][j]: first j blocks fit in the first i cells.
  const F = new Uint8Array((n + 1) * W1);
  F[0] = 1;
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      if (i === 0 && j === 0) continue;
      let v = 0;
      if (j === 0) {
        if (i > 0 && F[(i - 1) * W1] && emptyable[i - 1]) v = 1;
      } else {
        if (i > 0 && F[(i - 1) * W1 + j] && emptyable[i - 1]) {
          v = 1;
        } else {
          const s = i - clues[j - 1];
          if (s >= 0 && allFill(s, i)) {
            if (s === 0) {
              if (F[j - 1]) v = 1;
            } else if (emptyable[s - 1] && F[(s - 1) * W1 + (j - 1)]) {
              v = 1;
            }
          }
        }
      }
      F[i * W1 + j] = v;
    }
  }
  if (!F[n * W1 + k]) return false;

  // B[i][j]: blocks j..k-1 fit in cells i..n-1.
  const B = new Uint8Array((n + 1) * W1);
  B[n * W1 + k] = 1;
  for (let i = n; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      if (i === n && j === k) continue;
      let v = 0;
      if (j === k) {
        if (i < n && emptyable[i] && B[(i + 1) * W1 + k]) v = 1;
      } else {
        if (i < n && emptyable[i] && B[(i + 1) * W1 + j]) {
          v = 1;
        } else {
          const e = i + clues[j];
          if (e <= n && allFill(i, e)) {
            if (e === n) {
              if (B[n * W1 + (j + 1)]) v = 1;
            } else if (emptyable[e] && B[(e + 1) * W1 + (j + 1)]) {
              v = 1;
            }
          }
        }
      }
      B[i * W1 + j] = v;
    }
  }

  // Cells that some valid placement fills.
  const diff = new Int32Array(n + 1);
  for (let j = 0; j < k; j++) {
    const b = clues[j];
    for (let s = 0; s + b <= n; s++) {
      const e = s + b;
      if (!allFill(s, e)) continue;
      const pre = s === 0 ? F[j] : emptyable[s - 1] && F[(s - 1) * W1 + j];
      if (!pre) continue;
      const suf = e === n ? B[n * W1 + (j + 1)] : emptyable[e] && B[(e + 1) * W1 + (j + 1)];
      if (!suf) continue;
      diff[s]++;
      diff[e]--;
    }
  }
  const canFill = new Uint8Array(n);
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += diff[c];
    canFill[c] = run > 0 ? 1 : 0;
  }

  // Cells that some valid placement leaves empty.
  const canEmpty = new Uint8Array(n);
  for (let c = 0; c < n; c++) {
    if (!emptyable[c]) continue;
    for (let j = 0; j <= k; j++) {
      if (F[c * W1 + j] && B[(c + 1) * W1 + j]) {
        canEmpty[c] = 1;
        break;
      }
    }
  }

  for (let c = 0; c < n; c++) {
    if (line[c] !== 0) continue;
    const f = canFill[c];
    const e = canEmpty[c];
    if (f && !e) {
      line[c] = 1;
      changed.push(c);
    } else if (e && !f) {
      line[c] = 2;
      changed.push(c);
    } else if (!f && !e) {
      return false;
    }
  }
  return true;
}

// Alternating row/column line solving until a fixpoint. initRows /
// initCols list the lines to start from (null = all lines); only lines
// whose cells changed are re-solved. Returns false on contradiction, or
// when the work budget is exhausted (work.over set).
function propagate(grid, W, H, rowClues, colClues, work, budget, initRows, initCols) {
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  if (initRows === null) rowDirty.fill(1);
  else for (const r of initRows) rowDirty[r] = 1;
  if (initCols === null) colDirty.fill(1);
  else for (const c of initCols) colDirty[c] = 1;
  const line = new Uint8Array(Math.max(W, H));
  const changed = [];
  let anyDirty = true;
  while (anyDirty) {
    anyDirty = false;
    for (let r = 0; r < H; r++) {
      if (!rowDirty[r]) continue;
      rowDirty[r] = 0;
      for (let c = 0; c < W; c++) line[c] = grid[r * W + c];
      changed.length = 0;
      if (!lineSolve(line, W, rowClues[r], changed, work)) return false;
      if (work.units > budget) {
        work.over = true;
        return false;
      }
      for (const c of changed) {
        grid[r * W + c] = line[c];
        colDirty[c] = 1;
        anyDirty = true;
      }
    }
    for (let c = 0; c < W; c++) {
      if (!colDirty[c]) continue;
      colDirty[c] = 0;
      for (let r = 0; r < H; r++) line[r] = grid[r * W + c];
      changed.length = 0;
      if (!lineSolve(line, H, colClues[c], changed, work)) return false;
      if (work.units > budget) {
        work.over = true;
        return false;
      }
      for (const r of changed) {
        grid[r * W + c] = line[r];
        rowDirty[r] = 1;
        anyDirty = true;
      }
    }
  }
  return true;
}

function countUnknowns(grid, W, H) {
  const rowU = new Int32Array(H);
  const colU = new Int32Array(W);
  let total = 0;
  for (let r = 0; r < H; r++) {
    for (let c = 0; c < W; c++) {
      if (grid[r * W + c] === 0) {
        rowU[r]++;
        colU[c]++;
        total++;
      }
    }
  }
  return { rowU, colU, total };
}

// Probing: for each unknown cell (most constrained lines first), try
// both values on a copy with full propagation. A contradiction forces
// the other value; deductions common to both branches are forced too.
// Mutates grid (assumed already propagated). Returns false on
// contradiction; stops early, keeping deductions, when the budget ends.
function probe(grid, W, H, rowClues, colClues, work, budget) {
  let progress = true;
  while (progress) {
    progress = false;
    const { rowU, colU } = countUnknowns(grid, W, H);
    const cells = [];
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (grid[r * W + c] === 0) cells.push([rowU[r] + colU[c], r * W + c]);
      }
    }
    cells.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    for (const [, idx] of cells) {
      if (grid[idx] !== 0) continue;
      const r = Math.floor(idx / W);
      const c = idx % W;
      const g1 = grid.slice();
      g1[idx] = 1;
      const ok1 = propagate(g1, W, H, rowClues, colClues, work, budget, [r], [c]);
      if (work.over) return true;
      if (!ok1) {
        grid[idx] = 2;
        if (!propagate(grid, W, H, rowClues, colClues, work, budget, [r], [c])) return false;
        progress = true;
        continue;
      }
      const g2 = grid.slice();
      g2[idx] = 2;
      const ok2 = propagate(g2, W, H, rowClues, colClues, work, budget, [r], [c]);
      if (work.over) return true;
      if (!ok2) {
        grid[idx] = 1;
        if (!propagate(grid, W, H, rowClues, colClues, work, budget, [r], [c])) return false;
        progress = true;
        continue;
      }
      const rowsSet = new Set();
      const colsSet = new Set();
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === 0 && g1[i] !== 0 && g1[i] === g2[i]) {
          grid[i] = g1[i];
          rowsSet.add(Math.floor(i / W));
          colsSet.add(i % W);
        }
      }
      if (rowsSet.size > 0) {
        if (
          !propagate(grid, W, H, rowClues, colClues, work, budget, [...rowsSet], [...colsSet])
        ) {
          return false;
        }
        progress = true;
      }
    }
  }
  return true;
}

// Count the placements of a line's blocks consistent with its known
// cells, capped at cap. Same DP shape as lineSolve, counting instead of
// boolean reachability.
function countPlacements(line, n, clues, cap, work) {
  const k = clues.length;
  work.units += n * (k + 1) + n;
  const fillable = new Uint8Array(n);
  const emptyable = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    fillable[i] = line[i] !== 2 ? 1 : 0;
    emptyable[i] = line[i] !== 1 ? 1 : 0;
  }
  const pf = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) pf[i + 1] = pf[i] + fillable[i];
  const allFill = (s, e) => pf[e] - pf[s] === e - s;
  const W1 = k + 1;
  const C = new Float64Array((n + 1) * W1);
  C[0] = 1;
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      if (i === 0 && j === 0) continue;
      let v = 0;
      if (j === 0) {
        if (i > 0 && emptyable[i - 1]) v = C[(i - 1) * W1];
      } else {
        if (i > 0 && emptyable[i - 1]) v += C[(i - 1) * W1 + j];
        const s = i - clues[j - 1];
        if (s >= 0 && allFill(s, i)) {
          if (s === 0) v += C[j - 1];
          else if (emptyable[s - 1]) v += C[(s - 1) * W1 + (j - 1)];
        }
      }
      C[i * W1 + j] = v > cap ? cap : v;
    }
  }
  return C[n * W1 + k];
}

// Enumerate a line's valid placements (each a Uint8Array of 1/2),
// stopping at cap placements. With an rng, block start positions are
// tried in shuffled order, so a capped enumeration samples diverse
// placements instead of only the leftmost ones.
function enumPlacements(line, n, clues, cap, rng) {
  const k = clues.length;
  const out = [];
  const cur = new Uint8Array(n);
  const suffixMin = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) suffixMin[j] = suffixMin[j + 1] + clues[j] + (j < k - 1 ? 1 : 0);
  function rec(j, pos) {
    if (out.length >= cap) return;
    if (j === k) {
      for (let i = pos; i < n; i++) {
        if (line[i] === 1) return;
        cur[i] = 2;
      }
      out.push(cur.slice());
      return;
    }
    const b = clues[j];
    const starts = [];
    for (let s = pos; s + suffixMin[j] <= n; s++) starts.push(s);
    if (rng) shuffle(starts, rng);
    for (const s of starts) {
      let ok = true;
      for (let i = pos; i < s; i++) {
        if (line[i] === 1) {
          ok = false;
          break;
        }
        cur[i] = 2;
      }
      if (!ok) {
        if (!rng) break;
        continue;
      }
      for (let i = s; i < s + b; i++) {
        if (line[i] === 2) {
          ok = false;
          break;
        }
        cur[i] = 1;
      }
      if (!ok) continue;
      const e = s + b;
      if (e < n) {
        if (line[e] === 1) continue;
        cur[e] = 2;
        rec(j + 1, e + 1);
      } else {
        rec(j + 1, e);
      }
      if (out.length >= cap) return;
    }
  }
  rec(0, 0);
  return out;
}

// Per-cell marginal P(filled) for a line: forward-backward counting DP
// over block placements (float counts). Used to pick the most confident
// cell to branch on when a line has too many placements to enumerate.
function lineMarginals(line, n, clues, work) {
  const k = clues.length;
  work.units += n * (k + 1) + n;
  const fillable = new Uint8Array(n);
  const emptyable = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    fillable[i] = line[i] !== 2 ? 1 : 0;
    emptyable[i] = line[i] !== 1 ? 1 : 0;
  }
  const pf = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) pf[i + 1] = pf[i] + fillable[i];
  const allFill = (s, e) => pf[e] - pf[s] === e - s;
  const W1 = k + 1;
  const F = new Float64Array((n + 1) * W1);
  F[0] = 1;
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      if (i === 0 && j === 0) continue;
      let v = 0;
      if (i > 0 && emptyable[i - 1]) v += F[(i - 1) * W1 + j];
      if (j > 0) {
        const s = i - clues[j - 1];
        if (s >= 0 && allFill(s, i)) {
          if (s === 0) v += F[j - 1];
          else if (emptyable[s - 1]) v += F[(s - 1) * W1 + (j - 1)];
        }
      }
      F[i * W1 + j] = v;
    }
  }
  const total = F[n * W1 + k];
  const B = new Float64Array((n + 1) * W1);
  B[n * W1 + k] = 1;
  for (let i = n; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      if (i === n && j === k) continue;
      let v = 0;
      if (i < n && emptyable[i]) v += B[(i + 1) * W1 + j];
      if (j < k) {
        const e = i + clues[j];
        if (e <= n && allFill(i, e)) {
          if (e === n) v += B[n * W1 + (j + 1)];
          else if (emptyable[e]) v += B[(e + 1) * W1 + (j + 1)];
        }
      }
      B[i * W1 + j] = v;
    }
  }
  const fillCount = new Float64Array(n);
  for (let j = 0; j < k; j++) {
    const b = clues[j];
    for (let s = 0; s + b <= n; s++) {
      const e = s + b;
      if (!allFill(s, e)) continue;
      const pre = s === 0 ? F[j] : emptyable[s - 1] ? F[(s - 1) * W1 + j] : 0;
      if (!pre) continue;
      const suf = e === n ? B[n * W1 + (j + 1)] : emptyable[e] ? B[(e + 1) * W1 + (j + 1)] : 0;
      if (!suf) continue;
      const w = pre * suf;
      for (let c = s; c < e; c++) fillCount[c] += w;
    }
  }
  const out = new Float64Array(n);
  for (let c = 0; c < n; c++) out[c] = total > 0 ? fillCount[c] / total : 0.5;
  return out;
}

// Depth-first search with restarts: propagate, then branch on the whole
// placements of the line with the fewest valid placements (counted for
// the dozen most constrained lines). Tight lines are branched over all
// their placements (shuffled); loose lines (too many placements to
// enumerate) branch on their single most confident cell instead, by
// placement marginals, likely value first. A per-restart node cap
// (work.nodeCap) aborts a restart that is going nowhere.
// initRows / initCols seed the entry propagation with changed lines.
function search(grid, W, H, rowClues, colClues, work, budget, initRows, initCols, rng) {
  work.nodes++;
  if (work.nodes > work.nodeCap) {
    work.capped = true;
    return null;
  }
  if (!propagate(grid, W, H, rowClues, colClues, work, budget, initRows, initCols)) return null;
  let { rowU, colU, total } = countUnknowns(grid, W, H);
  if (total === 0) return grid;

  // Limited probing on the most constrained line, when it is tight
  // enough for single-cell assumptions to bite.
  for (let round = 0; round < 2; round++) {
    let mIsRow = true;
    let mIdx = -1;
    let mU = Infinity;
    for (let r = 0; r < H; r++) {
      if (rowU[r] > 0 && rowU[r] < mU) {
        mU = rowU[r];
        mIsRow = true;
        mIdx = r;
      }
    }
    for (let c = 0; c < W; c++) {
      if (colU[c] > 0 && colU[c] < mU) {
        mU = colU[c];
        mIsRow = false;
        mIdx = c;
      }
    }
    if (mIdx === -1 || mU > 16) break;
    let progress = false;
    const cellsInLine = [];
    if (mIsRow) {
      for (let c = 0; c < W; c++) if (grid[mIdx * W + c] === 0) cellsInLine.push(mIdx * W + c);
    } else {
      for (let r = 0; r < H; r++) if (grid[r * W + mIdx] === 0) cellsInLine.push(r * W + mIdx);
    }
    for (const idx of cellsInLine) {
      if (grid[idx] !== 0) continue;
      const r = Math.floor(idx / W);
      const c = idx % W;
      const g1 = grid.slice();
      g1[idx] = 1;
      const ok1 = propagate(g1, W, H, rowClues, colClues, work, budget, [r], [c]);
      if (work.over) return null;
      if (!ok1) {
        grid[idx] = 2;
        if (!propagate(grid, W, H, rowClues, colClues, work, budget, [r], [c])) return null;
        progress = true;
        continue;
      }
      const g2 = grid.slice();
      g2[idx] = 2;
      const ok2 = propagate(g2, W, H, rowClues, colClues, work, budget, [r], [c]);
      if (work.over) return null;
      if (!ok2) {
        grid[idx] = 1;
        if (!propagate(grid, W, H, rowClues, colClues, work, budget, [r], [c])) return null;
        progress = true;
      }
    }
    if (!progress) break;
    const recount = countUnknowns(grid, W, H);
    rowU = recount.rowU;
    colU = recount.colU;
    total = recount.total;
    if (total === 0) return grid;
  }

  const line = new Uint8Array(Math.max(W, H));
  const cand = [];
  for (let r = 0; r < H; r++) if (rowU[r] > 0) cand.push({ isRow: true, idx: r, unknowns: rowU[r] });
  for (let c = 0; c < W; c++) if (colU[c] > 0) cand.push({ isRow: false, idx: c, unknowns: colU[c] });
  cand.sort(
    (a, b) =>
      a.unknowns - b.unknowns || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1),
  );
  let best = null;
  const evalLimit = Math.min(cand.length, 12);
  for (let i = 0; i < evalLimit; i++) {
    const cd = cand[i];
    if (cd.isRow) {
      for (let c = 0; c < W; c++) line[c] = grid[cd.idx * W + c];
    } else {
      for (let r = 0; r < H; r++) line[r] = grid[r * W + cd.idx];
    }
    const cnt = countPlacements(
      line,
      cd.isRow ? W : H,
      cd.isRow ? rowClues[cd.idx] : colClues[cd.idx],
      100000,
      work,
    );
    if (work.units > budget) {
      work.over = true;
      return null;
    }
    if (cnt === 0) return null;
    if (!best || cnt < best.count) best = { ...cd, count: cnt };
    if (best.count <= 16) break;
  }

  const n = best.isRow ? W : H;
  if (best.isRow) {
    for (let c = 0; c < W; c++) line[c] = grid[best.idx * W + c];
  } else {
    for (let r = 0; r < H; r++) line[r] = grid[r * W + best.idx];
  }
  const clues = best.isRow ? rowClues[best.idx] : colClues[best.idx];
  if (best.count > 4000) {
    // Too many placements to enumerate: branch on the single most
    // confident unknown cell of this line (by placement marginals),
    // likely value first. A restart's rng occasionally flips the order.
    const marg = lineMarginals(line, n, clues, work);
    if (work.units > budget) {
      work.over = true;
      return null;
    }
    let pickPos = -1;
    let pickConf = -1;
    let pickP = 0.5;
    for (let i = 0; i < n; i++) {
      if (line[i] !== 0) continue;
      const conf = Math.abs(marg[i] - 0.5);
      if (conf > pickConf) {
        pickConf = conf;
        pickPos = i;
        pickP = marg[i];
      }
    }
    if (pickPos === -1) return null;
    const r = best.isRow ? best.idx : pickPos;
    const c = best.isRow ? pickPos : best.idx;
    const firstVal = pickP >= 0.5 ? 1 : 2;
    const order = rng && rng() < 0.1 ? [3 - firstVal, firstVal] : [firstVal, 3 - firstVal];
    for (const v of order) {
      const g2 = grid.slice();
      g2[r * W + c] = v;
      const res = search(g2, W, H, rowClues, colClues, work, budget, [r], [c], rng);
      if (res) return res;
      if (work.over || work.capped) return null;
    }
    return null;
  }
  const placements = enumPlacements(line, n, clues, 4000, null);
  shuffle(placements, rng);
  work.units += placements.length * n;
  for (const pl of placements) {
    const g2 = grid.slice();
    const changedPerp = [];
    if (best.isRow) {
      for (let c = 0; c < W; c++) {
        if (g2[best.idx * W + c] === 0) changedPerp.push(c);
        g2[best.idx * W + c] = pl[c];
      }
    } else {
      for (let r = 0; r < H; r++) {
        if (g2[r * W + best.idx] === 0) changedPerp.push(r);
        g2[r * W + best.idx] = pl[r];
      }
    }
    const res = best.isRow
      ? search(g2, W, H, rowClues, colClues, work, budget, [], changedPerp, rng)
      : search(g2, W, H, rowClues, colClues, work, budget, changedPerp, [], rng);
    if (res) return res;
    if (work.over || work.capped) return null;
  }
  return null;
}

function runsOf(cells) {
  const runs = [];
  let cur = 0;
  for (const v of cells) {
    if (v === 1) cur++;
    else if (cur > 0) {
      runs.push(cur);
      cur = 0;
    }
  }
  if (cur > 0) runs.push(cur);
  return runs;
}

function isValid(grid, W, H, rowClues, colClues) {
  for (let r = 0; r < H; r++) {
    const row = [];
    for (let c = 0; c < W; c++) row.push(grid[r * W + c]);
    const runs = runsOf(row);
    if (runs.length !== rowClues[r].length) return false;
    for (let i = 0; i < runs.length; i++) if (runs[i] !== rowClues[r][i]) return false;
  }
  for (let c = 0; c < W; c++) {
    const col = [];
    for (let r = 0; r < H; r++) col.push(grid[r * W + c]);
    const runs = runsOf(col);
    if (runs.length !== colClues[c].length) return false;
    for (let i = 0; i < runs.length; i++) if (runs[i] !== colClues[c][i]) return false;
  }
  return true;
}

function solveInstance(W, H, rowClues, colClues) {
  const area = W * H;
  // Work budget (no wall clock): full rate up to the 40-50 class, reduced
  // marginal rate for the largest puzzles so total runtime stays bounded
  // with a wide margin under the 60s wall even on a slower sandbox CPU.
  const budget = 400000 + Math.min(area, 2600) * 42000 + Math.max(0, area - 2600) * 20000;
  const work = { units: 0, over: false, nodes: 0, nodeCap: Infinity, capped: false };
  const grid = new Uint8Array(area);
  if (!propagate(grid, W, H, rowClues, colClues, work, budget, null, null)) return grid;
  // Probing gets the largest share of the budget: on mid-size puzzles it
  // routinely forces nearly every cell, leaving only a trivial search.
  const probeLimit = work.units + Math.floor(budget * 0.55);
  if (!probe(grid, W, H, rowClues, colClues, work, probeLimit)) return grid;
  if (work.units <= budget) work.over = false;
  if (countUnknowns(grid, W, H).total === 0) return grid;
  // Randomized restarts: each restart re-seeds the PRNG (deterministic
  // in W, H and the restart index) and gets a growing node cap. A
  // restart whose sampled branches all fail simply tries again with a
  // new seed; only the global work budget stops the loop.
  for (let restart = 0; restart < 300; restart++) {
    const seed =
      (Math.imul(W, 1000003) ^ Math.imul(H, 9176) ^ Math.imul(restart + 1, 2654435761)) >>> 0;
    const rng = mulberry32(seed);
    work.nodes = 0;
    work.nodeCap = 400 + restart * 400;
    work.capped = false;
    const g = grid.slice();
    const solved = search(g, W, H, rowClues, colClues, work, budget, null, null, rng);
    if (solved && isValid(solved, W, H, rowClues, colClues)) return solved;
    if (work.over) break;
  }
  // Fall back to the propagated + probed root grid (unknowns become '.').
  return grid;
}

function render(grid, W, H) {
  const rows = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r * W + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

for (const id of readdirSync(IN).sort()) {
  let W = 0;
  let H = 0;
  try {
    const text = readFileSync(join(IN, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    W = p.W;
    H = p.H;
    const grid = solveInstance(W, H, p.rowClues, p.colClues);
    mkdirSync(join(OUT, id), { recursive: true });
    writeFileSync(join(OUT, id, 'solution.txt'), render(grid, W, H));
  } catch (err) {
    if (W > 0 && H > 0) {
      try {
        mkdirSync(join(OUT, id), { recursive: true });
        writeFileSync(
          join(OUT, id, 'solution.txt'),
          Array.from({ length: H }, () => '.'.repeat(W)).join('\n') + '\n',
        );
      } catch {}
    }
  }
}
