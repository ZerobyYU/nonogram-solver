// Nonogram solver for the make.fun bounty nonogram-solver-01-run-20261202.
//
// How the solver works:
//   * Exact line deduction. One row or column is a small graph whose states
//     count placed blocks and spent spare blanks. A forward sweep and a
//     backward sweep over that graph find which cells are filled (or blank)
//     in every placement that agrees with what is already known. Running
//     that over every row and column until nothing moves is exact
//     propagation to a fixed point.
//   * Probing. When propagation stalls, each open cell is tried filled and
//     blank on copies; a value that contradicts is ruled out, and whatever
//     both tries agree on is kept.
//   * Search. Whatever probing leaves is finished by depth-first search
//     that branches on the placements of the most pinned-down line, or on
//     a single cell when a line has too many placements.
//   * Guided guessing on big boards. On boards wider than 30 cells the
//     solver also runs sum-product message passing around the board: each
//     line turns the other axis's beliefs into a log-odds score per cell,
//     and the most confident cells are fixed in batches before exact
//     solving resumes. Every finished board is checked against every clue;
//     if the guided tries fail, the solver starts over from a blank board
//     with plain probing and search.
//
// Determinism: every limit is counted in work (line deductions, probe
// tries), never in wall-clock time. There is no randomness and no clock
// read, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Cell marks. UNKNOWN means "not decided yet".
const UNKNOWN = 0;
const BLACK = 1;
const WHITE = 2;

// Work budgets, counted in line deductions. Big boards get a larger search
// allowance; the guided tries on them get their own smaller allowance.
const BUDGET_SMALL = 30000; // longest side up to 30
const BUDGET_MID = 300000; // longest side 40 to 50
const BUDGET_BIG = 60000; // longest side 60 to 70
const BUDGET_GUIDED = 45000; // each guided attempt on a big board
const PLACEMENT_CAP = 48; // most placements a branch line may have

// ---------------------------------------------------------------------------
// Line deduction
// ---------------------------------------------------------------------------

// Deduce what one line must be. `cells` holds the line's current marks and
// `clue` its block lengths; `forced` receives BLACK / WHITE where the line
// is forced and UNKNOWN where it stays open. Returns false when no
// placement of the clue agrees with the known cells.
//
// States are (blocks placed, spare blanks spent). After placing b blocks,
// b separators have been spent (except after the final block, which has no
// trailing separator), so state (b, g) starts at
// prefix[b] + separators(b) + g, where prefix[b] is the length of the first
// b blocks. A gap edge spends one spare blank on an empty cell; a block
// edge lays one block and, unless it is the last block, its separator.
function deduceLine(cells, clue, forced, ws) {
  const n = cells.length;
  const k = clue.length;
  let slack = n - (k > 0 ? k - 1 : 0);
  for (let b = 0; b < k; b++) slack -= clue[b];
  if (slack < 0) return false;
  const stride = slack + 1;
  const total = (k + 1) * stride;
  const { fwd, bwd, canFill, canEmpty, whiteRun, cluePrefix } = ws;
  cluePrefix[0] = 0;
  for (let b = 0; b < k; b++) cluePrefix[b + 1] = cluePrefix[b] + clue[b];
  whiteRun[0] = 0;
  for (let i = 0; i < n; i++) whiteRun[i + 1] = whiteRun[i] + (cells[i] === WHITE ? 1 : 0);
  const startOf = (b, g) => cluePrefix[b] + (b < k ? b : k > 0 ? k - 1 : 0) + g;

  // Forward reachability: which states can be reached from the start.
  fwd.fill(0, 0, total);
  fwd[0] = 1;
  for (let b = 0; b <= k; b++) {
    for (let g = 0; g <= slack; g++) {
      const s = b * stride + g;
      if (!fwd[s]) continue;
      const p = startOf(b, g);
      if (g < slack && cells[p] !== BLACK) fwd[s + 1] = 1;
      if (b < k) {
        const end = p + clue[b];
        if (whiteRun[end] === whiteRun[p] && (b + 1 === k || cells[end] !== BLACK)) {
          fwd[s + stride] = 1;
        }
      }
    }
  }
  if (!fwd[total - 1]) return false;

  // Backward reachability: which states can still reach the end.
  bwd.fill(0, 0, total);
  bwd[total - 1] = 1;
  for (let b = k; b >= 0; b--) {
    for (let g = slack; g >= 0; g--) {
      const s = b * stride + g;
      const p = startOf(b, g);
      if (g < slack && cells[p] !== BLACK && bwd[s + 1]) bwd[s] = 1;
      if (b < k) {
        const end = p + clue[b];
        if (whiteRun[end] === whiteRun[p] && (b + 1 === k || cells[end] !== BLACK) && bwd[s + stride]) {
          bwd[s] = 1;
        }
      }
    }
  }

  // A cell is fillable when some edge on a complete path covers it with a
  // block, and emptyable when some edge on a complete path leaves it blank
  // (a gap cell, or the separator after a block). An edge only counts when
  // its start state is reachable and its end state can still finish.
  canFill.fill(0, 0, n);
  canEmpty.fill(0, 0, n);
  for (let b = 0; b <= k; b++) {
    for (let g = 0; g <= slack; g++) {
      const s = b * stride + g;
      if (!fwd[s] || !bwd[s]) continue;
      const p = startOf(b, g);
      if (g < slack && cells[p] !== BLACK && bwd[s + 1]) canEmpty[p] = 1;
      if (b < k) {
        const end = p + clue[b];
        if (whiteRun[end] === whiteRun[p] && (b + 1 === k || cells[end] !== BLACK) && bwd[s + stride]) {
          for (let i = p; i < end; i++) canFill[i] = 1;
          if (b + 1 < k) canEmpty[end] = 1;
        }
      }
    }
  }
  forced.fill(UNKNOWN, 0, n);
  for (let i = 0; i < n; i++) {
    if (canFill[i] && canEmpty[i]) continue;
    if (canFill[i]) forced[i] = BLACK;
    else if (canEmpty[i]) forced[i] = WHITE;
    else return false;
  }
  return true;
}

// Does a fully decided line match its clue? Runs of BLACK must equal the
// clue, block for block.
function fullLineFits(cells, clue) {
  let block = 0;
  let run = 0;
  for (const cell of cells) {
    if (cell === BLACK) run++;
    else if (run > 0) {
      if (clue[block++] !== run) return false;
      run = 0;
    }
  }
  if (run > 0 && clue[block++] !== run) return false;
  return block === clue.length;
}

// The block lengths a decided line spells out, for the final check.
function blocksOf(cells) {
  const out = [];
  let run = 0;
  for (const cell of cells) {
    if (cell === BLACK) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function fullGridFits(puzzle, grid) {
  const { w, h, rowClues, colClues } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < h; y++) {
    if (!same(blocksOf(grid.subarray(y * w, (y + 1) * w)), rowClues[y])) return false;
  }
  const column = new Int8Array(h);
  for (let x = 0; x < w; x++) {
    for (let y = 0; y < h; y++) column[y] = grid[y * w + x];
    if (!same(blocksOf(column), colClues[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Workspace and propagation
// ---------------------------------------------------------------------------

// Scratch space shared by every stage of one puzzle: dirty flags, line
// buffers, the line solver's tables, and the two trial boards probing
// writes into. One puzzle gets one workspace; nothing is shared across
// puzzles, so a puzzle's budget can never leak into the next one.
function makeWorkspace(puzzle, limit) {
  const { w, h, rowClues, colClues } = puzzle;
  let maxBlocks = 0;
  for (const clue of rowClues) maxBlocks = Math.max(maxBlocks, clue.length);
  for (const clue of colClues) maxBlocks = Math.max(maxBlocks, clue.length);
  const maxLen = Math.max(w, h);
  return {
    work: 0,
    limit,
    exhausted: false,
    rowDirty: new Uint8Array(h),
    colDirty: new Uint8Array(w),
    rowCells: new Int8Array(w),
    rowForced: new Int8Array(w),
    colCells: new Int8Array(h),
    colForced: new Int8Array(h),
    fwd: new Uint8Array((maxBlocks + 1) * (maxLen + 1)),
    bwd: new Uint8Array((maxBlocks + 1) * (maxLen + 1)),
    canFill: new Uint8Array(maxLen),
    canEmpty: new Uint8Array(maxLen),
    whiteRun: new Int16Array(maxLen + 1),
    cluePrefix: new Int16Array(maxBlocks + 1),
    trialBlack: new Int8Array(w * h),
    trialWhite: new Int8Array(w * h),
  };
}

// Run exact line deduction over the queued lines until the queue drains.
// `seed` is 'all' for a fresh sweep, or a list of line codes (rows 0..h-1,
// columns h..h+w-1) for a seeded run. Returns 'solved' when the board is
// full and fits, 'stuck' when cells are still open, 'contradiction' when
// a line has no placement, 'out' when the work budget is spent.
function propagate(puzzle, grid, ws, seed) {
  const { w, h, rowClues, colClues } = puzzle;
  ws.rowDirty.fill(0);
  ws.colDirty.fill(0);
  const queue = [];
  let head = 0;
  const pushRow = (y) => {
    if (!ws.rowDirty[y]) {
      ws.rowDirty[y] = 1;
      queue.push(y);
    }
  };
  const pushCol = (x) => {
    if (!ws.colDirty[x]) {
      ws.colDirty[x] = 1;
      queue.push(h + x);
    }
  };
  if (seed === 'all') {
    for (let y = 0; y < h; y++) pushRow(y);
    for (let x = 0; x < w; x++) pushCol(x);
  } else {
    for (const code of seed) {
      if (code < h) pushRow(code);
      else pushCol(code - h);
    }
  }
  while (head < queue.length) {
    const code = queue[head++];
    if (code < h) {
      const y = code;
      ws.rowDirty[y] = 0;
      for (let x = 0; x < w; x++) ws.rowCells[x] = grid[y * w + x];
      if (++ws.work > ws.limit) {
        ws.exhausted = true;
        return 'out';
      }
      if (!deduceLine(ws.rowCells, rowClues[y], ws.rowForced, ws)) return 'contradiction';
      for (let x = 0; x < w; x++) {
        if (ws.rowForced[x] !== UNKNOWN && ws.rowForced[x] !== ws.rowCells[x]) {
          grid[y * w + x] = ws.rowForced[x];
          pushCol(x);
        }
      }
    } else {
      const x = code - h;
      ws.colDirty[x] = 0;
      for (let y = 0; y < h; y++) ws.colCells[y] = grid[y * w + x];
      if (++ws.work > ws.limit) {
        ws.exhausted = true;
        return 'out';
      }
      if (!deduceLine(ws.colCells, colClues[x], ws.colForced, ws)) return 'contradiction';
      for (let y = 0; y < h; y++) {
        if (ws.colForced[y] !== UNKNOWN && ws.colForced[y] !== ws.colCells[y]) {
          grid[y * w + x] = ws.colForced[y];
          pushRow(y);
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return fullGridFits(puzzle, grid) ? 'solved' : 'contradiction';
}

// ---------------------------------------------------------------------------
// Probing
// ---------------------------------------------------------------------------

// Try one cell one way on a scratch copy: only that cell's row and column
// start dirty, since the rest of the board is already at a fixed point.
function tryCell(puzzle, grid, cell, value, ws) {
  const board = value === BLACK ? ws.trialBlack : ws.trialWhite;
  board.set(grid);
  board[cell] = value;
  const y = (cell / puzzle.w) | 0;
  const x = cell % puzzle.w;
  const status = propagate(puzzle, board, ws, [y, puzzle.h + x]);
  return { board, status };
}

// Probe `grid` in place: propagate, then try every open cell both ways. A
// value that contradicts is ruled out (the other try's whole board is
// adopted); the cells both tries agree on are kept, and the board is
// propagated again. Repeats until a full pass moves nothing.
function probeCells(puzzle, grid, ws) {
  let status = propagate(puzzle, grid, ws, 'all');
  if (status !== 'stuck') return status;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const black = tryCell(puzzle, grid, cell, BLACK, ws);
      if (black.status === 'out') return 'out';
      if (black.status === 'solved') {
        grid.set(black.board);
        return 'solved';
      }
      const white = tryCell(puzzle, grid, cell, WHITE, ws);
      if (white.status === 'out') return 'out';
      if (white.status === 'solved') {
        grid.set(white.board);
        return 'solved';
      }
      if (black.status === 'contradiction' && white.status === 'contradiction') {
        return 'contradiction';
      }
      let changed = false;
      if (black.status === 'contradiction') {
        grid.set(white.board);
        changed = true;
      } else if (white.status === 'contradiction') {
        grid.set(black.board);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && black.board[i] !== UNKNOWN && black.board[i] === white.board[i]) {
            grid[i] = black.board[i];
            changed = true;
          }
        }
        if (changed) {
          status = propagate(puzzle, grid, ws, 'all');
          if (status !== 'stuck') return status;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Search: branching on one line's placements
// ---------------------------------------------------------------------------

// Every assignment of `cells` that fits `clue`, as BLACK/WHITE arrays.
// Returns null when there are more than `cap` of them. Blocks are placed
// left to right: the gap before a block must hold no BLACK cell, the block
// itself no WHITE cell, and the separator after it (when another block
// follows) no BLACK cell.
function enumeratePlacements(cells, clue, cap) {
  const n = cells.length;
  const k = clue.length;
  const found = [];
  const current = new Int8Array(n).fill(WHITE);
  function place(b, pos) {
    if (found.length > cap) return;
    if (b === k) {
      for (let i = pos; i < n; i++) if (cells[i] === BLACK) return;
      found.push(current.slice());
      return;
    }
    let rest = 0;
    for (let j = b; j < k; j++) rest += clue[j];
    rest += k - b - 1;
    for (let s = pos; s + rest <= n; s++) {
      let clear = true;
      for (let i = pos; i < s; i++) {
        if (cells[i] === BLACK) {
          clear = false;
          break;
        }
      }
      if (!clear) break; // a wider gap only covers more of the same BLACK cell
      for (let i = s; i < s + clue[b]; i++) {
        if (cells[i] === WHITE) {
          clear = false;
          break;
        }
      }
      if (!clear) continue; // shifting the block may clear the WHITE cell
      if (b + 1 < k && cells[s + clue[b]] === BLACK) continue;
      current.fill(BLACK, s, s + clue[b]);
      place(b + 1, s + clue[b] + 1);
      current.fill(WHITE, s, s + clue[b]);
      if (found.length > cap) return;
    }
  }
  place(0, 0);
  return found.length > cap ? null : found;
}

// The open line with the fewest unknown cells. Rows are scanned first, so
// a row wins a tie with a column.
function pickBranchLine(puzzle, grid) {
  const { w, h } = puzzle;
  let best = null;
  let bestOpen = Infinity;
  for (let y = 0; y < h; y++) {
    let open = 0;
    let first = -1;
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === UNKNOWN) {
        open++;
        if (first < 0) first = y * w + x;
      }
    }
    if (open > 0 && open < bestOpen) {
      bestOpen = open;
      best = { isRow: true, index: y, first };
    }
  }
  for (let x = 0; x < w; x++) {
    let open = 0;
    let first = -1;
    for (let y = 0; y < h; y++) {
      if (grid[y * w + x] === UNKNOWN) {
        open++;
        if (first < 0) first = y * w + x;
      }
    }
    if (open > 0 && open < bestOpen) {
      bestOpen = open;
      best = { isRow: false, index: x, first };
    }
  }
  return best;
}

function readBranchLine(puzzle, grid, branch) {
  const { w, h } = puzzle;
  if (branch.isRow) return grid.slice(branch.index * w, (branch.index + 1) * w);
  const out = new Int8Array(h);
  for (let y = 0; y < h; y++) out[y] = grid[y * w + branch.index];
  return out;
}

function writeBranchLine(puzzle, grid, branch, placement) {
  const { w, h } = puzzle;
  if (branch.isRow) {
    for (let x = 0; x < w; x++) grid[branch.index * w + x] = placement[x];
  } else {
    for (let y = 0; y < h; y++) grid[y * w + branch.index] = placement[y];
  }
}

// Line codes (rows 0..h-1, columns h..h+w-1) where `after` differs from
// `before`: a child board only differs from its parent where the branch
// set cells, so only those lines can have changed.
function diffSeed(puzzle, before, after) {
  const seen = new Set();
  for (let i = 0; i < before.length; i++) {
    if (before[i] !== after[i]) {
      seen.add((i / puzzle.w) | 0);
      seen.add(puzzle.h + (i % puzzle.w));
    }
  }
  return [...seen];
}

// Depth-first search from `grid`, propagating first with `seed`. Returns
// the solved board, or null when this branch is exhausted or out of work.
function search(puzzle, grid, ws, seed) {
  if (ws.exhausted) return null;
  const status = propagate(puzzle, grid, ws, seed);
  if (status === 'solved') return grid;
  if (status !== 'stuck') {
    if (status === 'out') ws.exhausted = true;
    return null;
  }
  const branch = pickBranchLine(puzzle, grid);
  if (!branch) return null;
  const clue = branch.isRow ? puzzle.rowClues[branch.index] : puzzle.colClues[branch.index];
  const line = readBranchLine(puzzle, grid, branch);
  const options = enumeratePlacements(line, clue, PLACEMENT_CAP);
  if (options !== null && options.length === 0) return null; // no placement fits: contradiction
  if (options !== null) {
    for (const placement of options) {
      const child = grid.slice();
      writeBranchLine(puzzle, child, branch, placement);
      const found = search(puzzle, child, ws, diffSeed(puzzle, grid, child));
      if (found) return found;
      if (ws.exhausted) return null;
    }
    return null;
  }
  // Too many placements (or none, which propagation should have caught):
  // branch on the line's first open cell, black first.
  for (const value of [BLACK, WHITE]) {
    const child = grid.slice();
    child[branch.first] = value;
    const found = search(puzzle, child, ws, diffSeed(puzzle, grid, child));
    if (found) return found;
    if (ws.exhausted) return null;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Guided guessing on big boards: sum-product message passing
// ---------------------------------------------------------------------------

// One line as a factor: the line constraint is an acyclic graph of block
// and gap moves, so sum-product on it gives exact cell marginals for
// independent incoming weights. Messages passed around the whole board are
// approximate — they only choose guesses, and every finished board is
// still checked exactly against every clue.
//
// `incoming` holds the other axis's log-odds per cell (positive favours
// BLACK); `outgoing` receives this line's log-odds, with the other axis's
// contribution removed so its evidence is not counted twice. Updates are
// damped (0.4 old, 0.6 new) and clipped to [-8, 8] to keep the weights of
// 70-cell lines in range.
function makeBeliefLine(cellIds, clue) {
  const n = cellIds.length;
  const k = clue.length;
  let slack = n - (k > 0 ? k - 1 : 0);
  for (const size of clue) slack -= size;
  const stride = slack + 1;
  const states = (k + 1) * stride;
  const prefix = new Int16Array(k + 1);
  for (let b = 0; b < k; b++) prefix[b + 1] = prefix[b] + clue[b];
  const startOf = (b, g) => prefix[b] + (b < k ? b : k > 0 ? k - 1 : 0) + g;
  const fwd = new Float64Array(states);
  const bwd = new Float64Array(states);
  const logIn = new Float64Array(n + 1);
  const blankBefore = new Uint16Array(n + 1);
  const fillMass = new Float64Array(n);
  const blankMass = new Float64Array(n);

  return function update(grid, incoming, outgoing) {
    logIn[0] = 0;
    blankBefore[0] = 0;
    for (let i = 0; i < n; i++) {
      logIn[i + 1] = logIn[i] + incoming[cellIds[i]];
      blankBefore[i + 1] = blankBefore[i] + (grid[cellIds[i]] === WHITE ? 1 : 0);
    }
    fwd.fill(0);
    fwd[0] = 1;
    for (let b = 0; b <= k; b++) {
      for (let g = 0; g <= slack; g++) {
        const s = b * stride + g;
        if (fwd[s] === 0) continue;
        const p = startOf(b, g);
        if (g < slack && grid[cellIds[p]] !== BLACK) fwd[s + 1] += fwd[s];
        if (b < k) {
          const end = p + clue[b];
          if (blankBefore[end] === blankBefore[p] && (b + 1 === k || grid[cellIds[end]] !== BLACK)) {
            fwd[s + stride] += fwd[s] * Math.exp(logIn[end] - logIn[p]);
          }
        }
      }
    }
    if (fwd[states - 1] === 0) return false;
    bwd.fill(0);
    bwd[states - 1] = 1;
    fillMass.fill(0);
    blankMass.fill(0);
    for (let b = k; b >= 0; b--) {
      for (let g = slack; g >= 0; g--) {
        const s = b * stride + g;
        const p = startOf(b, g);
        if (g < slack && grid[cellIds[p]] !== BLACK) {
          const suffix = bwd[s + 1];
          bwd[s] += suffix;
          blankMass[p] += fwd[s] * suffix;
        }
        if (b < k) {
          const end = p + clue[b];
          if (blankBefore[end] === blankBefore[p] && (b + 1 === k || grid[cellIds[end]] !== BLACK)) {
            const weight = Math.exp(logIn[end] - logIn[p]);
            const suffix = weight * bwd[s + stride];
            bwd[s] += suffix;
            const mass = fwd[s] * suffix;
            for (let i = p; i < end; i++) fillMass[i] += mass;
            if (b + 1 < k) blankMass[end] += mass;
          }
        }
      }
    }
    for (let i = 0; i < n; i++) {
      const cell = cellIds[i];
      if (grid[cell] !== UNKNOWN) {
        outgoing[cell] = 0;
        continue;
      }
      const evidence = Math.log(fillMass[i] / blankMass[i]) - incoming[cell];
      const clipped = Math.max(-8, Math.min(8, evidence));
      outgoing[cell] = 0.4 * outgoing[cell] + 0.6 * clipped;
    }
    return true;
  };
}

// One guided attempt on a copy of `root`: alternate exact propagation with
// belief passes, fixing the most confident open cells in batches of
// `fraction` of the open cells. When few cells are left, hand the board to
// probing and search. Returns a verified board, or null.
function guidedAttempt(puzzle, root, ws, fraction) {
  const { w, h } = puzzle;
  const grid = root.slice();
  const rowIds = (y) => Array.from({ length: w }, (_, x) => y * w + x);
  const colIds = (x) => Array.from({ length: h }, (_, y) => y * w + x);
  const rowBelief = puzzle.rowClues.map((clue, y) => makeBeliefLine(rowIds(y), clue));
  const colBelief = puzzle.colClues.map((clue, x) => makeBeliefLine(colIds(x), clue));
  const rowMsg = new Float64Array(grid.length);
  const colMsg = new Float64Array(grid.length);
  const confidence = new Float64Array(grid.length);
  const open = [];
  for (let round = 0; round < 70; round++) {
    const status = propagate(puzzle, grid, ws, 'all');
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null;
    open.length = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) open.push(i);
    if (open.length <= Math.ceil(grid.length / 12)) {
      const probeStatus = probeCells(puzzle, grid, ws);
      if (probeStatus === 'solved') return grid;
      if (probeStatus === 'stuck') return search(puzzle, grid, ws, 'all');
      return null;
    }
    const passes = round === 0 ? 12 : 3;
    for (let pass = 0; pass < passes; pass++) {
      for (const update of rowBelief) if (!update(grid, colMsg, rowMsg)) return null;
      for (const update of colBelief) if (!update(grid, rowMsg, colMsg)) return null;
    }
    for (const i of open) confidence[i] = rowMsg[i] + colMsg[i];
    open.sort((a, b) => Math.abs(confidence[b]) - Math.abs(confidence[a]));
    const take = Math.ceil(open.length * fraction);
    for (let j = 0; j < take; j++) {
      const i = open[j];
      grid[i] = confidence[i] >= 0 ? BLACK : WHITE;
    }
  }
  return null;
}

// ---------------------------------------------------------------------------
// One puzzle
// ---------------------------------------------------------------------------

function solveOne(puzzle) {
  const { w, h } = puzzle;
  const side = Math.max(w, h);
  const budget = side <= 30 ? BUDGET_SMALL : side <= 50 ? BUDGET_MID : BUDGET_BIG;
  const ws = makeWorkspace(puzzle, budget);
  const grid = new Int8Array(w * h);
  if (side > 30) {
    for (const fraction of [0.04, 0.015]) {
      ws.work = 0;
      ws.limit = BUDGET_GUIDED;
      ws.exhausted = false;
      const attempt = guidedAttempt(puzzle, grid, ws, fraction);
      if (attempt !== null && fullGridFits(puzzle, attempt)) return { board: attempt, ok: true };
    }
    ws.work = 0;
    ws.limit = budget;
    ws.exhausted = false;
  }
  // Probe once at the root: it settles most cells, and the search that
  // follows only has to finish what probing left ambiguous.
  const probeStatus = probeCells(puzzle, grid, ws);
  if (probeStatus === 'solved') return { board: grid, ok: true };
  if (probeStatus === 'contradiction' || probeStatus === 'out') return { board: grid, ok: false };
  const found = search(puzzle, grid, ws, 'all');
  return { board: found !== null ? found : grid, ok: found !== null };
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const clue = (line) => (line.trim() === '0' ? [] : line.trim().split(/\s+/).map(Number));
  return {
    w: width,
    h: height,
    rowClues: lines.slice(1, 1 + height).map(clue),
    colClues: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(INPUT_DIR).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  const { board } = solveOne(puzzle);
  const rows = [];
  for (let y = 0; y < puzzle.h; y++) {
    let line = '';
    for (let x = 0; x < puzzle.w; x++) line += board[y * puzzle.w + x] === BLACK ? '#' : '.';
    rows.push(line);
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), rows.join('\n') + '\n');
}
