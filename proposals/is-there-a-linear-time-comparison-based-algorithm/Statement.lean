/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B149db-TC856): is there a
linear-time comparison-based algorithm for directed `s`–`t` bottleneck paths?

Source: Yaroslav Gorbachev, arXiv:2608.04279v2 (2026), abstract: "Whether directed s-t BP admits
such an algorithm has remained open since Gabow and Tarjan gave their O(m log* n)-time
algorithm", where "such" means a linear-time comparison-based algorithm. The paper refutes the
claimed deterministic linear-time comparison-based algorithm of Chechik, Kaplan, Thorup, Zamir
and Zwick (STACS 2016) for deterministic graphical games and reduces directed `s`–`t` BP to
them. The best comparison-based bound is the randomized `O(m β(m, n))` of the same Chechik et al.
paper.

What `Goal` states: there are a fixed program and a constant `c` such that for every directed
graph with `n ≥ 2` vertices and `m` edges, distinct `s, t` and integer weights, the program,
run with any coin string of length `L = c (n + m + 1)`, halts within `L` steps, and for at least
2/3 of the coin strings it outputs an edge whose weight equals the minimum over `s`–`t` walks of
the maximum edge weight (or `m` if `t` is unreachable from `s`).

Randomness: the source does not require determinism, so `Goal` allows randomized algorithms
(Monte Carlo with worst-case linear time and error at most 1/3). This covers deterministic
algorithms (ignore the coins) and Las Vegas algorithms with expected linear time (stop after
three times the expected time; by Markov's inequality the error is at most 1/3).

Model: a word RAM with `2(⌊log₂(n+m+2)⌋+2)`-bit words, indirect addressing and the usual
arithmetic, whose memory initially holds `[n, m, s, t, u₀, v₀, …]` (the graph without weights),
plus two extra instructions: `cmpEdge d a b` writes `1` iff `w(edge regs a) ≤ w(edge regs b)`
(weights are accessed only by comparisons; out-of-range indices compare `false`), and
`coin d a` writes coin number `regs a` (coins beyond `L` read `0`). The output is the halting
register. Bottlenecks are taken over walks, which gives the same value as over paths.
Checks: not trivially true (time is linear in `n + m` and weights are only compared); not a known
theorem (best is `O(m log* n)` deterministic, `O(m β(m,n))` randomized); degenerate cases are
excluded by `n ≥ 2` and `s ≠ t`, and unreachable `t` has a defined output.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace Boundless.Problems.Curated.DirectedBottleneckPathLinearComparison

/-- A directed graph on `Fin n` given by its edge list. -/
structure DiGraph (n : Nat) where
  edges : List (Fin n × Fin n)

/-- A walk from `s` to `t` (list of edge indices) all of whose edges weigh at most `b`. -/
def WalkWithin {n : Nat} (G : DiGraph n) (w : Fin G.edges.length → Int) (b : Int) :
    Fin n → Fin n → List (Fin G.edges.length) → Prop
  | s, t, [] => s = t
  | s, t, e :: es => (G.edges[e.val]'e.isLt).1 = s ∧ w e ≤ b ∧
      WalkWithin G w b (G.edges[e.val]'e.isLt).2 t es

def ReachWithin {n : Nat} (G : DiGraph n) (w : Fin G.edges.length → Int) (s t : Fin n)
    (b : Int) : Prop := ∃ walk, WalkWithin G w b s t walk

/-- `t` is reachable from `s`. -/
def Reach {n : Nat} (G : DiGraph n) (s t : Fin n) : Prop := ReachWithin G (fun _ => 0) s t 0

/-- Edge `e` has the optimal bottleneck weight. -/
def IsOptimal {n : Nat} (G : DiGraph n) (w : Fin G.edges.length → Int) (s t : Fin n)
    (e : Fin G.edges.length) : Prop :=
  ReachWithin G w s t (w e) ∧ ∀ b, ReachWithin G w s t b → w e ≤ b

/-- Instructions: word-RAM operations, a weight comparison and a coin read. -/
inductive Instr where
  | loadConst (dst val : Nat)
  | mov (dst src : Nat)
  | loadInd (dst addrReg : Nat)
  | storeInd (addrReg src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | bitAnd (dst a b : Nat)
  | bitOr (dst a b : Nat)
  | bitXor (dst a b : Nat)
  | shl (dst a b : Nat)
  | shr (dst a b : Nat)
  | cmpEdge (dst a b : Nat)
  | coin (dst a : Nat)
  | jz (reg target : Nat)
  | jlt (a b target : Nat)
  | halt (outReg : Nat)

abbrev Prog := List Instr

structure State where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

def mask (wb x : Nat) : Nat := x % 2 ^ wb

def State.set (st : State) (wb d v : Nat) : State :=
  { st with pc := st.pc + 1, regs := fun r => if r = d then mask wb v else st.regs r }

/-- One step with word size `wb`, comparison oracle `cmp` and coins `coins`. -/
def step (wb : Nat) (cmp : Nat → Nat → Bool) (coins : Nat → Bool) (prog : Prog) (st : State) :
    State :=
  if st.halted then st else
  match prog[st.pc]? with
  | none => { st with halted := true, output := 0 }
  | some i =>
    match i with
    | .loadConst d v => st.set wb d v
    | .mov d s => st.set wb d (st.regs s)
    | .loadInd d a => st.set wb d (st.mem (st.regs a))
    | .storeInd a s =>
        { st with pc := st.pc + 1, mem := fun m => if m = st.regs a then st.regs s else st.mem m }
    | .add d a b => st.set wb d (st.regs a + st.regs b)
    | .sub d a b => st.set wb d (st.regs a - st.regs b)
    | .mul d a b => st.set wb d (st.regs a * st.regs b)
    | .div d a b => st.set wb d (if st.regs b = 0 then 0 else st.regs a / st.regs b)
    | .bitAnd d a b => st.set wb d (st.regs a &&& st.regs b)
    | .bitOr d a b => st.set wb d (st.regs a ||| st.regs b)
    | .bitXor d a b => st.set wb d (st.regs a ^^^ st.regs b)
    | .shl d a b => st.set wb d (st.regs a <<< min wb (st.regs b))
    | .shr d a b => st.set wb d (st.regs a >>> min wb (st.regs b))
    | .cmpEdge d a b => st.set wb d (if cmp (st.regs a) (st.regs b) then 1 else 0)
    | .coin d a => st.set wb d (if coins (st.regs a) then 1 else 0)
    | .jz r tgt => { st with pc := if st.regs r = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .halt r => { st with halted := true, output := st.regs r }

def runSteps (wb : Nat) (cmp : Nat → Nat → Bool) (coins : Nat → Bool) (prog : Prog) :
    Nat → State → State
  | 0, st => st
  | k + 1, st => runSteps wb cmp coins prog k (step wb cmp coins prog st)

/-- Initial state: input words in memory, input length in register 0. -/
def init (wb : Nat) (input : List Nat) : State :=
  { pc := 0, regs := fun r => if r = 0 then mask wb input.length else 0,
    mem := fun a => mask wb (input.getD a 0), halted := false, output := 0 }

/-- `[n, m, s, t, u₀, v₀, …]`, without weights. -/
def encodeInput {n : Nat} (G : DiGraph n) (s t : Fin n) : List Nat :=
  [n, G.edges.length, s.val, t.val] ++ G.edges.flatMap fun e => [e.1.val, e.2.val]

/-- Comparison oracle on edge indices. -/
def cmpOracle {m : Nat} (w : Fin m → Int) (i j : Nat) : Bool :=
  if hi : i < m then (if hj : j < m then decide (w ⟨i, hi⟩ ≤ w ⟨j, hj⟩) else false) else false

/-- The output is correct. -/
def Correct {n : Nat} (G : DiGraph n) (w : Fin G.edges.length → Int) (s t : Fin n)
    (out : Nat) : Prop :=
  (Reach G s t → ∃ h : out < G.edges.length, IsOptimal G w s t ⟨out, h⟩) ∧
    (¬ Reach G s t → out = G.edges.length)

/-- A (possibly randomized) linear-time comparison-based directed `s`–`t` bottleneck path
    algorithm with error at most 1/3. -/
def Goal : Prop :=
  ∃ (prog : Prog) (c : Nat), ∀ (n : Nat) (G : DiGraph n) (s t : Fin n)
    (w : Fin G.edges.length → Int), 2 ≤ n → s ≠ t →
    let m := G.edges.length
    let wb := 2 * (Nat.log2 (n + m + 2) + 2)
    let L := c * (n + m + 1)
    let final := fun coins : Fin L → Bool =>
      runSteps wb (cmpOracle w) (fun i => if h : i < L then coins ⟨i, h⟩ else false) prog L
        (init wb (encodeInput G s t))
    (∀ coins, (final coins).halted = true) ∧
    ∃ good : Finset (Fin L → Bool), 2 * 2 ^ L ≤ 3 * good.card ∧
      ∀ coins ∈ good, Correct G w s t (final coins).output

end Boundless.Problems.Curated.DirectedBottleneckPathLinearComparison
