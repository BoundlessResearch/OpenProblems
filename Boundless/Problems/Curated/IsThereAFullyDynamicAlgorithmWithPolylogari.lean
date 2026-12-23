/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B146db-DB731): is there a
fully dynamic algorithm with polylogarithmic (amortized) time per operation for `k`-core
membership on planar graphs, `k = 3, 4, 5`?

Source: Y. S. Couto and C. G. Fernandes, Hardness of Dynamic Core and Truss Decompositions
(arXiv:2509.13584v2; WAOA 2025), Section 7: "Even though the maximum core value on a planar graph
is 5, it is not yet known whether the k-core problem on planar graphs has an efficient dynamic or
parallel algorithm"; Section 8 lists "Is there an efficient algorithm for dynamic planar k-core or
is the planar case also hard?". On general graphs they show that fully dynamic `k`-core (`k ≥ 3`)
has no polylogarithmic worst-case algorithm unless P ⊆ IPL and no amortized `O(n^{1/2−δ})`-update,
`O(n^{1−δ})`-query algorithm under OMv; Section 6 gives a fully dynamic 2-core algorithm with
amortized `⟨O(m log n), O(log² n), O(log n)⟩` time; Section 7 shows that no planarizing gadget for
`k`-core exists. On planar graphs the `6`-core is always empty.

What `Goal` states: for `k ∈ {3,4,5}` and every polynomial horizon `(n+1)^a` there are a word-RAM
data structure (initialisation, insert, delete and query programs, possibly using a random table)
and constants such that for every `n ≥ 1` and every operation sequence on `{0, …, n−1}` of length
`L ≤ (n+1)^a`, fixed in advance and keeping the graph planar, with probability at least `2/3`:
initialisation halts within `C (n+1)^e` steps, the whole sequence is served within a total of
`C (L + n) (⌊log₂ n⌋ + 1)^p` steps, and every query answers correctly whether its vertex lies in
the `k`-core of the current graph.

Amortized versus worst case: the source asks for an "efficient" dynamic algorithm without
specifying the time measure, and its own positive result (2-core) is amortized; `Goal` therefore
asks for AMORTIZED polylogarithmic time, in the source's (lenient) sense that `x` updates and `y`
queries take `O((x + m₀) u + (y + m₀) q)` total time, `m₀ ≤ 3n` being the maximum number of edges.
A worst-case polylogarithmic algorithm satisfies `Goal`; a hardness result for amortized planar
`k`-core would refute it. A deterministic algorithm satisfies `Goal` as well (it succeeds for every
table).

Cost model: the word RAM of `Boundless.Problems.Curated.DynamicBiconnectivityWorstCase` (copied):
`w = c (⌊log₂ n⌋ + 1)`-bit words, unit-cost `+ − × div mod and or xor shl shr` modulo `2^w`,
indirect load/store, jumps, `rnd` reading a uniformly random table `ρ : [2^w] → [2^w]` fixed before
the run (oblivious adversary); memory persists between operations, an operation starts with its
arguments in registers `0, 1`, a query answers by a nonzero register `0`. Halting costs no step.

Modelling choices: the graph starts empty on vertices `{0, …, n−1}`; valid operations insert an
absent edge between distinct vertices whose insertion keeps the graph planar, delete a present
edge, or query a vertex `< n`; the sequence is followed up to its first invalid operation.
Planarity is a straight-line drawing (Fáry's theorem), as in `PlanarKCoreNC`; `v` is in the
`k`-core iff some vertex set containing `v` induces minimum degree at least `k`.
-/
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

namespace Boundless.Problems.Curated.DynamicPlanarKCorePolylog

/-- Arithmetic and bitwise operations. -/
inductive ALU where
  | add | sub | mul | div | mod | and | or | xor | shl | shr

/-- Word-RAM instructions, with `rnd` reading the random table. -/
inductive Instr where
  | const (d c : ℕ)
  | alu (op : ALU) (d a b : ℕ)
  | load (d a : ℕ)
  | store (a b : ℕ)
  | rnd (d a : ℕ)
  | jlt (a b target : ℕ)
  | jmp (target : ℕ)
  | halt

/-- Machine state. -/
structure State where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- Apply an ALU operation (before reduction modulo `2^w`). -/
def ALU.apply : ALU → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl, x, y => x <<< y
  | .shr, x, y => x >>> y

/-- Update a function at one point. -/
def upd (f : ℕ → ℕ) (i v : ℕ) : ℕ → ℕ := fun j => if j = i then v else f j

/-- Entry `i` of the random table (`0` outside its range). -/
def lookup {w : ℕ} (ρ : Fin (2 ^ w) → Fin (2 ^ w)) (i : ℕ) : ℕ :=
  if h : i < 2 ^ w then (ρ ⟨i, h⟩).val else 0

/-- Execute one non-halting instruction with word size `w` and random table `ρ`. -/
def exec {w : ℕ} (ρ : Fin (2 ^ w) → Fin (2 ^ w)) (s : State) : Instr → State
  | .const d c => { s with pc := s.pc + 1, reg := upd s.reg d (c % 2 ^ w) }
  | .alu op d a b => { s with pc := s.pc + 1, reg := upd s.reg d (op.apply (s.reg a) (s.reg b) % 2 ^ w) }
  | .load d a => { s with pc := s.pc + 1, reg := upd s.reg d (s.mem (s.reg a)) }
  | .store a b => { s with pc := s.pc + 1, mem := upd s.mem (s.reg a) (s.reg b) }
  | .rnd d a => { s with pc := s.pc + 1, reg := upd s.reg d (lookup ρ (s.reg a)) }
  | .jlt a b t => { s with pc := if s.reg a < s.reg b then t else s.pc + 1 }
  | .jmp t => { s with pc := t }
  | .halt => s

/-- Run for at most `fuel` steps; `some (final state, steps taken)` if it halts in time. -/
def run (prog : List Instr) {w : ℕ} (ρ : Fin (2 ^ w) → Fin (2 ^ w)) :
    ℕ → State → Option (State × ℕ)
  | 0, _ => none
  | fuel + 1, s =>
      match prog.getD s.pc .halt with
      | .halt => some (s, 0)
      | i => (run prog ρ fuel (exec ρ s i)).map fun r => (r.1, r.2 + 1)

/-- A dynamic data structure: four programs. -/
structure DataStructure where
  init : List Instr
  insert : List Instr
  delete : List Instr
  query : List Instr

/-- Operations. -/
inductive Op where
  | insert (u v : ℕ)
  | delete (u v : ℕ)
  | query (u : ℕ)

/-- Adjacency in the undirected graph with edge list `E`. -/
def Adj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- Two closed segments `ab` and `cd` in `ℝ²` meet. -/
def SegmentsMeet (a b c d : ℝ × ℝ) : Prop :=
  ∃ t s : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
    a.1 + t * (b.1 - a.1) = c.1 + s * (d.1 - c.1) ∧ a.2 + t * (b.2 - a.2) = c.2 + s * (d.2 - c.2)

/-- The graph on `{0, …, n−1}` with edge list `E` has a straight-line planar drawing: distinct
vertices at distinct points, no vertex on a non-incident edge, vertex-disjoint edges disjoint. -/
def Planar (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∃ pos : ℕ → ℝ × ℝ,
    (∀ u v, u < n → v < n → pos u = pos v → u = v) ∧
    (∀ u v z, Adj E u v → z < n → z ≠ u → z ≠ v →
      ¬ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        pos z = ((pos u).1 + t * ((pos v).1 - (pos u).1), (pos u).2 + t * ((pos v).2 - (pos u).2))) ∧
    (∀ u₁ v₁ u₂ v₂, Adj E u₁ v₁ → Adj E u₂ v₂ → u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      ¬ SegmentsMeet (pos u₁) (pos v₁) (pos u₂) (pos v₂))

/-- `v` lies in the `k`-core: some vertex set containing `v` induces minimum degree `≥ k`. -/
def InCore (E : List (ℕ × ℕ)) (k v : ℕ) : Prop :=
  ∃ S : Finset ℕ, v ∈ S ∧ ∀ x ∈ S, k ≤ (S.filter fun y => (x, y) ∈ E ∨ (y, x) ∈ E).card

/-- Edge list after an operation. -/
def Op.next (E : List (ℕ × ℕ)) : Op → List (ℕ × ℕ)
  | .insert u v => (u, v) :: E
  | .delete u v => E.filter fun e => e ≠ (u, v) ∧ e ≠ (v, u)
  | .query _ => E

/-- Validity on the current (planar) edge list: insertions keep the graph planar. -/
def Op.Valid (n : ℕ) (E : List (ℕ × ℕ)) : Op → Prop
  | .insert u v => u < n ∧ v < n ∧ u ≠ v ∧ ¬ Adj E u v ∧ Planar n ((u, v) :: E)
  | .delete u v => u < n ∧ v < n ∧ u ≠ v ∧ Adj E u v
  | .query u => u < n

/-- Program serving an operation. -/
def DataStructure.prog (D : DataStructure) : Op → List Instr
  | .insert _ _ => D.insert
  | .delete _ _ => D.delete
  | .query _ => D.query

/-- Registers `0, 1` hold the arguments. -/
def Op.args : Op → ℕ × ℕ
  | .insert u v => (u, v)
  | .delete u v => (u, v)
  | .query u => (u, 0)

/-- Start state of an operation with memory `M`. -/
def opStart (o : Op) (M : ℕ → ℕ) : State :=
  ⟨0, fun i => if i = 0 then o.args.1 else if i = 1 then o.args.2 else 0, M⟩

/-- With table `ρ`, the sequence (up to its first invalid operation) is served within a total of
`budget` steps and every query answers `k`-core membership correctly. -/
def Serves (D : DataStructure) (n k : ℕ) {w : ℕ} (ρ : Fin (2 ^ w) → Fin (2 ^ w)) :
    ℕ → (ℕ → ℕ) → List (ℕ × ℕ) → List Op → Prop
  | _, _, _, [] => True
  | budget, M, E, o :: os =>
      o.Valid n E → ∃ (s : State) (t : ℕ), run (D.prog o) ρ (budget + 1) (opStart o M) = some (s, t) ∧
        (match o with
          | .query u => (s.reg 0 ≠ 0 ↔ InCore E k u)
          | _ => True) ∧
        Serves D n k ρ (budget - t) s.mem (o.next E) os

/-- With table `ρ`, initialisation halts within `Tinit` steps and `os` is served within total
time `T`. -/
def Succeeds (D : DataStructure) (n k w Tinit T : ℕ) (os : List Op)
    (ρ : Fin (2 ^ w) → Fin (2 ^ w)) : Prop :=
  ∃ s₀ : State × ℕ, run D.init ρ Tinit ⟨0, fun i => if i = 0 then n else 0, fun _ => 0⟩ = some s₀ ∧
    Serves D n k ρ T s₀.1.mem [] os

/-- Fully dynamic planar `k`-core (`k = 3, 4, 5`) with amortized polylogarithmic time. -/
def Goal : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 5 → ∀ a : ℕ, ∃ (D : DataStructure) (c C e p : ℕ), 1 ≤ c ∧
    ∀ n : ℕ, 1 ≤ n → ∀ os : List Op, os.length ≤ (n + 1) ^ a →
      let w := c * (Nat.log 2 n + 1)
      2 * Nat.card (Fin (2 ^ w) → Fin (2 ^ w)) ≤
        3 * Nat.card {ρ : Fin (2 ^ w) → Fin (2 ^ w) //
          Succeeds D n k w (C * (n + 1) ^ e) (C * (os.length + n) * (Nat.log 2 n + 1) ^ p) os ρ}

end Boundless.Problems.Curated.DynamicPlanarKCorePolylog
