/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B156db-DB758): the
Pătraşcu–Roditty (2010) conjecture that any constant-time static data structure answering
set-disjointness queries over a polylogarithmic universe needs almost quadratic space.

Source: S. Garg, S. He, Y. Li, P. A. Papakonstantinou, X. Yang, "Systematic Data Structure Lower
Bounds via the Query-with-Sketch Model" (arXiv:2609.18024v1). Its
abstract states that "our results provide new unconditional evidence toward a conjecture of
Pătraşcu and Roditty (2010) on the space required for constant-time set-disjointness queries"; the
conjecture itself is recalled and left open in its Section 1.1. In Pătraşcu and Roditty's original
form the space lower bound is Ω̃(N²) (that is, N² divided by a polylogarithmic factor).

What `Goal` states: fix a probe count `t`, a word-size constant `Cw` and a slack `delta > 0`. Then
there is a universe exponent `c` (the universe is `U = (⌊log₂ N⌋+1)^c`, polylogarithmic in the
number `N` of stored sets) for which no uniform constant `Cs` bounds the space of a correct
`t`-probe cell-probe scheme by `Cs · N^(2−delta)`: for every candidate `Cs` some `N ≥ 4` needs more
space. A cell-probe scheme stores `A : Fin N → Finset (Fin U)` in `S` words of `w = Cw·(⌊log₂ N⌋+1)`
bits and answers each query `(i, j)` by an adaptive depth-`t` decision tree fixed in advance, with
`evalTree = true ↔ A i and A j are disjoint`.

Modelling choices and strength caveats:
* Weaker than the original conjecture. `Goal` asks only that the space is not `O(N^(2−delta))` for
  every `delta > 0`; Pătraşcu–Roditty ask for the sharper almost-quadratic Ω̃(N²) = N²/polylog(N).
  Proving `Goal` would give `N^(2−o(1))`, which is evidence toward but strictly weaker than their
  conjecture.
* Infinitely often. The bound is stated as the negation of a uniform upper bound: for each `Cs`
  there is some `N ≥ 4` beyond reach. This is an infinitely-often lower bound, not a bound that
  holds for all large `N` (it does not assert the space is not `O(N^(2−delta))` eventually).
* Static, adaptive cell probes. The query trees are adaptive (each probe may depend on previously
  read words) but fixed before the family, with constant depth `t`; this is the standard static
  cell-probe model. Related site entries: CS-F-CPLX-0257 (Strong SetDisjointness, a word-RAM
  space–time trade-off with total input size N) and CS-A-SYS-0028 (the multiphase problem) are
  related but distinct — neither is this polylogarithmic-universe cell-probe space conjecture.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Curated.PatrascuRodittySetDisjointness

/-- A static cell-probe data structure with `S` memory cells of `w`-bit words (`Fin (2^w)`)
    and an adaptive `t`-probe decision tree for each query `(i, j)`. -/
inductive CellProbeTree (S w : Nat) : Nat → Type where
  | answer : {t : Nat} → Bool → CellProbeTree S w t
  | probe : {t : Nat} → Fin S → (Fin (2 ^ w) → CellProbeTree S w t) → CellProbeTree S w (t + 1)

/-- Evaluate a cell-probe decision tree on memory contents `mem : Fin S → Fin (2^w)`. -/
def evalTree {S w : Nat} (mem : Fin S → Fin (2 ^ w)) :
    {t : Nat} → CellProbeTree S w t → Bool
  | _, CellProbeTree.answer b => b
  | _, CellProbeTree.probe addr cont => evalTree mem (cont (mem addr))

/-- A static cell-probe scheme for set-disjointness on `N` subsets of universe `Fin U`:
    preprocessing maps a family `A : Fin N → Finset (Fin U)` to memory `Fin S → Fin (2^w)`, and a
    fixed query tree `query i j` of depth `t` (independent of `A`) answers whether `A i ∩ A j = ∅`. -/
structure SetDisjCellProbe (N U S w t : Nat) where
  preprocess : (Fin N → Finset (Fin U)) → (Fin S → Fin (2 ^ w))
  query : Fin N → Fin N → CellProbeTree S w t
  correct : ∀ (A : Fin N → Finset (Fin U)) (i j : Fin N),
    evalTree (preprocess A) (query i j) = true ↔ Disjoint (A i) (A j)

/--
**DB758 (Pătraşcu & Roditty 2010; Garg, He, Li, Papakonstantinou & Yang 2026, arXiv:2609.18024):**
For every constant probe count `t`, word-size constant `Cw` and slack `delta > 0`, there is a
polylogarithmic universe exponent `c` for which no constant-probe static cell-probe data structure
for set-disjointness over universe `U = (⌊log₂ N⌋+1)^c` with word size `w = Cw·(⌊log₂ N⌋+1)` uses
`O(N^(2−delta))` space (infinitely-often lower bound).
-/
def Goal : Prop :=
  ∀ (t Cw : Nat) (delta : Real), delta > 0 →
    ∃ (c : Nat),
      ¬ ∃ (Cs : Real), Cs > 0 ∧
        ∀ (N : Nat), N ≥ 4 →
          let U := (Nat.log2 N + 1) ^ c
          let w := Cw * (Nat.log2 N + 1)
          ∃ (S : Nat),
            (S : Real) ≤ Cs * ((N : Real) ^ (2 - delta)) ∧
            Nonempty (SetDisjCellProbe N U S w t)

end Boundless.Problems.Curated.PatrascuRodittySetDisjointness
