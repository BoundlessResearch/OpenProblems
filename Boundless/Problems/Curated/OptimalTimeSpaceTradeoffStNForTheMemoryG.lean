import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# TC1192: Optimal Time-Space Tradeoff ST = Omega~(n^2) for the Memory Game in General Branching Programs

Reference:
  Amit Chakrabarti and Yining Chen,
  "Time-Space Tradeoffs for the Memory Game" (2017/2018),
  arXiv:1712.01330v2, Abstract & Section 1.

Conjecture:
  In the Memory Game with n matching pairs of cards (2n cards total, alphabet
  size R >= n), any general R-way layered branching program of length T and
  width at most 2^S that finds all n matching pairs satisfies
  ST = \widetilde{\Omega}(n^2), i.e., there exist constants c, k, N0 such that
  for all n >= N0, R >= n, and any such branching program,
  c * S * T * (log2 n + 1)^k >= n^2.
-/

namespace DriveCurated.Batch233.TC1192

private theorem two_pow_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => by decide
  | k + 1 => by
      have hk := two_pow_pos k
      change 0 < 2 ^ k * 2
      omega

/-- Number of cards in deck `x` having value `v`. -/
def countValue (n R : Nat) (x : Fin (2 * n) → Fin R) (v : Fin R) : Nat :=
  ((List.finRange (2 * n)).filter (fun i => x i == v)).length

/-- A valid deck of `2 * n` cards consists of `n` distinct card values from `Fin R`,
each appearing at exactly two positions. -/
def ValidDeck (n R : Nat) (x : Fin (2 * n) → Fin R) : Prop :=
  ∀ v : Fin R, countValue n R x v = 0 ∨ countValue n R x v = 2

/-- A canonically ordered matching-pair triple `(i, j, v)` (`i < j`). -/
abbrev MatchTriple (n R : Nat) : Type :=
  Fin (2 * n) × Fin (2 * n) × Fin R

/-- Predicate checking that `(i, j, v)` is a valid ordered matching pair in `x`. -/
def IsMatchIn {n R : Nat} (x : Fin (2 * n) → Fin R) (m : MatchTriple n R) : Prop :=
  m.1 < m.2.1 ∧ x m.1 = m.2.2 ∧ x m.2.1 = m.2.2

/-- A general layered `R`-way branching program of length `T` and width at most `2 ^ S`
on `2 * n` input cards over alphabet `Fin R`, outputting matching-pair triples along edges. -/
structure MemoryBP (n R S T : Nat) where
  query : Fin T → Fin (2 ^ S) → Fin (2 * n)
  next : Fin T → Fin (2 ^ S) → Fin R → Fin (2 ^ S)
  out : Fin T → Fin (2 ^ S) → Fin R → List (MatchTriple n R)

/-- Single execution step of `bp` at layer `t` on deck `x`. -/
def MemoryBP.step {n R S T : Nat} (bp : MemoryBP n R S T) (x : Fin (2 * n) → Fin R)
    (t : Fin T) (st : Fin (2 ^ S) × List (MatchTriple n R)) :
    Fin (2 ^ S) × List (MatchTriple n R) :=
  let (s, acc) := st
  let q := bp.query t s
  let v := x q
  (bp.next t s v, acc ++ bp.out t s v)

/-- Output list collected by running `bp` from the start vertex `0` across all `T` layers. -/
def MemoryBP.runOutputs {n R S T : Nat} (bp : MemoryBP n R S T)
    (x : Fin (2 * n) → Fin R) : List (MatchTriple n R) :=
  let s0 : Fin (2 ^ S) := ⟨0, two_pow_pos S⟩
  ((List.finRange T).foldl (fun st t => bp.step x t st) (s0, [])).2

/-- `bp` clears deck `x` if it outputs `n` distinct valid ordered matching pairs.
Since a valid deck has exactly `n` pairs `(i, j)` with `i < j` and `x i = x j`,
this forces all `n` matches to be found. -/
def ClearsDeck {n R S T : Nat} (bp : MemoryBP n R S T)
    (x : Fin (2 * n) → Fin R) : Prop :=
  let outs := bp.runOutputs x
  outs.length = n ∧ outs.Nodup ∧ ∀ m ∈ outs, IsMatchIn x m

/-- `bp` clears every valid deck of `2 * n` cards over `Fin R`. -/
def ClearsAllDecks {n R S T : Nat} (bp : MemoryBP n R S T) : Prop :=
  ∀ x : Fin (2 * n) → Fin R, ValidDeck n R x → ClearsDeck bp x

/-- **Main Conjecture (`arXiv:1712.01330`, Abstract & Section 1)**:
For the Memory Game, every general `R`-way branching program (`R >= n`) of length `T`
and space `S` (width `2^S`) clearing all valid decks satisfies `S * T = \widetilde{\Omega}(n^2)`. -/
def MemoryGameGeneralBPConjecture : Prop :=
  ∃ c k N₀ : Nat, 0 < c ∧
    ∀ n R S T : Nat, N₀ ≤ n → n ≤ R →
      Nonempty { bp : MemoryBP n R S T // ClearsAllDecks bp } →
        c * S * T * (Nat.log2 n + 1) ^ k ≥ n ^ 2

private def bp1 : MemoryBP 1 2 1 2 where
  query t _ := if t == 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  next t _ v :=
    if t == 0 then ⟨v.val, by have := v.isLt; change v.val < 2 ^ 1; omega⟩
    else ⟨0, two_pow_pos 1⟩
  out t s v :=
    if t == 1 && s.val == v.val then [(⟨0, by decide⟩, ⟨1, by decide⟩, v)] else []

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Sanity witness: for `n = 1, R = 2`, a width-`2` (`S = 1`), length-`2` (`T = 2`)
branching program clears all valid decks. -/
theorem tc1192_sanity_n1 : ClearsAllDecks bp1 := by
  intro x hvalid
  have hfr : List.finRange 2 = [0, 1] := by decide
  have hfr2 : List.finRange (2 * 1) = [(0 : Fin (2 * 1)), (1 : Fin (2 * 1))] := by decide
  rcases fin2_cases (x (0 : Fin (2 * 1))) with hx0 | hx0 <;>
  rcases fin2_cases (x (1 : Fin (2 * 1))) with hx1 | hx1
  · dsimp only [ClearsDeck, MemoryBP.runOutputs]
    rw [hfr, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp [MemoryBP.step, bp1, hx0, hx1, IsMatchIn]
  · have hv := hvalid 0
    dsimp [countValue] at hv
    rw [hfr2] at hv
    simp [hx0, hx1] at hv
  · have hv := hvalid 0
    dsimp [countValue] at hv
    rw [hfr2] at hv
    simp [hx0, hx1] at hv
  · dsimp only [ClearsDeck, MemoryBP.runOutputs]
    rw [hfr, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp [MemoryBP.step, bp1, hx0, hx1, IsMatchIn]

end DriveCurated.Batch233.TC1192
