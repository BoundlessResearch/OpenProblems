import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# TC1193: Superpolynomial Lower Bound for the Distance-k Chopping Game on PARITY

Primary source:
  Gülce Kardeş and Benjamin Rossman,
  "On Top-Down and Local Lower Bounds for $\mathrm{AC^0}$ Circuits",
  arXiv:2609.01759v1 (September 1, 2026),
  Abstract and Section 4 (`def:k-local-chopping`, Conjecture 4.8 `conj:distance-k-chopping`).
  URL: https://arxiv.org/abs/2609.01759

Verbatim open quote (arXiv:2609.01759v1, Abstract & Section 4.3 Conjecture 4.8):
  "We put forward a conjecture that the $d$-round $k$-local Chopping Game for
   $\mathrm{PARITY}$ requires $m = n^{\omega(1)}$ in the regime $d \ll k \ll n$."
  (Conjecture 4.8: $\mathrm{Chop}^{=k}_{d,m}(\{0,1\}^n, \{0,1\}^n) \implies m \ge n^c$.)

Formalization notes:
  - Re-formalized faithfully against arXiv:2609.01759v1 (§2.2 Definition 2.9 & §4 Definition 4.1,
    Conjecture 4.8), fixing two defects in Batch 234 `Domain6_TheoryCS.lean`:
    1. Uses `Finset (Fin n → Bool)` instead of duplicate-unrestricted `List (Fin n → Bool)`
       (in `Domain6_TheoryCS.lean`, `BitSetSub A' A` lacked `Nodup`, allowing Spoiler to
       win in 2 rounds at `m = 1` via `List.replicate`).
    2. Captures the exact Distance-`k` Chopping Game (`Chop^{=k}_{d,m}`) and exact
       quantifier order of Conjecture 4.8 (`∀ d c, ∃ k₀, ∀ k ≥ k₀, ∃ n₀, ∀ n ≥ n₀`) rather
       than fixing `k = Nat.log2 n`.
  - Sanity theorem verifies that at `n = 2`, `k = 1`, `d = 0`, Spoiler does not win
    immediately on `({0,1}^2, {0,1}^2)`.
-/

namespace DriveCurated.Batch234.TC1193

/-- Boolean cube `{0, 1}^n`. -/
abbrev Cube (n : Nat) := Fin n → Bool

/-- Hamming distance between two Boolean vectors of length `n`. -/
def hammingDist {n : Nat} (x y : Cube n) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

/-- Distance-`k` local terminal condition (`arXiv:2609.01759v1`, Definition 4.1):
    Every `x ∈ A` admits a coordinate `i = i(x)` separating `x` from every `y ∈ B` at
    Hamming distance `k`, and symmetrically every `y ∈ B` admits a coordinate separating `y`
    from every `x ∈ A` at Hamming distance `k`. -/
def DistKSeparated {n : Nat} (k : Nat) (A B : Finset (Cube n)) : Prop :=
  (∀ x ∈ A, ∃ i : Fin n, ∀ y ∈ B, hammingDist x y = k → x i ≠ y i) ∧
  (∀ y ∈ B, ∃ i : Fin n, ∀ x ∈ A, hammingDist x y = k → x i ≠ y i)

/-- `DistKChopWins k d m A B` holds iff Spoiler wins the `d`-round Distance-`k`
    `m`-Chopping Game from position `(A, B)` (`arXiv:2609.01759v1`, Defs. 2.9 & 4.1):
    Spoiler restricts the first set to a subset `A' ⊆ A` of size `|A'| ≥ |A| / m`
    (equivalently `A.card ≤ m * A'.card`, with `m ≥ 1`), Duplicator chooses an arbitrary
    `B' ⊆ B`, and play continues from `(B', A')`. -/
def DistKChopWins {n : Nat} (k : Nat) : Nat → Nat → Finset (Cube n) → Finset (Cube n) → Prop
  | 0, _, A, B => DistKSeparated k A B
  | d + 1, m, A, B =>
      DistKSeparated k A B ∨
        (0 < m ∧
         ∃ A' : Finset (Cube n), A' ⊆ A ∧ A.card ≤ m * A'.card ∧
           ∀ B' : Finset (Cube n), B' ⊆ B → DistKChopWins k d m B' A')

/--
**Distance-`k` Chopping Conjecture (`arXiv:2609.01759v1`, Conjecture 4.8)**:
For every `d ≥ 1` and `c ≥ 1` (since `n^{c_real} ≤ n^{⌈c_real⌉}`), there exists `k₀ ≥ 1`
such that for every fixed `k ≥ k₀` and all sufficiently large `n ≥ n₀`, winning the
`d`-round Distance-`k` `m`-Chopping Game on `({0,1}^n, {0,1}^n)` requires `m ≥ n^c`.
-/
def DistanceKChoppingConjecture : Prop :=
  ∀ d c : Nat, 1 ≤ d → 1 ≤ c →
    ∃ k₀ : Nat, 1 ≤ k₀ ∧
      ∀ k : Nat, k₀ ≤ k →
        ∃ n₀ : Nat, 1 ≤ n₀ ∧
          ∀ n m : Nat, n₀ ≤ n →
            DistKChopWins (n := n) k d m Finset.univ Finset.univ →
            n ^ c ≤ m

private def vec00 : Cube 2 := fun _ => false
private def vec01 : Cube 2 := fun j => decide (j.val = 1)
private def vec10 : Cube 2 := fun j => decide (j.val = 0)

/-- At `n = 2, k = 1`, `{0,1}^2` is not `1`-distance separated from `{0,1}^2` in `0` rounds. -/
theorem tc1193_sanity_two_not_separated :
    ¬ DistKChopWins (n := 2) 1 0 1 Finset.univ Finset.univ := by
  intro ⟨hL, _⟩
  obtain ⟨i, hi⟩ := hL vec00 (Finset.mem_univ vec00)
  fin_cases i
  · have hd : hammingDist vec00 vec01 = 1 := by decide
    have hne := hi vec01 (Finset.mem_univ vec01) hd
    exact hne rfl
  · have hd : hammingDist vec00 vec10 = 1 := by decide
    have hne := hi vec10 (Finset.mem_univ vec10) hd
    exact hne rfl

end DriveCurated.Batch234.TC1193
