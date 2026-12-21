/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B128db-SE677): the Uniform
Covering Array Conjecture for strength two — does the existence of a strength-2 covering array
CA(N; 2, k, v) imply the existence of a uniform one UCA(N; 2, k, v) with the same parameters?

Source: Janne I. Kokkala, Karen Meagher, Reza Naserasr, Kari J. Nurmela, Patric R. J. Östergård
and Brett Stevens, "On the Structure of Small Strength-2 Covering Arrays", Journal of Combinatorial Designs
28(1) (2020), pp. 5–24, doi:10.1002/jcd.21671, arXiv:1901.03594v2. Conjecture 1 states exactly: "If there
exists a CA(N; k, v) then there exists a UCA(N; k, v)" (for all N, not only optimal ones).

What `Goal` states: for all parameters `N ≥ 1`, `k ≥ 2`, `v ≥ 2`, if an `N × k` array over `v`
symbols is a strength-2 covering array (every ordered pair of distinct columns realises every
ordered pair of symbols in some row), then there is a uniform strength-2 covering array with the
same `N, k, v` (uniform: in each column any two symbol counts differ by at most one).

Modelling choices / caveats:
* Strength `t = 2` (pairwise), the case the source singles out as its Conjecture 1.
* Uniformity is the per-column near-balance condition `|#s₁ − #s₂| ≤ 1` for all symbols `s₁, s₂`
  (equivalently every symbol occurs `⌊N/v⌋` or `⌈N/v⌉` times in every column); stated here as the
  symmetric `symbolCount … s₁ ≤ symbolCount … s₂ + 1`.
* Degenerate parameters are excluded by the guards `1 ≤ N`, `2 ≤ k`, `2 ≤ v`.
-/
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.UniformCoveringArrayConjecture

/-- An `N × k` array over a `v`-symbol alphabet is a strength-2 covering array `CA(N; 2, k, v)` if
every ordered pair of distinct columns contains every ordered pair of symbols in some row. -/
def IsCoveringArray2 {N k v : Nat} (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ (c₁ c₂ : Fin k), c₁ ≠ c₂ → ∀ (s₁ s₂ : Fin v),
    ∃ r : Fin N, A r c₁ = s₁ ∧ A r c₂ = s₂

/-- Number of occurrences of symbol `s` in column `c` of array `A`. -/
def symbolCount {N k v : Nat} (A : Fin N → Fin k → Fin v) (c : Fin k) (s : Fin v) : Nat :=
  (List.finRange N).countP (fun r => decide (A r c = s))

/-- An array is *uniform* if in every column any two symbol counts differ by at most one. -/
def IsUniformArray {N k v : Nat} (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ (c : Fin k) (s₁ s₂ : Fin v), symbolCount A c s₁ ≤ symbolCount A c s₂ + 1

/-- **SE677 (Kokkala–Meagher–Naserasr–Nurmela–Östergård–Stevens, J. Combin. Des. 28(1) (2020), Conjecture 1):**
for all `N ≥ 1`, `k ≥ 2`, `v ≥ 2`, whenever a strength-2 covering array `CA(N; 2, k, v)` exists,
a uniform strength-2 covering array `UCA(N; 2, k, v)` with the same parameters also exists. -/
def Goal : Prop :=
  ∀ N k v : Nat, 1 ≤ N → 2 ≤ k → 2 ≤ v →
    (∃ A : Fin N → Fin k → Fin v, IsCoveringArray2 A) →
    (∃ U : Fin N → Fin k → Fin v, IsCoveringArray2 U ∧ IsUniformArray U)

end Boundless.Problems.Curated.UniformCoveringArrayConjecture
