/-
Boundless Curated CS-F-QC-0125 (literature; Curated Formal Open Problems (Drive), B162db-TC905):
the adaptive randomized classical query lower bound for `k`-cyclic Forrelation.

Question: for every fixed integer `k ≥ 4`, does every adaptive randomized classical query
algorithm that estimates the `k`-cyclic Forrelation value `T_k(f_1, …, f_k)` within additive
error `1/4` with probability `≥ 2/3` require `Ω̃(N^{1 − 2/k})` queries (where `N = 2ⁿ`)? This is
the adaptive form of the lower bound conjectured by Ji et al. ("DQC1…", FOCS 2026).

Source: Yuxin Zhang and Changpeng Shao, "Exponential quantum-classical query separations for
cyclic Forrelation", arXiv:2610.41694 (30 Oct 2026). They write: "Its classical query complexity
was left open in [JLS+26, FOCS'26], which conjectured a lower bound of Ω̃(N^{1−2/k})." They settle
the NONADAPTIVE case (for even `k ≥ 4` a tight Θ_k(N^{1−2/k}); for odd `k ≥ 5` only the gap
Ω_k(N^{1−2/(k−1)}) ≤ · ≤ O_k(N^{1−2/k})) and prove only an ADAPTIVE lower bound Ω(N^{1/4}) for every
`k ≥ 4`. The adaptive bound conjectured by Ji remains open.

What `Goal` states: for every fixed `k ≥ 4` there are constants `c > 0`, `p`, `N0` such that for all
large `n`, every randomized adaptive decision tree algorithm whose trees estimate `T_k` within `1/4`
on a `≥ 2/3` fraction of its random seeds (for all oracle tuples) must have worst-case query cost
`q` satisfying `q · (log(N + 2))^p ≥ c · N^{1 − 2/k}`, i.e. `q = Ω̃(N^{1−2/k})`.

Formalisation choices / caveats:
* `N = 2ⁿ`. `T_k` is the `k`-cyclic Forrelation value, normalised by `N^{−(k+2)/2}` as in the source
  (the `N^{−1}·Tr` normalisation), with sign oracles `f_j : (Fin n → Bool) → Bool` (`true ↦ +1`).
  `hadamardSign x y = (−1)^(x·y)`; the Walsh/Hadamard normalisation `1/√(2ⁿ)` is absorbed into the
  global `N^{−(k+2)/2}` factor, matching the definition in the paper.
* An adaptive query tree of depth `q` queries one oracle value `f_j(x)` per internal node; a
  randomized algorithm is a nonempty finite family of such trees (the random seed selects a tree),
  and "success probability `≥ 2/3`" is written without division as `3 · #(good seeds) ≥ 2 · #seeds`.
* The polylogarithmic slack `(log(N + 2))^p` encodes the `Ω̃` (soft-Omega) notation; `c, p, N0`
  are quantified before `n` and `q`, so the bound is uniform in the instance size.
* Range `k ≥ 4`. The source DISPROVES the conjecture for `k = 3` (a polylogarithmic-query
  nonadaptive, hence adaptive, estimator exists), so the `k = 3` case is excluded as refuted; the
  statement is the surviving open adaptive conjecture for `k ≥ 4`.
* Distinct from site entry CS-F-QC-0098, which — from the SAME paper — asks the separate open
  question of closing the odd-`k ≥ 5` NONADAPTIVE upper-bound gap. This record is the adaptive
  randomized lower bound and is a different question.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.AdaptiveCyclicForrelationQueryLowerBound

/-- Binary inner product mod 2 of two `n`-bit vectors. -/
def binDotMod2 {n : Nat} (x y : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun i => x i && y i)).length % 2

/-- Hadamard sign `(−1)^(x · y)`. -/
noncomputable def hadamardSign {n : Nat} (x y : Fin n → Bool) : Real :=
  if binDotMod2 x y = 0 then 1 else -1

/--
`k`-cyclic Forrelation value `T_k(f_1, …, f_k)` for `k ≥ 2` sign functions
`f_j : (Fin n → Bool) → {-1, +1}` (represented by `Bool`, `true ↦ +1`, `false ↦ -1`):
`N^(−(k+2)/2) · Σ_{x_1,…,x_k} Π_j (f_j(x_j) · (−1)^(x_j · x_{j+1}))`, indices cyclic mod `k`.
-/
noncomputable def cyclicForrelationVal (n k : Nat) (hk : 2 ≤ k)
    (fs : Fin k → (Fin n → Bool) → Bool) : Real :=
  let N : Real := ((2 ^ n : Nat) : Real)
  let signVal (b : Bool) : Real := if b then 1 else -1
  let sumAll : Real :=
    Finset.univ.sum (fun xs : Fin k → (Fin n → Bool) =>
      Finset.univ.prod (fun j : Fin k =>
        let jNext : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hk)⟩
        signVal (fs j (xs j)) * hadamardSign (xs j) (xs jNext)))
  sumAll / Real.rpow N (((k + 2 : Nat) : Real) / 2)

/-- An adaptive deterministic decision tree of depth `q` querying `(j : Fin k, x : Fin n → Bool)`
and outputting a real estimate. -/
inductive AdaptiveQueryTree (n k : Nat) : Nat → Type
  | leaf (val : Real) : AdaptiveQueryTree n k 0
  | query {q : Nat} (j : Fin k) (x : Fin n → Bool)
      (onTrue onFalse : AdaptiveQueryTree n k q) : AdaptiveQueryTree n k (q + 1)

/-- Evaluate an adaptive query tree on oracle tuple `fs`. -/
def AdaptiveQueryTree.eval {n k : Nat} :
    {q : Nat} → AdaptiveQueryTree n k q → (Fin k → (Fin n → Bool) → Bool) → Real
  | 0, .leaf v, _ => v
  | _ + 1, .query j x t f, fs => if fs j x then t.eval fs else f.eval fs

/-- A randomized adaptive query algorithm of worst-case query cost `q` (a nonempty finite family of
depth-`q` trees; the random seed selects one). -/
structure RandAdaptiveQueryAlg (n k q : Nat) where
  randCount : Nat
  hRand : 1 ≤ randCount
  tree : Fin randCount → AdaptiveQueryTree n k q

/--
**CS-F-QC-0125 (arXiv:2610.41694; Ji et al., FOCS 2026 conjecture).**
For every fixed integer `k ≥ 4`, does every adaptive randomized classical query algorithm that
estimates the `k`-cyclic Forrelation `T_k(f_1, …, f_k)` within additive error `1/4` with probability
`≥ 2/3` require `Ω̃(N^{1 − 2/k})` queries (`N = 2ⁿ`)?
-/
def Goal : Prop :=
  ∀ (k : Nat) (hk4 : 4 ≤ k),
    ∃ (c : Real) (p N0 : Nat), 0 < c ∧
      ∀ (n q : Nat), N0 ≤ n → 1 ≤ n →
        ∀ A : RandAdaptiveQueryAlg n k q,
          (∀ fs : Fin k → (Fin n → Bool) → Bool,
            open Classical in
            let hk : 2 ≤ k := Nat.le_trans (by decide : 2 ≤ 4) hk4
            3 * (Finset.univ.filter (fun r : Fin A.randCount =>
              |(A.tree r).eval fs - cyclicForrelationVal n k hk fs| ≤ 1 / 4)).card ≥
            2 * A.randCount) →
          let N : Real := ((2 ^ n : Nat) : Real)
          (q : Real) * (Real.log (N + 2)) ^ p ≥ c * Real.rpow N (1 - 2 / (k : Real))

end Boundless.Problems.Curated.AdaptiveCyclicForrelationQueryLowerBound
