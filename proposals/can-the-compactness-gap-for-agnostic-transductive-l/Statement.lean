/-
Super-factor-2 compactness gap for agnostic transductive learning with improper (non-proper /
non-Heine–Borel) metric losses (Asilis, Devic, Dughmi, Sharan & Teng, "Transductive Learning Is
Compact", arXiv:2402.10360, NeurIPS 2024). Transductive learning is *compact* when a class is
learnable iff all its finite projections (onto finite subdomains and finite hypothesis subsets,
Theorems 3.8–3.9) are. For realizable learning with a non-proper metric loss exact compactness can
fail, but the authors prove matching bounds showing the sample complexities differ by at most a
factor 2 (the realizable gap is tight at 2). For the agnostic case they prove only the lower bound
and state verbatim: "We conjecture that larger gaps are possible for the agnostic case." Whether
the agnostic compactness gap can exceed 2 is open (no 2025–2026 resolution found).

`Goal`: there exist a domain `X`, a metric loss space `M`, a hypothesis class `H`, a sample size
`m ≥ 1` and an excess-risk tolerance `eps > 0` such that every finite projection of `H` (both onto
a finite subdomain `proj : Fin k → X` and restricted to a finite subset of projected hypotheses
`H_fin ⊆ H_proj`) is agnostically transductively learnable with `m` samples at excess risk `eps`,
yet `H` itself is NOT agnostically learnable with `2*m + 1` samples at `eps` — a compactness gap
strictly exceeding 2.

Modelling choices:
* `MetricLossSpace`: a label space `Y` with a `[0,1]`-bounded genuine metric (nonnegative, zero
  diagonal, positive definite `dist y₁ y₂ = 0 → y₁ = y₂`, symmetric, triangle inequality) — allowing
  non-proper (non-Heine–Borel) metric spaces, the "improper metric loss" of the paper.
* A transductive learner sees `m` labelled points and one unlabelled point and predicts a label; its
  leave-one-out agnostic excess risk over `H` is its average leave-one-out loss minus
  `inf_{h∈H} avgLoss(h, S)`, required `≤ eps`.
* `AllFiniteProjectionsAgnosticLearnable`: quantifies over BOTH finite subdomains `proj : Fin k → X`
  AND finite subsets `H_fin ⊆ H_proj` of projected hypotheses (matching Theorems 3.8–3.9 of
  arXiv:2402.10360), preventing the classical-choice collapse that occurs if `H_proj` is left infinite.
CAVEAT (noted on the record): the Lean encodes the gap `> 2` at a single fixed pair `(m, eps)`
(finite projections learnable at `m`, full class not at `2m+1`), rather than quantifying over an
error-rate sequence `ξ : ℕ → ℝ≥0` or sample function `m : ℝ>0 → ℕ` as in Theorems 3.8–3.9. This is
a faithful pointwise rendering of "the gap exceeds 2".
-/
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.AgnosticTransductiveCompactnessGap

/-- A metric loss space `(Y, dist)`: a `[0,1]`-bounded metric (nonnegative, zero diagonal,
positive definite, symmetric, triangle inequality). -/
structure MetricLossSpace where
  Y : Type
  dist : Y → Y → Rat
  nonneg : ∀ y₁ y₂, 0 ≤ dist y₁ y₂
  self_zero : ∀ y, dist y y = 0
  eq_of_dist_zero : ∀ y₁ y₂, dist y₁ y₂ = 0 → y₁ = y₂
  symm : ∀ y₁ y₂, dist y₁ y₂ = dist y₂ y₁
  tri : ∀ y₁ y₂ y₃, dist y₁ y₃ ≤ dist y₁ y₂ + dist y₂ y₃
  bounded_one : ∀ y₁ y₂, dist y₁ y₂ ≤ 1

/-- Average loss of hypothesis `h` on a labelled sample `S` of `m + 1` points. -/
def avgLoss {X : Type} {M : MetricLossSpace} {m : Nat}
    (h : X → M.Y) (S : Fin (m + 1) → X × M.Y) : Rat :=
  ((List.finRange (m + 1)).foldl (fun acc i => acc + M.dist (h (S i).1) (S i).2) 0) /
    ((m + 1 : Nat) : Rat)

/-- `H` is agnostically transductively learnable with `m` samples at excess risk `eps`: some learner
observing `m` points predicts the label of the held-out point so that its average leave-one-out loss
exceeds `inf_{h∈H} avgLoss(h,S)` by at most `eps`. -/
def AgnosticTransductiveLearnable {X : Type} {M : MetricLossSpace}
    (H : (X → M.Y) → Prop) (m : Nat) (eps : Rat) : Prop :=
  ∃ learner : (Fin m → X × M.Y) → X → M.Y,
    ∀ S : Fin (m + 1) → X × M.Y,
      let looLoss : Rat :=
        ((List.finRange (m + 1)).foldl (fun acc i =>
          let train : Fin m → X × M.Y := fun j =>
            if j.val < i.val then S ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩
            else S ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          acc + M.dist (learner train (S i).1) (S i).2) 0) / ((m + 1 : Nat) : Rat)
      ∀ h : X → M.Y, H h → looLoss ≤ avgLoss h S + eps

/-- Every finite projection of `H` — onto any finite subdomain `proj : Fin k → X` and restricted to
any finite subset `H_fin` of projected hypotheses — is agnostically transductively learnable with
`m` samples at excess risk `eps`. -/
def AllFiniteProjectionsAgnosticLearnable {X : Type} {M : MetricLossSpace}
    (H : (X → M.Y) → Prop) (m : Nat) (eps : Rat) : Prop :=
  ∀ (k : Nat) (proj : Fin k → X) (numH : Nat) (subH : Fin numH → (Fin k → M.Y)),
    (∀ j : Fin numH, ∃ h, H h ∧ ∀ i, subH j i = h (proj i)) →
    let H_fin : (Fin k → M.Y) → Prop := fun f => ∃ j : Fin numH, subH j = f
    AgnosticTransductiveLearnable H_fin m eps

/-- **Open problem (Asilis, Devic, Dughmi, Sharan & Teng, arXiv:2402.10360).** For agnostic
transductive learning with improper (non-proper) metric losses, the compactness gap can strictly
exceed 2: there is a class whose finite projections are all learnable with `m` samples, yet the
full class is not learnable with `2*m + 1` samples. -/
def Goal : Prop :=
  ∃ (X : Type) (M : MetricLossSpace) (H : (X → M.Y) → Prop) (m : Nat) (eps : Rat),
    m ≥ 1 ∧ eps > 0 ∧
    AllFiniteProjectionsAgnosticLearnable H m eps ∧
    ¬ AgnosticTransductiveLearnable H (2 * m + 1) eps

end Boundless.Problems.Curated.AgnosticTransductiveCompactnessGap
