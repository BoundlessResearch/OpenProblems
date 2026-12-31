import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FM693: Convex Spaceability of Strict 1-p-Lipschitz Bivariate Copulas

Primary source:
  Enrique de Amo, Juan Fernández-Sánchez, David García-Fernández, and Manuel Úbeda-Flores,
  "Convex lineability in copula and quasi-copula sets",
  arXiv:2602.06918v1 [math.ST] (Feb 2026) / Mediterranean Journal of Mathematics (May 2026),
  Abstract, Section 2.2 (Definition 4), Section 3.4 (Theorem 6), and Section 4 (Conclusion).
  URL: https://arxiv.org/abs/2602.06918

Verbatim open quote (Abstract):
  "In contrast, for several other natural classes of copulas we show that (maximal) convex
  lineability holds while convex spaceability remains an open problem."

Section 4 (Conclusion):
  "On the other hand, in certain natural settings convex spaceability remains unknown. This
  happens, for example, for copulas with fractal support or for 1-p-Lipschitz copulas that
  are not 1-p'-Lipschitz for any p' > p."
-/

namespace DriveCurated.Batch248.FM693

/-- A bivariate copula `C : [0, 1] × [0, 1] → ℝ` satisfying groundedness, uniform marginals,
    and the 2-increasing rectangle volume inequality. -/
structure BivariateCopula where
  toFun : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ
  grounded_left : ∀ v, toFun ⟨0, by norm_num⟩ v = 0
  grounded_right : ∀ u, toFun u ⟨0, by norm_num⟩ = 0
  marginal_right : ∀ u, toFun u ⟨1, by norm_num⟩ = u.1
  marginal_left : ∀ v, toFun ⟨1, by norm_num⟩ v = v.1
  two_increasing : ∀ u₁ u₂ v₁ v₂ : Set.Icc (0 : ℝ) 1,
    u₁.1 ≤ u₂.1 → v₁.1 ≤ v₂.1 →
    0 ≤ toFun u₂ v₂ - toFun u₂ v₁ - toFun u₁ v₂ + toFun u₁ v₁

/-- Sanity check: the independence (product) copula `Π(u, v) = u * v`. -/
def prodCopula : BivariateCopula where
  toFun u v := u.1 * v.1
  grounded_left v := by simp
  grounded_right u := by simp
  marginal_right u := by simp
  marginal_left v := by simp
  two_increasing u₁ u₂ v₁ v₂ hu hv := by
    have h1 : 0 ≤ u₂.1 - u₁.1 := by linarith
    have h2 : 0 ≤ v₂.1 - v₁.1 := by linarith
    have hmul : 0 ≤ (u₂.1 - u₁.1) * (v₂.1 - v₁.1) := mul_nonneg h1 h2
    linarith

/-- Convex combination `(1 - t) * F + t * G` of two bivariate copulas for `t ∈ [0, 1]`. -/
def convexCombCopula (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (F G : BivariateCopula) : BivariateCopula where
  toFun u v := (1 - t) * F.toFun u v + t * G.toFun u v
  grounded_left v := by
    rw [F.grounded_left v, G.grounded_left v]
    ring
  grounded_right u := by
    rw [F.grounded_right u, G.grounded_right u]
    ring
  marginal_right u := by
    rw [F.marginal_right u, G.marginal_right u]
    ring
  marginal_left v := by
    rw [F.marginal_left v, G.marginal_left v]
    ring
  two_increasing u₁ u₂ v₁ v₂ hu hv := by
    have hF := F.two_increasing u₁ u₂ v₁ v₂ hu hv
    have hG := G.two_increasing u₁ u₂ v₁ v₂ hu hv
    have h1 : 0 ≤ (1 - t) * (F.toFun u₂ v₂ - F.toFun u₂ v₁ - F.toFun u₁ v₂ + F.toFun u₁ v₁) :=
      mul_nonneg (by linarith) hF
    have h2 : 0 ≤ t * (G.toFun u₂ v₂ - G.toFun u₂ v₁ - G.toFun u₁ v₂ + G.toFun u₁ v₁) :=
      mul_nonneg ht0 hG
    linarith

/-- A bivariate copula `F` is `1-p-Lipschitz` if
    `|F(u₁, v₁) - F(u₂, v₂)| ≤ (|u₁ - u₂|^p + |v₁ - v₂|^p)^(1/p)` on `[0, 1]^2`. -/
def IsOnePLipschitz (p : ℝ) (F : BivariateCopula) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : Set.Icc (0 : ℝ) 1,
    |F.toFun u₁ v₁ - F.toFun u₂ v₂| ≤
      (|u₁.1 - u₂.1| ^ p + |v₁.1 - v₂.1| ^ p) ^ (1 / p)

/-- The class `C_p` (denoted `S_3` in Section 3.4 of de Amo et al., 2026) of bivariate
    copulas that are `1-p-Lipschitz` and not `1-p'-Lipschitz` for any `p' > p`. -/
def StrictOnePLipschitzCopulas (p : ℝ) : Set BivariateCopula :=
  { F | IsOnePLipschitz p F ∧ ∀ p' : ℝ, p < p' → ¬ IsOnePLipschitz p' F }

/-- Convexity of a subset `K` of bivariate copulas. -/
def IsConvexInCopulas (K : Set BivariateCopula) : Prop :=
  ∀ F ∈ K, ∀ G ∈ K, ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    convexCombCopula t ht0 ht1 F G ∈ K

/-- Closedness of `K` in the supremum norm `d_∞` on the space of bivariate copulas
    (equivalently, closedness in `C([0, 1]^2, ℝ)` since the set of copulas is closed). -/
def IsUniformlyClosedInCopulas (K : Set BivariateCopula) : Prop :=
  ∀ G : BivariateCopula,
    (∀ ε : ℝ, 0 < ε → ∃ F ∈ K, ∀ u v : Set.Icc (0 : ℝ) 1, |F.toFun u v - G.toFun u v| < ε) →
    G ∈ K

/-- `K` contains an infinite linearly independent family of copulas in the real vector space
    of functions `[0, 1]^2 → ℝ`. -/
def ContainsInfiniteLinearlyIndependent (K : Set BivariateCopula) : Prop :=
  ∃ seq : ℕ → BivariateCopula,
    (∀ k, seq k ∈ K) ∧
    ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      (∀ u v : Set.Icc (0 : ℝ) 1, (s.sum fun k => c k * (seq k).toFun u v) = 0) →
      ∀ k ∈ s, c k = 0

/-- Convex spaceability (Definition 4 of de Amo et al., 2026): `M` contains a closed,
    convex subset `K` which in turn contains an infinite linearly independent family. -/
def IsConvexSpaceable (M : Set BivariateCopula) : Prop :=
  ∃ K : Set BivariateCopula,
    K ⊆ M ∧
    IsConvexInCopulas K ∧
    IsUniformlyClosedInCopulas K ∧
    ContainsInfiniteLinearlyIndependent K

/--
**Open Problem (de Amo, Fernández-Sánchez, García-Fernández, and Úbeda-Flores, 2026,
arXiv:2602.06918, Section 3.4 & Section 4)**:
For every `p ∈ [1, ∞)`, the class `StrictOnePLipschitzCopulas p` of `1-p-Lipschitz`
bivariate copulas that are not `1-p'-Lipschitz` for any `p' > p` is known to be maximal
convex lineable (Theorem 6). Does it satisfy convex spaceability for every `p ≥ 1`?
-/
def StrictOnePLipschitzCopulasConvexSpaceable : Prop :=
  ∀ p : ℝ, 1 ≤ p → IsConvexSpaceable (StrictOnePLipschitzCopulas p)

end DriveCurated.Batch248.FM693
