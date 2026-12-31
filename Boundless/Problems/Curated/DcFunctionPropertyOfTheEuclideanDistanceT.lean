import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Ring

/-!
# FM628 — DC Property of Distance Functions to Graphs of DC Functions in ℝᵈ (d ≥ 3)

Primary source:
  Dušan Pokorný and Luděk Zajíček (2019),
  "On sets in ℝᵈ with DC distance function",
  arXiv:1904.12223v2 [math.CA] (submitted Apr 27, 2019, revised Jun 21, 2019),
  Abstract and Section 1 ("Introduction", Question).
  URL: https://arxiv.org/abs/1904.12223

Verbatim open quote (`main.tex` L190-191, Abstract):
  "If $d>1$, the same holds if $g:\R^{d-1}\to \R$ is semiconcave, however the case of a
   general DC function $g$ remains open."
Section 1 Question (`main.tex` L218-227):
  "Is $d_F$ a DC function if $F$ is a graph of a DC function $g: \R^{d-1} \to \R$?"
  Next lines (`main.tex` L225-227):
  "Our main result (Theorem \ref{hlav}) gives the affirmative answer to Question in the case
   $d=2$; the case $d>2$ remains open."

Resolution checks (2019-2026):
  - Dušan Pokorný and Luděk Zajíček (arXiv:2006.04303v1, Jun 2020) give a complete
    characterization of closed sets in ℝ² whose distance function is DC, leaving d ≥ 3 open.
  - No resolution for general DC graphs in ℝᵈ (d ≥ 3) was found across arXiv queries and
    web search through December 2026.

Formalization notes:
  - Lean 4 `v4.36.0` + Mathlib formalization matching Batch 216 `FoundationalMathematics.lean`
    with fixed imports (`Mathlib.Topology.MetricSpace.HausdorffDistance` for `Metric.infDist`,
    `Mathlib.Data.Fin.Tuple.Basic` for `Fin.snoc`, `Mathlib.Basic.Real.Basic` for `ℝ`,
    and `Mathlib.Tactic.Ring` replacing the deprecated `Real.Basic` import path).
  - Represents `d = m + 1 ≥ 3` (`2 ≤ m`), `IsDCFunction` as global difference of two finite
    convex functions (`ConvexOn ℝ Set.univ`), `GraphSet g ⊆ EuclideanSpace ℝ (Fin (m + 1))`,
    and the Euclidean distance function `Metric.infDist · (GraphSet g)`.
  - Verified non-vacuity sanity proofs establish `isDCFunction_const`,
    `convexOn_imp_isDCFunction`, `isDCFunction_neg`, `isDCFunction_add`,
    `graphPoint_inj`, `graphSet_nonempty`, `infDist_graphPoint_eq_zero`, and
    `infDist_graphSet_nonneg`.
-/

namespace DriveCurated.Batch216.FM628

/-- A real-valued function on a real vector space `E` is a DC (difference-of-convex) function
if it can be written globally as `u - v` with both `u` and `v` convex on all of `E`. -/
def IsDCFunction {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∃ u v : E → ℝ, ConvexOn ℝ Set.univ u ∧ ConvexOn ℝ Set.univ v ∧ ∀ x : E, f x = u x - v x

/-- Embed a point `(y, t) ∈ ℝ^m × ℝ` into `ℝ^(m + 1)` as the graph coordinate `(y_1, ..., y_m, t)`. -/
noncomputable def graphPoint {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.snoc (WithLp.equiv 2 (Fin m → ℝ) y) t)

/-- The graph `{(y, g(y)) : y ∈ ℝ^m}` inside Euclidean `(m + 1)`-space. -/
def GraphSet {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  { p | ∃ y : EuclideanSpace ℝ (Fin m), p = graphPoint y (g y) }

/-- **Open Problem FM628 (Pokorný-Zajíček, arXiv:1904.12223v2, Question for d ≥ 3)**:
For every dimension `d = m + 1 ≥ 3` (`2 ≤ m`) and every DC function `g : ℝ^m → ℝ`,
is the Euclidean distance function `x ↦ dist(x, Graph(g))` to the graph of `g`
necessarily a DC function on `ℝ^(m + 1)`? -/
def OpenProblem_FM628 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ g : EuclideanSpace ℝ (Fin m) → ℝ,
      IsDCFunction g →
        IsDCFunction (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
          Metric.infDist x (GraphSet g))

/-! ### Non-Vacuity Sanity Theorems -/

/-- Sanity check 1: every constant real-valued function is DC. -/
theorem isDCFunction_const {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : ℝ) :
    IsDCFunction (fun _ : E => c) :=
  ⟨fun _ => c, fun _ => 0,
    convexOn_const c (convex_univ : Convex ℝ (Set.univ : Set E)),
    convexOn_const 0 (convex_univ : Convex ℝ (Set.univ : Set E)),
    fun _ => (sub_zero c).symm⟩

/-- Sanity check 2: every globally convex function is DC. -/
theorem convexOn_imp_isDCFunction {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) : IsDCFunction f :=
  ⟨f, fun _ => 0, hf,
    convexOn_const 0 (convex_univ : Convex ℝ (Set.univ : Set E)),
    fun x => (sub_zero (f x)).symm⟩

/-- Sanity check 3: negation preserves the DC property. -/
theorem isDCFunction_neg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : IsDCFunction f) : IsDCFunction (-f) := by
  rcases hf with ⟨u, v, hu, hv, huv⟩
  refine ⟨v, u, hv, hu, ?_⟩
  intro x
  rw [Pi.neg_apply, huv x, neg_sub]

/-- Sanity check 4: pointwise addition preserves the DC property. -/
theorem isDCFunction_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f g : E → ℝ} (hf : IsDCFunction f) (hg : IsDCFunction g) : IsDCFunction (f + g) := by
  rcases hf with ⟨u₁, v₁, hu₁, hv₁, h₁⟩
  rcases hg with ⟨u₂, v₂, hu₂, hv₂, h₂⟩
  refine ⟨u₁ + u₂, v₁ + v₂, hu₁.add hu₂, hv₁.add hv₂, ?_⟩
  intro x
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, h₁ x, h₂ x]
  ring

/-- Sanity check 5: `graphPoint` is injective in both its base coordinate and vertical height. -/
theorem graphPoint_inj {m : ℕ} {y₁ y₂ : EuclideanSpace ℝ (Fin m)} {t₁ t₂ : ℝ}
    (h : graphPoint y₁ t₁ = graphPoint y₂ t₂) : y₁ = y₂ ∧ t₁ = t₂ := by
  unfold graphPoint at h
  have h1 : Fin.snoc (WithLp.equiv 2 (Fin m → ℝ) y₁) t₁ =
      Fin.snoc (WithLp.equiv 2 (Fin m → ℝ) y₂) t₂ :=
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm.injective h
  constructor
  · apply (WithLp.equiv 2 (Fin m → ℝ)).injective
    funext i
    have hi := congrFun h1 i.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hi
    exact hi
  · have ht := congrFun h1 (Fin.last m)
    rw [Fin.snoc_last, Fin.snoc_last] at ht
    exact ht

/-- Sanity check 6: `GraphSet g` is always nonempty (`0` yields `graphPoint 0 (g 0)`). -/
theorem graphSet_nonempty {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (GraphSet g).Nonempty :=
  ⟨graphPoint 0 (g 0), 0, rfl⟩

/-- Sanity check 7: points on the graph have zero distance to `GraphSet g`. -/
theorem infDist_graphPoint_eq_zero {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    Metric.infDist (graphPoint y (g y)) (GraphSet g) = 0 :=
  Metric.infDist_zero_of_mem ⟨y, rfl⟩

/-- Sanity check 8: the distance function to `GraphSet g` is everywhere non-negative. -/
theorem infDist_graphSet_nonneg {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    0 ≤ Metric.infDist x (GraphSet g) :=
  Metric.infDist_nonneg

end DriveCurated.Batch216.FM628
