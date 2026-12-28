import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.NormNum

/-!
# FM547: Bavard-Calegari-Walker Coarse Variation and Topological Entropy Conjecture

Primary source:
  Juliette Bavard, Danny Calegari, and Alden Walker,
  "Entropy and Translation Length in the Ray Graph",
  arXiv:2609.17879v1 [math.DS] (September 15, 2026), Section 1 ("Smoothness", Conjecture).
  URL: https://arxiv.org/html/2609.17879v1

Verbatim open quote (Section 1, "Smoothness"):
  "Conjecture. Let $f$ be a homeomorphism of a compact surface $S$, let $\alpha \subset S$ be an arc,
  and let $\epsilon > 0$. Then $\limsup_{n\to\infty} \frac{1}{n} \log V_\epsilon(f^n(\alpha)) \le h(f)$."

Mathematical definitions (Section 1 of arXiv:2609.17879v1):
  - For a path $\gamma : [0, 1] \to S$ into a metric space $(S, d)$ and $\epsilon > 0$,
    $V_\epsilon(\gamma)$ (the $\epsilon$-length of $\gamma$) is the largest $m \in \mathbb{N}$
    such that $[0, 1]$ contains $m$ pairwise disjoint closed subintervals whose images under
    $\gamma$ each have diameter at least $\epsilon$.
  - $h(f) \in [0, \infty]$ is the Bowen-Dinaburg topological entropy of the homeomorphism
    $f : S \simeq_t S$:
    $$h(f) = \sup_{\delta > 0} \limsup_{n \to \infty} \frac{1}{n} \log s(f, n, \delta),$$
    where $s(f, n, \delta)$ is the maximum cardinality of an $(n, \delta)$-separated subset
    $E \subseteq S$, i.e. any distinct $x, y \in E$ satisfy $\max_{0 \le k < n} d(f^k(x), f^k(y)) \ge \delta$.
  - Both sides take values naturally in $\mathbb{R}_{\ge 0} \cup \{\infty\}$ (`ENNReal`), since a
    continuous $C^0$ homeomorphism of $S$ may have infinite topological entropy ($h(f) = \infty$).
  - Proved for $C^\infty$ diffeomorphisms by Yomdin's theorem (used in Theorem A of
    arXiv:2609.17879v1); open for general homeomorphisms (Theorem B is conditional on it).
-/

namespace DriveCurated.Batch175.FM547

open Classical

/-- An arc in a metric space `S` is a continuous injective map from `[0, 1]` to `S`. -/
structure Arc (S : Type*) [MetricSpace S] where
  toFun : Set.Icc (0 : ℝ) 1 → S
  continuous_toFun : Continuous toFun
  injective_toFun : Function.Injective toFun

/-- There exist `m` pairwise disjoint closed subintervals `[a_i, b_i] ⊆ [0, 1]` whose
    images under `γ` each have diameter at least `ε`. -/
def HasCoarseVariation {S : Type*} [MetricSpace S]
    (ε : ℝ) (γ : Set.Icc (0 : ℝ) 1 → S) (m : ℕ) : Prop :=
  ∃ (a b : Fin m → ℝ),
    (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) ∧
    Pairwise (fun i j => Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) ∧
    (∀ i, ε ≤ Metric.diam (γ '' { t : Set.Icc (0 : ℝ) 1 | a i ≤ t.1 ∧ t.1 ≤ b i }))

/-- The `ε`-length `V_ε(γ)` is the supremum of all `m` such that `[0, 1]` contains `m`
    pairwise disjoint subintervals of image diameter at least `ε`. -/
noncomputable def epsLength {S : Type*} [MetricSpace S]
    (ε : ℝ) (γ : Set.Icc (0 : ℝ) 1 → S) : ℕ :=
  sSup { m : ℕ | HasCoarseVariation ε γ m }

/-- A finite subset `E ⊆ S` is `(n, δ)`-separated under `f` if every pair of distinct points in `E`
    reaches distance at least `δ` at some iterate `k < n`. -/
def IsSeparated {S : Type*} [MetricSpace S] (f : S ≃ₜ S) (n : ℕ) (δ : ℝ) (E : Finset S) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃ k : ℕ, k < n ∧ δ ≤ dist (f^[k] x) (f^[k] y)

/-- Maximum cardinality `s(f, n, δ)` of an `(n, δ)`-separated finite subset of `S`. -/
noncomputable def sepCard {S : Type*} [MetricSpace S] (f : S ≃ₜ S) (n : ℕ) (δ : ℝ) : ℕ :=
  sSup { k : ℕ | ∃ E : Finset S, IsSeparated f n δ E ∧ E.card = k }

/-- Exponential growth rate of `(n, δ)`-separated sets at scale `δ`, in `ℝ≥0∞`. -/
noncomputable def scaleEntropy {S : Type*} [MetricSpace S] (f : S ≃ₜ S) (δ : ℝ) : ENNReal :=
  Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (sepCard f n δ : ℝ) / (n : ℝ))) Filter.atTop

/-- Bowen-Dinaburg topological entropy `h(f) = sup_{δ > 0} limsup_{n → ∞} (1/n) log s(f, n, δ)`. -/
noncomputable def topologicalEntropy {S : Type*} [MetricSpace S] (f : S ≃ₜ S) : ENNReal :=
  ⨆ δ : { d : ℝ // 0 < d }, scaleEntropy f δ.1

/-- Iterated path-growth rate `limsup_{n → ∞} (1/n) log V_ε(f^n(α))` in `ℝ≥0∞`. -/
noncomputable def coarseGrowthRate {S : Type*} [MetricSpace S]
    (f : S ≃ₜ S) (α : Arc S) (ε : ℝ) : ENNReal :=
  Filter.limsup
    (fun n : ℕ => ENNReal.ofReal (Real.log (epsLength ε (fun t => f^[n] (α.toFun t)) : ℝ) / (n : ℝ)))
    Filter.atTop

/-- Sanity check 1: `HasCoarseVariation` always holds for `m = 0`. -/
theorem hasCoarseVariation_zero {S : Type*} [MetricSpace S]
    (ε : ℝ) (γ : Set.Icc (0 : ℝ) 1 → S) : HasCoarseVariation ε γ 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Sanity check 2: a constant path has `epsLength ε = 0` whenever `ε > 0`. -/
theorem epsLength_const {S : Type*} [MetricSpace S]
    {ε : ℝ} (hε : 0 < ε) (s₀ : S) : epsLength ε (fun _ => s₀) = 0 := by
  have hzero : ∀ m, HasCoarseVariation ε (fun _ : Set.Icc (0 : ℝ) 1 => s₀) m → m = 0 := by
    intro m hm
    by_contra hm0
    have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    rcases hm with ⟨a, b, _, _, hdiam⟩
    have hsub :
        (fun _ : Set.Icc (0 : ℝ) 1 => s₀) '' { t : Set.Icc (0 : ℝ) 1 | a ⟨0, hpos⟩ ≤ t.1 ∧ t.1 ≤ b ⟨0, hpos⟩ }
          ⊆ ({s₀} : Set S) := by
      rintro y ⟨t, _, rfl⟩
      rfl
    have hle : Metric.diam
        ((fun _ : Set.Icc (0 : ℝ) 1 => s₀) '' { t : Set.Icc (0 : ℝ) 1 | a ⟨0, hpos⟩ ≤ t.1 ∧ t.1 ≤ b ⟨0, hpos⟩ })
        ≤ Metric.diam ({s₀} : Set S) :=
      Metric.diam_mono hsub Bornology.isBounded_singleton
    rw [Metric.diam_singleton] at hle
    linarith [hdiam ⟨0, hpos⟩]
  have hset : { m : ℕ | HasCoarseVariation ε (fun _ : Set.Icc (0 : ℝ) 1 => s₀) m } = {0} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨hzero m, fun h => h ▸ hasCoarseVariation_zero ε _⟩
  unfold epsLength
  rw [hset, csSup_singleton]

/-- Sanity check 3: at horizon `n = 0`, any separated subset has at most `1` point. -/
theorem isSeparated_zero_card_le_one {S : Type*} [MetricSpace S] (f : S ≃ₜ S) (δ : ℝ)
    {E : Finset S} (hE : IsSeparated f 0 δ E) : E.card ≤ 1 := by
  by_contra hlt
  have hgt : 1 < E.card := Nat.lt_of_not_le hlt
  rcases Finset.one_lt_card.mp hgt with ⟨x, hx, y, hy, hxy⟩
  rcases hE x hx y hy hxy with ⟨k, hk0, _⟩
  exact Nat.not_lt_zero k hk0

/-- Sanity check 4: iterates of `Homeomorph.refl` fix every point, so `(n, δ)`-separation for `n ≥ 1`
    coincides with `(1, δ)`-separation. -/
theorem isSeparated_refl_iff {S : Type*} [MetricSpace S] {n : ℕ} (hn : 1 ≤ n)
    (δ : ℝ) (E : Finset S) :
    IsSeparated (Homeomorph.refl S) n δ E ↔ IsSeparated (Homeomorph.refl S) 1 δ E := by
  have hiter : ∀ k (x : S), ((Homeomorph.refl S)^[k] x) = x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply']
  constructor
  · intro h x hx y hy hxy
    rcases h x hx y hy hxy with ⟨k, _, hdist⟩
    refine ⟨0, Nat.zero_lt_one, ?_⟩
    simpa [hiter k x, hiter k y] using hdist
  · intro h x hx y hy hxy
    rcases h x hx y hy hxy with ⟨k, hk1, hdist⟩
    refine ⟨0, hn, ?_⟩
    simpa [hiter k x, hiter k y] using hdist

/-- Sanity check 5: for the identity homeomorphism, `sepCard` is constant for all `n ≥ 1`. -/
theorem sepCard_refl_const {S : Type*} [MetricSpace S] {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) :
    sepCard (Homeomorph.refl S) n δ = sepCard (Homeomorph.refl S) 1 δ := by
  simp only [sepCard, isSeparated_refl_iff hn]

/--
**Bavard-Calegari-Walker Coarse Variation Conjecture** (arXiv:2609.17879v1, Section 1):
For every compact topological surface `S` (compact metric 2-manifold without boundary),
every homeomorphism `f : S ≃ₜ S`, every arc `α : [0, 1] → S`, and every `ε > 0`,
$$\limsup_{n\to\infty} \frac{1}{n} \log V_\epsilon(f^n(\alpha)) \le h(f).$$
-/
def BavardCalegariWalkerConjecture : Prop :=
  ∀ (S : Type) [MetricSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (f : S ≃ₜ S) (α : Arc S) (ε : ℝ), 0 < ε →
      coarseGrowthRate f α ε ≤ topologicalEntropy f

end DriveCurated.Batch175.FM547
