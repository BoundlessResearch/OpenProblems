/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170ai-AS1427): do
`s`-rectangular robust MDPs satisfy subgradient dominance (so that projected subgradient descent
finds globally optimal robust policies)?

Question: a tabular robust MDP has finite states `S` and actions `A`, an initial distribution `μ`,
a discount `γ ∈ [0, 1)`, a cost `c : S × A → [0, 1]` and a compact set `𝒫` of transition kernels.
For a policy `π` the robust cost is `J_𝒫(π) = max_{P ∈ 𝒫} J_{c,P}(π)`. By Danskin's theorem its
subdifferential is `∂J_𝒫(π) = conv {∇J_{c,P}(π) : P worst-case at π}`, with
`∇J_{c,P}(π)(s, a) = d̄^π_P(s) Q^π_{c,P}(s, a) / (1 - γ)`. `J_𝒫` is subgradient-dominant with
constant `D > 0` if `J_𝒫(π) - J_𝒫(π*) ≤ D · G(π)` for all policies `π, π*`, where
`G(π) = min_{g ∈ ∂J_𝒫(π)} max_{π'} ∑_{s,a} (π(a|s) - π'(a|s)) g(s, a)` is the smallest Frank–Wolfe gap.
The set `𝒫` is `s`-rectangular if `𝒫 = ∏_s 𝒫_s` with `𝒫_s ⊆ Δ(S)^A`.

Source: T. Kitamura, A. Ghosh, A. Ayoub, T. D. Chu, Cs. Szepesvári, "Revisiting Subgradient
Dominance in Robust MDPs: Counterexamples, Hardness, and Sufficient Conditions",
arXiv:2604.21177v2 (Oct 2026), Definition 3.1, Lemma 2.1, Table 1 and Section 5 ("Open
questions"): "whether PSD converges to globally optimal policies remains open. We conjecture that
s-rectangular RMDPs satisfy the subgradient dominance property".

What `Goal` states: for every such RMDP with full-support `μ` (Assumption 3.2 of the source) and
`s`-rectangular `𝒫` with nonempty compact factors, there is `D > 0` with
`J_𝒫(π) - J_𝒫(π*) ≤ D · G(π)` for all policies `π, π*`.

Modelling choices:
* `D` may depend on the whole instance (`S, A, μ, γ, c, 𝒫`); a finite `D` per instance answers the
  question. The source notes that in its NP-hard classes no polynomially bounded constant can exist
  unless P = NP.
* The cost is fixed (no cost uncertainty), i.e. the uncertainty set is `{c} × 𝒫`: this is the
  transition-uncertainty case of the conjecture.
* The factors `𝒫_s` are nonempty and compact but need not be convex, as in the source.
* `V^π_P` is the unique solution of the Bellman equation and `d̄^π_P` the unique solution of the
  flow equation `d = (1 - γ) μ + γ (d π P)`; both are given implicitly (`sSup` / existential) and
  are well defined since `γ < 1`. `J_{c,P}(π) = ∑_s μ(s) V^π_P(s)`.
* `∂J_𝒫(π)` is taken to be the Danskin convex hull, as in Lemma 2.1 of the source.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Boundless.Problems.Curated.SRectangularSubgradientDominance

/-- A probability vector on `Fin k`. -/
def IsProbDist {k : ℕ} (p : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- A stationary policy `π(a|s) = π s a`. -/
def IsPolicy {S A : ℕ} (π : Fin S → Fin A → ℝ) : Prop :=
  ∀ s, IsProbDist (π s)

/-- `Pset = ∏_s Pset_s` with each `Pset_s ⊆ Δ(S)^A` nonempty and compact. -/
def IsSRectangular {S A : ℕ} (P : Set (Fin S → Fin A → Fin S → ℝ)) : Prop :=
  ∃ Ps : Fin S → Set (Fin A → Fin S → ℝ),
    (∀ s, (Ps s).Nonempty ∧ IsCompact (Ps s) ∧ ∀ K ∈ Ps s, ∀ a, IsProbDist (K a)) ∧
    P = {Q | ∀ s, Q s ∈ Ps s}

/-- `V` solves the Bellman equation for `π` under kernel `P`. -/
def IsValue {S A : ℕ} (γ : ℝ) (c : Fin S → Fin A → ℝ) (P : Fin S → Fin A → Fin S → ℝ)
    (π : Fin S → Fin A → ℝ) (V : Fin S → ℝ) : Prop :=
  ∀ s, V s = ∑ a, π s a * (c s a + γ * ∑ s', P s a s' * V s')

/-- `d` is the normalised discounted state occupancy measure of `π` under `P`. -/
def IsOccupancy {S A : ℕ} (γ : ℝ) (μ : Fin S → ℝ) (P : Fin S → Fin A → Fin S → ℝ)
    (π : Fin S → Fin A → ℝ) (d : Fin S → ℝ) : Prop :=
  ∀ s', d s' = (1 - γ) * μ s' + γ * ∑ s, ∑ a, d s * π s a * P s a s'

/-- `Q(s, a) = c(s, a) + γ ∑_{s'} P(s'|s, a) V(s')`. -/
def actionValue {S A : ℕ} (γ : ℝ) (c : Fin S → Fin A → ℝ) (P : Fin S → Fin A → Fin S → ℝ)
    (V : Fin S → ℝ) (s : Fin S) (a : Fin A) : ℝ :=
  c s a + γ * ∑ s', P s a s' * V s'

/-- `J_{c,P}(π) = ∑_s μ(s) V(s)`. -/
noncomputable def cost {S A : ℕ} (γ : ℝ) (μ : Fin S → ℝ) (c : Fin S → Fin A → ℝ)
    (P : Fin S → Fin A → Fin S → ℝ) (π : Fin S → Fin A → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ V, IsValue γ c P π V ∧ v = ∑ s, μ s * V s}

/-- The robust cost `J_Pset(π) = sup_{P ∈ Pset} J_{c,P}(π)`. -/
noncomputable def robustCost {S A : ℕ} (γ : ℝ) (μ : Fin S → ℝ) (c : Fin S → Fin A → ℝ)
    (Pset : Set (Fin S → Fin A → Fin S → ℝ)) (π : Fin S → Fin A → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ P ∈ Pset, v = cost γ μ c P π}

/-- The worst-case kernels at `π`. -/
def worstCase {S A : ℕ} (γ : ℝ) (μ : Fin S → ℝ) (c : Fin S → Fin A → ℝ)
    (Pset : Set (Fin S → Fin A → Fin S → ℝ)) (π : Fin S → Fin A → ℝ) :
    Set (Fin S → Fin A → Fin S → ℝ) :=
  {P ∈ Pset | cost γ μ c P π = robustCost γ μ c Pset π}

/-- `g = ∇J_{c,P}(π)`, i.e. `g(s, a) = d̄(s) Q(s, a) / (1 - γ)` (policy gradient theorem). -/
def IsGradient {S A : ℕ} (γ : ℝ) (μ : Fin S → ℝ) (c : Fin S → Fin A → ℝ)
    (P : Fin S → Fin A → Fin S → ℝ) (π : Fin S → Fin A → ℝ) (g : Fin S × Fin A → ℝ) : Prop :=
  ∃ V d : Fin S → ℝ, IsValue γ c P π V ∧ IsOccupancy γ μ P π d ∧
    ∀ p : Fin S × Fin A, g p = 1 / (1 - γ) * d p.1 * actionValue γ c P V p.1 p.2

/-- The Danskin subdifferential `conv {∇J_{c,P}(π) : P worst-case at π}`. -/
def subdiff {S A : ℕ} (γ : ℝ) (μ : Fin S → ℝ) (c : Fin S → Fin A → ℝ)
    (Pset : Set (Fin S → Fin A → Fin S → ℝ)) (π : Fin S → Fin A → ℝ) : Set (Fin S × Fin A → ℝ) :=
  convexHull ℝ {g | ∃ P ∈ worstCase γ μ c Pset π, IsGradient γ μ c P π g}

/-- The smallest Frank–Wolfe gap `G(π)`. -/
noncomputable def fwGap {S A : ℕ} (γ : ℝ) (μ : Fin S → ℝ) (c : Fin S → Fin A → ℝ)
    (Pset : Set (Fin S → Fin A → Fin S → ℝ)) (π : Fin S → Fin A → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ g ∈ subdiff γ μ c Pset π,
    v = sSup {w : ℝ | ∃ π' : Fin S → Fin A → ℝ, IsPolicy π' ∧
      w = ∑ s, ∑ a, (π s a - π' s a) * g (s, a)}}

/-- Subgradient dominance for `s`-rectangular robust MDPs (Kitamura et al. conjecture). -/
def Goal : Prop :=
  ∀ S A : ℕ, 1 ≤ S → 1 ≤ A →
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
  ∀ μ : Fin S → ℝ, IsProbDist μ → (∀ s, 0 < μ s) →
  ∀ c : Fin S → Fin A → ℝ, (∀ s a, 0 ≤ c s a ∧ c s a ≤ 1) →
  ∀ Pset : Set (Fin S → Fin A → Fin S → ℝ), IsSRectangular Pset →
  ∃ D : ℝ, 0 < D ∧
    ∀ π πStar : Fin S → Fin A → ℝ, IsPolicy π → IsPolicy πStar →
      robustCost γ μ c Pset π - robustCost γ μ c Pset πStar ≤ D * fwGap γ μ c Pset π

end Boundless.Problems.Curated.SRectangularSubgradientDominance
