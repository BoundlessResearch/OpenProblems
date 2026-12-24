/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B155ai-AS1276): the Telek–Feliu
conjecture on multistationarity regions. For a mass-action reaction network, if the
multistationarity-allowing region `Σ` (rate constants only) is connected, is the
multistationarity-enabling region `Σ̃` (rate constants and total amounts) connected?

Source: N. McClure and A. Shiu, "On the connectedness of multistationarity regions of small reaction
networks" (arXiv:2303.03960v2), Definition 4.2, Corollary 4.5 (`Σ̃` connected implies `Σ` connected)
and Remark 4.6: "Feliu and Telek conjectured that the following converse of Corollary 4.5 is true
[27, §3]: If Σ is connected, then so is Σ̃." The conjecture is from M. L. Telek and E. Feliu,
"Topological descriptors of the parameter region of multistationarity: deciding upon connectivity"
(arXiv:2209.13936, PLoS Comput. Biol. 2023). N. Kaihnsa and K. Wang (arXiv:2607.25456, 2026) prove
that `Σ` is connected for the cascade of Goldbeter–Koshland loops with two sites and conjecture
(their Conjecture 4.3) that `Σ̃` is disconnected for it, which would be a counterexample; so the
answer may be "no".

What `Goal` states: for every reaction network `G` with `n ≥ 1` species and `r ≥ 1` reactions and
every conservation-law matrix `W` (`d × n`, rows a basis of `S^⊥`), if
`Σ = {κ ∈ ℝ^r_{>0} | (G, κ) has two distinct positive steady states x₁, x₂ with x₁ - x₂ ∈ S}`
is connected, then
`Σ̃ = {(κ, c) | κ ∈ ℝ^r_{>0} and (G, κ) has two distinct positive steady states x₁, x₂ with
W x₁ = W x₂ = c}` is connected.

Modelling choices:
* A network is given by nonnegative integer reactant and product vectors for each reaction; the
  mass-action right-hand side is `f_κ(x) = ∑_i κ_i x^{y_i} (y'_i - y_i)` (McClure–Shiu, eq. (2)).
  Reactions with `y_i = y'_i` or repeated reactions are allowed; they do not change `f_κ` in an
  essential way (a trivial reaction contributes `0`, a repeated one rescales a rate).
* Stoichiometric compatibility classes: in `Σ` two steady states are in the same class iff
  `x₁ - x₂ ∈ S`; in `Σ̃` the class is `P_c = {x ≥ 0 | W x = c}` (eq. (6)). These agree since the rows
  of `W` span `S^⊥`.
* Connectedness is Mathlib's `IsConnected` in the subspace topology of `ℝ^r` and `ℝ^r × ℝ^d`; it
  includes nonemptiness. `Σ` is the projection of `Σ̃`, so they are empty together, and networks
  that are not multistationary fall outside the hypothesis. By McClure–Shiu, Proposition 4.7, the
  choice of `W` does not affect the topology of `Σ̃`; the `d = 0` case (`S = ℝ^n`) is included.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Boundless.Problems.Curated.TelekFeliuMultistationarityConnectedness

/-- A reaction network with `n` species and `r` reactions `y_i → y'_i`. -/
structure ReactionNetwork (n r : ℕ) where
  reactant : Fin r → Fin n → ℕ
  product : Fin r → Fin n → ℕ

/-- The reaction vector `y'_i - y_i ∈ ℝ^n`. -/
def ReactionNetwork.reactionVec {n r : ℕ} (G : ReactionNetwork n r) (i : Fin r) : Fin n → ℝ :=
  fun j => (G.product i j : ℝ) - (G.reactant i j : ℝ)

/-- The stoichiometric subspace `S`, spanned by the reaction vectors. -/
def ReactionNetwork.stoichiometricSubspace {n r : ℕ} (G : ReactionNetwork n r) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range G.reactionVec)

/-- The mass-action right-hand side `f_κ(x) = ∑_i κ_i x^{y_i} (y'_i - y_i)`. -/
def massActionRHS {n r : ℕ} (G : ReactionNetwork n r) (κ : Fin r → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j => ∑ i : Fin r, κ i * (∏ k : Fin n, x k ^ G.reactant i k) * G.reactionVec i j

/-- All coordinates are positive. -/
def IsPositiveVec {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, 0 < v j

/-- `W` is a conservation-law matrix: its rows form a basis of `S^⊥`. -/
def IsConservationLawMatrix {n r d : ℕ} (G : ReactionNetwork n r)
    (W : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  (∀ k : Fin d, ∀ i : Fin r, W k ⬝ᵥ G.reactionVec i = 0) ∧
  LinearIndependent ℝ (fun k : Fin d => W k) ∧
  (∀ v : Fin n → ℝ, (∀ i : Fin r, v ⬝ᵥ G.reactionVec i = 0) →
    v ∈ Submodule.span ℝ (Set.range (fun k : Fin d => W k)))

/-- The multistationarity-allowing region `Σ ⊆ ℝ^r_{>0}`. -/
def allowingRegion {n r : ℕ} (G : ReactionNetwork n r) : Set (Fin r → ℝ) :=
  {κ | IsPositiveVec κ ∧
    ∃ x₁ x₂ : Fin n → ℝ, IsPositiveVec x₁ ∧ IsPositiveVec x₂ ∧ x₁ ≠ x₂ ∧
      massActionRHS G κ x₁ = 0 ∧ massActionRHS G κ x₂ = 0 ∧
      x₁ - x₂ ∈ G.stoichiometricSubspace}

/-- The multistationarity-enabling region `Σ̃ ⊆ ℝ^r_{>0} × ℝ^d` with respect to `W`. -/
def enablingRegion {n r d : ℕ} (G : ReactionNetwork n r) (W : Matrix (Fin d) (Fin n) ℝ) :
    Set ((Fin r → ℝ) × (Fin d → ℝ)) :=
  {p | IsPositiveVec p.1 ∧
    ∃ x₁ x₂ : Fin n → ℝ, IsPositiveVec x₁ ∧ IsPositiveVec x₂ ∧ x₁ ≠ x₂ ∧
      massActionRHS G p.1 x₁ = 0 ∧ massActionRHS G p.1 x₂ = 0 ∧
      W.mulVec x₁ = p.2 ∧ W.mulVec x₂ = p.2}

/-- The Telek–Feliu conjecture (McClure–Shiu, Remark 4.6): `Σ` connected implies `Σ̃` connected. -/
def Goal : Prop :=
  ∀ (n r d : ℕ), 1 ≤ n → 1 ≤ r →
    ∀ (G : ReactionNetwork n r) (W : Matrix (Fin d) (Fin n) ℝ),
      IsConservationLawMatrix G W →
      IsConnected (allowingRegion G) →
      IsConnected (enablingRegion G W)

end Boundless.Problems.Curated.TelekFeliuMultistationarityConnectedness
