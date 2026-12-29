import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith

/-!
# AR997: Polylogarithmic Deterministic LOCAL (Δ+1)-Coloring under Bounded Neighborhood Independence

Primary source:
  Marc Fuchs and Fabian Kuhn,
  "Distributed (Δ+1)-Coloring in Graphs of Bounded Neighborhood Independence",
  arXiv:2510.21549v3 [cs.DC] (published 24 Oct 2025, v3 2 Sep 2026; OPODIS 2025),
  Section 6 (Conclusions), Open Question 1.
  URL: https://arxiv.org/abs/2510.21549

Subsequent related work:
  - Marc Fuchs and Fabian Kuhn, "Greedy-Like Defective Coloring: Distributed Algorithms
    and Applications", arXiv:2608.02386 (3 Aug 2026; OPODIS 2026).
  - Marc Fuchs and Fabian Kuhn, "Distributed (Δ+1)-Coloring in O(sqrt(Δ) + log* n) Rounds",
    arXiv:2610.16575 (12 Oct 2026).

Verbatim open quote (Section 6, Open Question 1):
  "One natural open question is whether we can improve the complexity for graphs with
  \theta = O(1) or \theta = poly log \Delta from quasipolynomial in log \Delta to
  poly log \Delta."

Formalization notes:
  - Strictly formalizes Section 6 Open Question 1 (\theta = O(1) bounded neighborhood
    independence -> poly(log \Delta) + O(log* n) deterministic LOCAL rounds).
    General-graph o(sqrt(\Delta)) + O(log* n) coloring (Open Question 2) is out of scope.
  - `vertexDegree` counts neighbors via `Finset.filter`; `HasBoundedDegree` bounds it by `\Delta`.
  - `HasBoundedNbhdIndep G \theta` requires every independent subset of any open neighborhood
    `N_G(v)` to have cardinality at most `\theta`.
  - `LocalColoringAlg` formalizes synchronous deterministic `T(n, \Delta)`-round LOCAL
    algorithms via invariance under rooted `uid`-labeled closed radius-`T(n, \Delta)` ball
    isomorphism (`IsRootedBallIso` using `SimpleGraph.edist`).
  - `logStar` is proved terminating via `Nat.log_lt_self`.
  - Sanity theorems prove exact `logStar` values, neighborhood independence bounds on `⊤`
    (`θ = 1`) and `pathGraph` (`θ = 2`), `0`-round `1`-coloring for `Δ = 0`, and a `1`-round
    local-minimum independent-set LOCAL algorithm (`localMinIDAlg`).
-/

namespace DriveCurated.Batch142.AR997

/-! ### Graph Parameters, Identifiers, and Proper Colorings -/

section
open Classical

/-- Combinatorial degree of vertex `v` in `G : SimpleGraph (Fin n)`. -/
noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj v w)).card

/-- Every vertex of `G` has degree at most `Δ`. -/
def HasBoundedDegree {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) : Prop :=
  ∀ v : Fin n, vertexDegree G v ≤ Δ

end

/-- `G` has neighborhood independence at most `θ`: every independent subset of any open
neighborhood `N_G(v)` has cardinality at most `θ`. -/
def HasBoundedNbhdIndep {n : ℕ} (G : SimpleGraph (Fin n)) (θ : ℕ) : Prop :=
  ∀ v : Fin n, ∀ S : Finset (Fin n),
    (∀ u ∈ S, G.Adj v u) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y) →
    S.card ≤ θ

/-- Valid polynomial-range injective node identifiers in `{0, ..., n^c_id + 1}`. -/
def ValidIDs (n c_id : ℕ) (uid : Fin n → ℕ) : Prop :=
  Function.Injective uid ∧ ∀ v : Fin n, uid v < n ^ c_id + 2

/-- Proper `k`-coloring of `G` with palette `{0, ..., k - 1}`. -/
def IsProperColoring {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (col : Fin n → ℕ) : Prop :=
  (∀ v : Fin n, col v < k) ∧
  (∀ u v : Fin n, G.Adj u v → col u ≠ col v)

/-! ### Iterated Logarithm `log* n` -/

/-- Iterated base-2 logarithm `log* n`: number of applications of `⌊log₂(·)⌋` required to
reach `≤ 1`. -/
def logStar (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0
  else 1 + logStar (Nat.log 2 n)
decreasing_by
  exact Nat.log_lt_self 2 (by omega)

@[simp] theorem logStar_zero : logStar 0 = 0 := by
  rw [logStar]
  simp

@[simp] theorem logStar_one : logStar 1 = 0 := by
  rw [logStar]
  simp

theorem logStar_two : logStar 2 = 1 := by
  have hlog : Nat.log 2 2 = 1 := by
    rw [show (2 : ℕ) = 2 ^ 1 by rfl]
    exact Nat.log_pow (by decide : 1 < 2) 1
  rw [logStar]
  split_ifs with h
  · omega
  · rw [hlog, logStar_one]

theorem logStar_four : logStar 4 = 2 := by
  have hlog : Nat.log 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    exact Nat.log_pow (by decide : 1 < 2) 2
  rw [logStar]
  split_ifs with h
  · omega
  · rw [hlog, logStar_two]

theorem logStar_sixteen : logStar 16 = 3 := by
  have hlog : Nat.log 2 16 = 4 := by
    rw [show (16 : ℕ) = 2 ^ 4 by rfl]
    exact Nat.log_pow (by decide : 1 < 2) 4
  rw [logStar]
  split_ifs with h
  · omega
  · rw [hlog, logStar_four]

/-! ### Deterministic Synchronous `LOCAL` Model -/

/-- Isomorphism of rooted, `uid`-labeled closed balls of radius `r` around `v₁` in `G₁` and
`v₂` in `G₂`, preserving the root, node identifiers, and induced adjacency. -/
def IsRootedBallIso {n : ℕ}
    (G₁ G₂ : SimpleGraph (Fin n)) (uid₁ uid₂ : Fin n → ℕ)
    (r : ℕ) (v₁ v₂ : Fin n) : Prop :=
  ∃ (φ : {u : Fin n // G₁.edist v₁ u ≤ (r : ℕ∞)} →
         {w : Fin n // G₂.edist v₂ w ≤ (r : ℕ∞)}),
    Function.Bijective φ ∧
    (φ ⟨v₁, by simp⟩).1 = v₂ ∧
    (∀ u, uid₂ (φ u).1 = uid₁ u.1) ∧
    (∀ u w, G₂.Adj (φ u).1 (φ w).1 ↔ G₁.Adj u.1 w.1)

/-- Deterministic distributed `LOCAL` graph coloring algorithm.
On graphs of order `n` and degree bound `Δ`, each vertex `v` runs `rounds n Δ` synchronous
rounds and outputs a color depending only on the isomorphism class of its rooted `uid`-labeled
closed radius-`rounds n Δ` ball (`local_inv`). -/
structure LocalColoringAlg where
  rounds : ℕ → ℕ → ℕ
  run : {n : ℕ} → SimpleGraph (Fin n) → ℕ → (Fin n → ℕ) → Fin n → ℕ
  local_inv :
    ∀ {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (Δ : ℕ) (uid₁ uid₂ : Fin n → ℕ)
      (v₁ v₂ : Fin n),
      IsRootedBallIso G₁ G₂ uid₁ uid₂ (rounds n Δ) v₁ v₂ →
      run G₁ Δ uid₁ v₁ = run G₂ Δ uid₂ v₂

/-! ### Main Open Question (Fuchs–Kuhn `arXiv:2510.21549v3`, Section 6, Question 1) -/

/-- For every constant neighborhood independence bound `θ ≥ 1` and identifier exponent
`c_id ≥ 1`, there exists a deterministic `LOCAL` algorithm computing a proper `(Δ + 1)`-coloring
in `O((log Δ)^d + log* n)` rounds on all `n`-vertex graphs with maximum degree at most `Δ`
and neighborhood independence at most `θ`. -/
def BoundedNeighborhoodIndependencePolylogColoring : Prop :=
  ∀ (θ c_id : ℕ), 1 ≤ θ → 1 ≤ c_id →
    ∃ (alg : LocalColoringAlg) (C d : ℕ),
      (∀ n Δ, alg.rounds n Δ ≤ C * (Nat.log 2 (Δ + 2) + 1) ^ d + C * (logStar n + 1)) ∧
      (∀ {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) (uid : Fin n → ℕ),
        1 ≤ n →
        ValidIDs n c_id uid →
        HasBoundedDegree G Δ →
        HasBoundedNbhdIndep G θ →
        IsProperColoring G (Δ + 1) (alg.run G Δ uid))

/-! ### Concrete Sanity Checks -/

/-- Sanity check 1: every complete graph `⊤` on `Fin n` has neighborhood independence `1`. -/
theorem top_hasBoundedNbhdIndep (n : ℕ) :
    HasBoundedNbhdIndep (⊤ : SimpleGraph (Fin n)) 1 := by
  intro v S _ hInd
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  by_contra hne
  exact hInd x hx y hy hne (by simpa using hne)

/-- Path graph `P_n` on `Fin n`: `u` and `v` are adjacent iff `|u - v| = 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Sanity check 2: every path graph `pathGraph n` has neighborhood independence at most `2`. -/
theorem pathGraph_hasBoundedNbhdIndep (n : ℕ) :
    HasBoundedNbhdIndep (pathGraph n) 2 := by
  intro v S hAdj _
  let S₁ : Finset (Fin n) := S.filter (fun u => u.1 < v.1)
  let S₂ : Finset (Fin n) := S.filter (fun u => ¬ u.1 < v.1)
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hlt : u.1 < v.1
    · exact Or.inl ⟨hu, hlt⟩
    · exact Or.inr ⟨hu, hlt⟩
  have hc1 : S₁.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    rw [Finset.mem_filter] at hx hy
    have hax := hAdj x hx.1
    have hay := hAdj y hy.1
    change v.1 + 1 = x.1 ∨ x.1 + 1 = v.1 at hax
    change v.1 + 1 = y.1 ∨ y.1 + 1 = v.1 at hay
    exact Fin.ext (by omega)
  have hc2 : S₂.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    rw [Finset.mem_filter] at hx hy
    have hax := hAdj x hx.1
    have hay := hAdj y hy.1
    change v.1 + 1 = x.1 ∨ x.1 + 1 = v.1 at hax
    change v.1 + 1 = y.1 ∨ y.1 + 1 = v.1 at hay
    exact Fin.ext (by omega)
  have hle := Finset.card_le_card hsub
  have hun := Finset.card_union_le S₁ S₂
  omega

/-- Trivial `0`-round `LOCAL` coloring algorithm assigning color `0` to every vertex. -/
def zeroRoundColoringAlg : LocalColoringAlg where
  rounds _ _ := 0
  run _ _ _ _ := 0
  local_inv _ _ _ _ _ _ _ _ := rfl

section
open Classical

/-- Sanity check 3: when `Δ = 0`, `zeroRoundColoringAlg` yields a proper `1`-coloring in `0`
rounds. -/
theorem zeroRoundColoringAlg_proper {n : ℕ} (G : SimpleGraph (Fin n)) (uid : Fin n → ℕ)
    (hdeg : HasBoundedDegree G 0) :
    IsProperColoring G 1 (zeroRoundColoringAlg.run G 0 uid) := by
  refine ⟨fun _ => Nat.zero_lt_one, fun u v huv => ?_⟩
  exfalso
  have h0 : vertexDegree G u ≤ 0 := hdeg u
  have hpos : 0 < vertexDegree G u := by
    unfold vertexDegree
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
  omega

/-- Concrete `1`-round `LOCAL` algorithm marking local-minimum IDs in `B_1(v)` with color `0`
and all other vertices with color `1`. -/
noncomputable def localMinIDAlg : LocalColoringAlg where
  rounds _ _ := 1
  run {n} G _ uid v :=
    if ∀ u : Fin n, G.edist v u ≤ (1 : ℕ∞) → uid v ≤ uid u then 0 else 1
  local_inv {n} G₁ G₂ _ uid₁ uid₂ v₁ v₂ hiso := by
    rcases hiso with ⟨φ, hbij, hroot, huid, _⟩
    have hv : uid₂ v₂ = uid₁ v₁ :=
      (congrArg uid₂ hroot.symm).trans (huid ⟨v₁, by simp⟩)
    have hiff :
        (∀ u : Fin n, G₁.edist v₁ u ≤ (1 : ℕ∞) → uid₁ v₁ ≤ uid₁ u) ↔
        (∀ w : Fin n, G₂.edist v₂ w ≤ (1 : ℕ∞) → uid₂ v₂ ≤ uid₂ w) := by
      constructor
      · intro h₁ w hw
        obtain ⟨u, hu⟩ := hbij.surjective ⟨w, hw⟩
        have hwu : uid₂ w = uid₁ u.1 := by
          have hw1 : w = (φ u).1 := congrArg Subtype.val hu.symm
          rw [hw1]
          exact huid u
        rw [hv, hwu]
        exact h₁ u.1 u.2
      · intro h₂ u hu
        have hφ : uid₁ u = uid₂ (φ ⟨u, hu⟩).1 := (huid ⟨u, hu⟩).symm
        rw [← hv, hφ]
        exact h₂ (φ ⟨u, hu⟩).1 (φ ⟨u, hu⟩).2
    split_ifs
    · rfl
    · exact False.elim (by tauto)
    · exact False.elim (by tauto)
    · rfl

/-- Sanity check 4: vertices receiving color `0` under `localMinIDAlg` form an independent
set whenever `uid` is valid (injective). -/
theorem localMinIDAlg_zero_indep {n c_id Δ : ℕ} (G : SimpleGraph (Fin n))
    (uid : Fin n → ℕ) (huid : ValidIDs n c_id uid) :
    ∀ u v : Fin n, G.Adj u v →
      ¬ (localMinIDAlg.run G Δ uid u = 0 ∧ localMinIDAlg.run G Δ uid v = 0) := by
  intro u v huv ⟨hu0, hv0⟩
  dsimp only [localMinIDAlg] at hu0 hv0
  split_ifs at hu0 with h1
  split_ifs at hv0 with h2
  have huv_le : G.edist u v ≤ (1 : ℕ∞) := by
    rw [G.edist_eq_one_iff_adj.mpr huv]
  have hvu_le : G.edist v u ≤ (1 : ℕ∞) := by
    rw [G.edist_eq_one_iff_adj.mpr huv.symm]
  have heq : u = v := huid.1 (le_antisymm (h1 v huv_le) (h2 u hvu_le))
  exact G.ne_of_adj huv heq

end

end DriveCurated.Batch142.AR997
