import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# AS1585: The Alghafri–Dossou-Olory 2-Connected Block Connected-Induced-Subgraph Lower Bound Conjecture

Source: Ahmed Alghafri and Audace A. V. Dossou-Olory,
"Graphs with a given number of cut vertices and the fewest connected induced subgraphs",
arXiv:2612.00029v1 (22 Nov 2026), Section 8.3 (Conjecture 51) and Section 8.4 (Open Problem 3).
Primary source URL: https://arxiv.org/html/2612.00029v1

For a simple graph `B` and a subset `S ⊆ V(B)`, let `N(B)_S` denote the number of nonempty vertex
subsets `U ⊆ V(B)` containing `S` such that the induced subgraph `B[U]` is connected.
For integers `l ≥ 1` and `m ≥ 0`, let
  `μ_l(m) = (l - r) * T(q) + r * T(q + 1)`,
where `T(g) = g * (g + 1) / 2 = Nat.choose (g + 1) 2`, `q = m / l`, and `r = m % l`.
Equivalently, `μ_l(m)` is the minimum of `∑_{i=1}^l T(g_i)` over nonnegative integer compositions
`g_1 + ⋯ + g_l = m`, and `1 + μ_l(k - l)` is the minimum of `N(C_k)_S` over `|S| = l` in the
`k`-cycle `C_k` (attained when `S` is spread evenly around `C_k`).

Conjecture 51 asserts that for every 2-connected graph `B` of order `k` and every nonempty subset
`S ⊆ V(B)` of size `l = |S| ≥ 1`,
  `N(B)_S ≥ 1 + μ_l(k - l)`.
Known (Lemma 52): holds for `l ≥ k / 2`, whenever `S` lies on a common cycle of `B` (in particular
for `l ≤ 2`), and for all `k ≤ 9` by exhaustive computer verification. Open for `k ≥ 10` and
`3 ≤ l < k / 2`.
-/

namespace AI4S.AS1585

/-- The `g`-th triangular number `T(g) = g(g + 1)/2 = C(g + 1, 2)`, equal to the number of
nonempty connected induced subgraphs of the path `P_g`. -/
def triNum (g : ℕ) : ℕ :=
  g * (g + 1) / 2

/-- The balanced triangular-number minimum `μ_l(m) = (l - r) * T(q) + r * T(q + 1)` where
`q = m / l` and `r = m % l`. For `l ≥ 1`, this equals the minimum of `∑_{i=1}^l T(g_i)` over all
nonnegative integer compositions of `m` into `l` parts. -/
def balancedTriMin (l m : ℕ) : ℕ :=
  let q := m / l
  let r := m % l
  (l - r) * triNum q + r * triNum (q + 1)

/-- A finite simple graph `B` on `Fin k` is 2-connected if `k ≥ 3`, `B` is connected, and deleting
any single vertex leaves a connected induced subgraph (no cut vertex). -/
def IsTwoConnected {k : ℕ} (B : SimpleGraph (Fin k)) : Prop :=
  3 ≤ k ∧ B.Connected ∧ ∀ v : Fin k, (B.induce {u : Fin k | u ≠ v}).Connected

/-- The number `N(B)_S` of nonempty vertex subsets `U ⊆ V(B)` containing `S` whose induced
subgraph `B[U]` is connected. -/
noncomputable def numConnectedSetsContaining {k : ℕ} (B : SimpleGraph (Fin k))
    (S : Finset (Fin k)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun U : Finset (Fin k) =>
    S ⊆ U ∧ U.Nonempty ∧ (B.induce (U : Set (Fin k))).Connected)).card

/-- **Conjecture 51 (Alghafri–Dossou-Olory, 2026)**: For every 2-connected simple graph `B` of
order `k` and every nonempty subset `S ⊆ V(B)` with `|S| = l ≥ 1`, the number `N(B)_S` of
connected induced subgraphs containing `S` satisfies `N(B)_S ≥ 1 + μ_l(k - l)`. -/
def AlghafriDossouOloryBlockConjecture : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) (S : Finset (Fin k)),
    IsTwoConnected B →
    1 ≤ S.card →
    1 + balancedTriMin S.card (k - S.card) ≤ numConnectedSetsContaining B S

/-! ### Verified Sanity Theorems -/

/-- `triNum g` coincides with `Nat.choose (g + 1) 2`. -/
theorem triNum_eq_choose (g : ℕ) : triNum g = Nat.choose (g + 1) 2 := by
  unfold triNum
  rw [Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- For `l = 1`, `μ_1(k - 1) = C(k, 2) = X_k`. -/
theorem balancedTriMin_one (k : ℕ) (hk : 1 ≤ k) :
    balancedTriMin 1 (k - 1) = Nat.choose k 2 := by
  unfold balancedTriMin
  dsimp only
  rw [Nat.div_one, Nat.mod_one]
  simp [triNum_eq_choose, Nat.sub_add_cancel hk]

/-- For `l = 2`, `1 + μ_2(k - 2) = ⌊(k - 1)^2 / 4⌋ + 1 = Q(k)`. -/
theorem balancedTriMin_two (k : ℕ) (hk : 2 ≤ k) :
    1 + balancedTriMin 2 (k - 2) = (k - 1) ^ 2 / 4 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : 2 + m - 2 = m := by omega
  have hm1 : 2 + m - 1 = m + 1 := by omega
  rw [hm, hm1]
  unfold balancedTriMin triNum
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hdiv : (t + t) / 2 = t := by omega
    have hmod : (t + t) % 2 = 0 := by omega
    dsimp only
    rw [hdiv, hmod]
    have h1 : 2 * (t * (t + 1) / 2) = t * (t + 1) := by
      have hev : Even (t * (t + 1)) := Nat.even_mul_succ_self t
      obtain ⟨s, hs⟩ := hev
      omega
    have h2 : (t + t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by
      nlinarith
    omega
  · have hdiv : (2 * t + 1) / 2 = t := by omega
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    dsimp only
    rw [hdiv, hmod]
    have h1 : t * (t + 1) / 2 + (t + 1) * (t + 1 + 1) / 2 = (t + 1) ^ 2 := by
      have hev1 : Even (t * (t + 1)) := Nat.even_mul_succ_self t
      have hev2 : Even ((t + 1) * (t + 1 + 1)) := Nat.even_mul_succ_self (t + 1)
      obtain ⟨s1, hs1⟩ := hev1
      obtain ⟨s2, hs2⟩ := hev2
      have hd1 : t * (t + 1) / 2 = s1 := by omega
      have hd2 : (t + 1) * (t + 1 + 1) / 2 = s2 := by omega
      nlinarith
    have h2 : (2 * t + 1 + 1) ^ 2 = 4 * (t + 1) ^ 2 := by
      nlinarith
    omega

/-- When `l ≥ k / 2` (i.e., `k ≤ 2 * l` and `l ≤ k`), the balanced bound simplifies to
`1 + μ_l(k - l) = k - l + 1`, matching Lemma 52(a). -/
theorem balancedTriMin_large_subset (k l : ℕ) (hl : 1 ≤ l) (hkl : k ≤ 2 * l) (hlk : l ≤ k) :
    1 + balancedTriMin l (k - l) = k - l + 1 := by
  unfold balancedTriMin triNum
  have hle : k - l ≤ l := by omega
  rcases eq_or_lt_of_le hle with hEq | hLt
  · rw [hEq]
    have hdiv : l / l = 1 := Nat.div_self (by omega)
    have hmod : l % l = 0 := Nat.mod_self l
    dsimp only
    rw [hdiv, hmod]
    simp [Nat.add_comm]
  · have hdiv : (k - l) / l = 0 := Nat.div_eq_of_lt hLt
    have hmod : (k - l) % l = k - l := Nat.mod_eq_of_lt hLt
    dsimp only
    rw [hdiv, hmod]
    simp [Nat.add_comm]

/-- When `S = V(B)` (so `m = 0`), `μ_l(0) = 0`. -/
theorem balancedTriMin_zero (l : ℕ) : balancedTriMin l 0 = 0 := by
  unfold balancedTriMin triNum
  simp

/-- The complete graph `K_3` is 2-connected. -/
theorem completeGraph_fin3_isTwoConnected : IsTwoConnected (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨by omega, ?_, ?_⟩
  · refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable h
  · intro v
    have : Nonempty {u : Fin 3 | u ≠ v} := by
      by_cases hv : v = 0
      · exact ⟨⟨1, by rw [hv]; decide⟩⟩
      · exact ⟨⟨0, fun h => hv h.symm⟩⟩
    refine ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ => ?_⟩
    by_cases h : u₁ = u₂
    · subst h
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show ((⊤ : SimpleGraph (Fin 3)).induce {u | u ≠ v}).Adj
        ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ from h)

/-- For every 2-connected graph `B`, `V(B)` itself is a valid connected superset of any `S`,
so `N(B)_S ≥ 1`. -/
theorem numConnectedSetsContaining_pos {k : ℕ} (B : SimpleGraph (Fin k))
    (S : Finset (Fin k)) (hB : IsTwoConnected B) :
    1 ≤ numConnectedSetsContaining B S := by
  classical
  unfold numConnectedSetsContaining
  have hk : 0 < k := by have := hB.1; omega
  refine Finset.card_pos.mpr ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
  · exact Finset.subset_univ S
  · exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  · have : Nonempty ((Finset.univ : Finset (Fin k)) : Set (Fin k)) :=
      ⟨⟨⟨0, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _)⟩⟩
    refine ⟨fun ⟨u, _⟩ ⟨v, _⟩ => ?_⟩
    obtain ⟨w⟩ := hB.2.1 u v
    let f : B →g B.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k)) :=
      { toFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        map_rel' := fun h => h }
    exact ⟨w.map f⟩

/-- When `S = V(B)`, the only superset of `S` is `V(B)` itself, so `N(B)_{V(B)} = 1`, showing
that Conjecture 51 is tight for `l = k`. -/
theorem numConnectedSetsContaining_univ {k : ℕ} (B : SimpleGraph (Fin k))
    (hB : IsTwoConnected B) :
    numConnectedSetsContaining B Finset.univ = 1 := by
  classical
  have hge : 1 ≤ numConnectedSetsContaining B Finset.univ :=
    numConnectedSetsContaining_pos B Finset.univ hB
  unfold numConnectedSetsContaining at hge ⊢
  have hsub : Finset.univ.filter (fun U : Finset (Fin k) =>
      Finset.univ ⊆ U ∧ U.Nonempty ∧ (B.induce (U : Set (Fin k))).Connected) ⊆ {Finset.univ} := by
    intro U hU
    rw [Finset.mem_filter] at hU
    rw [Finset.mem_singleton]
    exact Finset.Subset.antisymm (Finset.subset_univ U) hU.2.1
  have hle : (Finset.univ.filter (fun U : Finset (Fin k) =>
      Finset.univ ⊆ U ∧ U.Nonempty ∧ (B.induce (U : Set (Fin k))).Connected)).card ≤ 1 := by
    calc _ ≤ ({Finset.univ} : Finset (Finset (Fin k))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  omega

/-- Concrete non-cycle tightness check: for `K_{2,3}` (`k = 5`, `l = 3`), the conjectured lower
bound is `1 + μ_3(2) = 3`. -/
theorem k23_bound_eq_three : 1 + balancedTriMin 3 (5 - 3) = 3 := by
  decide

end AI4S.AS1585
