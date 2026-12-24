import Boundless.Problems.Curated.DoesEveryFiltrationOfFlagComplexesOnNVertic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# CS-F-CG-0117: the number of intervals in the barcode of a flag filtration

We prove Conjecture 1 of Beers and Botnan (arXiv:2502.21294) in the form of the curated statement:
for every filtration `G 0 ≤ ⋯ ≤ G m` of graphs on `n` vertices, the degree `k + 1` barcode of the
filtration of flag complexes has at most `β_{k+1}(X(T_{n,k+2}))` intervals.

## Proof

The argument is a Zykov symmetrisation for barcodes.  Write `b_p(K)` for the number of intervals of
a filtration `K` in homology degree `p - 1` (faces with `p` vertices; reduced homology).

1. **Vertex inequality** (`bars_le`).  For every vertex `v`,
   `b_{p+1}(K) ≤ b_{p+1}(K - v) + b_p(Lk v)`.
   The cycles of the link that bound in `K - v` form a submodule of the persistence module of the
   link, and a submodule has at most as many births (`sum_births_mono`).
2. **Twins** (`bars_eq`).  Equality holds if some `u ≠ v` can replace `v` in every face, because
   the filtration then retracts onto `K - v`.
3. **Symmetrisation** (`symmetrise`).  Let `u`, `v` be never adjacent.  Let `D_u` be the filtration
   in which `v` is replaced by a twin of `u`, and `D_v` the one in which `u` is replaced by a twin
   of `v`.  Steps 1 and 2 give `2 b(G) ≤ b(D_u) + b(D_v)`.
4. **Extremal argument** (`exists_colouring`).  Among the filtrations with the largest number of
   intervals choose one with the most pairs of twins.  Vertices that are not adjacent in the last
   graph are twins: otherwise `D_u` and `D_v` have the largest number of intervals as well, and one
   of them has more pairs of twins.  So the last graph is complete multipartite.  If it has more
   than `p` parts then its homology in degree `p - 1` vanishes, the last step has no births and can
   be removed.  Otherwise it has at most `p` parts and bounds the number of intervals.
5. **Complete multipartite graphs** (`finrank_J`, `prod_le_balanced`).  With parts of sizes
   `s_1, …, s_p` the Betti number is `∏ (s_i - 1)`, which is largest for balanced parts.

All chains live in the space `E n` of functions on the subsets of `Fin n`.  With the contraction
`con v` and the exterior multiplication `wed v` the boundary is `∑ v, con v`, and the relation
`bd (wed v c) + wed v (bd c) = c` gives cones and retractions.  The last section compares this model
with the definitions of the curated statement.
-/

namespace BR.CG0117

variable {n : ℕ}

/-- All chains on the full simplex with vertex set `Fin n`, in all degrees at once. -/
abbrev E (n : ℕ) : Type := Finset (Fin n) → ℚ

/-- The sign of the vertex `v` relative to the face `s`. -/
def sgn (v : Fin n) (s : Finset (Fin n)) : ℚ := (-1) ^ (s.filter (fun u => u < v)).card

lemma sgn_mul_self (v : Fin n) (s : Finset (Fin n)) : sgn v s * sgn v s = 1 := by
  unfold sgn
  rw [← mul_pow]
  norm_num

lemma sgn_insert {v w : Fin n} {s : Finset (Fin n)} (hv : v ∉ s) :
    sgn w (insert v s) = if v < w then - sgn w s else sgn w s := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hv]), pow_succ]
    ring
  · rfl

/-- The basic sign rule. -/
lemma sgn_swap {v w : Fin n} {s : Finset (Fin n)} (hvw : v ≠ w) (hv : v ∉ s) (hw : w ∉ s) :
    sgn v (insert w s) * sgn w (insert v s) = - (sgn v s * sgn w s) := by
  rw [sgn_insert hv, sgn_insert hw]
  rcases lt_or_gt_of_ne hvw with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
    ring
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
    ring

lemma sgn_swap' {v w : Fin n} {s : Finset (Fin n)} (hvw : v ≠ w) (hv : v ∉ s) (hw : w ∉ s) :
    sgn v s * sgn w (insert v s) = - (sgn w s * sgn v (insert w s)) := by
  rw [sgn_insert hv, sgn_insert hw]
  rcases lt_or_gt_of_ne hvw with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
    ring
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
    ring

/-- Contraction with the vertex `v`: the coefficient of `v` in a chain. -/
def con (v : Fin n) : E n →ₗ[ℚ] E n where
  toFun c τ := if v ∈ τ then 0 else sgn v τ * c (insert v τ)
  map_add' a b := by
    funext τ
    simp only [Pi.add_apply]
    split_ifs
    · simp
    · ring
  map_smul' r a := by
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · simp
    · ring

/-- Exterior multiplication with the vertex `v`. -/
def wed (v : Fin n) : E n →ₗ[ℚ] E n where
  toFun c σ := if v ∈ σ then sgn v (σ.erase v) * c (σ.erase v) else 0
  map_add' a b := by
    funext τ
    simp only [Pi.add_apply]
    split_ifs
    · ring
    · simp
  map_smul' r a := by
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · simp

lemma con_apply (v : Fin n) (c : E n) (τ : Finset (Fin n)) :
    con v c τ = if v ∈ τ then 0 else sgn v τ * c (insert v τ) := rfl

lemma wed_apply (v : Fin n) (c : E n) (σ : Finset (Fin n)) :
    wed v c σ = if v ∈ σ then sgn v (σ.erase v) * c (σ.erase v) else 0 := rfl

/-- The simplicial boundary, in all degrees at once. -/
def bd : E n →ₗ[ℚ] E n := ∑ v, con v

lemma bd_eq (c : E n) : bd c = ∑ v, con v c := by
  simp [bd]

lemma con_con (v w : Fin n) (c : E n) : con v (con w c) = - con w (con v c) := by
  funext τ
  simp only [con_apply, Pi.neg_apply, Finset.mem_insert]
  by_cases hvw : v = w
  · subst hvw
    simp
  · by_cases hv : v ∈ τ
    · simp [hv]
    · by_cases hw : w ∈ τ
      · simp [hw]
      · rw [ite_eq_right hv, ite_eq_right hw, ite_eq_right (by tauto), ite_eq_right (by tauto),
          Finset.insert_comm w v, ← mul_assoc, ← mul_assoc, sgn_swap' hvw hv hw]
        ring

lemma con_wed_self (v : Fin n) (c : E n) : con v (wed v c) + wed v (con v c) = c := by
  funext τ
  simp only [con_apply, wed_apply, Pi.add_apply]
  by_cases hv : v ∈ τ
  · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_right (Finset.notMem_erase v τ),
      Finset.insert_erase hv, ← mul_assoc, sgn_mul_self]
    ring
  · rw [ite_eq_right hv, ite_eq_right hv, ite_eq_left (Finset.mem_insert_self v τ),
      Finset.erase_insert hv, ← mul_assoc, sgn_mul_self]
    ring

lemma con_wed_ne {v w : Fin n} (hvw : v ≠ w) (c : E n) :
    con v (wed w c) + wed w (con v c) = 0 := by
  funext τ
  simp only [con_apply, wed_apply, Pi.add_apply, Pi.zero_apply]
  by_cases hv : v ∈ τ
  · simp [hv, hvw]
  · by_cases hw : w ∈ τ
    · have hv' : v ∉ τ.erase w := fun h => hv (Finset.mem_of_mem_erase h)
      rw [ite_eq_right hv, ite_eq_left hw, ite_eq_left (Finset.mem_insert_of_mem hw),
        ite_eq_right hv', Finset.erase_insert_of_ne hvw]
      have h := sgn_swap hvw hv' (Finset.notMem_erase w τ)
      rw [Finset.insert_erase hw] at h
      rw [← mul_assoc, ← mul_assoc, h]
      ring
    · have hw' : w ∉ insert v τ := by simp [hw, Ne.symm hvw]
      rw [ite_eq_right hw', ite_eq_right hw]
      simp

/-- `∂ ∘ ∂ = 0`. -/
lemma bd_bd (c : E n) : bd (bd c) = 0 := by
  have key : ∑ w : Fin n, ∑ v, con v (con w c) = - ∑ w : Fin n, ∑ v, con v (con w c) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => con_con v w c
  have h : bd (bd c) = - bd (bd c) := by
    simpa only [bd_eq, map_sum] using key
  have h2 : (2 : ℚ) • bd (bd c) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    simp
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The cone formula. -/
lemma bd_wed (w : Fin n) (c : E n) : bd (wed w c) + wed w (bd c) = c := by
  simp only [bd_eq, map_sum]
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single w]
  · exact con_wed_self w c
  · intro v _ hv
    exact con_wed_ne hv c
  · simp

lemma con_bd (v : Fin n) (c : E n) : con v (bd c) = - bd (con v c) := by
  simp only [bd_eq, map_sum]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun w _ => con_con _ _ _

/-! ### Chains, cycles and boundaries of a family of faces -/

/-- Chains of cardinality `p` supported on the family `K`. -/
def Ch (K : Set (Finset (Fin n))) (p : ℕ) : Submodule ℚ (E n) where
  carrier := {c | ∀ σ, c σ ≠ 0 → σ ∈ K ∧ σ.card = p}
  zero_mem' := fun σ h => absurd rfl h
  add_mem' := by
    intro a b ha hb σ h
    by_cases h1 : a σ = 0
    · by_cases h2 : b σ = 0
      · exact absurd (by simp [h1, h2]) h
      · exact hb σ h2
    · exact ha σ h1
  smul_mem' := by
    intro r a ha σ h
    exact ha σ fun h1 => h (by simp [h1])

lemma mem_Ch {K : Set (Finset (Fin n))} {p : ℕ} {c : E n} :
    c ∈ Ch K p ↔ ∀ σ, c σ ≠ 0 → σ ∈ K ∧ σ.card = p := Iff.rfl

/-- Cycles. -/
def Zy (K : Set (Finset (Fin n))) (p : ℕ) : Submodule ℚ (E n) := Ch K p ⊓ LinearMap.ker bd

/-- Boundaries. -/
def Bo (K : Set (Finset (Fin n))) (p : ℕ) : Submodule ℚ (E n) := (Ch K (p + 1)).map bd

lemma mem_Zy {K : Set (Finset (Fin n))} {p : ℕ} {c : E n} :
    c ∈ Zy K p ↔ c ∈ Ch K p ∧ bd c = 0 := by
  simp [Zy, LinearMap.mem_ker]

lemma mem_Bo {K : Set (Finset (Fin n))} {p : ℕ} {c : E n} :
    c ∈ Bo K p ↔ ∃ b ∈ Ch K (p + 1), bd b = c := by
  simp [Bo, Submodule.mem_map]

/-- Closure under passing to faces. -/
def Down (K : Set (Finset (Fin n))) : Prop := ∀ σ ∈ K, ∀ v, σ.erase v ∈ K

/-- The link of `v`. -/
def Lk (K : Set (Finset (Fin n))) (v : Fin n) : Set (Finset (Fin n)) :=
  {σ | v ∉ σ ∧ insert v σ ∈ K}

/-- The deletion of `v`. -/
def Del (K : Set (Finset (Fin n))) (v : Fin n) : Set (Finset (Fin n)) := {σ | v ∉ σ ∧ σ ∈ K}

lemma Del_subset (K : Set (Finset (Fin n))) (v : Fin n) : Del K v ⊆ K := fun _ h => h.2

lemma Ch_mono {K K' : Set (Finset (Fin n))} (h : K ⊆ K') (p : ℕ) : Ch K p ≤ Ch K' p :=
  fun _ hc σ hσ => ⟨h (hc σ hσ).1, (hc σ hσ).2⟩

lemma Zy_mono {K K' : Set (Finset (Fin n))} (h : K ⊆ K') (p : ℕ) : Zy K p ≤ Zy K' p :=
  inf_le_inf_right _ (Ch_mono h p)

lemma Bo_mono {K K' : Set (Finset (Fin n))} (h : K ⊆ K') (p : ℕ) : Bo K p ≤ Bo K' p :=
  Submodule.map_mono (Ch_mono h _)

lemma Ch_empty (p : ℕ) : Ch (∅ : Set (Finset (Fin n))) p = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  funext σ
  by_contra h
  exact (hc σ h).1

lemma Zy_empty (p : ℕ) : Zy (∅ : Set (Finset (Fin n))) p = ⊥ := by
  rw [Zy, Ch_empty, bot_inf_eq]

lemma con_mem {K : Set (Finset (Fin n))} {p : ℕ} {c : E n} (hc : c ∈ Ch K (p + 1)) (v : Fin n) :
    con v c ∈ Ch (Lk K v) p := by
  intro σ h
  rw [con_apply] at h
  by_cases hv : v ∈ σ
  · simp [hv] at h
  · rw [ite_eq_right hv] at h
    obtain ⟨h1, h2⟩ := hc _ (right_ne_zero_of_mul h)
    rw [Finset.card_insert_of_notMem hv] at h2
    exact ⟨⟨hv, h1⟩, by omega⟩

lemma wed_mem {K : Set (Finset (Fin n))} {p : ℕ} {c : E n} {v : Fin n}
    (hc : ∀ σ, c σ ≠ 0 → v ∉ σ → insert v σ ∈ K ∧ σ.card = p) : wed v c ∈ Ch K (p + 1) := by
  intro σ h
  rw [wed_apply] at h
  by_cases hv : v ∈ σ
  · rw [ite_eq_left hv] at h
    obtain ⟨h1, h2⟩ := hc _ (right_ne_zero_of_mul h) (Finset.notMem_erase v σ)
    rw [Finset.insert_erase hv] at h1
    rw [Finset.card_erase_of_mem hv] at h2
    have := Finset.card_pos.mpr ⟨v, hv⟩
    exact ⟨h1, by omega⟩
  · simp [hv] at h

lemma wed_mem_of_link {K : Set (Finset (Fin n))} {p : ℕ} {c : E n} {v : Fin n}
    (hc : c ∈ Ch (Lk K v) p) : wed v c ∈ Ch K (p + 1) :=
  wed_mem fun σ h _ => ⟨(hc σ h).1.2, (hc σ h).2⟩

lemma con_eq_zero_iff {v : Fin n} {c : E n} : con v c = 0 ↔ ∀ σ, v ∈ σ → c σ = 0 := by
  constructor
  · intro h σ hσ
    have := congrFun h (σ.erase v)
    rw [con_apply, ite_eq_right (Finset.notMem_erase v σ), Finset.insert_erase hσ] at this
    refine (mul_eq_zero.mp this).resolve_left fun h0 => ?_
    have h1 := sgn_mul_self v (σ.erase v)
    rw [h0] at h1
    norm_num at h1
  · intro h
    funext τ
    rw [con_apply]
    split_ifs
    · rfl
    · rw [h _ (Finset.mem_insert_self v τ)]
      simp

lemma con_link {K : Set (Finset (Fin n))} {p : ℕ} {c : E n} {v : Fin n}
    (hc : c ∈ Ch (Lk K v) p) : con v c = 0 :=
  con_eq_zero_iff.mpr fun σ hσ => by
    by_contra h
    exact (hc σ h).1.1 hσ

lemma con_wed_link {K : Set (Finset (Fin n))} {p : ℕ} {c : E n} {v : Fin n}
    (hc : c ∈ Ch (Lk K v) p) : con v (wed v c) = c := by
  have := con_wed_self v c
  rwa [con_link hc, map_zero, add_zero] at this

lemma bd_mem {K : Set (Finset (Fin n))} (hK : Down K) {p : ℕ} {c : E n}
    (hc : c ∈ Ch K (p + 1)) : bd c ∈ Ch K p := by
  rw [bd_eq]
  refine Submodule.sum_mem _ fun v _ σ h => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := con_mem hc v σ h
  have := hK _ h2 v
  rw [Finset.erase_insert h1] at this
  exact ⟨this, h3⟩

lemma Bo_le_Zy {K : Set (Finset (Fin n))} (hK : Down K) (p : ℕ) : Bo K p ≤ Zy K p := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := mem_Bo.mp hc
  exact mem_Zy.mpr ⟨bd_mem hK hb, bd_bd b⟩

lemma Ch_inf_ker {K : Set (Finset (Fin n))} (p : ℕ) (v : Fin n) :
    Ch K p ⊓ LinearMap.ker (con v) = Ch (Del K v) p := by
  ext c
  simp only [Submodule.mem_inf, LinearMap.mem_ker, con_eq_zero_iff, mem_Ch]
  constructor
  · rintro ⟨h1, h2⟩ σ h
    exact ⟨⟨fun hv => h (h2 σ hv), (h1 σ h).1⟩, (h1 σ h).2⟩
  · intro h
    exact ⟨fun σ hσ => ⟨(h σ hσ).1.2, (h σ hσ).2⟩, fun σ hv => by
      by_contra h0
      exact (h σ h0).1.1 hv⟩

lemma Zy_inf_ker {K : Set (Finset (Fin n))} (p : ℕ) (v : Fin n) :
    Zy K p ⊓ LinearMap.ker (con v) = Zy (Del K v) p := by
  rw [Zy, Zy, ← Ch_inf_ker, inf_right_comm]

/-! ### Births -/

open Module

/-- Number of births of `p`-cycles in the step `K₁ ⊆ K₂`. -/
noncomputable def br (p : ℕ) (K₁ K₂ : Set (Finset (Fin n))) : ℤ :=
  (finrank ℚ (Zy K₂ p) : ℤ) - finrank ℚ (Zy K₁ p ⊔ Bo K₂ p : Submodule ℚ (E n))

lemma finrank_map_add (f : E n →ₗ[ℚ] E n) (W : Submodule ℚ (E n)) :
    finrank ℚ (W.map f) + finrank ℚ (W ⊓ LinearMap.ker f : Submodule ℚ (E n)) =
      finrank ℚ W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  have h1 : LinearMap.range (f.domRestrict W) = W.map f := by
    ext x
    simp [Submodule.mem_map]
  have h2 : (LinearMap.ker (f.domRestrict W)).map W.subtype = W ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  rw [h1] at h
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h

/-- The part of the cycles of the link of `v` that extends over `v`. -/
def Ext (K : Set (Finset (Fin n))) (v : Fin n) (p : ℕ) : Submodule ℚ (E n) :=
  (Zy K (p + 1)).map (con v)

lemma Ext_le {K : Set (Finset (Fin n))} (v : Fin n) (p : ℕ) : Ext K v p ≤ Zy (Lk K v) p := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨h1, h2⟩ := mem_Zy.mp hc
  refine mem_Zy.mpr ⟨con_mem h1 v, ?_⟩
  have := con_bd v c
  rw [h2, map_zero] at this
  exact neg_eq_zero.mp this.symm

lemma map_con_Bo {K : Set (Finset (Fin n))} (v : Fin n) (p : ℕ) :
    (Bo K (p + 1)).map (con v) = Bo (Lk K v) p := by
  ext x
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine mem_Bo.mpr ⟨- con v c, Submodule.neg_mem _ (con_mem hc v), ?_⟩
    rw [map_neg, con_bd]
  · intro hx
    obtain ⟨c, hc, rfl⟩ := mem_Bo.mp hx
    refine ⟨bd (- wed v c), ⟨_, Submodule.neg_mem _ (wed_mem_of_link hc), rfl⟩, ?_⟩
    rw [con_bd, map_neg, map_neg, neg_neg, con_wed_link hc]

/-- One step of the vertex inequality. -/
lemma br_le (p : ℕ) {K₁ K₂ : Set (Finset (Fin n))} (v : Fin n) :
    br (p + 1) K₁ K₂ ≤ br (p + 1) (Del K₁ v) (Del K₂ v) +
      ((finrank ℚ (Ext K₂ v p) : ℤ) -
        finrank ℚ (Ext K₁ v p ⊔ Bo (Lk K₂ v) p : Submodule ℚ (E n))) := by
  have h1 := finrank_map_add (con v) (Zy K₂ (p + 1))
  have h2 := finrank_map_add (con v) (Zy K₁ (p + 1) ⊔ Bo K₂ (p + 1))
  rw [Zy_inf_ker] at h1
  rw [Submodule.map_sup, map_con_Bo] at h2
  have h3 : (Zy (Del K₁ v) (p + 1) ⊔ Bo (Del K₂ v) (p + 1) : Submodule ℚ (E n)) ≤
      (Zy K₁ (p + 1) ⊔ Bo K₂ (p + 1)) ⊓ LinearMap.ker (con v) := by
    refine le_inf (sup_le_sup (Zy_mono (Del_subset _ _) _) (Bo_mono (Del_subset _ _) _)) ?_
    refine sup_le ?_ ?_
    · rw [← Zy_inf_ker]
      exact inf_le_right
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_Bo.mp hx
      rw [← Ch_inf_ker] at hc
      have : con v c = 0 := hc.2
      rw [LinearMap.mem_ker, con_bd, this, map_zero, neg_zero]
  have h4 := Submodule.finrank_mono h3
  unfold br Ext
  omega

/-- Number of intervals in degree `p - 1` of the filtration `∅ = K 0 ⊆ K 1 ⊆ ⋯ ⊆ K m`. -/
noncomputable def bars (p : ℕ) (K : ℕ → Set (Finset (Fin n))) (m : ℕ) : ℤ :=
  ∑ t ∈ Finset.range m, br p (K t) (K (t + 1))

/-- Births of a submodule are at most the births of the module. -/
lemma sum_births_mono (I Z B : ℕ → Submodule ℚ (E n)) (hIZ : ∀ t, I t ≤ Z t) (hZ : Z 0 = ⊥)
    (m : ℕ) :
    (∑ t ∈ Finset.range m, ((finrank ℚ (I (t + 1)) : ℤ) -
        finrank ℚ (I t ⊔ B (t + 1) : Submodule ℚ (E n)))) + (finrank ℚ (Z m) - finrank ℚ (I m)) ≤
      ∑ t ∈ Finset.range m, ((finrank ℚ (Z (t + 1)) : ℤ) -
        finrank ℚ (Z t ⊔ B (t + 1) : Submodule ℚ (E n))) := by
  induction m with
  | zero =>
    have h0 : I 0 = ⊥ := le_bot_iff.mp (hZ ▸ hIZ 0)
    rw [h0, hZ]
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (I m) (B (m + 1))
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Z m) (B (m + 1))
    have h3 : finrank ℚ (I m ⊓ B (m + 1) : Submodule ℚ (E n)) ≤
        finrank ℚ (Z m ⊓ B (m + 1) : Submodule ℚ (E n)) :=
      Submodule.finrank_mono (inf_le_inf_right _ (hIZ m))
    omega

/-- The vertex inequality for the number of intervals. -/
theorem bars_le (p : ℕ) (K : ℕ → Set (Finset (Fin n))) (h0 : K 0 = ∅) (v : Fin n) (m : ℕ) :
    bars (p + 1) K m ≤
      bars (p + 1) (fun t => Del (K t) v) m + bars p (fun t => Lk (K t) v) m := by
  have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range m) =>
    br_le p (K₁ := K t) (K₂ := K (t + 1)) v
  rw [Finset.sum_add_distrib] at h1
  have hL : Zy (Lk (K 0) v) p = ⊥ := by
    have : Lk (K 0) v = ∅ := by
      ext σ
      simp [Lk, h0]
    rw [this, Zy_empty]
  have h2 := sum_births_mono (fun t => Ext (K t) v p) (fun t => Zy (Lk (K t) v) p)
    (fun t => Bo (Lk (K t) v) p) (fun t => Ext_le v p) hL m
  have h3 : finrank ℚ (Ext (K m) v p) ≤ finrank ℚ (Zy (Lk (K m) v) p) :=
    Submodule.finrank_mono (Ext_le v p)
  unfold bars
  unfold br at h1 ⊢
  linarith

/-! ### Twins -/

/-- Every face of the link of `v` that avoids `u` belongs to the link of `u`. -/
def Dom (K : Set (Finset (Fin n))) (u v : Fin n) : Prop :=
  ∀ σ, u ∉ σ → v ∉ σ → insert v σ ∈ K → insert u σ ∈ K

lemma wed_dom {K : Set (Finset (Fin n))} {u v : Fin n} (huv : u ≠ v) (h : Dom K u v) {p : ℕ}
    {c : E n} (hc : c ∈ Ch (Lk K v) p) : wed u c ∈ Ch (Del K v) (p + 1) := by
  refine wed_mem fun σ hσ hu => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc σ hσ
  exact ⟨⟨by simp [h1, huv.symm], h σ hu h1 h2⟩, h3⟩

/-- The chain map that replaces `v` by `u`. -/
def rt (u v : Fin n) (c : E n) : E n := c - wed v (con v c) + wed u (con v c)

lemma rt_of_ker {u v : Fin n} {c : E n} (h : con v c = 0) : rt u v c = c := by
  simp [rt, h]

lemma bd_rt (u v : Fin n) (c : E n) : bd (rt u v c) = rt u v (bd c) := by
  have h1 := bd_wed v (con v c)
  have h2 := bd_wed u (con v c)
  unfold rt
  rw [map_add, map_sub, con_bd, map_neg, map_neg]
  rw [← eq_sub_iff_add_eq] at h1 h2
  rw [h1, h2]
  abel

lemma rt_mem {K : Set (Finset (Fin n))} {u v : Fin n} (huv : u ≠ v) (h : Dom K u v) {p : ℕ}
    {c : E n} (hc : c ∈ Ch K (p + 1)) : rt u v c ∈ Ch (Del K v) (p + 1) := by
  refine Submodule.add_mem _ ?_ (wed_dom huv h (con_mem hc v))
  rw [← Ch_inf_ker]
  refine ⟨Submodule.sub_mem _ hc (wed_mem_of_link (con_mem hc v)), LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub, con_wed_link (con_mem hc v), sub_self]

lemma Ext_eq {K : Set (Finset (Fin n))} {u v : Fin n} (huv : u ≠ v) (h : Dom K u v) (p : ℕ) :
    Ext K v p = Zy (Lk K v) p := by
  refine le_antisymm (Ext_le v p) fun b hb => ?_
  obtain ⟨h1, h2⟩ := mem_Zy.mp hb
  refine ⟨wed v b - wed u b, mem_Zy.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Submodule.sub_mem _ (wed_mem_of_link h1) (Ch_mono (Del_subset _ _) _ (wed_dom huv h h1))
  · have h3 := bd_wed v b
    have h4 := bd_wed u b
    rw [h2, map_zero, add_zero] at h3 h4
    rw [map_sub, h3, h4, sub_self]
  · have h3 := con_wed_ne huv.symm b
    rw [con_link h1, map_zero, add_zero] at h3
    rw [map_sub, con_wed_link h1, h3, sub_zero]

/-- One step of the additivity for a dominated vertex. -/
lemma br_eq (p : ℕ) {K₁ K₂ : Set (Finset (Fin n))} {u v : Fin n} (huv : u ≠ v)
    (d₁ : Dom K₁ u v) (d₂ : Dom K₂ u v) :
    br (p + 1) K₁ K₂ = br (p + 1) (Del K₁ v) (Del K₂ v) + br p (Lk K₁ v) (Lk K₂ v) := by
  have h1 := finrank_map_add (con v) (Zy K₂ (p + 1))
  have h2 := finrank_map_add (con v) (Zy K₁ (p + 1) ⊔ Bo K₂ (p + 1))
  rw [Zy_inf_ker] at h1
  rw [Submodule.map_sup, map_con_Bo] at h2
  have e1 : (Zy K₁ (p + 1)).map (con v) = Zy (Lk K₁ v) p := Ext_eq huv d₁ p
  have e2 : (Zy K₂ (p + 1)).map (con v) = Zy (Lk K₂ v) p := Ext_eq huv d₂ p
  rw [e2] at h1
  rw [e1] at h2
  have h3 : (Zy K₁ (p + 1) ⊔ Bo K₂ (p + 1)) ⊓ LinearMap.ker (con v) ≤
      (Zy (Del K₁ v) (p + 1) ⊔ Bo (Del K₂ v) (p + 1) : Submodule ℚ (E n)) := by
    rintro w ⟨hw, hk⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, hc, rfl⟩ := mem_Bo.mp hy
    obtain ⟨hx1, hx2⟩ := mem_Zy.mp hx
    have e : x + bd c = rt u v x + bd (rt u v c) := by
      rw [bd_rt, ← rt_of_ker (u := u) (LinearMap.mem_ker.mp hk)]
      simp only [rt, map_add]
      abel
    rw [e]
    refine Submodule.add_mem_sup (mem_Zy.mpr ⟨rt_mem huv d₁ hx1, ?_⟩)
      (mem_Bo.mpr ⟨_, rt_mem huv d₂ hc, rfl⟩)
    rw [bd_rt, hx2]
    simp [rt]
  have h4 := Submodule.finrank_mono h3
  have h5 : (Zy (Del K₁ v) (p + 1) ⊔ Bo (Del K₂ v) (p + 1) : Submodule ℚ (E n)) ≤
      (Zy K₁ (p + 1) ⊔ Bo K₂ (p + 1)) ⊓ LinearMap.ker (con v) := by
    refine le_inf (sup_le_sup (Zy_mono (Del_subset _ _) _) (Bo_mono (Del_subset _ _) _)) ?_
    refine sup_le ?_ ?_
    · rw [← Zy_inf_ker]
      exact inf_le_right
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_Bo.mp hx
      rw [← Ch_inf_ker] at hc
      have : con v c = 0 := hc.2
      rw [LinearMap.mem_ker, con_bd, this, map_zero, neg_zero]
  have h6 := Submodule.finrank_mono h5
  unfold br
  omega

/-- Additivity of the number of intervals for a dominated vertex. -/
theorem bars_eq (p : ℕ) (K : ℕ → Set (Finset (Fin n))) {u v : Fin n} (huv : u ≠ v) (m : ℕ)
    (h : ∀ t ≤ m, Dom (K t) u v) :
    bars (p + 1) K m =
      bars (p + 1) (fun t => Del (K t) v) m + bars p (fun t => Lk (K t) v) m := by
  unfold bars
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  exact br_eq p huv (h t (by omega)) (h (t + 1) (by omega))

lemma bars_congr (p : ℕ) {K K' : ℕ → Set (Finset (Fin n))} (m : ℕ) (h : ∀ t ≤ m, K t = K' t) :
    bars p K m = bars p K' m := by
  unfold bars
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  rw [h t (by omega), h (t + 1) (by omega)]

/-! ### Clique complexes and symmetrisation -/

/-- The clique complex of a graph. -/
def cl (G : SimpleGraph (Fin n)) : Set (Finset (Fin n)) :=
  {σ | ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → G.Adj u v}

lemma down_cl (G : SimpleGraph (Fin n)) : Down (cl G) := fun _ h _ a ha b hb hab =>
  h a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab

/-- The filtration by clique complexes, starting from the void complex. -/
def fl (G : ℕ → SimpleGraph (Fin n)) : ℕ → Set (Finset (Fin n))
  | 0 => ∅
  | t + 1 => cl (G t)

/-- Replace `v` by a twin of `u`. -/
def dup (u v : Fin n) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G.comap fun x => if x = v then u else x

lemma dup_adj (u v : Fin n) (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (dup u v G).Adj x y ↔ G.Adj (if x = v then u else x) (if y = v then u else y) := Iff.rfl

lemma dup_adj_ne {u v : Fin n} {G : SimpleGraph (Fin n)} {x y : Fin n} (hx : x ≠ v)
    (hy : y ≠ v) : (dup u v G).Adj x y ↔ G.Adj x y := by
  rw [dup_adj, ite_eq_right hx, ite_eq_right hy]

lemma dup_adj_left {u v : Fin n} {G : SimpleGraph (Fin n)} {y : Fin n} (hy : y ≠ v) :
    (dup u v G).Adj v y ↔ G.Adj u y := by
  rw [dup_adj, ite_eq_left rfl, ite_eq_right hy]

lemma insert_mem_cl {G : SimpleGraph (Fin n)} {v : Fin n} {σ : Finset (Fin n)} (hv : v ∉ σ) :
    insert v σ ∈ cl G ↔ σ ∈ cl G ∧ ∀ x ∈ σ, G.Adj v x := by
  constructor
  · intro h
    exact ⟨fun a ha b hb hab =>
        h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab,
      fun x hx => h v (Finset.mem_insert_self v σ) x (Finset.mem_insert_of_mem hx)
        fun he => hv (he ▸ hx)⟩
  · rintro ⟨h1, h2⟩ a ha b hb hab
    rcases Finset.mem_insert.mp ha with ha' | ha' <;>
      rcases Finset.mem_insert.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · exact ha' ▸ h2 b hb'
    · exact hb' ▸ (h2 a ha').symm
    · exact h1 a ha' b hb' hab

lemma mem_cl_dup {u v : Fin n} {G : SimpleGraph (Fin n)} {σ : Finset (Fin n)} (hv : v ∉ σ) :
    σ ∈ cl (dup u v G) ↔ σ ∈ cl G := by
  have hne : ∀ x ∈ σ, x ≠ v := fun x hx he => hv (he ▸ hx)
  constructor
  · intro h a ha b hb hab
    exact (dup_adj_ne (hne a ha) (hne b hb)).mp (h a ha b hb hab)
  · intro h a ha b hb hab
    exact (dup_adj_ne (hne a ha) (hne b hb)).mpr (h a ha b hb hab)

lemma Del_dup (u v : Fin n) (G : SimpleGraph (Fin n)) :
    Del (cl (dup u v G)) v = Del (cl G) v := by
  ext σ
  exact and_congr_right fun hv => mem_cl_dup hv

lemma Lk_dup {u v : Fin n} {G : SimpleGraph (Fin n)} (h : ¬ G.Adj u v) :
    Lk (cl (dup u v G)) v = Lk (cl G) u := by
  ext σ
  constructor
  · rintro ⟨h1, h2⟩
    rw [insert_mem_cl h1, mem_cl_dup h1] at h2
    have h3 : ∀ x ∈ σ, G.Adj u x := fun x hx =>
      (dup_adj_left fun he : x = v => h1 (he ▸ hx)).mp (h2.2 x hx)
    have h4 : u ∉ σ := fun hu => (h3 u hu).ne rfl
    exact ⟨h4, (insert_mem_cl h4).mpr ⟨h2.1, h3⟩⟩
  · rintro ⟨h1, h2⟩
    rw [insert_mem_cl h1] at h2
    have h4 : v ∉ σ := fun hv => h (h2.2 v hv)
    refine ⟨h4, (insert_mem_cl h4).mpr ⟨(mem_cl_dup h4).mpr h2.1, fun x hx => ?_⟩⟩
    exact (dup_adj_left fun he : x = v => h4 (he ▸ hx)).mpr (h2.2 x hx)

lemma Dom_dup {u v : Fin n} (huv : u ≠ v) (G : SimpleGraph (Fin n)) :
    Dom (cl (dup u v G)) u v := by
  intro σ hu hv h
  rw [insert_mem_cl hv] at h
  refine (insert_mem_cl hu).mpr ⟨h.1, fun x hx => ?_⟩
  have hxv : x ≠ v := fun he => hv (he ▸ hx)
  rw [dup_adj_ne huv hxv]
  exact (dup_adj_left hxv).mp (h.2 x hx)

/-- The number of intervals after replacing `v` by a twin of `u`. -/
lemma bars_dup (p : ℕ) (G : ℕ → SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v) (m : ℕ)
    (h : ∀ t < m, ¬ (G t).Adj u v) :
    bars (p + 1) (fl fun t => dup u v (G t)) m =
      bars (p + 1) (fun t => Del (fl G t) v) m + bars p (fun t => Lk (fl G t) u) m := by
  rw [bars_eq p _ huv m]
  · congr 1
    · refine bars_congr _ _ fun t _ => ?_
      cases t with
      | zero => rfl
      | succ t => exact Del_dup u v (G t)
    · refine bars_congr _ _ fun t ht => ?_
      cases t with
      | zero =>
        ext σ
        simp [Lk, fl]
      | succ t => exact Lk_dup (h t (by omega))
  · intro t _
    cases t with
    | zero => exact fun _ _ _ h => absurd h (Set.notMem_empty _)
    | succ t => exact Dom_dup huv (G t)

/-- Symmetrisation for two vertices `u`, `v` that are never adjacent: the number of intervals is at
most the average of the numbers after turning `v` into a twin of `u` and after turning `u` into a
twin of `v`. -/
theorem symmetrise (p : ℕ) (G : ℕ → SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v) (m : ℕ)
    (h : ∀ t < m, ¬ (G t).Adj u v) :
    2 * bars (p + 1) (fl G) m ≤ bars (p + 1) (fl fun t => dup u v (G t)) m +
      bars (p + 1) (fl fun t => dup v u (G t)) m := by
  have h1 := bars_le p (fl G) rfl v m
  have h2 := bars_le p (fl G) rfl u m
  have h3 := bars_dup p G huv m h
  have h4 := bars_dup p G huv.symm m fun t ht ha => h t ht ha.symm
  linarith

/-! ### Complete multipartite complexes -/

section Rainbow

variable {ι : Type*}

/-- Faces of `W` on which the colouring `c` is injective. -/
def J (W : Finset (Fin n)) (c : Fin n → ι) : Set (Finset (Fin n)) :=
  {σ | σ ⊆ W ∧ ∀ a ∈ σ, ∀ b ∈ σ, c a = c b → a = b}

lemma down_J (W : Finset (Fin n)) (c : Fin n → ι) : Down (J W c) := fun _ h _ =>
  ⟨(Finset.erase_subset _ _).trans h.1, fun a ha b hb =>
    h.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩

lemma insert_mem_J {W σ : Finset (Fin n)} {c : Fin n → ι} {v : Fin n} (hv : v ∉ σ) :
    insert v σ ∈ J W c ↔ σ ∈ J W c ∧ v ∈ W ∧ ∀ x ∈ σ, c x ≠ c v := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(Finset.subset_insert _ _).trans h1, fun a ha b hb =>
      h2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩,
      h1 (Finset.mem_insert_self _ _), fun x hx hc => hv ?_⟩
    rw [← h2 x (Finset.mem_insert_of_mem hx) v (Finset.mem_insert_self _ _) hc]
    exact hx
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨Finset.insert_subset h3 h1, fun a ha b hb hab => ?_⟩
    rcases Finset.mem_insert.mp ha with ha' | ha' <;>
      rcases Finset.mem_insert.mp hb with hb' | hb'
    · exact ha'.trans hb'.symm
    · exact absurd (hab.symm.trans (by rw [ha'])) (h4 b hb')
    · exact absurd (hab.trans (by rw [hb'])) (h4 a ha')
    · exact h2 a ha' b hb' hab

lemma Del_J (W : Finset (Fin n)) (c : Fin n → ι) (v : Fin n) :
    Del (J W c) v = J (W.erase v) c := by
  ext σ
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun he => h1 (he ▸ hx), h2 hx⟩, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨fun hv => Finset.notMem_erase v W (h2 hv), h2.trans (Finset.erase_subset _ _), h3⟩

lemma Lk_J [DecidableEq ι] {W : Finset (Fin n)} (c : Fin n → ι) {v : Fin n} (hv : v ∈ W) :
    Lk (J W c) v = J (W.filter fun x => c x ≠ c v) c := by
  ext σ
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, -, h4⟩ := (insert_mem_J h1).mp h2
    exact ⟨fun x hx => Finset.mem_filter.mpr ⟨h3.1 hx, h4 x hx⟩, h3.2⟩
  · rintro ⟨h1, h2⟩
    have h3 : v ∉ σ := fun h => (Finset.mem_filter.mp (h1 h)).2 rfl
    exact ⟨h3, (insert_mem_J h3).mpr ⟨⟨h1.trans (Finset.filter_subset _ _), h2⟩, hv,
      fun x hx => (Finset.mem_filter.mp (h1 hx)).2⟩⟩

lemma Dom_J {W : Finset (Fin n)} {c : Fin n → ι} {u v : Fin n} (hu : u ∈ W) (h : c u = c v) :
    Dom (J W c) u v := by
  intro σ h1 h2 h3
  obtain ⟨h4, -, h5⟩ := (insert_mem_J h2).mp h3
  exact (insert_mem_J h1).mpr ⟨h4, hu, fun x hx => h ▸ h5 x hx⟩

lemma cone_le {K : Set (Finset (Fin n))} {p : ℕ} {v : Fin n}
    (h : ∀ σ ∈ K, σ.card = p → v ∉ σ → insert v σ ∈ K) : Zy K p ≤ Bo K p := by
  intro z hz
  obtain ⟨h1, h2⟩ := mem_Zy.mp hz
  refine mem_Bo.mpr ⟨wed v z, wed_mem fun σ hσ hv =>
    ⟨h σ (h1 σ hσ).1 (h1 σ hσ).2 hv, (h1 σ hσ).2⟩, ?_⟩
  have := bd_wed v z
  rwa [h2, map_zero, add_zero] at this

lemma br_void (p : ℕ) (K : Set (Finset (Fin n))) :
    br p ∅ K = (finrank ℚ (Zy K p) : ℤ) - finrank ℚ (Bo K p) := by
  unfold br
  rw [Zy_empty, bot_sup_eq]

lemma Del_void (v : Fin n) : Del (∅ : Set (Finset (Fin n))) v = ∅ := by
  ext σ
  simp [Del]

lemma Lk_void (v : Fin n) : Lk (∅ : Set (Finset (Fin n))) v = ∅ := by
  ext σ
  simp [Lk]

lemma Dom_void (u v : Fin n) : Dom (∅ : Set (Finset (Fin n))) u v := fun _ _ _ h =>
  absurd h (Set.notMem_empty _)

lemma br_J [DecidableEq ι] (q : ℕ) {W : Finset (Fin n)} (c : Fin n → ι) {u v : Fin n}
    (huv : u ≠ v) (hu : u ∈ W) (hv : v ∈ W) (h : c u = c v) :
    br (q + 1) ∅ (J W c) = br (q + 1) ∅ (J (W.erase v) c) +
      br q ∅ (J (W.filter fun x => c x ≠ c v) c) := by
  rw [br_eq q huv (Dom_void u v) (Dom_J hu h), Del_void, Lk_void, Del_J, Lk_J c hv]

/-- The complete multipartite complex with at least `p + 1` parts has no homology in
degree `p - 1`. -/
lemma J_acyclic [DecidableEq ι] (c : Fin n → ι) : ∀ (N : ℕ) (W : Finset (Fin n)) (p : ℕ),
    W.card = N → p + 1 ≤ (W.image c).card → Zy (J W c) p ≤ Bo (J W c) p := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro W p hN hp
    obtain ⟨v, hv⟩ : W.Nonempty := by
      rw [← Finset.image_nonempty (f := c), ← Finset.card_pos]
      omega
    cases p with
    | zero =>
      refine cone_le (v := v) fun σ _ h _ => ?_
      rw [Finset.card_eq_zero.mp h]
      exact (insert_mem_J (Finset.notMem_empty v)).mpr ⟨⟨by simp, by simp⟩, hv, by simp⟩
    | succ q =>
      by_cases huniq : ∀ w ∈ W, c w = c v → w = v
      · refine cone_le (v := v) fun σ h1 _ h2 => ?_
        exact (insert_mem_J h2).mpr ⟨h1, hv, fun x hx hc => h2 (huniq x (h1.1 hx) hc ▸ hx)⟩
      · push Not at huniq
        obtain ⟨u, hu, hc, huv⟩ := huniq
        have h1 := br_J q c huv hu hv hc
        have c1 : (W.erase v).card < N := by
          rw [← hN]
          exact Finset.card_erase_lt_of_mem hv
        have c2 : (W.filter fun x => c x ≠ c v).card < N := by
          rw [← hN]
          exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, hv, by simp⟩)
        have i1 : (W.erase v).image c = W.image c := by
          refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) ?_
          intro i hi
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
          by_cases hxv : x = v
          · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩, by rw [hc, hxv]⟩
          · exact Finset.mem_image_of_mem c (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        have i2 : (W.filter fun x => c x ≠ c v).image c = (W.image c).erase (c v) := by
          ext i
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
            exact ⟨h2, x, h1, rfl⟩
          · rintro ⟨h2, x, h1, rfl⟩
            exact ⟨x, ⟨h1, h2⟩, rfl⟩
        have r1 := Submodule.finrank_mono (ih _ c1 (W.erase v) (q + 1) rfl (by rw [i1]; exact hp))
        have r2 := Submodule.finrank_mono (ih _ c2 (W.filter fun x => c x ≠ c v) q rfl (by
          rw [i2, Finset.card_erase_of_mem (Finset.mem_image_of_mem c hv)]
          omega))
        rw [br_void, br_void, br_void] at h1
        have h2 : Bo (J W c) (q + 1) = Zy (J W c) (q + 1) :=
          Submodule.eq_of_le_of_finrank_le (Bo_le_Zy (down_J W c) _) (by omega)
        exact h2.ge

lemma Ch_J_eq_bot {W : Finset (Fin n)} {c : Fin n → ι} {I : Finset ι} (h : ∀ x ∈ W, c x ∈ I)
    {p : ℕ} (hp : I.card < p) : Ch (J W c) p = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  funext σ
  by_contra h0
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha σ h0
  have := Finset.card_le_card_of_injOn c (fun x hx => h x (h1 hx)) (fun a ha b hb => h2 a ha b hb)
  omega

lemma Bo_J_eq_bot {W : Finset (Fin n)} {c : Fin n → ι} {I : Finset ι} (h : ∀ x ∈ W, c x ∈ I) :
    Bo (J W c) I.card = ⊥ := by
  rw [Bo, Ch_J_eq_bot h (Nat.lt_succ_self _), Submodule.map_bot]

lemma finrank_Zy_empty_face : finrank ℚ (Zy ({∅} : Set (Finset (Fin n))) 0) = 1 := by
  have h : Zy ({∅} : Set (Finset (Fin n))) 0 = Submodule.span ℚ {Pi.single ∅ 1} := by
    ext c
    rw [Submodule.mem_span_singleton, mem_Zy]
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨c ∅, ?_⟩
      funext σ
      by_cases hσ : σ = ∅
      · subst hσ
        simp
      · have : c σ = 0 := by
          by_contra h0
          exact hσ (h1 σ h0).1
        simp [Pi.single_eq_of_ne hσ, this]
    · rintro ⟨r, rfl⟩
      refine ⟨fun σ h => ?_, ?_⟩
      · by_cases hσ : σ = ∅
        · subst hσ
          exact ⟨rfl, rfl⟩
        · simp [Pi.single_eq_of_ne hσ] at h
      · rw [map_smul, bd_eq, Finset.sum_eq_zero, smul_zero]
        intro v _
        funext τ
        rw [con_apply, Pi.single_eq_of_ne (Finset.insert_ne_empty v τ)]
        simp
  rw [h, finrank_span_singleton]
  intro h0
  have := congrFun h0 ∅
  simp at this

/-- The Betti number of a complete multipartite complex in the top degree. -/
lemma finrank_J [DecidableEq ι] (c : Fin n → ι) : ∀ (N : ℕ) (W : Finset (Fin n)) (I : Finset ι),
    W.card = N → (∀ x ∈ W, c x ∈ I) →
      finrank ℚ (Zy (J W c) I.card) = ∏ i ∈ I, ((W.filter fun x => c x = i).card - 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro W I hN hI
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · have hW : W = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simpa using hI x hx
      subst hW
      have : J (∅ : Finset (Fin n)) c = {∅} := by
        ext σ
        constructor
        · rintro ⟨h, -⟩
          exact Finset.subset_empty.mp h
        · rintro rfl
          exact ⟨by simp, by simp⟩
      rw [this, Finset.card_empty, finrank_Zy_empty_face, Finset.prod_empty]
    · by_cases hsmall : ∃ i ∈ I, (W.filter fun x => c x = i).card ≤ 1
      · obtain ⟨i, hi, hc⟩ := hsmall
        rw [Finset.prod_eq_zero hi (by omega)]
        have hbot : Zy (J W c) I.card = ⊥ := by
          -- every face with `|I|` vertices meets the part `i`
          have hmeet : ∀ σ ∈ J W c, σ.card = I.card → ∃ x ∈ σ, c x = i := by
            intro σ h1 h2
            have h3 : σ.image c = I := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro j hj
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
                exact hI x (h1.1 hx)
              · rw [Finset.card_image_of_injOn fun a ha b hb => h1.2 a ha b hb, h2]
            rw [← h3] at hi
            obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hi
            exact ⟨x, hx, hxi⟩
          rcases (W.filter fun x => c x = i).eq_empty_or_nonempty with he | ⟨v, hv⟩
          · rw [eq_bot_iff]
            intro z hz
            rw [Submodule.mem_bot]
            funext σ
            by_contra h0
            obtain ⟨h1, h2⟩ := (mem_Zy.mp hz).1 σ h0
            obtain ⟨x, hx, hxi⟩ := hmeet σ h1 h2
            have : x ∈ W.filter fun x => c x = i := Finset.mem_filter.mpr ⟨h1.1 hx, hxi⟩
            rw [he] at this
            simp at this
          · rw [eq_bot_iff, ← Bo_J_eq_bot hI]
            refine cone_le (v := v) fun σ h1 h2 h3 => ?_
            obtain ⟨x, hx, hxi⟩ := hmeet σ h1 h2
            have hx' : x ∈ W.filter fun x => c x = i := Finset.mem_filter.mpr ⟨h1.1 hx, hxi⟩
            have : x = v := Finset.card_le_one.mp hc x hx' v hv
            exact absurd (this ▸ hx) h3
        rw [hbot, finrank_bot]
      · push Not at hsmall
        obtain ⟨v, hv, u, hu, hvu⟩ := Finset.one_lt_card.mp (hsmall i hi)
        obtain ⟨hvW, hvi⟩ := Finset.mem_filter.mp hv
        obtain ⟨huW, hui⟩ := Finset.mem_filter.mp hu
        have hcard : I.card = (I.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
        have h1 := br_J (I.erase i).card c (Ne.symm hvu) huW hvW (hui.trans hvi.symm)
        rw [← hcard, br_void, br_void, br_void, Bo_J_eq_bot hI,
          Bo_J_eq_bot (I := I) (fun x hx => hI x (Finset.mem_of_mem_erase hx)),
          Bo_J_eq_bot (I := I.erase i) (fun x hx => by
            obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_erase.mpr ⟨hvi ▸ h3, hI x h2⟩)] at h1
        have c1 : (W.erase v).card < N := by
          rw [← hN]
          exact Finset.card_erase_lt_of_mem hvW
        have c2 : (W.filter fun x => c x ≠ c v).card < N := by
          rw [← hN]
          exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, hvW, by simp⟩)
        have e1 := ih _ c1 (W.erase v) I rfl (fun x hx => hI x (Finset.mem_of_mem_erase hx))
        have e2 := ih _ c2 (W.filter fun x => c x ≠ c v) (I.erase i) rfl (fun x hx => by
          obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨hvi ▸ h3, hI x h2⟩)
        have p1 : ∏ j ∈ I, (((W.erase v).filter fun x => c x = j).card - 1) =
            ((W.filter fun x => c x = i).card - 2) *
              ∏ j ∈ I.erase i, ((W.filter fun x => c x = j).card - 1) := by
          rw [← Finset.mul_prod_erase I _ hi]
          congr 1
          · rw [Finset.filter_erase, Finset.card_erase_of_mem hv]
            omega
          · refine Finset.prod_congr rfl fun j hj => ?_
            rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
            intro h
            exact (Finset.mem_erase.mp hj).1 ((Finset.mem_filter.mp h).2.symm.trans hvi)
        have p2 : ∏ j ∈ I.erase i,
            (((W.filter fun x => c x ≠ c v).filter fun x => c x = j).card - 1) =
              ∏ j ∈ I.erase i, ((W.filter fun x => c x = j).card - 1) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          congr 2
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, fun h3 => (Finset.mem_erase.mp hj).1 (h2.symm.trans (h3.trans hvi))⟩, h2⟩
        rw [p1] at e1
        rw [p2] at e2
        rw [← Finset.mul_prod_erase I _ hi]
        have h2 := hsmall i hi
        obtain ⟨s, hs⟩ : ∃ s, (W.filter fun x => c x = i).card = s + 2 :=
          ⟨_, (Nat.sub_add_cancel h2).symm⟩
        rw [hs] at e1 ⊢
        simp only [finrank_bot, Nat.cast_zero, sub_zero, Nat.add_sub_cancel] at h1 e1
        rw [e1, e2] at h1
        have h3 : s + 2 - 1 = s + 1 := rfl
        rw [h3, add_mul, one_mul]
        exact_mod_cast h1

end Rainbow

/-! ### The extremal argument -/

lemma br_le_sub (p : ℕ) (K₁ K₂ : Set (Finset (Fin n))) :
    br p K₁ K₂ ≤ finrank ℚ (Zy K₂ p) - finrank ℚ (Zy K₁ p) := by
  have : finrank ℚ (Zy K₁ p) ≤ finrank ℚ (Zy K₁ p ⊔ Bo K₂ p : Submodule ℚ (E n)) :=
    Submodule.finrank_mono le_sup_left
  unfold br
  omega

lemma bars_le_finrank (p : ℕ) (K : ℕ → Set (Finset (Fin n))) (m : ℕ) :
    bars p K m ≤ finrank ℚ (Zy (K m) p) := by
  induction m with
  | zero => simp [bars]
  | succ m ih =>
    have h1 := br_le_sub p (K m) (K (m + 1))
    have h2 : bars p K (m + 1) = bars p K m + br p (K m) (K (m + 1)) := Finset.sum_range_succ _ _
    omega

lemma bars_le_dim (p : ℕ) (K : ℕ → Set (Finset (Fin n))) (m : ℕ) :
    bars p K m ≤ finrank ℚ (E n) := by
  have h1 := bars_le_finrank p K m
  have h2 := Submodule.finrank_le (Zy (K m) p)
  omega

/-- `x` and `y` have the same neighbours at all times `t ≤ m`. -/
def Tws (G : ℕ → SimpleGraph (Fin n)) (m : ℕ) (x y : Fin n) : Prop :=
  ∀ t ≤ m, ∀ w, (G t).Adj x w ↔ (G t).Adj y w

lemma Tws.refl (G : ℕ → SimpleGraph (Fin n)) (m : ℕ) (x : Fin n) : Tws G m x x :=
  fun _ _ _ => Iff.rfl

lemma Tws.symm {G : ℕ → SimpleGraph (Fin n)} {m : ℕ} {x y : Fin n} (h : Tws G m x y) :
    Tws G m y x := fun t ht w => (h t ht w).symm

lemma Tws.trans {G : ℕ → SimpleGraph (Fin n)} {m : ℕ} {x y z : Fin n} (h : Tws G m x y)
    (h' : Tws G m y z) : Tws G m x z := fun t ht w => (h t ht w).trans (h' t ht w)

open scoped Classical in
/-- Indicator of the twin relation. -/
noncomputable def ind (G : ℕ → SimpleGraph (Fin n)) (m : ℕ) (x y : Fin n) : ℕ :=
  if Tws G m x y then 1 else 0

lemma ind_comm (G : ℕ → SimpleGraph (Fin n)) (m : ℕ) (x y : Fin n) :
    ind G m x y = ind G m y x := by
  unfold ind
  by_cases h : Tws G m x y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

lemma ind_self (G : ℕ → SimpleGraph (Fin n)) (m : ℕ) (x : Fin n) : ind G m x x = 1 :=
  ite_eq_left (Tws.refl G m x)

/-- Number of ordered pairs of twins. -/
noncomputable def pot (G : ℕ → SimpleGraph (Fin n)) (m : ℕ) : ℕ := ∑ x, ∑ y, ind G m x y

lemma pot_le (G : ℕ → SimpleGraph (Fin n)) (m : ℕ) : pot G m ≤ n * n := by
  calc pot G m ≤ ∑ _x : Fin n, ∑ _y : Fin n, 1 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        unfold ind
        split_ifs <;> simp
    _ = n * n := by simp

lemma sum_split (f : Fin n → Fin n → ℕ) (y : Fin n) :
    ∑ a, ∑ b, f a b = (∑ a ∈ Finset.univ.erase y, ∑ b ∈ Finset.univ.erase y, f a b) +
      (∑ a ∈ Finset.univ.erase y, f a y) + (∑ b ∈ Finset.univ.erase y, f y b) + f y y := by
  have h (g : Fin n → ℕ) : ∑ b, g b = (∑ b ∈ Finset.univ.erase y, g b) + g y :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ y)).symm
  rw [h fun a => ∑ b, f a b, h (f y)]
  rw [Finset.sum_congr rfl fun a _ => h (f a), Finset.sum_add_distrib]
  ring

/-- Moving a vertex to a twin class that is at least as large increases the potential. -/
lemma pot_lt (G : ℕ → SimpleGraph (Fin n)) (m : ℕ) {x y : Fin n}
    (h : ¬ Tws G m x y) (hle : ∑ b, ind G m y b ≤ ∑ b, ind G m x b) :
    pot G m < pot (fun t => dup x y (G t)) m := by
  have h0 : ∑ a, ∑ b, ind G m (if a = y then x else a) (if b = y then x else b) ≤
      pot (fun t => dup x y (G t)) m := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    unfold ind
    by_cases h1 : Tws G m (if a = y then x else a) (if b = y then x else b)
    · have h2 : Tws (fun t => dup x y (G t)) m a b := fun t ht w => h1 t ht _
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      exact Nat.zero_le _
  refine lt_of_lt_of_le ?_ h0
  unfold pot
  rw [sum_split _ y,
    sum_split (fun a b => ind G m (if a = y then x else a) (if b = y then x else b)) y]
  have e (g : Fin n → ℕ) : ∑ b, g b = (∑ b ∈ Finset.univ.erase y, g b) + g y :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ y)).symm
  have hne : ∀ a ∈ Finset.univ.erase y, (if a = y then x else a) = a := fun a ha =>
    ite_eq_right (Finset.mem_erase.mp ha).1
  have s1 : ∑ a ∈ Finset.univ.erase y, ∑ b ∈ Finset.univ.erase y,
      ind G m (if a = y then x else a) (if b = y then x else b) =
      ∑ a ∈ Finset.univ.erase y, ∑ b ∈ Finset.univ.erase y, ind G m a b :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [hne a ha, hne b hb]
  have s2 : ∑ a ∈ Finset.univ.erase y, ind G m (if a = y then x else a) (if y = y then x else y) =
      ∑ a ∈ Finset.univ.erase y, ind G m x a :=
    Finset.sum_congr rfl fun a ha => by rw [hne a ha, ite_eq_left rfl, ind_comm]
  have s3 : ∑ b ∈ Finset.univ.erase y, ind G m (if y = y then x else y) (if b = y then x else b) =
      ∑ a ∈ Finset.univ.erase y, ind G m x a :=
    Finset.sum_congr rfl fun a ha => by rw [hne a ha, ite_eq_left rfl]
  have s4 : ∑ a ∈ Finset.univ.erase y, ind G m a y = ∑ a ∈ Finset.univ.erase y, ind G m y a :=
    Finset.sum_congr rfl fun a _ => ind_comm G m a y
  rw [e, e (ind G m x), ind_self] at hle
  have hx0 : ind G m x y = 0 := ite_eq_right h
  rw [s1, s2, s3, s4, ind_self, ite_eq_left rfl, ind_self]
  omega

/-- Every flag filtration has at most as many intervals as some complete `(q + 1)`-partite graph. -/
theorem exists_colouring (q : ℕ) : ∀ (m : ℕ) (G : ℕ → SimpleGraph (Fin n)), Monotone G →
    ∃ c : Fin n → Fin (q + 1),
      bars (q + 1) (fl G) m ≤ finrank ℚ (Zy (J Finset.univ c) (q + 1)) := by
  intro m
  induction m with
  | zero => exact fun G _ => ⟨fun _ => 0, by simp [bars]⟩
  | succ m ihm =>
    -- induction on the deficit in the number of intervals and in the potential
    suffices H : ∀ (N : ℕ) (G : ℕ → SimpleGraph (Fin n)), Monotone G →
        ((finrank ℚ (E n) : ℤ) - bars (q + 1) (fl G) (m + 1)).toNat * (n * n + 1) +
          (n * n - pot G m) = N →
        ∃ c : Fin n → Fin (q + 1),
          bars (q + 1) (fl G) (m + 1) ≤ finrank ℚ (Zy (J Finset.univ c) (q + 1)) from
      fun G hG => H _ G hG rfl
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
      intro G hG hN
      by_cases hall : ∀ x y, x ≠ y → ¬ (G m).Adj x y → Tws G m x y
      · -- the last graph is complete multipartite, its parts are the twin classes
        have hrel : ∀ x y, x ≠ y → ((G m).Adj x y ↔ ¬ Tws G m x y) := fun x y hxy =>
          ⟨fun h1 h2 => ((h2 m le_rfl y).mp h1).ne rfl, fun h1 => by
            by_contra h2
            exact h1 (hall x y hxy h2)⟩
        have hstep : bars (q + 1) (fl G) (m + 1) =
            bars (q + 1) (fl G) m + br (q + 1) (fl G m) (cl (G m)) := Finset.sum_range_succ _ _
        rcases le_or_gt (br (q + 1) (fl G m) (cl (G m))) 0 with hlast | hlast
        · -- no births in the last step
          obtain ⟨c, hc⟩ := ihm G hG
          exact ⟨c, by omega⟩
        · classical
          let s : Setoid (Fin n) := ⟨Tws G m, ⟨Tws.refl G m, Tws.symm, Tws.trans⟩⟩
          let c₀ : Fin n → Quotient s := Quotient.mk s
          have hc₀ : ∀ x y, c₀ x = c₀ y ↔ Tws G m x y := fun x y =>
            ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
          have hJ {ι : Type} (c : Fin n → ι) (hc : ∀ x y, c x = c y ↔ Tws G m x y) :
              cl (G m) = J Finset.univ c := by
            ext σ
            constructor
            · intro h
              refine ⟨Finset.subset_univ _, fun a ha b hb hab => ?_⟩
              by_contra hne
              exact (hrel a b hne).mp (h a ha b hb hne) ((hc a b).mp hab)
            · rintro ⟨-, h⟩ a ha b hb hne
              exact (hrel a b hne).mpr fun h' => hne (h a ha b hb ((hc a b).mpr h'))
          have hfew : (Finset.univ.image c₀).card ≤ q + 1 := by
            by_contra hmany
            have h1 := J_acyclic c₀ _ Finset.univ (q + 1) rfl (by omega)
            rw [← hJ c₀ hc₀] at h1
            have h2 : finrank ℚ (Zy (cl (G m)) (q + 1)) ≤
                finrank ℚ (Zy (fl G m) (q + 1) ⊔ Bo (cl (G m)) (q + 1) : Submodule ℚ (E n)) :=
              Submodule.finrank_mono (h1.trans le_sup_right)
            unfold br at hlast
            omega
          have himg : Finset.univ.image c₀ = Finset.univ :=
            Finset.image_univ_of_surjective Quotient.mk_surjective
          rw [himg, Finset.card_univ] at hfew
          obtain ⟨e⟩ : Nonempty (Quotient s ↪ Fin (q + 1)) :=
            Function.Embedding.nonempty_of_card_le (by simpa using hfew)
          have hc : ∀ x y, e (c₀ x) = e (c₀ y) ↔ Tws G m x y := fun x y =>
            e.injective.eq_iff.trans (hc₀ x y)
          refine ⟨fun x => e (c₀ x), ?_⟩
          rw [← hJ (fun x => e (c₀ x)) hc]
          exact bars_le_finrank (q + 1) (fl G) (m + 1)
      · push Not at hall
        obtain ⟨x₀, y₀, hxy₀, hadj₀, htw₀⟩ := hall
        -- let `y` be the vertex with the smaller twin class
        obtain ⟨x, y, hxy, hadj, htw, hle⟩ : ∃ x y, x ≠ y ∧ ¬ (G m).Adj x y ∧ ¬ Tws G m x y ∧
            ∑ b, ind G m y b ≤ ∑ b, ind G m x b := by
          rcases le_total (∑ b, ind G m y₀ b) (∑ b, ind G m x₀ b) with h | h
          · exact ⟨x₀, y₀, hxy₀, hadj₀, htw₀, h⟩
          · exact ⟨y₀, x₀, hxy₀.symm, fun h' => hadj₀ h'.symm, fun h' => htw₀ h'.symm, h⟩
        have hnever : ∀ t < m + 1, ¬ (G t).Adj x y := fun t ht h => hadj (hG (by omega) h)
        have hsym := symmetrise q G hxy (m + 1) hnever
        have hmono (u v : Fin n) : Monotone fun t => dup u v (G t) := fun s t hst a b hab =>
          hG hst hab
        have hd1 := bars_le_dim (q + 1) (fl fun t => dup x y (G t)) (m + 1)
        have hd2 := bars_le_dim (q + 1) (fl fun t => dup y x (G t)) (m + 1)
        -- a filtration with more intervals is handled by induction
        have gain (G' : ℕ → SimpleGraph (Fin n)) (hG' : Monotone G')
            (hd : bars (q + 1) (fl G') (m + 1) ≤ finrank ℚ (E n))
            (hlt : bars (q + 1) (fl G) (m + 1) < bars (q + 1) (fl G') (m + 1)) :
            ∃ c : Fin n → Fin (q + 1),
              bars (q + 1) (fl G) (m + 1) ≤ finrank ℚ (Zy (J Finset.univ c) (q + 1)) := by
          have hdec : ((finrank ℚ (E n) : ℤ) - bars (q + 1) (fl G') (m + 1)).toNat * (n * n + 1) +
              (n * n - pot G' m) < N := by
            rw [← hN]
            obtain ⟨a, ha⟩ : ∃ a, ((finrank ℚ (E n) : ℤ) - bars (q + 1) (fl G) (m + 1)).toNat =
                ((finrank ℚ (E n) : ℤ) - bars (q + 1) (fl G') (m + 1)).toNat + 1 + a :=
              ⟨((finrank ℚ (E n) : ℤ) - bars (q + 1) (fl G) (m + 1)).toNat -
                ((finrank ℚ (E n) : ℤ) - bars (q + 1) (fl G') (m + 1)).toNat - 1, by omega⟩
            rw [ha, add_mul, add_mul, one_mul]
            have := Nat.sub_le (n * n) (pot G' m)
            omega
          obtain ⟨c, hc⟩ := ihN _ hdec G' hG' rfl
          exact ⟨c, hlt.le.trans hc⟩
        rcases lt_or_ge (bars (q + 1) (fl G) (m + 1))
          (bars (q + 1) (fl fun t => dup x y (G t)) (m + 1)) with h1 | h1
        · exact gain _ (hmono x y) hd1 h1
        rcases lt_or_ge (bars (q + 1) (fl G) (m + 1))
          (bars (q + 1) (fl fun t => dup y x (G t)) (m + 1)) with h2 | h2
        · exact gain _ (hmono y x) hd2 h2
        have heq : bars (q + 1) (fl fun t => dup x y (G t)) (m + 1) =
            bars (q + 1) (fl G) (m + 1) := by linarith
        have hdec : ((finrank ℚ (E n) : ℤ) -
            bars (q + 1) (fl fun t => dup x y (G t)) (m + 1)).toNat * (n * n + 1) +
              (n * n - pot (fun t => dup x y (G t)) m) < N := by
          rw [← hN, heq]
          have h3 := pot_lt G m htw hle
          have h4 := pot_le (fun t => dup x y (G t)) m
          omega
        obtain ⟨c, hc⟩ := ihN _ hdec _ (hmono x y) rfl
        exact ⟨c, heq ▸ hc⟩

/-! ### Balanced products -/

lemma bern_up (b d : ℕ) : (b + d) * b ^ d ≤ b * (b + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc (b + (d + 1)) * b ^ (d + 1) = ((b + (d + 1)) * b) * b ^ d := by ring
      _ ≤ ((b + 1) * (b + d)) * b ^ d := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (b + 1) * ((b + d) * b ^ d) := by ring
      _ ≤ (b + 1) * (b * (b + 1) ^ d) := Nat.mul_le_mul_left _ ih
      _ = b * (b + 1) ^ (d + 1) := by ring

lemma bern_down (b d : ℕ) : ∀ e, e + d = b → e * (b + 1) ^ d ≤ b ^ (d + 1) := by
  induction d with
  | zero => intro e he; simp [← he]
  | succ d ih =>
    intro e he
    have h1 := ih (e + 1) (by omega)
    calc e * (b + 1) ^ (d + 1) = (e * (b + 1)) * (b + 1) ^ d := by ring
      _ ≤ ((e + 1) * b) * (b + 1) ^ d := Nat.mul_le_mul_right _ (by nlinarith)
      _ = b * ((e + 1) * (b + 1) ^ d) := by ring
      _ ≤ b * b ^ (d + 1) := Nat.mul_le_mul_left _ h1
      _ = b ^ (d + 1 + 1) := by ring

/-- The map `s ↦ s - 1` lies below the exponential through its values at `b + 1` and `b + 2`. -/
lemma exp_bound (b s : ℕ) :
    (s - 1) * ((b + 1) ^ (b + 1) * b ^ s) ≤ b * ((b + 1) ^ s * b ^ (b + 1)) := by
  rcases le_total (b + 1) s with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := bern_up b d
    calc (b + 1 + d - 1) * ((b + 1) ^ (b + 1) * b ^ (b + 1 + d))
        = ((b + d) * b ^ d) * ((b + 1) ^ (b + 1) * b ^ (b + 1)) := by
          rw [show b + 1 + d - 1 = b + d by omega]
          ring
      _ ≤ (b * (b + 1) ^ d) * ((b + 1) ^ (b + 1) * b ^ (b + 1)) := Nat.mul_le_mul_right _ h1
      _ = b * ((b + 1) ^ (b + 1 + d) * b ^ (b + 1)) := by ring
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      have h1 := bern_down b d (s - 1) (by omega)
      calc (s - 1) * ((b + 1) ^ (b + 1) * b ^ s)
          = ((s - 1) * (b + 1) ^ d) * ((b + 1) ^ s * b ^ s) := by
            rw [hd, pow_add]
            ring
        _ ≤ b ^ (d + 1) * ((b + 1) ^ s * b ^ s) := Nat.mul_le_mul_right _ h1
        _ = b * ((b + 1) ^ s * b ^ (b + 1)) := by
            rw [hd, pow_add b s d]
            ring

lemma exp_eq (b s : ℕ) (hs : s = b + 1 ∨ s = b + 1 + 1) :
    (s - 1) * ((b + 1) ^ (b + 1) * b ^ s) = b * ((b + 1) ^ s * b ^ (b + 1)) := by
  rcases hs with rfl | rfl
  · simp only [Nat.add_sub_cancel]
  · simp only [Nat.add_sub_cancel]
    ring

/-- Among all tuples with a given sum, balanced tuples maximise `∏ (s i - 1)`. -/
lemma prod_le_balanced {p : ℕ} (s t : Fin p → ℕ) (hst : ∑ i, s i = ∑ i, t i) (a : ℕ)
    (ht : ∀ i, t i = a ∨ t i = a + 1) : ∏ i, (s i - 1) ≤ ∏ i, (t i - 1) := by
  by_cases hs : ∃ i, s i ≤ 1
  · obtain ⟨i, hi⟩ := hs
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by omega)]
    exact Nat.zero_le _
  · push Not at hs
    -- the balanced value is at least two
    obtain ⟨b, hb, htb⟩ : ∃ b, 1 ≤ b ∧ ∀ i, t i = b + 1 ∨ t i = b + 1 + 1 := by
      rcases Nat.lt_or_ge a 2 with ha | ha
      · refine ⟨1, le_rfl, fun i => Or.inl ?_⟩
        have h1 : ∀ i ∈ Finset.univ, t i ≤ s i := fun i _ => by
          have := hs i
          rcases ht i with h | h <;> omega
        have h2 := (Finset.sum_eq_sum_iff_of_le h1).mp hst.symm i (Finset.mem_univ i)
        have := hs i
        rcases ht i with h | h <;> omega
      · exact ⟨a - 1, by omega, fun i => by
          have := ht i
          omega⟩
    have h1 : ∏ i, ((s i - 1) * ((b + 1) ^ (b + 1) * b ^ s i)) ≤
        ∏ i, (b * ((b + 1) ^ s i * b ^ (b + 1))) :=
      Finset.prod_le_prod fun i _ => exp_bound b (s i)
    have h2 : ∏ i, ((t i - 1) * ((b + 1) ^ (b + 1) * b ^ t i)) =
        ∏ i, (b * ((b + 1) ^ t i * b ^ (b + 1))) :=
      Finset.prod_congr rfl fun i _ => exp_eq b (t i) (htb i)
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h1 h2
    rw [hst, ← h2] at h1
    refine Nat.le_of_mul_le_mul_right h1 ?_
    have : 0 < b := hb
    positivity

/-- The residue classes modulo `p` in `{0, …, n - 1}` are balanced. -/
lemma card_residue (n p : ℕ) (hp : 0 < p) (i : ℕ) (hi : i < p) :
    (Finset.univ.filter fun x : Fin n => x.val % p = i).card = n / p ∨
      (Finset.univ.filter fun x : Fin n => x.val % p = i).card = n / p + 1 := by
  have h := Nat.count_modEq_card n hp i
  have h2 : (Finset.univ.filter fun x : Fin n => x.val % p = i).card =
      Nat.count (fun x => x ≡ i [MOD p]) n := by
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
      exact ⟨x.isLt, by rw [Nat.ModEq, hx, Nat.mod_eq_of_lt hi]⟩
    · intro x _ y _ h
      exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hx.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hi] at this
  rw [h2, h]
  split_ifs <;> simp

/-! ### Comparison with the curated definitions -/

section Bridge

open Boundless.Problems.Curated.TuranBarcodeFlagComplex

open scoped Classical in
/-- Extension of a chain by zero. -/
noncomputable def ext (G : SimpleGraph (Fin n)) (k : ℕ) : Chains G k →ₗ[ℚ] E n where
  toFun c σ := if h : IsClique G σ ∧ σ.card = k + 1 then c ⟨σ, h⟩ else 0
  map_add' a b := by
    funext σ
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r a := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma ext_of {G : SimpleGraph (Fin n)} {k : ℕ} (c : Chains G k) (σ : FlagSimplex G k) :
    ext G k c σ.1 = c σ := dite_eq_left σ.2

lemma ext_of_not {G : SimpleGraph (Fin n)} {k : ℕ} (c : Chains G k) {σ : Finset (Fin n)}
    (h : ¬ (IsClique G σ ∧ σ.card = k + 1)) : ext G k c σ = 0 := dite_eq_right h

lemma ext_injective (G : SimpleGraph (Fin n)) (k : ℕ) : Function.Injective (ext G k) := by
  intro a b h
  funext σ
  have := congrFun h σ.1
  rwa [ext_of, ext_of] at this

lemma ext_mem {G : SimpleGraph (Fin n)} {k : ℕ} (c : Chains G k) :
    ext G k c ∈ Ch (cl G) (k + 1) := by
  intro σ h
  by_contra h'
  exact h (ext_of_not c h')

lemma exists_ext {G : SimpleGraph (Fin n)} {k : ℕ} {z : E n} (hz : z ∈ Ch (cl G) (k + 1)) :
    ∃ c : Chains G k, ext G k c = z := by
  refine ⟨fun σ => z σ.1, ?_⟩
  funext σ
  by_cases h : IsClique G σ ∧ σ.card = k + 1
  · exact ext_of _ ⟨σ, h⟩
  · rw [ext_of_not _ h]
    by_contra h0
    exact h (hz σ (Ne.symm h0))

lemma bd_ext (G : SimpleGraph (Fin n)) (k : ℕ) (c : Chains G (k + 1)) :
    bd (ext G (k + 1) c) = ext G k (boundary G k c) := by
  classical
  funext τ
  rw [bd_eq, Finset.sum_apply]
  by_cases h : IsClique G τ ∧ τ.card = k + 1
  · have h0 : ∀ v ∉ τ, ∀ σ : FlagSimplex G (k + 1), τ ⊆ σ.1 → v ∈ σ.1 → insert v τ = σ.1 := by
      intro v hv σ h1 h2
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset h2 h1) ?_
      rw [Finset.card_insert_of_notMem hv, h.2, σ.2.2]
    have h1 : ∀ σ : FlagSimplex G (k + 1),
        (if τ ⊆ σ.1 then ∑ v ∈ σ.1 \ τ, ((-1 : ℚ) ^ vertexRank v σ.1) * c σ else 0) =
          ∑ v, if τ ⊆ σ.1 ∧ v ∈ σ.1 \ τ then ((-1 : ℚ) ^ vertexRank v σ.1) * c σ else 0 := by
      intro σ
      by_cases hτ : τ ⊆ σ.1
      · rw [ite_eq_left hτ, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp [hτ]
      · rw [ite_eq_right hτ, Finset.sum_eq_zero]
        exact fun v _ => ite_eq_right fun h' => hτ h'.1
    have h2 : ext G k (boundary G k c) τ = ∑ σ : FlagSimplex G (k + 1),
        if τ ⊆ σ.1 then ∑ v ∈ σ.1 \ τ, ((-1 : ℚ) ^ vertexRank v σ.1) * c σ else 0 :=
      ext_of _ ⟨τ, h⟩
    rw [h2, Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [con_apply]
    by_cases hv : v ∈ τ
    · rw [ite_eq_left hv, Finset.sum_eq_zero]
      exact fun σ _ => ite_eq_right fun h' => (Finset.mem_sdiff.mp h'.2).2 hv
    · rw [ite_eq_right hv]
      by_cases h3 : IsClique G (insert v τ) ∧ (insert v τ).card = k + 1 + 1
      · rw [ext_of c ⟨insert v τ, h3⟩, Finset.sum_eq_single ⟨insert v τ, h3⟩]
        · rw [ite_eq_left ⟨Finset.subset_insert v τ,
            Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v τ, hv⟩⟩]
          unfold sgn vertexRank
          rw [Finset.filter_insert, ite_eq_right (lt_irrefl v)]
        · intro σ _ hσ
          refine ite_eq_right fun h' => hσ (Subtype.ext ?_)
          exact (h0 v hv σ h'.1 (Finset.mem_sdiff.mp h'.2).1).symm
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · rw [ext_of_not c h3, mul_zero, Finset.sum_eq_zero]
        intro σ _
        refine ite_eq_right fun h' => h3 ?_
        rw [h0 v hv σ h'.1 (Finset.mem_sdiff.mp h'.2).1]
        exact σ.2
  · rw [ext_of_not _ h]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [con_apply]
    by_cases hv : v ∈ τ
    · exact ite_eq_left hv
    · rw [ite_eq_right hv, ext_of_not c, mul_zero]
      intro h'
      refine h ⟨fun a ha b hb => h'.1 a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb), ?_⟩
      have := h'.2
      rw [Finset.card_insert_of_notMem hv] at this
      omega

lemma ext_inclusion {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) (k : ℕ) (c : Chains G₁ k) :
    ext G₂ k (inclusion h k c) = ext G₁ k c := by
  funext σ
  by_cases h1 : IsClique G₁ σ ∧ σ.card = k + 1
  · have h2 : IsClique G₂ σ ∧ σ.card = k + 1 :=
      ⟨fun u hu v hv huv => h (h1.1 u hu v hv huv), h1.2⟩
    rw [ext_of _ ⟨σ, h1⟩, ext_of _ ⟨σ, h2⟩]
    exact dite_eq_left h1.1
  · rw [ext_of_not c h1]
    by_cases h2 : IsClique G₂ σ ∧ σ.card = k + 1
    · rw [ext_of _ ⟨σ, h2⟩]
      exact dite_eq_right fun h3 => h1 ⟨h3, h2.2⟩
    · exact ext_of_not _ h2

lemma map_ker (G : SimpleGraph (Fin n)) (k : ℕ) :
    (LinearMap.ker (boundary G k)).map (ext G (k + 1)) = Zy (cl G) (k + 2) := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc' : boundary G k c = 0 := hc
    exact mem_Zy.mpr ⟨ext_mem c, by rw [bd_ext, hc', map_zero]⟩
  · intro hz
    obtain ⟨h1, h2⟩ := mem_Zy.mp hz
    obtain ⟨c, rfl⟩ := exists_ext h1
    refine ⟨c, ?_, rfl⟩
    rw [bd_ext] at h2
    exact ext_injective G k (h2.trans (map_zero _).symm)

lemma map_range (G : SimpleGraph (Fin n)) (k : ℕ) :
    (LinearMap.range (boundary G k)).map (ext G k) = Bo (cl G) (k + 1) := by
  ext z
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact mem_Bo.mpr ⟨_, ext_mem c, bd_ext G k c⟩
  · intro hz
    obtain ⟨b, hb, rfl⟩ := mem_Bo.mp hz
    obtain ⟨c, rfl⟩ := exists_ext hb
    exact ⟨_, ⟨c, rfl⟩, (bd_ext G k c).symm⟩

lemma finrank_map_ext (G : SimpleGraph (Fin n)) (k : ℕ) (W : Submodule ℚ (Chains G k)) :
    finrank ℚ (W.map (ext G k)) = finrank ℚ W :=
  (Submodule.equivMapOfInjective _ (ext_injective G k) W).finrank_eq.symm

lemma betti_eq (G : SimpleGraph (Fin n)) (k : ℕ) :
    betti G k = finrank ℚ (Zy (cl G) (k + 2)) - finrank ℚ (Bo (cl G) (k + 2)) := by
  unfold betti
  rw [← map_ker, ← map_range, finrank_map_ext, finrank_map_ext]

lemma map_inclusion {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) (k : ℕ) :
    ((LinearMap.ker (boundary G₁ k)).map (inclusion h (k + 1))).map (ext G₂ (k + 1)) =
      Zy (cl G₁) (k + 2) := by
  rw [← map_ker]
  ext z
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, (ext_inclusion h (k + 1) c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, ext_inclusion h (k + 1) c⟩

lemma persistentBetti_eq {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) (k : ℕ) :
    persistentBetti h k =
      finrank ℚ (Zy (cl G₁) (k + 2) ⊔ Bo (cl G₂) (k + 2) : Submodule ℚ (E n)) -
        finrank ℚ (Bo (cl G₂) (k + 2)) := by
  unfold persistentBetti
  rw [← map_range, finrank_map_ext, ← map_inclusion h, ← Submodule.map_sup, finrank_map_ext]

lemma cl_mono {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) : cl G₁ ⊆ cl G₂ :=
  fun _ hσ u hu v hv huv => h (hσ u hu v hv huv)

/-- The barcode count of the curated statement is at most `bars`. -/
lemma barcodeCount_le {m : ℕ} (G : Fin (m + 1) → SimpleGraph (Fin n))
    (hG : ∀ i : Fin m, G i.castSucc ≤ G i.succ) (k : ℕ) :
    (barcodeCount G hG k : ℤ) ≤
      bars (k + 2) (fl fun t => G ⟨min t m, by omega⟩) (m + 1) := by
  unfold barcodeCount bars
  rw [Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum, add_comm]
  refine add_le_add ?_ ?_
  · rw [← Fin.sum_univ_eq_sum_range
      (fun t => br (k + 2) (fl (fun t => G ⟨min t m, by omega⟩) (t + 1))
        (fl (fun t => G ⟨min t m, by omega⟩) (t + 1 + 1))) m]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 : fl (fun t => G ⟨min t m, by omega⟩) (i.val + 1) = cl (G i.castSucc) := by
      have : (⟨min i.val m, by omega⟩ : Fin (m + 1)) = i.castSucc := by
        ext
        simp [i.isLt.le]
      show cl (G ⟨min i.val m, by omega⟩) = _
      rw [this]
    have e2 : fl (fun t => G ⟨min t m, by omega⟩) (i.val + 1 + 1) = cl (G i.succ) := by
      have : (⟨min (i.val + 1) m, by omega⟩ : Fin (m + 1)) = i.succ := by
        ext
        simp
      show cl (G ⟨min (i.val + 1) m, by omega⟩) = _
      rw [this]
    rw [e1, e2, betti_eq, persistentBetti_eq]
    unfold br
    have h1 : (Zy (cl (G i.castSucc)) (k + 2) ⊔ Bo (cl (G i.succ)) (k + 2) : Submodule ℚ (E n)) ≤
        Zy (cl (G i.succ)) (k + 2) :=
      sup_le (Zy_mono (cl_mono (hG i)) _) (Bo_le_Zy (down_cl _) _)
    have h2 := Submodule.finrank_mono h1
    have h3 : finrank ℚ (Bo (cl (G i.succ)) (k + 2)) ≤ finrank ℚ
        (Zy (cl (G i.castSucc)) (k + 2) ⊔ Bo (cl (G i.succ)) (k + 2) : Submodule ℚ (E n)) :=
      Submodule.finrank_mono le_sup_right
    omega
  · have e1 : fl (fun t => G ⟨min t m, by omega⟩) (0 + 1) = cl (G 0) := by
      have : (⟨min 0 m, by omega⟩ : Fin (m + 1)) = 0 := by
        ext
        simp
      show cl (G ⟨min 0 m, by omega⟩) = _
      rw [this]
    rw [e1]
    show (betti (G 0) k : ℤ) ≤ br (k + 2) ∅ (cl (G 0))
    rw [betti_eq, br_void]
    have := Submodule.finrank_mono (Bo_le_Zy (down_cl (G 0)) (k + 2))
    omega

/-- The colouring of the Turán graph. -/
def turanColour (n k : ℕ) (x : Fin n) : Fin (k + 2) := ⟨x.val % (k + 2), Nat.mod_lt _ (by omega)⟩

lemma cl_turan (n k : ℕ) :
    cl (turanGraph n (k + 2)) = J Finset.univ (turanColour n k) := by
  ext σ
  constructor
  · intro h
    refine ⟨Finset.subset_univ _, fun a ha b hb hab => ?_⟩
    by_contra hne
    exact h a ha b hb hne (Fin.ext_iff.mp hab)
  · rintro ⟨-, h⟩ a ha b hb hne hab
    exact hne (h a ha b hb (Fin.ext hab))

lemma betti_turan (n k : ℕ) : betti (turanGraph n (k + 2)) k =
    ∏ i : Fin (k + 2), ((Finset.univ.filter fun x => turanColour n k x = i).card - 1) := by
  have h1 := finrank_J (turanColour n k) _ Finset.univ Finset.univ rfl
    (fun _ _ => Finset.mem_univ _)
  have h2 := Bo_J_eq_bot (W := Finset.univ) (c := turanColour n k) (I := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  rw [betti_eq, cl_turan, h1, h2, finrank_bot, Nat.sub_zero]

/-- Beers-Botnan Conjecture 1 in homology degrees at least one. -/
theorem goal : Goal := by
  intro n k m _ G hG
  have h1 := barcodeCount_le G hG k
  have hmono : Monotone fun t => G ⟨min t m, by omega⟩ := by
    refine monotone_nat_of_le_succ fun t => ?_
    rcases Nat.lt_or_ge t m with ht | ht
    · have e1 : (⟨min t m, by omega⟩ : Fin (m + 1)) = (⟨t, ht⟩ : Fin m).castSucc := by
        ext
        simp [ht.le]
      have e2 : (⟨min (t + 1) m, by omega⟩ : Fin (m + 1)) = (⟨t, ht⟩ : Fin m).succ := by
        ext
        simp
        omega
      show G ⟨min t m, by omega⟩ ≤ G ⟨min (t + 1) m, by omega⟩
      rw [e1, e2]
      exact hG ⟨t, ht⟩
    · have e : (⟨min t m, by omega⟩ : Fin (m + 1)) = ⟨min (t + 1) m, by omega⟩ := by
        ext
        simp
        omega
      show G ⟨min t m, by omega⟩ ≤ G ⟨min (t + 1) m, by omega⟩
      rw [e]
  obtain ⟨c, hc⟩ := exists_colouring (k + 1) (m + 1) _ hmono
  have h2 := finrank_J c _ Finset.univ Finset.univ rfl (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [h2] at hc
  rw [betti_turan]
  have h3 : ∏ i, ((Finset.univ.filter fun x => c x = i).card - 1) ≤
      ∏ i : Fin (k + 2), ((Finset.univ.filter fun x => turanColour n k x = i).card - 1) := by
    refine prod_le_balanced _ _ ?_ (n / (k + 2)) fun i => ?_
    · rw [← Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _,
        ← Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _]
    · have := card_residue n (k + 2) (by omega) i.val i.isLt
      simpa [turanColour, Fin.ext_iff] using this
  have h4 : (barcodeCount G hG k : ℤ) ≤
      ((∏ i, ((Finset.univ.filter fun x => c x = i).card - 1) : ℕ) : ℤ) := h1.trans hc
  exact (by exact_mod_cast h4 : barcodeCount G hG k ≤ _).trans h3

end Bridge

end BR.CG0117

/-- The barcode of a flag filtration on `n` vertices has at most as many intervals in each positive
degree as the Turán graph has independent cycles. -/
theorem BR.solution : Boundless.Problems.Curated.TuranBarcodeFlagComplex.Goal :=
  BR.CG0117.goal
