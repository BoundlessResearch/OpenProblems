import Boundless.Problems.Curated.CapSetBelowEllenbergGijswijt
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Ellenberg--Gijswijt bound for cap sets in `F_3^n` (track `upper`)

Proof outline (Tao's slice-rank form of the Croot--Lev--Pach / Ellenberg--Gijswijt argument):
* `lowSet n`: exponent vectors `e : Fin n → Fin 3` with `3 * deg e ≤ 2 n`; `card_low_le` shows
  `#lowSet n ≤ egConst ^ n` via `#lowSet n * t^(2n/3) ≤ (1 + t + t^2)^n` for every `t ∈ (0,1)`.
* `tensor_id`: over `ZMod 3`, `[x + y + z = 0] = ∏ i (1 - (x i + y i + z i)^2)` expands into monomials
  `mon e x * mon f y * mon g z` with `deg e + deg f + deg g ≤ 2 n` (`deg_split`).
* `exists_large_support`: the kernel of a linear map `K^ι → K^κ` contains a vector with at least
  `|ι| - |κ|` nonzero entries (maximal-support argument).
* `cap_bound`: pick `v` on `A` orthogonal to all low monomials with large support. Contracting the
  tensor with `v` gives `diagonal v` (cap property), which factors as a product of an
  `A × (low ⊕ low)` and a `(low ⊕ low) × A` matrix, so `#supp v ≤ 2 #low`, hence `|A| ≤ 3 #low`.
-/


open Boundless.Problems.Curated.CapSetBelowEllenbergGijswijt
open Finset

namespace CapScratch

lemma ifp {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

lemma ifn {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]



def lowSet (n : ℕ) : Finset (Fin n → Fin 3) :=
  univ.filter (fun e => 3 * (∑ i, (e i : ℕ)) ≤ 2 * n)

lemma card_low_le_f (n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ((lowSet n).card : ℝ) ≤ ((1 + t + t ^ 2) / t ^ ((2 : ℝ) / 3)) ^ n := by
  have key : ((lowSet n).card : ℝ) * t ^ ((2 : ℝ) / 3 * n) ≤ (1 + t + t ^ 2) ^ n := by
    calc ((lowSet n).card : ℝ) * t ^ ((2 : ℝ) / 3 * n)
        = ∑ e ∈ lowSet n, t ^ ((2 : ℝ) / 3 * n) := by simp
      _ ≤ ∑ e ∈ lowSet n, t ^ (∑ i, (e i : ℕ)) := by
          apply Finset.sum_le_sum
          intro e he
          simp only [lowSet, mem_filter, mem_univ, true_and] at he
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le
          have : (3 : ℝ) * ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast he
          linarith
      _ ≤ ∑ e : Fin n → Fin 3, t ^ (∑ i, (e i : ℕ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intros; positivity
      _ = ∑ e : Fin n → Fin 3, ∏ i, t ^ ((e i : ℕ)) := by
          apply Finset.sum_congr rfl; intro e _; rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ _i : Fin n, ∑ j : Fin 3, t ^ (j : ℕ) := by rw [Fintype.prod_sum]
      _ = (1 + t + t ^ 2) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three]
          simp
  have hp : 0 < t ^ ((2 : ℝ) / 3 * n) := Real.rpow_pos_of_pos ht0 _
  rw [div_pow, ← Real.rpow_mul_natCast ht0.le, le_div_iff₀ hp]
  exact key

lemma egConst_nonneg : 0 ≤ egConst := by
  unfold egConst
  apply Real.iInf_nonneg
  intro t
  have h0 : 0 < (t : ℝ) := t.2.1
  positivity

lemma card_low_le (n : ℕ) : ((lowSet n).card : ℝ) ≤ egConst ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero]
    have : (lowSet 0).card ≤ 1 := by
      calc (lowSet 0).card ≤ (univ : Finset (Fin 0 → Fin 3)).card := card_le_univ _
        _ = 1 := by simp
    exact_mod_cast this
  set m : ℝ := ((lowSet n).card : ℝ)
  have hm : 0 ≤ m := by positivity
  set r : ℝ := m ^ ((1 : ℝ) / n)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hm _
  have hrn : r ^ n = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    have : (1 : ℝ) / n * n = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hle : r ≤ egConst := by
    unfold egConst
    have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1/2, by norm_num, by norm_num⟩⟩
    apply le_ciInf
    intro t
    have h0 : 0 < (t : ℝ) := t.2.1
    have hf0 : 0 ≤ (1 + (t : ℝ) + (t : ℝ) ^ 2) / (t : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    have : r ^ n ≤ ((1 + (t : ℝ) + (t : ℝ) ^ 2) / (t : ℝ) ^ ((2 : ℝ) / 3)) ^ n := by
      rw [hrn]; exact card_low_le_f n t t.2.1 t.2.2
    exact (pow_le_pow_iff_left₀ hr0 hf0 hn.ne').mp this
  rw [← hrn]
  exact pow_le_pow_left₀ hr0 hle n




abbrev T3 := Fin 3 × Fin 3 × Fin 3

def kap : T3 → ZMod 3
  | (0, 0, 0) => 1
  | (2, 0, 0) => -1
  | (0, 2, 0) => -1
  | (0, 0, 2) => -1
  | (1, 1, 0) => 1
  | (1, 0, 1) => 1
  | (0, 1, 1) => 1
  | _ => 0

lemma kap_ne_zero (q : T3) (h : kap q ≠ 0) : (q.1 : ℕ) + q.2.1 + q.2.2 ≤ 2 := by
  revert h; revert q; decide

lemma coord_id (a b c : ZMod 3) :
    (if a + b + c = 0 then (1 : ZMod 3) else 0) =
      ∑ q : T3, kap q * a ^ (q.1 : ℕ) * b ^ (q.2.1 : ℕ) * c ^ (q.2.2 : ℕ) := by
  revert a b c; decide

def mon {n : ℕ} (e : Fin n → Fin 3) (x : Fin n → ZMod 3) : ZMod 3 := ∏ i, x i ^ (e i : ℕ)

def cf {n : ℕ} (p : Fin n → T3) : ZMod 3 := ∏ i, kap (p i)

lemma tensor_id {n : ℕ} (x y z : Fin n → ZMod 3) :
    (if x + y + z = 0 then (1 : ZMod 3) else 0) =
      ∑ p : Fin n → T3, cf p * mon (fun i => (p i).1) x * mon (fun i => (p i).2.1) y *
        mon (fun i => (p i).2.2) z := by
  have h1 : (if x + y + z = 0 then (1 : ZMod 3) else 0) =
      ∏ i, (if x i + y i + z i = 0 then (1 : ZMod 3) else 0) := by
    rw [Fintype.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h i; have := congrFun h i; simpa using this
    · intro h; funext i; simpa using h i
  rw [h1]
  simp_rw [coord_id]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [cf, mon, Finset.prod_mul_distrib]

lemma deg_split {n : ℕ} (p : Fin n → T3) (h : cf p ≠ 0) :
    (∑ i, ((p i).1 : ℕ)) + (∑ i, ((p i).2.1 : ℕ)) + (∑ i, ((p i).2.2 : ℕ)) ≤ 2 * n := by
  have hk : ∀ i, kap (p i) ≠ 0 := by
    intro i hi; apply h; unfold cf; exact Finset.prod_eq_zero (mem_univ i) hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc ∑ i, (((p i).1 : ℕ) + ((p i).2.1 : ℕ) + ((p i).2.2 : ℕ)) ≤ ∑ _i : Fin n, 2 :=
        Finset.sum_le_sum (fun i _ => kap_ne_zero _ (hk i))
    _ = 2 * n := by simp [mul_comm]




lemma exists_large_support {K ι κ : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : (ι → K) →ₗ[K] (κ → K)) :
    ∃ v : ι → K, L v = 0 ∧
      Fintype.card ι - Fintype.card κ ≤ (univ.filter (fun i => v i ≠ 0)).card := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (univ.filter (fun v : ι → K => L v = 0))
    (fun v => (univ.filter (fun i => v i ≠ 0)).card)
    ⟨0, Finset.mem_filter.mpr ⟨mem_univ _, map_zero L⟩⟩
  have hv' : L v = 0 := (Finset.mem_filter.mp hv).2
  refine ⟨v, hv', ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set T := univ.filter (fun i => v i ≠ 0) with hT
  let Φ : (ι → K) →ₗ[K] (κ → K) × (T → K) :=
    L.prod (LinearMap.pi (fun t : T => LinearMap.proj (R := K) (φ := fun _ : ι => K) t.1))
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hu
  have hLu : L u = 0 := congrArg Prod.fst hu
  have hTu : ∀ t ∈ T, u t = 0 := by
    intro t ht
    exact congrFun (congrArg Prod.snd hu) ⟨t, ht⟩
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; exact hu0 (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have hiT : i ∉ T := fun h => hi (hTu i h)
  have hvi : v i = 0 := by
    by_contra h; exact hiT (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
  have hsub : T ⊂ univ.filter (fun j => (v + u) j ≠ 0) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, hiT⟩
      rw [Pi.add_apply, hvi, zero_add]; exact hi
    · intro j hj
      have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Pi.add_apply, hTu j hj, add_zero]; exact hvj
  have h1 := Finset.card_lt_card hsub
  have h2 : (univ.filter (fun j => (v + u) j ≠ 0)).card ≤ T.card := hmax (v + u)
    (Finset.mem_filter.mpr ⟨mem_univ _, by rw [map_add, hv', hLu, add_zero]⟩)
  exact absurd h2 (not_le.mpr h1)


lemma sub_sum {n : ℕ} (s : Finset (Fin n → Fin 3)) (e : Fin n → Fin 3)
    (h : (Fin n → Fin 3) → ZMod 3) :
    ∑ f : s, (if e = f.1 then h f.1 else 0) = if e ∈ s then h e else 0 := by
  by_cases he : e ∈ s
  · rw [ifp he, Fintype.sum_eq_single ⟨e, he⟩]
    · simp
    · intro f hf
      rw [ifn]
      intro hef; apply hf; exact Subtype.ext hef.symm
  · rw [ifn he]
    apply Finset.sum_eq_zero
    intro f _
    rw [ifn]
    intro hef; apply he; rw [hef]; exact f.2

lemma add_bb {n : ℕ} (a b : Fin n → ZMod 3) (h : a + b + b = 0) : a = b := by
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at hi
  revert hi; generalize a i = s; generalize b i = t; revert s t; decide

lemma add_aaa {n : ℕ} (a : Fin n → ZMod 3) : a + a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize a i = s; revert s; decide

theorem cap_bound (n : ℕ) (A : Finset (Fin n → ZMod 3)) (hA : IsCap A) :
    A.card ≤ 3 * (lowSet n).card := by
  set low := lowSet n with hlow
  let L : (A → ZMod 3) →ₗ[ZMod 3] (low → ZMod 3) :=
    (Matrix.of fun (e : low) (x : A) => mon e.1 x.1).mulVecLin
  obtain ⟨v, hv, hcard⟩ := exists_large_support (K := ZMod 3) (ι := A) (κ := low) L
  set S : (Fin n → Fin 3) → ZMod 3 := fun e => ∑ x : A, v x * mon e x.1 with hSdef
  have hS : ∀ e ∈ low, S e = 0 := by
    intro e he
    have := congrFun hv ⟨e, he⟩
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply] at this
    rw [hSdef]; simp only
    rw [← this]; apply Finset.sum_congr rfl; intro x _; ring
  -- the contraction of the tensor with v
  have hdiag : ∀ y z : A, Matrix.diagonal v y z =
      ∑ p : Fin n → T3, cf p * S (fun i => (p i).1) * mon (fun i => (p i).2.1) y.1 *
        mon (fun i => (p i).2.2) z.1 := by
    intro y z
    have h1 : Matrix.diagonal v y z =
        ∑ x : A, v x * (if x.1 + y.1 + z.1 = 0 then (1 : ZMod 3) else 0) := by
      rw [Matrix.diagonal_apply]
      by_cases hyz : y = z
      · subst hyz
        rw [ifp rfl, Fintype.sum_eq_single y]
        · rw [ifp (add_aaa _), mul_one]
        · intro x hx
          rw [ifn, mul_zero]
          intro h; exact hx (Subtype.ext (add_bb _ _ h))
      · rw [ifn hyz]
        symm
        apply Finset.sum_eq_zero
        intro x _
        rw [ifn, mul_zero]
        intro h
        exact hyz (Subtype.ext (hA x.1 x.2 y.1 y.2 z.1 z.2 h).2)
    rw [h1]
    simp_rw [tensor_id, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [hSdef]
    simp only
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  let G2 : (Fin n → T3) → A → ZMod 3 := fun p z =>
    cf p * S (fun i => (p i).1) * mon (fun i => (p i).2.2) z.1
  let G3 : (Fin n → T3) → A → ZMod 3 := fun p y =>
    cf p * S (fun i => (p i).1) * mon (fun i => (p i).2.1) y.1
  let X : Matrix A (low ⊕ low) (ZMod 3) := Matrix.of fun y => Sum.elim
    (fun f => mon f.1 y.1)
    (fun g => ∑ p : Fin n → T3, if (fun i => (p i).2.2) = g.1 then
      (if (fun i => (p i).2.1) ∈ low then 0 else G3 p y) else 0)
  let Y : Matrix (low ⊕ low) A (ZMod 3) := Matrix.of fun j z => Sum.elim
    (fun f => ∑ p : Fin n → T3, if (fun i => (p i).2.1) = f.1 then G2 p z else 0)
    (fun g => mon g.1 z.1) j
  have hXY : Matrix.diagonal v = X * Y := by
    ext y z
    rw [hdiag, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [X, Y, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (univ : Finset low)), Finset.sum_comm (s := (univ : Finset low)),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have e1 : ∀ f : low, mon f.1 y.1 * (if (fun i => (p i).2.1) = f.1 then G2 p z else 0) =
        if (fun i => (p i).2.1) = f.1 then mon f.1 y.1 * G2 p z else 0 := by
      intro f; split_ifs <;> simp
    have e2 : ∀ g : low, (if (fun i => (p i).2.2) = g.1 then
        (if (fun i => (p i).2.1) ∈ low then 0 else G3 p y) else 0) * mon g.1 z.1 =
        if (fun i => (p i).2.2) = g.1 then
          (if (fun i => (p i).2.1) ∈ low then 0 else G3 p y) * mon g.1 z.1 else 0 := by
      intro g; split_ifs <;> simp
    simp_rw [e1, e2]
    rw [sub_sum low _ (fun f => mon f y.1 * G2 p z),
      sub_sum low _ (fun g => (if (fun i => (p i).2.1) ∈ low then 0 else G3 p y) * mon g z.1)]
    simp only [G2, G3]
    by_cases h2 : (fun i => (p i).2.1) ∈ low
    · rw [ifp h2, ifp h2]; simp only [ite_self, zero_mul, add_zero]; ring
    · rw [ifn h2, ifn h2, zero_add]
      by_cases h3 : (fun i => (p i).2.2) ∈ low
      · rw [ifp h3]
      · rw [ifn h3]
        by_cases hc : cf p = 0
        · rw [hc]; ring
        · have hd := deg_split p hc
          have h1 : (fun i => (p i).1) ∈ low := by
            simp only [hlow, lowSet, mem_filter, mem_univ, true_and] at h2 h3 ⊢
            omega
          rw [hS _ h1]; ring
  have hrank : (Matrix.diagonal v).rank ≤ 2 * low.card := by
    rw [hXY]
    calc (X * Y).rank ≤ X.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (low ⊕ low) := Matrix.rank_le_card_width _
      _ = 2 * low.card := by rw [Fintype.card_sum, Fintype.card_coe]; ring
  rw [Matrix.rank_diagonal, Fintype.card_subtype] at hrank
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  omega

end CapScratch

theorem BR.solution : Boundless.Problems.Curated.CapSetBelowEllenbergGijswijt.Upper := by
  intro n A hA
  have h1 := CapScratch.cap_bound n A hA
  have h2 := CapScratch.card_low_le n
  calc (A.card : ℝ) ≤ 3 * ((CapScratch.lowSet n).card : ℝ) := by exact_mod_cast h1
    _ ≤ 3 * egConst ^ n := by linarith
