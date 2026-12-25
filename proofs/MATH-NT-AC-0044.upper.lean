import Boundless.Problems.Curated.LittlewoodCosineZeros
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Polynomial.Roots

namespace MathNtAc0044Upper

open Boundless.Problems.Curated.LittlewoodCosineZeros
open Polynomial

private def halfZeroSet (A : Finset ℕ) : Set ℝ :=
  {t | 0 < t ∧ t ≤ Real.pi ∧ cosSum A t = 0}

private lemma cosSum_two_pi_sub (A : Finset ℕ) (t : ℝ) :
    cosSum A (2 * Real.pi - t) = cosSum A t := by
  unfold cosSum
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℝ) * (2 * Real.pi - t) = -((n : ℝ) * t) + (n : ℕ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

private lemma cosSum_zero (A : Finset ℕ) : cosSum A 0 = (A.card : ℝ) := by
  simp [cosSum]

private lemma zeroSet_card_le_two_mul_half (A : Finset ℕ) (hA : A.Nonempty)
    (hfin : (halfZeroSet A).Finite) :
    (zeroSet A).Finite ∧ (zeroSet A).ncard ≤ 2 * (halfZeroSet A).ncard := by
  have hsub : zeroSet A ⊆ halfZeroSet A ∪ (fun t => 2 * Real.pi - t) '' halfZeroSet A := by
    intro t ht
    rcases ht with ⟨ht0, ht2, hcz⟩
    have htpos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · rw [cosSum_zero] at hcz
        have hc : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
        linarith
      · exact hpos
    by_cases hle : t ≤ Real.pi
    · exact Or.inl ⟨htpos, hle, hcz⟩
    · refine Or.inr ⟨2 * Real.pi - t, ⟨by linarith, by linarith, ?_⟩, by ring⟩
      rw [cosSum_two_pi_sub, hcz]
  have himg_fin : ((fun t => 2 * Real.pi - t) '' halfZeroSet A).Finite := hfin.image _
  have hunion_fin : (halfZeroSet A ∪ (fun t => 2 * Real.pi - t) '' halfZeroSet A).Finite :=
    hfin.union himg_fin
  refine ⟨hunion_fin.subset hsub, ?_⟩
  calc (zeroSet A).ncard
      ≤ (halfZeroSet A ∪ (fun t => 2 * Real.pi - t) '' halfZeroSet A).ncard :=
        Set.ncard_le_ncard hsub hunion_fin
    _ ≤ (halfZeroSet A).ncard + ((fun t => 2 * Real.pi - t) '' halfZeroSet A).ncard :=
        Set.ncard_union_le _ _
    _ ≤ (halfZeroSet A).ncard + (halfZeroSet A).ncard :=
        Nat.add_le_add_left (Set.ncard_image_le hfin) _
    _ = 2 * (halfZeroSet A).ncard := by ring

private noncomputable def weierPair : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | k + 1 =>
    let p := weierPair k
    ((1 - X ^ 2) * p.1 - (C 2 * X) * p.2, (C 2 * X) * p.1 + (1 - X ^ 2) * p.2)

private lemma weierPair_deg (k : ℕ) :
    (weierPair k).1.natDegree ≤ 2 * k ∧ (weierPair k).2.natDegree ≤ 2 * k := by
  induction k with
  | zero => simp [weierPair]
  | succ k ih =>
    simp only [weierPair]
    have hd1 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    have hd2 : (C (2 : ℝ) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    constructor
    · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans natDegree_mul_le (by omega)
      · exact le_trans natDegree_mul_le (by omega)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans natDegree_mul_le (by omega)
      · exact le_trans natDegree_mul_le (by omega)

private lemma weier_sin_cos_base (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 2) :
    let u := Real.tan (y / 2)
    (1 + u ^ 2) * Real.cos y = 1 - u ^ 2 ∧ (1 + u ^ 2) * Real.sin y = 2 * u := by
  intro u
  have hcpos : 0 < Real.cos (y / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcne : Real.cos (y / 2) ≠ 0 := hcpos.ne'
  have hu : u = Real.sin (y / 2) / Real.cos (y / 2) := Real.tan_eq_sin_div_cos (y / 2)
  have hpyth : Real.sin (y / 2) ^ 2 + Real.cos (y / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hcos : Real.cos y = Real.cos (y / 2) ^ 2 - Real.sin (y / 2) ^ 2 := by
    have : y = 2 * (y / 2) := by ring
    conv_lhs => rw [this, Real.cos_two_mul]
    linarith
  have hsin : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
    have : y = 2 * (y / 2) := by ring
    conv_lhs => rw [this, Real.sin_two_mul]
  constructor
  · rw [hcos, hu]
    field_simp [hcne]
    nlinarith [hpyth]
  · rw [hsin, hu]
    have h1 : 1 + (Real.sin (y / 2) / Real.cos (y / 2)) ^ 2 = 1 / Real.cos (y / 2) ^ 2 := by
      field_simp [hcne]
      linarith [hpyth]
    rw [h1]
    field_simp [hcne]

private lemma weierPair_eval (k : ℕ) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 2) :
    let u := Real.tan (y / 2)
    (1 + u ^ 2) ^ k * Real.cos ((k : ℝ) * y) = (weierPair k).1.eval u ∧
    (1 + u ^ 2) ^ k * Real.sin ((k : ℝ) * y) = (weierPair k).2.eval u := by
  intro u
  have hbase := weier_sin_cos_base y hy0 hy1
  induction k with
  | zero => simp [weierPair]
  | succ k ih =>
    simp only [weierPair, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C]
    have hkc : ((k + 1 : ℕ) : ℝ) * y = (k : ℝ) * y + y := by push_cast; ring
    rw [hkc, Real.cos_add, Real.sin_add, pow_succ]
    constructor
    · calc (1 + u ^ 2) ^ k * (1 + u ^ 2) *
              (Real.cos ((k : ℝ) * y) * Real.cos y - Real.sin ((k : ℝ) * y) * Real.sin y)
          = ((1 + u ^ 2) * Real.cos y) * ((1 + u ^ 2) ^ k * Real.cos ((k : ℝ) * y)) -
              ((1 + u ^ 2) * Real.sin y) * ((1 + u ^ 2) ^ k * Real.sin ((k : ℝ) * y)) := by ring
        _ = (1 - u ^ 2) * (weierPair k).1.eval u - 2 * u * (weierPair k).2.eval u := by
            rw [hbase.1, hbase.2, ih.1, ih.2]
    · calc (1 + u ^ 2) ^ k * (1 + u ^ 2) *
              (Real.sin ((k : ℝ) * y) * Real.cos y + Real.cos ((k : ℝ) * y) * Real.sin y)
          = ((1 + u ^ 2) * Real.sin y) * ((1 + u ^ 2) ^ k * Real.cos ((k : ℝ) * y)) +
              ((1 + u ^ 2) * Real.cos y) * ((1 + u ^ 2) ^ k * Real.sin ((k : ℝ) * y)) := by ring
        _ = 2 * u * (weierPair k).1.eval u + (1 - u ^ 2) * (weierPair k).2.eval u := by
            rw [hbase.1, hbase.2, ih.1, ih.2]

private lemma tan_half_injOn :
    Set.InjOn (fun x : ℝ => Real.tan (x / 4)) (Set.Icc 0 Real.pi) := by
  intro a ha b hb hab
  have ha' : a / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2, Real.pi_pos]⟩
  have hb' : b / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
  have heq : a / 4 = b / 4 := Real.strictMonoOn_tan.injOn ha' hb' hab
  linarith

private lemma poly_roots_bound_on_Icc (P : ℝ[X]) (hP : P ≠ 0) (S : Set ℝ)
    (hS : S ⊆ Set.Icc 0 Real.pi) (hroot : ∀ x ∈ S, P.eval (Real.tan (x / 4)) = 0) :
    S.Finite ∧ S.ncard ≤ P.natDegree := by
  let f : ℝ → ℝ := fun x => Real.tan (x / 4)
  have himg : f '' S ⊆ (P.roots.toFinset : Set ℝ) := by
    rintro u ⟨x, hx, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    exact hroot x hx
  have hfin_img : (f '' S).Finite := (P.roots.toFinset.finite_toSet).subset himg
  have hinj : Set.InjOn f S := tan_half_injOn.mono hS
  have hfin : S.Finite := hfin_img.of_finite_image hinj
  refine ⟨hfin, ?_⟩
  calc S.ncard
      = (f '' S).ncard := hinj.ncard_image.symm
    _ ≤ (P.roots.toFinset : Set ℝ).ncard :=
        Set.ncard_le_ncard himg P.roots.toFinset.finite_toSet
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P

private lemma range_zeroSet_bound (N : ℕ) (hN : 2 ≤ N) :
    (zeroSet (Finset.range N)).Finite ∧ (zeroSet (Finset.range N)).ncard ≤ 8 * N := by
  let P : ℝ[X] := ∑ k ∈ Finset.range N, (1 + X ^ 2) ^ (2 * N - 2 * k) * (weierPair (2 * k)).1
  have hdeg : P.natDegree ≤ 4 * N := by
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hkN : k < N := Finset.mem_range.mp hk
    have h1 : ((1 + X ^ 2 : ℝ[X]) ^ (2 * N - 2 * k)).natDegree ≤ 2 * (2 * N - 2 * k) := by
      refine le_trans natDegree_pow_le ?_
      have hd : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
      calc (2 * N - 2 * k) * (1 + X ^ 2 : ℝ[X]).natDegree
          ≤ (2 * N - 2 * k) * 2 := Nat.mul_le_mul_left _ hd
        _ = 2 * (2 * N - 2 * k) := by ring
    have h2 : (weierPair (2 * k)).1.natDegree ≤ 4 * k := by
      have := (weierPair_deg (2 * k)).1; omega
    exact le_trans natDegree_mul_le (by omega)
  have heval : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
      P.eval (Real.tan (x / 4)) = (1 + Real.tan (x / 4) ^ 2) ^ (2 * N) *
        cosSum (Finset.range N) x := by
    intro x hx
    change (evalRingHom (Real.tan (x / 4))) P = _
    dsimp only [P]
    rw [map_sum]
    simp only [cosSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_add, eval_one, eval_X]
    have hkN : k < N := Finset.mem_range.mp hk
    have hw := (weierPair_eval (2 * k) (x / 2) (by linarith [hx.1]) (by linarith [hx.2])).1
    have harg : (x / 2) / 2 = x / 4 := by ring
    have hkx : ((2 * k : ℕ) : ℝ) * (x / 2) = (k : ℝ) * x := by push_cast; ring
    rw [harg, hkx] at hw
    rw [← hw, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hPne : P ≠ 0 := by
    intro h0
    have hzero := heval 0 ⟨le_rfl, Real.pi_pos.le⟩
    rw [h0, eval_zero, zero_div, Real.tan_zero, cosSum_zero, Finset.card_range] at hzero
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    simp at hzero
    linarith
  have hhalf := poly_roots_bound_on_Icc P hPne (halfZeroSet (Finset.range N))
    (fun x hx => ⟨hx.1.le, hx.2.1⟩) (fun x hx => by
      rw [heval x ⟨hx.1.le, hx.2.1⟩, hx.2.2, mul_zero])
  have hfull := zeroSet_card_le_two_mul_half (Finset.range N)
    (Finset.nonempty_range_iff.mpr (by omega)) hhalf.1
  exact ⟨hfull.1, by omega⟩

private noncomputable def gPoly (m : ℕ) (eps : Fin (m + 1) → Bool) (x : ℝ) : ℝ :=
  ∑ k : Fin (m + 1), if eps k then Real.cos ((k.1 : ℝ) * x) else 0

private noncomputable def envFn (m : ℕ) (eps : Fin (m + 1) → Bool) (x : ℝ) : ℝ :=
  2 * Real.sin (x / 2) * (gPoly m eps x - 1 / 2)

private lemma continuous_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1
    funext x
    exact Finset.sum_insert ha

private lemma continuous_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∏ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.mul h2 using 1
    funext x
    exact Finset.prod_insert ha

private lemma intervalIntegrable_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert d t hd iht =>
    have hd1 := hf d (Finset.mem_insert_self d t)
    have hdt := iht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert hd1.add hdt using 1
    funext x
    exact Finset.sum_insert hd

private lemma integral_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have h1 : IntervalIntegrable (f c) MeasureTheory.volume a b :=
      hf c (Finset.mem_insert_self c s)
    have h2 : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int := intervalIntegrable_finset_sum' s f a b h2
    have hrew : (fun t => ∑ i ∈ insert c s, f i t) = fun t => f c t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert hc
    rw [hrew, intervalIntegral.integral_add h1 hsum_int, ih h2, Finset.sum_insert hc]

private lemma continuous_envFn (m : ℕ) (eps : Fin (m + 1) → Bool) :
    Continuous (envFn m eps) := by
  unfold envFn gPoly
  refine Continuous.mul (Continuous.mul continuous_const ?_) (Continuous.sub ?_ continuous_const)
  · exact Real.continuous_sin.comp (continuous_id.div_const 2)
  · refine continuous_finset_sum' Finset.univ
      (fun k x => if eps k then Real.cos ((k.1 : ℝ) * x) else 0) fun k _ => ?_
    cases hk : eps k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact continuous_const
    · simp only [↓reduceIte]
      exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma env_crossing_card_bound (m : ℕ) (eps : Fin (m + 1) → Bool) (sgn : ℝ)
    (hsgn : sgn ≠ 0) :
    let S := {x ∈ Set.Icc (0 : ℝ) Real.pi | envFn m eps x = sgn}
    S.Finite ∧ S.ncard ≤ 4 * m + 2 := by
  intro S
  let G : ℝ[X] := ∑ k : Fin (m + 1),
    if eps k then (1 + X ^ 2) ^ (2 * m - 2 * k.1) * (weierPair (2 * k.1)).1 else 0
  let P : ℝ[X] := (C 4 * X) * G - (C 2 * X) * (1 + X ^ 2) ^ (2 * m) -
    C sgn * (1 + X ^ 2) ^ (2 * m + 1)
  have hdegG : G.natDegree ≤ 4 * m := by
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ => ?_⟩
    simp only [Function.comp_apply]
    split_ifs
    · have h1 : ((1 + X ^ 2 : ℝ[X]) ^ (2 * m - 2 * k.1)).natDegree ≤ 2 * (2 * m - 2 * k.1) := by
        refine le_trans natDegree_pow_le ?_
        have hd : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
        calc (2 * m - 2 * k.1) * (1 + X ^ 2 : ℝ[X]).natDegree
            ≤ (2 * m - 2 * k.1) * 2 := Nat.mul_le_mul_left _ hd
          _ = 2 * (2 * m - 2 * k.1) := by ring
      have h2 : (weierPair (2 * k.1)).1.natDegree ≤ 4 * k.1 := by
        have := (weierPair_deg (2 * k.1)).1; omega
      have hkm : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
      exact le_trans natDegree_mul_le (by omega)
    · simp only [natDegree_zero]
      exact Nat.zero_le _
  have hdegP : P.natDegree ≤ 4 * m + 2 := by
    have hd1 : (C (4 : ℝ) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hd2 : (C (2 : ℝ) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hd_sq : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    have hd3 : ((1 + X ^ 2 : ℝ[X]) ^ (2 * m)).natDegree ≤ 4 * m := by
      refine le_trans natDegree_pow_le ?_
      calc (2 * m) * (1 + X ^ 2 : ℝ[X]).natDegree ≤ (2 * m) * 2 := Nat.mul_le_mul_left _ hd_sq
        _ = 4 * m := by ring
    have hd4 : ((1 + X ^ 2 : ℝ[X]) ^ (2 * m + 1)).natDegree ≤ 4 * m + 2 := by
      refine le_trans natDegree_pow_le ?_
      calc (2 * m + 1) * (1 + X ^ 2 : ℝ[X]).natDegree
          ≤ (2 * m + 1) * 2 := Nat.mul_le_mul_left _ hd_sq
        _ = 4 * m + 2 := by ring
    have hA : ((C (4 : ℝ) * X) * G).natDegree ≤ 4 * m + 1 :=
      le_trans natDegree_mul_le (by omega)
    have hB : ((C (2 : ℝ) * X) * (1 + X ^ 2) ^ (2 * m)).natDegree ≤ 4 * m + 1 :=
      le_trans natDegree_mul_le (by omega)
    have hC : (C sgn * (1 + X ^ 2) ^ (2 * m + 1)).natDegree ≤ 4 * m + 2 :=
      le_trans (natDegree_C_mul_le sgn _) hd4
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ hC)
    exact le_trans (natDegree_sub_le _ _) (max_le (by omega) (by omega))
  have heval : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
      P.eval (Real.tan (x / 4)) = (1 + Real.tan (x / 4) ^ 2) ^ (2 * m + 1) *
        (envFn m eps x - sgn) := by
    intro x hx
    set u := Real.tan (x / 4)
    have hbase := (weier_sin_cos_base (x / 2) (by linarith [hx.1]) (by linarith [hx.2])).2
    have harg : (x / 2) / 2 = x / 4 := by ring
    rw [harg] at hbase
    have hGeval : G.eval u = (1 + u ^ 2) ^ (2 * m) * gPoly m eps x := by
      change (evalRingHom u) G = _
      dsimp only [G]
      rw [map_sum]
      simp only [gPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases hk : eps k
      · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, mul_zero]
      · simp only [↓reduceIte, coe_evalRingHom, eval_mul, eval_pow, eval_add, eval_one, eval_X]
        have hw := (weierPair_eval (2 * k.1) (x / 2) (by linarith [hx.1]) (by linarith [hx.2])).1
        have hkx : ((2 * k.1 : ℕ) : ℝ) * (x / 2) = (k.1 : ℝ) * x := by push_cast; ring
        rw [harg, hkx] at hw
        have hkm : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
        rw [← hw, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    simp only [P, eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C, envFn]
    rw [hGeval, pow_succ]
    calc 4 * u * ((1 + u ^ 2) ^ (2 * m) * gPoly m eps x) -
            2 * u * (1 + u ^ 2) ^ (2 * m) - sgn * ((1 + u ^ 2) ^ (2 * m) * (1 + u ^ 2))
        = (1 + u ^ 2) ^ (2 * m) * (2 * (2 * u) * gPoly m eps x - (2 * u) -
            sgn * (1 + u ^ 2)) := by ring
      _ = (1 + u ^ 2) ^ (2 * m) * (2 * ((1 + u ^ 2) * Real.sin (x / 2)) * gPoly m eps x -
            ((1 + u ^ 2) * Real.sin (x / 2)) - sgn * (1 + u ^ 2)) := by rw [← hbase]
      _ = (1 + u ^ 2) ^ (2 * m) * (1 + u ^ 2) *
            (2 * Real.sin (x / 2) * (gPoly m eps x - 1 / 2) - sgn) := by ring
  have hPne : P ≠ 0 := by
    intro h0
    have hzero := heval 0 ⟨le_rfl, Real.pi_pos.le⟩
    rw [h0, eval_zero, zero_div, Real.tan_zero, envFn] at hzero
    simp at hzero
    exact hsgn hzero
  have hres := poly_roots_bound_on_Icc P hPne S (fun x hx => hx.1) (fun x hx => by
    rw [heval x hx.1, hx.2, sub_self, mul_zero])
  exact ⟨hres.1, le_trans hres.2 hdegP⟩

private lemma dirichlet_mul_sin (n : ℕ) (x : ℝ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.range (n + 1), Real.cos ((k : ℝ) * x) =
      Real.sin (((n : ℝ) + 1 / 2) * x) + Real.sin (x / 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, Real.cos_zero,
      zero_add, one_div]
    rw [show (2 : ℝ)⁻¹ * x = x / 2 by ring]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hprod : 2 * Real.sin (x / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
        Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * x) - Real.sin (((n : ℝ) + 1 / 2) * x) := by
      have ha : ((((n + 1 : ℕ) : ℝ) + 1 / 2) * x) = ((n + 1 : ℕ) : ℝ) * x + x / 2 := by
        push_cast; ring
      have hb : (((n : ℝ) + 1 / 2) * x) = ((n + 1 : ℕ) : ℝ) * x - x / 2 := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma two_sin_half_mul_cos (k : ℕ) (x : ℝ) :
    2 * Real.sin (x / 2) * Real.cos ((k : ℝ) * x) =
      Real.sin (((k : ℝ) + 1 / 2) * x) - Real.sin (((k : ℝ) - 1 / 2) * x) := by
  have ha : ((k : ℝ) + 1 / 2) * x = (k : ℝ) * x + x / 2 := by ring
  have hb : ((k : ℝ) - 1 / 2) * x = (k : ℝ) * x - x / 2 := by ring
  rw [ha, hb, Real.sin_add, Real.sin_sub]
  ring

private noncomputable def dSin (r : ℕ) (ω x : ℝ) : ℝ :=
  match r % 4 with
  | 0 => ω ^ r * Real.sin (ω * x)
  | 1 => ω ^ r * Real.cos (ω * x)
  | 2 => -(ω ^ r * Real.sin (ω * x))
  | _ => -(ω ^ r * Real.cos (ω * x))

private lemma hasDerivAt_dSin (r : ℕ) (ω x : ℝ) :
    HasDerivAt (dSin r ω) (dSin (r + 1) ω x) x := by
  have hm : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  have hwx : HasDerivAt (fun t => ω * t) ω x := by
    simpa using (hasDerivAt_id x).const_mul ω
  rcases hm with h0 | h1 | h2 | h3
  · have hnext : (r + 1) % 4 = 1 := by omega
    have heq : dSin r ω = fun t => ω ^ r * Real.sin (ω * t) := by
      funext t; simp [dSin, h0]
    rw [heq]
    have hd := (hwx.sin).const_mul (ω ^ r)
    convert hd using 1
    simp only [dSin, hnext, pow_succ]
    ring
  · have hnext : (r + 1) % 4 = 2 := by omega
    have heq : dSin r ω = fun t => ω ^ r * Real.cos (ω * t) := by
      funext t; simp [dSin, h1]
    rw [heq]
    have hd := (hwx.cos).const_mul (ω ^ r)
    convert hd using 1
    simp only [dSin, hnext, pow_succ]
    ring
  · have hnext : (r + 1) % 4 = 3 := by omega
    have heq : dSin r ω = fun t => -(ω ^ r * Real.sin (ω * t)) := by
      funext t; simp [dSin, h2]
    rw [heq]
    have hd := ((hwx.sin).const_mul (ω ^ r)).neg
    convert hd using 1
    simp only [dSin, hnext, pow_succ]
    ring
  · have hnext : (r + 1) % 4 = 0 := by omega
    have heq : dSin r ω = fun t => -(ω ^ r * Real.cos (ω * t)) := by
      funext t; simp [dSin, h3]
    rw [heq]
    have hd := ((hwx.cos).const_mul (ω ^ r)).neg
    convert hd using 1
    simp only [dSin, hnext, pow_succ]
    ring

private lemma abs_dSin_le (r : ℕ) (ω x : ℝ) : |dSin r ω x| ≤ |ω| ^ r := by
  have hm : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · simp only [dSin, h0, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · simp only [dSin, h1, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · simp only [dSin, h2, abs_neg, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · simp only [dSin, h3, abs_neg, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma rolle_zeros_step {f f' : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (S : Finset ℝ) (hSsub : ∀ x ∈ S, x ∈ Set.Icc a b) (hSzero : ∀ x ∈ S, f x = 0)
    (hcard : k + 1 ≤ S.card) :
    ∃ T : Finset ℝ, (∀ y ∈ T, y ∈ Set.Icc a b) ∧ (∀ y ∈ T, f' y = 0) ∧ k ≤ T.card := by
  let L := S.sort (· ≤ ·)
  have hLlen : k + 1 ≤ L.length := by simpa [L, Finset.length_sort] using hcard
  have hLle : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hLnd : L.Nodup := S.sort_nodup (· ≤ ·)
  have hLsort : L.Pairwise (· < ·) :=
    (hLle.and hLnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hLmem : ∀ x ∈ L, x ∈ S := fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx
  have hex : ∀ i : Fin k, ∃ y : ℝ,
      L[i.1]'(by omega) < y ∧ y < L[i.1 + 1]'(by omega) ∧ f' y = 0 := by
    intro i
    set x1 := L[i.1]'(by omega)
    set x2 := L[i.1 + 1]'(by omega)
    have hlt : x1 < x2 := List.pairwise_iff_getElem.mp hLsort i.1 (i.1 + 1)
      (by omega) (by omega) (by omega)
    have hx1S : x1 ∈ S := hLmem x1 (List.getElem_mem _)
    have hx2S : x2 ∈ S := hLmem x2 (List.getElem_mem _)
    have hsub : Set.Icc x1 x2 ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hSsub x1 hx1S).1 (hSsub x2 hx2S).2
    have hcont : ContinuousOn f (Set.Icc x1 x2) := fun x hx =>
      (hderiv x (hsub hx)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo x1 x2, HasDerivAt f (f' x) x := fun x hx =>
      hderiv x (hsub (Set.Ioo_subset_Icc_self hx))
    obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_zero hlt hcont
      (by rw [hSzero x1 hx1S, hSzero x2 hx2S]) hdiff
    exact ⟨c, hc.1, hc.2, hfc⟩
  choose ys hys_gt hys_lt hys_zero using hex
  have hinj : Function.Injective ys := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : L[i.1 + 1]'(by omega) ≤ L[j.1]'(by omega) := by
        by_cases heq : i.1 + 1 = j.1
        · simp [heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hLsort (i.1 + 1) j.1
            (by omega) (by omega) (by omega))
      linarith [hys_lt i, hys_gt j]
    · have hle : L[j.1 + 1]'(by omega) ≤ L[i.1]'(by omega) := by
        by_cases heq : j.1 + 1 = i.1
        · simp [heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hLsort (j.1 + 1) i.1
            (by omega) (by omega) (by omega))
      linarith [hys_lt j, hys_gt i]
  refine ⟨Finset.univ.image ys, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    have hx1 := hSsub (L[i.1]'(by omega)) (hLmem _ (List.getElem_mem _))
    have hx2 := hSsub (L[i.1 + 1]'(by omega)) (hLmem _ (List.getElem_mem _))
    exact ⟨by linarith [hys_gt i, hx1.1], by linarith [hys_lt i, hx2.2]⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact hys_zero i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma abs_cos_sub_cos_le' (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) hlt
      Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heq : Real.cos b - Real.cos a = -Real.sin c * (b - a) := ((eq_div_iff hne).mp hslope).symm
    have h1 : Real.cos a - Real.cos b = Real.sin c * (b - a) := by linarith
    rw [h1, abs_mul, abs_sub_comm a b, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_of_le_one_left (by linarith) (Real.abs_sin_le_one c)
  · simp
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) hgt
      Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have heq : Real.cos a - Real.cos b = -Real.sin c * (a - b) := ((eq_div_iff hne).mp hslope).symm
    rw [heq, abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hgt)]
    exact mul_le_of_le_one_left (by linarith) (Real.abs_sin_le_one c)

private noncomputable def hDeriv (n m : ℕ) (eps : Fin (m + 1) → Bool) (r : ℕ) (x : ℝ) : ℝ :=
  dSin r ((n : ℝ) + 1 / 2) x + dSin r (1 / 2) x -
    ∑ k : Fin (m + 1),
      if eps k then dSin r ((k.1 : ℝ) + 1 / 2) x - dSin r ((k.1 : ℝ) - 1 / 2) x else 0

private lemma hasDerivAt_hDeriv (n m : ℕ) (eps : Fin (m + 1) → Bool) (r : ℕ) (x : ℝ) :
    HasDerivAt (hDeriv n m eps r) (hDeriv n m eps (r + 1) x) x := by
  unfold hDeriv
  refine ((hasDerivAt_dSin r _ x).add (hasDerivAt_dSin r _ x)).sub ?_
  have hsum : HasDerivAt
      (fun t => ∑ k : Fin (m + 1),
        if eps k then dSin r ((k.1 : ℝ) + 1 / 2) t - dSin r ((k.1 : ℝ) - 1 / 2) t else 0)
      (∑ k : Fin (m + 1),
        if eps k then dSin (r + 1) ((k.1 : ℝ) + 1 / 2) x -
          dSin (r + 1) ((k.1 : ℝ) - 1 / 2) x else 0) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    cases hk : eps k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hasDerivAt_const x 0
    · simp only [↓reduceIte]
      exact (hasDerivAt_dSin r _ x).sub (hasDerivAt_dSin r _ x)
  exact hsum

private lemma hDeriv_zero_eq (n m : ℕ) (eps : Fin (m + 1) → Bool) (x : ℝ) :
    hDeriv n m eps 0 x = Real.sin (((n : ℝ) + 1 / 2) * x) - envFn m eps x := by
  unfold hDeriv envFn gPoly
  simp only [dSin, Nat.zero_mod, pow_zero, one_mul, mul_sub, Finset.mul_sum]
  have hsum : ∑ k : Fin (m + 1),
      (if eps k then Real.sin (((k.1 : ℝ) + 1 / 2) * x) -
        Real.sin (((k.1 : ℝ) - 1 / 2) * x) else 0) =
      ∑ k : Fin (m + 1),
        2 * Real.sin (x / 2) * (if eps k then Real.cos ((k.1 : ℝ) * x) else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : eps k = true
    · simp only [hk, ↓reduceIte]
      exact (two_sin_half_mul_cos k.1 x).symm
    · simp [hk]
  rw [hsum, show (1 / 2 : ℝ) * x = x / 2 by ring]
  ring

private lemma hDeriv_zeros_le_five (n m : ℕ) (eps : Fin (m + 1) → Bool) (a b : ℝ)
    (hmw : ((m : ℝ) + 1) ≤ (n : ℝ) + 1 / 2)
    (hdom : 12 * ((m : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 1 / 2) ^ 4)
    (hba : ((n : ℝ) + 1 / 2) * (b - a) ≤ 1 / 4) :
    let Z := {x ∈ Set.Icc a b | hDeriv n m eps 0 x = 0}
    Z.Finite ∧ Z.ncard ≤ 5 := by
  intro Z
  set ω : ℝ := (n : ℝ) + 1 / 2
  have hωpos : 0 < ω := by positivity
  have hErr : ∀ r : ℕ, ∀ x : ℝ,
      |hDeriv n m eps r x - dSin r ω x| ≤ 3 * ((m : ℝ) + 1) ^ (r + 1) := by
    intro r x
    have hdiff : hDeriv n m eps r x - dSin r ω x =
        dSin r (1 / 2) x - ∑ k : Fin (m + 1),
          if eps k then dSin r ((k.1 : ℝ) + 1 / 2) x - dSin r ((k.1 : ℝ) - 1 / 2) x else 0 := by
      unfold hDeriv; ring
    rw [hdiff]
    have h1 : |dSin r (1 / 2) x| ≤ ((m : ℝ) + 1) ^ r := by
      refine le_trans (abs_dSin_le r (1 / 2) x) ?_
      have hle : |(1 / 2 : ℝ)| ≤ (m : ℝ) + 1 := by
        rw [abs_of_nonneg (by norm_num)]; linarith
      exact pow_le_pow_left₀ (abs_nonneg _) hle r
    have h2 : |∑ k : Fin (m + 1),
        if eps k then dSin r ((k.1 : ℝ) + 1 / 2) x - dSin r ((k.1 : ℝ) - 1 / 2) x else 0| ≤
        ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) ^ r) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm : ∀ k : Fin (m + 1),
          |if eps k then dSin r ((k.1 : ℝ) + 1 / 2) x - dSin r ((k.1 : ℝ) - 1 / 2) x else 0| ≤
            2 * ((m : ℝ) + 1) ^ r := by
        intro k
        cases hk : eps k
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_zero]
          positivity
        · simp only [↓reduceIte]
          have hkm : (k.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.2
          have ha : |(k.1 : ℝ) + 1 / 2| ≤ (m : ℝ) + 1 := by
            rw [abs_of_nonneg (by positivity)]; linarith
          have hb : |(k.1 : ℝ) - 1 / 2| ≤ (m : ℝ) + 1 := by
            rw [abs_le]; constructor <;> linarith
          have hda := le_trans (abs_dSin_le r _ x) (pow_le_pow_left₀ (abs_nonneg _) ha r)
          have hdb := le_trans (abs_dSin_le r _ x) (pow_le_pow_left₀ (abs_nonneg _) hb r)
          linarith [abs_sub (dSin r ((k.1 : ℝ) + 1 / 2) x) (dSin r ((k.1 : ℝ) - 1 / 2) x)]
      calc ∑ k : Fin (m + 1),
            |if eps k then dSin r ((k.1 : ℝ) + 1 / 2) x - dSin r ((k.1 : ℝ) - 1 / 2) x else 0|
          ≤ ∑ _k : Fin (m + 1), (2 * ((m : ℝ) + 1) ^ r) := Finset.sum_le_sum fun k _ => hterm k
        _ = ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) ^ r) := by
            simp [Finset.sum_const]
    have hpow : ((m : ℝ) + 1) ^ r ≤ ((m : ℝ) + 1) ^ (r + 1) := by
      rw [pow_succ]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) r]
    have hpow2 : ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) ^ r) = 2 * ((m : ℝ) + 1) ^ (r + 1) := by
      rw [pow_succ]; ring
    linarith [abs_sub (dSin r (1 / 2) x) (∑ k : Fin (m + 1),
      if eps k then dSin r ((k.1 : ℝ) + 1 / 2) x - dSin r ((k.1 : ℝ) - 1 / 2) x else 0)]
  have hno6 : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Z) → S.card ≤ 5 := by
    intro S hSZ
    by_contra hgt
    have h6 : 6 ≤ S.card := by omega
    obtain ⟨S1, hS1sub, hS1z, hS1c⟩ := rolle_zeros_step
      (fun x _ => hasDerivAt_hDeriv n m eps 0 x) S
      (fun x hx => (hSZ x hx).1) (fun x hx => (hSZ x hx).2) h6
    obtain ⟨S2, hS2sub, hS2z, hS2c⟩ := rolle_zeros_step
      (fun x _ => hasDerivAt_hDeriv n m eps 1 x) S1 hS1sub hS1z hS1c
    obtain ⟨S3, hS3sub, hS3z, hS3c⟩ := rolle_zeros_step
      (fun x _ => hasDerivAt_hDeriv n m eps 2 x) S2 hS2sub hS2z hS2c
    obtain ⟨S4, hS4sub, hS4z, hS4c⟩ := rolle_zeros_step
      (fun x _ => hasDerivAt_hDeriv n m eps 3 x) S3 hS3sub hS3z hS3c
    obtain ⟨S5, hS5sub, hS5z, hS5c⟩ := rolle_zeros_step
      (fun x _ => hasDerivAt_hDeriv n m eps 4 x) S4 hS4sub hS4z hS4c
    obtain ⟨z4, hz4⟩ := Finset.card_pos.mp (by omega : 0 < S4.card)
    obtain ⟨z5, hz5⟩ := Finset.card_pos.mp (by omega : 0 < S5.card)
    have hz4I : z4 ∈ Set.Icc a b := hS4sub z4 hz4
    have hz5I : z5 ∈ Set.Icc a b := hS5sub z5 hz5
    have hsin4 : |Real.sin (ω * z4)| ≤ 1 / 4 := by
      have he4 := hErr 4 z4
      rw [hS4z z4 hz4, zero_sub, abs_neg] at he4
      simp only [dSin, show 4 % 4 = 0 by decide, abs_mul, abs_pow, abs_of_pos hωpos] at he4
      have h5 : (4 : ℕ) + 1 = 5 := rfl
      rw [h5] at he4
      have hle : ω ^ 4 * |Real.sin (ω * z4)| ≤ ω ^ 4 * (1 / 4) := by linarith
      exact le_of_mul_le_mul_left hle (by positivity)
    have hcos5 : |Real.cos (ω * z5)| ≤ 1 / 4 := by
      have he5 := hErr 5 z5
      rw [hS5z z5 hz5, zero_sub, abs_neg] at he5
      simp only [dSin, show 5 % 4 = 1 by decide, abs_mul, abs_pow, abs_of_pos hωpos] at he5
      have h6 : (5 : ℕ) + 1 = 6 := rfl
      rw [h6] at he5
      have hdom5 : 12 * ((m : ℝ) + 1) ^ 6 ≤ ω ^ 5 := by
        calc 12 * ((m : ℝ) + 1) ^ 6 = (12 * ((m : ℝ) + 1) ^ 5) * ((m : ℝ) + 1) := by ring
          _ ≤ ω ^ 4 * ω := mul_le_mul hdom hmw (by positivity) (by positivity)
          _ = ω ^ 5 := by ring
      have hle : ω ^ 5 * |Real.cos (ω * z5)| ≤ ω ^ 5 * (1 / 4) := by linarith
      exact le_of_mul_le_mul_left hle (by positivity)
    have hcosdiff : |Real.cos (ω * z4) - Real.cos (ω * z5)| ≤ 1 / 4 := by
      have hlip := abs_cos_sub_cos_le' (ω * z4) (ω * z5)
      have hzdiff : |z4 - z5| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [hz4I.1, hz4I.2, hz5I.1, hz5I.2]
      calc |Real.cos (ω * z4) - Real.cos (ω * z5)|
          ≤ |ω * z4 - ω * z5| := hlip
        _ = ω * |z4 - z5| := by rw [← mul_sub, abs_mul, abs_of_pos hωpos]
        _ ≤ ω * (b - a) := mul_le_mul_of_nonneg_left hzdiff hωpos.le
        _ ≤ 1 / 4 := hba
    have hcos4 : |Real.cos (ω * z4)| ≤ 1 / 2 := by
      have htri : |Real.cos (ω * z4)| ≤
          |Real.cos (ω * z4) - Real.cos (ω * z5)| + |Real.cos (ω * z5)| := by
        simpa [sub_add_cancel] using
          abs_add_le (Real.cos (ω * z4) - Real.cos (ω * z5)) (Real.cos (ω * z5))
      linarith
    have hpyth := Real.sin_sq_add_cos_sq (ω * z4)
    have hs2 : Real.sin (ω * z4) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (ω * z4))]
    have hc2 : Real.cos (ω * z4) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (ω * z4))]
    linarith
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf 6
    have := hno6 S (fun x hx => hSsub hx)
    omega
  refine ⟨hfin, ?_⟩
  rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
  exact hno6 hfin.toFinset (fun x hx => hfin.mem_toFinset.mp hx)

private lemma cos_ge_half_on_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 2 ≤ Real.cos t := by
  have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi ht0
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) (le_trans ht1 hpi3)
  rw [Real.cos_pi_div_three] at h
  exact h

private lemma sin_ge_half_on_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.sin t := by
  let g : ℝ → ℝ := fun s => Real.sin s - s / 2
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
    · exact ((Real.differentiable_sin.sub (differentiable_id.div_const 2)).differentiableOn)
    · intro s hs
      rw [interior_Icc] at hs
      have hd : HasDerivAt g (Real.cos s - 1 / 2) s := by
        simpa [g] using (Real.hasDerivAt_sin s).fun_sub ((hasDerivAt_id s).div_const 2)
      rw [hd.deriv]
      linarith [cos_ge_half_on_unit hs.1.le hs.2.le]
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [g, Real.sin_zero, zero_div, sub_self] at h0
  linarith

private lemma sin_ge_quarter_on_half_pi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    t / 4 ≤ Real.sin t := by
  by_cases h1 : t ≤ 1
  · linarith [sin_ge_half_on_unit ht0 h1]
  · push Not at h1
    have hsin1 : (1 / 2 : ℝ) ≤ Real.sin 1 := by
      have := sin_ge_half_on_unit (by norm_num : (0 : ℝ) ≤ 1) le_rfl
      linarith
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 1) ht1 h1.le
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    linarith

private lemma cos_le_one_sub_sq_div_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cos t ≤ 1 - t ^ 2 / 4 := by
  let q : ℝ → ℝ := fun s => 1 - s ^ 2 / 4 - Real.cos s
  have hmono : MonotoneOn q (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuous_const.sub ((continuous_pow 2).div_const 4)).sub
        Real.continuous_cos).continuousOn
    · exact (((differentiable_const _).sub ((differentiable_pow 2).div_const 4)).sub
        Real.differentiable_cos).differentiableOn
    · intro s hs
      rw [interior_Icc] at hs
      have hd : HasDerivAt q (Real.sin s - s / 2) s := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 4) (-(s / 2)) s := by
          have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
            simpa using hasDerivAt_pow 2 s
          convert (hasDerivAt_const s (1 : ℝ)).sub (hsq.div_const 4) using 1
          ring
        convert h1.sub (Real.hasDerivAt_cos s) using 1
        ring
      rw [hd.deriv]
      linarith [sin_ge_half_on_unit hs.1.le hs.2.le]
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [q, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, Real.cos_zero, sub_self] at h0
  linarith

private lemma abs_cos_le_exp_neg_sq_div_four {t : ℝ} (ht : |t| ≤ 1) :
    |Real.cos t| ≤ Real.exp (-(t ^ 2 / 4)) := by
  have hpos : 0 ≤ Real.cos |t| := by linarith [cos_ge_half_on_unit (abs_nonneg t) ht]
  have hcos : |Real.cos t| = Real.cos |t| := by
    rw [← Real.cos_abs t, abs_of_nonneg hpos]
  rw [hcos]
  have h1 := cos_le_one_sub_sq_div_four (abs_nonneg t) ht
  rw [sq_abs] at h1
  have h2 := Real.add_one_le_exp (-(t ^ 2 / 4))
  linarith

private lemma sum_cos_sq_ge (m : ℕ) (x : ℝ) (hm : 2 ≤ m)
    (hx1 : 8 / (m : ℝ) ≤ x) (hx2 : x ≤ Real.pi - 8 / (m : ℝ)) :
    (m : ℝ) / 4 ≤ ∑ k : Fin (m + 1), Real.cos ((k.1 : ℝ) * x) ^ 2 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsinx : 2 / (m : ℝ) ≤ Real.sin x := by
    have h8m : (0 : ℝ) < 8 / (m : ℝ) := by positivity
    by_cases hhalf : x ≤ Real.pi / 2
    · have h := sin_ge_quarter_on_half_pi (le_trans h8m.le hx1) hhalf
      linarith [show (8 / (m : ℝ)) / 4 = 2 / (m : ℝ) by ring]
    · push Not at hhalf
      have h := sin_ge_quarter_on_half_pi (t := Real.pi - x) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at h
      have hsub : 8 / (m : ℝ) ≤ Real.pi - x := by linarith
      linarith [show (8 / (m : ℝ)) / 4 = 2 / (m : ℝ) by ring]
  have hsinpos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsinx
  have hdir := dirichlet_mul_sin m (2 * x)
  have h2x : (2 * x) / 2 = x := by ring
  rw [h2x] at hdir
  have hdir_abs : |∑ k ∈ Finset.range (m + 1), Real.cos ((k : ℝ) * (2 * x))| ≤ 1 / Real.sin x := by
    have hmul :
        2 * Real.sin x * |∑ k ∈ Finset.range (m + 1), Real.cos ((k : ℝ) * (2 * x))| ≤ 2 := by
      have habs :
          |2 * Real.sin x * ∑ k ∈ Finset.range (m + 1), Real.cos ((k : ℝ) * (2 * x))| ≤ 2 := by
        rw [hdir]
        linarith [abs_add_le (Real.sin (((m : ℝ) + 1 / 2) * (2 * x))) (Real.sin x),
          Real.abs_sin_le_one (((m : ℝ) + 1 / 2) * (2 * x)), Real.abs_sin_le_one x]
      rwa [abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.sin x)] at habs
    have hle : 2 * Real.sin x * |∑ k ∈ Finset.range (m + 1), Real.cos ((k : ℝ) * (2 * x))| ≤
        2 * Real.sin x * (1 / Real.sin x) := by
      have : 2 * Real.sin x * (1 / Real.sin x) = 2 := by field_simp [hsinpos.ne']
      linarith
    exact le_of_mul_le_mul_left hle (by positivity)
  have hinv : 1 / Real.sin x ≤ (m : ℝ) / 2 := by
    rw [div_le_div_iff₀ hsinpos (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_left hsinx hmpos.le
    have : (m : ℝ) * (2 / (m : ℝ)) = 2 := by field_simp [hmpos.ne']
    linarith
  have hcos2 : ∀ k : ℕ, Real.cos ((k : ℝ) * x) ^ 2 = (1 + Real.cos ((k : ℝ) * (2 * x))) / 2 := by
    intro k
    have h2 : (k : ℝ) * (2 * x) = 2 * ((k : ℝ) * x) := by ring
    rw [h2, Real.cos_two_mul]
    ring
  have hsum_eq : ∑ k : Fin (m + 1), Real.cos ((k.1 : ℝ) * x) ^ 2 =
      ((m : ℝ) + 1) / 2 + (1 / 2) * ∑ k ∈ Finset.range (m + 1), Real.cos ((k : ℝ) * (2 * x)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.cos ((k : ℝ) * x) ^ 2)]
    simp_rw [hcos2, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    rw [← Finset.sum_div]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsum_eq]
  have hneg : -((m : ℝ) / 2) ≤ ∑ k ∈ Finset.range (m + 1), Real.cos ((k : ℝ) * (2 * x)) := by
    have := (abs_le.mp (le_trans hdir_abs hinv)).1
    exact this
  linarith

private noncomputable def fejer (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 2 * (1 - t) * Real.cos (u * t)

private lemma fejer_nonneg (u : ℝ) : 0 ≤ fejer u := by
  unfold fejer
  by_cases hu : u = 0
  · subst hu
    simp only [zero_mul, Real.cos_zero, mul_one]
    let F : ℝ → ℝ := fun t => 2 * t - t ^ 2
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (2 * (1 - t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert h1.sub h2 using 1; ring
    have hint : IntervalIntegrable (fun t : ℝ => 2 * (1 - t)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num [F]
  · let F : ℝ → ℝ := fun t => 2 * (1 - t) * Real.sin (u * t) / u - 2 * Real.cos (u * t) / u ^ 2
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (2 * (1 - t) * Real.cos (u * t)) t := by
      intro t _
      have hut : HasDerivAt (fun s : ℝ => u * s) u t := by
        simpa using (hasDerivAt_id t).const_mul u
      have hlin : HasDerivAt (fun s : ℝ => 2 * (1 - s)) (-2) t := by
        have hsub : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hmul := hsub.const_mul (2 : ℝ)
        convert hmul using 1
        ring
      have hpart1 : HasDerivAt (fun s : ℝ => 2 * (1 - s) * Real.sin (u * s) / u)
          ((-2 * Real.sin (u * t) + 2 * (1 - t) * (Real.cos (u * t) * u)) / u) t :=
        (hlin.mul hut.sin).div_const u
      have hpart2 : HasDerivAt (fun s : ℝ => 2 * Real.cos (u * s) / u ^ 2)
          ((2 * (-Real.sin (u * t) * u)) / u ^ 2) t :=
        (hut.cos.const_mul 2).div_const (u ^ 2)
      convert hpart1.sub hpart2 using 1
      field_simp [hu]
      ring
    have hint : IntervalIntegrable (fun t : ℝ => 2 * (1 - t) * Real.cos (u * t))
        MeasureTheory.volume 0 1 :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [F, sub_self, mul_zero, zero_mul, zero_div, sub_zero, mul_one, Real.sin_zero,
      Real.cos_zero]
    have hle : Real.cos u ≤ 1 := Real.cos_le_one u
    have hnum : 0 ≤ 2 * (1 - Real.cos u) := by linarith
    have heq : 0 - 2 * Real.cos u / u ^ 2 - (0 - 2 / u ^ 2) = 2 * (1 - Real.cos u) / u ^ 2 := by
      field_simp [hu]; ring
    rw [heq]
    exact div_nonneg hnum (sq_nonneg u)

private lemma fejer_ge_half_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : 1 / 2 ≤ fejer u := by
  unfold fejer
  have h1 : IntervalIntegrable (fun t : ℝ => 1 - t) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ => 2 * (1 - t) * Real.cos (u * t))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hle : ∫ t in (0 : ℝ)..1, (1 - t) ≤
      ∫ t in (0 : ℝ)..1, 2 * (1 - t) * Real.cos (u * t) := by
    refine intervalIntegral.integral_mono_on (by norm_num) h1 h2 fun t ht => ?_
    have hut : |u * t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [abs_nonneg u, ht.2]
    have hcos : 1 / 2 ≤ Real.cos (u * t) := by
      rw [← Real.cos_abs]
      exact cos_ge_half_on_unit (abs_nonneg _) hut
    nlinarith [ht.2]
  have heval : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    let F : ℝ → ℝ := fun t => t - t ^ 2 / 2
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 - t) t := by
      intro t _
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact (hasDerivAt_id t).sub hsq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h1]
    norm_num [F]
  linarith

private def bSign (b : Bool) : ℝ := if b then 1 else -1

private lemma sum_cos_signs (n : ℕ) :
    ∀ (α : ℝ) (β : Fin n → ℝ),
      ∑ eps : Fin n → Bool, Real.cos (α + ∑ k : Fin n, β k * bSign (eps k)) =
        (2 : ℝ) ^ n * Real.cos α * ∏ k : Fin n, Real.cos (β k) := by
  induction n with
  | zero =>
    intro α β
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [hcard, Finset.sum_singleton]
    simp
  | succ n ih =>
    intro α β
    let eqv : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨b, g⟩ => by ext <;> simp
        right_inv := fun f => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp eqv]
    rw [Fintype.sum_prod_type]
    simp only [eqv, Equiv.coe_fn_mk, Fintype.sum_bool]
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ g : Fin n → Bool,
        Real.cos (α + ∑ k : Fin (n + 1), β k * bSign (Fin.cons (α := fun _ => Bool) true g k)) +
        Real.cos (α + ∑ k : Fin (n + 1), β k * bSign (Fin.cons (α := fun _ => Bool) false g k)) =
        2 * Real.cos (β 0) * Real.cos (α + ∑ k : Fin n, β k.succ * bSign (g k)) := by
      intro g
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, bSign, ↓reduceIte, Bool.false_eq_true]
      set S := ∑ k : Fin n, β k.succ * (if g k = true then (1 : ℝ) else -1)
      have ha : α + (β 0 * 1 + S) = (α + S) + β 0 := by ring
      have hb : α + (β 0 * (-1) + S) = (α + S) - β 0 := by ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]
      ring
    simp_rw [hpair, ← Finset.mul_sum]
    rw [ih α (fun k => β k.succ), Fin.prod_univ_succ, pow_succ]
    ring

private lemma integral_exp_neg_sq_le (A : ℝ) (hA : 0 < A) :
    ∫ t in (0 : ℝ)..1, Real.exp (-(A * t ^ 2)) ≤ 2 / Real.sqrt A := by
  set δ : ℝ := min 1 (1 / Real.sqrt A)
  have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos (by norm_num) hsqA)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδinv : δ ≤ 1 / Real.sqrt A := min_le_right _ _
  have hint_full : Continuous (fun t : ℝ => Real.exp (-(A * t ^ 2))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_full.intervalIntegrable 0 δ) (hint_full.intervalIntegrable δ 1)]
  have hpart1 : ∫ t in (0 : ℝ)..δ, Real.exp (-(A * t ^ 2)) ≤ 1 / Real.sqrt A := by
    have hle : ∫ t in (0 : ℝ)..δ, Real.exp (-(A * t ^ 2)) ≤ ∫ _t in (0 : ℝ)..δ, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hδpos.le
        (hint_full.intervalIntegrable 0 δ) (continuous_const.intervalIntegrable 0 δ) fun t _ => ?_
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg t]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    linarith
  have hpart2 : ∫ t in δ..1, Real.exp (-(A * t ^ 2)) ≤ 1 / Real.sqrt A := by
    by_cases hδeq : δ = 1
    · rw [hδeq, intervalIntegral.integral_same]
      positivity
    · have hδlt : δ < 1 := lt_of_le_of_ne hδ1 hδeq
      have hδeq_inv : δ = 1 / Real.sqrt A := by
        dsimp only [δ] at hδlt ⊢
        rw [min_eq_right_iff]
        by_contra hgt
        push Not at hgt
        rw [min_eq_left hgt.le] at hδlt
        linarith
      have hcont_inv : ContinuousOn (fun t : ℝ => 1 / (A * t ^ 2)) (Set.uIcc δ 1) := by
        rw [Set.uIcc_of_le hδ1]
        refine continuousOn_const.div (continuousOn_const.mul (continuous_pow 2).continuousOn) ?_
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le hδpos ht.1
        exact mul_ne_zero hA.ne' (pow_ne_zero 2 htpos.ne')
      have hle : ∫ t in δ..1, Real.exp (-(A * t ^ 2)) ≤
          ∫ t in δ..1, 1 / (A * t ^ 2) := by
        refine intervalIntegral.integral_mono_on hδ1
          (hint_full.intervalIntegrable δ 1) hcont_inv.intervalIntegrable fun t ht => ?_
        have htpos : 0 < t := lt_of_lt_of_le hδpos ht.1
        have hpos : 0 < A * t ^ 2 := by positivity
        have hexp : A * t ^ 2 ≤ Real.exp (A * t ^ 2) := by
          linarith [Real.add_one_le_exp (A * t ^ 2)]
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le hpos hexp
      have heval : ∫ t in δ..1, 1 / (A * t ^ 2) = 1 / (A * δ) - 1 / A := by
        let F : ℝ → ℝ := fun t => -(1 / (A * t))
        have hd : ∀ t ∈ Set.uIcc δ 1, HasDerivAt F (1 / (A * t ^ 2)) t := by
          intro t ht
          rw [Set.uIcc_of_le hδ1] at ht
          have htne : t ≠ 0 := (lt_of_lt_of_le hδpos ht.1).ne'
          have hAne : A ≠ 0 := hA.ne'
          have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htne
          have hF : F = fun s : ℝ => (-A⁻¹) * s⁻¹ := by
            funext s; simp only [F]; ring
          rw [hF]
          convert hinv.const_mul (-A⁻¹) using 1
          field_simp [hAne, htne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable]
        simp only [F, mul_one]
        ring
      have hbound : 1 / (A * δ) - 1 / A ≤ 1 / Real.sqrt A := by
        rw [hδeq_inv]
        have h1 : 1 / (A * (1 / Real.sqrt A)) = 1 / Real.sqrt A := by
          have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
          field_simp [hA.ne', hsqA.ne']
          linarith
        rw [h1]
        have : 0 < 1 / A := div_pos (by norm_num) hA
        linarith
      linarith
  have h2sum : 1 / Real.sqrt A + 1 / Real.sqrt A = 2 / Real.sqrt A := by ring
  linarith

private lemma esseen_point_bound (m : ℕ) (x : ℝ) (hm : 2 ≤ m)
    (hx1 : 8 / (m : ℝ) ≤ x) (hx2 : x ≤ Real.pi - 8 / (m : ℝ)) :
    (∑ eps : Fin (m + 1) → Bool, if |envFn m eps x| ≤ 1 then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (m + 1) * (256 / (x * Real.sqrt m)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h8m : (0 : ℝ) < 8 / (m : ℝ) := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le h8m hx1
  have hxhalf : x / 2 ≤ Real.pi / 2 := by linarith
  have hsin_lb : x / 8 ≤ Real.sin (x / 2) := by
    have := sin_ge_quarter_on_half_pi (by positivity) hxhalf
    linarith
  have hsinpos : 0 < Real.sin (x / 2) := lt_of_lt_of_le (by positivity) hsin_lb
  have hsinle1 : Real.sin (x / 2) ≤ 1 := Real.sin_le_one _
  set R : ℝ := 1 / (2 * Real.sin (x / 2))
  have hRpos : 0 < R := by positivity
  have hRinv : 1 / R = 2 * Real.sin (x / 2) := by
    dsimp only [R]; field_simp [hsinpos.ne']
  let c : Fin (m + 1) → ℝ := fun k => Real.cos ((k.1 : ℝ) * x) / 2
  let a : ℝ := (∑ k : Fin (m + 1), c k) - 1 / 2
  have hg_rewrite : ∀ eps : Fin (m + 1) → Bool,
      gPoly m eps x - 1 / 2 = a + ∑ k : Fin (m + 1), c k * bSign (eps k) := by
    intro eps
    simp only [gPoly, a, c, bSign]
    have hsum : ∑ k : Fin (m + 1), (if eps k = true then Real.cos ((k.1 : ℝ) * x) else 0) =
        ∑ k : Fin (m + 1), (Real.cos ((k.1 : ℝ) * x) / 2 +
          Real.cos ((k.1 : ℝ) * x) / 2 * (if eps k = true then (1 : ℝ) else -1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : eps k = true <;> simp [hk]
    rw [hsum, Finset.sum_add_distrib]
    ring
  have hind : ∀ eps : Fin (m + 1) → Bool,
      (if |envFn m eps x| ≤ 1 then (1 : ℝ) else 0) ≤
        2 * fejer ((a + ∑ k : Fin (m + 1), c k * bSign (eps k)) / R) := by
    intro eps
    by_cases hle : |envFn m eps x| ≤ 1
    · simp only [hle, ↓reduceIte]
      have habs : |(a + ∑ k : Fin (m + 1), c k * bSign (eps k)) / R| ≤ 1 := by
        rw [← hg_rewrite eps, div_eq_mul_inv, ← one_div, hRinv, abs_mul,
          abs_of_pos (by linarith : 0 < 2 * Real.sin (x / 2))]
        simpa [envFn, abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.sin (x / 2)),
          mul_comm] using hle
      linarith [fejer_ge_half_of_abs_le_one habs]
    · simp only [hle, ↓reduceIte]
      linarith [fejer_nonneg ((a + ∑ k : Fin (m + 1), c k * bSign (eps k)) / R)]
  have hsum_le : (∑ eps : Fin (m + 1) → Bool, if |envFn m eps x| ≤ 1 then (1 : ℝ) else 0) ≤
      2 * ∫ t in (0 : ℝ)..1,
        2 * (1 - t) * ∑ eps : Fin (m + 1) → Bool,
          Real.cos (t * a / R + ∑ k : Fin (m + 1), (t * c k / R) * bSign (eps k)) := by
    calc (∑ eps : Fin (m + 1) → Bool, if |envFn m eps x| ≤ 1 then (1 : ℝ) else 0)
        ≤ ∑ eps : Fin (m + 1) → Bool,
            2 * fejer ((a + ∑ k : Fin (m + 1), c k * bSign (eps k)) / R) :=
          Finset.sum_le_sum fun eps _ => hind eps
      _ = 2 * ∑ eps : Fin (m + 1) → Bool,
            ∫ t in (0 : ℝ)..1,
              2 * (1 - t) * Real.cos (((a + ∑ k : Fin (m + 1), c k * bSign (eps k)) / R) * t) := by
          rw [← Finset.mul_sum]; rfl
      _ = 2 * ∫ t in (0 : ℝ)..1, ∑ eps : Fin (m + 1) → Bool,
            2 * (1 - t) * Real.cos (((a + ∑ k : Fin (m + 1), c k * bSign (eps k)) / R) * t) := by
          rw [integral_finset_sum']
          intro eps _
          exact ((continuous_const.mul (continuous_const.sub continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      _ = 2 * ∫ t in (0 : ℝ)..1,
            2 * (1 - t) * ∑ eps : Fin (m + 1) → Bool,
              Real.cos (t * a / R + ∑ k : Fin (m + 1), (t * c k / R) * bSign (eps k)) := by
          congr 1
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun eps _ => ?_
          congr 2
          rw [add_div, add_mul, Finset.sum_div, Finset.sum_mul]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun k _ => by ring
  set A : ℝ := (m : ℝ) * Real.sin (x / 2) ^ 2 / 16
  have hApos : 0 < A := by positivity
  have hsum_eq :
      ∫ t in (0 : ℝ)..1,
        2 * (1 - t) * ∑ eps : Fin (m + 1) → Bool,
          Real.cos (t * a / R + ∑ k : Fin (m + 1), (t * c k / R) * bSign (eps k)) =
      ∫ t in (0 : ℝ)..1,
        2 * (1 - t) * ((2 : ℝ) ^ (m + 1) * Real.cos (t * a / R) *
          ∏ k : Fin (m + 1), Real.cos (t * c k / R)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [sum_cos_signs (m + 1) (t * a / R) (fun k => t * c k / R)]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * (1 - t) * ((2 : ℝ) ^ (m + 1) * Real.cos (t * a / R) *
          ∏ k : Fin (m + 1), Real.cos (t * c k / R)) ≤
        2 * (2 : ℝ) ^ (m + 1) * Real.exp (-(A * t ^ 2)) := by
    intro t ht
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
    have hprod : |Real.cos (t * a / R) * ∏ k : Fin (m + 1), Real.cos (t * c k / R)| ≤
        Real.exp (-(A * t ^ 2)) := by
      rw [abs_mul, Finset.abs_prod]
      have hcos1 : |Real.cos (t * a / R)| ≤ 1 := Real.abs_cos_le_one _
      have hterm : ∀ k : Fin (m + 1),
          |Real.cos (t * c k / R)| ≤ Real.exp (-((t * c k / R) ^ 2 / 4)) := by
        intro k
        refine abs_cos_le_exp_neg_sq_div_four ?_
        have hval : t * c k / R = t * Real.cos ((k.1 : ℝ) * x) * Real.sin (x / 2) := by
          dsimp only [c]
          rw [div_eq_mul_inv, ← one_div, hRinv]; ring
        rw [hval, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos hsinpos]
        have h1 : t * |Real.cos ((k.1 : ℝ) * x)| ≤ 1 := by
          nlinarith [ht.1, ht.2, Real.abs_cos_le_one ((k.1 : ℝ) * x),
            abs_nonneg (Real.cos ((k.1 : ℝ) * x))]
        nlinarith [hsinle1, hsinpos]
      have hprod_le : ∏ k : Fin (m + 1), |Real.cos (t * c k / R)| ≤
          ∏ k : Fin (m + 1), Real.exp (-((t * c k / R) ^ 2 / 4)) := by
        gcongr with k _
        exact hterm k
      rw [← Real.exp_sum] at hprod_le
      have hexp_le : ∑ k : Fin (m + 1), -((t * c k / R) ^ 2 / 4) ≤ -(A * t ^ 2) := by
        have hsum_c : ∑ k : Fin (m + 1), (t * c k / R) ^ 2 / 4 =
            (t ^ 2 * Real.sin (x / 2) ^ 2 / 4) *
              ∑ k : Fin (m + 1), Real.cos ((k.1 : ℝ) * x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hval : t * c k / R = t * Real.cos ((k.1 : ℝ) * x) * Real.sin (x / 2) := by
            dsimp only [c]
            rw [div_eq_mul_inv, ← one_div, hRinv]; ring
          rw [hval]; ring
        rw [Finset.sum_neg_distrib, hsum_c]
        have hvar := sum_cos_sq_ge m x hm hx1 hx2
        have hfac : 0 ≤ t ^ 2 * Real.sin (x / 2) ^ 2 / 4 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hvar hfac
        have hAeq : (t ^ 2 * Real.sin (x / 2) ^ 2 / 4) * ((m : ℝ) / 4) = A * t ^ 2 := by
          dsimp only [A]; ring
        linarith
      calc |Real.cos (t * a / R)| * ∏ k : Fin (m + 1), |Real.cos (t * c k / R)|
          ≤ 1 * ∏ k : Fin (m + 1), |Real.cos (t * c k / R)| :=
            mul_le_mul_of_nonneg_right hcos1 (Finset.prod_nonneg fun k _ => abs_nonneg _)
        _ = ∏ k : Fin (m + 1), |Real.cos (t * c k / R)| := one_mul _
        _ ≤ Real.exp (∑ k : Fin (m + 1), -((t * c k / R) ^ 2 / 4)) := hprod_le
        _ ≤ Real.exp (-(A * t ^ 2)) := Real.exp_le_exp.mpr hexp_le
    have hval_le : Real.cos (t * a / R) * ∏ k : Fin (m + 1), Real.cos (t * c k / R) ≤
        Real.exp (-(A * t ^ 2)) := le_trans (le_abs_self _) hprod
    have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
    calc 2 * (1 - t) * ((2 : ℝ) ^ (m + 1) * Real.cos (t * a / R) *
            ∏ k : Fin (m + 1), Real.cos (t * c k / R))
        = (2 * (1 - t) * (2 : ℝ) ^ (m + 1)) *
            (Real.cos (t * a / R) * ∏ k : Fin (m + 1), Real.cos (t * c k / R)) := by ring
      _ ≤ (2 * (1 - t) * (2 : ℝ) ^ (m + 1)) * Real.exp (-(A * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hval_le (by positivity)
      _ ≤ (2 * 1 * (2 : ℝ) ^ (m + 1)) * Real.exp (-(A * t ^ 2)) := by
          gcongr
      _ = 2 * (2 : ℝ) ^ (m + 1) * Real.exp (-(A * t ^ 2)) := by ring
  have hint_lhs : IntervalIntegrable (fun t : ℝ =>
      2 * (1 - t) * ((2 : ℝ) ^ (m + 1) * Real.cos (t * a / R) *
        ∏ k : Fin (m + 1), Real.cos (t * c k / R)))
      MeasureTheory.volume 0 1 := by
    refine ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      ((continuous_const.mul (Real.continuous_cos.comp
        ((continuous_id.mul continuous_const).div_const R))).mul
        (continuous_finset_prod' Finset.univ (fun k t => Real.cos (t * c k / R)) fun k _ =>
          Real.continuous_cos.comp
            ((continuous_id.mul continuous_const).div_const R)))).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => 2 * (2 : ℝ) ^ (m + 1) * Real.exp (-(A * t ^ 2)))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)).neg)).intervalIntegrable 0 1
  have hint_le := intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hgauss := integral_exp_neg_sq_le A hApos
  have hsqrtA : Real.sqrt A = Real.sqrt m * Real.sin (x / 2) / 4 := by
    dsimp only [A]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hmpos.le,
      Real.sqrt_sq hsinpos.le, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfinal : 2 * (2 * (2 : ℝ) ^ (m + 1) * (2 / Real.sqrt A)) ≤
      (2 : ℝ) ^ (m + 1) * (256 / (x * Real.sqrt m)) := by
    rw [hsqrtA]
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    have h1 : 2 * (2 * (2 : ℝ) ^ (m + 1) * (2 / (Real.sqrt m * Real.sin (x / 2) / 4))) =
        (2 : ℝ) ^ (m + 1) * (32 / (Real.sin (x / 2) * Real.sqrt m)) := by
      field_simp [hsm.ne', hsinpos.ne']; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsin_lb, hsm]
  calc (∑ eps : Fin (m + 1) → Bool, if |envFn m eps x| ≤ 1 then (1 : ℝ) else 0)
      ≤ 2 * ∫ t in (0 : ℝ)..1,
          2 * (1 - t) * ∑ eps : Fin (m + 1) → Bool,
            Real.cos (t * a / R + ∑ k : Fin (m + 1), (t * c k / R) * bSign (eps k)) := hsum_le
    _ = 2 * ∫ t in (0 : ℝ)..1,
          2 * (1 - t) * ((2 : ℝ) ^ (m + 1) * Real.cos (t * a / R) *
            ∏ k : Fin (m + 1), Real.cos (t * c k / R)) := by rw [hsum_eq]
    _ ≤ 2 * (2 * (2 : ℝ) ^ (m + 1) * ∫ t in (0 : ℝ)..1, Real.exp (-(A * t ^ 2))) :=
        mul_le_mul_of_nonneg_left hint_le (by norm_num)
    _ ≤ 2 * (2 * (2 : ℝ) ^ (m + 1) * (2 / Real.sqrt A)) := by
        gcongr
    _ ≤ (2 : ℝ) ^ (m + 1) * (256 / (x * Real.sqrt m)) := hfinal

private lemma harmonic_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hIcc : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k' + 2 ∉ Finset.Icc 1 (k' + 1) := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((k' + 2 : ℕ) : ℝ) ≤
          Real.log ((k' + 2 : ℕ) : ℝ) - Real.log ((k' + 1 : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
        have hp2 : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hp1 hp2)
        rw [Real.log_div hp1.ne' hp2.ne'] at hlog
        have hsub : ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) - 1 =
            -(1 / ((k' + 2 : ℕ) : ℝ)) := by
          field_simp [hp2.ne']; push_cast; ring
        linarith
      linarith [ih hk1]

private lemma exists_le_avg {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ)
    (h : ∑ i : ι, f i ≤ (Fintype.card ι : ℝ) * B) : ∃ i : ι, f i ≤ B := by
  by_contra hlt
  push Not at hlt
  have hsum : (Fintype.card ι : ℝ) * B < ∑ i : ι, f i := by
    calc (Fintype.card ι : ℝ) * B = ∑ _i : ι, B := by simp [Finset.sum_const]
      _ < ∑ i : ι, f i := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
  linarith

private lemma large_N_construction (N m : ℕ) (hN : 2 ^ 60 ≤ N) (hm3 : 3 ≤ m)
    (hmN : 4 * (m + 1) ≤ N) (hdom : 192 * ((m : ℝ) + 1) ^ 5 ≤ (N : ℝ) ^ 4) :
    ∃ A : Finset ℕ, A.card = N ∧ (zeroSet A).Finite ∧
      ((zeroSet A).ncard : ℝ) ≤
        10 * (128 * (N : ℝ) / (m : ℝ) + 16 * (m : ℝ) + 12 +
          4096 * (N : ℝ) * Real.log N / Real.sqrt m) := by
  have hm2 : 2 ≤ m := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  set L : ℝ := 1 / (8 * (N : ℝ))
  have hLpos : 0 < L := by positivity
  set K : ℕ := 26 * N
  let Jint : Finset ℕ := (Finset.range K).filter (fun j =>
    8 / (m : ℝ) ≤ (j : ℝ) * L ∧ (j : ℝ) * L ≤ Real.pi - 8 / (m : ℝ))
  let badCount : (Fin (m + 1) → Bool) → ℝ := fun eps =>
    ∑ j ∈ Jint, if |envFn m eps ((j : ℝ) * L)| ≤ 1 then (1 : ℝ) else 0
  have havg : ∑ eps : Fin (m + 1) → Bool, badCount eps ≤
      (Fintype.card (Fin (m + 1) → Bool) : ℝ) *
        (4096 * (N : ℝ) * Real.log N / Real.sqrt m) := by
    simp only [badCount]
    rw [Finset.sum_comm]
    have hcard_eps : (Fintype.card (Fin (m + 1) → Bool) : ℝ) = (2 : ℝ) ^ (m + 1) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hcard_eps]
    have hterm : ∀ j ∈ Jint,
        (∑ eps : Fin (m + 1) → Bool, if |envFn m eps ((j : ℝ) * L)| ≤ 1 then (1 : ℝ) else 0) ≤
          (2 : ℝ) ^ (m + 1) * (2048 * (N : ℝ) / Real.sqrt m) * ((1 : ℝ) / (j : ℝ)) := by
      intro j hj
      have hjf := (Finset.mem_filter.mp hj).2
      have hb := esseen_point_bound m ((j : ℝ) * L) hm2 hjf.1 hjf.2
      have hjpos : (0 : ℝ) < (j : ℝ) := by
        have : 0 < (j : ℝ) * L := lt_of_lt_of_le (by positivity) hjf.1
        nlinarith
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
      have heq : 256 / ((j : ℝ) * L * Real.sqrt m) =
          (2048 * (N : ℝ) / Real.sqrt m) * (1 / (j : ℝ)) := by
        dsimp only [L]
        field_simp [hNpos.ne', hjpos.ne', hsm.ne']
        ring
      rw [heq] at hb
      linarith
    have hJsub : Jint ⊆ Finset.Icc 1 K := by
      intro j hj
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hjf := (Finset.mem_filter.mp hj).2
      have hjpos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0] at hjf
        have hpos : (0 : ℝ) < 8 / (m : ℝ) := by positivity
        simp only [Nat.cast_zero, zero_mul] at hjf
        linarith
      exact Finset.mem_Icc.mpr ⟨hjpos, hjr.le⟩
    have hharm : ∑ j ∈ Jint, ((1 : ℝ) / (j : ℝ)) ≤ 2 * Real.log N := by
      have hsub_le : ∑ j ∈ Jint, ((1 : ℝ) / (j : ℝ)) ≤
          ∑ j ∈ Finset.Icc 1 K, ((1 : ℝ) / (j : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => by positivity)
      have hh := harmonic_le_one_add_log K (by omega)
      have hlogK : 1 + Real.log K ≤ 2 * Real.log N := by
        have hKcast : (K : ℝ) = 26 * (N : ℝ) := by exact_mod_cast rfl
        rw [hKcast, Real.log_mul (by norm_num) hNpos.ne']
        have hlog26 : Real.log 26 ≤ 4 := by
          have h26 : (26 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
          have h1 : Real.log 26 ≤ Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
            Real.log_le_log (by norm_num) h26
          rw [Real.log_pow] at h1
          have h2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
          push_cast at h1
          linarith
        have hlogN : 40 ≤ Real.log N := by
          have hN2 : ((2 : ℝ) ^ (60 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
          have h1 := Real.log_le_log (by positivity) hN2
          rw [Real.log_pow] at h1
          have h2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
          push_cast at h1
          linarith
        linarith
      linarith
    calc (∑ j ∈ Jint,
            ∑ eps : Fin (m + 1) → Bool, if |envFn m eps ((j : ℝ) * L)| ≤ 1 then (1 : ℝ) else 0)
        ≤ ∑ j ∈ Jint, (2 : ℝ) ^ (m + 1) * (2048 * (N : ℝ) / Real.sqrt m) *
            ((1 : ℝ) / (j : ℝ)) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ (m + 1) * (2048 * (N : ℝ) / Real.sqrt m) *
            ∑ j ∈ Jint, ((1 : ℝ) / (j : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (m + 1) * (2048 * (N : ℝ) / Real.sqrt m) * (2 * Real.log N) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (2 : ℝ) ^ (m + 1) * (4096 * (N : ℝ) * Real.log N / Real.sqrt m) := by ring
  obtain ⟨eps, heps⟩ := exists_le_avg badCount _ havg
  let E : Finset ℕ :=
    ((Finset.univ : Finset (Fin (m + 1))).filter (fun k => eps k = true)).image Fin.val
  have hEsub : E ⊆ Finset.range (m + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr i.2
  have hEcard : E.card ≤ m + 1 := by
    calc E.card ≤ (Finset.range (m + 1)).card := Finset.card_le_card hEsub
      _ = m + 1 := Finset.card_range _
  set n : ℕ := N + E.card - 1
  have hEsub_n : E ⊆ Finset.range (n + 1) :=
    Finset.Subset.trans hEsub (Finset.range_mono (by omega))
  let A : Finset ℕ := Finset.range (n + 1) \ E
  have hAcard : A.card = N := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEsub_n, Finset.card_range]
    omega
  have hcosA : ∀ x : ℝ,
      2 * Real.sin (x / 2) * cosSum A x = hDeriv n m eps 0 x := by
    intro x
    have hsplit : cosSum A x + cosSum E x = ∑ k ∈ Finset.range (n + 1), Real.cos ((k : ℝ) * x) := by
      unfold cosSum
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hEsub_n]
    have hEsum : cosSum E x = gPoly m eps x := by
      unfold cosSum gPoly
      dsimp only [E]
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext h), Finset.sum_filter]
    have hdir := dirichlet_mul_sin n x
    have h0 := hDeriv_zero_eq n m eps x
    unfold envFn at h0
    have hmul : 2 * Real.sin (x / 2) * (cosSum A x + gPoly m eps x) =
        2 * Real.sin (x / 2) * ∑ k ∈ Finset.range (n + 1), Real.cos ((k : ℝ) * x) := by
      rw [← hEsum, hsplit]
    linarith
  have hhmw : ((m : ℝ) + 1) ≤ (n : ℝ) + 1 / 2 := by
    have : m + 1 ≤ n := by omega
    have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hdom_n : 12 * ((m : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 1 / 2) ^ 4 := by
    have hN2 : (N : ℝ) / 2 ≤ (n : ℝ) + 1 / 2 := by
      have : N ≤ n + 1 := by omega
      have : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hpow : ((N : ℝ) / 2) ^ 4 ≤ ((n : ℝ) + 1 / 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hN2 4
    linarith [show ((N : ℝ) / 2) ^ 4 = (N : ℝ) ^ 4 / 16 by ring]
  have hba : ((n : ℝ) + 1 / 2) * L ≤ 1 / 4 := by
    have hn2N : (n : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) := by
      have : n + 1 ≤ 2 * N := by omega
      have : (n : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast this
      linarith
    have hmul : ((n : ℝ) + 1 / 2) * L ≤ (2 * (N : ℝ)) * L :=
      mul_le_mul_of_nonneg_right hn2N hLpos.le
    have h2NL : (2 * (N : ℝ)) * L = 1 / 4 := by
      dsimp only [L]; field_simp [hNpos.ne']; ring
    linarith
  classical
  let Z : Set ℝ := halfZeroSet A
  let Jedge : Finset ℕ := (Finset.range K).filter (fun j =>
    ((j : ℝ) * L < 8 / (m : ℝ)) ∨ (Real.pi - 8 / (m : ℝ) < (j : ℝ) * L ∧ (j : ℝ) * L ≤ Real.pi))
  let Jbad : Finset ℕ := Jint.filter (fun j => |envFn m eps ((j : ℝ) * L)| ≤ 1)
  let Jcross : Finset ℕ := Jint.filter (fun j =>
    1 < |envFn m eps ((j : ℝ) * L)| ∧
      ∃ z ∈ Z, z ∈ Set.Icc ((j : ℝ) * L) (((j + 1 : ℕ) : ℝ) * L))
  have hcover : Z ⊆ ⋃ j ∈ (Jedge ∪ Jbad ∪ Jcross),
      {x ∈ Set.Icc ((j : ℝ) * L) (((j + 1 : ℕ) : ℝ) * L) | hDeriv n m eps 0 x = 0} := by
    intro z hz
    have hz0 : 0 < z := hz.1
    have hzpi : z ≤ Real.pi := hz.2.1
    have hz_h : hDeriv n m eps 0 z = 0 := by
      rw [← hcosA z, hz.2.2, mul_zero]
    set j : ℕ := Nat.floor (z / L)
    have hj_le : (j : ℝ) * L ≤ z := by
      have := Nat.floor_le (div_nonneg hz0.le hLpos.le)
      exact (le_div_iff₀ hLpos).mp this
    have hj_lt : z ≤ ((j + 1 : ℕ) : ℝ) * L := by
      have := (Nat.lt_floor_add_one (z / L)).le
      push_cast
      exact (div_le_iff₀ hLpos).mp this
    have hjK : j < K := by
      have hKL : (K : ℝ) * L = 26 / 8 := by
        have hKcast : (K : ℝ) = 26 * (N : ℝ) := by exact_mod_cast rfl
        rw [hKcast]; dsimp only [L]; field_simp [hNpos.ne']
      have hjreal : (j : ℝ) < (K : ℝ) := by
        have hpi : Real.pi < 26 / 8 := by linarith [Real.pi_lt_d2]
        have : (j : ℝ) * L < (K : ℝ) * L := by linarith
        exact lt_of_mul_lt_mul_right this hLpos.le
      exact_mod_cast hjreal
    have hj_mem : j ∈ Jedge ∪ Jbad ∪ Jcross := by
      by_cases h1 : (j : ℝ) * L < 8 / (m : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, Or.inl h1⟩))
      · by_cases h2 : Real.pi - 8 / (m : ℝ) < (j : ℝ) * L
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, Or.inr ⟨h2, le_trans hj_le hzpi⟩⟩))
        · push Not at h1 h2
          have hjint : j ∈ Jint := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, h1, h2⟩
          by_cases h3 : |envFn m eps ((j : ℝ) * L)| ≤ 1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hjint, h3⟩))
          · push Not at h3
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hjint, h3, ⟨z, hz, hj_le, hj_lt⟩⟩)
    exact Set.mem_biUnion hj_mem ⟨⟨hj_le, hj_lt⟩, hz_h⟩
  have hpiece : ∀ j : ℕ,
      ({x ∈ Set.Icc ((j : ℝ) * L) (((j + 1 : ℕ) : ℝ) * L) | hDeriv n m eps 0 x = 0}).Finite ∧
      ({x ∈ Set.Icc ((j : ℝ) * L) (((j + 1 : ℕ) : ℝ) * L) | hDeriv n m eps 0 x = 0}).ncard ≤ 5 := by
    intro j
    refine hDeriv_zeros_le_five n m eps ((j : ℝ) * L) (((j + 1 : ℕ) : ℝ) * L) hhmw hdom_n ?_
    have hdiff : ((j + 1 : ℕ) : ℝ) * L - (j : ℝ) * L = L := by push_cast; ring
    rw [hdiff]; exact hba
  have hZfin : Z.Finite := by
    refine (Set.Finite.biUnion (Jedge ∪ Jbad ∪ Jcross).finite_toSet
      (fun j _ => (hpiece j).1)).subset hcover
  have hZcard : Z.ncard ≤ 5 * (Jedge.card + Jbad.card + Jcross.card) := by
    have hbi : ∀ U : Finset ℕ,
        (⋃ j ∈ U, {x ∈ Set.Icc ((j : ℝ) * L) (((j + 1 : ℕ) : ℝ) * L) |
          hDeriv n m eps 0 x = 0}).ncard ≤ 5 * U.card := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
        have h1 := Set.ncard_union_le
          {x ∈ Set.Icc ((a : ℝ) * L) (((a + 1 : ℕ) : ℝ) * L) | hDeriv n m eps 0 x = 0}
          (⋃ j ∈ s, {x ∈ Set.Icc ((j : ℝ) * L) (((j + 1 : ℕ) : ℝ) * L) | hDeriv n m eps 0 x = 0})
        have h2 := (hpiece a).2
        omega
    have hle1 : Z.ncard ≤ (⋃ j ∈ (Jedge ∪ Jbad ∪ Jcross),
        {x ∈ Set.Icc ((j : ℝ) * L) (((j + 1 : ℕ) : ℝ) * L) | hDeriv n m eps 0 x = 0}).ncard :=
      Set.ncard_le_ncard hcover
        (Set.Finite.biUnion (Jedge ∪ Jbad ∪ Jcross).finite_toSet (fun j _ => (hpiece j).1))
    have hle2 := hbi (Jedge ∪ Jbad ∪ Jcross)
    have hle3 : (Jedge ∪ Jbad ∪ Jcross).card ≤ Jedge.card + Jbad.card + Jcross.card := by
      calc (Jedge ∪ Jbad ∪ Jcross).card
          ≤ (Jedge ∪ Jbad).card + Jcross.card := Finset.card_union_le _ _
        _ ≤ Jedge.card + Jbad.card + Jcross.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    omega
  have hJedge : (Jedge.card : ℝ) ≤ 128 * (N : ℝ) / (m : ℝ) + 4 := by
    let E1 : Finset ℕ := (Finset.range K).filter (fun j : ℕ => (j : ℝ) * L < 8 / (m : ℝ))
    let E2 : Finset ℕ := (Finset.range K).filter (fun j : ℕ =>
      Real.pi - 8 / (m : ℝ) < (j : ℝ) * L ∧ (j : ℝ) * L ≤ Real.pi)
    have hsub : Jedge ⊆ E1 ∪ E2 := by
      intro j hj
      rcases (Finset.mem_filter.mp hj) with ⟨hjr, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjr, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjr, h2⟩)
    have hE1 : (E1.card : ℝ) ≤ 64 * (N : ℝ) / (m : ℝ) + 1 := by
      set M1 := Nat.floor (64 * (N : ℝ) / (m : ℝ)) + 1
      have hsub1 : E1 ⊆ Finset.range M1 := by
        intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        have hjlt : (j : ℝ) < 64 * (N : ℝ) / (m : ℝ) := by
          have : (j : ℝ) * (1 / (8 * (N : ℝ))) < 8 / (m : ℝ) := hlt
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) hmpos] at this
          rw [lt_div_iff₀ hmpos]
          linarith
        have : j < M1 := by
          have hfl := Nat.lt_floor_add_one (64 * (N : ℝ) / (m : ℝ))
          have : (j : ℝ) < (M1 : ℝ) := by push_cast [M1]; linarith
          exact_mod_cast this
        exact Finset.mem_range.mpr this
      have hc : E1.card ≤ M1 := by
        simpa [Finset.card_range] using Finset.card_le_card hsub1
      have hcR : (E1.card : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hc
      have hfl : (Nat.floor (64 * (N : ℝ) / (m : ℝ)) : ℝ) ≤ 64 * (N : ℝ) / (m : ℝ) :=
        Nat.floor_le (by positivity)
      push_cast [M1] at hcR
      linarith
    have hE2 : (E2.card : ℝ) ≤ 64 * (N : ℝ) / (m : ℝ) + 2 := by
      set lo := Nat.floor ((Real.pi - 8 / (m : ℝ)) / L)
      set hi := Nat.floor (Real.pi / L)
      have hsub2 : E2 ⊆ Finset.Icc lo hi := by
        intro j hj
        have hcond := (Finset.mem_filter.mp hj).2
        have hlo : lo ≤ j := by
          have h1 : (Real.pi - 8 / (m : ℝ)) / L < (j : ℝ) := (div_lt_iff₀ hLpos).mpr hcond.1
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hm3R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          have h83 : 8 / (m : ℝ) ≤ 8 / 3 := by
            rw [div_le_div_iff₀ hmpos (by norm_num : (0 : ℝ) < 3)]; linarith
          have h2 : (lo : ℝ) ≤ (Real.pi - 8 / (m : ℝ)) / L :=
            Nat.floor_le (div_nonneg (by linarith) hLpos.le)
          have : (lo : ℝ) < (j : ℝ) := lt_of_le_of_lt h2 h1
          exact le_of_lt (by exact_mod_cast this)
        have hhi : j ≤ hi := by
          have h1 : (j : ℝ) ≤ Real.pi / L := (le_div_iff₀ hLpos).mpr hcond.2
          exact Nat.le_floor h1
        exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
      have hc : E2.card ≤ hi + 1 - lo := by
        have := Finset.card_le_card hsub2
        rwa [Nat.card_Icc] at this
      have hlo_ge : (Real.pi - 8 / (m : ℝ)) / L - 1 ≤ (lo : ℝ) := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hm3R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        have h83 : 8 / (m : ℝ) ≤ 8 / 3 := by
          rw [div_le_div_iff₀ hmpos (by norm_num : (0 : ℝ) < 3)]; linarith
        linarith [Nat.sub_one_lt_floor ((Real.pi - 8 / (m : ℝ)) / L)]
      have hhi_le : (hi : ℝ) ≤ Real.pi / L := Nat.floor_le (div_nonneg Real.pi_pos.le hLpos.le)
      have hdiff : (hi : ℝ) + 1 - (lo : ℝ) ≤ 64 * (N : ℝ) / (m : ℝ) + 2 := by
        have hcalc : Real.pi / L - (Real.pi - 8 / (m : ℝ)) / L = 64 * (N : ℝ) / (m : ℝ) := by
          dsimp only [L]; field_simp [hNpos.ne', hmpos.ne']; ring
        linarith
      by_cases hle : lo ≤ hi + 1
      · have hcR : (E2.card : ℝ) ≤ (hi : ℝ) + 1 - (lo : ℝ) := by
          have h1 : (E2.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hc
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at h1
          exact h1
        linarith
      · have h0 : hi + 1 - lo = 0 := by omega
        rw [h0] at hc
        have : E2.card = 0 := by omega
        rw [this]; simp only [Nat.cast_zero]; positivity
    have hcard_u : Jedge.card ≤ E1.card + E2.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le E1 E2)
    have hcard_uR : (Jedge.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by exact_mod_cast hcard_u
    have h128 : 64 * (N : ℝ) / (m : ℝ) + 64 * (N : ℝ) / (m : ℝ) =
        128 * (N : ℝ) / (m : ℝ) := by ring
    linarith
  have hJbad : (Jbad.card : ℝ) ≤ 4096 * (N : ℝ) * Real.log N / Real.sqrt m := by
    have heq : (Jbad.card : ℝ) = badCount eps := by
      dsimp only [Jbad, badCount]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [heq]; exact heps
  have hJcross : (Jcross.card : ℝ) ≤ 16 * (m : ℝ) + 8 := by
    let S1 := {x ∈ Set.Icc (0 : ℝ) Real.pi | envFn m eps x = 1}
    let S2 := {x ∈ Set.Icc (0 : ℝ) Real.pi | envFn m eps x = -1}
    have hS1 := env_crossing_card_bound m eps 1 (by norm_num)
    have hS2 := env_crossing_card_bound m eps (-1) (by norm_num)
    have hSunion_fin : (S1 ∪ S2).Finite := hS1.1.union hS2.1
    have hex_w : ∀ j ∈ Jcross, ∃ w ∈ S1 ∪ S2,
        (j : ℝ) * L ≤ w ∧ w ≤ ((j + 1 : ℕ) : ℝ) * L := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjint, hgt1, z, hzZ, hjl, hju⟩
      have hj0 : (0 : ℝ) ≤ (j : ℝ) * L := by positivity
      have hz_env : |envFn m eps z| ≤ 1 := by
        have h0 : hDeriv n m eps 0 z = 0 := by rw [← hcosA z, hzZ.2.2, mul_zero]
        rw [hDeriv_zero_eq] at h0
        have heq : envFn m eps z = Real.sin (((n : ℝ) + 1 / 2) * z) := by linarith
        rw [heq]
        exact Real.abs_sin_le_one _
      have hcont : ContinuousOn (envFn m eps) (Set.Icc ((j : ℝ) * L) z) :=
        (continuous_envFn m eps).continuousOn
      have hne0 : envFn m eps ((j : ℝ) * L) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hgt1; linarith
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have hltm1 : envFn m eps ((j : ℝ) * L) < -1 := by
          rw [abs_of_neg hneg] at hgt1; linarith
        have hgem1 : -1 ≤ envFn m eps z := (abs_le.mp hz_env).1
        have hmem : (-1 : ℝ) ∈ Set.Icc (envFn m eps ((j : ℝ) * L)) (envFn m eps z) :=
          ⟨hltm1.le, hgem1⟩
        obtain ⟨w, hwI, hweq⟩ := intermediate_value_Icc hjl hcont hmem
        refine ⟨w, Or.inr ⟨⟨le_trans hj0 hwI.1, le_trans hwI.2 hzZ.2.1⟩, hweq⟩,
          hwI.1, le_trans hwI.2 hju⟩
      · have hgtp1 : 1 < envFn m eps ((j : ℝ) * L) := by
          rw [abs_of_pos hpos] at hgt1; linarith
        have hlep1 : envFn m eps z ≤ 1 := (abs_le.mp hz_env).2
        have hmem : (1 : ℝ) ∈ Set.Icc (envFn m eps z) (envFn m eps ((j : ℝ) * L)) :=
          ⟨hlep1, hgtp1.le⟩
        obtain ⟨w, hwI, hweq⟩ := intermediate_value_Icc' hjl hcont hmem
        refine ⟨w, Or.inl ⟨⟨le_trans hj0 hwI.1, le_trans hwI.2 hzZ.2.1⟩, hweq⟩,
          hwI.1, le_trans hwI.2 hju⟩
    let W : Finset ℝ := hSunion_fin.toFinset
    have hJcross_sub : Jcross ⊆ W.biUnion (fun w =>
        {Nat.floor (w / L), Nat.floor (w / L) - 1}) := by
      intro j hj
      obtain ⟨w, hwS, hwl, hwu⟩ := hex_w j hj
      refine Finset.mem_biUnion.mpr ⟨w, hSunion_fin.mem_toFinset.mpr hwS, ?_⟩
      have hdiv_l : (j : ℝ) ≤ w / L := (le_div_iff₀ hLpos).mpr hwl
      have hdiv_u : w / L ≤ (j : ℝ) + 1 := by
        rw [div_le_iff₀ hLpos]; push_cast at hwu; exact hwu
      have hf_ge : j ≤ Nat.floor (w / L) := Nat.le_floor hdiv_l
      have hf_le : Nat.floor (w / L) ≤ j + 1 := by
        have hfl : (Nat.floor (w / L) : ℝ) ≤ w / L := Nat.floor_le (by linarith)
        have : (Nat.floor (w / L) : ℝ) < (j + 2 : ℕ) := by push_cast; linarith
        have : Nat.floor (w / L) < j + 2 := by exact_mod_cast this
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard_c : Jcross.card ≤ 2 * W.card := by
      calc Jcross.card
          ≤ (W.biUnion (fun w => {Nat.floor (w / L), Nat.floor (w / L) - 1})).card :=
            Finset.card_le_card hJcross_sub
        _ ≤ ∑ w ∈ W, ({Nat.floor (w / L), Nat.floor (w / L) - 1} : Finset ℕ).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ W, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = 2 * W.card := by simp [Finset.sum_const, mul_comm]
    have hWcard : W.card ≤ 8 * m + 4 := by
      have h1 : W.card = (S1 ∪ S2).ncard := by
        rw [← Set.ncard_coe_finset W, Set.Finite.coe_toFinset]
      rw [h1]
      have h2 := Set.ncard_union_le S1 S2
      have h3 : S1.ncard ≤ 4 * m + 2 := hS1.2
      have h4 : S2.ncard ≤ 4 * m + 2 := hS2.2
      omega
    have hc_nat : Jcross.card ≤ 16 * m + 8 := by omega
    exact_mod_cast hc_nat
  have hfull := zeroSet_card_le_two_mul_half A
    (Finset.card_pos.mp (by omega)) hZfin
  refine ⟨A, hAcard, hfull.1, ?_⟩
  have hZcard' : (halfZeroSet A).ncard ≤ 5 * (Jedge.card + Jbad.card + Jcross.card) := hZcard
  have hncard_nat : (zeroSet A).ncard ≤ 10 * (Jedge.card + Jbad.card + Jcross.card) := by omega
  have hncard_R : ((zeroSet A).ncard : ℝ) ≤
      10 * ((Jedge.card : ℝ) + (Jbad.card : ℝ) + (Jcross.card : ℝ)) := by exact_mod_cast hncard_nat
  linarith

end MathNtAc0044Upper

theorem BR.solution : Boundless.Problems.Curated.LittlewoodCosineZeros.Upper := by
  let C0 : ℝ := 10 * (2 : ℝ) ^ (60 : ℕ)
  let C1 : ℝ := 84760
  refine ⟨max C0 C1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  by_cases hsmall : N < 2 ^ 60
  · obtain ⟨hfin, hcard⟩ := MathNtAc0044Upper.range_zeroSet_bound N hN
    refine ⟨Finset.range N, Finset.card_range N, hfin, ?_⟩
    have hlog2 : (1 : ℝ) < (N : ℝ) * Real.log N := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlg : (0.69 : ℝ) < Real.log N := by
        calc (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
          _ ≤ Real.log N := Real.log_le_log (by norm_num) hN2
      nlinarith
    have hpow1 : (1 : ℝ) ≤ ((N : ℝ) * Real.log N) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow hlog2.le (by norm_num)
    have hcardR : ((Boundless.Problems.Curated.LittlewoodCosineZeros.zeroSet
        (Finset.range N)).ncard : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast hcard
    have hNlt : (N : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ) := by exact_mod_cast hsmall.le
    calc ((Boundless.Problems.Curated.LittlewoodCosineZeros.zeroSet
            (Finset.range N)).ncard : ℝ)
        ≤ 8 * (N : ℝ) := hcardR
      _ ≤ C0 * 1 := by dsimp only [C0]; linarith
      _ ≤ max C0 C1 * ((N : ℝ) * Real.log N) ^ ((2 : ℝ) / 3) :=
          mul_le_mul (le_max_left _ _) hpow1 (by positivity) (by positivity)
  · push Not at hsmall
    set X : ℝ := ((N : ℝ) * Real.log N) ^ ((2 : ℝ) / 3)
    have hlog_ge : (40 : ℝ) ≤ Real.log N := by
      have hN2 : ((2 : ℝ) ^ (60 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hsmall
      have h1 := Real.log_le_log (by positivity) hN2
      rw [Real.log_pow] at h1
      have h2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      push_cast at h1
      linarith
    have hlog_le : Real.log N ≤ 20 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 20))
      rw [Real.log_rpow hNpos] at h1
      linarith
    have hX_ge : (2 : ℝ) ^ (40 : ℕ) ≤ X := by
      have hN60 : ((2 : ℝ) ^ (60 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hsmall
      have hNL : ((2 : ℝ) ^ (60 : ℕ)) ≤ (N : ℝ) * Real.log N :=
        calc (2 : ℝ) ^ (60 : ℕ) ≤ (N : ℝ) := hN60
          _ = (N : ℝ) * 1 := (mul_one _).symm
          _ ≤ (N : ℝ) * Real.log N := mul_le_mul_of_nonneg_left (by linarith) hNpos.le
      have h1 : (((2 : ℝ) ^ (60 : ℕ))) ^ ((2 : ℝ) / 3) ≤ X :=
        Real.rpow_le_rpow (by positivity) hNL (by norm_num)
      have h2 : (((2 : ℝ) ^ (60 : ℕ))) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ (40 : ℕ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 60, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) 40]
        congr 1; norm_num
      linarith
    have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
    set m : ℕ := Nat.floor X
    have hm_le : (m : ℝ) ≤ X := Nat.floor_le hXpos.le
    have hm_ge : X / 2 ≤ (m : ℝ) := by
      have h1 : X - 1 < (m : ℝ) := Nat.sub_one_lt_floor X
      have h2 : (2 : ℝ) ≤ X := le_trans (by norm_num) hX_ge
      linarith
    have hm1_le : (m : ℝ) + 1 ≤ 2 * X := by
      have h2 : (2 : ℝ) ≤ X := le_trans (by norm_num) hX_ge
      linarith
    have hm3 : 3 ≤ m := by
      have h3 : (3 : ℝ) ≤ (m : ℝ) := by
        have h6 : (6 : ℝ) ≤ X := le_trans (by norm_num) hX_ge
        linarith
      exact_mod_cast h3
    have hX_ub : X ≤ 8 * (N : ℝ) ^ ((7 : ℝ) / 10) := by
      have hNL : (N : ℝ) * Real.log N ≤ 20 * (N : ℝ) ^ ((21 : ℝ) / 20) := by
        have h1 : (N : ℝ) * Real.log N ≤ (N : ℝ) * (20 * (N : ℝ) ^ ((1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left hlog_le hNpos.le
        have h2 : (N : ℝ) * (20 * (N : ℝ) ^ ((1 : ℝ) / 20)) =
            20 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20)) := by
          rw [Real.rpow_one]; ring
        rw [h2, ← Real.rpow_add hNpos] at h1
        norm_num at h1
        exact h1
      have hpow := Real.rpow_le_rpow (by positivity) hNL (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
      conv_rhs at hpow =>
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]
      have h20 : (20 : ℝ) ^ ((2 : ℝ) / 3) ≤ 8 := by
        have h3 : ((20 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ (8 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num) h3
      have hexp : (21 : ℝ) / 20 * ((2 : ℝ) / 3) = (7 : ℝ) / 10 := by norm_num
      rw [hexp] at hpow
      have hmul := mul_le_mul_of_nonneg_right h20 (Real.rpow_nonneg hNpos.le ((7 : ℝ) / 10))
      linarith
    have hNpow_3_10 : (2 : ℝ) ^ (18 : ℕ) ≤ (N : ℝ) ^ ((3 : ℝ) / 10) := by
      have hN60 : ((2 : ℝ) ^ (60 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hsmall
      have h1 := Real.rpow_le_rpow (by positivity) hN60 (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 10)
      have h2 : (((2 : ℝ) ^ (60 : ℕ))) ^ ((3 : ℝ) / 10) = (2 : ℝ) ^ (18 : ℕ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 60, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) 18]
        congr 1; norm_num
      linarith
    have hmN : 4 * (m + 1) ≤ N := by
      have h1 : 4 * ((m : ℝ) + 1) ≤ 64 * (N : ℝ) ^ ((7 : ℝ) / 10) := by linarith
      have h64 : (64 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 10) := le_trans (by norm_num) hNpow_3_10
      have h2 : 64 * (N : ℝ) ^ ((7 : ℝ) / 10) ≤ (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h64 (Real.rpow_nonneg hNpos.le ((7 : ℝ) / 10))
        rw [← Real.rpow_add hNpos] at hmul
        norm_num at hmul
        exact hmul
      have hR : ((4 * (m + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    have hdom : 192 * ((m : ℝ) + 1) ^ 5 ≤ (N : ℝ) ^ 4 := by
      have h1 : ((m : ℝ) + 1) ^ 5 ≤ (16 * (N : ℝ) ^ ((7 : ℝ) / 10)) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 5
      conv_rhs at h1 =>
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((7 : ℝ) / 10)) 5, ← Real.rpow_mul hNpos.le]
      have hNhalf : (2 : ℝ) ^ (30 : ℕ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have hN60 : ((2 : ℝ) ^ (60 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hsmall
        have h1' := Real.rpow_le_rpow (by positivity) hN60 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
        have h2' : (((2 : ℝ) ^ (60 : ℕ))) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ (30 : ℕ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 60, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) 30]
          congr 1; norm_num
        linarith
      have hconst : (192 : ℝ) * 16 ^ 5 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        le_trans (by norm_num) hNhalf
      have hprod : (192 * (16 : ℝ) ^ 5) * (N : ℝ) ^ ((7 : ℝ) / 10 * 5) ≤ (N : ℝ) ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_right hconst
          (Real.rpow_nonneg hNpos.le ((7 : ℝ) / 10 * 5))
        rw [← Real.rpow_add hNpos] at hmul
        have hexp : (1 : ℝ) / 2 + (7 : ℝ) / 10 * 5 = (4 : ℕ) := by norm_num
        rw [hexp, Real.rpow_natCast] at hmul
        exact hmul
      have h1' : ((m : ℝ) + 1) ^ 5 ≤ (16 : ℝ) ^ 5 * (N : ℝ) ^ ((7 : ℝ) / 10 * 5) := by
        simpa using h1
      nlinarith
    obtain ⟨A, hAcard, hAfin, hAbound⟩ :=
      MathNtAc0044Upper.large_N_construction N m hsmall hm3 hmN hdom
    refine ⟨A, hAcard, hAfin, ?_⟩
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have ht1 : 128 * (N : ℝ) / (m : ℝ) ≤ 256 * X := by
      have h1 : 128 * (N : ℝ) / (m : ℝ) ≤ 128 * (N : ℝ) / (X / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge
      have h2 : 128 * (N : ℝ) / (X / 2) = 256 * (N : ℝ) / X := by ring
      have h3 : (N : ℝ) ≤ X * X := by
        have hX2 : X * X = ((N : ℝ) * Real.log N) ^ ((4 : ℝ) / 3) := by
          dsimp only [X]
          rw [← Real.rpow_add (by positivity)]
          congr 1; norm_num
        rw [hX2]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have hNle : (N : ℝ) ≤ (N : ℝ) * Real.log N := by nlinarith
        have h1le : (1 : ℝ) ≤ (N : ℝ) * Real.log N := by nlinarith
        calc (N : ℝ) ≤ ((N : ℝ) * Real.log N) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hNle
          _ ≤ ((N : ℝ) * Real.log N) ^ ((4 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_exponent_le h1le (by norm_num)
      have h4 : 256 * (N : ℝ) / X ≤ 256 * X := by
        rw [div_le_iff₀ hXpos]; nlinarith
      linarith
    have ht2 : 16 * (m : ℝ) ≤ 16 * X := by linarith
    have ht3 : (12 : ℝ) ≤ 12 * X := by
      have : (1 : ℝ) ≤ X := le_trans (by norm_num) hX_ge
      linarith
    have ht4 : 4096 * (N : ℝ) * Real.log N / Real.sqrt m ≤ 8192 * X := by
      have hsq : Real.sqrt X / 2 ≤ Real.sqrt m := by
        have h1 : Real.sqrt (X / 2) ≤ Real.sqrt m := Real.sqrt_le_sqrt hm_ge
        have h2 : Real.sqrt X / 2 ≤ Real.sqrt (X / 2) := by
          rw [Real.sqrt_div hXpos.le]
          have hsq2 : Real.sqrt 2 ≤ 2 := by
            have : Real.sqrt 2 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg X)
            (Real.sqrt_pos.mpr (by norm_num)) hsq2
        linarith
      have hdiv : 4096 * (N : ℝ) * Real.log N / Real.sqrt m ≤
          4096 * (N : ℝ) * Real.log N / (Real.sqrt X / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      have heq : 4096 * (N : ℝ) * Real.log N / (Real.sqrt X / 2) = 8192 * X := by
        have hX32 : X * Real.sqrt X = (N : ℝ) * Real.log N := by
          rw [Real.sqrt_eq_rpow]
          dsimp only [X]
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
          norm_num
        have hsqX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
        field_simp [hsqX.ne']
        linarith
      linarith
    calc ((Boundless.Problems.Curated.LittlewoodCosineZeros.zeroSet A).ncard : ℝ)
        ≤ 10 * (128 * (N : ℝ) / (m : ℝ) + 16 * (m : ℝ) + 12 +
            4096 * (N : ℝ) * Real.log N / Real.sqrt m) := hAbound
      _ ≤ C1 * X := by dsimp only [C1]; linarith
      _ ≤ max C0 C1 * X := mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le
