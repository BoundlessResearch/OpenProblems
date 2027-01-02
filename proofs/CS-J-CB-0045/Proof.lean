import Boundless.Problems.Curated.AreAllCyclePlusChordLinearCompartmentalModel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin

-- === Chain.lean ===
namespace Chain
open Boundless.Problems.Curated.CyclePlusChordIdentifiability
open Matrix Finset Polynomial Filter Topology
open scoped BigOperators
abbrev Mat (n : Nat) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def ix (n i : Nat) : Fin (n+1) := ⟨i % (n+1), Nat.mod_lt _ (by omega)⟩
@[simp] theorem ix_zero (n : Nat) : ix n 0 = 0 := by apply Fin.ext; simp [ix]
theorem ix_val {n i : Nat} (h : i ≤ n) : (ix n i).val = i := Nat.mod_eq_of_lt (by omega)
theorem ix_fin (n : Nat) (i : Fin (n+1)) : ix n i.val = i := Fin.ext (ix_val (by omega))
theorem ix_succ {n : Nat} (i : Fin n) : ix n (i.val+1) = i.succ := Fin.ext (ix_val (by omega))
theorem ix_pred {n : Nat} (i : Fin n) : ix n i.val = i.castSucc := Fin.ext (ix_val (by omega))

/-- The only nonroot off-diagonal entries are the predecessor chain. -/
def ChainSupport {n : Nat} (A : Mat n) : Prop :=
  ∀ i j : Fin (n+1), i.val ≠ 0 → j.val ≠ 0 → i ≠ j →
    j.val+1 ≠ i.val → A i j = 0

def Conservative {n : Nat} (A : Mat n) : Prop := ∀ j, ∑ i, A i j = 0

def d {n : Nat} (A : Mat n) (i : Nat) := - A (ix n i) (ix n i)
def p {n : Nat} (A : Mat n) (i : Nat) := A (ix n (i+1)) (ix n i)
def b {n : Nat} (A : Mat n) (i : Nat) := if i = 0 then 0 else A (ix n (i+1)) 0

noncomputable def H {n : Nat} (A : Mat n) (t : ℝ) : Nat → ℝ
  | 0 => 1
  | i+1 => (b A i + p A i * H A t i) / (t + d A (i+1))

noncomputable def v {n : Nat} (A : Mat n) (t : ℝ) : Fin (n+1) → ℝ := fun i => H A t i.val

noncomputable def M {n : Nat} (A : Mat n) (t : ℝ) := Matrix.scalar (Fin (n+1)) t - A
def diagPos {n : Nat} (A : Mat n) : Prop := ∀ i : Fin (n+1), 0 < - A i i

theorem d_pos {n : Nat} {A : Mat n} (h : diagPos A) (i : Nat) : 0 < d A i := h _

theorem row_sum {n : Nat} (A : Mat n) (hs : ChainSupport A) (i : Fin n) (z : Fin (n+1) → ℝ) :
    ∑ j : Fin (n+1), A i.succ j * z j =
      A i.succ i.succ * z i.succ + A i.succ i.castSucc * z i.castSucc +
      (if i.val = 0 then 0 else A i.succ 0 * z 0) := by
  have heq : ∀ j : Fin (n+1), A i.succ j * z j =
      (if j = i.succ then A i.succ i.succ * z i.succ else 0) +
      (if j = i.castSucc then A i.succ i.castSucc * z i.castSucc else 0) +
      (if i.val ≠ 0 ∧ j = 0 then A i.succ 0 * z 0 else 0) := by
    intro j
    have hne : i.succ ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this
    by_cases h1 : j = i.succ
    · subst j; simp [hne,Fin.succ_ne_zero]
    by_cases h2 : j = i.castSucc
    · subst j
      by_cases hi : i.val = 0
      · simp [h1,hi]
      · have hz : i.castSucc ≠ 0 := by intro h; apply hi; exact congrArg Fin.val h
        simp [h1,hi,hz]
    by_cases h3 : j = 0
    · subst j
      have hi : i.val ≠ 0 := by
        intro hz; apply h2; apply Fin.ext; simpa using hz.symm
      simp [h1,h2,hi]
    · have hj : j.val ≠ 0 := fun hh => h3 (Fin.ext hh)
      have hp : j.val+1 ≠ i.succ.val := by
        intro hh; apply h2; apply Fin.ext; simp at hh; exact hh
      simp [h1,h2,h3,hs i.succ j (by simp) hj (Ne.symm h1) hp]
  rw [Finset.sum_congr rfl (fun j _ => heq j)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  by_cases hi : i.val = 0 <;> simp [hi]

theorem hidden_zero {n : Nat} (A : Mat n) (hs : ChainSupport A) (hd : diagPos A)
    (t : ℝ) (ht : 0 < t) (i : Fin n) :
    (M A t *ᵥ v A t) i.succ = 0 := by
  have hden : t + d A (i.val+1) ≠ 0 := ne_of_gt (add_pos ht (d_pos hd _))
  rw [M,Matrix.sub_mulVec,Matrix.scalar_apply]
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec,dotProduct]
  rw [row_sum A hs i (v A t)]
  simp only [v,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,H]
  rw [show A i.succ i.succ = -d A (i.val+1) by simp [d,ix_succ],
      show A i.succ i.castSucc = p A i.val by simp [p,ix_succ,ix_pred]]
  have hb : (if i.val = 0 then 0 else A i.succ 0 * 1) = b A i.val := by simp [b,ix_succ]
  rw [hb]
  field_simp
  ring

theorem v_zero {n : Nat} (A : Mat n) (t : ℝ) : v A t 0 = 1 := rfl

/-- Determinant/transfer identity, without assuming invertibility of the full matrix. -/
theorem det_response {n : Nat} (A : Mat n) (hs : ChainSupport A) (hd : diagPos A)
    (t : ℝ) (ht : 0 < t) :
    (M A t).det = (M A t *ᵥ v A t) 0 * (deleteComp0 (M A t)).det := by
  classical
  let B := M A t
  let z := v A t
  have hcol : (B.updateCol 0 (B *ᵥ z)).det = B.det := by
    have he := Matrix.det_updateCol_sum B 0 z
    have hh : (fun k => ∑ i, z i • B k i) = B *ᵥ z := by
      funext k; simp [Matrix.mulVec,dotProduct,mul_comm]
    rw [hh] at he
    simpa [z,v_zero] using he
  rw [← hcol,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have ht0 : ∑ i : Fin n, (-1:ℝ)^(i.succ.val) *
      (B.updateCol 0 (B *ᵥ z)) i.succ 0 *
      ((B.updateCol 0 (B *ᵥ z)).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h := hidden_zero A hs hd t ht i
    simp [B,z,Matrix.updateCol,h]
  rw [ht0,add_zero]
  have he : (B.updateCol 0 (B *ᵥ z)).submatrix (0 : Fin (n+1)).succAbove Fin.succ = deleteComp0 B := by
    ext i j
    simp [Matrix.submatrix,Matrix.updateCol,deleteComp0,Fin.succAbove_zero]
  rw [he]
  simp [Matrix.updateCol,B,z]

theorem minor_poly {n : Nat} (A : Mat n) (hs : ChainSupport A) :
    (deleteComp0 A).charpoly = ∏ i : Fin n, (X + C (d A (i.val+1))) := by
  rw [Matrix.charpoly, Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_congr rfl
    intro i _
    rw [Matrix.charmatrix_apply_eq]
    simp [deleteComp0,d,ix_succ,sub_eq_add_neg]
  · intro i j hij
    change i < j at hij
    have hv : i.val < j.val := hij
    have hA : deleteComp0 A i j = 0 := by
      apply hs i.succ j.succ
      · simp
      · simp
      · intro h; have hval := congrArg Fin.val h; simp at hval; exact (ne_of_lt hij) (Fin.ext hval)
      · simp; omega
    rw [Matrix.charmatrix_apply_ne (deleteComp0 A) i j (ne_of_lt hij)]
    simp [hA]

theorem minor_eval_pos {n : Nat} (A : Mat n) (hs : ChainSupport A) (hd : diagPos A)
    (t : ℝ) (ht : 0 < t) : 0 < ((deleteComp0 A).charpoly.eval t) := by
  rw [minor_poly A hs,Polynomial.eval_prod]
  apply Finset.prod_pos
  intro i _
  simpa using add_pos ht (d_pos hd (i.val+1))

theorem minor_M {n : Nat} (A : Mat n) (t : ℝ) :
    deleteComp0 (M A t) = Matrix.scalar (Fin n) t - deleteComp0 A := by
  ext i j
  by_cases h : i = j
  · subst j; simp [M,deleteComp0,Matrix.scalar_apply]
  · have h' : i.succ ≠ j.succ := fun e => h (Fin.succ_injective _ e)
    simp [M,deleteComp0,Matrix.scalar_apply,h,h']

theorem root_equal {n : Nat} (A B : Mat n) (ha : ChainSupport A) (hb : ChainSupport B)
    (hda : diagPos A) (hdb : diagPos B) (h1 : A.charpoly = B.charpoly)
    (h2 : (deleteComp0 A).charpoly = (deleteComp0 B).charpoly) (t : ℝ) (ht : 0 < t) :
    (M A t *ᵥ v A t) 0 = (M B t *ᵥ v B t) 0 := by
  have he1 := congrArg (Polynomial.eval t) h1
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly] at he1
  change (M A t).det = (M B t).det at he1
  rw [det_response A ha hda t ht,det_response B hb hdb t ht,minor_M,minor_M,
    ← Matrix.eval_charpoly,← Matrix.eval_charpoly,h2] at he1
  exact mul_right_cancel₀ (ne_of_gt (minor_eval_pos B hb hdb t ht)) he1

theorem sum_v_root {n : Nat} (A : Mat n) (ha : ChainSupport A) (hd : diagPos A)
    (hc : Conservative A) (t : ℝ) (ht : 0 < t) :
    (M A t *ᵥ v A t) 0 = t * (1 + ∑ i : Fin n, H A t (i.val+1)) := by
  have hs : ∑ i : Fin (n+1), (M A t *ᵥ v A t) i = (M A t *ᵥ v A t) 0 := by
    rw [Fin.sum_univ_succ]
    simp [hidden_zero A ha hd t ht]
  rw [← hs]
  simp only [M,Matrix.sub_mulVec,Matrix.scalar_apply,Pi.sub_apply,Matrix.mulVec_diagonal,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  have hzero : ∑ i : Fin (n+1), (A *ᵥ v A t) i = 0 := by
    simp only [Matrix.mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro j _; rw [hc j,zero_mul]
  rw [hzero,sub_zero,Fin.sum_univ_succ]
  rfl

theorem hidden_d_finite {n : Nat} (A B : Mat n) (ha : ChainSupport A) (hb : ChainSupport B)
    (H : (deleteComp0 A).charpoly = (deleteComp0 B).charpoly) (i : Fin n) :
    ∃ j : Fin n, d B (i.val+1) = d A (j.val+1) := by
  have h := congrArg (Polynomial.eval (- d B (i.val+1))) H
  rw [minor_poly A ha,minor_poly B hb,Polynomial.eval_prod,Polynomial.eval_prod] at h
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C] at h
  have hz : ∏ j : Fin n, (-d B (i.val+1) + d B (j.val+1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
  rw [hz] at h
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h
  exact ⟨j,by linarith⟩

theorem trace_d0_equal {n : Nat} (A B : Mat n)
    (h1 : A.charpoly = B.charpoly)
    (h2 : (deleteComp0 A).charpoly = (deleteComp0 B).charpoly) : d A 0 = d B 0 := by
  have ht : A.trace = B.trace := by rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,h1]
  have hm : (deleteComp0 A).trace = (deleteComp0 B).trace := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,h2]
  simp only [Matrix.trace,Matrix.diag,deleteComp0] at hm
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_succ] at ht
  simp [d]; linarith

theorem root_sum {n : Nat} (A : Mat n) (t : ℝ) :
    (M A t *ᵥ v A t) 0 = t+d A 0 - ∑ i : Fin n, A 0 i.succ * H A t (i.val+1) := by
  rw [M,Matrix.sub_mulVec,Matrix.scalar_apply]
  simp [Matrix.mulVec_diagonal,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,v,H,d]
  ring

theorem H_tendsto {n : Nat} (A : Mat n) (i : Nat) :
    Tendsto (fun t : ℝ => H A t i) atTop (𝓝 (if i=0 then 1 else 0)) := by
  induction i with
  | zero => simpa [H] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1))
  | succ i ih =>
    have hh := (tendsto_const_nhds.add (tendsto_const_nhds.mul ih) :
      Tendsto (fun t : ℝ => b A i + p A i * H A t i) atTop
        (𝓝 (b A i + p A i * (if i = 0 then 1 else 0))))
    have hden := tendsto_atTop_add_const_right atTop (d A (i+1)) tendsto_id
    simpa [H] using hh.div_atTop hden

theorem den_nonzero {n : Nat} (A : Mat n) (hd : diagPos A) {t : ℝ} (ht : 0 < t) (i : Nat) :
    t+d A i ≠ 0 := ne_of_gt (add_pos ht (d_pos hd i))

theorem const_from_tail (a b : ℝ) (f g : ℝ → ℝ)
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ t > 0, a+f t = b+g t) : a=b := by
  have ha : Tendsto (fun t => a+f t) atTop (𝓝 a) := by simpa using (tendsto_const_nhds.add hf)
  have hb : Tendsto (fun t => b+g t) atTop (𝓝 b) := by simpa using (tendsto_const_nhds.add hg)
  have he : (fun t => a+f t) =ᶠ[atTop] (fun t => b+g t) := (eventually_gt_atTop (0:ℝ)).mono fun t ht => h t ht
  exact tendsto_nhds_unique ha (hb.congr' he.symm)

/-- Backwards recovery of all root-to-hidden edge coefficients, when p and d are fixed. -/
theorem recover_outgoing {n : Nat} (hnpos : 0 < n) (A B : Mat n) (hda : diagPos A) (hdb : diagPos B)
    (hD : ∀ i ≤ n, d A i = d B i)
    (hP : ∀ i, 0 < i → i < n → p A i = p B i ∧ 0 < p A i)
    (hH : ∀ t > 0, H A t n = H B t n) :
    p A 0 = p B 0 ∧ ∀ i, i < n → b A i = b B i := by
  have peel : ∀ k, k ≤ n → (∀ t > 0, H A t k = H B t k) →
      (0 < k → p A 0 = p B 0) ∧ ∀ i, i < k → b A i = b B i := by
    intro k
    induction k with
    | zero => intro _ _; exact ⟨by omega,by omega⟩
    | succ k ih =>
      intro hk he
      have eqn : ∀ t > 0, b A k + p A k * H A t k = b B k + p B k * H B t k := by
        intro t ht
        have hh := he t ht
        simp only [H] at hh
        rw [← hD (k+1) hk] at hh
        exact (div_left_inj' (den_nonzero A hda ht _)).mp hh
      by_cases hk0 : k = 0
      · subst k
        have hh := eqn 1 (by norm_num)
        simp [H,b] at hh
        refine ⟨fun _ => hh,fun i hi => ?_⟩
        have h : i=0 := by omega
        subst i; rfl
      · have hkpos : 0 < k := by omega
        have hp := hP k hkpos (by omega)
        have ha : Tendsto (fun t => p A k * H A t k) atTop (𝓝 0) := by
          have hh := H_tendsto A k
          simp [hk0] at hh
          simpa using tendsto_const_nhds.mul hh
        have hb : Tendsto (fun t => p B k * H B t k) atTop (𝓝 0) := by
          have hh := H_tendsto B k
          simp [hk0] at hh
          simpa using tendsto_const_nhds.mul hh
        have heq := const_from_tail (b A k) (b B k) _ _ ha hb eqn
        have prev : ∀ t > 0, H A t k = H B t k := by
          intro t ht
          have hh := eqn t ht
          rw [heq,← hp.1] at hh
          exact mul_left_cancel₀ (ne_of_gt hp.2) (by linarith)
        have hprev := ih (by omega) prev
        exact ⟨fun _ => hprev.1 hkpos,fun i hi => by
          by_cases his : i = k
          · subst i; exact heq
          · exact hprev.2 i (by omega)⟩
  obtain ⟨hp,hb⟩ := peel n le_rfl hH
  exact ⟨hp hnpos,hb⟩

end Chain

-- === Rat.lean ===
namespace Chain
open Matrix Finset Polynomial Filter Topology

noncomputable def rat : Nat → (Nat → ℝ) → (Nat → ℝ) → ℝ → ℝ
  | 0,_,_,_ => 0
  | k+1,ds,cs,t => (cs 0 + rat k (fun j => ds (j+1)) (fun j => cs (j+1)) t)/(t+ds 0)

theorem rat_tendsto (k : Nat) (ds cs : Nat → ℝ) :
    Tendsto (rat k ds cs) atTop (𝓝 0) := by
  induction k generalizing ds cs with
  | zero => simp [rat]
  | succ k ih =>
    have h := (tendsto_const_nhds.add (ih (fun j => ds (j+1)) (fun j => cs (j+1))) :
      Tendsto (fun t => cs 0 + rat k (fun j => ds (j+1)) (fun j => cs (j+1)) t) atTop (𝓝 (cs 0+0)))
    simpa [rat] using h.div_atTop (tendsto_atTop_add_const_right atTop (ds 0) tendsto_id)

theorem rat_inj (k : Nat) (ds cs cs' : Nat→ℝ) (hpos : ∀ i<k, 0 < ds i)
    (he : ∀ t > 0, rat k ds cs t = rat k ds cs' t) :
    ∀ i<k, cs i = cs' i := by
  induction k generalizing ds cs cs' with
  | zero => omega
  | succ k ih =>
    have eqn : ∀ t > 0, cs 0 + rat k (fun j => ds (j+1)) (fun j => cs (j+1)) t =
        cs' 0 + rat k (fun j => ds (j+1)) (fun j => cs' (j+1)) t := by
      intro t ht
      have h := he t ht
      simp only [rat] at h
      exact (div_left_inj' (ne_of_gt (add_pos ht (hpos 0 (by omega))))).mp h
    have h0 := const_from_tail (cs 0) (cs' 0) _ _
      (rat_tendsto k _ _) (rat_tendsto k _ _) eqn
    have htail : ∀ t > 0, rat k (fun j => ds (j+1)) (fun j => cs (j+1)) t =
        rat k (fun j => ds (j+1)) (fun j => cs' (j+1)) t := by
      intro t ht; have h := eqn t ht; rw [h0] at h; linarith
    have hh := ih (fun j => ds (j+1)) (fun j => cs (j+1)) (fun j => cs' (j+1))
      (fun j hj => hpos (j+1) (by omega)) htail
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact hh i (by omega)

theorem rat_eq_sum (k : Nat) (ds cs : Nat→ℝ) (t : ℝ) :
    rat k ds cs t = ∑ i ∈ range k, cs i / ∏ j ∈ range (i+1), (t+ds j) := by
  induction k generalizing ds cs with
  | zero => simp [rat]
  | succ k ih =>
    rw [rat,ih,Finset.sum_range_succ']
    simp only [Finset.prod_range_succ',Finset.prod_range_zero,one_mul]
    simp_rw [← div_div]
    rw [add_div,Finset.sum_div]
    ring

noncomputable def prefP {n : Nat} (A : Mat n) (i : Nat) := ∏ j ∈ range i, p A j
noncomputable def prefD {n : Nat} (A : Mat n) (t : ℝ) (i : Nat) := ∏ j ∈ range i, (t+d A (j+1))

theorem H_product {n : Nat} (A : Mat n) (hb : ∀ i<n, b A i = 0)
    (t : ℝ) (i : Nat) (hi : i≤n) : H A t i = prefP A i / prefD A t i := by
  induction i with
  | zero => simp [H,prefP,prefD]
  | succ i ih =>
    rw [H,hb i (by omega),zero_add,ih (by omega)]
    simp only [prefP,prefD,Finset.prod_range_succ]
    rw [← mul_div_assoc, div_div]
    ring

theorem incoming_rat {n : Nat} (A : Mat n) (hb : ∀ i<n, b A i = 0) (t : ℝ) :
    ∑ i : Fin n, H A t (i.val+1) =
      rat n (fun i => d A (i+1)) (fun i => prefP A (i+1)) t := by
  rw [rat_eq_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _; rw [H_product A hb t _ (by omega)]
  rfl

theorem recover_incoming {n : Nat} (A B : Mat n) (hda : diagPos A)
    (hD : ∀ i≤n, d A i = d B i)
    (hp : ∀ i<n, 0 < p A i)
    (hbA : ∀ i<n, b A i = 0) (hbB : ∀ i<n, b B i = 0)
    (he : ∀ t > 0, ∑ i : Fin n, H A t (i.val+1) = ∑ i : Fin n, H B t (i.val+1)) :
    ∀ i<n, p A i = p B i := by
  have hrat : ∀ t > 0, rat n (fun i => d A (i+1)) (fun i => prefP A (i+1)) t =
      rat n (fun i => d A (i+1)) (fun i => prefP B (i+1)) t := by
    intro t ht
    have hh := he t ht
    rw [incoming_rat A hbA, incoming_rat B hbB] at hh
    -- Only the first n entries of ds are relevant.
    have eq_d (m : Nat) (ds ds' cs : Nat→ℝ) (h : ∀ i<m, ds i = ds' i) :
        rat m ds cs t = rat m ds' cs t := by
      induction m generalizing ds ds' cs with
      | zero => rfl
      | succ m ih =>
        rw [rat,rat,h 0 (by omega),ih _ _ _ (fun i hi => h (i+1) (by omega))]
    rw [← eq_d n (fun i => d A (i+1)) (fun i => d B (i+1)) (fun i => prefP B (i+1)) (fun i hi => hD _ (by omega))] at hh
    exact hh
  have hprod := rat_inj n (fun i => d A (i+1)) (fun i => prefP A (i+1)) (fun i => prefP B (i+1))
    (fun i hi => d_pos hda _) hrat
  have hprev : ∀ i≤n, prefP A i = prefP B i := by
    intro i hi
    cases i with
    | zero => simp [prefP]
    | succ i => exact hprod i (by omega)
  intro i hi
  have hnz : prefP A i ≠ 0 := by
    unfold prefP; exact Finset.prod_ne_zero_iff.mpr (fun j hj => ne_of_gt (hp j (by simp at hj; omega)))
  have h := hprod i hi
  rw [show prefP A (i+1) = prefP A i * p A i by simp [prefP,Finset.prod_range_succ],
    show prefP B (i+1) = prefP B i * p B i by simp [prefP,Finset.prod_range_succ],
    ← hprev i (by omega)] at h
  exact mul_left_cancel₀ hnz h

end Chain

-- === Graph.lean ===
namespace Chain
open Boundless.Problems.Curated.CyclePlusChordIdentifiability
open Matrix Finset Polynomial Filter Topology
open scoped BigOperators
abbrev Rates (n : Nat) := Fin (n+1) → Fin (n+1) → ℝ

theorem rate_nonneg {n : Nat} {G : CompartmentalDigraph (n+1)} {a : Rates n}
    (ha : IsPositiveRate G a) (i j : Fin (n+1)) : 0 ≤ a i j := by
  by_cases h : G.adj i j
  · exact (ha i j).1 h |>.le
  · rw [(ha i j).2 h]

theorem offdiag {n : Nat} {G : CompartmentalDigraph (n+1)} {a : Rates n}
    (ha : IsPositiveRate G a) {i j : Fin (n+1)} (h : i ≠ j) :
    compartmentalMatrix G a i j = a j i := by
  classical
  unfold compartmentalMatrix
  rw [if_neg h]
  by_cases hh : G.adj j i
  · rw [if_pos hh]
  · rw [if_neg hh,(ha j i).2 hh]

theorem diag {n : Nat} {G : CompartmentalDigraph (n+1)} {a : Rates n}
    (ha : IsPositiveRate G a) (i : Fin (n+1)) :
    compartmentalMatrix G a i i = - ∑ j, a i j := by
  classical
  unfold compartmentalMatrix
  rw [if_pos rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G.adj i j
  · simp [h]
  · rw [if_neg h,(ha i j).2 h]

theorem conservative {n : Nat} {G : CompartmentalDigraph (n+1)} {a : Rates n}
    (ha : IsPositiveRate G a) : Conservative (compartmentalMatrix G a) := by
  intro j
  rw [← Finset.add_sum_erase univ _ (mem_univ j),diag ha]
  have hd := (ha j j).2 (G.loopless j)
  have he : ∑ i ∈ univ.erase j, compartmentalMatrix G a i j = ∑ i ∈ univ.erase j, a j i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact offdiag ha (ne_of_mem_erase hi)
  rw [he,← Finset.add_sum_erase univ _ (mem_univ j),hd,zero_add]
  ring

theorem diag_positive {n : Nat} {G : CompartmentalDigraph (n+1)} {a : Rates n}
    (ha : IsPositiveRate G a) (h : ∀ i, ∃ j, G.adj i j) :
    diagPos (compartmentalMatrix G a) := by
  intro i; rw [diag ha,neg_neg]
  obtain ⟨j,hj⟩ := h i
  exact (ha i j).1 hj |>.trans_le (Finset.single_le_sum (fun k _ => rate_nonneg ha i k) (mem_univ j))

theorem matrix_inj {n : Nat} {G : CompartmentalDigraph (n+1)} {a a' : Rates n}
    (ha : IsPositiveRate G a) (ha' : IsPositiveRate G a')
    (he : compartmentalMatrix G a = compartmentalMatrix G a') : a = a' := by
  funext i j
  by_cases hij : i = j
  · subst j; rw [(ha i i).2 (G.loopless i),(ha' i i).2 (G.loopless i)]
  · have hh := congrFun (congrFun he j) i
    rw [offdiag ha (Ne.symm hij),offdiag ha' (Ne.symm hij)] at hh
    exact hh

theorem mat_recover {n : Nat} (A B : Mat n) (ha : ChainSupport A) (hb : ChainSupport B)
    (hca : Conservative A) (hcb : Conservative B)
    (hD : ∀ i≤n, d A i = d B i)
    (hP : ∀ i<n, p A i = p B i)
    (hB : ∀ i<n, b A i = b B i) : A = B := by
  have hhidden : ∀ i : Fin n, ∀ j : Fin (n+1), A i.succ j = B i.succ j := by
    intro i j
    by_cases h1 : j = i.succ
    · subst j
      have h := hD (i.val+1) (by omega)
      simpa [d,ix_succ] using h
    by_cases h2 : j = i.castSucc
    · subst j
      have h := hP i.val i.isLt
      simpa [p,ix_succ,ix_pred] using h
    by_cases h3 : j = 0
    · subst j
      have hi : i.val ≠ 0 := by intro h; apply h2; apply Fin.ext; simpa using h.symm
      have h := hB i.val i.isLt
      simpa [b,hi,ix_succ] using h
    · have hj : j.val ≠ 0 := fun h => h3 (Fin.ext h)
      have hp : j.val+1 ≠ i.succ.val := by
        intro hh; apply h2; apply Fin.ext; simp at hh; exact hh
      rw [ha i.succ j (by simp) hj (Ne.symm h1) hp,hb i.succ j (by simp) hj (Ne.symm h1) hp]
  ext i j
  refine Fin.cases ?_ (fun i => hhidden i j) i
  have h1 := hca j
  have h2 := hcb j
  rw [Fin.sum_univ_succ] at h1 h2
  have hsum : ∑ i : Fin n, A i.succ j = ∑ i : Fin n, B i.succ j :=
    Finset.sum_congr rfl fun i _ => hhidden i j
  linarith

/-- The original graph with either orientation of chords. -/
def G {n : Nat} (hn : 2≤n) (S : Finset (Fin (n+1))) (hS : (0 : Fin (n+1)) ∉ S) (incoming : Bool) :
    CompartmentalDigraph (n+1) :=
  if incoming then cyclePlusIncoming (n+1) (by omega) S hS else cyclePlusOutgoing (n+1) (by omega) S hS

theorem G_adj {n : Nat} (hn : 2≤n) (S : Finset (Fin (n+1))) (hS : (0 : Fin (n+1)) ∉ S)
    (incoming : Bool) (i j : Fin (n+1)) :
    (G hn S hS incoming).adj i j ↔ j.val=(i.val+1)%(n+1) ∨
      (if incoming then i∈S ∧ j.val=0 else i.val=0 ∧ j∈S) := by
  cases incoming <;> rfl

theorem G_cycle {n : Nat} (hn : 2≤n) (S : Finset (Fin (n+1))) (hS : (0 : Fin (n+1)) ∉ S)
    (incoming : Bool) (i : Fin (n+1)) :
    (G hn S hS incoming).adj i (ix n (i.val+1)) :=
  (G_adj hn S hS incoming _ _).mpr (Or.inl rfl)

theorem G_chain {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {incoming : Bool} {a : Rates n} (ha : IsPositiveRate (G hn S hS incoming) a) :
    ChainSupport (compartmentalMatrix (G hn S hS incoming) a) := by
  intro i j hi hj hij hpred
  rw [offdiag ha hij]
  apply (ha j i).2
  intro he
  rcases (G_adj hn S hS incoming j i).mp he with h | h
  · by_cases hjlast : j.val+1=n+1
    · rw [hjlast,Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega : j.val+1<n+1)] at h; omega
  · cases incoming <;> simp_all

theorem G_positive {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {incoming : Bool} {a : Rates n} (ha : IsPositiveRate (G hn S hS incoming) a) :
    diagPos (compartmentalMatrix (G hn S hS incoming) a) :=
  diag_positive ha (fun i => ⟨_, G_cycle hn S hS incoming i⟩)

theorem G_p_pos {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {incoming : Bool} {a : Rates n} (ha : IsPositiveRate (G hn S hS incoming) a) (i : Nat) (hi : i<n) :
    0 < p (compartmentalMatrix (G hn S hS incoming) a) i := by
  have hi0 := ix_val (n:=n) (i:=i) (by omega)
  have hi1 := ix_val (n:=n) (i:=i+1) (by omega)
  have hnq : ix n (i+1) ≠ ix n i := by intro h; have hval := congrArg Fin.val h; rw [hi0,hi1] at hval; omega
  rw [p,offdiag ha hnq]
  apply (ha _ _).1
  apply (G_adj hn S hS incoming _ _).mpr
  left; rw [hi0,hi1,Nat.mod_eq_of_lt (by omega)]

theorem G_in_b_zero {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {a : Rates n} (ha : IsPositiveRate (G hn S hS true) a) (i : Nat) (hi : i<n) :
    b (compartmentalMatrix (G hn S hS true) a) i = 0 := by
  by_cases h : i = 0
  · simp [b,h]
  · have hi1 := ix_val (n:=n) (i:=i+1) (by omega)
    have hnq : ix n (i+1) ≠ 0 := by intro h; have hval := congrArg Fin.val h; simp only [hi1,Fin.val_zero] at hval; omega
    rw [b,if_neg h,offdiag ha hnq]
    apply (ha _ _).2
    intro hh
    have he := (G_adj hn S hS true _ _).mp hh
    simp [hi1,Nat.mod_eq_of_lt (by omega : 1<n+1),hS] at he
    omega

theorem G_out_col {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {a : Rates n} (ha : IsPositiveRate (G hn S hS false) a) (i : Fin (n+1)) (hi : i≠0) :
    ∑ j, a i j = a i (ix n (i.val+1)) := by
  apply Finset.sum_eq_single
  · intro j _ hj
    apply (ha i j).2
    intro h
    rcases (G_adj hn S hS false i j).mp h with h | h
    · exact hj (Fin.ext h)
    · exact hi (Fin.ext h.1)
  · simp

theorem G_out_p_eq_d {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {a : Rates n} (ha : IsPositiveRate (G hn S hS false) a) (i : Nat) (hi : i<n) (hp : 0 < i) :
    p (compartmentalMatrix (G hn S hS false) a) i = d (compartmentalMatrix (G hn S hS false) a) i := by
  have hi0 := ix_val (n:=n) (i:=i) (by omega)
  have hi1 := ix_val (n:=n) (i:=i+1) (by omega)
  have hnq : ix n (i+1) ≠ ix n i := by intro h; have hval := congrArg Fin.val h; rw [hi0,hi1] at hval; omega
  have hnot0 : ix n i ≠ 0 := by intro h; have hval := congrArg Fin.val h; simp [hi0] at hval; omega
  rw [p,offdiag ha hnq,d,diag ha,neg_neg,G_out_col ha (ix n i) hnot0,hi0]

theorem G_out_root_row {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {a : Rates n} (ha : IsPositiveRate (G hn S hS false) a) (i : Fin n) :
    compartmentalMatrix (G hn S hS false) a 0 i.succ =
      if i.val+1=n then d (compartmentalMatrix (G hn S hS false) a) n else 0 := by
  rw [offdiag ha (Ne.symm (Fin.succ_ne_zero i))]
  by_cases h : i.val+1=n
  · have he : i.succ = ix n n := Fin.ext (by rw [ix_val le_rfl]; simpa using h)
    rw [if_pos h,d,diag ha,neg_neg,G_out_col ha (ix n n) (by
      intro he; have hh := congrArg Fin.val he; simp [ix_val le_rfl] at hh; omega)]
    rw [he,ix_val le_rfl,show ix n (n+1) = 0 by apply Fin.ext; simp [ix]]
  · rw [if_neg h]
    apply (ha _ _).2
    intro hh
    rcases (G_adj hn S hS false i.succ 0).mp hh with hh | hh
    · have hlt : i.succ.val+1<n+1 := by simp; omega
      rw [Nat.mod_eq_of_lt hlt] at hh
      simp at hh
    · simp at hh

theorem G_out_root_expr {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {a : Rates n} (ha : IsPositiveRate (G hn S hS false) a) (t : ℝ) :
    let A := compartmentalMatrix (G hn S hS false) a
    (M A t *ᵥ v A t) 0 = t+d A 0 - d A n * H A t n := by
  dsimp only
  rw [root_sum]
  let j : Fin n := ⟨n-1,by omega⟩
  have he : ∑ i : Fin n, compartmentalMatrix (G hn S hS false) a 0 i.succ *
      H (compartmentalMatrix (G hn S hS false) a) t (i.val+1) =
      d (compartmentalMatrix (G hn S hS false) a) n * H (compartmentalMatrix (G hn S hS false) a) t n := by
    rw [Finset.sum_eq_single j]
    · rw [G_out_root_row ha j,if_pos (by dsimp [j]; omega),show j.val+1=n by dsimp [j]; omega]
    · intro i _ hi
      rw [G_out_root_row ha i,if_neg (by intro h; apply hi; apply Fin.ext; dsimp [j]; omega),zero_mul]
    · simp
  rw [he]

end Chain

-- === Solve.lean ===
namespace Chain
open Boundless.Problems.Curated.CyclePlusChordIdentifiability
open Matrix Finset Polynomial Filter Topology

theorem same_with_hidden {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {incoming : Bool} {a a' : Rates n}
    (ha : IsPositiveRate (G hn S hS incoming) a)
    (ha' : IsPositiveRate (G hn S hS incoming) a')
    (he : SameTransferInvariants (G hn S hS incoming) a a')
    (hHid : ∀ i : Fin n,
        d (compartmentalMatrix (G hn S hS incoming) a) (i.val+1) =
        d (compartmentalMatrix (G hn S hS incoming) a') (i.val+1)) :
    a = a' := by
  let A := compartmentalMatrix (G hn S hS incoming) a
  let B := compartmentalMatrix (G hn S hS incoming) a'
  have hsa : ChainSupport A := G_chain ha
  have hsb : ChainSupport B := G_chain ha'
  have hda : diagPos A := G_positive ha
  have hdb : diagPos B := G_positive ha'
  have hca : Conservative A := conservative ha
  have hcb : Conservative B := conservative ha'
  have hD : ∀ i≤n, d A i = d B i := by
    intro i hi
    cases i with
    | zero => exact trace_d0_equal A B he.1 he.2
    | succ i => exact hHid ⟨i,by omega⟩
  have hr : ∀ t > 0, (M A t *ᵥ v A t) 0 = (M B t *ᵥ v B t) 0 :=
    root_equal A B hsa hsb hda hdb he.1 he.2
  apply matrix_inj ha ha'
  change A=B
  cases incoming
  · have hP : ∀ i, 0 < i → i < n → p A i = p B i ∧ 0<p A i := by
      intro i hi hi'
      have ha1 := G_out_p_eq_d ha i hi' hi
      have hb1 := G_out_p_eq_d ha' i hi' hi
      exact ⟨ha1.trans ((hD i (by omega)).trans hb1.symm),G_p_pos ha i hi'⟩
    have hH : ∀ t > 0, H A t n = H B t n := by
      intro t ht
      have h := hr t ht
      have hA := G_out_root_expr ha t
      have hB := G_out_root_expr ha' t
      change (M A t *ᵥ v A t) 0 = t+d A 0 - d A n * H A t n at hA
      change (M B t *ᵥ v B t) 0 = t+d B 0 - d B n * H B t n at hB
      rw [hA,hB,← hD 0 (by omega),← hD n le_rfl] at h
      exact mul_left_cancel₀ (ne_of_gt (d_pos hda n)) (by linarith)
    obtain ⟨h0,hb⟩ := recover_outgoing (by omega : 0 < n) A B hda hdb hD hP hH
    apply mat_recover A B hsa hsb hca hcb hD
    · intro i hi
      by_cases h : i=0
      · simpa [h] using h0
      · exact (hP i (by omega) hi).1
    · exact hb
  · have hbA : ∀ i < n, b A i=0 := G_in_b_zero ha
    have hbB : ∀ i < n, b B i=0 := G_in_b_zero ha'
    have hsum : ∀ t > 0, ∑ i : Fin n, H A t (i.val+1) = ∑ i : Fin n, H B t (i.val+1) := by
      intro t ht
      have h := hr t ht
      rw [sum_v_root A hsa hda hca t ht,sum_v_root B hsb hdb hcb t ht] at h
      have hh := mul_left_cancel₀ (ne_of_gt ht) h
      linarith
    apply mat_recover A B hsa hsb hca hcb hD
    · exact recover_incoming A B hda hD (G_p_pos ha) hbA hbB hsum
    · intro i hi; rw [hbA i hi,hbB i hi]

theorem fibre_finite {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {incoming : Bool} {a : Rates n}
    (ha : IsPositiveRate (G hn S hS incoming) a) :
    Set.Finite {b : Rates n | IsPositiveRate (G hn S hS incoming) b ∧ SameTransferInvariants (G hn S hS incoming) a b} := by
  classical
  let G0 := G hn S hS incoming
  let A := compartmentalMatrix G0 a
  let F : Set (Rates n) := {b | IsPositiveRate G0 b ∧ SameTransferInvariants G0 a b}
  let key : Rates n → (Fin n → ℝ) := fun b i => d (compartmentalMatrix G0 b) (i.val+1)
  apply Set.Finite.of_finite_image (f := key)
  · have hfin : {z : Fin n → ℝ | ∀ i, z i ∈ Set.range (fun j : Fin n => d A (j.val+1))}.Finite :=
      Set.Finite.pi' (fun _ => Set.finite_range _)
    apply hfin.subset
    rintro z ⟨b,hb,rfl⟩ i
    have hh := hidden_d_finite A (compartmentalMatrix G0 b) (G_chain ha) (G_chain hb.1) hb.2.2 i
    obtain ⟨j,hj⟩ := hh
    exact ⟨j,hj.symm⟩
  · intro b hb c hc hkey
    have hb' : IsPositiveRate G0 b ∧ SameTransferInvariants G0 a b := hb
    have hc' : IsPositiveRate G0 c ∧ SameTransferInvariants G0 a c := hc
    exact same_with_hidden hb'.1 hc'.1 ⟨hb'.2.1.symm.trans hc'.2.1,hb'.2.2.symm.trans hc'.2.2⟩ (congrFun hkey)

theorem all_identifiable {n : Nat} (hn : 2≤n) (S : Finset (Fin (n+1)))
    (hS : (0 : Fin (n+1)) ∉ S) (incoming : Bool) :
    IsGenericallyLocallyIdentifiable (G hn S hS incoming) := by
  intro a ha eps he
  exact ⟨a,ha,fun i j => by simpa using he,fibre_finite ha⟩

end Chain

section BR_Export
open Boundless.Problems.Curated.CyclePlusChordIdentifiability
theorem BR.solution : Goal := by
  intro n hn S hS hne
  exact ⟨by simpa [Chain.G] using Chain.all_identifiable hn S hS true,
    by simpa [Chain.G] using Chain.all_identifiable hn S hS false⟩

end BR_Export

-- === FibreBound.lean ===
namespace Chain
open Boundless.Problems.Curated.CyclePlusChordIdentifiability
open Matrix Finset Polynomial

/-- Multiplicities, not just the set of roots, recover the unordered exit rates. -/
theorem minor_roots {n : Nat} (A : Mat n) (ha : ChainSupport A) :
    (deleteComp0 A).charpoly.roots =
      (univ : Finset (Fin n)).val.map (fun i => - d A (i.val+1)) := by
  rw [minor_poly A ha,Polynomial.roots_prod]
  · simp [Polynomial.roots_X_add_C,Multiset.bind_singleton]
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_add_C_ne_zero _)

theorem permutation_of_multiset {n : Nat} (f g : Fin n → ℝ)
    (he : (univ : Finset (Fin n)).val.map f = (univ : Finset (Fin n)).val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g i = f (σ i) := by
  classical
  have hc (x : ℝ) : Fintype.card {i : Fin n // g i=x} = Fintype.card {i : Fin n // f i=x} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hh := congrArg (Multiset.count x) he
    simp only [Multiset.count_map,← Finset.filter_val] at hh
    have hh' : (univ.filter (fun i : Fin n => x = f i)).card = (univ.filter (fun i : Fin n => x = g i)).card := hh
    simpa only [eq_comm (a:=x)] using hh'.symm
  let e (x : ℝ) : {i : Fin n // g i=x} ≃ {i : Fin n // f i=x} := Fintype.equivOfCardEq (hc x)
  let σ : Fin n → Fin n := fun i => (e (g i) ⟨i,rfl⟩).val
  have hp : ∀ i, f (σ i) = g i := fun i => (e (g i) ⟨i,rfl⟩).property
  have hi : Function.Injective σ := by
    intro i j hij
    have hgj : g i=g j := (hp i).symm.trans ((congrArg f hij).trans (hp j))
    have hs : (e (g j) ⟨i,hgj⟩).val = (e (g j) ⟨j,rfl⟩).val := by
      have aux (x y : ℝ) (hxy : x=y) (k : Fin n) (hk : g k=x) :
          (e x ⟨k,hk⟩).val = (e y ⟨k,hk.trans hxy⟩).val := by subst y; rfl
      have hh := aux (g i) (g j) hgj i rfl
      exact hh.symm.trans hij
    exact congrArg Subtype.val ((e (g j)).injective (Subtype.ext hs))
  let σ' : Equiv.Perm (Fin n) := Equiv.ofBijective σ ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  exact ⟨σ',fun i => (hp i).symm⟩

theorem hidden_permutation {n : Nat} (A B : Mat n) (ha : ChainSupport A) (hb : ChainSupport B)
    (he : (deleteComp0 A).charpoly = (deleteComp0 B).charpoly) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, d B (i.val+1) = d A ((σ i).val+1) := by
  have hh := congrArg Polynomial.roots he
  rw [minor_roots A ha,minor_roots B hb] at hh
  obtain ⟨σ,hσ⟩ := permutation_of_multiset (fun i => - d A (i.val+1)) (fun i => - d B (i.val+1)) hh
  exact ⟨σ,fun i => neg_injective (hσ i)⟩

/-- Uniform factorial upper bound on positive parameter ambiguity, for every
    rate assignment rather than only a generic assignment. -/
theorem fibre_card_bound {n : Nat} {hn : 2≤n} {S : Finset (Fin (n+1))} {hS : (0 : Fin (n+1)) ∉ S}
    {incoming : Bool} {a : Rates n}
    (ha : IsPositiveRate (G hn S hS incoming) a) :
    ({b : Rates n | IsPositiveRate (G hn S hS incoming) b ∧ SameTransferInvariants (G hn S hS incoming) a b} :
      Set (Rates n)).ncard ≤ n.factorial := by
  classical
  let G0 := G hn S hS incoming
  let A := compartmentalMatrix G0 a
  let F : Set (Rates n) := {b | IsPositiveRate G0 b ∧ SameTransferInvariants G0 a b}
  let key : Rates n → (Fin n → ℝ) := fun b i => d (compartmentalMatrix G0 b) (i.val+1)
  let permKey : Equiv.Perm (Fin n) → (Fin n → ℝ) := fun σ i => d A ((σ i).val+1)
  have hinj : Set.InjOn key F := by
    intro b hb c hc hkey
    have hb' : IsPositiveRate G0 b ∧ SameTransferInvariants G0 a b := hb
    have hc' : IsPositiveRate G0 c ∧ SameTransferInvariants G0 a c := hc
    exact same_with_hidden hb'.1 hc'.1 ⟨hb'.2.1.symm.trans hc'.2.1,hb'.2.2.symm.trans hc'.2.2⟩ (congrFun hkey)
  have hsub : key '' F ⊆ Set.range permKey := by
    rintro x ⟨b,hb,rfl⟩
    have hb' : IsPositiveRate G0 b ∧ SameTransferInvariants G0 a b := hb
    obtain ⟨σ,hσ⟩ := hidden_permutation A (compartmentalMatrix G0 b) (G_chain ha) (G_chain hb'.1) hb'.2.2
    exact ⟨σ,funext (fun i => (hσ i).symm)⟩
  change F.ncard ≤ n.factorial
  calc
    _ = (key '' F).ncard := hinj.ncard_image.symm
    _ ≤ (Set.range permKey).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ (Set.univ : Set (Equiv.Perm (Fin n))).ncard := by
      rw [← Set.image_univ]
      exact Set.ncard_image_le Set.finite_univ
    _ = _ := by simp [Nat.card_eq_fintype_card,Fintype.card_perm]

end Chain
