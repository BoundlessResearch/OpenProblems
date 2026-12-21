import Boundless.Problems.Curated.FullLengthRsRepairBelowClassical
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Classical
open Finset Polynomial Module Boundless.Problems.Curated.FullLengthRsRepairBelowClassical
noncomputable section
namespace Repair
variable {B F : Type} [Field B] [Field F] [Algebra B F] {k t : ℕ}

def vanish (S : Finset F) : F[X] := ∏ a ∈ S, (X - C a)

theorem residual (S : Finset F) (f g : Fin k → F) (hs : S.card + 2 = k)
    (h : ∀ a ∈ S, rsEval f a = rsEval g a) (z : F) :
    ∃ u v : F, ∀ x : F, rsEval f x - rsEval g x = (vanish S).eval x * (u + (x-z)*v) := by
  let P (r : Fin k → F) : F[X] := ∑ i : Fin k, C (r i) * X ^ i.val
  have deg (r : Fin k → F) : (P r).natDegree ≤ k-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    omega
  let p := P f - P g
  have ev (x : F) : rsEval f x - rsEval g x = p.eval x := by
    simp [p,P,rsEval,eval_finsetSum]
  by_cases hp : p = 0
  · exact ⟨0,0,fun x => by simp [ev,hp]⟩
  have hd : vanish S ∣ p := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hp S.val).mpr
    apply (Multiset.le_iff_subset S.nodup).mpr
    intro a ha
    rw [Polynomial.mem_roots hp]
    exact (ev a).symm.trans (sub_eq_zero.mpr (h a ha))
  obtain ⟨q,hq⟩ := hd
  have hdeg : (vanish S).natDegree = S.card :=
    natDegree_multiset_prod_X_sub_C_eq_card S.val
  have hg : p.natDegree ≤ k-1 := (natDegree_sub_le _ _).trans (max_le (deg f) (deg g))
  rw [hq] at hp hg
  rw [natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp), hdeg] at hg
  have eq := eq_X_add_C_of_natDegree_le_one (show q.natDegree ≤ 1 by omega)
  refine ⟨q.coeff 1*z+q.coeff 0,q.coeff 1,fun x => ?_⟩
  rw [ev,hq,eval_mul]
  congr 1
  conv => lhs; rw [eq]
  simp only [eval_add,eval_mul,eval_X,eval_C]
  ring

variable (b : Basis (Fin t) B F) (L : F →ₗ[B] B)

theorem separate {u v w : F} (i₀ : Fin t) (hl : L (b i₀) = 1)
    (hw : L (w*u+v) = 0) (h : ∀ i, L ((w+b i)*u+v) = 0) : u = 0 := by
  have hz : L.comp (LinearMap.mulRight B u) = 0 := by
    apply b.ext
    intro i
    change L (b i * u) = 0
    have hi := h i
    rw [add_mul, add_right_comm, map_add, hw, zero_add] at hi
    exact hi
  by_contra hu
  have e := LinearMap.congr_fun hz (b i₀ / u)
  change L (b i₀ / u * u) = 0 at e
  rw [div_mul_cancel₀ _ hu, hl] at e
  exact one_ne_zero e

def size (S H : Finset F) (t : ℕ) (x : F) :=
  if x ∈ S then t else if x ∈ H then 1 else 0

def send (S H : Finset F) (z x : F) : F →ₗ[B] (Fin (size S H t x) → B) :=
  LinearMap.pi fun j =>
    if h : x ∈ S then b.coord ⟨j.val, by simpa [size,h] using j.isLt⟩
    else L.comp (LinearMap.mulLeft B (((x-z)*(vanish S).eval x)⁻¹))

theorem whole (S H : Finset F) (z x a : F) (hx : x ∈ S)
    (h : send b L S H z x a = 0) : a = 0 := by
  apply b.equivFun.injective
  ext i
  let j : Fin (size S H t x) := ⟨i.val,by simp [size,hx]⟩
  have e := congrFun h j
  simpa [send,hx,j,Basis.coord_apply] using e

theorem tiny (S H : Finset F) (z r u v : F) (hr : r ≠ 0)
    (hx : z+r⁻¹ ∈ H) (hs : z+r⁻¹ ∉ S)
    (h : send b L S H z (z+r⁻¹)
      ((vanish S).eval (z+r⁻¹) * (u + (z+r⁻¹-z)*v)) = 0) : L (r*u+v) = 0 := by
  let j : Fin (size S H t (z+r⁻¹)) := ⟨0,by simp [size,hs,hx]⟩
  have e := congrFun h j
  have nz : (vanish S).eval (z+r⁻¹) ≠ 0 := by
    rw [vanish,eval_prod]
    refine prod_ne_zero_iff.mpr fun a ha => ?_
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (fun eq => hs (eq.symm ▸ ha))
  simp only [send,LinearMap.pi_apply, dite_eq_right hs, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Pi.zero_apply, add_sub_cancel_left] at e
  convert e using 2
  rw [mul_inv, inv_inv, ← mul_assoc, mul_assoc r, inv_mul_cancel₀ nz, mul_one,
    mul_add, ← mul_assoc r, mul_inv_cancel₀ hr, one_mul]

variable [Fintype F]

omit [Field F] in
theorem count (S H : Finset F) (z : F) (hs : S.card+2=k) (hh : H.card ≤ t+1)
    (ht : 2 ≤ t) : ∑ x ∈ univ.erase z, size S H t x < k*t := by
  apply lt_of_le_of_lt (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  calc
    _ ≤ ∑ x : F, ((if x ∈ S then t else 0) + (if x ∈ H then 1 else 0)) := by
      refine sum_le_sum fun i _ => ?_
      unfold size
      split <;> simp
    _ < k*t := by
      rw [sum_add_distrib, sum_ite_mem, sum_ite_mem]
      simp only [univ_inter,sum_const,smul_eq_mul,mul_one]
      rw [← hs,add_mul]
      omega

theorem plan (ht : 2 ≤ t) (hk : 2 ≤ k) (h : k*t ≤ Fintype.card F - 1)
    (z : F) (b : Basis (Fin t) B F) : BeatsClassical B F k t z := by
  have hc : k+t ≤ Fintype.card F := by nlinarith [Nat.sub_le (Fintype.card F) 1]
  have hlt : #(insert (0:F) (univ.image fun i => -b i)) < #(univ : Finset F) := by
    have h₁ := card_insert_le (0:F) (univ.image fun i => -b i)
    have h₂ := card_image_le (s := univ) (f := fun i => -b i)
    simp only [card_univ, Fintype.card_fin] at *
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hz : w ≠ 0 := fun e => hw (mem_insert.mpr (Or.inl e))
  have hn (i : Fin t) : w + b i ≠ 0 := fun e =>
    hw (mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,(eq_neg_of_add_eq_zero_left e).symm⟩)))
  let H := insert (z+w⁻¹) (univ.image fun i => z+(w+b i)⁻¹)
  have hh : H.card ≤ t+1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    simpa using (card_image_le (s := univ) (f := fun i => z+(w+b i)⁻¹))
  have nh : z ∉ H := by
    simp [H,hz,hn]
  have hc' : k-2 ≤ #((univ : Finset F) \ insert z H) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := card_insert_le z H
    omega
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hc'
  have avoid (x : F) (hxs : x ∈ S) : x ≠ z ∧ x ∉ H := by
    simpa using (mem_sdiff.mp (hS hxs)).2
  let i₀ : Fin t := ⟨0,by omega⟩
  let L := b.coord i₀
  have hl : L (b i₀) = 1 := by simp [L,Basis.coord_apply]
  let d (f : Fin k → F) := fun x : {x : F // x ≠ z} =>
    send b L S H z x.val (rsEval f x.val)
  have fact : Function.FactorsThrough (fun f => rsEval f z) d := by
    intro f g eq
    have diff (x : F) (hx : x ≠ z) :
        send b L S H z x (rsEval f x - rsEval g x) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrFun eq ⟨x,hx⟩
    have he (x : F) (hx : x ∈ S) : rsEval f x = rsEval g x :=
      sub_eq_zero.mp (whole b L S H z x _ hx (diff x (avoid x hx).1))
    obtain ⟨u,v,hu⟩ := residual S f g (by omega) he z
    have one (r : F) (hr : r ≠ 0) (hx : z+r⁻¹ ∈ H) : L (r*u+v) = 0 := by
      apply tiny b L S H z r u v hr hx (fun ha => (avoid _ ha).2 hx)
      rw [← hu]
      exact diff _ (fun e => nh (e ▸ hx))
    have h₀ := separate b L i₀ hl (one w hz (mem_insert_self _ _))
      (fun i => one _ (hn i) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))
    exact sub_eq_zero.mp (by rw [hu,h₀]; simp)
  obtain ⟨dec,hdec⟩ := (Function.factorsThrough_iff _).mp fact
  exact ⟨size S H t,send b L S H z,dec,count S H z (by omega) hh ht,
    fun f => (congrFun hdec f).symm⟩

end Repair

theorem BR.solution : Boundless.Problems.Curated.FullLengthRsRepairBelowClassical.Goal := by
  intro B F _ _ _ _ _ t k he ht hk h z
  let _ : Module.Finite B F := Module.Finite.of_finite
  exact Repair.plan ht hk h z (Module.finBasisOfFinrankEq B F he)
