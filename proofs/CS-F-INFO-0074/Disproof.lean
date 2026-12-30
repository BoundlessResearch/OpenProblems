import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic
import Boundless.Problems.Curated.MinimalCodesRm2Dimension




/-! Module: Bent -/

open scoped BigOperators
namespace Rm2Obstruction
abbrev F := ZMod 2

theorem f2_cases (x : F) : x = 0 ∨ x = 1 := by fin_cases x; exact Or.inl rfl; exact Or.inr rfl
theorem f2_add_self (x : F) : x+x=0 := by fin_cases x <;> decide
theorem f2_mul_self (x : F) : x*x=x := by rcases f2_cases x with h|h <;> simp [h]
theorem f2_ne_zero (x : F) (h : x ≠ 0) : x = 1 := (f2_cases x).resolve_left h

def sg (x : F) : ℤ := if x=0 then 1 else -1
@[simp] theorem sg_zero : sg 0 = 1 := rfl
@[simp] theorem sg_one : sg 1 = -1 := by decide
theorem sg_add (x y : F) : sg (x+y) = sg x * sg y := by
  fin_cases x <;> fin_cases y <;> decide
theorem sg_sq (x : F) : sg x * sg x = 1 := by fin_cases x <;> decide
theorem sg_odd (x : F) : sg x % 2 = 1 := by fin_cases x <;> decide

section
variable {X : Type*} [AddCommGroup X] [Fintype X]
theorem sum_translate (f : X → ℤ) (a : X) :
    (∑ x, f (x+a)) = ∑ x, f x := by
  exact Equiv.sum_comp (Equiv.addRight a) f

theorem character_sum_zero (f : X → F) (hadd : ∀ x y, f (x+y)=f x+f y)
    (t : X) (ht : f t = 1) : (∑ x, sg (f x)) = 0 := by
  have h := sum_translate (fun x => sg (f x)) t
  simp only [hadd, ht, sg_add, sg_one, mul_neg, mul_one, Finset.sum_neg_distrib] at h
  omega
end

section
variable {V W : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    [Fintype (Module.Dual F W)]

variable (B : V →ₗ[F] V →ₗ[F] W) (q : V → W)
    (hq : ∀ x a, q (x+a) = q x + q a + B a x)
    (hs : ∀ a : V, a ≠ 0 → Function.Surjective (B a))

def walsh (q : V → W) (χ : Module.Dual F W) : ℤ := ∑ x, sg (χ (q x))

include B hq hs in
theorem walsh_sq (χ : Module.Dual F W) (hc : χ ≠ 0) :
    walsh q χ * walsh q χ = Fintype.card V := by
  classical
  have hχ : ∃ t : W, χ t = 1 := by
    by_contra! hn
    apply hc
    ext t
    exact (f2_cases (χ t)).resolve_right (hn t)
  obtain ⟨t, ht⟩ := hχ
  calc
    walsh q χ * walsh q χ =
      ∑ a : V, ∑ x : V, sg (χ (q x)) * sg (χ (q (x+a))) := by
        unfold walsh
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
        simp_rw [add_comm x]
        rw [sum_translate (fun u : V => sg (χ (q u))) x]
    _ = ∑ a : V, sg (χ (q a)) * ∑ x : V, sg (χ ((B a) x)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [hq, map_add, map_add, sg_add, sg_add]
      calc
        _ = (sg (χ (q x)) * sg (χ (q x))) * (sg (χ (q a)) * sg (χ ((B a) x))) := by ring
        _ = _ := by rw [sg_sq, one_mul]
    _ = Fintype.card V := by
      have hz : q 0 = 0 := by
        have h := hq 0 0
        simpa using h
      have hcut : ∀ a : V, sg (χ (q a)) * ∑ x : V, sg (χ ((B a) x)) =
          if a = 0 then (Fintype.card V : ℤ) else 0 := by
        intro a
        by_cases h : a=0
        · subst a
          simp [hz]
        · obtain ⟨x,hx⟩ := hs a h t
          have hh : ∀ u v : V, χ ((B a) (u+v)) = χ ((B a) u) + χ ((B a) v) := by simp
          rw [character_sum_zero (fun x => χ ((B a) x)) hh x (by rw [hx,ht])]
          simp [h]
      simp_rw [hcut]
      simp

theorem dual_character_sum (x : W) : (∑ χ : Module.Dual F W, sg (χ x)) =
    if x = 0 then (Fintype.card (Module.Dual F W) : ℤ) else 0 := by
  classical
  by_cases h : x=0
  · subst x; simp
  · obtain ⟨χ,hχ⟩ := Module.Projective.exists_dual_eq_one F h
    rw [character_sum_zero (fun χ : Module.Dual F W => χ x) (by intro a b; rfl) χ hχ]
    simp [h]

theorem walsh_total_dvd :
    (Fintype.card (Module.Dual F W) : ℤ) ∣ ∑ χ : Module.Dual F W, walsh q χ := by
  classical
  unfold walsh
  rw [Finset.sum_comm]
  simp_rw [dual_character_sum]
  apply Finset.dvd_sum
  intro x _
  split <;> simp

end
end Rm2Obstruction

namespace Rm2Obstruction
open scoped BigOperators

theorem square_pow_two (w : ℤ) (m : ℕ) (h : w*w=2^m) :
    ∃ j : ℕ, m=2*j ∧ (w=(2:ℤ)^j ∨ w=-(2:ℤ)^j) := by
  have hn := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hn
  change w.natAbs*w.natAbs=(2:ℕ)^m at hn
  have hfac := congrArg (fun n : ℕ => n.factorization 2) hn
  rw [← sq, Nat.factorization_pow, Nat.factorization_pow_self Nat.prime_two] at hfac
  simp at hfac
  let j := w.natAbs.factorization 2
  have hm : m=2*j := by simpa [j, two_nsmul, two_mul] using hfac.symm
  refine ⟨j,hm,?_⟩
  rw [hm,mul_comm 2 j,pow_mul] at h
  have hp : (0:ℤ) < 2^j := by positivity
  by_cases hw : w=(2:ℤ)^j
  · exact Or.inl hw
  · right
    have hh : (w-(2:ℤ)^j)*(w+(2:ℤ)^j)=0 := by
      nlinarith
    rcases mul_eq_zero.mp hh with h1|h2
    · exact False.elim (hw (sub_eq_zero.mp h1))
    · linarith

theorem no_walsh_family {T : Type*} [Fintype T] [DecidableEq T] (zero : T)
    (m : ℕ) (hm : 4 ≤ m) (hc : Fintype.card T = 2^(m-1))
    (w : T → ℤ) (w0 : w zero = 2^m)
    (h : ∀ t, t ≠ zero → w t*w t=2^m)
    (hd : (Fintype.card T : ℤ) ∣ ∑ t, w t) : False := by
  have hcard : 1 < Fintype.card T := by rw [hc]; exact one_lt_pow₀ (by decide) (by omega)
  obtain ⟨t,ht⟩ := Fintype.exists_ne_of_one_lt_card hcard zero
  obtain ⟨j,hj,_⟩ := square_pow_two (w t) m (h t ht)
  have hj2 : 2≤j := by omega
  let s : T → ℤ := fun x => if w x = (2:ℤ)^j then 1 else -1
  have hs : ∀ x, x ≠ zero → w x=(2:ℤ)^j*s x := by
    intro x hx
    obtain ⟨k,hk,hw⟩ := square_pow_two (w x) m (h x hx)
    have : k=j := by omega
    subst k
    unfold s
    rcases hw with h1|h2
    · simp [h1]
    · rw [if_neg]
      · simp [h2]
      · intro he
        have hpos : (0:ℤ)<2^j := by positivity
        linarith
  let R := Finset.univ.erase zero
  have hr : (∑ t, w t)=2^m+(2:ℤ)^j * ∑ t ∈ R, s t := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ zero)]
    rw [w0,add_comm]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun t ht => hs t (Finset.mem_erase.mp ht).1)
  have hodd : (((∑ t ∈ R, s t : ℤ) : F)) = 1 := by
    push_cast
    have hh : ∀ t, (s t : F)=1 := by intro t; unfold s; split <;> decide
    simp_rw [hh]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrc : R.card=2^(m-1)-1 := by simp [R,hc]
    rw [hrc]
    have hm1 : m-1 = (m-2)+1 := by omega
    rw [hm1,pow_succ]
    have hpos : 0<2^(m-2) := by positivity
    have hx : (2^(m-2)*2-1:ℕ) + 1 = 2^(m-2)*2 := by omega
    have hcast := congrArg (fun n : ℕ => (n:F)) hx
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hcast
    have h2 : (2:F)=0 := by decide
    rw [h2,mul_zero] at hcast
    rcases f2_cases (((2^(m-2)*2-1 : ℕ):F)) with hz|ho
    · rw [hz,zero_add] at hcast
      exact False.elim (one_ne_zero hcast)
    · exact ho
  rw [hr,hc,Nat.cast_pow,Nat.cast_ofNat] at hd
  have hpow : (2:ℤ)^(j+1) ∣ 2^(m-1) := pow_dvd_pow _ (by omega)
  have hd2 : (2:ℤ)^(j+1) ∣ (2:ℤ)^m+(2:ℤ)^j*∑ t ∈ R,s t := dvd_trans hpow hd
  have hd3 := dvd_sub hd2 (pow_dvd_pow (2:ℤ) (show j+1≤m by omega))
  have hd4 : (2:ℤ)^(j+1) ∣ (2:ℤ)^j*∑ t ∈ R,s t := by simpa using hd3
  rw [pow_succ] at hd4
  have htwo : (2:ℤ) ∣ ∑ t ∈ R,s t := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^j ≠ 0)).mp hd4
  obtain ⟨z,hz⟩ := htwo
  rw [hz] at hodd
  push_cast at hodd
  have h2 : (2:F)=0 := by decide
  rw [h2,zero_mul] at hodd
  exact zero_ne_one hodd

end Rm2Obstruction


/-! Module: Affine -/
namespace Rm2Obstruction
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module F V]

abbrev Aff (V : Type*) [AddCommGroup V] [Module F V] := F × Module.Dual F V

def av (a : Aff V) (x : V) : F := a.1 + a.2 x
def ao : Aff V := (1,0)

@[simp] theorem av_zero (x : V) : av (0 : Aff V) x = 0 := by simp [av]
@[simp] theorem av_ao (x : V) : av (ao : Aff V) x = 1 := by simp [av,ao]
@[simp] theorem av_add (a b : Aff V) (x : V) : av (a+b) x = av a x + av b x := by
  simp [av]; ring
@[simp] theorem av_smul (r : F) (a : Aff V) (x : V) : av (r • a) x = r * av a x := by
  simp [av,smul_eq_mul,mul_add]
theorem av_shift (a : Aff V) (x t : V) : av a (x+t) = av a x + a.2 t := by
  simp [av,add_assoc]

theorem av_inj : Function.Injective (av : Aff V → V → F) := by
  intro a b h
  have h0 := congrFun h 0
  simp [av] at h0
  apply Prod.ext h0
  ext x
  have hx := congrFun h x
  simpa [av,h0] using hx

theorem exists_one (l : Module.Dual F V) (h : l ≠ 0) : ∃ x, l x=1 := by
  by_contra! hh
  apply h
  ext x
  exact (f2_cases (l x)).resolve_right (hh x)

theorem av_both (a : Aff V) (ha : a.2 ≠ 0) (e : F) : ∃ x, av a x = e := by
  obtain ⟨t,ht⟩ := exists_one a.2 ha
  by_cases h : a.1=e
  · exact ⟨0,by simp [av,h]⟩
  · refine ⟨t,?_⟩
    rcases f2_cases a.1 with h0|h1 <;> rcases f2_cases e with e0|e1 <;>
      simp_all [av,f2_add_self]

/-- Affine forms vanishing on a nonconstant affine hyperplane. -/
theorem annihilator_aff (a b : Aff V) (ha : a.2 ≠ 0)
    (h : ∀ x, av a x * av b x = 0) : b=0 ∨ b=ao+a := by
  obtain ⟨t,ht⟩ := exists_one a.2 ha
  have hv : ∀ x, av a x = 1 → av b x=0 := by
    intro x hx
    simpa [hx] using h x
  have hk : ∀ x, av a x = 0 → av b x=b.2 t := by
    intro x hx
    have h1 := hv (x+t) (by rw [av_shift,hx,ht]; simp)
    rw [av_shift] at h1
    have hs := congrArg (fun z : F => z+b.2 t) h1
    simpa [add_assoc,f2_add_self] using hs
  rcases f2_cases (b.2 t) with h0|h1
  · left; apply av_inj; funext x
    rcases f2_cases (av a x) with hx|hx
    · simp [hk x hx,h0]
    · simp [hv x hx]
  · right; apply av_inj; funext x
    rcases f2_cases (av a x) with hx|hx
    · simp [hk x hx,h1,hx]
    · simp [hv x hx,hx,f2_add_self]

def affMul (a : Aff V) : Aff V →ₗ[F] (V→F) where
  toFun b x := av a x * av b x
  map_add' b c := by funext x; simp [av_add,mul_add]
  map_smul' r b := by funext x; simp [av_smul,smul_eq_mul]; ring

theorem ker_affMul (a : Aff V) (ha : a.2 ≠ 0) :
    LinearMap.ker (affMul a) = Submodule.span F {ao+a} := by
  ext b
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hb
    have hh := annihilator_aff a b ha (fun x => congrFun hb x)
    rcases hh with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
  · rintro ⟨r,rfl⟩
    funext x
    change av a x * av (r • (ao+a)) x = 0
    simp only [av_smul,av_add,av_ao]
    rcases f2_cases (av a x) with hx|hx <;> simp [hx,f2_add_self]

theorem aff_range_finrank [Module.Finite F V] (a : Aff V) (ha : a.2 ≠ 0) :
    Module.finrank F (LinearMap.range (affMul a)) = Module.finrank F V := by
  have h := LinearMap.finrank_range_add_finrank_ker (affMul a)
  rw [ker_affMul a ha, finrank_span_singleton] at h
  · rw [Module.finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq] at h
    omega
  · intro hz
    have := congrArg Prod.snd hz
    simp [ao] at this
    exact ha this

end Rm2Obstruction


/-! Module: Syndrome -/
namespace Rm2Obstruction
variable {V W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
variable (Q : Submodule F (V→F))
    (hQ : ∀ a b : Aff V, affMul a b ∈ Q)
    (σ : Q →ₗ[F] W)

def am (a : Aff V) : Aff V →ₗ[F] Q :=
  (affMul a).codRestrict Q (hQ a)

@[simp] theorem am_val (a b : Aff V) (x : V) :
    (am Q hQ a b : V→F) x = av a x * av b x := rfl

def oneQ : Q := am Q hQ ao ao
@[simp] theorem oneQ_val (x : V) : (oneQ Q hQ : V→F) x = 1 := by simp [oneQ]

def linQ (a : Aff V) : Q := am Q hQ ao a
@[simp] theorem linQ_val (a : Aff V) (x : V) : (linQ Q hQ a : V→F) x = av a x := by simp [linQ]

def SupportMinimal : Prop :=
  ∀ u v : Q, σ u=0 → σ v=0 → u≠0 → v≠0 →
    (∀ x, (u:V→F) x≠0 → (v:V→F) x≠0) → u=v

theorem disjoint_zero (hmin : SupportMinimal Q σ) (u v : Q)
    (hu : σ u=0) (hv : σ v=0) (hne : u≠0)
    (hd : ∀ x, (u:V→F) x*(v:V→F) x=0) : v=0 := by
  by_contra hvn
  have hh : ∀ x, (u:V→F) x≠0 → ((u+v:Q):V→F) x≠0 := by
    intro x hx
    have hvx : (v:V→F) x=0 := (mul_eq_zero.mp (hd x)).resolve_left hx
    change (u:V→F) x+(v:V→F) x≠0
    simpa [hvx] using hx
  have hs : u+v≠0 := by
    intro he
    have : u=0 := by
      apply Subtype.ext
      funext x
      by_contra hx
      have := congrArg (fun q : Q => (q:V→F) x) he
      exact hh x hx this
    exact hne this
  have he := hmin u (u+v) hu (by simp [hu,hv]) hne hs hh
  exact hvn (by simpa using he.symm)

theorem both_pattern (a b : Aff V) (ha : a.2≠0) (hb : b.2≠0)
    (hab : a.2≠b.2) (e f : F) : ∃ x, av a x=e ∧ av b x=f := by
  let aa := if e=1 then a else ao+a
  let bb := if f=1 then b else ao+b
  have haa : aa.2=a.2 := by unfold aa; split <;> simp [ao]
  have hbb : bb.2=b.2 := by unfold bb; split <;> simp [ao]
  by_contra! h
  have hzero : ∀ x, av aa x * av bb x=0 := by
    intro x
    rcases f2_cases (av aa x) with hx|hx
    · simp [hx]
    rcases f2_cases (av bb x) with hy|hy
    · simp [hy]
    exfalso
    have he : av a x=e := by
      rcases f2_cases e with h0|h1
      · rw [h0]
        have ht : 1 + av a x = 1 := by simpa [aa,h0] using hx
        exact add_left_cancel (by simpa using ht : 1+av a x=1+0)
      · simpa [aa,h1] using hx
    have hf : av b x=f := by
      rcases f2_cases f with h0|h1
      · rw [h0]
        have ht : 1 + av b x = 1 := by simpa [bb,h0] using hy
        exact add_left_cancel (by simpa using ht : 1+av b x=1+0)
      · simpa [bb,h1] using hy
    exact h x he hf
  rcases annihilator_aff aa bb (haa ▸ ha) hzero with hz|hz
  · apply hb; rw [← hbb,hz]; rfl
  · have hh := congrArg Prod.snd hz
    simp [ao,haa,hbb] at hh
    exact hab hh.symm

theorem am_ker (a : Aff V) :
    LinearMap.ker (am Q hQ a) = LinearMap.ker (affMul a) := by
  ext b
  simp only [LinearMap.mem_ker]
  constructor
  · exact fun h => congrArg Subtype.val h
  · exact fun h => Subtype.ext h

theorem am_onto (a : Aff V) (ha : a.2≠0)
    (hW : Module.finrank F W ≤ Module.finrank F V)
    (hk : ∀ b, σ (am Q hQ a b)=0 → am Q hQ a b=0) :
    Function.Surjective (σ.comp (am Q hQ a)) := by
  let T := σ.comp (am Q hQ a)
  have he : LinearMap.ker T = LinearMap.ker (affMul a) := by
    rw [← am_ker Q hQ]
    ext b
    simp only [LinearMap.mem_ker, T, LinearMap.comp_apply]
    exact ⟨hk b,fun h => by simp [h]⟩
  have hr := LinearMap.finrank_range_add_finrank_ker T
  rw [he] at hr
  have hr2 := LinearMap.finrank_range_add_finrank_ker (affMul a)
  rw [aff_range_finrank a ha] at hr2
  have hdim : Module.finrank F (LinearMap.range T) = Module.finrank F V := by omega
  have hrange : LinearMap.range T = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have := Submodule.finrank_le (LinearMap.range T)
    omega)
  exact LinearMap.range_eq_top.mp hrange

end Rm2Obstruction

namespace Rm2Obstruction
open scoped BigOperators
variable {V W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
variable (Q : Submodule F (V→F))
    (hQ : ∀ a b : Aff V, affMul a b ∈ Q)
    (σ : Q →ₗ[F] W)

theorem add_self_module {M : Type*} [AddCommGroup M] [Module F M] (x : M) :
    x+x=0 := by
  rw [← two_smul F]
  have h : (2:F)=0 := by decide
  rw [h,zero_smul]

theorem flat_two_points (a b : Aff V) (ha : a.2≠0) (hb : b.2≠0)
    (hab : a.2≠b.2) (hm : 3≤Module.finrank F V) :
    ∃ x y : V, x≠y ∧ av a x=0 ∧ av b x=1 ∧ av a y=0 ∧ av b y=1 := by
  obtain ⟨x,hax,hbx⟩ := both_pattern a b ha hb hab 0 1
  let T := a.2.prod b.2
  have hd := LinearMap.finrank_range_add_finrank_ker T
  have h2 := Submodule.finrank_le (LinearMap.range T)
  rw [Module.finrank_prod,Module.finrank_self] at h2
  have hk : 0 < Module.finrank F (LinearMap.ker T) := by omega
  obtain ⟨t,ht⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hk
  have ht0 : (t:V) ≠ 0 := fun h => ht (Subtype.ext h)
  have hT : T t=0 := t.property
  have hA := congrArg Prod.fst hT
  have hB := congrArg Prod.snd hT
  refine ⟨x,x+t,?_,hax,hbx,?_,?_⟩
  · intro h
    apply ht0
    exact add_left_cancel (by simpa using h.symm : x+(t:V)=x+0)
  · rw [av_shift,hax]
    change a.2 (t:V)=0 at hA
    simpa using hA
  · rw [av_shift,hbx]
    have hbt : b.2 t=0 := hB
    simp [hbt]

/-- Nonconstant independent affine products, and their complements, cannot
belong to a sufficiently high-dimensional minimal code. -/
theorem forbid_pair (hmin : SupportMinimal Q σ)
    (hm : 3≤Module.finrank F V)
    (hW : Module.finrank F W ≤ Module.finrank F V)
    (a b : Aff V) (ha : a.2≠0) (hb : b.2≠0) (hab : a.2≠b.2)
    (u : Q) (hu : u=am Q hQ a b ∨ u=oneQ Q hQ+am Q hQ a b) :
    σ u≠0 := by
  intro hu0
  let r := am Q hQ a b
  obtain ⟨z,haz,hbz⟩ := both_pattern a b ha hb hab 1 1
  obtain ⟨v,hav,hbv⟩ := both_pattern a b ha hb hab 1 0
  obtain ⟨w,haw,hbw⟩ := both_pattern a b ha hb hab 0 1
  have hune : u≠0 := by
    intro he
    rcases hu with h|h
    · have hh := congrArg (fun g : Q => (g : V→F) z) (h.symm.trans he)
      simp [haz,hbz] at hh
    · have hh := congrArg (fun g : Q => (g : V→F) v) (h.symm.trans he)
      change (oneQ Q hQ:V→F) v + (am Q hQ a b:V→F) v = 0 at hh
      simp [hav,hbv] at hh
  have hzero : ∀ g : Q, σ g=0 → (∀ x, (r:V→F) x*(g:V→F) x=0) → g=0 ∨ g=u := by
    intro g hg hd
    rcases hu with he|he
    · left
      apply disjoint_zero Q σ hmin u g hu0 hg hune
      simpa [he,r] using hd
    · by_cases hh : g=0
      · exact Or.inl hh
      right
      apply hmin g u hg hu0 hh hune
      intro x hx
      have h0 : (r:V→F) x = 0 := (mul_eq_zero.mp (hd x)).resolve_right hx
      rw [he]
      change (oneQ Q hQ:V→F) x+(r:V→F) x ≠ 0
      simp [h0]
  have hd_a : ∀ c x, (r:V→F) x*(am Q hQ (ao+a) c:V→F) x=0 := by
    intro c x
    rcases f2_cases (av a x) with h|h <;> simp [r,h,f2_add_self]
  have hd_b : ∀ c x, (r:V→F) x*(am Q hQ (ao+b) c:V→F) x=0 := by
    intro c x
    rcases f2_cases (av b x) with h|h <;> simp [r,h,f2_add_self]
  have hnot_a : ∀ c, am Q hQ (ao+a) c ≠ u := by
    intro c he
    rcases hu with h|h
    · have hh := congrArg (fun g : Q => (g:V→F) z) (he.trans h)
      simp [haz,hbz,f2_add_self] at hh
    · have hh := congrArg (fun g : Q => (g:V→F) v) (he.trans h)
      change (am Q hQ (ao+a) c:V→F) v =
        (oneQ Q hQ:V→F) v+(am Q hQ a b:V→F) v at hh
      simp [hav,hbv,f2_add_self] at hh
  have hnot_b : ∀ c, am Q hQ (ao+b) c ≠ u := by
    intro c he
    rcases hu with h|h
    · have hh := congrArg (fun g : Q => (g:V→F) z) (he.trans h)
      simp [haz,hbz,f2_add_self] at hh
    · have hh := congrArg (fun g : Q => (g:V→F) w) (he.trans h)
      change (am Q hQ (ao+b) c:V→F) w =
        (oneQ Q hQ:V→F) w+(am Q hQ a b:V→F) w at hh
      simp [haw,hbw,f2_add_self] at hh
  have honto := am_onto Q hQ σ (ao+b) (by simpa [ao] using hb) hW
    (fun c hc => (hzero _ hc (hd_b c)).resolve_right (hnot_b c))
  obtain ⟨x,y,hxy,hax,hbx,hay,hby⟩ := flat_two_points a b ha hb hab hm
  have hsub : y-x≠0 := sub_ne_zero.mpr hxy.symm
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F hsub
  let c : Aff V := (1+l x,l)
  have hcx : av c x=1 := by simp [c,av,add_assoc,f2_add_self]
  have hcy : av c y=0 := by
    rw [map_sub] at hl
    have hsub : l y + l x = 1 := by
      have hn : -(l x)=l x := by
        rcases f2_cases (l x) with h|h <;> simp [h]
      simpa [sub_eq_add_neg,hn] using hl
    unfold av c
    rw [add_assoc,add_comm (l x) (l y),hsub,f2_add_self]
  let g := am Q hQ (ao+a) c
  obtain ⟨d,hd⟩ := honto (σ g)
  let g' := am Q hQ (ao+b) d
  have hs : σ (g+g')=0 := by
    change σ.comp (am Q hQ (ao+b)) d = σ g at hd
    simp [g', ← LinearMap.comp_apply, hd,add_self_module]
  have hvanish : ∀ t, (r:V→F) t*((g+g':Q):V→F) t=0 := by
    intro t
    change _ * ((g:V→F) t+(g':V→F) t)=0
    rw [mul_add,hd_a c t,hd_b d t,add_zero]
  have hx : ((g+g':Q):V→F) x=1 := by
    change (g:V→F) x+(g':V→F) x=1
    simp [g,g',hax,hbx,hcx,f2_add_self]
  have hy : ((g+g':Q):V→F) y=0 := by
    change (g:V→F) y+(g':V→F) y=0
    simp [g,g',hay,hby,hcy,f2_add_self]
  rcases hzero _ hs hvanish with hh|hh
  · rw [hh] at hx
    exact zero_ne_one hx
  · rw [hh] at hx hy
    rcases hu with h|h
    · rw [h] at hx
      simp [hax,hbx] at hx
    · rw [h] at hy
      change (oneQ Q hQ:V→F) y+(am Q hQ a b:V→F) y=0 at hy
      simp [hay,hby] at hy

end Rm2Obstruction

namespace Rm2Obstruction
variable {V W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
variable (Q : Submodule F (V→F))
    (hQ : ∀ a b : Aff V, affMul a b ∈ Q)
    (σ : Q →ₗ[F] W)

theorem degenerate_product (a b : Aff V) (hb : b.2=0 ∨ b.2=a.2) :
    am Q hQ a b=0 ∨ am Q hQ a b=linQ Q hQ a := by
  rcases hb with hb|hb
  · rcases f2_cases b.1 with h|h
    · left; apply Subtype.ext; funext x; simp [av,hb,h]
    · right; apply Subtype.ext; funext x; simp [av,hb,h]
  · by_cases he : a.1=b.1
    · right
      have h : a=b := Prod.ext he hb.symm
      subst b
      apply Subtype.ext
      funext x
      simp [f2_mul_self]
    · left
      have h : b=ao+a := by
        apply Prod.ext
        · rcases f2_cases a.1 with h0|h1 <;> rcases f2_cases b.1 with k0|k1 <;> simp_all [ao,f2_add_self]
        · simp [ao,hb]
      subst b
      apply Subtype.ext
      funext x
      rcases f2_cases (av a x) with h|h <;> simp [h,f2_add_self]

theorem affine_syndrome (hmin : SupportMinimal Q σ)
    (hm : 3≤Module.finrank F V)
    (hW : Module.finrank F W ≤ Module.finrank F V)
    (h1 : σ (oneQ Q hQ)≠0) (a : Aff V) :
    σ (linQ Q hQ a)=0 ∨ σ (linQ Q hQ a)=σ (oneQ Q hQ) := by
  by_cases ha : a.2=0
  · rcases f2_cases a.1 with h|h
    · left
      have hz : a=0 := Prod.ext h ha
      simp [hz,linQ,am,affMul]
    · right
      have he : a=ao := Prod.ext h ha
      simp [he,linQ,oneQ]
  by_cases hz : σ (linQ Q hQ a)=0
  · exact Or.inl hz
  right
  have onto := am_onto Q hQ σ a ha hW (fun b hb => by
    by_cases hb' : b.2=0 ∨ b.2=a.2
    · rcases degenerate_product Q hQ a b hb' with h|h
      · exact h
      · exact False.elim (hz (h ▸ hb))
    · exfalso
      exact forbid_pair Q hQ σ hmin hm hW a b ha (fun h => hb' (Or.inl h))
        (fun h => hb' (Or.inr h.symm)) _ (Or.inl rfl) hb)
  obtain ⟨b,hb⟩ := onto (σ (oneQ Q hQ))
  change σ (am Q hQ a b) = σ (oneQ Q hQ) at hb
  by_cases hb' : b.2=0 ∨ b.2=a.2
  · rcases degenerate_product Q hQ a b hb' with h|h
    · exact False.elim (h1 (by simpa [h] using hb.symm))
    · simpa [h] using hb
  · exfalso
    apply forbid_pair Q hQ σ hmin hm hW a b ha (fun h => hb' (Or.inl h))
      (fun h => hb' (Or.inr h.symm)) (oneQ Q hQ+am Q hQ a b) (Or.inr rfl)
    simp [hb,add_self_module]

def qW := Submodule.span F {σ (oneQ Q hQ)}

def Bmap (a b : Module.Dual F V) : W ⧸ qW Q hQ σ :=
  (qW Q hQ σ).mkQ (σ (am Q hQ (0,a) (0,b)))

theorem Bmap_symm (a b : Module.Dual F V) :
    Bmap Q hQ σ a b = Bmap Q hQ σ b a := by
  unfold Bmap
  congr 2
  apply Subtype.ext
  funext x
  simp [mul_comm]

def Blinear : Module.Dual F V →ₗ[F] Module.Dual F V →ₗ[F] (W ⧸ qW Q hQ σ) where
  toFun a := {
    toFun := Bmap Q hQ σ a
    map_add' b c := by
      unfold Bmap
      rw [← map_add,← map_add]
      congr 2
      apply Subtype.ext
      funext x
      simp [av,mul_add]
    map_smul' s b := by
      unfold Bmap
      rw [RingHom.id_apply,← map_smul,← map_smul]
      congr 2
      apply Subtype.ext
      funext x
      simp [av,smul_eq_mul]
      ring
  }
  map_add' a b := by
    ext c
    change Bmap Q hQ σ (a+b) c = Bmap Q hQ σ a c+Bmap Q hQ σ b c
    unfold Bmap
    rw [← map_add,← map_add]
    congr 2
    apply Subtype.ext
    funext x
    simp [av,add_mul]
  map_smul' s a := by
    ext b
    change Bmap Q hQ σ (s • a) b = s • Bmap Q hQ σ a b
    unfold Bmap
    rw [← map_smul,← map_smul]
    congr 2
    apply Subtype.ext
    funext x
    simp [av,smul_eq_mul,mul_assoc]

theorem B_alt (hmin : SupportMinimal Q σ)
    (hm : 3≤Module.finrank F V)
    (hW : Module.finrank F W ≤ Module.finrank F V)
    (h1 : σ (oneQ Q hQ)≠0) (a : Module.Dual F V) :
    Blinear Q hQ σ a a=0 := by
  change Bmap Q hQ σ a a=0
  unfold Bmap
  have he : am Q hQ (0,a) (0,a)=linQ Q hQ (0,a) := by
    apply Subtype.ext
    funext x
    simp [f2_mul_self]
  rw [he]
  apply (Submodule.Quotient.mk_eq_zero _).2
  rcases affine_syndrome Q hQ σ hmin hm hW h1 (0,a) with h|h
  · rw [h]; exact Submodule.zero_mem _
  · rw [h]; exact Submodule.subset_span (Set.mem_singleton _)

theorem B_nondeg (hmin : SupportMinimal Q σ)
    (hm : 3≤Module.finrank F V)
    (hW : Module.finrank F W ≤ Module.finrank F V)
    (h1 : σ (oneQ Q hQ)≠0)
    (a b : Module.Dual F V) (ha : a≠0) (hb : b≠0) (hab : a≠b) :
    Blinear Q hQ σ a b≠0 := by
  intro h
  change Bmap Q hQ σ a b=0 at h
  unfold Bmap at h
  have hh := (Submodule.Quotient.mk_eq_zero _).1 h
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hh
  rcases f2_cases s with h0|h1'
  · simp [h0] at hs
    exact forbid_pair Q hQ σ hmin hm hW (0,a) (0,b) ha hb hab _ (Or.inl rfl) hs.symm
  · simp [h1'] at hs
    apply forbid_pair Q hQ σ hmin hm hW (0,a) (0,b) ha hb hab _ (Or.inr rfl)
    simp [← hs,add_self_module]

theorem B_onto (hmin : SupportMinimal Q σ)
    (hm : 3≤Module.finrank F V)
    (hW : Module.finrank F W ≤ Module.finrank F V)
    (h1 : σ (oneQ Q hQ)≠0)
    (a : Module.Dual F V) (ha : a≠0) :
    Function.Surjective (Blinear Q hQ σ a) := by
  let T := Blinear Q hQ σ a
  have hk : LinearMap.ker T = Submodule.span F {a} := by
    ext b
    simp only [LinearMap.mem_ker,Submodule.mem_span_singleton]
    constructor
    · intro h
      by_cases hb : b=0
      · exact ⟨0,by simp [hb]⟩
      by_cases hh : b=a
      · exact ⟨1,by simp [hh]⟩
      exact False.elim (B_nondeg Q hQ σ hmin hm hW h1 a b ha hb (Ne.symm hh) h)
    · rintro ⟨r,rfl⟩
      simp [T,B_alt Q hQ σ hmin hm hW h1 a]
  have hr := LinearMap.finrank_range_add_finrank_ker T
  rw [hk,finrank_span_singleton ha,Subspace.dual_finrank_eq] at hr
  have hquot := Submodule.finrank_quotient_add_finrank (qW Q hQ σ)
  have hspan : Module.finrank F (qW Q hQ σ)=1 := finrank_span_singleton h1
  rw [hspan] at hquot
  have hrange := Submodule.finrank_le (LinearMap.range T)
  have htop : LinearMap.range T = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  exact LinearMap.range_eq_top.mp htop

end Rm2Obstruction

namespace Rm2Obstruction
variable {V W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
variable (Q : Submodule F (V→F))
    (hQ : ∀ a b : Aff V, affMul a b ∈ Q)
    (σ : Q →ₗ[F] W)

theorem B_dim (hmin : SupportMinimal Q σ)
    (hm : 3≤Module.finrank F V)
    (hW : Module.finrank F W ≤ Module.finrank F V)
    (h1 : σ (oneQ Q hQ)≠0) :
    Module.finrank F (W ⧸ qW Q hQ σ) = Module.finrank F V - 1 := by
  have hp : 0 < Module.finrank F (Module.Dual F V) := by rw [Subspace.dual_finrank_eq]; omega
  obtain ⟨a,ha⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  let T := Blinear Q hQ σ a
  have hk : LinearMap.ker T = Submodule.span F {a} := by
    ext b
    simp only [LinearMap.mem_ker,Submodule.mem_span_singleton]
    constructor
    · intro h
      by_cases hb : b=0
      · exact ⟨0,by simp [hb]⟩
      by_cases hh : b=a
      · exact ⟨1,by simp [hh]⟩
      exact False.elim (B_nondeg Q hQ σ hmin hm hW h1 a b ha hb (Ne.symm hh) h)
    · rintro ⟨r,rfl⟩
      simp [T,B_alt Q hQ σ hmin hm hW h1 a]
  have hr := LinearMap.finrank_range_add_finrank_ker T
  rw [hk,finrank_span_singleton ha,Subspace.dual_finrank_eq] at hr
  have htop : LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.mpr (B_onto Q hQ σ hmin hm hW h1 a ha)
  rw [htop,finrank_top] at hr
  omega

theorem quadratic_exists {D E : Type*} [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup E] [Module F E]
    (B : D →ₗ[F] D →ₗ[F] E) (ha : ∀ a,B a a=0)
    (hs : ∀ a b,B a b=B b a) :
    ∃ q : D→E, ∀ x a, q (x+a)=q x+q a+B a x := by
  classical
  let b := Module.finBasis F D
  let T : D →ₗ[F] D →ₗ[F] E :=
    b.constr F (fun i => b.constr F (fun j => if i<j then B (b i) (b j) else 0))
  have hT : ∀ i j, T (b i) (b j) = if i<j then B (b i) (b j) else 0 := by
    intro i j
    unfold T
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  have hst : T+T.flip=B := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change T (b i) (b j) + T (b j) (b i) = B (b i) (b j)
    rw [hT,hT]
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt_of_ge h.le]
    · subst j; simp [ha]
    · simp [h,not_lt_of_ge h.le,hs]
  refine ⟨fun x => T x x, ?_⟩
  intro x a
  have h := congrArg (fun L : D →ₗ[F] D →ₗ[F] E => L a x) hst
  change T a x+T x a=B a x at h
  simp only [map_add,LinearMap.add_apply]
  rw [← h]
  abel

theorem syndrome_impossible
    (hmin : SupportMinimal Q σ) (hm : 4≤Module.finrank F V)
    (hW : Module.finrank F W ≤ Module.finrank F V)
    (h1 : σ (oneQ Q hQ)≠0) : False := by
  classical
  let D := Module.Dual F V
  let E := W ⧸ qW Q hQ σ
  let β := Blinear Q hQ σ
  have alt := B_alt Q hQ σ hmin (by omega) hW h1
  have symm : ∀ a b : D, β a b=β b a := Bmap_symm Q hQ σ
  obtain ⟨q,hq⟩ := quadratic_exists β alt symm
  have hsurj := B_onto Q hQ σ hmin (by omega) hW h1
  have hdim := B_dim Q hQ σ hmin (by omega) hW h1
  letI : Fintype D := Fintype.ofEquiv _ (Module.finBasis F D).equivFun.toEquiv.symm
  letI : Fintype E := Fintype.ofEquiv _ (Module.finBasis F E).equivFun.toEquiv.symm
  letI : Fintype (Module.Dual F E) := Fintype.ofEquiv _ (Module.finBasis F (Module.Dual F E)).equivFun.toEquiv.symm
  have hD : Fintype.card D=2^(Module.finrank F V) := by
    rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
    rfl
  have hE : Fintype.card (Module.Dual F E)=2^(Module.finrank F V-1) := by
    rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
    change Fintype.card F ^ Module.finrank F (W ⧸ qW Q hQ σ)=_
    rw [hdim]
    rfl
  apply no_walsh_family (0 : Module.Dual F E) (Module.finrank F V) hm hE (walsh q)
  · unfold walsh
    simp only [LinearMap.zero_apply,sg_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    change (Fintype.card D : ℤ)=_
    rw [hD,Nat.cast_pow,Nat.cast_ofNat]
  · intro χ hχ
    rw [walsh_sq β q hq hsurj χ hχ,hD]
    norm_cast
  · exact walsh_total_dvd q

end Rm2Obstruction


/-! Module: Ambient -/
namespace Rm2Obstruction
open scoped BigOperators
open Boundless.Problems.Curated.MinimalCodesRm2Dimension

abbrev V (m : ℕ) := Fin m → F
abbrev Pr (m : ℕ) := {p : Fin m × Fin m // p.1<p.2}
abbrev Idx (m : ℕ) := Unit ⊕ (Fin m ⊕ Pr m)

def gen (m : ℕ) : Idx m → (V m → F)
  | .inl _ => fun _ => 1
  | .inr (.inl i) => fun x => x i
  | .inr (.inr p) => fun x => x p.1.1*x p.1.2

def RM (m : ℕ) : Submodule F (V m→F) := Submodule.span F (Set.range (gen m))

theorem gen_mem (m : ℕ) (i : Idx m) : gen m i ∈ RM m :=
  Submodule.subset_span ⟨i,rfl⟩

theorem const_mem (m : ℕ) (c : F) : (fun _ : V m => c) ∈ RM m := by
  have h := (RM m).smul_mem c (gen_mem m (.inl ()))
  have he : c • gen m (.inl ()) = (fun _ : V m => c) := by funext x; simp [gen,Pi.smul_apply,smul_eq_mul]
  rwa [he] at h

theorem coord_mem (m : ℕ) (i : Fin m) : (fun x : V m => x i) ∈ RM m :=
  gen_mem m (.inr (.inl i))

theorem monomial_mem (m : ℕ) (i j : Fin m) : (fun x : V m => x i*x j) ∈ RM m := by
  rcases lt_trichotomy i j with h|h|h
  · exact gen_mem m (.inr (.inr ⟨(i,j),h⟩))
  · subst j
    simpa only [f2_mul_self] using coord_mem m i
  · simpa [gen,mul_comm] using gen_mem m (.inr (.inr ⟨(j,i),h⟩))

theorem dim_RM_le (m : ℕ) : Module.finrank F (RM m) ≤ m*(m-1)/2+m+1 := by
  have h := finrank_range_le_card (R:=F) (gen m)
  have hp : Fintype.card (Pr m) = m.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin m)))
  simp [Idx,hp,Nat.choose_two_right] at h
  unfold RM
  exact h.trans (by omega)

theorem original_mem {m : ℕ} {f : V m → F} (hf : InRM2 f) : f∈RM m := by
  rcases hf with ⟨c,l,P,h⟩
  have he : f = (fun _ => c) + (∑ i : Fin m, l i • (fun x : V m => x i)) +
    ∑ i : Fin m, ∑ j : Fin m, if i<j then P i j • (fun x : V m => x i*x j) else 0 := by
    funext x
    rw [h]
    simp [evalQuadratic,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← mul_assoc]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all [mul_assoc]
  rw [he]
  refine (RM m).add_mem ((RM m).add_mem (const_mem m c) ((RM m).sum_mem (fun i _ => (RM m).smul_mem _ (coord_mem m i)))) ?_
  apply (RM m).sum_mem
  intro i _
  apply (RM m).sum_mem
  intro j _
  split
  · exact (RM m).smul_mem _ (monomial_mem m i j)
  · exact (RM m).zero_mem

theorem dual_coord (m : ℕ) (a : Module.Dual F (V m)) (x : V m) :
    a x = ∑ i : Fin m, a (Pi.basisFun F (Fin m) i) * x i := by
  conv_lhs => rw [← (Pi.basisFun F (Fin m)).sum_repr x]
  simp [smul_eq_mul,mul_comm]

theorem aff_product_mem (m : ℕ) (a b : Aff (V m)) : affMul a b ∈ RM m := by
  let A := fun i : Fin m => a.2 (Pi.basisFun F (Fin m) i)
  let B := fun i : Fin m => b.2 (Pi.basisFun F (Fin m) i)
  have he : affMul a b = (fun _ => a.1*b.1) +
      (∑ i : Fin m, (a.1*B i) • (fun x : V m => x i)) +
      (∑ i : Fin m, (b.1*A i) • (fun x : V m => x i)) +
      ∑ i : Fin m, ∑ j : Fin m, (A i*B j) • (fun x : V m => x i*x j) := by
    funext x
    change av a x*av b x = _
    simp only [av,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [dual_coord m a.2 x,dual_coord m b.2 x]
    change (a.1+∑ i,A i*x i)*(b.1+∑ j,B j*x j) =
      a.1*b.1 + (∑ i,(a.1*B i)*x i) + (∑ i,(b.1*A i)*x i) +
      ∑ i,∑ j,(A i*B j)*(x i*x j)
    calc
      _ = a.1*b.1 + a.1*(∑ j,B j*x j) + b.1*(∑ i,A i*x i) +
          (∑ i,A i*x i)*(∑ j,B j*x j) := by ring
      _ = _ := by
        rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        simp only [mul_assoc]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [he]
  exact (RM m).add_mem ((RM m).add_mem ((RM m).add_mem (const_mem m _) ((RM m).sum_mem (fun i _ => (RM m).smul_mem _ (coord_mem m i)))) ((RM m).sum_mem (fun i _ => (RM m).smul_mem _ (coord_mem m i)))) ((RM m).sum_mem (fun i _ => (RM m).sum_mem (fun j _ => (RM m).smul_mem _ (monomial_mem m i j))))

end Rm2Obstruction


/-! Module: FinalProof -/
namespace Rm2Obstruction
open Boundless.Problems.Curated.MinimalCodesRm2Dimension
open scoped BigOperators
noncomputable section

def codeSub {m k : ℕ} (C : Finset (V m→F)) (h : IsMinimalSubcodeOfRM2 C k) :
    Submodule F (RM m) where
  carrier := {f | (f : V m→F) ∈ C}
  zero_mem' := h.1
  add_mem' := fun hu hv => h.2.1 _ hu _ hv
  smul_mem' c f hf := by
    rcases f2_cases c with h0|h1
    · simpa [h0] using h.1
    · simpa [h1] using hf

def codeEquiv {m k : ℕ} (C : Finset (V m→F)) (h : IsMinimalSubcodeOfRM2 C k) :
    codeSub C h ≃ {f : V m→F // f∈C} where
  toFun f := ⟨f.val.val,f.property⟩
  invFun f := ⟨⟨f.val,original_mem (h.2.2.1 _ f.property)⟩,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem code_dim {m k : ℕ} (C : Finset (V m→F)) (h : IsMinimalSubcodeOfRM2 C k) :
    Module.finrank F (codeSub C h)=k := by
  classical
  letI : Fintype (codeSub C h) := Fintype.ofFinite _
  have hc := Fintype.card_congr (codeEquiv C h)
  rw [Module.card_eq_pow_finrank (K:=F)] at hc
  have h1 := h.2.2.2.1
  simp [Fintype.card_coe, h1] at hc
  exact hc

theorem no_large_code {m k : ℕ} (hm : 4≤m) (hk : m*(m-1)/2<k)
    (C : Finset (V m→F)) (h : IsMinimalSubcodeOfRM2 C k) : False := by
  classical
  let A := codeSub C h
  let Q := RM m
  let W := Q ⧸ A
  let σ : Q →ₗ[F] W := A.mkQ
  have hdim : Module.finrank F Q ≤ m*(m-1)/2+m+1 := dim_RM_le m
  have hd := Submodule.finrank_quotient_add_finrank A
  change Module.finrank F W + Module.finrank F A = Module.finrank F Q at hd
  rw [show Module.finrank F A=k from code_dim C h] at hd
  have hV : Module.finrank F (V m)=m := by simp [V,Module.finrank_pi]
  have hW : Module.finrank F W≤Module.finrank F (V m) := by omega
  have hmin : SupportMinimal Q σ := by
    intro u v hu hv hune hvne hsub
    have huc : (u:V m→F)∈C := (Submodule.Quotient.mk_eq_zero _).mp hu
    have hvc : (v:V m→F)∈C := (Submodule.Quotient.mk_eq_zero _).mp hv
    have hu0 : (u:V m→F)≠0 := fun e => hune (Subtype.ext e)
    have hv0 : (v:V m→F)≠0 := fun e => hvne (Subtype.ext e)
    have hs : support (u:V m→F) ⊆ support (v:V m→F) := by
      intro x hx
      simpa [support] using hsub x (by simpa [support] using hx)
    apply Subtype.ext
    exact h.2.2.2.2 _ huc _ hvc hu0 hv0 hs
  have h1 : σ (oneQ Q (aff_product_mem m)) ≠ 0 := by
    intro he
    have h1C : (1 : V m→F) ∈ C := by
      have hh : ((oneQ Q (aff_product_mem m)):V m→F) ∈ C := (Submodule.Quotient.mk_eq_zero _).mp he
      convert hh using 1
      funext x
      simp
    have hsubset : C ⊆ {0,1} := by
      intro f hf
      by_cases h0 : f=0
      · simp [h0]
      have hh : f=(1:V m→F) := h.2.2.2.2 f hf 1 h1C h0 (by simp) (by
        intro x hx
        simp [support])
      simp [hh]
    have hc := Finset.card_le_card hsubset
    simp at hc
    rw [h.2.2.2.1] at hc
    have hk2 : 2≤k := by
      have hmul : 3 ≤ m-1 := by omega
      have hh : 4*3≤m*(m-1) := Nat.mul_le_mul hm hmul
      omega
    have hpow : (2:ℕ)^2≤2^k := Nat.pow_le_pow_right (by decide) hk2
    omega
  exact syndrome_impossible Q (aff_product_mem m) σ hmin (by omega) hW h1

theorem refutes_original : ¬ Goal := by
  intro h
  obtain ⟨m,k,hm,hk,C,hC⟩ := h 4
  exact no_large_code hm hk C hC

end
end Rm2Obstruction

theorem BR.solution : ¬ Boundless.Problems.Curated.MinimalCodesRm2Dimension.Goal :=
  Rm2Obstruction.refutes_original
