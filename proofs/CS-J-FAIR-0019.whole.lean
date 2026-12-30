import Boundless.Problems.Curated.CS_J_FAIR_0019
/- CS-J-FAIR-0019. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0019
open Set Finset
variable {U K : Type} [Fintype K]

namespace LP
open scoped Pointwise
variable (a : U → K → ℝ) (b : U → ℝ)

theorem mix (u : U) (x y : K → ℝ) (c d : ℝ) :
    lin (a u) (c • x + d • y) = c*lin (a u) x + d*lin (a u) y := by
  simp only [lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem cont (u : U) : Continuous (fun x => lin (a u) x) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

def region (J : Finset U) : Set (J → ℝ) :=
  {v | ∃ x ∈ Icc (0 : K → ℝ) 1, ∀ i : J, lin (a i.val) x ≤ v i}

theorem expand {T : Type} [Fintype T] [DecidableEq T]
    (f : (T → ℝ) →ₗ[ℝ] ℝ) (x : T → ℝ) :
    f x = ∑ t, f (Pi.single t 1) * x t := by
  have e : (∑ t, x t • (Pi.single t 1 : T → ℝ)) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ t, x t • (Pi.single t 1 : T → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem sep (J : Finset U) (hn : (fun i : J => b i.val) ∉ region a J) :
    ∃ z : J → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ x ∈ Icc (0 : K → ℝ) 1,
      (∑ i, z i*b i.val) < ∑ i : J, z i*lin (a i.val) x := by
  classical
  let R := fun (x : K → ℝ) (i : J) => lin (a i.val) x
  let D : Set (K → ℝ) := Icc (0 : K → ℝ) 1
  have closed : IsClosed (region a J) := by
    have eq : region a J = (R '' D) + Set.Ici 0 := by
      ext b
      rw [Set.mem_add]
      constructor
      · rintro ⟨x,hx,h⟩
        exact ⟨_,⟨x,hx,rfl⟩,b-R x,sub_nonneg.mpr (show R x ≤ b from h),add_sub_cancel _ _⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,c,hc,rfl⟩
        exact ⟨x,hx,show R x ≤ R x+c from le_add_of_nonneg_right hc⟩
    rw [eq]
    exact isClosed_Ici.add_left_of_isCompact
      (isCompact_Icc.image (continuous_pi (f:=R) (fun i => cont a i.val)))
  have cv : Convex ℝ (region a J) := by
    rintro _ ⟨x,hx,ux⟩ _ ⟨y,hy,uy⟩ c d ha hh h
    exact ⟨_,convex_Icc _ _ hx hy ha hh h, fun i => (mix a i.val x y c d).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left (ux i) ha) (mul_le_mul_of_nonneg_left (uy i) hh))⟩
  obtain ⟨f,u,hr,hsep⟩ := geometric_hahn_banach_point_closed cv closed hn
  refine ⟨fun i => f (Pi.single i 1),?_,?_⟩
  · intro i
    let e : J → ℝ := Pi.single i 1
    let y := R 0
    have h0 : (0 : K → ℝ) ∈ D := ⟨le_rfl,zero_le_one⟩
    have h := hsep y ⟨0,h0,fun _ => le_rfl⟩
    by_contra! he
    change f e < 0 at he
    let c := (u-f y)/f e
    have hc : 0 < c := div_pos_of_neg_of_neg (sub_neg.mpr h) he
    have m : y ≤ y + c • e := by
      apply le_add_of_nonneg_right
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,Pi.zero_apply]
      split <;> simp [hc.le]
    have k := hsep _ ⟨0,h0,m⟩
    rw [map_add,map_smul,smul_eq_mul,show c*f e = u-f y from div_mul_cancel₀ _ he.ne] at k
    linarith
  intro x hx
  have h := hr.trans (hsep (R x) ⟨x,hx,fun _ => le_rfl⟩)
  change f.toLinearMap (fun i : J => b i.val) < f.toLinearMap (R x) at h
  rw [expand,expand f.toLinearMap (R x)] at h
  exact h

theorem combine (J : Finset U) (z : J → ℝ) (x : K → ℝ) :
    ∑ i : J, z i*lin (a i.val) x = ∑ k, (∑ i : J, z i*a i.val k)*x k := by
  simp only [lin,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem exactTest : (∃ x ∈ Icc (0 : K → ℝ) 1, ∀ u, lin (a u) x ≤ b u) ↔ test a b := by
  classical
  constructor
  · rintro ⟨x,hx,h⟩ J _ z hz
    refine le_trans ?_ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i.val) (hz i))
    rw [combine]
    apply sum_le_sum
    intro k _
    generalize ∑ i : J, z i*a i.val k = v
    rcases le_total 0 v with h|h
    · exact (min_le_left _ _).trans (mul_nonneg h (hx.1 k))
    · exact (min_le_right _ _).trans (by simpa using mul_le_mul_of_nonpos_left (show x k ≤ 1 from hx.2 k) h)
  intro h
  let C := fun u => Icc (0 : K → ℝ) 1 ∩ {x | lin (a u) x ≤ b u}
  have cv (u : U) : Convex ℝ (C u) := by
    rintro x ⟨hx,ux⟩ y ⟨hy,uy⟩ c d hc hd eq
    refine ⟨convex_Icc _ _ hx hy hc hd eq,?_⟩
    change lin _ _ ≤ _
    rw [mix]
    exact (add_le_add (mul_le_mul_of_nonneg_left ux hc) (mul_le_mul_of_nonneg_left uy hd)).trans
      (by rw [← add_mul,eq,one_mul])
  have cp (u : U) : IsCompact (C u) :=
    isCompact_Icc.inter_right (isClosed_le (cont a u) continuous_const)
  by_cases hu : Nonempty U
  case neg => exact ⟨0,⟨le_rfl,zero_le_one⟩,fun u => (hu ⟨u⟩).elim⟩
  have inter : (⋂ u, C u).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜:=ℝ) cv cp
    intro J hj
    rw [Module.finrank_pi] at hj
    have hh : (fun i : J => b i.val) ∈ region a J := by
      by_contra no
      obtain ⟨z,hz,lt⟩ := sep a b J no
      let v := fun k => ∑ i : J, z i*a i.val k
      let x := fun k => if v k < 0 then (1:ℝ) else 0
      have hx : x ∈ Icc (0 : K → ℝ) 1 := by
        constructor <;> intro i <;> simp [x] <;> split <;> norm_num
      have m := lt x hx
      rw [combine] at m
      refine m.not_ge (le_trans ?_ (h J hj z hz))
      apply sum_le_sum
      intro k _
      change v k * x k ≤ min 0 (v k)
      unfold x
      split <;> simp <;> linarith
    obtain ⟨x,hx,hb⟩ := hh
    exact ⟨x,mem_iInter₂.mpr fun i hi => ⟨hx,hb ⟨i,hi⟩⟩⟩
  obtain ⟨x,hx⟩ := inter
  exact ⟨x,(mem_iInter.mp hx hu.some).1,fun i => (mem_iInter.mp hx i).2⟩
end LP

variable {S : Type} [Fintype S]

namespace Model
variable (P : U → Pop K) (D : U → S → ℝ) (n : ℕ) (e R : U → ℝ)

theorem total (p : S → ℝ) : ∑ s, iid n p s = (∑ i, p i)^n := by
  simpa [iid] using (Fintype.prod_sum (κ:=fun _ : Fin n => S) (fun _ i => p i)).symm

theorem decomp (p : Pop K) (x : K → ℝ) : joint p x = base p + lin (slope p) x := by
  simp only [joint,Fintype.sum_bool,base,rate,lin,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by unfold slope; ring

theorem obj (x : Data S n × K → ℝ) (u : U) (hd : ∑ i, D u i = 1) :
    risk (P u) (iid n (D u)) x = base (P u) + lin (coeff P D n (.inl u)) x := by
  simp only [risk,decomp,mul_add,sum_add_distrib,← sum_mul,total,hd,one_pow,one_mul]
  congr 1
  unfold lin
  rw [Fintype.sum_prod_type]
  simp only [coeff,mul_sum,mul_assoc]

theorem parity (x : Data S n × K → ℝ) (u : U) (s : Data S n) (b : Bool) :
    lin (coeff P D n (.inr (u,s,b))) x =
      (if b then 1 else -1) * iid n (D u) s * gap (P u) (fun k => x (s,k)) := by
  classical
  unfold lin
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single s]
  · simp only [coeff,ite_true,gap,lin,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · intro i _ hi
    simp [coeff,hi]
  · simp

theorem exact (hd : ∀ u, (∀ i, 0 ≤ D u i) ∧ ∑ i, D u i = 1) :
    possible P D n e R ↔ test (coeff P D n) (rhs P D n e R) := by
  rw [← LP.exactTest]
  unfold possible
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  have pp (u) (s) : 0 ≤ iid n (D u) s := prod_nonneg fun i _ => (hd u).1 _
  constructor
  · intro h row
    rcases row with u|⟨u,s,b⟩
    · have k := (h u).2
      rw [obj P D n x u (hd u).2] at k
      unfold rhs; linarith
    have k := (h u).1 s
    rw [← abs_of_nonneg (pp u s),← abs_mul,abs_of_nonneg (pp u s)] at k
    rw [parity,rhs]
    cases b <;> simp <;> linarith [(abs_le.mp k).1,(abs_le.mp k).2]
  intro h u
  constructor
  · intro s
    have a := h (.inr (u,s,true))
    have b := h (.inr (u,s,false))
    simp only [parity,rhs,ite_true,Bool.false_eq_true,ite_false,neg_mul,one_mul] at a b
    rw [← abs_of_nonneg (pp u s),← abs_mul,abs_of_nonneg (pp u s)]
    exact abs_le.mpr ⟨by linarith,a⟩
  have a := h (.inl u)
  rw [obj P D n x u (hd u).2]
  unfold rhs at a; linarith
end Model

theorem population (P : Pop K) (hp : valid P) (x : K → ℝ) (hx : x ∈ Icc (0 : K → ℝ) 1) :
    |rate P true - rate P false| ≤ joint P x + |gap P x| := by
  let loss := fun a => ∑ k, (P a k false*x k + P a k true*(1-x k))
  have h (a : Bool) : |rate P a - lin (marginal P a) x| ≤ loss a := by
    unfold rate lin loss
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro k _
    have u := mul_nonneg (hp.1 a k false) (show 0 ≤ x k from hx.1 k)
    have v := mul_nonneg (hp.1 a k true) (sub_nonneg.mpr (show x k ≤ 1 from hx.2 k))
    unfold marginal
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [joint,Fintype.sum_bool]
  change _ ≤ loss true + loss false + _
  have a := abs_le.mp (h true)
  have b := abs_le.mp (h false)
  unfold gap
  exact abs_le.mpr ⟨by linarith [neg_le_abs (lin (marginal P true) x - lin (marginal P false) x)],
    by linarith [le_abs_self (lin (marginal P true) x - lin (marginal P false) x)]⟩

theorem floorRisk (P : Pop K) (hp : valid P) (p : S → ℝ) (h : ∀ i, 0 ≤ p i)
    (sp : ∑ i, p i = 1) (n : ℕ) (e : ℝ) (x : Data S n × K → ℝ)
    (hx : x ∈ Icc (0 : Data S n × K → ℝ) 1) (hf : fair P (iid n p) e x) :
    |rate P true - rate P false| - e ≤ risk P (iid n p) x := by
  have a (s : Data S n) : iid n p s * (|rate P true - rate P false| - e) ≤
      iid n p s * joint P (fun k => x (s,k)) := by
    have b := mul_le_mul_of_nonneg_left (population P hp (fun k => x (s,k))
      ⟨fun k => hx.1 (s,k),fun k => hx.2 (s,k)⟩) (show 0 ≤ iid n p s from prod_nonneg fun i _ => h _)
    linarith only [b,hf s]
  have b := sum_le_sum (s:=univ) fun i _ => a i
  rw [← sum_mul,Model.total,sp,one_pow,one_mul] at b
  exact b

namespace Signal
theorem laws (d : ℝ) (lo : 0 ≤ d) (hi : d ≤ 1/2) (u : Bool) :
    valid (pop d u) ∧ (∀ j, 0 ≤ train d u j) ∧ (∑ j, train d u j) = 1 ∧
    rate (pop d u) true - rate (pop d u) false = d := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rintro a ⟨b,_|i⟩ y <;> simp only [pop] <;> split_ifs <;> linarith
  · intro a
    cases a <;> cases u <;> simp [Fintype.sum_prod_type,Fintype.sum_option,pop]
  · rintro (_|i) <;> simp only [train] <;> (try split_ifs) <;> linarith
  · cases u <;> simp [Fintype.sum_option,train]
  · cases u <;> simp [rate,Fintype.sum_prod_type,Fintype.sum_option,pop]

theorem mixLoss (d : ℝ) (x : Cell → ℝ) :
    joint (pop d false) x + joint (pop d true) x =
      2*(1-d) + 2*d*(x (false,none) + (1-x (true,none))) := by
  simp [joint,Fintype.sum_prod_type,Fintype.sum_option,pop]
  ring

def rule (d : ℝ) (j : Option Bool) (k : Cell) :=
  match j,k.2 with
  | none,none => if k.1 then (1:ℝ) else 0
  | none,some _ => if k.1 then 0 else d/(1-d)
  | some _,none => 0
  | some u,some i => if i = u then 1 else 0

theorem act (d : ℝ) (hi : d ≤ 1/2) (u : Bool) :
    gap (pop d u) (rule d none) = 0 ∧ gap (pop d u) (rule d (some u)) = 0 ∧
    joint (pop d u) (rule d none) = 1-d ∧ joint (pop d u) (rule d (some u)) = d := by
  have k : 1-d ≠ 0 := by linarith
  cases u <;> simp [gap,marginal,lin,joint,Fintype.sum_prod_type,Fintype.sum_option,pop,rule] <;>
    constructor <;> field_simp <;> ring

abbrev Hist (n : ℕ) := Data (Option Bool) n
def blank (n : ℕ) : Hist n := fun _ => none

theorem splitRisk (n : ℕ) (d : ℝ) (u : Bool) (x : Hist n × Cell → ℝ) :
    risk (pop d u) (iid n (train d u)) x =
      (∑ s, iid n (train d u) s *
        (joint (pop d u) (fun k => x (s,k))-d)) + d := by
  have m : ∑ j, train d u j = 1 := by cases u <;> simp [Fintype.sum_option,train]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,Model.total,m,one_pow,one_mul,sub_add_cancel,risk]

theorem sharp (n : ℕ) (d : ℝ) (lo : 0 ≤ d) (hi : d ≤ 1/2) (r : ℝ) :
    Model.possible (pop d) (train d) n (fun _ => 0) (fun _ => r) ↔ value d n ≤ r := by
  classical
  have mass (u : Bool) : iid n (train d u) (blank n) = d^n := by simp [iid,train,blank]
  constructor
  · rintro ⟨x,hx,h⟩
    have side (u : Bool) : d^n*(joint (pop d u) (fun k => x (blank n,k))-d) + d ≤ r := by
      obtain ⟨vp,p,_,base⟩ := laws d lo hi u
      have a := (h u).2
      rw [splitRisk] at a
      apply le_trans _ a
      apply add_le_add_left
      rw [← mass u]
      refine single_le_sum (f:=fun s => iid n (train d u) s * (joint (pop d u) (fun k => x (s,k)) - d)) ?_ (mem_univ (blank n))
      intro s _
      have t := population _ vp (fun k => x (s,k)) ⟨fun k => hx.1 (s,k),fun k => hx.2 (s,k)⟩
      rw [base,abs_of_nonneg lo] at t
      have k := mul_le_mul_of_nonneg_left t (show 0 ≤ iid n (train d u) s from prod_nonneg fun j _ => p _)
      have f := (h u).1 s
      linarith only [k,f]
    have a := mixLoss d (fun k => x (blank n,k))
    have b : 0 ≤ x (blank n,false,none) := hx.1 _
    have c : x (blank n,true,none) ≤ 1 := hx.2 _
    have t := mul_nonneg lo (add_nonneg b (sub_nonneg.mpr c))
    have e := mul_le_mul_of_nonneg_left
      (show 2*(1-d) ≤ joint (pop d false) (fun k => x (blank n,k)) +
        joint (pop d true) (fun k => x (blank n,k)) by linarith only [a,t]) (pow_nonneg lo n)
    unfold value
    linarith only [side true,side false,e]
  intro h
  let pick := fun s : Hist n => if hs : ∃ i, s i ≠ none then s (Classical.choose hs) else none
  have empty : pick (blank n) = none := by simp [pick,blank]
  have found (u : Bool) (s : Hist n) (hs : s ≠ blank n) (hp : iid n (train d u) s ≠ 0) :
      pick s = some u := by
    have a : ∃ i, s i ≠ none := by
      by_contra! bad
      exact hs (funext bad)
    unfold pick
    rw [dite_eq_left a]
    have b := Classical.choose_spec a
    have c : train d u (s (Classical.choose a)) ≠ 0 := by
      intro hz
      exact hp (prod_eq_zero (mem_univ (Classical.choose a)) hz)
    cases e : s (Classical.choose a) with
    | none => exact (b e).elim
    | some j =>
      rw [e] at c
      by_cases v : j = u
      · rw [v]
      · simp [train,v] at c
  let x := fun j : Hist n × Cell => rule d (pick j.1) j.2
  have z : 0 ≤ d/(1-d) := div_nonneg lo (by linarith)
  have w : d/(1-d) ≤ 1 := (div_le_one (by linarith : 0 < 1-d)).mpr (by linarith)
  refine ⟨x,?_,?_⟩
  · constructor <;> rintro ⟨s,g,k⟩ <;> cases k <;> cases g <;> cases a : pick s <;>
      simp [x,a,rule,z,w] <;> split <;> norm_num
  intro u
  obtain ⟨a,b,c,e⟩ := act d hi u
  constructor
  · intro s
    by_cases q : iid n (train d u) s = 0
    · simp [q]
    by_cases hs : s = blank n
    · subst s; simp [x,empty,a]
    simp [x,found u s hs q,b]
  rw [splitRisk,sum_eq_single (blank n)]
  · simp only [mass,x,empty,c]
    unfold value at h
    linarith
  · intro s _ hs
    by_cases q : iid n (train d u) s = 0
    · simp [q]
    simp [x,found u s hs q,e]
  · simp


theorem push (d : ℝ) (u a : Bool) (j : Option Bool) :
    (∑ k, ∑ y, if report k y = j then pop d u a k y else 0) = train d u j := by
  cases u <;> cases a <;> rcases j with _|(_|_) <;>
    simp [report,pop,Fintype.sum_prod_type,Fintype.sum_option,train]


end Signal
end Boundless.Curated.CS_J_FAIR_0019

open Boundless.Curated.CS_J_FAIR_0019 in
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0019.OpenProblem := by
  constructor
  · intro U K S inst inst' P D n e R hp hd
    refine ⟨Model.exact P D n e R hd,?_⟩
    rintro ⟨x,hx,h⟩ u
    exact (floorRisk _ (hp u) _ (hd u).1 (hd u).2 n _ x hx (h u).1).trans (h u).2
  intro d lo hi
  exact ⟨Signal.laws d lo hi,Signal.push d,fun n => Signal.sharp n d lo hi⟩

#print axioms BR.solution
