import Boundless.Problems.Curated.CS_H_CI_0018
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0018
noncomputable section
namespace Unconditional
open Set
open scoped Pointwise
variable {S I : Type}
def box (S : Type) := Icc (fun _ : S => (-1:ℝ)) (fun _ => (1:ℝ))
lemma origin : (0 : S → ℝ) ∈ box S :=
  ⟨fun _ => by change (-1:ℝ) ≤ 0;norm_num,fun _ => zero_le_one⟩
variable (A : I → (S → ℝ) → ℝ)
def vector (k : S → ℝ) (i : I) := A i k
def upper : Set (I → ℝ) := {v | ∃ k ∈ box S, vector A k ≤ v}
variable (c : ∀ i, Continuous (A i)) (d : ∀ i, ConvexOn ℝ (box S) (A i))
include c in
theorem closedUpper : IsClosed (upper A) := by
  have eq : upper A = (vector A '' box S) + Ici 0 := by
    ext v
    rw [Set.mem_add]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨_,⟨x,hx,rfl⟩,v-vector A x,sub_nonneg.mpr h,add_sub_cancel _ _⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,c,hc,rfl⟩
      exact ⟨x,hx,le_add_of_nonneg_right hc⟩
  rw [eq]
  exact isClosed_Ici.add_left_of_isCompact
    (isCompact_Icc.image (continuous_pi c : Continuous (vector A)))
include d in
theorem convexUpper : Convex ℝ (upper A) := by
  rintro _ ⟨x,hx,ux⟩ _ ⟨y,hy,uy⟩ a b ha hb eq
  refine ⟨a • x + b • y,convex_Icc _ _ hx hy ha hb eq,?_⟩
  intro i
  exact ((d i).2 hx hy ha hb eq).trans
    (add_le_add (mul_le_mul_of_nonneg_left (ux i) ha) (mul_le_mul_of_nonneg_left (uy i) hb))
variable [Fintype I]
theorem expansion [DecidableEq I] (f : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    f x = ∑ t, f (Pi.single t 1) * x t := by
  have e : (∑ t, x t • (Pi.single t 1 : I → ℝ)) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ t, x t • (Pi.single t 1 : I → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

include c d in
theorem separate (hn : (0 : I → ℝ) ∉ upper A) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      ∀ k, k ∈ box S → 0 < ∑ i, a i * A i k := by
  classical
  have out : (0 : I → ℝ) ∉ upper A := fun e => hn e
  obtain ⟨f,u,hb,sep⟩ := geometric_hahn_banach_point_closed
    (convexUpper A d) (closedUpper A c) out
  rw [map_zero] at hb
  let y := vector A 0
  have h := sep y ⟨_,origin,le_rfl⟩
  let w := fun i => f (Pi.single i 1)
  have sign (i : I) : 0 ≤ w i := by
    let e : I → ℝ := Pi.single i 1
    by_contra! he
    change f e < 0 at he
    let t := (u-f y)/f e
    have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr h) he
    have v : y ≤ y + t • e := by
      apply le_add_of_nonneg_right
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,Pi.zero_apply]
      split <;> simp [ht.le]
    have k := sep _ ⟨_,origin,v⟩
    rw [map_add,map_smul,smul_eq_mul,show t*f e = u-f y from div_mul_cancel₀ _ he.ne] at k
    linarith
  have pos : 0 < ∑ i, w i := by
    refine Finset.sum_pos' (fun i _ => sign i) ?_
    by_contra! he
    have zero (i : I) : w i = 0 := le_antisymm (he i (Finset.mem_univ i)) (sign i)
    have bad := hb.trans h
    rw [expansion] at bad
    change 0 < ∑ i, w i * y i at bad
    simp [zero] at bad
  refine ⟨fun i => w i / ∑ j, w j,fun i => div_nonneg (sign i) pos.le,?_,?_⟩
  · simp only [div_eq_mul_inv,← Finset.sum_mul,mul_inv_cancel₀ pos.ne']
  intro k hk
  have p := hb.trans (sep (vector A k) ⟨k,hk,le_rfl⟩)
  rw [expansion] at p
  simp only [div_mul_eq_mul_div]; simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_pos p (inv_pos.mpr pos)

end Unconditional
namespace Unconditional
open Set
variable {S Θ : Type}
theorem witnessPrior (A : Θ → (S → ℝ) → ℝ)
    (c : ∀ i, Continuous (A i)) (d : ∀ i, ConvexOn ℝ (box S) (A i))
    (bad : ¬ ∃ k ∈ box S, ∀ i, A i k ≤ 0) :
    ∃ F : Finset Θ, ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ k ∈ box S, 0 < ∑ i, w i * A i.val k := by
  classical
  let U := fun i => {k | 0 < A i k}
  have cover : box S ⊆ ⋃ i, U i := by
    intro k hk
    apply mem_iUnion.mpr
    by_contra! h
    exact bad ⟨k,hk,fun i => le_of_not_gt (h i)⟩
  obtain ⟨F,hF⟩ := (show IsCompact (box S) from isCompact_Icc).elim_finite_subcover U
    (fun i => isOpen_lt continuous_const (c i)) cover
  refine ⟨F,separate (fun i : F => A i.val) (fun i => c i.val) (fun i => d i.val) ?_⟩
  rintro ⟨k,hk,v⟩
  obtain ⟨i,hi,lt⟩ := mem_iUnion₂.mp (hF hk)
  exact (show 0 < A i k from lt).not_ge (v ⟨i,hi⟩)
end Unconditional
end
namespace Unconditional
noncomputable section
variable {S Θ : Type} [Fintype S]
structure Family (S Θ : Type) [Fintype S] where
  p : Θ → S → ℝ
  nn : ∀ i x, 0 ≤ p i x
  total : ∀ i, ∑ x, p i x = 1
  t : Θ → ℝ
  bound : ∀ i, |t i| ≤ 1
variable (M : Family S Θ)
def risk (i : Θ) (k : S → ℝ) := ∑ x, M.p i x * (k x-M.t i)^2
variable (F : Finset Θ) (w : F → ℝ)
def mass (x : S) := ∑ i, w i * M.p i.val x
def num (x : S) := ∑ i, w i * M.p i.val x * M.t i.val
def post (x : S) := num M F w x / mass M F w x
lemma sandwich (h : ∀ i, 0 ≤ w i) (x : S) : |num M F w x| ≤ mass M F w x := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  have nn := mul_nonneg (h i) (M.nn i.val x)
  rw [abs_mul,abs_of_nonneg nn]
  exact mul_le_of_le_one_right nn (M.bound i.val)
lemma postBox (h : ∀ i, 0 ≤ w i) : post M F w ∈ box S := by
  have k (x : S) : |post M F w x| ≤ 1 := by
    by_cases z : mass M F w x = 0
    · simp [post,z]
    rw [post,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr z)).mpr (by rw [one_mul];exact (sandwich M F w h x).trans (le_abs_self _))
  exact ⟨fun x => (abs_le.mp (k x)).1,fun x => (abs_le.mp (k x)).2⟩
theorem optimal (h : ∀ i, 0 ≤ w i) (k : S → ℝ) :
    ∑ i, w i * risk M i.val (post M F w) ≤ ∑ i, w i * risk M i.val k := by
  simp only [risk,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : F) (x : S) => w i * (M.p i.val x * (k x - M.t i.val)^2))]
  apply Finset.sum_le_sum
  intro x _
  have eq (v : ℝ) : ∑ i, w i * (M.p i.val x * (v - M.t i.val)^2) =
      mass M F w x*v^2 - num M F w x*(2*v) + ∑ i, w i * M.p i.val x * M.t i.val^2 := by
    unfold mass num
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq,eq]
  have hn := sandwich M F w h x
  have hm := (abs_nonneg _).trans hn
  have e : mass M F w x * post M F w x = num M F w x := by
    by_cases z : mass M F w x = 0
    · rw [z,zero_mul];exact (abs_nonpos_iff.mp (hn.trans z.le)).symm
    exact mul_div_cancel₀ _ z
  rw [← e]
  nlinarith [mul_nonneg hm (sq_nonneg (k x-post M F w x))]
end
end Unconditional
namespace Unconditional
variable {S Θ : Type} [Fintype S]
theorem sharp (M : Family S Θ) (r : ℝ) :
    (∃ k : S → ℝ, ∀ i, risk M i k ≤ r) ↔
    (∀ (F : Finset Θ) (w : F → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∑ i, w i * risk M i.val (post M F w) ≤ r) := by
  constructor
  · rintro ⟨k,h⟩ F w hw one
    apply (optimal M F w hw k).trans
    calc
      _ ≤ ∑ i, w i * r := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i.val) (hw i)
      _ = r := by rw [← Finset.sum_mul,one,one_mul]
  intro h
  by_contra bad
  let A := fun i k => risk M i k - r
  have c (i : Θ) : Continuous (A i) := by
    unfold A risk
    fun_prop
  have d (i : Θ) : ConvexOn ℝ (box S) (A i) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro k _ l _ a b ha hb ab
    simp only [A,risk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
    rw [show b*r = r-a*r by rw [show b = 1-a by linarith];ring]
    suffices H : risk M i (a • k + b • l) ≤ a*risk M i k + b*risk M i l by
      simp only [risk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum] at H
      linarith
    unfold risk
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show b = 1-a by linarith]
    nlinarith [mul_nonneg (mul_nonneg (M.nn i x) (mul_nonneg ha
      (show 0 ≤ 1-a by linarith))) (sq_nonneg (k x-l x))]
  obtain ⟨F,w,hw,one,hk⟩ := witnessPrior A c d (by
    rintro ⟨k,_,hk⟩
    exact bad ⟨k,fun i => sub_nonpos.mp (hk i)⟩)
  have v := hk _ (postBox M F w hw)
  simp only [A,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul] at v
  exact v.not_ge (sub_nonpos.mpr (h F w hw one))
end Unconditional
namespace Unconditional
noncomputable section
variable {X Y Θ : Type} [Fintype X] [Fintype Y]
variable (M : Study X Y Θ)
def experiment (n : ℕ) : Family (Fin n → X × Bool × Y) Θ where
  t := ate M
  p i z := ∏ l, obs M i (z l)
  nn i z := by
    apply Finset.prod_nonneg
    intro l _
    apply mul_nonneg (M.nn _ _)
    apply mul_nonneg _ (M.pos _ _ _ _)
    split
    · exact (M.overlap _ _).1.le
    · exact sub_nonneg.mpr (M.overlap _ _).2.le
  total i := by
    have one : ∑ o, obs M i o = 1 := by
      simp only [Fintype.sum_prod_type,obs,← Finset.mul_sum]
      simp [← Finset.mul_sum,M.one,M.norm]
    simpa only [one,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => X × Bool × Y) (fun _ => obs M i)).symm
  bound i := by
    have b (x : X) (a : Bool) : 0 ≤ mu M i x a ∧ mu M i x a ≤ 1 := by
      constructor
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (M.pos _ _ _ _) (M.unit _).1
      · apply le_trans _ (M.one i x a).le
        exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (M.pos _ _ _ _) (M.unit _).2
    apply le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans _ (M.norm i).le)
    apply Finset.sum_le_sum
    intro x _
    rw [abs_mul,abs_of_nonneg (M.nn i x)]
    apply mul_le_of_le_one_right (M.nn i x)
    rw [abs_le]
    constructor <;> linarith [(b x true).1,(b x true).2,(b x false).1,(b x false).2]
theorem sharpATE (n : ℕ) (r : ℝ) :
    (∃ k, ∀ i, risk (experiment M n) i k ≤ r) ↔
    (∀ (F : Finset Θ) (w : F → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∑ i, w i * risk (experiment M n) i.val (post (experiment M n) F w) ≤ r) :=
  sharp _ _
end
end Unconditional
namespace Clip
noncomputable section
variable {Ω : Type} [Fintype Ω] {n : ℕ}
theorem moment2 (p f : Ω → ℝ) (one : ∑ o, p o = 1)
    (zero : ∑ o, p o * f o = 0) (i j : Fin n) :
    ∑ x, draws n p x * (f (x i) * f (x j)) =
      if i=j then ∑ o, p o * (f o)^2 else 0 := by
  let g := fun k (o : Ω) => p o * ((if k = i then f o else 1) * (if k = j then f o else 1))
  have eq (x : Fin n → Ω) : ∏ k, g k (x k) = draws n p x * (f (x i)*f (x j)) := by
    simp only [g,Finset.prod_mul_distrib,draws];simp
  simp_rw [← eq]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Ω) g]
  split
  · rename_i e
    subst j
    rw [Finset.prod_eq_single i]
    · simp [g,sq]
    · intro k _ hk
      simp [g,hk,one]
    · simp
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,h,zero])
end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace SharpATE
open Set Filter Topology
theorem cross (b db : ℝ → ℝ) (h : ∀ t, HasDerivAt b (db t) t) (s : ℝ) (hs : 0 < s) :
    ∃ t ∈ Icc (-1 : ℝ) 1, 0 ≤ (1-t^2)*db t - s*t*b t := by
  by_contra! bad
  have l := bad (-1) (by constructor <;> norm_num)
  have r := bad 1 (by constructor <;> norm_num)
  have bl : b (-1) < 0 := by
    by_contra! e
    nlinarith [mul_nonneg hs.le e]
  have br : 0 < b 1 := by
    by_contra! e
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le e]
  have cont : Continuous b := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have cp : IsCompact (Icc (-1 : ℝ) 1 ∩ {t | b t ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le cont continuous_const)
  obtain ⟨t,⟨ti,bt⟩,last⟩ := cp.exists_isGreatest ⟨-1,⟨le_rfl,by norm_num⟩,bl.le⟩
  change b t ≤ 0 at bt
  have tu : t < 1 := lt_of_le_of_ne ti.2 (by intro e;rw [e] at bt;linarith)
  have bz : b t = 0 := by
    obtain ⟨y,yi,by0⟩ := intermediate_value_Icc tu.le cont.continuousOn
      (show (0:ℝ) ∈ Icc (b t) (b 1) from ⟨bt,br.le⟩)
    have eq := le_antisymm (last ⟨⟨ti.1.trans yi.1,yi.2⟩,by0.le⟩) yi.1
    exact eq ▸ by0
  have z := bad t ti
  rw [bz,mul_zero,sub_zero] at z
  have neg : db t < 0 := by
    by_contra! e
    exact z.not_ge (mul_nonneg (by nlinarith [ti.1]) e)
  have a := (h t).tendsto_slope_zero_right.eventually (gt_mem_nhds neg)
  have k : ∀ᶠ u in 𝓝[>] (0:ℝ), u < 1-t :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  obtain ⟨u,hu,uk,up⟩ := (a.and (k.and self_mem_nhdsWithin)).exists
  change 0 < u at up
  simp only [smul_eq_mul,bz,sub_zero] at hu
  have bu : b (t+u) ≤ 0 := by
    by_contra! e
    exact hu.not_ge (mul_nonneg (inv_pos.mpr up).le e.le)
  have endpt : t+u ≤ t := last ⟨⟨by linarith [ti.1],by linarith⟩,bu⟩
  linarith
end SharpATE
namespace SharpATE
noncomputable section
variable {n : ℕ}
def score (x : Cell) : ℝ := if x.1 = x.2 then 1 else -1
def mass (x : Cell) (t : ℝ) := (1+score x*t)/4
def P (x : Fin n → Cell) (t : ℝ) := ∏ i, mass (x i) t
def D (x : Fin n → Cell) (t : ℝ) :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, mass (x j) t) * (score (x i)/4)
theorem diff (x : Fin n → Cell) (t : ℝ) : HasDerivAt (P x) (D x t) t := by
  have deriv (i : Fin n) (_ : i ∈ Finset.univ) : HasDerivAt (mass (x i)) (score (x i)/4) t := by
    unfold mass; simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (score (x i))).const_add 1).div_const 4
  exact HasDerivAt.fun_finsetProd deriv
theorem stein (x : Fin n → Cell) (t : ℝ) :
    (1-t^2)*D x t = P x t*((∑ i, score (x i))-n*t) := by
  have a : (∑ i, (score (x i)-t)) = (∑ i, score (x i))-n*t := by
    simp [Finset.sum_sub_distrib]
  rw [← a,D,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold P
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  unfold mass score
  split <;> ring
end
end SharpATE
namespace SharpATE
open Set
theorem certificate {n : ℕ} (s : ℝ) (hs : 0 < s) (f : (Fin n → Cell) → ℝ) :
    ∃ t ∈ Icc (-1 : ℝ) 1, 0 ≤ ∑ x, P x t * f x * ((∑ i, score (x i))-(n+s)*t) := by
  let b (t : ℝ) := ∑ x, P x t * f x
  let db (t : ℝ) := ∑ x, D x t * f x
  have h (t : ℝ) : HasDerivAt b (db t) t :=
    HasDerivAt.fun_sum fun x _ => (diff x t).mul_const (f x)
  obtain ⟨t,ht,hz⟩ := cross b db h s hs
  refine ⟨t,ht,hz.trans_eq ?_⟩
  unfold b db
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc,stein]
  ring
end SharpATE
namespace SharpATE
open Clip Real
noncomputable section
variable {Ω : Type} [Fintype Ω] {n : ℕ}
theorem exactRisk (p z : Ω → ℝ) (t : ℝ) (one : ∑ o, p o = 1)
    (avg : ∑ o, p o * z o = t) (hn : 0 < n) :
    ∑ x, draws n p x * (estimate z x-t)^2 =
    (∑ o, p o * (z o)^2) * constantRisk n := by
  let f := fun o => z o-t
  let S := fun x : Fin n → Ω => ∑ i, f (x i)
  have zero : ∑ o, p o * f o = 0 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,avg,← Finset.sum_mul,one,one_mul,sub_self]
  have prob : ∑ x, draws n p x = 1 := by
    simpa only [draws,one,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Ω) (fun _ => p)).symm
  have lin : ∑ x, draws n p x * S x = 0 := by
    simp only [S,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    let g := fun k (o : Ω) => p o * (if k = i then f o else 1)
    have eq (x : Fin n → Ω) : ∏ k, g k (x k) = draws n p x * f (x i) := by
      simp only [g,Finset.prod_mul_distrib,draws];simp
    simp_rw [← eq]
    rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Ω) g]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,zero])
  have quad : ∑ x, draws n p x * (S x)^2 = n * ∑ o, p o * (f o)^2 := by
    have eq (x : Fin n → Ω) : draws n p x * (S x)^2 =
        ∑ i, ∑ j, draws n p x * (f (x i)*f (x j)) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul,S,sq]
    simp_rw [eq]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    simp [moment2 p f one zero]
  have v : ∑ o, p o * (f o)^2 = (∑ o, p o * (z o)^2)-t^2 := by
    have eq (o : Ω) : p o * (f o)^2 = p o * (z o)^2 - p o*z o*(2*t)+p o*t^2 := by
      unfold f;ring
    simp_rw [eq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,avg,one]
    ring
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rt := Real.sq_sqrt np.le
  have eq (x : Fin n → Ω) : draws n p x * (estimate z x-t)^2 =
      (draws n p x*(S x)^2 - draws n p x*S x*(2*√n*t) +
      draws n p x*((√n)^2*t^2))/(n+√n)^2 := by
    simp only [estimate,S,f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  simp_rw [eq]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.sum_mul,lin,prob,quad,v,rt,show ((n:ℝ)+√n)^2 = n*(1+√n)^2 by
      rw [show (n:ℝ)+√n = √n*(1+√n) by nlinarith,mul_pow,rt]]
  unfold constantRisk
  field_simp
  ring
end
end SharpATE
namespace SharpATE
open Real Set
theorem lower (n : ℕ) (hn : 0 < n) (g : (Fin n → Cell) → ℝ) :
    ∃ t ∈ Icc (-1 : ℝ) 1, constantRisk n ≤ ∑ x, P x t * (g x-t)^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let f := fun x => g x - estimate score x
  obtain ⟨t,ht,h⟩ := certificate (√n) (by positivity) f
  refine ⟨t,ht,?_⟩
  let p := fun o => mass o t
  have one : ∑ o, p o = 1 := by
    simp [p,mass,score,Fintype.sum_prod_type];ring
  have avg : ∑ o, p o * score o = t := by
    simp [p,mass,score,Fintype.sum_prod_type];ring
  have sec : ∑ o, p o * (score o)^2 = 1 := by
    simp [p,mass,score,Fintype.sum_prod_type];ring
  have eq := exactRisk p score t one avg hn
  rw [sec,one_mul] at eq
  have k (x : Fin n → Cell) : P x t * (g x-t)^2 =
      Clip.draws n p x * (estimate score x-t)^2 +
      P x t * f x * ((∑ i, score (x i))-(n+√n)*t) * (2/(n+√n)) + P x t*(f x)^2 := by
    change P x t * _ = P x t * _ + _ + _
    unfold f estimate
    field_simp
    ring
  simp_rw [k]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,eq,← Finset.sum_mul]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg h (by positivity))) ?_
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (sq_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  unfold mass score
  split <;> linarith [ht.1,ht.2]
end SharpATE
namespace SharpATE
open Clip
noncomputable section
variable {Ω : Type} [Fintype Ω]
theorem upper (a : Ω → Bool) (y p : Ω → ℝ) (h : trial p a y) (n : ℕ) (hn : 0 < n) :
    ∑ x, draws n p x * (estimate (signal a y) x-ate p a y)^2 ≤ constantRisk n := by
  obtain ⟨nn,one,fair,bound⟩ := h
  have avg : ∑ o, p o * signal a y o = ate p a y := by
    have k (o : Ω) : p o * signal a y o = 2*(p o*(arm a o*y o))-p o*arm a o := by
      unfold signal;ring
    simp_rw [k]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,fair,sub_zero];rfl
  rw [exactRisk p _ _ one avg hn]
  apply mul_le_of_le_one_left (by unfold constantRisk;positivity)
  rw [← one]
  apply Finset.sum_le_sum
  intro o _
  apply mul_le_of_le_one_right (nn o)
  obtain ⟨lo,hi⟩ := bound o
  unfold signal arm
  split <;> nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
theorem least (n : ℕ) (hn : 0 < n) (g : (Fin n → Cell) → ℝ) :
    ∃ p, trial p Prod.fst outcome ∧ constantRisk n ≤
      ∑ x, draws n p x * (g x-ate p Prod.fst outcome)^2 := by
  obtain ⟨t,ht,k⟩ := lower n hn g
  let p := fun o => mass o t
  have e : ate p Prod.fst outcome = t := by
    simp [ate,p,mass,score,arm,outcome,Fintype.sum_prod_type];ring
  refine ⟨p,⟨?_,?_,?_,?_⟩,by rw [e];exact k⟩
  · intro o;unfold p mass score;split <;> linarith [ht.1,ht.2]
  · simp [p,mass,score,Fintype.sum_prod_type];ring
  · simp [p,mass,arm,score,Fintype.sum_prod_type];ring
  · intro o;unfold outcome;split <;> norm_num
end
end SharpATE
end Boundless.Curated.CS_H_CI_0018
open Boundless.Curated.CS_H_CI_0018
theorem BR.solution : Boundless.Curated.CS_H_CI_0018.OpenProblem := by
  exact ⟨@Unconditional.sharpATE, @SharpATE.upper, SharpATE.least⟩
#print axioms BR.solution
