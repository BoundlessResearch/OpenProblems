import Boundless.Problems.Curated.CS_H_CI_0050

/- CS-H-CI-0050. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0050
open Set Finset
variable {U S K : Type} [Fintype S] [Fintype K]
namespace Proof
open scoped Pointwise

theorem med {I : Type} [Fintype I] [Nonempty I] (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (x : ℝ) :
    ∃ j, (∑ i, p i * |f j - f i|) ≤ ∑ i, p i * |x - f i| := by
  classical
  let L := univ.filter fun i => f i ≤ x
  let R := univ.filter fun i => x < f i
  by_cases l : L.Nonempty
  case neg =>
    obtain ⟨j,_,h⟩ := exists_min_image univ f univ_nonempty
    refine ⟨j,sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)⟩
    have hj : x < f j := lt_of_not_ge fun a => l ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (h i (mem_univ _))),
      abs_of_nonpos (sub_nonpos.mpr (hj.le.trans (h i (mem_univ _))))]
    linarith
  obtain ⟨j,hj,h⟩ := exists_max_image L f l
  have jx := (mem_filter.mp hj).2
  by_cases u : R.Nonempty
  case neg =>
    refine ⟨j,sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)⟩
    have hi : f i ≤ x := le_of_not_gt fun a => u ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (h i (mem_filter.mpr ⟨mem_univ _,hi⟩))),
      abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith
  obtain ⟨k,hk,g⟩ := exists_min_image R f u
  have xk := (mem_filter.mp hk).2
  let F := fun y => ∑ i, p i * |y - f i|
  have e : (f k - x)*F (f j) + (x-f j)*F (f k) = (f k-f j)*F x := by
    unfold F
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_or_gt (f i) x with hi|hi
    · have ij := h i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr ij),abs_of_nonneg (sub_nonneg.mpr (hi.trans xk.le)),
        abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
    · have ki := g i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      rw [abs_of_nonpos (sub_nonpos.mpr (jx.trans hi.le)),abs_of_nonpos (sub_nonpos.mpr ki),
        abs_of_nonpos (sub_nonpos.mpr hi.le)]
      ring
  by_cases z : F (f j) ≤ F x
  · exact ⟨j,z⟩
  refine ⟨k,?_⟩
  change F (f k) ≤ F x
  by_contra! no
  linarith only [e,mul_lt_mul_of_pos_left (lt_of_not_ge z) (sub_pos.mpr xk),
    mul_le_mul_of_nonneg_left no.le (sub_nonneg.mpr jx)]

theorem medRisk {L : U → S → ℝ} {w : K → ℝ} (t : U → K → ℝ)
    (hl : ∀ u s, 0 ≤ L u s) (hw : ∀ k, 0 ≤ w k) (J : Finset U) (hj : J.Nonempty)
    (a : J → ℝ) (ha : ∀ i, 0 ≤ a i) (x : S × K → ℝ) :
    ∃ pick : S × K → J, (∑ i : J, a i * risk L w t (fun j => t (pick j).val j.2) i.val) ≤
      ∑ i : J, a i * risk L w t x i.val := by
  have : Nonempty J := ⟨⟨hj.choose,hj.choose_spec⟩⟩
  choose f hf using fun j : S × K => med (fun i : J => a i*L i.val j.1*w j.2)
    (fun i : J => t i.val j.2)
    (fun i => mul_nonneg (mul_nonneg (ha i) (hl _ _)) (hw _)) (x j)
  refine ⟨f,?_⟩
  simp only [risk, mul_sum, ← mul_assoc]
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun (i : J) j =>
    a i * L i.val j.1 * w j.2 * |x j - t i.val j.2|)]
  exact sum_le_sum fun j _ => hf j

theorem expand {T : Type} [Fintype T] [DecidableEq T]
    (f : (T → ℝ) →ₗ[ℝ] ℝ) (x : T → ℝ) :
    f x = ∑ t, f (Pi.single t 1) * x t := by
  have e : (∑ t, x t • (Pi.single t 1 : T → ℝ)) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ t, x t • (Pi.single t 1 : T → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

variable {L : U → S → ℝ} {w : K → ℝ} {t : U → K → ℝ} {r B : ℝ}

theorem mix (hl : ∀ u s, 0 ≤ L u s) (hw : ∀ k, 0 ≤ w k) (u : U)
    (x y : S × K → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    risk L w t (a • x + b • y) u ≤ a*risk L w t x u + b*risk L w t y u := by
  unfold risk
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have e : a*x j + b*y j - t u j.2 = a*(x j-t u j.2)+b*(y j-t u j.2) := by
    rw [show b=1-a by linarith]
    ring
  rw [e]
  have q := abs_add_le (a*(x j-t u j.2)) (b*(y j-t u j.2))
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at q
  linarith [mul_le_mul_of_nonneg_left q (mul_nonneg (hl u j.1) (hw j.2))]

theorem cont (u : U) : Continuous (fun x => risk L w t x u) := by
  unfold risk
  fun_prop

def region (L : U → S → ℝ) (w : K → ℝ) (t : U → K → ℝ) (B : ℝ) (J : Finset U) :
    Set (J → ℝ) :=
  {b | ∃ x ∈ Icc (fun _ => -B) (fun _ => B), ∀ i : J, risk L w t x i.val ≤ b i}

theorem sep (hl : ∀ u s, 0 ≤ L u s) (hw : ∀ k, 0 ≤ w k) (hb : 0 ≤ B)
    (J : Finset U) (hn : (fun _ => r) ∉ region L w t B J) :
    ∃ z : J → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ x ∈ Icc (fun _ => -B) (fun _ => B),
      (∑ i, z i*r) < ∑ i : J, z i*risk L w t x i.val := by
  classical
  let R := fun (x : S × K → ℝ) (i : J) => risk L w t x i.val
  let D : Set (S × K → ℝ) := Icc (fun _ => -B) (fun _ => B)
  have closed : IsClosed (region L w t B J) := by
    have eq : region L w t B J = (R '' D) + Set.Ici 0 := by
      ext b
      rw [Set.mem_add]
      constructor
      · rintro ⟨x,hx,h⟩
        exact ⟨_,⟨x,hx,rfl⟩,b-R x,sub_nonneg.mpr (show R x ≤ b from h),add_sub_cancel _ _⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,c,hc,rfl⟩
        exact ⟨x,hx,show R x ≤ R x+c from le_add_of_nonneg_right hc⟩
    rw [eq]
    exact isClosed_Ici.add_left_of_isCompact
      (isCompact_Icc.image (continuous_pi (f:=R) (fun i => cont i.val)))
  have cv : Convex ℝ (region L w t B J) := by
    rintro _ ⟨x,hx,ux⟩ _ ⟨y,hy,uy⟩ a b ha hh h
    exact ⟨_,convex_Icc _ _ hx hy ha hh h, fun i => (mix hl hw i.val x y a b ha hh h).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ux i) ha) (mul_le_mul_of_nonneg_left (uy i) hh))⟩
  obtain ⟨f,u,hr,hsep⟩ := geometric_hahn_banach_point_closed cv closed hn
  refine ⟨fun i => f (Pi.single i 1),?_,?_⟩
  · intro i
    let e : J → ℝ := Pi.single i 1
    let y := R 0
    have h0 : (0 : S × K → ℝ) ∈ D := ⟨fun _ => neg_nonpos.mpr hb,fun _ => hb⟩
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
  change f.toLinearMap (fun _ => r) < f.toLinearMap (R x) at h
  rw [expand,expand f.toLinearMap (R x)] at h
  exact h

theorem exactProfile (hl : ∀ u s, 0 ≤ L u s) (hw : ∀ k, 0 ≤ w k) (hb : 0 ≤ B)
    (ht : ∀ u k, |t u k| ≤ B) : feasible L w t r ↔ profile L w t r := by
  classical
  constructor
  · rintro ⟨x,hx⟩ J hj _ a ha
    obtain ⟨f,hf⟩ := medRisk t hl hw J hj a ha x
    exact ⟨f,hf.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i.val) (ha i))⟩
  intro h
  let D : Set (S × K → ℝ) := Icc (fun _ => -B) (fun _ => B)
  let C := fun u => D ∩ {x | risk L w t x u ≤ r}
  have cv (u : U) : Convex ℝ (C u) := by
    rintro x ⟨hx,ux⟩ y ⟨hy,uy⟩ a b ha hh eq
    refine ⟨convex_Icc _ _ hx hy ha hh eq, (mix hl hw u x y a b ha hh eq).trans ?_⟩
    have k : a*r+b*r=r := by rw [← add_mul,eq,one_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left ux ha) (mul_le_mul_of_nonneg_left uy hh)).trans k.le
  have cp (u : U) : IsCompact (C u) :=
    isCompact_Icc.inter_right (isClosed_le (cont u) continuous_const)
  have inter : (⋂ u, C u).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜:=ℝ) cv cp
    intro J hj
    simp only [Module.finrank_pi,Fintype.card_prod] at hj
    by_cases ne : J.Nonempty
    case neg =>
      exact ⟨0,mem_iInter₂.mpr fun i hi => (ne ⟨i,hi⟩).elim⟩
    have hh : (fun _ => r) ∈ region L w t B J := by
      by_contra no
      obtain ⟨a,ha,lt⟩ := sep hl hw hb J no
      obtain ⟨f,hf⟩ := h J ne hj a ha
      exact (lt (fun j => t (f j).val j.2) ⟨fun j => (abs_le.mp (ht _ _)).1,
        fun j => (abs_le.mp (ht _ _)).2⟩).not_ge hf
    obtain ⟨x,hx,hb'⟩ := hh
    exact ⟨x,mem_iInter₂.mpr fun i hi => ⟨hx,hb' ⟨i,hi⟩⟩⟩
  obtain ⟨x,hx⟩ := inter
  exact ⟨x,fun u => (mem_iInter.mp hx u).2⟩
end Proof

namespace Proof

theorem side {c d x y e : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y) (he : 0 ≤ e) :
    covers (band c d) (band x y) e ↔ x-y-e ≤ c-d ∧ c+d ≤ x+y+e := by
  constructor
  · intro h
    obtain ⟨a,⟨ha,_⟩,ra⟩ := h (c-d) ⟨le_rfl,by linarith⟩
    obtain ⟨b,⟨_,hb⟩,rb⟩ := h (c+d) ⟨by linarith,le_rfl⟩
    exact ⟨by linarith [(abs_le.mp ra).1],by linarith [(abs_le.mp rb).2]⟩
  rintro ⟨h,k⟩ z ⟨a,b⟩
  rcases le_total z (x-y) with h₁|h₁
  · exact ⟨x-y,⟨le_rfl,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rcases le_total z (x+y) with h₂|h₂
  · exact ⟨z,⟨h₁,h₂⟩,by simpa using he⟩
  exact ⟨x+y,⟨by linarith,le_rfl⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem distance {c d x y e : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y) (he : 0 ≤ e) :
    near (band c d) (band x y) e ↔ |c-x| + |d-y| ≤ e := by
  rw [near,side hd hy he,side hy hd he]
  rcases le_total c x with h|h <;> rcases le_total d y with k|k <;>
    simp only [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr k),
      abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr k)] <;>
    constructor
  all_goals first | (rintro ⟨⟨_,_⟩,_,_⟩; linarith) | (intro; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
end Proof

namespace Proof
open scoped Pointwise
theorem fatCompact {A : Set ℝ} (h : IsCompact A) (r : ℝ) : IsCompact (fat A r) := by
  have e : fat A r = A + Set.Icc (-r) r := by
    ext x
    rw [Set.mem_add]
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨y,hy,x-y,abs_le.mp he,by ring⟩
    · rintro ⟨y,hy,z,hz,rfl⟩
      exact ⟨y,hy,by simpa using abs_le.mpr (show -r ≤ z ∧ z ≤ r from hz)⟩
  exact e.symm ▸ h.add isCompact_Icc

theorem coreTest [Nonempty U] (L : U → S → ℝ) (T : U → Set ℝ)
    (ht : ∀ u, (T u).Nonempty ∧ IsCompact (T u)) (r : ℝ) :
    possible L T r ↔ geometric L T r := by
  constructor
  · rintro ⟨A,b,hb,_,h⟩
    refine ⟨b,hb,fun u s x hx => ?_⟩
    obtain ⟨y,hy,he⟩ := (h u s).1 x hx
    exact ⟨y,mem_iInter.mpr fun v => (h v s).2 y hy,he⟩
  rintro ⟨b,hb,h⟩
  refine ⟨common T b,b,hb,?_,fun u s => ⟨fun _ hx => h u s hx,fun _ hx => mem_iInter.mp hx u⟩⟩
  intro s
  let u := Classical.arbitrary U
  obtain ⟨x,hx⟩ := (ht u).1
  obtain ⟨y,hy,_⟩ := h u s hx
  exact ⟨⟨y,hy⟩,(fatCompact (ht u).2 (b u s)).of_isClosed_subset
    (isClosed_iInter fun v => (fatCompact (ht v).2 (b v s)).isClosed)
    (iInter_subset (fun v => fat (T v) (b v s)) u)⟩

theorem extremes {A : Set ℝ} (hne : A.Nonempty) (hc : IsCompact A) :
    ∃ (x y : ℝ), 0 ≤ y ∧ ∀ c d e, 0 ≤ d → 0 ≤ e → near (band c d) A e →
      |x-c| + |y-d| ≤ e := by
  obtain ⟨l,hl,lt⟩ := hc.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨h,hh,gt⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  have lmin : ∀ a ∈ A, l ≤ a := fun a ha => lt ha
  have hmax : ∀ a ∈ A, a ≤ h := fun a ha => gt ha
  have hp : 0 ≤ (h-l)/2 := by linarith [lmin h hh]
  refine ⟨(l+h)/2,(h-l)/2,hp,?_⟩
  intro c d e hd he nearA
  obtain ⟨a,ha,ea⟩ := nearA.1 (c-d) ⟨le_rfl,by linarith⟩
  obtain ⟨b,hb,eb⟩ := nearA.1 (c+d) ⟨by linarith,le_rfl⟩
  obtain ⟨i,⟨hi,_⟩,ei⟩ := nearA.2 l hl
  obtain ⟨j,⟨_,hj⟩,ej⟩ := nearA.2 h hh
  rw [← distance hp hd he,near,side hp hd he,side hd hp he]
  exact ⟨⟨by linarith [(abs_le.mp ei).1],by linarith [(abs_le.mp ej).2]⟩,
    by linarith [lmin a ha,(abs_le.mp ea).1],by linarith [hmax b hb,(abs_le.mp eb).2]⟩
end Proof

namespace Proof

theorem riskSplit (L : U → S → ℝ) (c d : U → ℝ) (x : S × Bool → ℝ) (u : U) :
    risk L (fun _ => 1) (target c d) x u =
      ∑ s, L u s * (|x (s,false) - c u| + |x (s,true) - d u|) := by
  simp [risk,Fintype.sum_prod_type,target,mul_add,add_comm]

theorem joint (L : U → S → ℝ) (hl : ∀ u s, 0 ≤ L u s) (c d : U → ℝ)
    (hd : ∀ u, 0 ≤ d u) (r : ℝ) :
    possible L (intervals c d) r ↔ feasible L (fun _ => 1) (target c d) r := by
  constructor
  · rintro ⟨A,b,hb,ha,h⟩
    choose x y hxy using fun s => extremes (ha s).1 (ha s).2
    refine ⟨fun j => if j.2 then y j.1 else x j.1,fun u => ?_⟩
    rw [riskSplit]
    apply le_trans _ (hb.2 u)
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      ((hxy s).2 _ _ _ (hd u) (hb.1 u s) (h u s)) (hl u s)
  rintro ⟨x,hx⟩
  let b := fun (u : U) (s : S) => |x (s,false)-c u| + |x (s,true)-d u|
  have hb (u : U) (s : S) : 0 ≤ b u s := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨fun s => band (x (s,false)) |x (s,true)|,b,⟨hb,fun u => ?_⟩,fun s => ?_,fun u s => ?_⟩
  · rw [← riskSplit L c d x u]
    exact hx u
  · exact ⟨Set.nonempty_Icc.mpr (by linarith [abs_nonneg (x (s,true))]),isCompact_Icc⟩
  · apply (distance (hd u) (abs_nonneg _) (hb u s)).mpr
    unfold b
    rw [abs_sub_comm (c u),abs_sub_comm (d u)]
    apply add_le_add le_rfl
    simpa only [abs_of_nonneg (hd u)] using abs_abs_sub_abs_le_abs_sub (x (s,true)) (d u)

theorem criterion (L : U → S → ℝ) (hl : ∀ u s, 0 ≤ L u s) (c d : U → ℝ)
    (hd : ∀ u, 0 ≤ d u) (B : ℝ) (hb : 0 ≤ B) (hc : ∀ u, |c u| ≤ B)
    (hD : ∀ u, d u ≤ B) (r : ℝ) :
    possible L (intervals c d) r ↔ profile L (fun _ => 1) (target c d) r := by
  rw [joint L hl c d hd]
  apply exactProfile hl (fun _ => zero_le_one) hb
  intro u k
  cases k
  · exact hc u
  · change |d u| ≤ B
    rw [abs_of_nonneg (hd u)]
    exact hD u
end Proof

namespace Example
def cost (c d : State → ℝ) (w : Bool → ℝ) (i : State) (z : Bool → ℝ) :=
  w false * |z false-c i| + w true * |z true-d i|

theorem splitLoss (c d : State → ℝ) (q : ℝ) (w : Bool → ℝ)
    (x : Option State × Bool → ℝ) (i : State) :
    risk (law q) w (target c d) x i =
      q * cost c d w i (fun k => x (none,k)) +
      (1-q) * cost c d w i (fun k => x (some i,k)) := by
  obtain ⟨i,j⟩ := i
  cases i <;> cases j <;> simp [risk,Fintype.sum_prod_type,Fintype.sum_option,law,target,cost] <;> ring

theorem antipodes (c d : State → ℝ) (w : Bool → ℝ) (hw : ∀ k, 0 ≤ w k)
    (i j : State) (z : Bool → ℝ) :
    w false * |c i-c j| + w true * |d i-d j| ≤ cost c d w i z + cost c d w j z := by
  have b (x y v : ℝ) : |x-y| ≤ |v-x| + |v-y| := by
    have k := abs_sub_le x v y
    rwa [abs_sub_comm x v] at k
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (b (c i) (c j) (z false)) (hw false),
    mul_le_mul_of_nonneg_left (b (d i) (d j) (z true)) (hw true)]

theorem floorRisk (c d : State → ℝ) {w : Bool → ℝ} (hw : ∀ k, 0 ≤ w k)
    {q r : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (h : feasible (law q) w (target c d) r)
    (i j : State) : q * (w false * |c i-c j| + w true * |d i-d j|) ≤ 2*r := by
  obtain ⟨x,hx⟩ := h
  have e (l : State) : q * cost c d w l (fun k => x (none,k)) ≤ r := by
    have he := hx l
    rw [splitLoss] at he
    refine le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) ?_)) he
    exact add_nonneg (mul_nonneg (hw _) (abs_nonneg _)) (mul_nonneg (hw _) (abs_nonneg _))
  have m := mul_le_mul_of_nonneg_left (antipodes c d w hw i j (fun k => x (none,k))) hq
  linarith [e i,e j]

theorem exampleExact (b : Bool) (a q : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) (hu : q ≤ 1) :
    bound b a q := by
  have hd (i : State) : 0 ≤ radius b a i := by
    obtain ⟨i,j⟩ := i
    cases b <;> cases i <;> cases j <;> simp [radius,sign] <;> linarith
  have exactW (w : Bool → ℝ) (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
      feasible (law q) w (target (center b a) (radius b a)) r ↔ q * worst b a w ≤ r := by
    constructor
    · intro h
      have f := floorRisk _ _ hw hq hu h
      cases b
      · have c := f (true,true) (true,false)
        have d := f (false,true) (false,false)
        have hn : 0 ≤ a+a := add_nonneg ha ha
        simp [center,radius,sign,abs_of_nonneg hn] at c d
        simp [worst]
        rcases le_total (w false) (w true) with k|k
        · rw [max_eq_right k]; linarith
        · rw [max_eq_left k]; linarith
      · have e := f (true,true) (false,false)
        have hn : 0 ≤ a+a := add_nonneg ha ha
        simp [center,radius,sign,abs_of_nonneg hn] at e
        simp [worst]
        linarith
    intro h
    let x : Option State × Bool → ℝ := fun i =>
      match i.1 with
      | none => if i.2 then a else 0
      | some j => target (center b a) (radius b a) j i.2
    refine ⟨x,fun i => le_trans ?_ h⟩
    rw [splitLoss]
    have z : cost (center b a) (radius b a) w i (fun k => x (some i,k)) = 0 := by
      simp [cost,x,target]
    rw [z,mul_zero,add_zero]
    apply mul_le_mul_of_nonneg_left _ hq
    obtain ⟨i,j⟩ := i
    have e := mul_le_mul_of_nonneg_left (le_max_left (w false) (w true)) ha
    have f := mul_le_mul_of_nonneg_left (le_max_right (w false) (w true)) ha
    cases b <;> cases i <;> cases j <;>
      simp [cost,x,center,radius,sign,worst,abs_of_nonneg ha] <;> linarith
  refine ⟨hd,exactW,fun r => ?_⟩
  have hl : ∀ i s, 0 ≤ law q i s := by
    intro i s
    cases s with
    | none => exact hq
    | some j => simp only [law]; split <;> linarith
  rw [Proof.joint _ hl _ _ hd,exactW _ (fun _ => zero_le_one)]
  cases b <;> simp [worst] ; ring_nf
end Example
end Boundless.Curated.CS_H_CI_0050

open Boundless.Curated.CS_H_CI_0050 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0050.OpenProblem := by
  refine ⟨?_,fun _ _ _ _ _ => Proof.distance,Example.exampleExact⟩
  intro U S _ _ L hl _
  refine ⟨Proof.coreTest L,?_⟩
  intro c d B hb hc hd hD
  refine ⟨Proof.criterion L hl c d hd B hb hc hD,fun w hw _ => Proof.exactProfile hl hw hb ?_⟩
  intro u k
  cases k
  · exact hc u
  · change |d u| ≤ B
    rw [abs_of_nonneg (hd u)]
    exact hD u

#print axioms BR.solution
