import Boundless.Problems.Curated.CS_H_CI_0087
/- CS-H-CI-0087. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0087
open Finset
variable {S A : Type} [Fintype S] [Fintype A]

def subsolution (Q : Kernel S A) (π : S → A) (γ : ℝ) (r : S × A → ℝ) (v : S → ℝ) :=
  ∀ i, v i ≤ r (i,π i) + step Q π γ v i

variable {P Q : Kernel S A} {π : S → A} {γ : ℝ} {r : S × A → ℝ}
omit [Fintype A] in
theorem comparison (hq : valid Q) (hg : 0 ≤ γ) (hu : γ < 1) {w v : S → ℝ}
    (hw : subsolution Q π γ r w) (hv : value Q π γ r v) : ∀ i, w i ≤ v i := by
  intro i
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun j => w j-v j) ⟨i,mem_univ i⟩
  have h : step Q π γ w s-step Q π γ v s ≤ γ*(w s-v s) := by
    unfold step
    rw [← mul_sub,← sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ hg
    apply le_trans _ (le_of_eq (show ∑ j, Q (s,π s) j*(w s-v s) = w s-v s by
      rw [← sum_mul,(hq _).2,one_mul]))
    apply sum_le_sum
    intro j _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hs j (mem_univ _)) ((hq _).1 j)
  by_contra! e
  have d : 0 < w s-v s := lt_of_lt_of_le (sub_pos.mpr e) (hs i (mem_univ _))
  linarith [hw s,hv s,mul_pos (sub_pos.mpr hu) d]


omit [Fintype A] in
theorem existsValue (hq : valid Q) (hg : 0 ≤ γ) (hu : γ < 1) (π : S → A) (r : S × A → ℝ) :
    ∃! v, value Q π γ r v := by
  let F : (S → ℝ) →ₗ[ℝ] (S → ℝ) := {
    toFun := fun v i => v i - step Q π γ v i
    map_add' := by
      intro v w
      funext i
      simp only [Pi.add_apply,step,mul_add,sum_add_distrib]
      ring
    map_smul' := by
      intro a v
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,step,
        mul_left_comm (Q _ _) a,← mul_sum]
      ring }
  have uniq {w v : S → ℝ} {b : S × A → ℝ} (hw : value Q π γ b w) (hv : value Q π γ b v) :
      w = v := by
    funext i
    exact le_antisymm (comparison hq hg hu (fun j => (hw j).le) hv i)
      (comparison hq hg hu (fun j => (hv j).le) hw i)
  have inj : Function.Injective F := by
    intro v w e
    apply uniq (b:=fun i => F v i.1)
    · intro i
      change v i = v i-step Q π γ v i + _
      ring
    · intro i
      rw [e]
      change w i = w i-step Q π γ w i + _
      ring
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective inj (fun i => r (i,π i))
  have e : value Q π γ r v := by
    intro i
    have k : v i-step Q π γ v i = r (i,π i) := congrFun hv i
    linarith
  exact ⟨v,e,fun _ h => uniq h e⟩

variable [DecidableEq S] [DecidableEq A]

def residual (D : Design S A) (P : Kernel S A) (h : List S) (i : S × A) (j : S) :=
  counts D i j h-visits D i h*P i j
def energy (D : Design S A) (P : Kernel S A) (h : List S) :=
  ∑ i, ∑ j, (residual D P h i j)^2

variable {D : Design S A}
omit [Fintype A] in
theorem variance (hp : valid P) (h : List S) (i : S × A) (j : S) :
    ∑ x, P (D h) x*(residual D P (x::h) i j)^2 =
      (residual D P h i j)^2 + if D h = i then P i j*(1-P i j) else 0 := by
  by_cases e : D h = i
  · have f (x : S) : P (D h) x*(residual D P (x::h) i j)^2 =
        P i x*(residual D P h i j-P i j)^2 +
        (if x = j then P i j*(2*(residual D P h i j-P i j)+1) else 0) := by
      by_cases a : x = j
      · simp [residual,counts,visits,e,a]; ring
      simp only [residual,counts,visits,ite_true,ite_eq_right a,e]
      ring
    simp only [f,sum_add_distrib,← sum_mul,(hp i).2,one_mul,sum_ite_eq',mem_univ,ite_true,ite_eq_left e]
    ring
  simp [residual,counts,visits,e,← sum_mul,(hp (D h)).2]

theorem drift (hp : valid P) (D : Design S A) (h : List S) :
    ∑ x, P (D h) x*energy D P (x::h) ≤ energy D P h + 1 := by
  simp only [energy,mul_sum]
  rw [sum_comm]
  have e (i : S × A) :
      (∑ x, ∑ j, P (D h) x*(residual D P (x::h) i j)^2) =
      (∑ j, (residual D P h i j)^2) +
        if D h = i then ∑ j, P i j*(1-P i j) else 0 := by
    rw [sum_comm]
    simp only [variance hp,sum_add_distrib]
    split <;> simp_all only [sum_const_zero]
  simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  have v : ∑ j, P (D h) j*(1-P (D h) j) ≤ 1 := by
    apply le_trans _ (hp (D h)).2.le
    exact sum_le_sum fun j _ => mul_le_of_le_one_right ((hp _).1 _) (sub_le_self _ ((hp _).1 _))
  linarith

theorem crossing (hp : valid P) (D : Design S A) (bad : List S → Prop) {B : ℝ}
    (implies : ∀ h, bad h → B^2 ≤ energy D P h)
    (n : ℕ) (h : List S) :
    B^2*hit P D bad n h ≤ energy D P h + n := by
  have pos (l : List S) : 0 ≤ energy D P l :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  induction n generalizing h with
  | zero =>
    rw [hit,Nat.cast_zero,add_zero]
    split
    · rename_i e
      simpa using implies h e
    simpa using pos h
  | succ n ih =>
    rw [hit,Nat.cast_succ]
    split
    · rename_i e
      linarith [implies h e,Nat.cast_nonneg (α:=ℝ) n]
    have v := sum_le_sum (s:=univ) fun x _ =>
      mul_le_mul_of_nonneg_left (ih (x::h)) ((hp (D h)).1 x)
    simp only [mul_add,sum_add_distrib,← sum_mul,(hp (D h)).2,one_mul,
      mul_left_comm (P (D h) _) (B^2),← mul_sum] at v
    linarith [drift hp D h]

theorem coord {B : ℝ} (hb : 0 < B) (h : List S) (he : energy D P h < B^2)
    (i : S × A) (j : S) : |residual D P h i j| ≤ B := by
  have e : (residual D P h i j)^2 ≤ energy D P h :=
    (single_le_sum (f:=fun x => (residual D P h i x)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f:=fun y => ∑ x, (residual D P h y x)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  nlinarith [sq_abs (residual D P h i j)]

variable {G B : ℝ}
theorem row (hb : 0 < B) (hg : 1 ≤ G) (hq : plausible P Q G)
    (h : List S) (he : energy D P h < B^2) (i : S × A) (w : S → ℝ)
    (m t : ℝ) (hm : ∀ j, m ≤ w j) :
    rowBound D h i B G m t w ≤ ∑ j, Q i j*w j := by
  have sp := (hq.1 i).2
  have v : m ≤ ∑ j, Q i j*w j := by
    apply le_trans (le_of_eq (show m = ∑ j, Q i j*m by rw [← sum_mul,sp,one_mul]))
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) ((hq.1 i).1 j)
  unfold rowBound
  split
  · rename_i n
    apply max_le v
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ n]
    have e : (∑ j, Q i j*w j)-t = ∑ j, Q i j*(w j-t) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,sp,one_mul]
    rw [e,sum_mul]
    apply sum_le_sum
    intro j _
    let y := w j-t
    have k : P i j*tilt G y ≤ Q i j*y := by
      have a := (hq.2 i j).1
      have b := (hq.2 i j).2
      have p : 0 ≤ P i j := by
        by_contra! u
        linarith [(hq.1 i).1 j,mul_neg_of_pos_of_neg (by linarith : 0 < G) u]
      rcases le_total 0 y with l|l
      · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) p).trans
        rw [mul_div_assoc',← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right a l
      apply (mul_le_mul_of_nonneg_left (min_le_right _ _) p).trans
      rw [← mul_assoc,mul_comm (P i j)]
      exact mul_le_mul_of_nonpos_right b l
    have a := mul_le_mul_of_nonneg_right (coord hb h he i j) (abs_nonneg (tilt G y))
    rw [← abs_mul] at a
    have b := (le_abs_self _).trans a
    unfold residual at b
    change counts D i j h*tilt G y - B*|tilt G y| ≤ Q i j*y*visits D i h
    linarith [mul_le_mul_of_nonneg_left k n.le]
  exact v

omit [Fintype A] in
theorem correct [Nonempty S] (D : Design S A) (h : List S) (B G : ℝ)
    (hu : γ < 1) (π : S → A) (r : S × A → ℝ) (w t : S → ℝ) (m : ℝ)
    (hm : ∀ j, m ≤ w j) :
    let c := correction D h B G γ π r w t m
    certified D h B G γ π r (fun j => w j-c) (fun j => t j-c) (m-c) := by
  intro c
  refine ⟨fun j => by linarith [hm j],?_⟩
  intro i
  have e : rowBound D h (i,π i) B G (m-c) (t i-c) (fun j => w j-c) =
      rowBound D h (i,π i) B G m (t i) w-c := by
    unfold rowBound
    split
    · simp only [sub_sub_sub_cancel_right]
      rw [show ∀ a : ℝ, t i-c+a = t i+a-c from fun a => by ring]
      simp only [max_def]; split <;> split <;> linarith
    rfl
  rw [e]
  have u : excess D h B G γ π r w t m i ≤ c*(1-γ) := by
    unfold c correction
    rw [div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
    exact le_sup' (excess D h B G γ π r w t m) (mem_univ _)
  unfold excess at u
  linarith

theorem coverage (hp : valid P) (D : Design S A) (hb : 0 < B) (n : ℕ) :
    B^2*hit P D (unsafeBound P D B) n [] ≤ n := by
  have imp (h : List S) (bad : unsafeBound P D B h) : B^2 ≤ energy D P h := by
    obtain ⟨G,γ,π,r,w,t,m,Q,v,hG,hg,hu,hc,hq,hv,i,hi⟩ := bad
    by_contra! he
    have hw : subsolution Q π γ r w := by
      intro j
      apply (hc.2 j).trans
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (row hb hG hq h he (j,π j) w m (t j) hc.1) hg)
    exact hi.not_ge (comparison hq.1 hg hu hw hv i)
  simpa [energy,residual,counts,visits] using crossing hp D _ imp n []


end Boundless.Curated.CS_H_CI_0087
open Boundless.Curated.CS_H_CI_0087 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0087.OpenProblem := by
  intro X U _ _ _ _ _ P D N B α hp hb _ _ hn
  refine ⟨?_,fun _ hq _ hg hu => existsValue hq hg hu,?_,?_⟩
  · intro G hg
    exact ⟨hp,fun i j => ⟨div_le_self ((hp i).1 j) hg,le_mul_of_one_le_left ((hp i).1 j) hg⟩⟩
  · intro h G γ π r w t m _ _ hu hm
    exact correct D h B G hu π r w t m hm
  apply le_of_mul_le_mul_left _ (pow_pos hb 2)
  exact (coverage hp D hb N).trans (hn.trans (le_of_eq (mul_comm _ _)))

#print axioms BR.solution
