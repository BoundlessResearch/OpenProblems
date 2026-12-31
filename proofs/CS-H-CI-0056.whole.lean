import Boundless.Problems.Curated.CS_H_CI_0056
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
open Boundless.Curated.CS_H_CI_0056
namespace Trim
noncomputable section
variable {I : Type} [Fintype I]
theorem bias (p q : I → ℝ) :
    IsGreatest {r | ∃ y : I → ℝ, (∀ i, |y i| ≤ 1) ∧ r = |target q y-target p y|}
      (drift p q) := by
  constructor
  · let y := fun i => if p i ≤ q i then (1:ℝ) else -1
    refine ⟨y,fun i => by unfold y;split <;> norm_num,?_⟩
    have e : target q y-target p y = drift p q := by
      rw [target,target,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold y
      split
      · rename_i h;rw [abs_of_nonneg (sub_nonneg.mpr h)];ring
      · rename_i h;rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))];ring
    rw [e,abs_of_nonneg (show 0 ≤ drift p q from Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  · rintro _ ⟨y,hy,rfl⟩
    rw [target,target,← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
    intro i _
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hy i)

lemma cell (p v a b r : ℝ) (hv : 0 < v) (hab : a ≤ b) :
    let q := max (a/v) (min p (b/v))
    (a+b)*(r-q) + (b-a)*(|q-p|-|r-p|) ≤ 2*v*q*(r-q) := by
  intro q
  have ord := div_le_div_of_nonneg_right hab hv.le
  by_cases lo : p ≤ a/v
  · have e : q = a/v := max_eq_left ((min_le_left _ _).trans lo)
    have l : p ≤ q := e.symm ▸ lo
    have g : v*q = a := by rw [e,mul_div_cancel₀ _ hv.ne']
    rw [abs_of_nonneg (sub_nonneg.mpr l),mul_assoc 2 v q,g]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (r-p)) (sub_nonneg.mpr hab)]
  by_cases hi : b/v ≤ p
  · have e : q = b/v := by unfold q;rw [min_eq_right hi,max_eq_right ord]
    have l : q ≤ p := e.symm ▸ hi
    have g : v*q = b := by rw [e,mul_div_cancel₀ _ hv.ne']
    rw [abs_of_nonpos (sub_nonpos.mpr l),mul_assoc 2 v q,g]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (r-p)) (sub_nonneg.mpr hab)]
  have l := le_of_not_ge lo
  have u := le_of_not_ge hi
  have e : q = p := by unfold q;rw [min_eq_left u,max_eq_right l]
  rw [e,sub_self,abs_zero]
  have h1 := (div_le_iff₀ hv).mp l
  have h2 := (le_div_iff₀ hv).mp u
  rcases le_total p r with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h)]
end
end Trim
namespace Trim
variable {I : Type} [Fintype I]
theorem frontier (p v : I → ℝ) (hv : ∀ i, 0 < v i) (a b : ℝ) (hab : a ≤ b)
    (h : ∑ i, clamp p v a b i = 1) (r : I → ℝ) (hr : ∑ i, r i = 1) :
    let q := clamp p v a b
    variance v q + (b-a)*(drift p q-drift p r) + variance v (r-q) ≤ variance v r := by
  intro q
  have k (i : I) : v i*(q i)^2 + (b-a)*(|q i-p i|-|r i-p i|) +
      v i*(r i-q i)^2 + (a+b)*(r i-q i) ≤ v i*(r i)^2 := by
    have g := cell (p i) (v i) a b (r i) (hv i) hab
    change (a+b)*(r i-q i) + (b-a)*(|q i-p i|-|r i-p i|) ≤ 2*v i*q i*(r i-q i) at g
    linarith
  have he : ∑ i, q i = 1 := h
  have g := Finset.sum_le_sum (s:=Finset.univ) fun i _ => k i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hr,he,
    sub_self,mul_zero,add_zero,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_sub_distrib] at g
  exact g

theorem unique (p v : I → ℝ) (hv : ∀ i, 0 < v i) (a b : ℝ) (hab : a ≤ b)
    (h : ∑ i, clamp p v a b i = 1) (r : I → ℝ) (hr : ∑ i, r i = 1)
    (hd : drift p r ≤ drift p (clamp p v a b)) (ne : r ≠ clamp p v a b) :
    variance v (clamp p v a b) < variance v r := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have pos : 0 < variance v (r-clamp p v a b) := by
    apply Finset.sum_pos'
    · exact fun j _ => mul_nonneg (hv j).le (sq_nonneg _)
    · exact ⟨i,Finset.mem_univ i,mul_pos (hv i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩
  have g := frontier p v hv a b hab h r hr
  dsimp only at g
  linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hd)]
end Trim
namespace Trim
variable {I : Type} [Fintype I]
theorem existsClamp (p v : I → ℝ) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (hv : ∀ i, 0 < v i) (L : ℝ) (_hl : 0 ≤ L) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ i, 0 ≤ clamp p v a (a+L) i) ∧
      ∑ i, clamp p v a (a+L) i = 1 := by
  let M := ∑ i, v i * p i
  have h (i : I) : v i * p i ≤ M :=
    Finset.single_le_sum (f:=fun j => v j * p j)
      (fun j _ => mul_nonneg (hv j).le (hp j)) (Finset.mem_univ i)
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (hp i)
  let F := fun a => ∑ i, clamp p v a (a+L) i
  have cont : Continuous F := by
    apply continuous_finsetSum
    intro i _
    unfold clamp
    exact (continuous_id.div_const _).max
      (continuous_const.min ((continuous_id.add continuous_const).div_const _))
  have left : F 0 ≤ 1 := by
    apply le_trans _ one.le
    apply Finset.sum_le_sum
    intro i _
    unfold clamp
    rw [zero_div]
    exact max_le (hp i) (min_le_left _ _)
  have right : 1 ≤ F M := by
    apply le_trans one.ge
    apply Finset.sum_le_sum
    intro i _
    exact le_trans ((le_div_iff₀ (hv i)).mpr (by rw [mul_comm];exact h i)) (le_max_left _ _)
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc hm cont.continuousOn (show (1:ℝ) ∈ Set.Icc (F 0) (F M) from ⟨left,right⟩)
  exact ⟨a,ha.1,fun i => le_trans (div_nonneg ha.1 (hv i).le) (le_max_left _ _),e⟩
end Trim
namespace Trim
noncomputable section
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω]
theorem second (N : Noise I Ω) (q : I → ℝ) :
    ∑ o, N.μ o * (target q (N.z o))^2 = variance N.v q := by
  classical
  have aux (o : Ω) : N.μ o * (target q (N.z o))^2 =
      ∑ i, ∑ j, q i*q j*(N.μ o*(N.z o i*N.z o j)) := by
    rw [target,sq,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [aux]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · rw [← Finset.mul_sum]
    simp only [← sq,N.diag,mul_comm (N.v i)]
  · intro j _ hj
    rw [← Finset.mul_sum,N.off i j (Ne.symm hj),mul_zero]
  · simp

theorem twoSided (N : Noise I Ω) (p q y : I → ℝ) (r : ℝ) (hr : 0 < r) :
    let b := |target q y-target p y|
    miss N p q y (b+r) ≤ variance N.v q / r^2 ∧
    ∀ s, s+r ≤ b → 1 - variance N.v q / r^2 ≤ miss N p q y s := by
  intro b
  have bound (g : Ω → ℝ) (hg : ∀ o, g o ≤ N.μ o)
      (hs : ∀ o, |target q (N.z o)| < r → g o ≤ 0) :
      ∑ o, g o ≤ variance N.v q / r^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr),Finset.sum_mul,← second N q]
    apply Finset.sum_le_sum
    intro o _
    rcases lt_or_ge |target q (N.z o)| r with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (hs o h) (sq_nonneg r)).trans
        (mul_nonneg (N.pos o) (sq_nonneg _))
    · exact mul_le_mul (hg o) (by simpa only [sq_abs] using pow_le_pow_left₀ hr.le h 2)
        (sq_nonneg _) (N.pos o)
  constructor
  · unfold miss
    apply bound
    · intro o;split <;> first | exact le_rfl | exact N.pos o
    · intro o h
      split
      · rename_i e
        unfold b at e
        rw [show target q y + target q (N.z o) - target p y =
          target q y - target p y + target q (N.z o) by ring] at e
        linarith [abs_add_le (target q y-target p y) (target q (N.z o))]
      · exact le_rfl
  · intro s h
    rw [sub_le_comm,← N.one,miss,← Finset.sum_sub_distrib]
    apply bound
    · intro o;split <;> linarith [N.pos o]
    · intro o ho
      split
      · simp
      · rename_i e
        unfold b at h
        have a := abs_sub_le (target q y + target q (N.z o) - target p y) 0 (target q (N.z o))
        rw [sub_zero,zero_sub,abs_neg,show target q y + target q (N.z o) - target p y -
          target q (N.z o) = target q y-target p y by ring] at a
        linarith
end
end Trim
namespace Trim
variable {I Ω : Type} [Fintype I] [Fintype Ω]
theorem honest (N : Noise I Ω) (p q : I → ℝ) (r : ℝ) (hr : 0 < r) :
    (∀ y, (∀ i, |y i| ≤ 1) → miss N p q y (drift p q+r) ≤ variance N.v q / r^2) ∧
    ∃ y, (∀ i, |y i| ≤ 1) ∧
      ∀ s, s+r ≤ drift p q → 1 - variance N.v q / r^2 ≤ miss N p q y s := by
  constructor
  · intro y hy
    apply le_trans _ (twoSided N p q y r hr).1
    unfold miss
    apply Finset.sum_le_sum
    intro o _
    have h := (bias p q).2 (show |target q y-target p y| ∈
      {z | ∃ x : I → ℝ, (∀ i, |x i| ≤ 1) ∧ z = |target q x-target p x|} from ⟨y,hy,rfl⟩)
    change |target q y-target p y| ≤ drift p q at h
    split_ifs <;> linarith [N.pos o]
  · obtain ⟨y,hy,e⟩ := (bias p q).1
    exact ⟨y,hy,fun s h => (twoSided N p q y r hr).2 s (h.trans_eq e)⟩

theorem mse (N : Noise I Ω) (p q y : I → ℝ) :
    ∑ o, N.μ o * (target q y + target q (N.z o) - target p y)^2 =
      variance N.v q + (target q y-target p y)^2 := by
  have c : ∑ o, N.μ o * target q (N.z o) = 0 := by
    simp only [target,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [mul_left_comm (N.μ _) (q i)]
    rw [← Finset.mul_sum,N.center,mul_zero]
  let d := target q y-target p y
  have e (o : Ω) : N.μ o * (target q y + target q (N.z o) - target p y)^2 =
      N.μ o * (target q (N.z o))^2 + (N.μ o * target q (N.z o))*(2*d) + N.μ o*d^2 := by
    unfold d;ring
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,second,c,N.one,zero_mul,one_mul,add_zero,d]

theorem hard (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (k : I → ℝ) (hk : ∀ i, k i = 0 ∨ k i = 1)
    (m : ℝ) (hm : m = ∑ i, p i*k i) (pos : 0 < m) :
    drift p (fun i => p i*k i/m) = 2*(1-m) := by
  have u : m ≤ 1 := by
    rw [hm]
    exact (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_of_le_one_right (hp i) (show k i ≤ 1 by rcases hk i with h|h <;> linarith)).trans_eq one
  have e (i : I) : |p i*k i/m - p i| = p i + p i*k i/m - p i*k i*2 := by
    rcases hk i with h|h
    · simp [h,abs_of_nonneg (hp i)]
    · rw [h,mul_one,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ pos).mpr
        (mul_le_of_le_one_right (hp i) u)))]
      ring
  unfold drift
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,one,← Finset.sum_mul,← hm]
  simp only [div_eq_mul_inv,← Finset.sum_mul,← hm,mul_inv_cancel₀ pos.ne']
  ring
end Trim

namespace Trim
variable {I : Type} [Fintype I]
theorem overlap (p e v : I → ℝ) (_hv : ∀ i, 0 < v i)
    (scale : ℝ) (h : ∀ i, v i * (p i * e i * (1-e i)) = scale)
    (m : ℝ) (hm : m = ∑ i, p i * e i * (1-e i)) (pos : 0 < m)
    (r : I → ℝ) (hr : ∑ i, r i = 1) :
    let q := fun i => p i * e i * (1-e i) / m
    variance v r = scale / m + variance v (r-q) := by
  intro q
  have one : ∑ i, q i = 1 := by
    simp only [q,div_eq_mul_inv,← Finset.sum_mul,← hm,mul_inv_cancel₀ pos.ne']
  have g (i : I) : v i*q i = scale/m := by
    unfold q
    rw [← mul_div_assoc,h]
  have a (i : I) : v i*(r i)^2 =
      scale/m*(2*r i-q i)+v i*((r-q) i)^2 := by
    rw [← g i,Pi.sub_apply]
    ring
  unfold variance
  simp_rw [a]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← Finset.mul_sum,hr,one]
  ring
end Trim
theorem BR.solution : Boundless.Curated.CS_H_CI_0056.OpenProblem := by
  exact ⟨@Trim.bias, @Trim.hard, @Trim.existsClamp, @Trim.frontier, @Trim.unique, @Trim.overlap, @Trim.mse, @Trim.honest⟩
#print axioms BR.solution
