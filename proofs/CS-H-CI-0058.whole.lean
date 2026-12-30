import Boundless.Problems.Curated.CS_H_CI_0058
/- CS-H-CI-0058. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0058
open Finset
variable {S Z : Type} [Fintype S] [Fintype Z]

theorem bias {p : S → ℝ} {z : S → Z} {Y : S → ℝ} {W : S → Z → ℝ} {m h : Z → ℝ}
    (hc : calibrated p z Y W m h) (g a : Z → ℝ) :
    mean p (score z Y W g a) - mean p (direct W m) = remainder p z m h g a := by
  have f := hc.1 a
  have v := hc.2 g
  have w := hc.2 m
  unfold score remainder mean at *
  simp only [mul_add,sum_add_distrib,v,w]
  rw [← sum_add_distrib,← sum_sub_distrib,← sub_zero (∑ i, (_ - _)),← f,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

variable {P X : Kernel S} {γ A : ℝ}
theorem positive (hg : 0 < γ) (hu : γ ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    0 < gain γ x := by
  unfold gain
  nlinarith [(abs_le.mp hx).1]

omit [Fintype S] in
theorem capPos (hg : 0 < γ) (hu : γ ≤ 1) (hx : ∀ h i, |X h i| ≤ 1) (h : List S) :
    0 < capital X γ h := by
  induction h with
  | nil => exact one_pos
  | cons i h ih => exact mul_pos ih (positive hg hu (hx h i))

theorem incMean {p : S → ℝ} (hp : prob p) (f : S → ℝ) (γ : ℝ) :
    mean p (fun i => gain γ (f i)) = 1+γ*mean p f/4 := by
  have e (i : S) : p i * gain γ (f i) = p i + (γ/4)*(p i*f i) := by unfold gain; ring
  simp only [mean,e,sum_add_distrib,hp.2,← mul_sum]
  ring

theorem contraction {p : S → ℝ} (hp : prob p) (hg : 0 < γ) (hu : γ ≤ 1)
    {f : S → ℝ} (hx : ∀ i, |f i| ≤ 1) (ha : γ ≤ mean p f) :
    mean p (fun i => 1/gain γ (f i)) ≤ 1-γ^2/8 := by
  have v (i : S) : 1/gain γ (f i) ≤ 1-γ*(f i)/4+γ^2/8 := by
    let y := γ*f i/4
    have d : -1/2 ≤ y := by unfold y; nlinarith [(abs_le.mp (hx i)).1]
    have e : 2*y^2 ≤ γ^2/8 := by
      have a := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      rw [sq_abs,one_pow] at a
      unfold y
      nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg γ)]
    change 1/(1+y) ≤ 1-y+γ^2/8
    apply le_trans _ (add_le_add_right e (1-y))
    apply (div_le_iff₀ (by linarith : 0 < 1+y)).mpr
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1+2*y by linarith)]
  have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (v i) (hp.1 i)
  have e (i : S) : p i*(1-γ*f i/4+γ^2/8) = p i*(1+γ^2/8)-(γ/4)*(p i*f i) := by ring
  simp only [e,sum_sub_distrib,← sum_mul,← mul_sum,hp.2] at h
  unfold mean at *
  linarith [mul_le_mul_of_nonneg_left ha hg.le]

theorem monoMean {p : S → ℝ} (hp : prob p) {f g : S → ℝ} (h : ∀ i, f i ≤ g i) :
    mean p f ≤ mean p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

theorem mult (p f : S → ℝ) (c : ℝ) : mean p (fun i => c*f i) = c*mean p f := by
  simp only [mean,mul_left_comm (p _) c,← mul_sum]

theorem optional {K : List S → ℝ} (hp : ∀ h, prob (P h))
    (sm : ∀ h, mean (P h) (fun i => K (i::h)) ≤ K h)
    (stop : List S → Bool) (n : ℕ) (h : List S) :
    stopped P stop K n h ≤ K h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stopped]; split
    · exact le_rfl
    exact (monoMean (hp h) (fun i => ih (i::h))).trans (sm h)

theorem ville {K : List S → ℝ} (hp : ∀ h, prob (P h)) (hk : ∀ h, 0 < K h)
    (sm : ∀ h, mean (P h) (fun i => K (i::h)) ≤ K h)
    (A : ℝ) (n : ℕ) (h : List S) : A*hit P K A n h ≤ K h := by
  induction n generalizing h with
  | zero => rw [hit]; split <;> simp_all only [mul_one,mul_zero]; exact (hk h).le
  | succ n ih =>
    rw [hit]; split
    · rwa [mul_one]
    rw [← mult]
    exact (monoMean (hp h) (fun i => ih (i::h))).trans (sm h)

theorem power (hp : ∀ h, prob (P h)) (hg : 0 < γ) (hu : γ ≤ 1)
    (hx : ∀ h i, |X h i| ≤ 1) (alt : ∀ h, γ ≤ mean (P h) (X h))
    (ha : 1 ≤ A) (n : ℕ) (h : List S) :
    1-hit P (capital X γ) A n h ≤ A*(1-γ^2/8)^n/capital X γ h := by
  have ha' : 0 < A := by linarith
  have hc : 0 < 1-γ^2/8 := by nlinarith
  have hk := capPos hg hu hx
  induction n generalizing h with
  | zero =>
    rw [hit,pow_zero,mul_one,le_div_iff₀ (hk h)]
    split <;> linarith
  | succ n ih =>
    rw [hit]; split
    · rw [sub_self]; exact div_nonneg (by positivity) (hk h).le
    have d (f : S → ℝ) : 1-mean (P h) f = mean (P h) (fun i => 1-f i) := by
      simp only [mean,mul_sub,mul_one,sum_sub_distrib,(hp h).2]
    rw [d]
    apply (monoMean (hp h) (fun i => ih (i::h))).trans
    have e (i : S) : A*(1-γ^2/8)^n/capital X γ (i::h) =
        (A*(1-γ^2/8)^n/capital X γ h)*(1/gain γ (X h i)) := by rw [capital]; ring
    simp only [e,mult]
    apply (mul_le_mul_of_nonneg_left (contraction (hp h) hg hu (hx h) (alt h))
      (div_nonneg (show 0 ≤ A*(1-γ^2/8)^n by positivity) (hk h).le)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem drift {z : S → Z} {Y : S → ℝ} {W : S → Z → ℝ} {m r g a : Fit S Z}
    {b : List S → ℝ} (hv : valid P z Y W m r g a b) (θ M : ℝ) (h : List S) :
    let t := mean (P h) (direct W (m h))
    let u := mean (P h) (innovation z Y W g a b θ M h)
    0 < M → t-θ-2*b h ≤ u*M ∧ u*M ≤ t-θ := by
  intro t u hm
  have e : u*M = mean (P h) (score z Y W (g h) (a h))-θ-b h := by
    unfold u mean innovation
    rw [sum_mul]
    simp only [mul_assoc,div_mul_cancel₀ _ hm.ne',mul_sub,sum_sub_distrib,← sum_mul,(hv h).1.2,one_mul]
  have v : |remainder (P h) z (m h) (r h) (g h) (a h)| ≤ b h := by
    rcases (hv h).2.2.2 with f|f|f
    · simp [remainder,mean,f,(hv h).2.2.1]
    · simp [remainder,mean,f,(hv h).2.2.1]
    exact f
  rw [← bias (hv h).2.1] at v
  unfold t
  constructor <;> linarith [(abs_le.mp v).1,(abs_le.mp v).2]


end Boundless.Curated.CS_H_CI_0058
open Finset Boundless.Curated.CS_H_CI_0058 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0058.OpenProblem := by
  intro S Z _ _ P z Y W m r g a b θ M γ hv hm hg hu X K target hx
  have hp := fun h => (hv h).1
  have hk := capPos hg hu hx
  refine ⟨rfl,hk,?_,?_⟩
  · intro hn
    have sm (h : List S) : mean (P h) (fun i => K (i::h)) ≤ K h := by
      have d : mean (P h) (X h)*M ≤ target h-θ := (drift hv θ M h hm).2
      have neg : mean (P h) (X h) ≤ 0 := by
        apply nonpos_of_mul_nonpos_left _ hm
        linarith [hn h]
      unfold K
      simp only [capital,mult,incMean (hp h)]
      apply mul_le_of_le_one_right (hk h).le
      nlinarith
    exact ⟨sm,fun stop n => optional hp sm stop n [],fun A _ n => ville hp hk sm A n []⟩
  intro ha A hA n
  have alt (h : List S) : γ ≤ mean (P h) (X h) := by
    have d : target h-θ-2*b h ≤ mean (P h) (X h)*M := (drift hv θ M h hm).1
    apply le_of_mul_le_mul_right _ hm
    linarith [ha h]
  simpa only [capital,div_one] using power hp hg hu hx alt hA n []

#print axioms BR.solution
