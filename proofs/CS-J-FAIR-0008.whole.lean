import Boundless.Problems.Curated.CS_J_FAIR_0008
/- CS-J-FAIR-0008. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0008
open Finset
variable {S : Type} [Fintype S]

theorem pos {m p q : ℝ} (hm : m ≤ 1) (hp : interior p) : 0 < den m p q :=
  add_pos_of_pos_of_nonneg (mul_pos hp.1 (sub_pos.mpr hp.2))
    (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _))

theorem need {P w y f : S → ℝ} {m p q B : ℝ} (hm : m ≤ 1) (hp : interior p)
    (h : shift P w y f m p q B) : inside m p q B := by
  obtain ⟨⟨nn,sp⟩,_,sw,hy,hf,sy,sf,_,sq,v⟩ := h
  let z := fun i => y i*(f i-q)+m*(q-p)
  have u : ∑ i, P i*(w i-1)*z i = m*(q-p) := by
    have e (i : S) : P i*(w i-1)*z i =
        P i*w i*y i*(f i-q) - P i*y i*f i + P i*y i*q +
        (P i*w i)* (m*(q-p)) - P i*(m*(q-p)) := by unfold z; ring
    simp only [e,sum_sub_distrib,sum_add_distrib,← sum_mul,sp,sw,sf,sy,sq]
    ring
  have b : ∑ i, P i*z i^2 ≤ m*den m p q := by
    have e (i : S) : P i*z i^2 ≤
        P i*y i*f i * (1-2*q+2*m*(q-p)) +
        P i*y i*(q^2-2*q*m*(q-p)) + P i*(m*(q-p))^2 := by
      have a := mul_nonneg (mul_nonneg (hy i).1 (sub_nonneg.mpr (hy i).2)) (sq_nonneg (f i-q))
      have c := mul_nonneg (hy i).1 (mul_nonneg (hf i).1 (sub_nonneg.mpr (hf i).2))
      unfold z
      linarith only [mul_nonneg (nn i) (add_nonneg a c)]
    refine (sum_le_sum fun i _ => e i).trans ?_
    simp only [sum_add_distrib,← sum_mul,sf,sy,sp]
    unfold den
    exact le_of_eq (by ring)
  let D := den m p q
  let a := q-p
  have pp (i : S) : 2*D*a*(P i*(w i-1)*z i) ≤
      D^2*(P i*(w i-1)^2) + a^2*(P i*z i^2) := by
    linarith only [mul_nonneg (nn i) (sq_nonneg (D*(w i-1)-a*z i))]
  have t := sum_le_sum (s:=univ) fun i _ => pp i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,u] at t
  unfold inside
  apply (mul_le_mul_iff_right₀ (pos (q:=q) hm hp)).mp
  unfold a D at t
  linarith only [t,mul_le_mul_of_nonneg_left v (sq_nonneg (den m p q)),
    mul_le_mul_of_nonneg_left b (sq_nonneg (q-p))]

def ratio (m p q : ℝ) : Atom → ℝ
  | none => (p*(1-p)+(q-p)^2)/den m p q
  | some true => (1-p)*q/den m p q
  | some false => p*(1-q)/den m p q

theorem attain {m p q B : ℝ} (hm : 0 < m) (hu : m ≤ 1) (hp : interior p)
    (hq : unit q) (h : inside m p q B) :
    shift (src m p) (ratio m p q) stratum score m p q B := by
  have hd := pos (q:=q) hu hp
  have hv := sub_pos.mpr hp.2
  have h0 := hp.1
  have h1 := hq.1
  have h2 := sub_nonneg.mpr hq.2
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|(_|_)) <;> simp only [src] <;> first | exact sub_nonneg.mpr hu | positivity
  · simp [Fintype.sum_option,src]; ring
  · rintro (_|(_|_)) <;> simp only [ratio] <;> positivity
  · simp [Fintype.sum_option,src,ratio]
    field_simp
    unfold den
    ring
  · rintro (_|(_|_)) <;> simp [stratum,unit]
  · rintro (_|(_|_)) <;> simp [score,unit]
  · simp [Fintype.sum_option,src,stratum]; ring
  · simp [Fintype.sum_option,src,stratum,score]
  · have e : (∑ i, src m p i*ratio m p q i*stratum i) = m*p*(1-p)/den m p q := by
      simp [Fintype.sum_option,src,stratum,ratio]
      ring
    rw [e]
    positivity
  · simp [Fintype.sum_option,src,stratum,ratio,score]
    ring
  · have e : (∑ i, src m p i*(ratio m p q i-1)^2) = m*(q-p)^2/den m p q := by
      simp [Fintype.sum_option,src,ratio]
      field_simp
      unfold den
      ring
    rw [e]
    exact (div_le_iff₀ hd).mpr h

theorem balanced {m B g : ℝ} (hm : 0 < m) (hu : m ≤ 1) (hb : 0 ≤ B) (hg : unit g) :
    spread m B g ↔ m*g^2 ≤ B*(1+(1-m)*g^2) := by
  have half : interior (1/2) := by unfold interior; norm_num
  constructor
  · rintro ⟨q,t,_,_,⟨w,hw⟩,⟨v,hv⟩,rfl⟩
    have a := need hu half hw
    have b := need hu half hv
    unfold inside den at a b
    rw [sq_abs]
    rcases le_total (m-B*(1-m)) 0 with e|e
    · linarith only [hb,mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg (q-t))]
    linarith only [a,b,mul_nonneg e (sq_nonneg (q+t-1))]
  intro h
  obtain ⟨l,u⟩ := hg
  have a : unit ((1+g)/2) := ⟨by linarith,by linarith⟩
  have b : unit ((1-g)/2) := ⟨by linarith,by linarith⟩
  refine ⟨_,_,a,b,⟨_,attain hm hu half a ?_⟩,⟨_,attain hm hu half b ?_⟩,?_⟩
  · unfold inside den; linarith
  · unfold inside den; linarith
  rw [show (1+g)/2-(1-g)/2 = g by ring,abs_of_nonneg l]

def bucket (y f : ℝ) : Atom := if y = 0 then none else some (decide (f = 1))

theorem transport {P y f : S → ℝ} {m p q B : ℝ}
    (hp : law P) (hy : ∀ i, hard (y i)) (hf : ∀ i, hard (f i))
    (sy : ∑ i, P i*y i = m) (sf : ∑ i, P i*y i*f i = m*p)
    {w : Atom → ℝ} (h : shift (src m p) w stratum score m p q B) :
    shift P (fun i => w (bucket (y i) (f i))) y f m p q B := by
  have map (g : Atom → ℝ) :
      ∑ i, P i*g (bucket (y i) (f i)) = ∑ j, src m p j*g j := by
    have e (i : S) : P i*g (bucket (y i) (f i)) =
        (P i-P i*y i)*g none + (P i*y i-P i*y i*f i)*g (some false) +
        (P i*y i*f i)*g (some true) := by
      rcases hy i with a|a <;> rcases hf i with b|b <;> simp [bucket,a,b]
    simp only [e,sum_add_distrib,← sum_mul,sum_sub_distrib,sy,sf,hp.2]
    simp [Fintype.sum_option,src]
    ring
  obtain ⟨_,nn,sw,_,_,_,_,pos,sq,v⟩ := h
  have u {x : ℝ} (a : hard x) : unit x := by rcases a with rfl|rfl <;> simp [unit]
  refine ⟨hp,fun _ => nn _,(map w).trans sw,fun i => u (hy i),fun i => u (hf i),sy,sf,?_,?_,?_⟩
  · have e := map (fun i => w i*stratum i)
    simp only [← mul_assoc] at e
    rw [← e] at pos
    refine pos.trans_le (sum_le_sum fun i _ => le_of_eq ?_)
    rcases hy i with a|a <;> simp [bucket,a,stratum]
  · have e := map (fun i => w i*stratum i*(score i-q))
    simp only [← mul_assoc] at e
    refine Eq.trans (sum_congr rfl ?_) (e.trans sq)
    intro i _
    rcases hy i with a|a <;> rcases hf i with b|b <;> simp [bucket,a,b,stratum,score]
  exact (map (fun i => (w i-1)^2)).le.trans v

theorem labelUpper (a b c d x y s t u v : ℝ) (hs : radius x s u) (ht : radius y t v) :
    disparity a b c d s t ≤ disparity a b c d x y + u*|a-b| + v*|c-d| := by
  have k := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg (a-b))
  have j := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (c-d))
  rw [← abs_mul] at k j
  have A := abs_le.mp k
  have C := abs_le.mp j
  unfold disparity labelMean
  generalize h : x*a+(1-x)*b-(y*c+(1-y)*d) = z
  exact abs_le.mpr ⟨by linarith [neg_le_abs z],by linarith [le_abs_self z]⟩

theorem labelSharp (a b u v : ℝ) (hu : unit u) (hv : unit v) (cap : u+v ≤ 1) :
    ∃ x s t, unit x ∧ radius x s u ∧ radius x t v ∧ disparity a b a b x x = 0 ∧
      disparity a b a b s t = u*|a-b| + v*|a-b| := by
  obtain ⟨lu,_⟩ := hu
  obtain ⟨lv,_⟩ := hv
  refine ⟨v,u+v,0,⟨lv,by linarith⟩,⟨⟨by linarith,cap⟩,?_⟩,⟨by simp [unit],?_⟩,by simp [disparity],?_⟩
  · simp [abs_of_nonneg lu]
  · simp [abs_of_nonneg lv]
  unfold disparity labelMean
  rw [show (u+v)*a+(1-(u+v))*b-(0*a+(1-0)*b) = (u+v)*(a-b) by ring,
    abs_mul,abs_of_nonneg (add_nonneg lu lv),add_mul]

theorem invariant {x y : ℝ} (hx : interior x) (hy : interior y) (a b c d : ℝ) :
    conditionalGap x y a c = |a-c| ∧
    conditionalGap (1-x) (1-y) b d = |b-d| := by
  have e {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (s t : ℝ) : conditionalGap u v s t = |s-t| := by
    unfold conditionalGap
    rw [mul_div_cancel_left₀ _ hu.ne',mul_div_cancel_left₀ _ hv.ne']
  exact ⟨e hx.1 hy.1 a c,e (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) b d⟩

theorem ceiling (a b u v x s t : ℝ) (hs : radius x s u) (ht : radius x t v) :
    disparity a b a b s t ≤ min 1 (u+v) * |a-b| := by
  unfold disparity labelMean
  rw [show s*a+(1-s)*b-(t*a+(1-t)*b) = (s-t)*(a-b) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have e := abs_le.mp hs.2
  have f := abs_le.mp ht.2
  have c := hs.1
  have d := ht.1
  unfold unit at c d
  exact le_min (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem labelAll (a b u v : ℝ) (hu : unit u) (hv : unit v) :
    ∃ x s t, unit x ∧ radius x s u ∧ radius x t v ∧ disparity a b a b x x = 0 ∧
      disparity a b a b s t = min 1 (u+v) * |a-b| := by
  rcases le_total (u+v) 1 with h|h
  · rw [min_eq_right h,add_mul]
    exact labelSharp a b u v hu hv h
  refine ⟨v,1,0,hv,⟨by simp [unit],?_⟩,⟨by simp [unit],?_⟩,by simp [disparity],?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hv.2)]; linarith
  · simp [abs_of_nonneg hv.1]
  simp [disparity,labelMean,min_eq_left h]
end Boundless.Curated.CS_J_FAIR_0008

open Boundless.Curated.CS_J_FAIR_0008 in
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0008.OpenProblem := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ hu hp h => need hu hp h,?_,
    fun _ _ _ hm hu hb hg => balanced hm hu hb hg,labelUpper,
    fun a b u v _ _ hu hv => ⟨ceiling a b u v,labelAll a b u v hu hv⟩,
    fun _ _ a b c d hx hy => invariant hx hy a b c d⟩
  intro S inst P y f m p q B lawP hy hf sy sf hm hu hp hq
  exact ⟨fun ⟨_,h⟩ => need hu hp h,fun h =>
    ⟨_,transport lawP hy hf sy sf (attain hm hu hp hq h)⟩⟩

#print axioms BR.solution
