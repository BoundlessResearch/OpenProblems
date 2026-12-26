import Boundless.Problems.Curated.RectangularTableConjecture
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Counterexample to the rectangular table conjecture (Sadr, Conjecture 2)

Use the disk of radius 3, diagonal angle π/4, and circumradius 1.  The height is a
small cubic perturbation of a radial profile, with a deliberately nonconstant
radial slope near the unit circle.  More precisely, for f and g the components
of z³ clamped to [-2,2], the height before the upper cutoff 31/4 is

  (1 + fg/1000) (|z|² - 1 - 2ef + e²(f² + 5g²)) + 4e²(g² - f²).

Here e is a sufficiently small positive real parameter.  The constant exterior
and the center restriction are both essential to the estimates below.

Equal opposite heights force |center| ≤ 30e.  In coordinates centered on a
unit direction u, set k = center/(eu) and w = u³.  The two opposite differences
divided by e and the difference of opposite sums divided by e² extend to
continuous equations in (e,k,w), even at e = 0.  The first two equations at
zero force the two projections of k.  The surviving second-order discrepancy
between the two averages is then exactly -2/1000, independent of w.  Compactness
excludes solutions for all sufficiently small positive e.
-/
noncomputable section
namespace SadrCounterexample
open Complex Metric Set
open scoped ComplexConjugate

def t : ℝ := Real.sqrt 2 / 2
def turn : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

lemma t_sq : 2 * t^2 = 1 := by
  unfold t
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma t_pos : 0 < t := by unfold t; positivity

lemma t_le : t ≤ 1 := by nlinarith only [t_sq,sq_nonneg (t-1)]

lemma turn_re : turn.re = t := by rw [turn,exp_ofReal_mul_I_re,Real.cos_pi_div_four,t]
lemma turn_im : turn.im = t := by rw [turn,exp_ofReal_mul_I_im,Real.sin_pi_div_four,t]
lemma turn_norm : ‖turn‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma view_norm (c u : ℂ) (hu : ‖u‖ = 1) : ‖c * conj u‖ = ‖c‖ := by
  rw [norm_mul,Complex.norm_conj,hu,mul_one]

lemma view_turn (k : ℂ) : (k * conj turn).re = t*(k.re+k.im) ∧
    (k * conj turn).im = t*(k.im-k.re) := by
  rw [mul_re,mul_im,Complex.conj_re,Complex.conj_im,turn_re,turn_im]
  constructor <;> ring

lemma view_bound (c u : ℂ) (hu : ‖u‖ = 1) :
    ‖c‖ ≤ 2*|(c * conj u).re| + 2*|(c * conj (u*turn)).re| := by
  rw [map_mul,← mul_assoc,← view_norm c u hu]
  generalize c * conj u = k
  have h : k.im = 2*t*(k * conj turn).re - k.re := by
    rw [(view_turn k).1]
    linarith only [congrArg (fun x : ℝ => x*(k.re+k.im)) t_sq]
  have h1 : |k.im| ≤ 2*|(k * conj turn).re| + |k.re| := by
    conv_lhs => rw [h]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (show 0 < 2*t by have := t_pos; positivity)]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith [t_le]) (abs_nonneg _)) _
  linarith only [h1,Complex.norm_le_abs_re_add_abs_im k]

/-- The clamp is inactive near the unit circle, but bounds the perturbation globally. -/
def clip (x : ℝ) : ℝ := max (-2) (min 2 x)
def weight (f g : ℝ) : ℝ := 1 + f*g/1000
def model (e d f g : ℝ) : ℝ :=
  weight f g * (d - 2*e*f + e^2*(f^2+5*g^2)) + 4*e^2*(g^2-f^2)
def raw (e : ℝ) (z : ℂ) : ℝ :=
  model e (normSq z - 1) (clip (z^3).re) (clip (z^3).im)
def hill (e : ℝ) (z : ℂ) : ℝ := min (31/4) (raw e z)

def Small (e : ℝ) : Prop := 0 < e ∧ e ≤ 1/1000

lemma hill_cont (e : ℝ) : Continuous (hill e) := by
  unfold hill raw model weight clip
  fun_prop

lemma clip_bound (x : ℝ) : |clip x| ≤ 2 := by
  rw [abs_le,clip]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

lemma clip_near {x : ℝ} (h : |x| ≤ 2) : clip x = x := by
  rw [clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

lemma weight_bound {f g : ℝ} (hf : |f| ≤ 2) (hg : |g| ≤ 2) :
    |weight f g - 1| ≤ 1/100 := by
  have hp : |f*g| ≤ 2*2 := by
    rw [abs_mul]
    exact mul_le_mul hf hg (abs_nonneg _) (by norm_num)
  rw [weight,abs_le]
  constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2]

lemma weight_pos {w : ℂ} (hw : ‖w‖ = 1) : 0 < weight w.re w.im := by
  have hb := weight_bound (f := w.re) (g := w.im)
    ((abs_re_le_norm _).trans (by rw [hw]; norm_num))
    ((abs_im_le_norm _).trans (by rw [hw]; norm_num))
  linarith only [(abs_le.mp hb).1]

lemma model_bound {e f g : ℝ} (he : Small e) (hf : |f| ≤ 2) (hg : |g| ≤ 2) (d : ℝ) :
    |model e d f g - d| ≤ |d|/100 + 12*e := by
  have ew := weight_bound hf hg
  have hw : |weight f g| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp ew).1,(abs_le.mp ew).2]
  have e0 := he.1
  have e2 : e^2 ≤ e/1000 := by nlinarith only [mul_le_mul_of_nonneg_left he.2 e0.le]
  have f2 : f^2 ≤ 4 := by nlinarith only [sq_le_sq.mpr (show |f| ≤ |(2:ℝ)| by simpa using hf)]
  have g2 : g^2 ≤ 4 := by nlinarith only [sq_le_sq.mpr (show |g| ≤ |(2:ℝ)| by simpa using hg)]
  have h1 : |(weight f g - 1)*d| ≤ (1/100)*|d| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ew (abs_nonneg _)
  have h2 : |weight f g * (2*e*f)| ≤ 2*(2*e*2) := by
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < 2*e by positivity)]
    exact mul_le_mul hw (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity) (by norm_num)
  have h3 : |weight f g * (e^2*(f^2+5*g^2))| ≤ 2*(e^2*24) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ e^2*(f^2+5*g^2) by positivity)]
    exact mul_le_mul hw (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (by positivity)
      (by norm_num)
  have h4 : |4*e^2*(g^2-f^2)| ≤ 4*e^2*4 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*e^2 by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]; constructor <;> linarith only [g2,f2,sq_nonneg f,sq_nonneg g]
  rw [model,abs_le]
  constructor <;> linarith only [e0,e2,(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
    (abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,(abs_le.mp h4).2]

lemma raw_bound {e : ℝ} (he : Small e) (z : ℂ) :
    |raw e z - (normSq z - 1)| ≤ |normSq z - 1|/100 + 12*e :=
  model_bound he (clip_bound _) (clip_bound _) _

lemma outside {e : ℝ} (he : Small e) (z : ℂ) (hz : z ∉ ball (0:ℂ) 3) : hill e z = 31/4 := by
  rw [mem_ball,dist_zero_right,not_lt] at hz
  have h9 : 9 ≤ normSq z := by rw [normSq_eq_norm_sq]; nlinarith
  have hb := (abs_le.mp (raw_bound he z)).1
  rw [abs_of_nonneg (show 0 ≤ normSq z - 1 by linarith)] at hb
  exact min_eq_left (by linarith only [hb,h9,he.2])

lemma inside {e : ℝ} (he : Small e) {z : ℂ} (hz : normSq z ≤ 17/2) : raw e z < 31/4 := by
  have h := (abs_le.mp (raw_bound he z)).2
  have hu : |normSq z - 1| ≤ 15/2 := by
    rw [abs_le]; constructor <;> linarith only [hz,normSq_nonneg z]
  linarith only [h,hu,hz,he.2]

def Level (h : ℂ → ℝ) (c u : ℂ) : Prop :=
  h (c+u) = h (c+u*turn) ∧ h (c+u*turn) = h (c-u) ∧ h (c-u) = h (c-u*turn)

lemma corner_bound (c u : ℂ) (hc : ‖c‖ ≤ 3) (hu : ‖u‖ = 1) :
    normSq (c+u) ≤ 17/2 ∨ normSq (c-u) ≤ 17/2 ∨
    normSq (c+u*turn) ≤ 17/2 ∨ normSq (c-u*turn) ≤ 17/2 := by
  have h0 := view_bound c u hu
  have h1 : normSq c ≤ 3*‖c‖ := by
    rw [normSq_eq_norm_sq]; nlinarith [mul_le_mul_of_nonneg_right hc (norm_nonneg c)]
  have hn : normSq u = 1 := by rw [normSq_eq_norm_sq,hu,one_pow]
  have hm : normSq (u*turn) = 1 := by rw [normSq_eq_norm_sq,norm_mul,hu,turn_norm,one_mul,one_pow]
  rw [normSq_add,normSq_sub,normSq_add,normSq_sub,hn,hm]
  by_contra! h
  obtain ⟨a,b,d,f⟩ := h
  have ha : 15/2 - normSq c < -2*|(c*conj u).re| := by
    rcases le_total 0 (c*conj u).re with h|h
    · rw [abs_of_nonneg h]; linarith only [b]
    · rw [abs_of_nonpos h]; linarith only [a]
  have hb : 15/2 - normSq c < -2*|(c*conj (u*turn)).re| := by
    rcases le_total 0 (c*conj (u*turn)).re with h|h
    · rw [abs_of_nonneg h]; linarith only [f]
    · rw [abs_of_nonpos h]; linarith only [d]
  linarith only [ha,hb,h0,h1,hc]

lemma uncap {e : ℝ} (he : Small e) (c u : ℂ) (hc : ‖c‖ ≤ 3) (hu : ‖u‖ = 1)
    (h : Level (hill e) c u) : Level (raw e) c u := by
  obtain ⟨h1,h2,h3⟩ := h
  have hl : hill e (c+u) < 31/4 := by
    rcases corner_bound c u hc hu with h|h|h|h
    · exact lt_of_le_of_lt (min_le_right _ _) (inside he h)
    · rw [h1,h2]; exact lt_of_le_of_lt (min_le_right _ _) (inside he h)
    · rw [h1]; exact lt_of_le_of_lt (min_le_right _ _) (inside he h)
    · rw [h1,h2,h3]; exact lt_of_le_of_lt (min_le_right _ _) (inside he h)
  have eq (z : ℂ) (hz : hill e (c+u) = hill e z) : raw e z = hill e (c+u) := by
    rw [hz] at hl ⊢
    unfold hill at hl ⊢
    exact (min_eq_right ((min_lt_iff.mp hl).resolve_left (lt_irrefl _)).le).symm
  exact ⟨(eq _ rfl).trans (eq _ h1).symm,(eq _ h1).trans (eq _ (h1.trans h2)).symm,
    (eq _ (h1.trans h2)).trans (eq _ ((h1.trans h2).trans h3)).symm⟩

lemma opposite_bound {e : ℝ} (he : Small e) (c u : ℂ) (hc : ‖c‖ ≤ 3) (hu : ‖u‖ = 1)
    (heq : raw e (c+u) = raw e (c-u)) : 4*|(c*conj u).re| ≤ ‖c‖/10 + 24*e := by
  have h1 : normSq c ≤ 3*‖c‖ := by
    rw [normSq_eq_norm_sq]; nlinarith [mul_le_mul_of_nonneg_right hc (norm_nonneg c)]
  have hn : normSq u = 1 := by rw [normSq_eq_norm_sq,hu,one_pow]
  have hp := abs_re_le_norm (c*conj u)
  rw [view_norm c u hu,abs_le] at hp
  have ha : |normSq (c+u)-1| ≤ 5*‖c‖ := by
    rw [normSq_add,hn,abs_le]; constructor <;> linarith [normSq_nonneg c,norm_nonneg c]
  have hb : |normSq (c-u)-1| ≤ 5*‖c‖ := by
    rw [normSq_sub,hn,abs_le]; constructor <;> linarith [normSq_nonneg c,norm_nonneg c]
  have h2 := (raw_bound he (c+u)).trans (show _ ≤ 5*‖c‖/100+12*e by linarith only [ha])
  have h3 := (raw_bound he (c-u)).trans (show _ ≤ 5*‖c‖/100+12*e by linarith only [hb])
  rw [heq,normSq_add,hn,abs_le] at h2
  rw [normSq_sub,hn,abs_le] at h3
  rcases le_total 0 (c*conj u).re with h|h
  · rw [abs_of_nonneg h]; linarith only [h2.1,h3.2]
  · rw [abs_of_nonpos h]; linarith only [h2.2,h3.1]

lemma center_bound {e : ℝ} (he : Small e) (c u : ℂ) (hc : ‖c‖ ≤ 3) (hu : ‖u‖ = 1)
    (h : Level (raw e) c u) : ‖c‖ ≤ 30*e := by
  have hv : ‖u*turn‖ = 1 := by rw [norm_mul,hu,turn_norm,mul_one]
  have h1 := opposite_bound he c u hc hu (h.1.trans h.2.1)
  have h2 := opposite_bound he c (u*turn) hc hv (h.2.1.trans h.2.2)
  linarith only [h1,h2,view_bound c u hu,he.1]

/-! In a frame with first diagonal direction u write w=u³ and c=euk.
Then (c+u)³ = w + e·drift.  Keeping the first-order term separate lets
us divide the difference by e and the sum by e² *before* taking a limit. -/
def drift (e : ℝ) (k w : ℂ) : ℂ := w * (3*k + e*(3*k^2 + e*k^3))
def moved (e : ℝ) (k w : ℂ) : ℂ := w + e*drift e k w

def slope (e : ℝ) (k w : ℂ) : ℝ :=
  ((drift e k w).re*w.im + w.re*(drift e k w).im +
   e*(drift e k w).re*(drift e k w).im)/1000

def rem (e : ℝ) (k w : ℂ) : ℝ :=
  let f := (moved e k w).re
  let g := (moved e k w).im
  2*(k.re-w.re)*slope e k w + weight f g * (normSq k - 2*(drift e k w).re + f^2 + 5*g^2)
    + 4*(g^2-f^2)

def leading (k w : ℂ) := 2*weight w.re w.im*(k.re-w.re)

def balance (e : ℝ) (k w : ℂ) := 2*leading k w + e*(rem e k w-rem e (-k) (-w))
def pairSum (e : ℝ) (k w : ℂ) := rem e k w+rem e (-k) (-w)

lemma moved_id (e : ℝ) (u k : ℂ) : (u*(1+e*k))^3 = moved e k (u^3) := by
  unfold moved drift
  ring

lemma moved_parts (e : ℝ) (k w : ℂ) :
    (moved e k w).re = w.re + e*(drift e k w).re ∧
    (moved e k w).im = w.im + e*(drift e k w).im := by
  simp [moved,mul_re,mul_im]

lemma slope_id (e : ℝ) (k w : ℂ) :
    weight (moved e k w).re (moved e k w).im = weight w.re w.im + e*slope e k w := by
  rw [(moved_parts e k w).1,(moved_parts e k w).2]
  unfold weight slope
  ring

lemma norm_move (e : ℝ) (u k : ℂ) (hu : ‖u‖ = 1) :
    normSq (u*(1+e*k)) - 1 = 2*e*k.re + e^2*normSq k := by
  rw [normSq_mul,normSq_eq_norm_sq,hu,one_pow,one_mul]
  simp only [normSq_apply,add_re,add_im,one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring

lemma model_expand (e : ℝ) (k w : ℂ) :
    model e (2*e*k.re + e^2*normSq k) (moved e k w).re (moved e k w).im =
      e*leading k w + e^2*rem e k w := by
  unfold model rem leading
  dsimp only
  rw [slope_id,(moved_parts e k w).1]
  ring

lemma raw_near (e : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 11/10) :
    raw e z = model e (normSq z - 1) (z^3).re (z^3).im := by
  have hh : ‖z^3‖ ≤ 2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz 3).trans (by norm_num)
  rw [raw,clip_near ((abs_re_le_norm _).trans hh),clip_near ((abs_im_le_norm _).trans hh)]

lemma expand {e : ℝ} (c u k : ℂ) (hu : ‖u‖ = 1) (hc : ‖c‖ ≤ 1/10)
    (hk : c = u*(e*k)) :
    raw e (c+u) = e*leading k (u^3) + e^2*rem e k (u^3) := by
  have hz : ‖c+u‖ ≤ 11/10 := (norm_add_le c u).trans (by linarith only [hc,hu])
  have heq : c+u = u*(1+e*k) := by rw [hk]; ring
  rw [raw_near e _ hz,heq,norm_move e u k hu,moved_id,model_expand]

lemma leading_neg (k w : ℂ) : leading (-k) (-w) = -leading k w := by
  simp only [leading,weight,neg_re,neg_im]; ring

lemma expand_neg {e : ℝ} (c u k : ℂ) (hu : ‖u‖ = 1) (hc : ‖c‖ ≤ 1/10)
    (hk : c = u*(e*k)) :
    raw e (c-u) = -(e*leading k (u^3)) + e^2*rem e (-k) (-(u^3)) := by
  have hh : c = -u*(e*(-k)) := by rw [hk]; ring
  have he := expand c (-u) (-k) (by rw [norm_neg,hu]) hc hh
  rw [show (-u)^3 = -(u^3) by ring,leading_neg,mul_neg] at he
  rw [sub_eq_add_neg]
  exact he

lemma pair_id {e : ℝ} (c u k : ℂ) (hu : ‖u‖ = 1) (hc : ‖c‖ ≤ 1/10)
    (hk : c = u*(e*k)) :
    raw e (c+u) - raw e (c-u) = e*balance e k (u^3) ∧
    raw e (c+u) + raw e (c-u) = e^2*pairSum e k (u^3) := by
  rw [expand c u k hu hc hk,expand_neg c u k hu hc hk]
  unfold balance pairSum
  constructor <;> ring

/-- The nonsingular system imposed by a rectangle, written in normalized coordinates. -/
def System (e : ℝ) (k w : ℂ) : Prop :=
  balance e k w = 0 ∧ balance e (k*conj turn) (w*turn^3) = 0 ∧
    pairSum e k w = pairSum e (k*conj turn) (w*turn^3)

lemma undo (u : ℂ) (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,normSq_eq_norm_sq,hu,one_pow,ofReal_one]

lemma system_of_table {e : ℝ} (he : Small e) (c u : ℂ) (hc : ‖c‖ ≤ 3) (hu : ‖u‖ = 1)
    (h : Level (hill e) c u) : ∃ k w : ℂ, ‖k‖ ≤ 30 ∧ ‖w‖ = 1 ∧ System e k w := by
  have hr := uncap he c u hc hu h
  have hcb := center_bound he c u hc hu hr
  have hc' : ‖c‖ ≤ 1/10 := by linarith only [he.2,hcb]
  let k := (c * conj u) / (e : ℂ)
  have e0 : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.1.ne'
  have hkn : ‖k‖ ≤ 30 := by
    unfold k
    rw [norm_div,view_norm c u hu,norm_real,Real.norm_of_nonneg he.1.le]
    exact (div_le_iff₀ he.1).mpr hcb
  have hk : c = u*(e*k) := by
    unfold k
    rw [mul_div_cancel₀ _ e0,mul_left_comm,undo u hu,mul_one]
  have hv : ‖u*turn‖ = 1 := by rw [norm_mul,hu,turn_norm,mul_one]
  have hk' : c = (u*turn)*(e*(k*conj turn)) := by
    calc
      c = u*(e*k)*(turn*conj turn) := by rw [undo turn turn_norm,mul_one,hk]
      _ = _ := by ring
  obtain ⟨h1,h2⟩ := pair_id c u k hu hc' hk
  obtain ⟨h3,h4⟩ := pair_id c (u*turn) _ hv hc' hk'
  rw [mul_pow] at h3 h4
  refine ⟨k,u^3,hkn,by rw [norm_pow,hu,one_pow],?_,?_,?_⟩
  · exact (mul_eq_zero.mp (h1.symm.trans (sub_eq_zero.mpr (hr.1.trans hr.2.1)))).resolve_left he.1.ne'
  · exact (mul_eq_zero.mp (h3.symm.trans (sub_eq_zero.mpr (hr.2.1.trans hr.2.2)))).resolve_left he.1.ne'
  · apply mul_left_cancel₀ (pow_ne_zero 2 he.1.ne')
    rw [← h2,← h4,hr.1,hr.2.2]

/-! The limiting equations have no simultaneous zero. -/

lemma turn_cube : (turn^3).re = -t ∧ (turn^3).im = t := by
  rw [pow_succ,pow_two]
  simp only [mul_re,mul_im,turn_re,turn_im]
  constructor <;> linarith only [congrArg (fun x : ℝ => x*t) t_sq]

lemma view_cube (w : ℂ) : (w*turn^3).re = -t*(w.re+w.im) ∧
    (w*turn^3).im = t*(w.re-w.im) := by
  rw [mul_re,mul_im,turn_cube.1,turn_cube.2]
  constructor <;> ring

lemma first_order {k w : ℂ} (hw : ‖w‖ = 1) (h : balance 0 k w = 0) : k.re = w.re := by
  have hp := weight_pos hw
  have hz : 4*weight w.re w.im*(k.re-w.re) = 0 := by
    unfold balance leading at h
    linarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))

def second (f g q : ℝ) :=
  weight f g * (q^2 - 4*f^2 + 6*g*q + 5*g^2) + 4*(g^2-f^2)

lemma rem_zero (k w : ℂ) (h : k.re = w.re) : rem 0 k w = second w.re w.im k.im := by
  simp only [rem,moved,h,sub_self,zero_mul,ofReal_zero,add_zero,drift,mul_re,
    mul_im,normSq_apply,show (3:ℂ) = ((3:ℝ) : ℂ) by norm_num,ofReal_re,ofReal_im]
  unfold second
  ring

lemma pairSum_zero (k w : ℂ) (h : k.re = w.re) : pairSum 0 k w = 2*second w.re w.im k.im := by
  rw [pairSum,rem_zero k w h,rem_zero (-k) (-w) (by rw [neg_re,neg_re,h]),neg_re,neg_im,neg_im]
  unfold second weight
  ring

/-- The angle π/4 rotates the product fg to (g²−f²)/2. -/
lemma rotate_terms (w : ℂ) :
    (w*turn^3).re*(w*turn^3).im = (w.im^2 - w.re^2)/2 ∧
    (w*turn^3).im^2-(w*turn^3).re^2 = -2*w.re*w.im := by
  rw [(view_cube w).1,(view_cube w).2]
  constructor
  · linarith only [congrArg (fun x : ℝ => x*(w.im^2-w.re^2)) t_sq]
  · linarith only [congrArg (fun x : ℝ => x*w.re*w.im) t_sq]

lemma second_first (f g : ℝ) : second f g (-2*f-g) =
    -8*(f*g) - 8*(f*g)^2/1000 + 4*(g^2-f^2) := by
  unfold second weight; ring

lemma second_other (f g : ℝ) : second f g (2*f-g) =
    8*(f*g) + 8*(f*g)^2/1000 + 4*(g^2-f^2) := by
  unfold second weight; ring

/-- A fixed signed second-order mismatch for *every* unit w. -/
lemma gap {w : ℂ} (hw : ‖w‖ = 1) :
    second w.re w.im (-2*w.re-w.im) -
    second (w*turn^3).re (w*turn^3).im (2*(w*turn^3).re-(w*turn^3).im) = -(2/1000) := by
  have hh : w.re^2 + w.im^2 = 1 := by
    rw [sq,sq,← normSq_apply,normSq_eq_norm_sq,hw,one_pow]
  rw [second_first,second_other,(rotate_terms w).1,(rotate_terms w).2]
  linarith only [congrArg (fun x : ℝ => x^2) hh]

theorem no_system_zero {k w : ℂ} (hw : ‖w‖ = 1) (h : System 0 k w) : False := by
  obtain ⟨h1,h2,h3⟩ := h
  have hp := first_order hw h1
  have hw' : ‖w*turn^3‖ = 1 := by rw [norm_mul,norm_pow,hw,turn_norm,one_pow,one_mul]
  have hp' := first_order hw' h2
  have hq : k.im = -2*w.re-w.im := by
    have ha := hp'
    rw [(view_turn k).1,(view_cube w).1,hp] at ha
    apply mul_left_cancel₀ t_pos.ne'
    linarith only [ha]
  have hq' : (k*conj turn).im = 2*(w*turn^3).re-(w*turn^3).im := by
    rw [(view_turn k).2,(view_cube w).1,(view_cube w).2,hp,hq]
    ring
  rw [pairSum_zero k w hp,pairSum_zero _ _ hp',hq',hq] at h3
  linarith only [h3,gap hw]

/-! Pass to parameter zero by closedness of a compact projection. -/
abbrev Space := ℝ × ℂ × ℂ

def parameters : Set Space :=
  Icc (0:ℝ) (1/1000) ×ˢ (closedBall (0:ℂ) 30 ×ˢ sphere (0:ℂ) 1)

def feasible : Set Space := {x | System x.1 x.2.1 x.2.2}

lemma continuous_rem : Continuous (fun x : Space => rem x.1 x.2.1 x.2.2) := by
  have hd : Continuous (fun x : Space => drift x.1 x.2.1 x.2.2) := by
    unfold drift; fun_prop
  have hm : Continuous (fun x : Space => moved x.1 x.2.1 x.2.2) := by
    unfold moved; fun_prop
  have hs : Continuous (fun x : Space => slope x.1 x.2.1 x.2.2) := by
    unfold slope; fun_prop
  unfold rem weight
  fun_prop

lemma continuous_sum : Continuous (fun x : Space => pairSum x.1 x.2.1 x.2.2) := by
  have hn := continuous_rem.comp (show Continuous (fun x : Space => (x.1,-x.2.1,-x.2.2)) by fun_prop)
  unfold pairSum
  exact continuous_rem.add hn

lemma continuous_balance : Continuous (fun x : Space => balance x.1 x.2.1 x.2.2) := by
  have h := continuous_rem.sub (continuous_rem.comp
    (show Continuous (fun x : Space => (x.1,-x.2.1,-x.2.2)) by fun_prop))
  exact Continuous.add (show Continuous (fun x : Space => 2*leading x.2.1 x.2.2) by
    unfold leading weight; fun_prop) (continuous_fst.mul h)

lemma feasible_closed : IsClosed feasible := by
  let rot := fun x : Space => (x.1,x.2.1*conj turn,x.2.2*turn^3)
  have hr : Continuous rot := by unfold rot; fun_prop
  exact (isClosed_eq continuous_balance (continuous_const (y := (0:ℝ)))).inter
    ((isClosed_eq (continuous_balance.comp hr) (continuous_const (y := (0:ℝ)))).inter
      (isClosed_eq continuous_sum (continuous_sum.comp hr)))

lemma feasible_compact : IsCompact (parameters ∩ feasible) :=
  (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))).inter_right
    feasible_closed

/-- In fact all sufficiently small positive parameters work. For the negation
of the catalogue statement it suffices to get one. -/
theorem counter_parameter : ∃ e : ℝ, Small e ∧
    ¬∃ c u : ℂ, ‖c‖ ≤ 3 ∧ ‖u‖ = 1 ∧ Level (hill e) c u := by
  by_contra! h
  have hsub : Ioc (0:ℝ) (1/1000) ⊆ Prod.fst '' (parameters ∩ feasible) := by
    intro e he
    have he' : Small e := he
    obtain ⟨c,u,hc,hu,hlev⟩ := h e he'
    obtain ⟨k,w,hk,hw,hs⟩ := system_of_table he' c u hc hu hlev
    refine ⟨(e,k,w),⟨?_,hs⟩,rfl⟩
    exact ⟨⟨he'.1.le,he'.2⟩,mem_closedBall.mpr (by simpa using hk),
      mem_sphere.mpr (by simpa using hw)⟩
  have hcl := closure_minimal hsub (feasible_compact.image continuous_fst).isClosed
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1/1000)] at hcl
  obtain ⟨⟨e,k,w⟩,⟨hp,hs⟩,he⟩ := hcl (show (0:ℝ) ∈ Icc (0:ℝ) (1/1000) by
    exact ⟨le_rfl,by norm_num⟩)
  change e = (0:ℝ) at he
  subst e
  have hw : ‖w‖ = 1 := by simpa using (mem_sphere.mp hp.2.2)
  exact no_system_zero hw (k := k) hs

end SadrCounterexample
end

open SadrCounterexample

theorem BR.solution : ¬ Boundless.Problems.Curated.RectangularTableConjecture.Goal := by
  intro H
  obtain ⟨e,he,hn⟩ := counter_parameter
  have hp := Real.pi_pos
  obtain ⟨c,φ,hc,h1,h2,h3⟩ := H (Metric.ball (0 : ℂ) 3) Metric.isOpen_ball
    (convex_ball _ _) Metric.isBounded_ball ⟨0,Metric.mem_ball_self (by norm_num)⟩
    (hill e) (hill_cont e) ⟨31/4,outside he⟩ (Real.pi/4) 1 (by linarith) (by linarith) (by norm_num)
  rw [closure_ball _ (by norm_num : (3:ℝ) ≠ 0),Metric.mem_closedBall,dist_zero_right] at hc
  let u := Complex.exp (Complex.I * (φ:ℂ))
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
  have hv : Complex.exp (Complex.I * ((φ + Real.pi/4 : ℝ) : ℂ)) = u * turn := by
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,mul_comm Complex.I ((Real.pi/4 : ℝ) : ℂ)]
    rfl
  apply hn
  refine ⟨c,u,hc,hu,?_⟩
  simp only [Complex.ofReal_one,one_mul,hv] at h1 h2 h3
  exact ⟨h1,h2,h3⟩
