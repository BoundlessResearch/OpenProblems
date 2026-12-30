import Boundless.Problems.Curated.CS_J_FAIR_0012
/- CS-J-FAIR-0012. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0012
open Finset
variable {X G : Type} [Fintype X]

def slope (n : ℕ) (t : ℝ) := (walk n (t+1)-walk n (t-1))/2

theorem recSlope (n : ℕ) (x : ℝ) :
    slope (n+1) x = (slope n (x+1) + slope n (x-1))/2 := by
  simp only [slope,walk,add_sub_cancel_right,sub_add_cancel]; ring

theorem monoSlope (n : ℕ) : Monotone (slope n) := by
  induction n with
  | zero =>
    intro x y h
    simp only [slope,walk]
    rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
    simp only [max_def]; split_ifs <;> linarith
  | succ n ih =>
    intro x y h
    rw [recSlope,recSlope]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih (by linarith : x+1 ≤ y+1)) (ih (by linarith : x-1 ≤ y-1))) (by norm_num)

theorem oddSlope (n : ℕ) (x : ℝ) : slope n (-x) = -slope n x := by
  induction n generalizing x with
  | zero =>
    simp only [slope,walk,show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring,abs_neg]
    ring
  | succ n ih =>
    rw [recSlope,recSlope,show -x+1 = -(x-1) by ring,show -x-1 = -(x+1) by ring,ih,ih]
    ring

theorem top (n : ℕ) (x : ℝ) : slope n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    simp only [slope,walk]
    have a : |x+1| ≤ |x-1|+2 := by
      rw [show x+1 = x-1+2 by ring]
      exact (abs_add_le _ _).trans (by norm_num)
    linarith
  | succ n ih =>
    rw [recSlope]
    linarith [ih (x+1),ih (x-1)]

theorem step (n : ℕ) (x z : ℝ) (h : |z| ≤ 1) :
    walk n (x+z) ≤ walk (n+1) x + slope n x*z := by
  induction n generalizing x with
  | zero =>
    simp only [walk,slope]
    have h1 : 0 ≤ 1+z := by linarith [(abs_le.mp h).1]
    have h2 : 0 ≤ 1-z := by linarith [(abs_le.mp h).2]
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (x+1)) h1,
        mul_le_mul_of_nonneg_left (neg_le_abs (x-1)) h2]
    · linarith only [mul_le_mul_of_nonneg_left (le_abs_self (x+1)) h1,
        mul_le_mul_of_nonneg_left (le_abs_self (x-1)) h2]
  | succ n ih =>
    rw [walk,walk.eq_2 x (n+1),recSlope,show x+z+1 = x+1+z by ring,
      show x+z-1 = x-1+z by ring]
    linarith only [ih (x+1),ih (x-1)]

variable {w : X → ℝ} {A : G → X → ℝ} {cap : ℕ → ℝ}

theorem meanConst (hw : law w) (c : ℝ) : avg w (fun _ => c) = c := by
  rw [avg,← sum_mul,hw.2,one_mul]

theorem compare (hw : law w) {f g : X → ℝ} (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 i)

theorem boundAvg (hw : law w) {q : X → ℝ} {d : ℝ} (h : ∀ i, |q i| ≤ d) :
    |avg w q| ≤ d := by
  apply abs_le.mpr
  exact ⟨(meanConst hw (-d)).ge.trans (compare hw fun i => (abs_le.mp (h i)).1),
    (compare hw (g:=fun _ => d) fun i => (abs_le.mp (h i)).2).trans_eq (meanConst hw d)⟩

def potential (w x : X → ℝ) (n : ℕ) := avg w (fun i => walk n (x i))

theorem horizon (cap : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    walk n t - cap n ≤ level cap n t := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [level]; exact le_max_left _ _

theorem upper (hw : law w) (ha : ∀ a, law (A a)) (hc : Antitone cap)
    (n : ℕ) (t s b : ℝ) (x : X → ℝ) (ht : 0 ≤ t) (hx : ∀ i, |x i| ≤ t)
    (hs : s ≤ cap n) (h0 : potential w x n ≤ b)
    (h1 : potential w x n + s + level cap n t ≤ b + walk n t) :
    play w A cap n x s b := by
  induction n generalizing t s b x with
  | zero =>
    refine ⟨hs,fun r hr => le_trans ?_ h0⟩
    apply compare hw
    intro i
    rw [walk]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hr i))
  | succ n ih =>
    let D := slope n t
    have dp : 0 ≤ D := by
      have h := monoSlope n (show -t ≤ t by linarith)
      rw [oddSlope] at h
      unfold D; linarith
    have hD : walk n (t+1) = walk (n+1) t + D := by unfold D slope; rw [walk.eq_2]; ring
    have mx := hs.trans (hc (Nat.le_succ n))
    let d := min D (cap n-s)
    have dl : 0 ≤ d := le_min dp (sub_nonneg.mpr mx)
    have du : d ≤ D := min_le_left _ _
    have ds : s+d ≤ cap n := by linarith [show d ≤ cap n-s from min_le_right _ _]
    let q := fun i => max (-d) (min d (slope n (x i)))
    have hq (i) : |q i| ≤ d := abs_le.mpr ⟨le_max_left _ _,
      max_le (by linarith) (min_le_left _ _)⟩
    have err (i) : |slope n (x i)-q i| ≤ D-d := by
      have u : slope n (x i) ≤ D := monoSlope n (abs_le.mp (hx i)).2
      have l := monoSlope n (abs_le.mp (hx i)).1
      rw [oddSlope] at l
      change -D ≤ _ at l
      simp only [q,max_def,min_def]
      split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
    refine ⟨hs,q,d,⟨fun i => (hq i).trans (du.trans (top n t)),dl,?_⟩,?_⟩
    · intro i j
      linarith [(abs_le.mp (boundAvg (ha i) hq)).2,(abs_le.mp (boundAvg (ha j) hq)).1]
    intro z hz
    let y := fun i => x i + z i
    have point (i : X) : walk n (y i) ≤ walk (n+1) (x i) + q i*z i + (D-d) := by
      have e := (le_abs_self ((slope n (x i)-q i)*z i)).trans (by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hz i)).trans (err i) :
          |(slope n (x i)-q i)*z i| ≤ D-d)
      unfold y
      linarith only [e,step n (x i) (z i) (hz i)]
    have p : potential w y n ≤ potential w x (n+1) + pay w q z + (D-d) := by
      refine (compare hw point).trans_eq ?_
      unfold potential pay avg
      simp only [mul_add,sum_add_distrib,← sum_mul,hw.2,one_mul]
    have he := (le_max_right (walk (n+1) t-cap (n+1)) (level cap n (t+1)))
    rw [level] at h1
    change potential w y n ≤ _ at p
    apply ih (t+1) _ _ y (by linarith) (fun i => (abs_add_le _ _).trans (add_le_add (hx i) (hz i))) ds
    · have u := horizon cap n (t+1)
      rcases le_total D (cap n-s) with e|e
      · have a : d = D := min_eq_left e
        linarith
      have a : d = cap n-s := min_eq_right e
      linarith
    linarith

def ray (v : X → ℝ) (t : ℝ) := fun i => t*v i

theorem lower (hw : law w) (v : X → ℝ) (hv : ∀ i, |v i| = 1)
    (a c : G) (e : ∀ i, A a i - A c i = 2*w i*v i)
    (n : ℕ) (t s b : ℝ) (h : play w A cap n (ray v t) s b) :
    walk n t ≤ b ∧ level cap n t ≤ b-s := by
  induction n generalizing t s b with
  | zero =>
    have eq (u : ℝ) : pay w (ray v u) (ray v t) = u*t := by
      rw [pay,← meanConst hw (u*t)]
      unfold avg
      apply sum_congr rfl
      intro i _
      have z : v i ^ 2 = 1 := by rw [← sq_abs,hv]; norm_num
      change w i * (u*v i*(t*v i)) = w i*(u*t)
      rw [show u*v i*(t*v i) = u*t*v i^2 by ring,z,mul_one]
    have p := h.2 (ray v 1) (fun i => by simp [ray,hv])
    have m := h.2 (ray v (-1)) (fun i => by simp [ray,hv])
    rw [eq] at p m
    have r : |t| ≤ b := abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [level,walk]
    exact ⟨r,by linarith [h.1]⟩
  | succ n ih =>
    obtain ⟨hs,q,d,hq,hz⟩ := h
    have p := hz v (fun i => (hv i).le)
    have m := hz (fun i => -v i) (fun i => by simp [hv])
    rw [show (fun i => ray v t i + v i) = ray v (t+1) by funext i; simp [ray,add_mul]] at p
    rw [show (fun i => ray v t i + -v i) = ray v (t-1) by funext i; simp [ray,sub_eq_add_neg,add_mul],
        show pay w q (fun i => -v i) = -pay w q v by simp [pay,avg]] at m
    have u := ih _ _ _ p
    have l := ih _ _ _ m
    have r : walk (n+1) t ≤ b := by rw [walk]; linarith [u.1,l.1]
    have eq : avg (A a) q - avg (A c) q = 2*pay w q v := by
      unfold pay avg
      rw [← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun i _ => by rw [← sub_mul,e]; ring
    rw [level]
    exact ⟨r,max_le (by linarith) (by linarith [hq.2.2 a c,u.2])⟩

theorem exactFront (hw : law w) (ha : ∀ a, law (A a)) (hb : balanced w A)
    (hc : Antitone cap) (n : ℕ) (hz : cap n = 0) (R : ℝ) :
    play w A cap n 0 0 (2*R) ↔ level cap n 0 ≤ 2*R := by
  constructor
  · intro h
    obtain ⟨a,c,v,hv,e⟩ := hb
    rw [show (0 : X → ℝ) = ray v 0 by funext i; simp [ray]] at h
    simpa using (lower hw v hv a c e n 0 0 _ h).2
  intro h
  have a : potential w 0 n = walk n 0 := meanConst hw (walk n 0)
  exact upper hw ha hc n 0 0 _ 0 le_rfl (fun i => by simp) hz.ge
    (by linarith [horizon cap n 0]) (by linarith)

theorem increasing (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    walk (n+1) x ≤ walk n (x+1) := by
  have h := monoSlope n (show -x ≤ x by linarith)
  rw [oddSlope] at h
  unfold slope at h
  rw [walk]; linarith

theorem fixed (n : ℕ) (t g : ℝ) (ht : 0 ≤ t) (hc : ∀ i ≤ n, cap i = g) :
    level cap n t = t+n-g := by
  induction n generalizing t with
  | zero => simp [level,walk,hc 0 le_rfl,abs_of_nonneg ht]
  | succ n ih =>
    have u := ih (t+1) (by linarith) (fun i hi => hc i (Nat.le_succ_of_le hi))
    have k := horizon cap n (t+1)
    rw [level,hc _ le_rfl,u,Nat.cast_succ]
    rw [hc n (Nat.le_succ n),u] at k
    rw [max_eq_right (by linarith [increasing n t ht])]
    ring

theorem totalFront (hw : law w) (ha : ∀ a, law (A a)) (hb : balanced w A)
    (n : ℕ) (g R : ℝ) (hg : 0 ≤ g) :
    play w A (totalCap n g) n 0 0 (2*R) ↔ max (walk n 0) ((n:ℝ)-g) ≤ 2*R := by
  have c : Antitone (totalCap n g) := by
    intro i j hij
    unfold totalCap
    split_ifs <;> first | exact le_rfl | exact hg | omega
  rw [exactFront hw ha hb c n (by simp [totalCap])]
  cases n with
  | zero => simp [totalCap,level,walk,hg]
  | succ n =>
    have k := fixed (cap:=totalCap (n+1) g) n 1 g (by norm_num)
      (fun i hi => by simp [totalCap,Nat.lt_succ_of_le hi])
    rw [level,zero_add,k,show totalCap (n+1) g (n+1) = 0 by simp [totalCap],
      sub_zero,Nat.cast_succ,add_comm (1:ℝ)]

theorem tailSlope (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    walk n (x+1) + n*slope n x ≤ x+1+n := by
  induction n generalizing x with
  | zero => simp [walk,abs_of_pos (by linarith : 0 < x+1)]
  | succ n ih =>
    have k : slope (n+1) x ≤ slope n (x+1) := by
      rw [recSlope]
      linarith [monoSlope n (by linarith : x-1 ≤ x+1)]
    have d : walk (n+1) (x+1) + slope n (x+1) = walk n (x+1+1) := by
      rw [walk]; unfold slope; ring
    rw [Nat.cast_succ]
    linarith only [d,mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ (n:ℝ)+1 by positivity),
      ih (x+1) (by linarith)]

theorem linearLevel (N n : ℕ) (t g : ℝ) (ht : 0 ≤ t) :
    level (linearCap N g) n t =
      max (walk n t-linearCap N g n) (t+n-(N:ℝ)*g) := by
  induction n generalizing t with
  | zero => simp [level,walk,linearCap,abs_of_nonneg ht]
  | succ n ih =>
    rw [level,ih (t+1) (by linarith),Nat.cast_succ,show t+1+(n:ℝ) = t+(n+1:ℝ) by ring]
    have k : walk n (t+1)-linearCap N g n ≤
        max (walk (n+1) t-linearCap N g (n+1)) (t+(n+1:ℝ)-(N:ℝ)*g) := by
      unfold linearCap
      rw [Nat.cast_succ]
      rcases le_total (slope n t) g with h|h
      · apply le_trans _ (le_max_left _ _)
        unfold slope at h
        rw [walk.eq_2 t n]; linarith
      apply le_trans _ (le_max_right _ _)
      linarith only [tailSlope n t ht,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]
    exact le_antisymm (max_le (le_max_left _ _) (max_le k (le_max_right _ _)))
      (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))

theorem linearFront (hw : law w) (ha : ∀ a, law (A a)) (hb : balanced w A)
    (n : ℕ) (g R : ℝ) (hg : 0 ≤ g) :
    play w A (linearCap n g) n 0 0 (2*R) ↔ max (walk n 0) ((n:ℝ)-n*g) ≤ 2*R := by
  have c : Antitone (linearCap n g) := by
    intro i j h
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (Nat.cast_le.mpr h) _) hg
  rw [exactFront hw ha hb c n (by simp [linearCap]),linearLevel n n 0 g le_rfl]
  simp [linearCap]

theorem timing (hw : law w) (ha : ∀ a, law (A a)) (hb : balanced w A) (R : ℝ) :
    (play w A (totalCap 4 (5/2)) 4 0 0 (2*R) ↔ 3/4 ≤ R) ∧
    (play w A delay 4 0 0 (2*R) ↔ 1 ≤ R) := by
  have c : Antitone delay := by
    intro i j hij
    unfold delay
    split_ifs <;> norm_num; omega
  rw [totalFront hw ha hb 4 _ _ (by norm_num),exactFront hw ha hb c 4 (by norm_num [delay])]
  norm_num [level,walk,delay,abs_eq_max_neg,max_def]
  constructor <;> intro h <;> linarith
end Boundless.Curated.CS_J_FAIR_0012

open Boundless.Curated.CS_J_FAIR_0012 in
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0012.OpenProblem := by
  intro X G inst w A hw ha hb
  exact ⟨fun n _ R hc hz => exactFront hw ha hb hc n hz R,
    totalFront hw ha hb,linearFront hw ha hb,timing hw ha hb⟩

#print axioms BR.solution
