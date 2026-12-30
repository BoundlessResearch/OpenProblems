import Boundless.Problems.Curated.CS_J_FAIR_0027

/- CS-J-FAIR-0027. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0027.Proof
open Finset
variable {X : Type} [Fintype X]
theorem valid {P : X → X → ℝ} {f : X → ℝ} (hp : ∀ x, Law (P x))
    (hf : UnitScore f) (n : ℕ) : UnitScore (V P f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x
    rw [V]
    exact ⟨sum_nonneg fun i _ => mul_nonneg ((hp x).1 i) (ih i).1,
      le_trans (sum_le_sum fun i _ => mul_le_of_le_one_right ((hp x).1 i) (ih i).2)
        (hp x).2.le⟩
theorem step {p q u v : X → ℝ} {s d : ℝ} (hp : Law p) (hq : Law q)
    (hu : UnitScore u) (hv : UnitScore v) (hs : 0 ≤ s)
    (hd : tv p q ≤ d) (he : ∀ i, u i - v i ≤ 1-s) :
    (∑ i, p i * u i) - (∑ i, q i * v i) ≤ 1-(1-d)*s := by
  have h : (∑ i, (p i * u i - q i * v i)) ≤ ∑ i, (p i - min (p i) (q i) * s) := by
    apply sum_le_sum
    intro i _
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr (min_le_left (p i) (q i))) (hu i).2
    have h₂ := mul_nonneg (sub_nonneg.mpr (min_le_right (p i) (q i))) (hv i).1
    have h₃ := mul_le_mul_of_nonneg_left (he i) (le_min (hp.1 i) (hq.1 i))
    linarith
  rw [sum_sub_distrib, sum_sub_distrib, hp.2, ← sum_mul] at h
  unfold tv at hd
  exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) hs) _)

theorem path {P Q : X → X → ℝ} {f : X → ℝ} {d : ℝ} (h : Close P Q d)
    (hd : d ≤ 1) (hf : UnitScore f) (n : ℕ) (x : X) :
    V P f n x - V Q f n x ≤ radius n d := by
  induction n generalizing x with
  | zero => simp [V, radius]
  | succ n ih =>
    rw [V, V, radius, pow_succ']
    exact step (h x).1 (h x).2.1 (valid (fun y => (h y).1) hf n)
      (valid (fun y => (h y).2.1) hf n) (pow_nonneg (sub_nonneg.mpr hd) n)
      (h x).2.2 ih

theorem symm {P Q : X → X → ℝ} {d : ℝ} (h : Close P Q d) : Close Q P d := by
  intro x
  exact ⟨(h x).2.1, (h x).1, by simpa only [tv, min_comm] using (h x).2.2⟩

theorem shift {P Q R S : X → X → ℝ} {f g : X → ℝ} {d e : ℝ}
    (h : Close P Q d) (k : Close R S e) (hd : d ≤ 1) (he : e ≤ 1)
    (hf : UnitScore f) (hg : UnitScore g) (n : ℕ) (x y : X) :
    abs (|V Q f n x - V S g n y| - |V P f n x - V R g n y|) ≤
      min 1 (radius n d + radius n e) := by
  apply le_min
  · have hp := valid (fun z => (h z).1) hf n x
    have hq := valid (fun z => (h z).2.1) hf n x
    have hr := valid (fun z => (k z).1) hg n y
    have hs := valid (fun z => (k z).2.1) hg n y
    have b : ∀ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 → |a-b| ≤ 1 :=
      fun a b ha hb => abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    exact abs_le.mpr ⟨by linarith [b _ _ hp hr, abs_nonneg (V Q f n x - V S g n y)],
      by linarith [b _ _ hq hs, abs_nonneg (V P f n x - V R g n y)]⟩
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [path h hd hf n x, path (symm k) he hg n y]
    · linarith [path (symm h) hd hf n x, path k he hg n y]

def chain (d : ℝ) (b : Bool) (i j : Option Bool) : ℝ :=
  match i with
  | none => if j = none then 1-d else if j = some b then d else 0
  | some a => if j = some a then 1 else 0

theorem jump {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    Close (chain d b) (chain d (!b)) d := by
  have hd₀ := hd.1
  have hd₁ := sub_nonneg.mpr hd.2
  intro x
  cases x with
  | none =>
    cases b <;>
      simp [Law, chain, tv, Fintype.sum_option, hd₀, hd₁,
        Option.forall]
  | some a =>
    cases a <;>
      simp [Law, chain, tv, hd₀,
        Option.forall]

theorem exactValue (d : ℝ) (b : Bool) (f : Option Bool → ℝ) (n : ℕ) :
    V (chain d b) f n none = (1-radius n d)*f none + radius n d*f (some b) := by
  have sink (a : Bool) (m : ℕ) : V (chain d b) f m (some a) = f (some a) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [V]
      cases a <;> simp [chain, ih]
  induction n with
  | zero => simp [V, radius]
  | succ n ih =>
    rw [V]
    cases b <;> simp [Fintype.sum_option, sink, ih, chain, radius, pow_succ] <;> ring

theorem fraction {s z : ℝ} (hz : 0 ≤ z) (h : z ≤ s) :
    ∃ c ∈ Set.Icc (0:ℝ) 1, s*c = z := by
  rcases (hz.trans h).eq_or_lt with he|he
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  · exact ⟨z/s, ⟨div_nonneg hz he.le, (div_le_one he).mpr h⟩, mul_div_cancel₀ z he.ne'⟩

theorem unitRad {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    radius n d ∈ Set.Icc (0:ℝ) 1 := by
  have hb := sub_nonneg.mpr hd.2
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hb (sub_le_self _ hd.1)), sub_le_self _ (pow_nonneg hb n)⟩

def pay (c u : ℝ) : Option Bool → ℝ
  | none => c
  | some false => 0
  | some true => u

theorem sharp {d e : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ∃ (P Q R S : Option Bool → Option Bool → ℝ) (f g : Option Bool → ℝ),
      Close P Q d ∧ Close R S e ∧ UnitScore f ∧ UnitScore g ∧
      V P f n none = V R g n none ∧
      |V Q f n none - V S g n none| = min 1 (radius n d + radius n e) := by
  let a := radius n d
  let b := radius n e
  have ha : a ∈ Set.Icc (0:ℝ) 1 := unitRad hd n
  have hb : b ∈ Set.Icc (0:ℝ) 1 := unitRad he n
  have hz := le_min (sub_nonneg.mpr ha.2) hb.1
  obtain ⟨x,hx,h₁⟩ := fraction hz (min_le_left _ _)
  obtain ⟨y,hy,h₂⟩ := fraction hz (min_le_right _ _)
  refine ⟨chain d false, chain d true, chain e true, chain e false, pay x 1, pay 0 y,
    jump hd false, jump he true, ?_, ?_, ?_, ?_⟩
  · simp [UnitScore, Option.forall, pay, hx.1, hx.2]
  · simp [UnitScore, Option.forall, pay, hy.1, hy.2]
  · rw [exactValue, exactValue]
    simp only [pay, mul_zero, add_zero, zero_add]
    exact h₁.trans h₂.symm
  · rw [exactValue, exactValue]
    simp only [pay, mul_zero, mul_one, add_zero, sub_zero]
    change |(1-a)*x + a| = min 1 (a+b)
    rw [h₁, abs_of_nonneg (add_nonneg hz ha.1)]
    rcases le_total (1-a) b with h|h
    · rw [min_eq_left h, min_eq_left (by linarith : 1 ≤ a+b)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith : a+b ≤ 1)]
      ring

omit [Fintype X] in
theorem bounded {A : Set (X → ℝ)} (ha : Task X A) : ∀ f ∈ A, UnitScore f := by
  cases ha with
  | reg r =>
    rintro _ ⟨t,rfl⟩ x
    simp only; split <;> simp
  | rank π i v hv =>
    rintro _ rfl x
    exact hv _
  | cluster c =>
    rintro _ ⟨s,rfl⟩ x
    simp only; split <;> simp
  | reduce z C D hl hb =>
    rintro _ rfl x
    exact ⟨sum_nonneg fun i _ => sq_nonneg _, hb x⟩

theorem compactBound {A : Set (X → ℝ)} {p r : X → ℝ} (ha : Task X A)
    (hp : Law p) (hr : Law r) : BddAbove (scores A p r) := by
  refine ⟨1, ?_⟩
  rintro _ (rfl | ⟨f,hf,rfl⟩)
  · exact zero_le_one
  · have h (s : X → ℝ) (hs : Law s) : (∑ i, s i * f i) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sum_nonneg fun i _ => mul_nonneg (hs.1 i) (bounded ha f hf i).1,
       (sum_le_sum fun i _ => mul_le_of_le_one_right (hs.1 i) (bounded ha f hf i).2).trans hs.2.le⟩
    exact abs_le.mpr ⟨by linarith [(h p hp).1,(h r hr).2], by linarith [(h p hp).2,(h r hr).1]⟩

theorem oneWay {A : Set (X → ℝ)} {p q r s : X → ℝ} (ha : Task X A)
    (hp : Law p) (hq : Law q) (hr : Law r) (hs : Law s)
    {d e : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1)
    (h : tv p q ≤ d) (k : tv r s ≤ e) :
    gap A q s ≤ gap A p r + min 1 (d+e) := by
  have H := compactBound ha hp hr
  apply csSup_le (show (scores A q s).Nonempty from ⟨0, Set.mem_insert _ _⟩)
  rintro _ (rfl | ⟨f,hf,rfl⟩)
  · exact add_nonneg (le_csSup H (Set.mem_insert _ _)) (le_min zero_le_one (add_nonneg hd.1 he.1))
  · obtain ⟨x⟩ : Nonempty X := by
      by_contra! h'
      have heq := hp.2
      simp at heq
    have hv := bounded ha f hf
    have u := shift (P:=fun _ => p) (Q:=fun _ => q) (R:=fun _ => r) (S:=fun _ => s)
      (fun _ => ⟨hp,hq,h⟩) (fun _ => ⟨hr,hs,k⟩) hd.2 he.2 hv hv 1 x x
    simp only [V, radius, pow_one, sub_sub_cancel] at u
    have l : |(∑ i, p i * f i) - (∑ i, r i * f i)| ≤ gap A p r :=
      le_csSup H (Or.inr ⟨f,hf,rfl⟩)
    linarith [(abs_le.mp u).2]

theorem static {A : Set (X → ℝ)} {p q r s : X → ℝ} (ha : Task X A)
    (hp : Law p) (hq : Law q) (hr : Law r) (hs : Law s)
    {d e : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1)
    (h : tv p q ≤ d) (k : tv r s ≤ e) :
    |gap A q s - gap A p r| ≤ min 1 (d+e) := by
  have u := oneWay ha hp hq hr hs hd he h k
  have v := oneWay ha hq hp hs hr hd he (by simpa only [tv,min_comm] using h)
    (by simpa only [tv,min_comm] using k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def coin (a : ℝ) (x : Bool) := if x then a else 1-a
def bit (x : Bool) : ℝ := if x then 1 else 0

theorem coinLaw {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : Law (coin a) := by
  simp [Law, coin, h.1, h.2]

theorem coinTv {a b : ℝ} (h : a ≤ b) : tv (coin a) (coin b) = b-a := by
  simp [tv, coin, min_eq_left h, min_eq_right (sub_le_sub_left h 1)]
  ring

theorem attain {A : Set (Bool → ℝ)} (ha : Task Bool A) (ht : bit ∈ A)
    {d e : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1) :
    ∃ p q s : Bool → ℝ, Law p ∧ Law q ∧ Law s ∧ tv p q ≤ d ∧ tv p s ≤ e ∧
      gap A p p = 0 ∧ gap A q s = min 1 (d+e) := by
  let b := min e (1-d)
  have hb : b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min he.1 (sub_nonneg.mpr hd.2), (min_le_left _ _).trans he.2⟩
  have hc : b+d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨add_nonneg hb.1 hd.1, by linarith [show b ≤ 1-d from min_le_right _ _]⟩
  have hp := coinLaw hb
  have hq := coinLaw hc
  have hs := coinLaw (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have h : tv (coin b) (coin (b+d)) ≤ d := by
    rw [coinTv (by linarith [hd.1] : b ≤ b+d)]
    linarith
  have k : tv (coin b) (coin 0) ≤ e := by
    have ht' : tv (coin b) (coin 0) = tv (coin 0) (coin b) := by simp only [tv,min_comm]
    rw [ht',coinTv hb.1, sub_zero]
    exact min_le_left _ _
  have hz : gap A (coin b) (coin b) = 0 := by
    apply le_antisymm _ (le_csSup (compactBound ha hp hp) (Set.mem_insert _ _))
    apply csSup_le (show (scores A (coin b) (coin b)).Nonempty from ⟨0, Set.mem_insert _ _⟩)
    rintro _ (rfl | ⟨f,hf,rfl⟩) <;> simp
  refine ⟨_,_,_,hp,hq,hs,h,k,hz,le_antisymm ?_ ?_⟩
  · simpa [hz] using oneWay ha hp hq hp hs hd he h k
  · have hl : |(∑ i, coin (b+d) i * bit i) - (∑ i, coin 0 i * bit i)| ≤
        gap A (coin (b+d)) (coin 0) := le_csSup (compactBound ha hq hs) (Or.inr ⟨bit,ht,rfl⟩)
    simp [coin, bit, abs_of_nonneg hc.1] at hl
    apply le_trans _ hl
    unfold b
    rcases le_total e (1-d) with h₁|h₁
    · rw [min_eq_left h₁,add_comm e d]
      exact min_le_right _ _
    · rw [min_eq_right h₁,sub_add_cancel]
      exact min_le_left _ _

theorem allAttain {d e : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1) :
    AllTight d e := by
  have t {A : Set (Bool → ℝ)} (ha : Task Bool A) (ht : bit ∈ A) : Tight A d e :=
    ⟨ha, attain ha ht hd he⟩
  refine ⟨⟨bit,t (.reg bit) ?_⟩,?_,?_,?_⟩
  · refine ⟨0,?_⟩
    funext x
    cases x <;> simp [bit]
  · let π : Bool → Equiv.Perm (Fin 2) := fun b => if b then 1 else Equiv.swap 0 1
    let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    have hv : UnitScore v := by
      intro i
      unfold v
      split <;> simp
    refine ⟨π,fun _ => 0,v,hv,t (.rank _ _ _ hv) ?_⟩
    apply Set.mem_singleton_iff.mpr
    funext x
    cases x <;> simp [bit, π, v]
  · refine ⟨fun b => if b then 1 else 0, t (.cluster _) ⟨{1},?_⟩⟩
    funext x
    cases x <;> simp [bit]
  · let z : Bool → Fin 2 → ℝ := fun b i => if i = 0 then 0 else bit b
    let C : (Fin 2 → ℝ) → Fin 1 → ℝ := fun w _ => w 0
    let D : (Fin 1 → ℝ) → Fin 2 → ℝ := fun w i => if i = 0 then w 0 else 0
    have hr : bit = residual z C D := by
      funext x
      cases x <;> simp [residual,z,C,D,Fin.sum_univ_two,bit]
    have hb : ∀ x, residual z C D x ≤ 1 := by
      rw [← hr]
      intro x
      cases x <;> simp [bit]
    exact ⟨z,C,D,hb,t (.reduce z C D (by decide) hb) (Set.mem_singleton_iff.mpr hr)⟩

end Boundless.Curated.CS_J_FAIR_0027.Proof

open Boundless.Curated.CS_J_FAIR_0027.Proof in
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0027.OpenProblem := by
  refine ⟨?_, ?_, fun _ _ hd he => ⟨allAttain hd he, sharp hd he⟩⟩
  · intro X _ A p q r s d e ha hp hq hr hs hd he h k
    exact static ha hp hq hr hs hd he h k
  · intro X _ P Q R S f g d e h k hd he hf hg
    exact shift h k hd.2 he.2 hf hg

#print axioms BR.solution
