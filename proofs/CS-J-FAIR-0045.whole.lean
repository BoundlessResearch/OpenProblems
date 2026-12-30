import Boundless.Problems.Curated.CS_J_FAIR_0045

/- CS-J-FAIR-0045. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0045.Proof
open Finset
variable {G Ω : Type} [Fintype G] [Fintype Ω] {w : G → ℝ} {μ : Ω → ℝ} {d : ℝ}

theorem splitFair [Nonempty G] (d : ℝ) (hd : d ∈ Set.Icc (0:ℝ) 1) (q : G → ℝ) :
    Fair d q ↔ ∃ c : ℝ, c ∈ Set.Icc (0:ℝ) 1 ∧
      ∃ r : G → ℝ, (∀ i, r i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ i, q i = (1-d)*c + d*r i := by
  have hd0 := hd.1
  have hd1 := hd.2
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
    let m := min (q k) (1-d)
    have hm : 0 ≤ m := le_min (b k).1 (by linarith)
    have hu : m ≤ 1-d := min_le_right _ _
    have hl (i : G) : m ≤ q i := (min_le_left _ _).trans (hk i (Finset.mem_univ i))
    have hr (i : G) : q i - m ≤ d := by
      have e : q i - d ≤ m := le_min (by linarith [h i k]) (by linarith [(b i).2])
      linarith
    have norm (x y : ℝ) (a : 0 ≤ x) (u : x ≤ y) :
        x / y ∈ Set.Icc (0:ℝ) 1 ∧ y * (x / y) = x := by
      rcases (a.trans u).eq_or_lt with z | z
      · have x0 : x = 0 := by linarith
        simp [x0]
      · exact ⟨⟨div_nonneg a z.le, (div_le_iff₀ z).mpr (by linarith)⟩, by field_simp⟩
    refine ⟨m/(1-d), (norm _ _ hm hu).1, fun i => (q i - m)/d,
      fun i => (norm _ _ (sub_nonneg.mpr (hl i)) (hr i)).1, fun i => ?_⟩
    rw [(norm _ _ hm hu).2, (norm _ _ (sub_nonneg.mpr (hl i)) (hr i)).2]
    ring
  · rintro ⟨c,hc,r,b,h⟩
    have hc0 := mul_nonneg (sub_nonneg.mpr hd1) hc.1
    have hc1 := mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.mpr hd1)
    have lo (i : G) := mul_nonneg hd0 (b i).1
    have hi (i : G) := mul_le_mul_of_nonneg_left (b i).2 hd0
    constructor
    · intro i
      constructor <;> linarith [h i, lo i, hi i]
    · intro i k
      linarith [h i, h k, hi i, lo k]


theorem ac (h : law w) (a : ℝ) : avg w (fun _ => a) = a := by
  rw [avg, ← sum_mul, h.2, one_mul]

theorem am (h : law w) {f g : G → ℝ} (e : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (h.1 i)

theorem aa (w f g : G → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem ascale (w : G → ℝ) (c : ℝ) (f : G → ℝ) :
    avg w (fun i => c * f i) = c * avg w f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem asig (h : law w) (y : G → ℝ) :
    avg w (signal y) = 2 * avg w y - 1 := by
  simp only [signal, avg, mul_sub, mul_one, sum_sub_distrib, h.2, mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem ab (h : law w) {y : G → ℝ} (hy : block y) : unitRate (avg w y) := by
  constructor
  · exact (ac h 0).symm.le.trans (am h fun i => (hy i).1)
  · exact (am h fun i => (hy i).2).trans (ac h 1).le

theorem mix {a b d : ℝ} (hd : unitRate d) (ha : unitRate a) (hb : unitRate b) :
    unitRate (d*a + (1-d)*b) := by
  constructor
  · exact add_nonneg (mul_nonneg hd.1 ha.1) (mul_nonneg (sub_nonneg.mpr hd.2) hb.1)
  · linarith [mul_le_mul_of_nonneg_left ha.2 hd.1,
      mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr hd.2)]

theorem mixBound {a b z : ℝ} (hd : unitRate d) (ha : a ≤ z) (hb : b ≤ z) :
    (1-d)*a + d*b ≤ z := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hd.2),
    mul_le_mul_of_nonneg_left hb hd.1]

omit [Fintype G] in
theorem constantFair (hd : unitRate d) (a : ℝ) (ha : unitRate a) :
    Fair (G := G) d (fun _ => a) :=
  ⟨fun _ => ha, fun _ _ => by simpa using hd.1⟩

theorem payMix (w : G → ℝ) (d c : ℝ) (r x : G → ℝ) :
    pay w (fun i => (1-d)*c + d*r i) x =
    (1-d)*(c * avg w x) + d*pay w r x := by
  simp only [pay, avg, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem payConst (w r : G → ℝ) (x : ℝ) :
    pay w r (fun _ => x) = avg w r * x := by
  simp only [pay, avg, sum_mul, mul_assoc]

end Boundless.Curated.CS_J_FAIR_0045.Proof

namespace Boundless.Curated.CS_J_FAIR_0045.Proof
open Finset
variable {G Ω : Type} [Fintype G] [Fintype Ω] {w : G → ℝ} {μ : Ω → ℝ} {d : ℝ}

def hedge (n : ℕ) (x : ℝ) := (walk n (x+1) - walk n (x-1))/2

theorem lips (n : ℕ) (x : ℝ) : unitRate (hedge n x) := by
  induction n generalizing x with
  | zero =>
    unfold unitRate hedge
    simp only [walk, Set.mem_Icc]
    constructor
    · exact div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) (by norm_num)
    · have h : max (x+1) 0 ≤ max (x-1) 0 + 2 :=
        max_le (by linarith [le_max_left (x-1) 0]) (by linarith [le_max_right (x-1) 0])
      linarith
  | succ n ih =>
    have h := ih (x+1)
    have k := ih (x-1)
    simp only [unitRate, Set.mem_Icc, hedge, walk] at h k ⊢
    simp only [add_sub_cancel_right,sub_add_cancel] at *
    constructor <;> linarith

theorem step (n : ℕ) (x p : ℝ) (h : unitRate p) :
    walk n (x + (2*p-1)) ≤ walk (n+1) x + hedge n x * (2*p-1) := by
  induction n generalizing x with
  | zero =>
    simp only [walk, hedge]
    have e : ∀ a b : ℝ, a ≤ max (x+1) 0 → b ≤ max (x-1) 0 →
        p*a + (1-p)*b ≤ p*max (x+1) 0 + (1-p)*max (x-1) 0 :=
      fun a b ha hb => add_le_add (mul_le_mul_of_nonneg_left ha h.1)
        (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h.2))
    apply max_le
    · linarith only [e _ _ (le_max_left _ _) (le_max_left _ _)]
    · linarith only [e _ _ (le_max_right _ _) (le_max_right _ _)]
  | succ n ih =>
    have a := ih (x+1)
    have b := ih (x-1)
    simp only [hedge,walk] at a b ⊢
    rw [show x+(2*p-1)+1 = x+1+(2*p-1) by ring,
        show x+(2*p-1)-1 = x-1+(2*p-1) by ring]
    simp only [add_sub_cancel_right,sub_add_cancel] at *
    linarith only [a,b]

def pot (w : G → ℝ) (d : ℝ) (n : ℕ) (x : G → ℝ) :=
  (1-d) * walk n (avg w x) + d * avg w (fun i => walk n (x i))

theorem maxPay {a : ℝ} (ha : unitRate a) (x : ℝ) : a*x ≤ max x 0 := by
  rcases le_total x 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.1 h).trans (le_max_right _ _)
  · apply le_trans _ (le_max_left _ _)
    simpa using mul_le_mul_of_nonneg_right ha.2 h

theorem onlineUp [Nonempty G] (hw : law w) (hd : unitRate d)
    (n : ℕ) (x : G → ℝ) (b : ℝ) (hb : pot w d n x ≤ b) :
    secure w d n x b := by
  induction n generalizing x b with
  | zero =>
    rw [secure]
    intro q hq
    obtain ⟨c,hc,r,hr,e⟩ := (splitFair d hd q).mp hq
    rw [funext e,payMix]
    refine le_trans ?_ hb
    simp only [pot,walk]
    exact add_le_add (mul_le_mul_of_nonneg_left (maxPay hc _) (sub_nonneg.mpr hd.2))
      (mul_le_mul_of_nonneg_left (am hw fun i => maxPay (hr i) (x i)) hd.1)
  | succ n ih =>
    rw [secure]
    refine ⟨fun i => (1-d)*hedge n (avg w x) + d*hedge n (x i),
      (splitFair d hd _).mpr ⟨_,lips n _,_,fun i => lips n (x i),fun _ => rfl⟩,?_⟩
    intro y hy
    apply ih
    rw [payMix]
    unfold pot at hb ⊢
    rw [aa w x (signal y), asig hw y]
    have h := step n (avg w x) _ (ab hw hy)
    have k : avg w (fun i => walk n (x i + signal y i)) ≤
        avg w (fun i => walk (n+1) (x i)) + pay w (fun i => hedge n (x i)) (signal y) := by
      unfold pay
      rw [← aa]
      exact am hw (fun i => step n (x i) (y i) (hy i))
    linarith only [hb,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hd.2),
      mul_le_mul_of_nonneg_left k hd.1]

theorem onlineLow (hw : law w) (hd : unitRate d) (n : ℕ) (a b : ℝ)
    (hb : secure w d n (fun _ => a) b) : walk n a ≤ b := by
  induction n generalizing a b with
  | zero =>
    rw [secure] at hb
    rw [walk]
    have h := hb _ (constantFair hd 1 ⟨by norm_num,le_rfl⟩)
    have k := hb _ (constantFair hd 0 ⟨le_rfl,by norm_num⟩)
    rw [payConst,ac hw,one_mul] at h
    rw [payConst,ac hw,zero_mul] at k
    exact max_le h k
  | succ n ih =>
    rw [secure] at hb
    obtain ⟨q,_,e⟩ := hb
    have h := e (fun _ => 1) (fun _ => ⟨by norm_num,le_rfl⟩)
    have k := e (fun _ => 0) (fun _ => ⟨le_rfl,by norm_num⟩)
    rw [show signal (G := G) (fun _ => 1) = (fun _ => 1) by ext; norm_num [signal], payConst] at h
    rw [show signal (G := G) (fun _ => 0) = (fun _ => -1) by ext; norm_num [signal], payConst] at k
    norm_num [signal,payConst,← sub_eq_add_neg] at h k
    rw [walk]
    linarith only [ih _ _ h,ih _ _ k]

end Boundless.Curated.CS_J_FAIR_0045.Proof

namespace Boundless.Curated.CS_J_FAIR_0045.Proof
open Finset
variable {G Ω : Type} [Fintype G] [Fintype Ω] {w : G → ℝ} {μ : Ω → ℝ} {d : ℝ}

theorem flipAvg (w : G → ℝ) (μ : Ω → ℝ) (Y : Ω → G → ℝ) :
    avg μ (fun k => avg w (Y k)) = avg w (fun i => avg μ (fun k => Y k i)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem iidAvg (μ : Ω → ℝ) (Y : Ω → G → ℝ) (n : ℕ)
    (w : G → ℝ) (f : List (G → ℝ) → G → ℝ) :
    iid μ Y n (fun xs => avg w (f xs)) =
    avg w (fun i => iid μ Y n (fun xs => f xs i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iid]
    have e (k : Ω) := ih (fun xs => f (Y k :: xs))
    simp_rw [e]
    exact flipAvg w μ _

omit [Fintype G] in
theorem iidLin (μ : Ω → ℝ) (Y : Ω → G → ℝ) (n : ℕ)
    (c d : ℝ) (f g : List (G → ℝ) → ℝ) :
    iid μ Y n (fun xs => c*f xs + d*g xs) = c*iid μ Y n f + d*iid μ Y n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [iid]
    have e (k : Ω) := ih (fun xs => f (Y k :: xs)) (fun xs => g (Y k :: xs))
    simp_rw [e]
    rw [aa, ascale, ascale]

theorem voteFlip (p : ℝ) (n a b : ℕ) :
    vote (1-p) n a b = 1 - vote p n b a := by
  induction n generalizing a b with
  | zero =>
    simp only [vote]
    split_ifs <;> first | norm_num1; done | omega
  | succ n ih =>
    simp only [vote,ih]
    ring

def learn (t : (G → ℝ) → ℝ) : List (G → ℝ) → ℕ → ℕ → ℝ
  | [], a, b => vote 0 0 a b
  | y :: ys, a, b =>
    let p := max 0 (min (t y) 1)
    p * learn t ys (a+1) b + (1-p) * learn t ys a (b+1)

omit [Fintype G] in
theorem learnBound (t : (G → ℝ) → ℝ) (xs : List (G → ℝ)) (a b : ℕ) :
    unitRate (learn t xs a b) := by
  induction xs generalizing a b with
  | nil =>
    simp only [unitRate,learn,vote,Set.mem_Icc]
    split_ifs <;> norm_num
  | cons y ys ih =>
    rw [learn]
    exact mix ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
      (ih _ _) (ih _ _)

omit [Fintype G] in
theorem iidLearn (h : law μ) (Y : Ω → G → ℝ) (t : (G → ℝ) → ℝ)
    (ht : ∀ k, unitRate (t (Y k))) (n a b : ℕ) :
    iid μ Y n (fun xs => learn t xs a b) = vote (avg μ (fun k => t (Y k))) n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [iid, vote]
    have e (k : Ω) : (fun xs => learn t (Y k :: xs) a b) =
        (fun xs => t (Y k)*learn t xs (a+1) b + (1-t (Y k))*learn t xs a (b+1)) := by
      funext xs
      simp only [learn,min_eq_left (ht k).2,max_eq_right (ht k).1]
    simp_rw [e]
    have el (k : Ω) := iidLin μ Y n (t (Y k)) (1-t (Y k))
      (fun xs => learn t xs (a+1) b) (fun xs => learn t xs a (b+1))
    simp_rw [el, ih]
    rw [aa]
    have a1 (f : Ω → ℝ) (z : ℝ) : avg μ (fun k => f k * z) = avg μ f * z := by
      simp only [avg,sum_mul,mul_assoc]
    rw [a1 (fun k => t (Y k)), a1 (fun k => 1-t (Y k))]
    have a2 : avg μ (fun k => 1-t (Y k)) = 1 - avg μ (fun k => t (Y k)) := by
      simp only [avg,mul_sub,mul_one,sum_sub_distrib,h.2]
    rw [a2]

end Boundless.Curated.CS_J_FAIR_0045.Proof

namespace Boundless.Curated.CS_J_FAIR_0045.Proof
open Finset
variable {G Ω : Type} [Fintype G] [Fintype Ω] {w : G → ℝ} {μ : Ω → ℝ} {d : ℝ}

theorem single {b : ℝ} {n : ℕ}
    (h : ∀ p : ℝ, p ∈ Set.Icc (1/2:ℝ) 1 → (2*p-1)*(1-vote p n 0 0) ≤ b)
    (p r : ℝ) (hp : unitRate p) (hr : unitRate r) :
    r*(2*p-1) - vote p n 0 0*(2*p-1) ≤ b := by
  rcases le_total (1/2 : ℝ) p with e|e
  · linarith only [h p ⟨e,hp.2⟩,mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ 2*p-1 by linarith)]
  · have a := h (1-p) ⟨by linarith, by linarith [hp.1]⟩
    rw [voteFlip] at a
    linarith only [a,mul_nonpos_of_nonneg_of_nonpos hr.1 (show 2*p-1 ≤ 0 by linarith)]

theorem avgBound (hw : law w) {b : ℝ} (f g : G → ℝ) (h : ∀ i, f i - g i ≤ b) :
    avg w f - avg w g ≤ b := by
  have e : avg w f ≤ avg w (fun i => b + g i) := am hw (fun i => by linarith [h i])
  rw [aa,ac hw] at e
  linarith

theorem batchUp [Nonempty G] {n : ℕ} {b : ℝ} (hw : law w) (hd : unitRate d)
    (h : ∀ p : ℝ, p ∈ Set.Icc (1/2:ℝ) 1 → (2*p-1)*(1-vote p n 0 0) ≤ b) :
    batch w d n b := by
  refine ⟨fun xs i => (1-d)*learn (avg w) xs 0 0 + d*learn (fun y => y i) xs 0 0, ?_, ?_⟩
  · intro xs
    exact (splitFair d hd _).mpr ⟨_,learnBound _ _ _ _,_,fun _ => learnBound _ _ _ _,fun _ => rfl⟩
  intro Ω _ μ hm Y hy r hr
  obtain ⟨c,hc,z,hz,e⟩ := (splitFair d hd r).mp hr
  let p : G → ℝ := fun i => avg μ (fun k => Y k i)
  have hp : block p := fun i => ab hm (fun k => hy k i)
  have E (i : G) : iid μ Y n (fun xs =>
      (1-d)*learn (avg w) xs 0 0 + d*learn (fun y => y i) xs 0 0) =
      (1-d)*vote (avg w p) n 0 0 + d*vote (p i) n 0 0 := by
    rw [iidLin μ Y n (1-d) d (fun xs => learn (avg w) xs 0 0)
      (fun xs => learn (fun y => y i) xs 0 0)]
    rw [iidLearn hm Y (avg w) (fun k => ab hw (hy k)),
        iidLearn hm Y (fun y => y i) (fun k => hy k i),flipAvg]
  dsimp only
  rw [funext e,funext E,payMix,payMix,asig hw]
  have u := single h _ c (ab hw hp) hc
  have v : pay w z (signal p) - pay w (fun i => vote (p i) n 0 0) (signal p) ≤ b :=
    avgBound hw _ _ (fun i => single h _ _ (hp i) (hz i))
  have k := mixBound hd u v
  dsimp only [p] at k
  linarith only [k]

end Boundless.Curated.CS_J_FAIR_0045.Proof

namespace Boundless.Curated.CS_J_FAIR_0045.Proof
open Finset
variable {G Ω : Type} [Fintype G] [Fintype Ω] {w : G → ℝ} {μ : Ω → ℝ} {d : ℝ}

def coin (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1-p

def common (k : Bool) : G → ℝ := fun _ => if k then 1 else 0

theorem coinLaw {p : ℝ} (hp : unitRate p) : law (coin p) := by
  constructor
  · intro k
    cases k
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  · simp [coin]

theorem heavier {p q : ℝ} (hq : 0 ≤ q) (h : q ≤ p) {a b : ℕ} (e : b ≤ a) :
    q^a * p^b ≤ p^a * q^b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h k)
    (mul_nonneg (pow_nonneg hq b) (pow_nonneg (hq.trans h) b))
  rw [pow_add,pow_add]
  linarith only [y]

omit [Fintype G] in
theorem compareCoin (p : ℝ) (hp : p ∈ Set.Icc (1/2:ℝ) 1)
    (n a b : ℕ) (f : List (G → ℝ) → ℝ) (hf : ∀ xs, unitRate (f xs)) :
    p^a * (1-p)^b * iid (coin p) common n f -
    (1-p)^a * p^b * iid (coin (1-p)) common n f ≤
    p^a * (1-p)^b * vote p n a b - (1-p)^a * p^b * vote (1-p) n a b := by
  induction n generalizing a b f with
  | zero =>
    simp only [iid, vote]
    have h {i j : ℕ} (e : i ≤ j) := heavier (sub_nonneg.mpr hp.2) (show 1-p ≤ p by linarith [hp.1]) e
    rcases lt_trichotomy a b with u|u|u
    · rw [ite_eq_right (not_lt.mpr u.le), ite_eq_left u]
      have v := h u.le
      linarith only [mul_le_mul_of_nonneg_right v (hf []).1]
    · subst b
      rw [mul_comm ((1-p)^a) (p^a)]
      linarith
    · rw [ite_eq_left u]
      linarith only [mul_nonneg (sub_nonneg.mpr (h u.le)) (sub_nonneg.mpr (hf []).2)]
  | succ n ih =>
    have h := ih (a+1) b (fun xs => f (common true :: xs)) (fun xs => hf _)
    have k := ih a (b+1) (fun xs => f (common false :: xs)) (fun xs => hf _)
    simp only [pow_succ] at h k
    simp only [iid,avg,Fintype.sum_bool,coin,vote]
    linarith only [h,k]

theorem commonRegret {n : ℕ} {b : ℝ} (hw : law w) (hd : unitRate d)
    (f : List (G → ℝ) → G → ℝ)
    (h : ∀ (μ : Bool → ℝ), law μ → ∀ r, Fair d r →
      let x := signal (fun i => avg μ (fun k => common k i))
      pay w r x - pay w (fun i => iid μ common n (fun xs => f xs i)) x ≤ b)
    (p a : ℝ) (hp : unitRate p) (ha : unitRate a) :
    a * (2*p-1) - iid (coin p) common n (fun xs => avg w (f xs)) * (2*p-1) ≤ b := by
  have z := h _ (coinLaw hp) _ (constantFair hd a ha)
  have e : signal (fun i : G => avg (coin p) (fun k => common k i)) =
      (fun _ => 2*p-1) := by
    ext
    simp [signal,avg,coin,common]
  dsimp only at z
  rw [e,payConst,ac hw,payConst,← iidAvg] at z
  exact z

theorem batchLow {n : ℕ} {b : ℝ} (hw : law w) (hd : unitRate d)
    (hb : batch w d n b) (p : ℝ) (hp : p ∈ Set.Icc (1/2:ℝ) 1) :
    (2*p-1)*(1-vote p n 0 0) ≤ b := by
  obtain ⟨f,hf,h⟩ := hb
  have y : ∀ k : Bool, block (G := G) (common k) := by
    intro k i
    cases k <;> norm_num [common,unitRate]
  have z := commonRegret (n := n) (b := b) hw hd f (fun μ u => h Bool μ u common y)
  have t := z p 1 ⟨by linarith [hp.1], hp.2⟩ ⟨by norm_num, le_rfl⟩
  have u := z (1-p) 0 ⟨by linarith [hp.2],by linarith [hp.1]⟩ ⟨le_rfl,by norm_num⟩
  have k := compareCoin p hp n 0 0 (fun xs => avg w (f xs)) (fun xs => ab hw (hf xs).1)
  rw [voteFlip] at k
  simp only [pow_zero, one_mul] at k
  linarith only [t,u,mul_le_mul_of_nonneg_left k (show 0 ≤ 2*p-1 by linarith [hp.1])]

end Boundless.Curated.CS_J_FAIR_0045.Proof

namespace Boundless.Curated.CS_J_FAIR_0045.Proof
open Finset
variable {G Ω : Type} [Fintype G] [Fintype Ω] {w : G → ℝ} {μ : Ω → ℝ} {d : ℝ}

variable [Nonempty G]
noncomputable def pick (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

theorem pickSpec (x : ℝ) : pick x ∈ Set.Icc (0:ℝ) 1 ∧ pick x * x = max x 0 := by
  unfold pick
  split
  · next h => simp [max_eq_left h]
  · next h => simp [max_eq_right (le_of_not_ge h)]

theorem bestFair (d : ℝ) (hd : d ∈ Set.Icc (0:ℝ) 1) (x : G → ℝ) :
    IsGreatest {z : ℝ | ∃ q : G → ℝ, Fair d q ∧ z = ∑ i, q i * x i}
      ((1-d) * max (∑ i, x i) 0 + d * ∑ i, max (x i) 0) := by
  have lin (c : ℝ) (r : G → ℝ) :
      ∑ i, ((1-d)*c + d*r i)*x i =
      (1-d)*(c * ∑ i, x i) + d * ∑ i, r i*x i := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  constructor
  · refine ⟨fun i => (1-d)*pick (∑ k, x k) + d*pick (x i), (splitFair d hd _).mpr
      ⟨_, (pickSpec _).1, fun i => pick (x i), fun i => (pickSpec _).1, fun _ => rfl⟩, ?_⟩
    rw [lin]
    simp only [(pickSpec _).2]
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨c,hc,r,hr,h⟩ := (splitFair d hd q).mp hq
    have ub (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) : a*b ≤ max b 0 := by
      rcases le_total b 0 with u|u
      · exact (mul_nonpos_of_nonneg_of_nonpos ha.1 u).trans (le_max_right _ _)
      · apply le_trans _ (le_max_left _ _)
        simpa using mul_le_mul_of_nonneg_right ha.2 u
    simp_rw [h]
    rw [lin]
    exact add_le_add (mul_le_mul_of_nonneg_left (ub _ _ hc) (sub_nonneg.mpr hd.2))
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => ub _ _ (hr i))) hd.1)


def dot (x q : G → ℝ) : ℝ := ∑ i, q i * x i

def support (d : ℝ) (x : G → ℝ) :=
  (1-d)*max (∑ i, x i) 0 + d*∑ i, max (x i) 0

def width (d : ℝ) (x : G → ℝ) :=
  (1-d)*|∑ i, x i| + d*∑ i, |x i|

theorem lineImage (hd : unitRate d) (x : G → ℝ) :
    let l := -support d (fun i => -x i)
    (∀ q, Fair d q → ∃ t, unitRate t ∧ dot x q = l + width d x * t) ∧
    (∀ t, unitRate t → ∃ q, Fair d q ∧ dot x q = l + width d x * t) := by
  let U := support d x
  let L := -support d (fun i => -x i)
  have up := bestFair d hd x
  have dn := bestFair d hd (fun i => -x i)
  have pospart (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
    rcases le_total a 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]
  have w : width d x = U-L := by
    have e : ∑ i, |x i| = (∑ i, max (x i) 0) + ∑ i, max (-x i) 0 := by
      simp only [← sum_add_distrib,pospart]
    simp only [width,U,L,support,sum_neg_distrib,e,← pospart (∑ i, x i)]
    ring
  obtain ⟨a,ha,hA⟩ := up.1
  obtain ⟨b,hb,hB⟩ := dn.1
  have eqA : dot x a = U := hA.symm
  have eqB : dot x b = L := by
    dsimp only [L]
    unfold support
    rw [hB]
    simp [dot]
  dsimp only
  rw [w]
  constructor
  · intro q hq
    have z : dot x q ≤ U := up.2 ⟨q,hq,rfl⟩
    have y : L ≤ dot x q := by
      have v : (∑ i, q i * -x i) ≤ support d (fun i => -x i) := dn.2 ⟨q,hq,rfl⟩
      simp only [mul_neg,sum_neg_distrib] at v
      exact neg_le.mp v
    rcases (y.trans z).eq_or_lt with h|h
    · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
      change dot x q = L + _
      linarith
    have hp := sub_pos.mpr h
    refine ⟨(dot x q-L)/(U-L),⟨div_nonneg (by linarith) hp.le,
      (div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
    change dot x q = L + _
    field_simp
    ring
  · intro t ht
    refine ⟨fun i => t*a i + (1-t)*b i,⟨fun i => mix ht (ha.1 i) (hb.1 i),?_⟩,?_⟩
    · intro i j
      linarith only [mul_le_mul_of_nonneg_left (ha.2 i j) ht.1,
        mul_le_mul_of_nonneg_left (hb.2 i j) (sub_nonneg.mpr ht.2)]
    · change _ = L + _
      rw [← eqA,← eqB]
      simp only [dot, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring

end Boundless.Curated.CS_J_FAIR_0045.Proof

namespace Boundless.Curated.CS_J_FAIR_0045.Proof
open Finset
variable {G Ω : Type} [Fintype G] [Fintype Ω] {w : G → ℝ} {μ : Ω → ℝ} {d : ℝ}

theorem voteBound (p : ℝ) (hp : unitRate p) (n a b : ℕ) : unitRate (vote p n a b) := by
  induction n generalizing a b with
  | zero =>
    simp only [unitRate,vote,Set.mem_Icc]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [vote]
    exact mix hp (ih _ _) (ih _ _)

theorem bounded (n : ℕ) : BddAbove (risks n) := by
  refine ⟨1,?_⟩
  rintro _ ⟨p,h,rfl⟩
  have a := voteBound p ⟨by linarith [h.1], h.2⟩ n 0 0
  exact (mul_le_mul_of_nonneg_left (show 1 - vote p n 0 0 ≤ 1 by linarith [a.1])
    (show 0 ≤ 2*p-1 by linarith [h.1])).trans (by linarith [h.2])

end Boundless.Curated.CS_J_FAIR_0045.Proof

open Boundless.Curated.CS_J_FAIR_0045
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0045.OpenProblem := by
  intro G _ _ w hw d hd n hn
  have online (b : ℝ) : secure w d n (fun _ => 0) ((n:ℝ)*b) ↔ walk n 0 ≤ n*b := by
    refine ⟨Proof.onlineLow hw hd n 0 _,fun h => Proof.onlineUp hw hd _ _ _ ?_⟩
    simp only [Proof.pot, Proof.ac hw]
    linarith only [h]
  refine ⟨fun b => ⟨online b,Proof.batchLow hw hd,Proof.batchUp hw hd⟩,?_⟩
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have cert (b : ℝ) : secure w d n (fun _ => 0) ((n:ℝ)*b) ↔ walk n 0 / n ≤ b := by
    rw [online,div_le_iff₀ pos,mul_comm b]
  constructor
  · intro b hb
    have ne : (risks n).Nonempty :=
      ⟨_,1,⟨by norm_num, le_rfl⟩,rfl⟩
    have h : sSup (risks n) ≤ b := by
      apply csSup_le ne
      rintro _ ⟨p,hp,rfl⟩
      exact Proof.batchLow hw hd hb p hp
    exact (cert _).mpr (by linarith only [h])
  · intro e he
    have h : batch w d n (sSup (risks n)) :=
      Proof.batchUp hw hd (fun p hp => le_csSup (Proof.bounded n) ⟨p,hp,rfl⟩)
    have k := (cert _).mp (he _ h)
    linarith only [k]
#print axioms BR.solution

