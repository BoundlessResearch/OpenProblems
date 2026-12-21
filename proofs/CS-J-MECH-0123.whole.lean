import Boundless.Problems.Curated.FacilityReallocationStrategyProofRatio
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open Boundless.Problems.Curated.FacilityReallocationStrategyProofRatio Finset
namespace Pulses
noncomputable section
abbrev Stream (n : ℕ) := ℕ → Fin n → ℝ
variable {n T : ℕ} (M : Mechanism n T)

def project (x : Stream n) : Profile n T := fun t => x t.val
def y (x : Stream n) (t : ℕ) := if h : t < T then M 0 (project x) ⟨t,h⟩ else 0
def prev (x : Stream n) (t : ℕ) := if t = 0 then 0 else y M x (t-1)
def fee (x : Stream n) (t : ℕ) :=
  |prev M x t - y M x t| + ∑ i, |x t i - y M x t|
def cost (x : Stream n) (b : ℕ → ℝ) := ∑ t ∈ range T, |y M x t - b t|
variable {M} {x z : Stream n} {t : ℕ} {A : Finset (Fin n)}
theorem now (onl : IsOnline M) (h : ∀ s ≤ t, x s = z s) : y M x t = y M z t := by
  unfold y
  split
  · exact onl _ _ _ _ (fun i hi => h _ hi)
  rfl

theorem ic (sp : IsStrategyProof M) (b : ℕ → ℝ)
    (hx : ∀ t i, i ∈ A → x t i = b t)
    (hz : ∀ t i, i ∉ A → z t i = x t i) : cost M x b ≤ cost M z b := by
  induction A using Finset.induction_on generalizing z with
  | empty =>
    have : z = x := by funext t i;exact hz _ _ (by simp)
    rw [this]
  | @insert i A hi ih =>
    let w : Stream n := fun t j => if j = i then x t i else z t j
    have h1 := ih (z := w) (fun t j hj => hx t j (mem_insert_of_mem hj)) (by
      intro t j hj
      by_cases e : j = i
      · simp [w,e]
      simpa [w,e] using hz t j (by simp [e,hj]))
    have h2 := sp 0 (project w) (project z) i (by intro t j hj;simp [project,w,hj])
    have eq : agentCost (project w) (M 0 (project z)) i = cost M z b := by
      unfold agentCost cost
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl (fun t _ => by simp [project,y,w,t.isLt,hx _ i (by simp)])
    rw [eq] at h2
    apply h1.trans
    have ew : agentCost (project w) (M 0 (project w)) i = cost M w b := by
      unfold agentCost cost
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl (fun t _ => by simp [project,y,w,t.isLt,hx _ i (by simp)])
    rwa [ew] at h2

def put (x : Stream n) (A : Finset (Fin n)) (t : ℕ) (b : ℝ) : Stream n :=
  fun s i => if s = t ∧ i ∈ A then b else x s i

theorem scalar (onl : IsOnline M) (sp : IsStrategyProof M) (ht : t < T)
    (A : Finset (Fin n)) (x : Stream n) (b : ℕ → ℝ) (hb : ∀ s i, i ∈ A → x s i = b s) :
    y M (put x A t (y M x t)) t = y M x t := by
  let d := fun s => if s < t then b s else y M x s
  let w : Stream n := fun s i => if i ∈ A then d s else x s i
  have pre (s) (hs : s < t) : w s = x s := by
    funext i
    by_cases hi : i ∈ A <;> simp [w,d,hs,hi,hb s i]
  have hc := ic (x := w) (z := x) (A := A) sp d (by intros;simp_all only [w,ite_true])
    (by intro s i hi;simp [w,hi])
  unfold cost at hc
  have le (s) (_ : s ∈ range T) : |y M x s - d s| ≤ |y M w s - d s| := by
    by_cases h : s < t
    · rw [now (x := w) (z := x) onl (fun j hj => pre j (by omega))]
    simp [d,h]
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) hc) t (mem_range.mpr ht)
  have he : y M w t = y M x t := by simpa [d, abs_eq_zero, sub_eq_zero] using eq.symm
  apply Eq.trans _ he
  apply now onl
  intro s hs
  by_cases e : s = t
  · subst s;funext i;simp [put,w,d]
  rw [pre _ (by omega)]
  funext i;simp [put,e]


variable {α : ℝ}
def serve (x : Stream n) (c : ℝ) (s : ℕ) := ∑ i, |x s i - c|
def gap (M : Mechanism n T) (α c : ℝ) (x : Stream n) (k : ℕ) :=
  ∑ s ∈ range k, (fee M x s - α * serve x c s)

theorem full (ht : 0 < T) (h : IsCompetitive M α) (x : Stream n) (c : ℝ) :
    gap M α c x T ≤ α * |c| := by
  have hs := h 0 (project x) (fun _ => c)
  have e1 : socialCost 0 (project x) (M 0 (project x)) = ∑ s ∈ range T, fee M x s := by
    unfold socialCost
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    have ep : prevPos 0 (M 0 (project x)) i = prev M x i.val := by
      unfold prevPos prev
      split
      · simp_all
      · simp [y,show i.val-1 < T by omega]
    rw [ep]
    simp [fee,y,i.isLt,project]
  have e2 : socialCost (T := T) 0 (project x) (fun _ => c) = |c| + ∑ s ∈ range T, serve x c s := by
    unfold socialCost
    rw [sum_add_distrib,← Fin.sum_univ_eq_sum_range]
    congr 1
    · rw [sum_eq_single (⟨0,ht⟩ : Fin T)]
      · simp [prevPos]
      · intro i _ hi
        have : i.val ≠ 0 := fun e => hi (Fin.ext e)
        simp [prevPos,this]
      · simp
  rw [e1,e2] at hs
  unfold gap
  rw [sum_sub_distrib,← mul_sum]
  linarith

theorem before (onl : IsOnline M) (ht : ∀ j < t, x j = z j) (α c : ℝ) :
    gap M α c x t = gap M α c z t ∧ prev M x t = prev M z t := by
  have hp (j : ℕ) (hj : j ≤ t) : prev M x j = prev M z j := by
    unfold prev
    split
    · rfl
    exact now onl (fun i hi => ht i (by omega))
  refine ⟨sum_congr rfl ?_,hp t le_rfl⟩
  intro i hi
  have he := mem_range.mp hi
  unfold fee serve
  rw [hp i he.le,now (x := x) (z := z) onl (t := i) (fun j hj => ht j (by omega)),ht i he]

theorem prefixBound (onl : IsOnline M) (hc : IsCompetitive M α) (ht : 0 < T)
    (hk : t ≤ T) (x : Stream n) (c : ℝ) : gap M α c x t ≤ α * |c| := by
  let z : Stream n := fun s => if s < t then x s else fun _ => c
  rw [(before (x := x) (z := z) onl (fun i hi => by simp [z,hi]) α c (t := t)).1]
  apply le_trans _ (full ht hc z c)
  apply sum_le_sum_of_subset_of_nonneg (range_mono hk)
  intro s _ hs
  have h : ¬s < t := by simpa using hs
  have hh : serve z c s = 0 := by simp [serve,z,h]
  rw [hh,mul_zero,sub_zero]
  unfold fee
  positivity

theorem reset {c : ℝ} (hn : 2 ≤ n) (hx : ∀ i, x t i = c) (M : Mechanism n T) (α : ℝ) :
    gap M α c x t + |prev M x t - c| ≤ gap M α c x (t+1) - |prev M x (t+1) - c| := by
  have hp : prev M x (t+1) = y M x t := by simp [prev]
  have hs : serve x c t = 0 := by simp [serve,hx]
  have he : fee M x t = |prev M x t - y M x t| + (n:ℝ)*|y M x t-c| := by
    simp [fee,hx,abs_sub_comm c (y M x t)]
  have h := abs_sub_le (prev M x t) (y M x t) c
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold gap
  rw [hp,sum_range_succ,hs,he]
  linarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (y M x t-c))]


def gain (α : ℝ) (A : Finset (Fin n)) : ℝ := (Aᶜ.card : ℝ) + 2 - α * A.card

theorem pulse (c : ℝ) (hx : ∀ i ∈ A, x t i = y M x t)
    (ho : ∀ i ∉ A, x t i = c) (α : ℝ) :
    gap M α c x t - |prev M x t - c| + gain α A * |y M x t-c| ≤
      gap M α c x (t+1) + |prev M x (t+1) - c| := by
  have hp : prev M x (t+1) = y M x t := by simp [prev]
  have hs : serve x c t = A.card * |y M x t-c| := by
    unfold serve
    rw [← sum_add_sum_compl A]
    have he : ∑ i ∈ A, |x t i-c| = ∑ _i ∈ A, |y M x t-c| :=
      sum_congr rfl (fun i hi => by rw [hx i hi])
    rw [he,sum_eq_zero (s := Aᶜ) (fun i hi => by rw [ho i (mem_compl.mp hi)];simp)]
    simp
  have he : fee M x t = |prev M x t - y M x t| + (Aᶜ.card:ℝ)*|y M x t-c| := by
    unfold fee
    rw [← sum_add_sum_compl A,sum_eq_zero (s := A) (fun i hi => by rw [hx i hi];simp)]
    have eq : ∑ i ∈ Aᶜ, |x t i-y M x t| = ∑ _i ∈ Aᶜ, |y M x t-c| :=
      sum_congr rfl (fun i hi => by rw [ho i (mem_compl.mp hi),abs_sub_comm])
    rw [eq];simp
  have h := abs_sub_le (y M x t) (prev M x t) c
  rw [abs_sub_comm (y M x t) (prev M x t)] at h
  unfold gap gain
  rw [hp,sum_range_succ,hs,he]
  linarith

theorem start (onl : IsOnline M) (sp : IsStrategyProof M) (hc : IsCompetitive M α)
    (hn : 2 ≤ n) (hg : 0 < gain α A)
    (hx : ∀ s i, i ∉ A → x s i = 0) (ht : t+1 < T) : y M x t = 0 := by
  let z : Stream n := fun s i => if i ∈ A then y M x s else 0
  have hz := ic (x := z) (z := x) (A := A) sp (y M x)
    (by intro s i hi;simp [z,hi]) (by intro s i hi;simp [z,hi,hx s i hi])
  have eq (s : ℕ) (hs : s < T) : y M z s = y M x s := by
    unfold cost at hz
    simp only [sub_self,abs_zero,sum_const_zero] at hz
    have h := single_le_sum (f := fun j => |y M z j-y M x j|)
      (fun j _ => abs_nonneg _) (mem_range.mpr hs)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h.trans hz))
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let w : Stream n := fun s => if s ≤ t then z s else fun _ => 0
    have ew (s) (hs : s ≤ t) : y M w s = y M x s :=
      (now (z := z) onl (fun j hj => by simp [w,hj.trans hs])).trans (eq s (by omega))
    have hp (s) (hs : s ≤ t) : prev M w s = 0 := by
      unfold prev
      split
      · rfl
      exact (ew _ (by omega)).trans (ih _ (by omega) (by omega))
    have g : gap M α 0 w t = 0 := by
      apply sum_eq_zero
      intro s h
      have hs := mem_range.mp h
      have he := ih s hs (by omega)
      have hw (i) : w s i = 0 := by simp [w,z,hs.le,he]
      simp [fee,serve,hw,hp s hs.le,ew s hs.le,he]
    have h := pulse (t := t) (A := A) (M := M) (x := w) 0
      (fun i hi => by rw [ew t le_rfl];simp [w,z,hi]) (fun i hi => by simp [w,z,hi]) α
    rw [g,hp t le_rfl,ew t le_rfl] at h
    have h1 := reset (x := w) (t := t+1) (c := 0) hn (by intro i;simp [w]) M α
    have h2 := prefixBound onl hc (by omega) (show t+1+1 ≤ T by omega) w 0
    simp only [sub_zero,abs_zero,mul_zero] at h h1 h2
    by_contra ne
    linarith [mul_pos hg (abs_pos.mpr ne),abs_nonneg (prev M w (t+1+1))]


def tailCost (M : Mechanism n T) (x : Stream n) (k : ℕ) :=
  ∑ j ∈ range T, if k ≤ j then |y M x j| else 0

theorem init (onl : IsOnline M) (sp : IsStrategyProof M) (hc : IsCompetitive M α)
    (hn : 2 ≤ n) (hg : 0 < gain α A) (ht : 0 < T)
    (hx : ∀ s i, i ∉ A → x s i = 0)
    (ha : ∀ s i, i ∈ A → x s i = if s+1 < T then 1 else 0) :
    tailCost M x 0 = 0 := by
  let z : Stream n := fun _ _ => 0
  have hz : ∀ j < T, y M z j = 0 := by
    have h := full ht hc z 0
    have he (j) : serve z 0 j = 0 := by simp [serve,z]
    unfold gap at h
    simp only [he,mul_zero,sub_zero,abs_zero] at h
    intro j hj
    have h1 := single_le_sum (f := fee M z) (by intros;unfold fee;positivity) (mem_range.mpr hj)
    have h2 : 0 ≤ |prev M z j-y M z j| := abs_nonneg _
    have h3 := single_le_sum (f := fun i => |z j i-y M z j|) (fun _ _ => abs_nonneg _)
      (mem_univ (⟨0,by omega⟩ : Fin n))
    simp only [z,zero_sub,abs_neg] at h3
    apply abs_nonpos_iff.mp
    have h4 := h1.trans h
    unfold fee at h4
    simp only [z,zero_sub,abs_neg] at h4
    unfold z at h2 ⊢
    linarith
  let b : ℕ → ℝ := fun j => if j+1 < T then 1 else 0
  have h := ic (x := x) (z := z) (A := A) sp b ha (fun s i hi => (hx s i hi).symm)
  have le (j) (hj : j ∈ range T) : |y M z j-b j| ≤ |y M x j-b j| := by
    rw [hz _ (mem_range.mp hj)]
    by_cases he : j+1 < T
    · rw [start onl sp hc hn hg hx he]
    simp [b,he]
  unfold cost at h
  have eq := (sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) h)
  apply sum_eq_zero
  intro j hj
  by_cases he : j+1 < T
  · simp [start onl sp hc hn hg hx he]
  have e := eq j hj
  simpa [hz _ (mem_range.mp hj),b,he] using e.symm

theorem toll (onl : IsOnline M) (sp : IsStrategyProof M) (ht : t < T)
    (b : ℕ → ℝ) (hb : ∀ s i, i ∈ A → x s i = b s) (hf : ∀ s ≥ t, b s = 0) (v : ℝ) :
    tailCost M (put x A t v) (t+1) + |y M (put x A t v) t-v| + |y M x t| ≤
    tailCost M x t + |y M x t-v| := by
  let z := put x A t v
  let d := fun j => if j = t then v else b j
  have h := ic (x := z) (z := x) (A := A) sp d
    (by intro j i hi;simp [z,put,d,hi,hb j i hi]) (by intro j i hi;simp [z,put,hi])
  have iden (j : ℕ) :
      |y M z j - d j| - |y M x j - d j| =
      (if t+1 ≤ j then |y M z j| else 0) - (if t ≤ j then |y M x j| else 0) +
      if j = t then |y M z t-v| + |y M x t| - |y M x t-v| else 0 := by
    rcases lt_trichotomy j t with h1|h1|h1
    · have he : y M z j = y M x j := now onl (by
        intro i hi;funext a;simp [z,put,show i ≠ t by omega])
      simp [he,h1.ne,not_le.mpr h1,show ¬ t+1 ≤ j by omega]
    · subst j;simp [d];ring
    simp [d,h1.ne',hf _ h1.le,h1.le,show t+1 ≤ j by omega]
  have hh := sum_congr (s₁ := range T) rfl (fun j _ => iden j)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr ht)] at hh
  change tailCost M z _ + |y M z t-v| + _ ≤ _
  unfold tailCost
  unfold cost at h
  linarith


def Ready (T : ℕ) (A : Finset (Fin n)) (x : Stream n) (t : ℕ) : Prop :=
  (∀ s i, i ∉ A → x s i = if s+1 < T then 1 else 0) ∧
  ∃ b : ℕ → ℝ, (∀ s i, i ∈ A → x s i = b s) ∧ ∀ s ≥ t, b s = 0

theorem more (h : Ready T A x t) (v : ℝ) : Ready T A (put x A t v) (t+1) := by
  obtain ⟨he,b,hb,hf⟩ := h
  refine ⟨fun s i hi => by simp [put,hi,he s i hi],
    fun s => if s = t then v else b s, ?_,?_⟩
  · intro s i hi;simp [put,hi,hb s i hi]
  intro s hs
  simp [show s ≠ t by omega,hf s (by omega)]

def score (M : Mechanism n T) (α : ℝ) (x : Stream n) (t : ℕ) :=
  gap M α 1 x t - |prev M x t - 1|

theorem rest (onl : IsOnline M) (sp : IsStrategyProof M) (hn : 2 ≤ n)
    (h : Ready T A x t) (ht : t+1 < T) (α : ℝ) :
    gap M α 1 x t + |prev M x t-1| ≤ score M α (put x A t 1) (t+1) ∧
    tailCost M (put x A t 1) (t+1) + |y M x t| ≤ tailCost M x t + |y M x t-1| := by
  obtain ⟨he,b,hb,hf⟩ := h
  have pre := before (x := put x A t 1) (z := x) (t := t) onl
    (by intro s hs;funext i;simp [put,hs.ne]) α 1
  have h1 := reset (x := put x A t 1) (c := 1) (t := t) hn (by
    intro i;by_cases hi : i ∈ A
    · simp [put,hi]
    simp [put,hi,he _ _ hi,ht]) M α
  rw [pre.1,pre.2] at h1
  refine ⟨h1,?_⟩
  have h2 := toll onl sp (by omega : t < T) b hb hf 1
  linarith [abs_nonneg (y M (put x A t 1) t-1)]

theorem rise (onl : IsOnline M) (sp : IsStrategyProof M) (hn : 2 ≤ n)
    (h : Ready T A x t) (ht : t+2 < T) (hg : 0 < gain α A)
    (d : ℝ) (hd : 0 < d) (heq : d * gain α A = 8) :
    ∃ w k, Ready T A w k ∧ k ≤ t+2 ∧
      d * score M α x t - tailCost M x t + 1/2 ≤ d * score M α w k - tailCost M w k := by
  by_cases near : |y M x t-1| < 1/4
  · refine ⟨_,_,more h 1,by omega,?_⟩
    obtain ⟨hs,hz⟩ := rest onl sp hn h (by omega) α
    have he : score M α x t ≤ score M α (put x A t 1) (t+1) := by
      unfold score at *
      linarith [abs_nonneg (prev M x t-1)]
    linarith [mul_le_mul_of_nonneg_left he hd.le, le_abs_self (y M x t),
      neg_le_abs (y M x t-1)]
  let v := put x A t (y M x t)
  refine ⟨_,_,more (more h (y M x t)) 1,le_rfl,?_⟩
  obtain ⟨hs,hz⟩ := rest onl sp hn (more h (y M x t)) ht α
  obtain ⟨he,b,hb,hf⟩ := h
  have hy : y M v t = y M x t := scalar onl sp (by omega) A x b hb
  have hp := pulse (x := v) (M := M) (A := A) (t := t) 1
    (by intro i hi;rw [hy];simp [v,put,hi])
    (by intro i hi;simp [v,put,hi,he _ _ hi,show t+1 < T by omega]) α
  have pre := before (x := v) (z := x) (t := t) onl
    (by intro s hs;funext i;simp [v,put,hs.ne]) α 1
  rw [pre.1,pre.2,hy] at hp
  have big : score M α x t + gain α A * (1/4) ≤ score M α (put v A (t+1) 1) (t+1+1) :=
    (add_le_add_right (mul_le_mul_of_nonneg_left (le_of_not_gt near) hg.le)
      (score M α x t)).trans (hp.trans hs)
  have hx := mul_le_mul_of_nonneg_left big hd.le
  rw [mul_add,← mul_assoc d (gain α A),heq] at hx
  have h1 := toll onl sp (by omega : t < T) b hb hf (y M x t)
  rw [sub_self,abs_zero] at h1
  have h2 := abs_sub_le (y M v (t+1)) 0 1
  rw [sub_zero,zero_sub,abs_neg,abs_one] at h2
  change tailCost M (put v A (t+1) 1) (t+1+1) + |y M v (t+1)| ≤ tailCost M v (t+1) + _ at hz
  unfold v at *
  linarith [abs_nonneg (y M x t),abs_nonneg (y M (put x A t (y M x t)) t-y M x t)]


theorem impossible (onl : IsOnline M) (sp : IsStrategyProof M) (hc : IsCompetitive M α)
    (hn : 2 ≤ n) (hg : 0 < gain α A) (hg' : 0 < gain α Aᶜ)
    (d : ℝ) (hd : 0 < d) (heq : d * gain α A = 8)
    (l : ℕ) (ht : 2*l < T) : (l:ℝ)/2 ≤ d * α + d := by
  have stepBound (j : ℕ) (hj : j ≤ l) : ∃ w k, Ready T A w k ∧ k ≤ 2*j ∧
      (j:ℝ)/2 - d ≤ d * score M α w k - tailCost M w k := by
    induction j with
    | zero =>
      let x : Stream n := fun s i => if i ∈ A then 0 else if s+1 < T then 1 else 0
      have h0 : tailCost M x 0 = 0 := init onl sp hc hn hg' (by omega)
        (by intro s i hi;simp [x,show i ∈ A from by simpa using hi])
        (by intro s i hi;simp [x,mem_compl.mp hi])
      refine ⟨x,0,⟨fun s i hi => by simp [x,hi],fun _ => 0,
        fun s i hi => by simp [x,hi],fun _ _ => rfl⟩,by omega,?_⟩
      simp [score,gap,prev,h0]
    | succ j ih =>
      obtain ⟨x,t,hr,ht',hb⟩ := ih (by omega)
      obtain ⟨w,k,hw,hk,hh⟩ := rise onl sp hn hr (by omega) hg d hd heq
      refine ⟨w,k,hw,by omega,?_⟩
      push_cast
      linarith
  obtain ⟨w,k,_,hk,hh⟩ := stepBound l le_rfl
  have up := prefixBound onl hc (by omega) (show k ≤ T by omega) w 1
  rw [abs_one,mul_one] at up
  have hs : score M α w k ≤ α := (sub_le_self _ (abs_nonneg _)).trans up
  have hz : 0 ≤ tailCost M w k := by
    apply sum_nonneg
    intro j _
    split
    · exact abs_nonneg _
    exact le_rfl
  linarith [mul_le_mul_of_nonneg_left hs hd.le]

theorem gains (hn : 2 ≤ n) (h : α < medianRatio n) :
    ∃ A : Finset (Fin n), 0 < gain α A ∧ 0 < gain α Aᶜ := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := (n+1)/2) (by simp;omega)
  refine ⟨A,?_⟩
  unfold gain
  rw [compl_compl,card_compl,Fintype.card_fin,ha]
  unfold medianRatio at h
  split at h
  · rename_i ho
    have h1 : 2 * (((n+1)/2 : ℕ) : ℝ) = (n:ℝ)+1 := by exact_mod_cast (by omega : 2*((n+1)/2)=n+1)
    have h2 : 2 * ((n-(n+1)/2 : ℕ) : ℝ) + 1 = (n:ℝ) := by
      exact_mod_cast (by omega : 2*(n-(n+1)/2)+1=n)
    have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hu := (lt_div_iff₀ hp).mp h
    constructor
    · linarith [congrArg (fun v : ℝ => α*v) h1]
    · by_cases e : 0 ≤ α
      · linarith [congrArg (fun v : ℝ => α*v) h2]
      have hle := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge e)
        (Nat.cast_nonneg (α := ℝ) (n-(n+1)/2))
      linarith [Nat.cast_nonneg (α := ℝ) ((n+1)/2)]
  · have h1 : 2 * (((n+1)/2 : ℕ) : ℝ) = (n:ℝ) := by exact_mod_cast (by omega : 2*((n+1)/2)=n)
    have h2 : n-(n+1)/2 = (n+1)/2 := by omega
    rw [h2]
    have hu := (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp h
    constructor <;> linarith [congrArg (fun v : ℝ => α*v) h1]
end
end Pulses

open Pulses Boundless.Problems.Curated.FacilityReallocationStrategyProofRatio

theorem BR.solution : Boundless.Problems.Curated.FacilityReallocationStrategyProofRatio.Goal := by
  intro n hn α h
  by_contra! he
  obtain ⟨A,h1,h2⟩ := gains hn he
  let d := 8 / gain α A
  have hd : 0 < d := by unfold d;positivity
  have heq : d * gain α A = 8 := div_mul_cancel₀ _ h1.ne'
  obtain ⟨l,hl⟩ := exists_nat_gt (2*(d*α+d))
  obtain ⟨M,ho,hs,hc⟩ := h (2*l+1) (by omega)
  have bound := impossible ho hs hc hn h1 h2 d hd heq l (by omega)
  linarith
