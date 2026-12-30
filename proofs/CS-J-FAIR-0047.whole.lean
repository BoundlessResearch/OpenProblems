import Boundless.Problems.Curated.CS_J_FAIR_0047

/- CS-J-FAIR-0047. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0047.Proof
open Finset
variable {K : Type} [Fintype K] [DecidableEq K]
def toggle (k : K) (θ : K → Bool) : K → Bool :=
  fun i => if i = k then !(θ i) else θ i

omit [DecidableEq K] in
theorem positive {w : K → ℝ} (h : law w) (θ : K → Bool) (n : ℕ)
    (f : History K → ℝ) (hf : ∀ xs, 0 ≤ f xs) : 0 ≤ train w θ n f := by
  induction n generalizing f with
  | zero => exact hf []
  | succ n ih =>
    rw [train]
    exact sum_nonneg (fun i _ => mul_nonneg (h.1 i) (ih _ (fun xs => hf _)))

theorem absent {w : K → ℝ} (h : law w) (k : K) (a : ℝ) :
    ∑ i, w i * (if i=k then 0 else a) = a*(1-w k) := by
  have e (i : K) : w i * (if i=k then 0 else a) =
      w i*a - (if i=k then w i*a else 0) := by split <;> ring
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← sum_mul,h.2]
  ring

theorem indistinguishable {w : K → ℝ} (h : law w) (k : K) (θ : K → Bool) (n : ℕ)
    (f : Rule K) (hf : valid f) :
    (1-w k)^n ≤ fp w θ n f k + miss w (toggle k θ) n f k := by
  unfold fp miss
  induction n generalizing f with
  | zero =>
    simp [train,toggle]
  | succ n ih =>
    rw [train,train,← sum_add_distrib,pow_succ,← absent h]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (h.1 i)
    by_cases hi : i=k
    · rw [ite_eq_left hi]
      exact add_nonneg (positive h _ _ _ (fun _ => (hf _ _ _).1))
        (positive h _ _ _ (fun _ => sub_nonneg.mpr (hf _ _ _).2))
    · rw [ite_eq_right hi, show toggle k θ i = θ i by simp [toggle,hi]]
      exact ih (fun xs => f ((i,θ i)::xs)) (fun xs a b => hf _ a b)


end Boundless.Curated.CS_J_FAIR_0047.Proof

namespace Boundless.Curated.CS_J_FAIR_0047.Proof
open Finset
variable {K : Type} [Fintype K] [DecidableEq K]

def lookup (r : K → ℝ) : Rule K
  | [], k, _ => r k
  | (i,y)::xs, k, b => if i = k then (if b = y then 0 else 1) else lookup r xs k b

omit [Fintype K] in
theorem validLookup {r : K → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    valid (lookup r) := by
  intro xs k b
  induction xs with
  | nil => exact hr k
  | cons p xs ih =>
    obtain ⟨i,y⟩ := p
    rw [lookup]
    split
    · split <;> norm_num
    · exact ih

omit [DecidableEq K] in
theorem trainZero (w : K → ℝ) (θ : K → Bool) (n : ℕ) :
    train w θ n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [train,ih]

theorem precise {w : K → ℝ} (h : law w) (k : K) (θ : K → Bool) (n : ℕ) (r : K → ℝ) :
    fp w θ n (lookup r) k = r k*(1-w k)^n ∧
    miss w θ n (lookup r) k = (1-r k)*(1-w k)^n := by
  unfold fp miss
  induction n with
  | zero => simp [train,lookup]
  | succ n ih =>
    constructor
    · rw [train,pow_succ,← mul_assoc,← absent h]
      apply sum_congr rfl
      intro i _
      by_cases e : i=k
      · subst i
        simp [lookup,trainZero]
      · simp only [lookup,ite_eq_right e,ih.1]
    · rw [train,pow_succ,← mul_assoc,← absent h]
      apply sum_congr rfl
      intro i _
      by_cases e : i=k
      · subst i
        simp [lookup,trainZero]
      · simp only [lookup,ite_eq_right e,ih.2]


end Boundless.Curated.CS_J_FAIR_0047.Proof

namespace Boundless.Curated.CS_J_FAIR_0047.Proof
open Finset
variable {K : Type} [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem twice (k : K) (θ : K → Bool) : toggle k (toggle k θ) = θ := by
  ext i
  by_cases h : i=k <;> simp [toggle,h]

def prior (f : (K → Bool) → ℝ) :=
  (∑ θ, f θ) / (Fintype.card (K → Bool) : ℝ)

theorem meanLow {w : K → ℝ} (h : law w) (k : K) (n : ℕ) (f : Rule K) (hf : valid f) :
    (1-w k)^n ≤ prior (fun θ => fp w θ n f k) + prior (fun θ => miss w θ n f k) := by
  let e : (K → Bool) ≃ (K → Bool) := ⟨toggle k,toggle k,twice k,twice k⟩
  have h0 : 0 < (Fintype.card (K → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have z := sum_le_sum (s := univ) (fun θ _ => indistinguishable h k θ n f hf)
  have y : ∑ θ, miss w (toggle k θ) n f k = ∑ θ, miss w θ n f k :=
    Equiv.sum_comp e (fun θ => miss w θ n f k)
  rw [sum_add_distrib,y,sum_const,card_univ,nsmul_eq_mul] at z
  unfold prior
  rw [← add_div,le_div_iff₀ h0,mul_comm]
  exact z


end Boundless.Curated.CS_J_FAIR_0047.Proof

namespace Boundless.Curated.CS_J_FAIR_0047.Proof
open Finset
variable {K G : Type} [Fintype K] [DecidableEq K]
  {w : K → ℝ}

theorem priorBudget {a : K → ℝ} (_ha : ∀ i, 0 ≤ a i)
    (f : (K → Bool) → K → ℝ) (b : ℝ) (h : ∀ θ, cost a (f θ) ≤ b) :
    cost a (fun i => prior (fun θ => f θ i)) ≤ b := by
  have h0 : 0 < (Fintype.card (K → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold cost prior
  simp only [← mul_div_assoc, mul_sum]
  rw [show (∑ k, (∑ θ, a k * f θ k) / (Fintype.card (K → Bool) : ℝ)) = (∑ k, ∑ θ, a k * f θ k) / (Fintype.card (K → Bool) : ℝ) by simp only [div_eq_mul_inv, sum_mul],sum_comm, div_le_iff₀ h0]
  simpa only [cost,sum_const,card_univ,nsmul_eq_mul,mul_comm b] using
    (sum_le_sum (s := univ) fun θ _ => h θ)

theorem nonnegPrior (f : (K → Bool) → ℝ) (h : ∀ θ, 0 ≤ f θ) : 0 ≤ prior f :=
  div_nonneg (sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

theorem budget (h : law w) (n : ℕ) (a b : G → K → ℝ) (ha : ∀ g i, 0 ≤ a g i)
    (hb : ∀ g i, 0 ≤ b g i) (α β : G → ℝ) :
    (∃ f, valid f ∧ ∀ θ g, cost (a g) (fp w θ n f) ≤ α g ∧
      cost (b g) (miss w θ n f) ≤ β g) ↔
    ∃ x : K → ℝ, (∀ k, x k ∈ Set.Icc (0:ℝ) ((1-w k)^n)) ∧
      ∀ g, cost (a g) x ≤ α g ∧ cost (b g) (fun k => (1-w k)^n-x k) ≤ β g := by
  let U := fun k => (1-w k)^n
  have u (k : K) : 0 ≤ U k := by
    have l : w k ≤ ∑ i, w i := single_le_sum (f := w) (fun i _ => h.1 i) (mem_univ k)
    exact pow_nonneg (sub_nonneg.mpr (l.trans h.2.le)) _
  constructor
  · rintro ⟨f,hf,z⟩
    let A := fun k => prior (fun θ => fp w θ n f k)
    let B := fun k => prior (fun θ => miss w θ n f k)
    have A0 (k : K) : 0 ≤ A k := nonnegPrior _ (fun θ =>
      positive h θ n _ (fun xs => (hf xs k (θ k)).1))
    have B0 (k : K) : 0 ≤ B k := nonnegPrior _ (fun θ =>
      positive h θ n _ (fun xs => sub_nonneg.mpr (hf xs k (!(θ k))).2))
    refine ⟨fun k => min (A k) (U k),fun k =>
      ⟨le_min (A0 k) (u k),min_le_right _ _⟩,fun g => ?_⟩
    constructor
    · refine le_trans ?_ (priorBudget (ha g) (fun θ => fp w θ n f) _ (fun θ => (z θ g).1))
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (ha g k)
    · refine le_trans ?_ (priorBudget (hb g) (fun θ => miss w θ n f) _ (fun θ => (z θ g).2))
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hb g k)
      change U k - min (A k) (U k) ≤ B k
      have q : U k ≤ A k + B k := meanLow h k n f hf
      rw [sub_le_comm]
      exact le_min (by linarith) (by linarith [B0 k])
  · rintro ⟨x,hx,z⟩
    let r := fun k => x k / U k
    have eq (k : K) : r k ∈ Set.Icc (0:ℝ) 1 ∧ r k * U k = x k := by
      have l : 0 ≤ x k := (hx k).1
      have m : x k ≤ U k := (hx k).2
      unfold r
      rcases (u k).eq_or_lt with t|t
      · have v : x k = 0 := by linarith
        simp [v]
      exact ⟨⟨div_nonneg l t.le,(div_le_iff₀ t).mpr (by linarith)⟩,div_mul_cancel₀ _ t.ne'⟩
    refine ⟨lookup r,validLookup (fun k => (eq k).1),fun θ g => ?_⟩
    have F : fp w θ n (lookup r) = x :=
      funext fun k => (precise h k θ n r).1.trans (eq k).2
    have M : miss w θ n (lookup r) = fun k => U k - x k := by
      funext k
      rw [(precise h k θ n r).2,sub_mul,one_mul]
      exact congrArg (U k - ·) (eq k).2
    rw [F,M]
    exact z g

end Boundless.Curated.CS_J_FAIR_0047.Proof

namespace Boundless.Curated.CS_J_FAIR_0047.Proof
open Finset
variable {K G : Type} [Fintype K] [DecidableEq K] {w : K → ℝ}

theorem equalRate (h : law w) (n : ℕ) (a : G → K → ℝ) (ha : ∀ g i, 0 ≤ a g i)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∃ f, valid f ∧ ∀ θ g, cost (a g) (fp w θ n f) ≤ α ∧
      cost (a g) (miss w θ n f) ≤ β) ↔
    ∀ g, cost (a g) (fun k => (1-w k)^n) ≤ α + β := by
  rw [budget h n a a ha ha (fun _ => α) (fun _ => β)]
  let u := fun k => (1-w k)^n
  constructor
  · rintro ⟨x,_,c⟩ g
    have b := add_le_add (c g).1 (c g).2
    simp only [cost,mul_sub,sum_sub_distrib] at b
    unfold cost
    linarith
  · intro z
    have pos (k : K) : 0 ≤ u k := by
      have l : w k ≤ ∑ i, w i := single_le_sum (f := w) (fun i _ => h.1 i) (mem_univ k)
      exact pow_nonneg (sub_nonneg.mpr (l.trans h.2.le)) _
    obtain ⟨p,hp,hq⟩ : ∃ p : ℝ, p ∈ Set.Icc (0:ℝ) 1 ∧ p*(α+β) = α := by
      rcases (add_nonneg hα hβ).eq_or_lt with e|e
      · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
        linarith
      · exact ⟨α/(α+β),⟨div_nonneg hα e.le,(div_le_iff₀ e).mpr (by linarith)⟩,
          div_mul_cancel₀ _ e.ne'⟩
    refine ⟨fun k => p*u k,fun k => ⟨mul_nonneg hp.1 (pos k),?_⟩,fun g => ?_⟩
    · change p*u k ≤ u k
      simpa using mul_le_mul_of_nonneg_right hp.2 (pos k)
    have eq : cost (a g) (fun k => p*u k) = p*cost (a g) u := by
      unfold cost
      rw [mul_sum]
      exact sum_congr rfl (fun k _ => mul_left_comm _ _ _)
    constructor
    · rw [eq,← hq]
      exact mul_le_mul_of_nonneg_left (z g) hp.1
    · have v : cost (a g) (fun k => u k - p*u k) =
          cost (a g) u - cost (a g) (fun k => p*u k) := by
        simp only [cost,mul_sub,sum_sub_distrib]
      change cost (a g) (fun k => u k - p*u k) ≤ β
      rw [v,eq]
      have t : cost (a g) u ≤ α+β := z g
      linarith only [hq,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hp.2)]

end Boundless.Curated.CS_J_FAIR_0047.Proof


open Boundless.Curated.CS_J_FAIR_0047 Finset
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0047.OpenProblem := by
  intro K G _ _ _ π a b hπ ha hb n
  have hw : law (mixture π a) := by
    constructor
    · intro k
      exact sum_nonneg fun i _ => mul_nonneg (hπ.1 i) ((ha i).1 k)
    · unfold mixture
      rw [sum_comm]
      simp only [← mul_sum,fun i => (ha i).2,mul_one,hπ.2]
  exact ⟨fun α β => Proof.budget hw n a b (fun i => (ha i).1) (fun i => (hb i).1) α β,
    fun α β u v => Proof.equalRate hw n a (fun i => (ha i).1) α β u v⟩
#print axioms BR.solution
