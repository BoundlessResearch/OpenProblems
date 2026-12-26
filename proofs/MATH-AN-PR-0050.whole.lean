import Boundless.Problems.Curated.GjsoqCensoredChainErgodicity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two-orbit GJSOQ stability criterion (Dimitriou, arXiv:2104.08037)

We prove the three regimes of Lemma 1 for the original uniformized process
directly.  We assume no result about the censored chain.  The signs of
`G, G₁, G₂, H₁, H₂` are respectively those of `ρ-1, ρ₁-1, ρ₂-1, f₁, f₂`.

* Necessity: three linear tests and a one-sided quadratic penalty, including
  all critical equalities. This argument needs no integrability of the tests.
* Sufficiency: explicit quadratic weights, a linear correction when busy,
  and a constant correction when idle. The final Foster margin is 1.
-/

namespace BR.Queue
open Boundless.Problems.Curated.GjsoqCensoredChainErgodicity
noncomputable section

variable (p : Params)

def A := p.alpha1 + p.alpha2
def D := p.lamTotal + p.alpha1 + p.alpha2
def G := D p * p.lamTotal - p.mu * A p
def G₁ := D p * p.lam1 - p.mu * p.alpha1
def G₂ := D p * p.lam2 - p.mu * p.alpha2
def H₁ := p.lamTotal * (p.lam1 + p.alpha1) - p.mu * p.alpha1
def H₂ := p.lamTotal * (p.lam2 + p.alpha2) - p.mu * p.alpha2

theorem Lpos : 0 < p.lamTotal :=
  add_pos (add_pos p.lam0_pos p.lam1_pos) p.lam2_pos

theorem Apos : 0 < A p := add_pos p.alpha1_pos p.alpha2_pos

theorem Dpos : 0 < D p := add_pos (add_pos (Lpos p) p.alpha1_pos) p.alpha2_pos

theorem G_eq : G p = G₁ p + G₂ p + D p * p.lam0 := by
  unfold G G₁ G₂ A Params.lamTotal
  ring

theorem H₁_eq : D p * H₁ p = p.alpha1 * G p + p.lamTotal * G₁ p := by
  unfold H₁ G G₁ D A
  ring

theorem H₂_eq : D p * H₂ p = p.alpha2 * G p + p.lamTotal * G₂ p := by
  unfold H₂ G G₂ D A
  ring

theorem cases_iff : CensoredCondition p ↔
    (G₁ p < 0 ∧ G₂ p < 0 ∧ G p < 0) ∨
    (0 ≤ G₁ p ∧ H₁ p < 0) ∨ (0 ≤ G₂ p ∧ H₂ p < 0) := by
  have m₁ : 0 < p.muHat1 := mul_pos p.mu_pos p.alpha1_pos
  have m₂ : 0 < p.muHat2 := mul_pos p.mu_pos p.alpha2_pos
  unfold CensoredCondition Params.rho1 Params.rho2 Params.rho Params.f1 Params.f2
  rw [div_lt_one m₁, div_lt_one m₂, div_lt_one (add_pos m₁ m₂),
    one_le_div m₁, one_le_div m₂, sub_neg, sub_neg, div_lt_one m₁, div_lt_one m₂]
  unfold Params.lamHat1 Params.lamHat2 Params.lamHat Params.muHat1 Params.muHat2
    H₁ H₂ G G₁ G₂ D A
  simp only [sub_neg, sub_nonneg, mul_add p.mu p.alpha1, mul_comm _ (p.lamTotal + p.alpha1 + p.alpha2)]

/-- Smart traffic routed to each orbit, and retry rates actually in force. -/
def r₁ (i j : ℕ) := if i < j then p.lam0 else if i = j then p.lam0 / 2 else 0
def r₂ (i j : ℕ) := if j < i then p.lam0 else if i = j then p.lam0 / 2 else 0
def act (a : ℝ) (n : ℕ) := if n = 0 then 0 else a

theorem route (i j : ℕ) : 0 ≤ r₁ p i j ∧ 0 ≤ r₂ p i j ∧ r₁ p i j + r₂ p i j = p.lam0 := by
  have h := p.lam0_pos
  unfold r₁ r₂
  rcases lt_trichotomy i j with h' | h' | h'
  · simp [h', h'.not_gt, h'.ne, h.le]
  · subst j
    simp only [lt_self_iff_false, ↓reduceIte]
    exact ⟨by linarith, by linarith, by ring⟩
  · simp [h', h'.not_gt, h'.ne', h.le]

theorem act_bounds (a : ℝ) (ha : 0 < a) (n : ℕ) : 0 ≤ act a n ∧ act a n ≤ a := by
  unfold act
  split <;> exact ⟨by linarith, by linarith⟩

def drift (V : State → ℝ) (s : State) :=
  (∑ t ∈ neighbors s, step p s t * V t) - V s

private theorem pointSum {S : Finset State} {t : State} (ht : t ∈ S)
    (a : ℝ) (V : State → ℝ) :
    (∑ u ∈ S, (if u = t then a else 0) * V u) = a * V t := by
  rw [Finset.sum_eq_single_of_mem t ht]
  · simp
  · intro u _ hne
    simp [hne]

theorem busy (V : State → ℝ) (i j : ℕ) :
    drift p V ⟨i,j,true⟩ =
      (p.lam1 + r₁ p i j) * (V ⟨i+1,j,true⟩ - V ⟨i,j,true⟩) +
      (p.lam2 + r₂ p i j) * (V ⟨i,j+1,true⟩ - V ⟨i,j,true⟩) +
      p.mu * (V ⟨i,j,false⟩ - V ⟨i,j,true⟩) := by
  have ht : p.lam1 + r₁ p i j + (p.lam2 + r₂ p i j) + p.mu + (p.alpha1 + p.alpha2) = 1 := by
    linarith [p.sum_one, (route p i j).2.2]
  unfold drift
  simp only [step, ↓reduceIte, add_mul, Finset.sum_add_distrib]
  rw [pointSum (by simp [neighbors]), pointSum (by simp [neighbors]),
      pointSum (by simp [neighbors]), pointSum (by simp [neighbors])]
  unfold r₁ r₂ at *
  linarith only [congrArg (fun z => z * V ⟨i,j,true⟩) ht]

private theorem ifAct (a : ℝ) (n : ℕ) (u t : State) :
    (if 0 < n ∧ u = t then a else 0) = if u = t then act a n else 0 := by
  by_cases h : n = 0
  · simp [h, act]
  · simp [Nat.pos_of_ne_zero h, act, h]

theorem idle (V : State → ℝ) (i j : ℕ) :
    drift p V ⟨i,j,false⟩ =
      p.lamTotal * (V ⟨i,j,true⟩ - V ⟨i,j,false⟩) +
      act p.alpha1 i * (V ⟨i-1,j,true⟩ - V ⟨i,j,false⟩) +
      act p.alpha2 j * (V ⟨i,j-1,true⟩ - V ⟨i,j,false⟩) := by
  have ht : p.lamTotal + act p.alpha1 i + act p.alpha2 j +
      (p.mu + (if i = 0 then p.alpha1 else 0) + (if j = 0 then p.alpha2 else 0)) = 1 := by
    unfold Params.lamTotal act
    split_ifs <;> linarith [p.sum_one]
  unfold drift
  simp only [step, Bool.false_eq_true, ↓reduceIte, ifAct, add_mul, Finset.sum_add_distrib]
  rw [pointSum (by simp [neighbors]), pointSum (by simp [neighbors]),
      pointSum (by simp [neighbors]), pointSum (by simp [neighbors])]
  linarith only [congrArg (fun z => z * V ⟨i,j,false⟩) ht]

theorem row (s : State) : ∑ t ∈ neighbors s, step p s t = 1 := by
  have h : drift p (fun _ => 1) s = 0 := by
    rcases s with ⟨i,j,b⟩
    cases b <;> simp [busy, idle]
  simpa [drift, sub_eq_zero] using h

theorem step_nn (s t : State) : 0 ≤ step p s t := by
  have h₀ := p.lam0_pos
  have h₁ := p.lam1_pos
  have h₂ := p.lam2_pos
  have hL := Lpos p
  have ha := p.alpha1_pos
  have hb := p.alpha2_pos
  have hm := p.mu_pos
  unfold step
  split <;> repeat' first | apply add_nonneg | split | positivity

/-! ## Necessity: a maximum principle with a one-sided quadratic penalty -/

def penalty (N x : ℝ) := (max (N - x) 0)^2

theorem penalty_le (N x y K : ℝ) (h : (y - x)^2 ≤ K^2) :
    penalty N y ≤ penalty N x - 2 * max (N - x) 0 * (y - x) + K^2 := by
  unfold penalty
  rcases le_total 0 (N-x) with hx | hx
  · rw [max_eq_left hx]
    rcases le_total 0 (N-y) with hy | hy
    · rw [max_eq_left hy]
      linarith only [h]
    · rw [max_eq_right hy]
      linarith only [h, sq_nonneg (N-y)]
  · rw [max_eq_right hx]
    rcases le_total 0 (N-y) with hy | hy
    · rw [max_eq_left hy]
      have h' : (N-y)^2 ≤ (x-y)^2 := by
        apply sq_le_sq' <;> linarith
      linarith only [h, h']
    · rw [max_eq_right hy]
      linarith only [sq_nonneg K]

theorem combine (V W : State → ℝ) (a N K : ℝ) (s : State)
    (hb : ∀ t ∈ neighbors s, (W t - W s)^2 ≤ K^2) :
    drift p (fun t => a * V t + penalty N (W t)) s ≤
      a * drift p V s - 2 * max (N-W s) 0 * drift p W s + K^2 := by
  have h : (∑ t ∈ neighbors s, step p s t * (a * V t + penalty N (W t))) ≤
      ∑ t ∈ neighbors s, (a * (step p s t * V t) +
        (penalty N (W s) + 2 * max (N-W s) 0 * W s + K^2) * step p s t -
        2 * max (N-W s) 0 * (step p s t * W t)) := by
    refine Finset.sum_le_sum fun t ht => ?_
    linarith only [mul_le_mul_of_nonneg_left (penalty_le N (W s) (W t) K (hb t ht)) (step_nn p s t)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, row] at h
  unfold drift
  linarith only [h]

/-- A nonnegative Foster function precludes an unbounded-above subharmonic
function with bounded jumps. No stationary distribution or moment assumption
is used: minimize `a V + (N-W)₊²` to within one unit, away from `F`. -/
theorem impossible (h : PositiveRecurrent p) (W : State → ℝ) (K : ℝ)
    (hu : ∀ M : ℝ, ∃ s, M < W s) (hd : ∀ s, 0 ≤ drift p W s)
    (hb : ∀ s, ∀ t ∈ neighbors s, (W t - W s)^2 ≤ K^2) : False := by
  obtain ⟨V,F,ε,he,hV,hF⟩ := h
  let a := (K^2 + 1) / ε
  have ha : 0 < a := by unfold a; positivity
  have heq : a * ε = K^2 + 1 := div_mul_cancel₀ _ he.ne'
  obtain ⟨s₀, h₀⟩ := hu ((∑ t ∈ F, |W t|) + 1)
  let N := W s₀ + a * V s₀ + 1
  let Z (t : State) := a * V t + penalty N (W t)
  have hN : 0 ≤ N - W s₀ := by
    unfold N
    linarith [mul_nonneg ha.le (hV s₀)]
  have hZ : BddBelow (Set.range Z) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact add_nonneg (mul_nonneg ha.le (hV t)) (sq_nonneg _)
  have hn : (Set.range Z).Nonempty := ⟨Z s₀, s₀, rfl⟩
  obtain ⟨_, ⟨s,rfl⟩,hs⟩ := exists_lt_of_csInf_lt hn (lt_add_one (sInf (Set.range Z)))
  have hmin (t : State) : sInf (Set.range Z) ≤ Z t := csInf_le hZ ⟨t,rfl⟩
  have hsF : s ∉ F := by
    intro hmem
    have hgap : W s + 1 ≤ W s₀ := by
      have hsum : |W s| ≤ ∑ t ∈ F, |W t| := Finset.single_le_sum
        (f := fun t => |W t|) (fun _ _ => abs_nonneg _) hmem
      linarith only [le_abs_self (W s), hsum, h₀]
    have hsq : (N-W s₀+1)^2 ≤ (max (N-W s) 0)^2 := by
      apply sq_le_sq' <;> linarith only [hgap, hN, le_max_left (N-W s) 0, le_max_right (N-W s) 0]
    have hlt : Z s < Z s₀ + 1 := by linarith only [hs, hmin s₀]
    unfold Z penalty at hlt
    rw [max_eq_left hN] at hlt
    have hNs : N-W s₀ = a * V s₀ + 1 := by unfold N; ring
    linarith only [hNs, hsq, hlt, mul_nonneg ha.le (hV s), mul_nonneg ha.le (hV s₀)]
  have hlo : -1 < drift p Z s := by
    have hsum : ∑ t ∈ neighbors s, step p s t * sInf (Set.range Z) ≤
        ∑ t ∈ neighbors s, step p s t * Z t :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hmin t) (step_nn p s t)
    rw [← Finset.sum_mul, row] at hsum
    unfold drift
    linarith only [hs, hsum]
  have hhi : drift p Z s ≤ -1 := by
    refine (combine p V W a N K s (hb s)).trans ?_
    have hv : drift p V s ≤ -ε := hF s hsF
    have hw := mul_nonneg (le_max_right (N-W s) 0) (hd s)
    linarith only [mul_le_mul_of_nonneg_left hv ha.le, heq, hw]
  exact (not_lt_of_ge hhi) hlo

/-! ## Three affine subharmonic tests on the original chain -/

def linear (c u v : ℝ) (s : State) : ℝ :=
  (c+u) * s.q1 + (c+v) * s.q2 + if s.busy then c else 0

theorem linear_jump (c u v : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (s t : State) (ht : t ∈ neighbors s) :
    (linear c u v t - linear c u v s)^2 ≤ (c+u+v)^2 := by
  rcases s with ⟨i,j,b⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at ht
  have hi : ((i-1 : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le i 1
  have hj : ((j-1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
  have hi' : (i : ℝ) ≤ ((i-1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show i ≤ i - 1 + 1 by omega)
  have hj' : (j : ℝ) ≤ ((j-1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show j ≤ j - 1 + 1 by omega)
  have hci : 0 ≤ c+u := by linarith
  have hcj : 0 ≤ c+v := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hi hci
  have h₂ := mul_le_mul_of_nonneg_left hj hcj
  have h₃ := mul_le_mul_of_nonneg_left hi' hci
  have h₄ := mul_le_mul_of_nonneg_left hj' hcj
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    simp only [linear, Nat.cast_add, Nat.cast_one, Bool.false_eq_true, ↓reduceIte] <;>
    apply sq_le_sq' <;> linarith only [hc, hu, hv, h₁, h₂, h₃, h₄]

theorem linear_idle (c u v : ℝ) (i j : ℕ) :
    drift p (linear c u v) ⟨i,j,false⟩ =
      p.lamTotal * c - act p.alpha1 i * u - act p.alpha2 j * v := by
  rw [idle]
  cases i <;> cases j <;> simp [linear, act] <;> ring

theorem linear_busy (c u v : ℝ) (i j : ℕ) :
    drift p (linear c u v) ⟨i,j,true⟩ =
      p.lamTotal * c + (p.lam1 + r₁ p i j) * u + (p.lam2 + r₂ p i j) * v - p.mu * c := by
  rw [busy]
  simp only [linear, Nat.cast_add, Nat.cast_one, Bool.false_eq_true, ↓reduceIte, Params.lamTotal]
  linarith only [congrArg (fun z => z * c) (route p i j).2.2]

theorem linear_test (h : PositiveRecurrent p) (c u v : ℝ) (hc : 0 < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hi : p.alpha1 * u + p.alpha2 * v ≤ p.lamTotal * c)
    (hb : ∀ i j, p.mu * c ≤
      p.lamTotal * c + (p.lam1 + r₁ p i j) * u + (p.lam2 + r₂ p i j) * v) : False := by
  apply impossible p h (linear c u v) (c+u+v) _ _ (linear_jump c u v hc hu hv)
  · intro M
    have hcu : 0 < c+u := by linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (M / (c+u))
    refine ⟨⟨n,0,false⟩, ?_⟩
    simpa [linear, mul_comm] using (div_lt_iff₀ hcu).mp hn
  · rintro ⟨i,j,b⟩
    cases b
    · rw [linear_idle]
      linarith only [hi, mul_le_mul_of_nonneg_right (act_bounds _ p.alpha1_pos i).2 hu,
        mul_le_mul_of_nonneg_right (act_bounds _ p.alpha2_pos j).2 hv]
    · rw [linear_busy]
      exact sub_nonneg.mpr (hb i j)

theorem necessary (h : PositiveRecurrent p) : CensoredCondition p := by
  have hL := Lpos p
  have hg : G p < 0 := by
    by_contra! hn
    refine linear_test p h (A p) p.lamTotal p.lamTotal (Apos p) hL.le hL.le ?_ ?_
    · unfold A; exact le_of_eq (by ring)
    · intro i j
      unfold G D at hn
      have hr := congrArg (fun z => z * p.lamTotal) (route p i j).2.2
      unfold A Params.lamTotal at hn hr ⊢
      linarith only [hn, hr]
  have h₁ : H₁ p < 0 := by
    by_contra! hn
    refine linear_test p h p.alpha1 p.lamTotal 0 p.alpha1_pos hL.le le_rfl ?_ ?_
    · exact le_of_eq (by ring)
    · intro i j
      unfold H₁ at hn
      linarith only [hn, mul_nonneg (route p i j).1 hL.le]
  have h₂ : H₂ p < 0 := by
    by_contra! hn
    refine linear_test p h p.alpha2 0 p.lamTotal p.alpha2_pos le_rfl hL.le ?_ ?_
    · exact le_of_eq (by ring)
    · intro i j
      unfold H₂ at hn
      linarith only [hn, mul_nonneg (route p i j).2.1 hL.le]
  rw [cases_iff]
  rcases lt_or_ge (G₁ p) 0 with h₁' | h₁'
  · rcases lt_or_ge (G₂ p) 0 with h₂' | h₂'
    · exact .inl ⟨h₁',h₂',hg⟩
    · exact .inr (.inr ⟨h₂',h₂⟩)
  · exact .inr (.inl ⟨h₁',h₁⟩)

/-! ## Sufficiency: choose weights for the three rate regimes -/

/-- The quadratic part is `D * (c * (x+y)^2 + u * x^2 + v * y^2)`.
`w` bounds both extra weights.  The axis constraints control idle drift
and the last three inequalities control busy drift on both cones. -/
structure Weights where
  c : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  hc : 0 ≤ c
  hu : 0 ≤ u
  hv : 0 ≤ v
  huw : u ≤ w
  hvw : v ≤ w
  axis₁ : c * p.lamTotal ≤ u * p.alpha1
  axis₂ : c * p.lamTotal ≤ v * p.alpha2
  slope₁ : c * G p + u * G₁ p < 0
  slope₂ : c * G p + v * G₂ p < 0
  diag : (c * G p + u * G₁ p) + (c * G p + v * G₂ p) + w * D p * p.lam0 < 0

theorem chooseWeights (h : CensoredCondition p) : Nonempty (Weights p) := by
  have h₁ := p.alpha1_pos
  have h₂ := p.alpha2_pos
  have hL := Lpos p
  have hD := Dpos p
  have hr := mul_pos hD p.lam0_pos
  have he := G_eq p
  have hp := mul_pos h₁ h₂
  have ha := Apos p
  have hv := mul_pos hL ha
  have ha₁ := mul_pos hL h₁
  have ha₂ := mul_pos hL h₂
  have hu₁ : p.lamTotal * p.alpha1 ≤ p.lamTotal * A p := by unfold A; linarith
  have hu₂ : p.lamTotal * p.alpha2 ≤ p.lamTotal * A p := by unfold A; linarith
  rw [cases_iff] at h
  rcases h with ⟨g₁,g₂,g⟩ | ⟨g₁,h₁'⟩ | ⟨g₂,h₂'⟩
  · exact ⟨⟨0,1,1,1, le_rfl, by norm_num, by norm_num, le_rfl, le_rfl,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
  · have ht : p.alpha1 * G p + p.lamTotal * G₁ p < 0 := by
      rw [← H₁_eq]
      exact mul_neg_of_pos_of_neg hD h₁'
    have g : G p < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (add_nonneg (mul_nonneg h₁.le hn) (mul_nonneg hL.le g₁))) ht
    have g₂ : G₂ p + D p * p.lam0 < 0 := by linarith only [he, g, g₁]
    have hb := add_neg (mul_neg_of_pos_of_neg hp g) (mul_neg_of_pos_of_neg hv g₂)
    have hx := mul_neg_of_pos_of_neg h₂ ht
    refine ⟨⟨p.alpha1*p.alpha2, p.lamTotal*p.alpha2, p.lamTotal*A p, p.lamTotal*A p,
      hp.le, ha₂.le, hv.le, hu₂, le_rfl, le_of_eq (by ring), ?_, ?_, ?_, ?_⟩⟩
    · linarith only [mul_le_mul_of_nonneg_right hu₁ h₂.le]
    · linarith only [hx]
    · linarith only [hb, mul_pos hv hr]
    · linarith only [hx, hb]
  · have ht : p.alpha2 * G p + p.lamTotal * G₂ p < 0 := by
      rw [← H₂_eq]
      exact mul_neg_of_pos_of_neg hD h₂'
    have g : G p < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (add_nonneg (mul_nonneg h₂.le hn) (mul_nonneg hL.le g₂))) ht
    have g₁ : G₁ p + D p * p.lam0 < 0 := by linarith only [he, g, g₂]
    have hb := add_neg (mul_neg_of_pos_of_neg hp g) (mul_neg_of_pos_of_neg hv g₁)
    have hx := mul_neg_of_pos_of_neg h₁ ht
    refine ⟨⟨p.alpha1*p.alpha2, p.lamTotal*A p, p.lamTotal*p.alpha1, p.lamTotal*A p,
      hp.le, hv.le, ha₁.le, le_rfl, hu₁, ?_, le_of_eq (by ring), ?_, ?_, ?_⟩⟩
    · linarith only [mul_le_mul_of_nonneg_right hu₂ h₁.le]
    · linarith only [hb, mul_pos hv hr]
    · linarith only [hx]
    · linarith only [hx, hb]

/-- A linear bound on each cone, with possibly positive drift in the shorter
coordinate.  The coefficient along the diagonal absorbs that entire term. -/
private theorem cone (a b d x y e : ℝ) (ha : a ≤ -e) (hb : b ≤ -e)
    (hd : a + b + d ≤ -(2*e)) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*x + b*y + d*min x y ≤ -e * (x+y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h), mul_le_mul_of_nonneg_right hd hx]
  · rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h), mul_le_mul_of_nonneg_right hd hy]

variable (q : Weights p)

def slope (i j : ℕ) : ℝ :=
  (q.c * G p + q.u * G₁ p) * i + (q.c * G p + q.v * G₂ p) * j +
    D p * (q.u * r₁ p i j * i + q.v * r₂ p i j * j)

private theorem smart_bound (i j : ℕ) :
    D p * (q.u * r₁ p i j * i + q.v * r₂ p i j * j) ≤
      q.w * D p * p.lam0 * min (i : ℝ) (j : ℝ) := by
  have hr := route p i j
  have h₁ : r₁ p i j * i = r₁ p i j * min (i : ℝ) (j : ℝ) := by
    rcases le_or_gt i j with h | h
    · rw [min_eq_left (by exact_mod_cast h)]
    · simp [r₁, h.not_gt, h.ne']
  have h₂ : r₂ p i j * j = r₂ p i j * min (i : ℝ) (j : ℝ) := by
    rcases le_or_gt j i with h | h
    · rw [min_eq_right (by exact_mod_cast h)]
    · simp [r₂, h.not_gt, h.ne]
  have hw : q.u * r₁ p i j + q.v * r₂ p i j ≤ q.w * p.lam0 := by
    linarith only [mul_le_mul_of_nonneg_right q.huw hr.1, mul_le_mul_of_nonneg_right q.hvw hr.2.1,
      congrArg (fun z => q.w * z) hr.2.2]
  rw [mul_assoc q.u, mul_assoc q.v, h₁, h₂]
  have hm : 0 ≤ min (i : ℝ) (j : ℝ) := le_min (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hm) (Dpos p).le]

theorem slope_bound : ∃ e : ℝ, 0 < e ∧ ∀ i j, slope p q i j ≤ -e * ((i : ℝ) + j) := by
  let a := q.c * G p + q.u * G₁ p
  let b := q.c * G p + q.v * G₂ p
  let d := q.w * D p * p.lam0
  have ha : a < 0 := q.slope₁
  have hb : b < 0 := q.slope₂
  have hd : a + b + d < 0 := q.diag
  let e := min (-a) (min (-b) (-(a+b+d)/2))
  have he : 0 < e := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have he₁ : e ≤ -a := min_le_left _ _
  have he₂ : e ≤ -b := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : e ≤ -(a+b+d)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e,he,fun i j => ?_⟩
  exact (add_le_add_right (smart_bound p q i j) _).trans
    (cone a b d i j e (by linarith) (by linarith) (by linarith) (by positivity) (by positivity))

/-! ## The Foster function for the original (uncensored) process -/

def X := q.c * A p + q.u * p.alpha1
def Y := q.c * A p + q.v * p.alpha2
def R := D p * (q.c+q.u) + 2 * X p q
def S := D p * (q.c+q.v) + 2 * Y p q
def K := (p.alpha1 * R p q + p.alpha2 * S p q + 1) / p.lamTotal

theorem X_nn : 0 ≤ X p q := add_nonneg (mul_nonneg q.hc (Apos p).le) (mul_nonneg q.hu p.alpha1_pos.le)
theorem Y_nn : 0 ≤ Y p q := add_nonneg (mul_nonneg q.hc (Apos p).le) (mul_nonneg q.hv p.alpha2_pos.le)
theorem R_nn : 0 ≤ R p q := add_nonneg (mul_nonneg (Dpos p).le (add_nonneg q.hc q.hu))
  (mul_nonneg (by norm_num) (X_nn p q))
theorem S_nn : 0 ≤ S p q := add_nonneg (mul_nonneg (Dpos p).le (add_nonneg q.hc q.hv))
  (mul_nonneg (by norm_num) (Y_nn p q))
theorem K_nn : 0 ≤ K p q := div_nonneg (add_nonneg
  (add_nonneg (mul_nonneg p.alpha1_pos.le (R_nn p q)) (mul_nonneg p.alpha2_pos.le (S_nn p q)))
  zero_le_one) (Lpos p).le

/-- The common quadratic term is corrected linearly when busy.  The fixed idle
premium `K` makes the idle drift strictly negative even on the axes. -/
def potential (x y : ℝ) (b : Bool) :=
  D p * (q.c * (x+y)^2 + q.u * x^2 + q.v * y^2) +
    if b then 2 * (X p q * x + Y p q * y) else K p q

def V (s : State) := potential p q s.q1 s.q2 s.busy

theorem V_nn (s : State) : 0 ≤ V p q s := by
  have hd := Dpos p
  have hc := q.hc
  have hu := q.hu
  have hv := q.hv
  have hx := X_nn p q
  have hy := Y_nn p q
  unfold V potential
  refine add_nonneg (by positivity) ?_
  split
  · positivity
  · exact K_nn p q

private theorem inc₁ (x y : ℝ) :
    potential p q (x+1) y true - potential p q x y true =
      2 * D p * ((q.c+q.u)*x + q.c*y) + R p q := by
  simp only [potential, R, ↓reduceIte]
  ring

private theorem inc₂ (x y : ℝ) :
    potential p q x (y+1) true - potential p q x y true =
      2 * D p * (q.c*x + (q.c+q.v)*y) + S p q := by
  simp only [potential, S, ↓reduceIte]
  ring

private theorem service (x y : ℝ) :
    potential p q x y false - potential p q x y true = K p q - 2 * (X p q*x + Y p q*y) := by
  simp only [potential, Bool.false_eq_true, ↓reduceIte]
  ring

theorem busy_eq (i j : ℕ) :
    drift p (V p q) ⟨i,j,true⟩ = 2 * slope p q i j +
      (p.lam1 + r₁ p i j) * R p q + (p.lam2 + r₂ p i j) * S p q + p.mu * K p q := by
  rw [busy]
  simp only [V, Nat.cast_add, Nat.cast_one, inc₁, inc₂, service]
  unfold slope X Y G G₁ G₂ Params.lamTotal
  have he := (route p i j).2.2
  linarith only [congrArg (fun z => 2 * D p * q.c * ((i : ℝ) + j) * z) he]

def B := p.lamTotal * (R p q + S p q) + p.mu * K p q

theorem busy_le (i j : ℕ) :
    drift p (V p q) ⟨i,j,true⟩ ≤ 2 * slope p q i j + B p q := by
  obtain ⟨h₁,h₂,he⟩ := route p i j
  have hb₁ : p.lam1 + r₁ p i j ≤ p.lamTotal := by
    unfold Params.lamTotal; linarith [p.lam2_pos]
  have hb₂ : p.lam2 + r₂ p i j ≤ p.lamTotal := by
    unfold Params.lamTotal; linarith [p.lam1_pos]
  rw [busy_eq]
  unfold B
  linarith only [mul_le_mul_of_nonneg_right hb₁ (R_nn p q), mul_le_mul_of_nonneg_right hb₂ (S_nn p q)]

/-! For idle drift the coefficient of `x` is nonpositive whenever `x > 0`:
its negative, after removing a factor 2, is `(α₂ - active₂) * (u α₁ - c λ)`.
The analogous identity for `y` also holds, including when the other orbit is empty. -/

private theorem idle_linear (i j : ℕ) :
    (p.lamTotal + act p.alpha1 i + act p.alpha2 j) * (X p q * i + Y p q * j) ≤
      D p * (act p.alpha1 i * ((q.c+q.u)*i + q.c*j) +
             act p.alpha2 j * (q.c*i + (q.c+q.v)*j)) := by
  have hx : (p.lamTotal + act p.alpha1 i + act p.alpha2 j) * X p q * i ≤
      D p * (act p.alpha1 i * (q.c+q.u) + act p.alpha2 j * q.c) * i := by
    by_cases hi : i = 0
    · simp [hi]
    · have he : act p.alpha1 i = p.alpha1 := by simp [act,hi]
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold X D A
      linarith only [mul_nonneg (sub_nonneg.mpr (act_bounds _ p.alpha2_pos j).2)
        (sub_nonneg.mpr q.axis₁)]
  have hy : (p.lamTotal + act p.alpha1 i + act p.alpha2 j) * Y p q * j ≤
      D p * (act p.alpha1 i * q.c + act p.alpha2 j * (q.c+q.v)) * j := by
    by_cases hj : j = 0
    · simp [hj]
    · have he : act p.alpha2 j = p.alpha2 := by simp [act,hj]
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold Y D A
      linarith only [mul_nonneg (sub_nonneg.mpr (act_bounds _ p.alpha1_pos i).2)
        (sub_nonneg.mpr q.axis₂)]
  linarith only [hx, hy]

private theorem dec₁ (i j : ℕ) :
    act p.alpha1 i * (V p q ⟨i-1,j,true⟩ - V p q ⟨i,j,false⟩) =
      act p.alpha1 i * (2 * (X p q * i + Y p q * j) - K p q -
      2 * D p * ((q.c+q.u)*i + q.c*j) + R p q - 4 * X p q) := by
  cases i with
  | zero => simp [act]
  | succ i =>
    simp only [V, potential, R, Nat.add_sub_cancel, Nat.cast_succ, Bool.false_eq_true, ↓reduceIte]
    ring

private theorem dec₂ (i j : ℕ) :
    act p.alpha2 j * (V p q ⟨i,j-1,true⟩ - V p q ⟨i,j,false⟩) =
      act p.alpha2 j * (2 * (X p q * i + Y p q * j) - K p q -
      2 * D p * (q.c*i + (q.c+q.v)*j) + S p q - 4 * Y p q) := by
  cases j with
  | zero => simp [act]
  | succ j =>
    simp only [V, potential, S, Nat.add_sub_cancel, Nat.cast_succ, Bool.false_eq_true, ↓reduceIte]
    ring

theorem idle_le (i j : ℕ) : drift p (V p q) ⟨i,j,false⟩ ≤ -1 := by
  rw [idle, dec₁, dec₂]
  have hf : V p q ⟨i,j,true⟩ - V p q ⟨i,j,false⟩ = 2 * (X p q * i + Y p q * j) - K p q := by
    rw [← neg_sub, V, V]
    dsimp only
    rw [service, neg_sub]
  rw [hf]
  have hk : K p q * p.lamTotal = p.alpha1 * R p q + p.alpha2 * S p q + 1 :=
    div_mul_cancel₀ _ (Lpos p).ne'
  obtain ⟨ha,ha'⟩ := act_bounds _ p.alpha1_pos i
  obtain ⟨hb,hb'⟩ := act_bounds _ p.alpha2_pos j
  linarith only [idle_linear p q i j, hk,
    mul_le_mul_of_nonneg_right ha' (R_nn p q), mul_le_mul_of_nonneg_right hb' (S_nn p q),
    mul_nonneg (add_nonneg ha hb) (K_nn p q), mul_nonneg ha (X_nn p q), mul_nonneg hb (Y_nn p q)]

def box (n : ℕ) : Finset State :=
  ((Finset.range n ×ˢ Finset.range n) ×ˢ ({false,true} : Finset Bool)).image
    (fun z => ⟨z.1.1,z.1.2,z.2⟩)

theorem outside (i j n : ℕ) (b : Bool) (h : (⟨i,j,b⟩ : State) ∉ box n) :
    (n : ℝ) ≤ (i : ℝ) + j := by
  have hn : n ≤ i + j := by
    by_contra! hn
    apply h
    refine Finset.mem_image.mpr ⟨((i,j),b), ?_, rfl⟩
    have hi : i < n := by omega
    have hj : j < n := by omega
    cases b <;> simp [hi,hj]
  exact_mod_cast hn

theorem sufficient (h : CensoredCondition p) : PositiveRecurrent p := by
  obtain ⟨q⟩ := chooseWeights p h
  obtain ⟨e,he,hs⟩ := slope_bound p q
  obtain ⟨n,hn⟩ := exists_nat_gt ((B p q + 1) / (2*e))
  have hp : 0 < 2*e := by positivity
  refine ⟨V p q,box n,1,zero_lt_one,V_nn p q,?_⟩
  rintro ⟨i,j,b⟩ hnot
  cases b
  · exact idle_le p q i j
  · change drift p (V p q) ⟨i,j,true⟩ ≤ -1
    have hlarge := (div_lt_iff₀ hp).mp hn
    have hxy := mul_le_mul_of_nonneg_right (outside i j n true hnot) hp.le
    linarith only [hlarge,hxy,hs i j,busy_le p q i j]

end
end BR.Queue

/-- Dimitriou's equivalence for all normalized positive rates. -/
theorem BR.solution : Boundless.Problems.Curated.GjsoqCensoredChainErgodicity.Goal := by
  intro p
  exact ⟨BR.Queue.necessary p, BR.Queue.sufficient p⟩
