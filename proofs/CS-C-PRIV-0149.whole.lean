import Boundless.Problems.Curated.SuperExponentialSequentialFullLdpSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Boundless.Problems.Curated.SuperExponentialSequentialFullLdpSeparation

/-
CS-C-PRIV-0149. Negative answer to the finite relation question from
Joseph, Mao and Roth, Exponential Separations in Local Differential
Privacy, SODA 2020, arXiv:1907.00813v3, concluding question 2.
Operator: ShaoweiWangGZHU. AI assistance: OpenAI ChatGPT / Codex (GPT-6).
Original statement and repository license: BoundlessResearch/OpenProblems.

Draw a transcript on constant data. Each fresh user privately tests its
likelihood factor. Conditioning on all tests accepting exactly restores
the original joint law. Repeat in disjoint blocks and use the first hit.
-/
namespace Simulation
noncomputable section
variable {P : Task} {n T m s : ℕ} {ε : ℝ}

theorem chain (f : (r : Fin T) → (Fin r.val → Fin m) → FinDist (Fin m)) :
    ∑ t : Fin T → Fin m, ∏ r, (f r (histPrefix t r)).pmf (t r) = 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (T+1) => Fin m)).sum_comp, Fintype.sum_prod_type,
      sum_comm, ← ih (fun r => f r.castSucc)]
    refine sum_congr rfl fun t _ => ?_
    let h : Fin (Fin.last T).val → Fin m := t
    conv => rhs; rw [← mul_one (∏ _, _), ← (f (Fin.last T) h).sum_one, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_castSucc]
    change (∏ r : Fin T, (f r.castSucc (histPrefix (Fin.snoc (α := fun _ => Fin m) t a) r.castSucc)).pmf
      (Fin.snoc (α := fun _ => Fin m) t a r.castSucc)) * (f (Fin.last T) (histPrefix (Fin.snoc (α := fun _ => Fin m) t a) (Fin.last T))).pmf
        (Fin.snoc (α := fun _ => Fin m) t a (Fin.last T)) = _
    have hh : histPrefix (Fin.snoc (α := fun _ => Fin m) t a) (Fin.last T) = h := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => Fin m) a t j
    rw [hh, Fin.snoc_last]
    congr 1
    refine prod_congr rfl fun r _ => ?_
    have hr : histPrefix (Fin.snoc (α := fun _ => Fin m) t a) r.castSucc = histPrefix t r := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => Fin m) a t ⟨j.val, Nat.lt_trans j.isLt r.isLt⟩
    rw [hr, Fin.snoc_castSucc]

variable (A : FullProtocol (Datum P) n T m)

theorem nn (u : Fin n) (d : Datum P) (t : Fin T → Fin m) : 0 ≤ A.userLik u d t := by
  apply prod_nonneg
  intro r _
  split
  · apply FinDist.nonneg
  · exact zero_le_one

theorem norm (d : Fin n → Datum P) :
    ∑ t : Fin T → Fin m, ∏ u, A.userLik u (d u) t = 1 := by
  rw [← chain (fun r h => A.rand r h (d (A.who r h)))]
  refine sum_congr rfl fun t _ => ?_
  unfold FullProtocol.userLik
  rw [prod_comm]
  simp [prod_ite_eq]

def pair (x : Fin P.a) (y : Fin P.b) (i : Fin 2) : Datum P :=
  if i = 0 then .inl x else .inr y

theorem total (x : Fin P.a) (y : Fin P.b) : ∑ t, A.prob x y t = 1 := by
  have e (t : Fin T → Fin m) : A.prob x y t =
      (1/2 : ℝ)^n * ∑ b : Fin n → Fin 2, ∏ u, A.userLik u (pair x y (b u)) t := by
    rw [← Fintype.prod_sum (fun u i => A.userLik u (pair x y i) t)]
    simp [FullProtocol.prob, prod_mul_distrib, Fin.sum_univ_two, pair]
  simp_rw [e]
  rw [← mul_sum, sum_comm]
  have h (b : Fin n → Fin 2) := norm A (fun u => pair x y (b u))
  simp_rw [h]
  simp

end
end Simulation

namespace Simulation
noncomputable section
variable {P : Task} {n T m s : ℕ} {ε : ℝ}

variable (A : FullProtocol (Datum P) n T m) (d₀ : Datum P)
  (hp : A.Private ε) (he : ε ≤ 1)

def yes (t : Fin T → Fin m) (u : Fin n) (d : Datum P) :=
  A.userLik u d t / (8 * A.userLik u d₀ t)

include hp he in
theorem small (t : Fin T → Fin m) (u : Fin n) (d : Datum P) :
    yes A d₀ t u d ≤ 1/2 := by
  unfold yes
  rcases (nn A u d₀ t).eq_or_lt with h | h
  · simp [← h]
  apply (div_le_iff₀ (by positivity)).mpr
  have hE : Real.exp ε ≤ 4 := by linarith [Real.exp_le_exp.mpr he, Real.exp_one_lt_d9]
  linarith [hp u d d₀ t, mul_le_mul_of_nonneg_right hE h.le]

include hp he in
def coin (t : Fin T → Fin m) (u : Fin n) (d : Datum P) : FinDist (Fin 2) where
  pmf i := if i = 0 then yes A d₀ t u d else 1 - yes A d₀ t u d
  nonneg i := by
    split
    · exact div_nonneg (nn A u d t) (mul_nonneg (by norm_num) (nn A u d₀ t))
    · linarith [small A d₀ hp he t u d]
  sum_one := by simp [Fin.sum_univ_two]

include hp in
theorem ratio (t : Fin T → Fin m) (u : Fin n) (d d' : Datum P) :
    yes A d₀ t u d ≤ Real.exp ε * yes A d₀ t u d' := by
  unfold yes
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hp u d d' t) (mul_nonneg (by norm_num) (nn A u d₀ t))

theorem priv (hl : 0 < ε) (t : Fin T → Fin m) (u : Fin n) (d d' : Datum P) (i : Fin 2) :
    (coin A d₀ hp he t u d).pmf i ≤ Real.exp ε * (coin A d₀ hp he t u d').pmf i := by
  simp only [coin]
  split
  · exact ratio A d₀ hp t u d d'
  · have h : 1 ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
    have hs := small A d₀ hp he t u d'
    have h' := ratio A d₀ hp t u d' d
    by_cases c : yes A d₀ t u d ≤ 1/2
    · nlinarith [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 1 - yes A d₀ t u d - yes A d₀ t u d' by linarith)]
    · linarith [small A d₀ hp he t u d]

include hp in
theorem cancel (t : Fin T → Fin m) (u : Fin n) (d : Datum P) :
    A.userLik u d₀ t * yes A d₀ t u d = (1/8) * A.userLik u d t := by
  unfold yes
  rcases (nn A u d₀ t).eq_or_lt with h | h
  · have h' := hp u d d₀ t
    rw [← h, mul_zero] at h'
    rw [← h, le_antisymm h' (nn A u d t)]
    ring
  field_simp

end
end Simulation

namespace Simulation
noncomputable section
variable {P : Task} {n T m s : ℕ} {ε : ℝ}

variable {S : Type} [Fintype S]

structure Block (P : Task) (n : ℕ) (ε : ℝ) (S : Type) [Fintype S] where
  seed : FinDist S
  send : S → Fin n → Datum P → FinDist (Fin 2)
  readout : S → Fin P.c
  dp : ∀ a i d d' j, (send a i d).pmf j ≤ Real.exp ε * (send a i d').pmf j

abbrev Ω (S : Type) (n : ℕ) := S × (Fin n → Fin 2)

variable (B : Block P n ε S) (x : Fin P.a) (y : Fin P.b)

def bit (a : S) (i : Fin n) (j : Fin 2) : ℝ :=
  1/2 * ((B.send a i (.inl x)).pmf j + (B.send a i (.inr y)).pmf j)

def wt (z : Ω S n) := B.seed.pmf z.1 * ∏ i, bit B x y z.1 i (z.2 i)

theorem wtNN (z : Ω S n) : 0 ≤ wt B x y z := by
  exact mul_nonneg (B.seed.nonneg _) (prod_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (add_nonneg (FinDist.nonneg _ _) (FinDist.nonneg _ _)))

theorem wtSum : ∑ z, wt B x y z = 1 := by
  rw [Fintype.sum_prod_type, ← B.seed.sum_one]
  refine sum_congr rfl fun a _ => ?_
  change (∑ v : Fin n → Fin 2, B.seed.pmf a * ∏ i, bit B x y a i (v i)) = _
  rw [← mul_sum, ← Fintype.prod_sum (bit B x y a)]
  have h (i : Fin n) : ∑ j, bit B x y a i j = 1 := by
    unfold bit
    rw [← mul_sum, sum_add_distrib, FinDist.sum_one, FinDist.sum_one]
    norm_num
  simp [h]

def block (seed : FinDist (Fin s)) (A : Fin s → FullProtocol (Datum P) n T m)
    (out : Fin s → (Fin T → Fin m) → Fin P.c) (d₀ : Datum P)
    (hp : ∀ σ, (A σ).Private ε) (he : ε ≤ 1) (hl : 0 < ε) :
    Block P n ε (Fin s × (Fin T → Fin m)) where
  seed := {
    pmf := fun z => seed.pmf z.1 * ∏ i, (A z.1).userLik i d₀ z.2
    nonneg := fun z => mul_nonneg (seed.nonneg _) (prod_nonneg fun _ _ => nn _ _ _ _)
    sum_one := by
      rw [Fintype.sum_prod_type, ← seed.sum_one]
      refine sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← mul_sum, norm (A a) (fun _ => d₀), mul_one] }
  send z := coin (A z.1) d₀ (hp z.1) he z.2
  readout z := out z.1 z.2
  dp z := priv (A z.1) d₀ (hp z.1) he hl z.2

theorem accept (seed : FinDist (Fin s)) (A : Fin s → FullProtocol (Datum P) n T m)
    (out : Fin s → (Fin T → Fin m) → Fin P.c) (d₀ : Datum P)
    (hp : ∀ σ, (A σ).Private ε) (he : ε ≤ 1) (hl : 0 < ε) (a : Fin s) (t : Fin T → Fin m) :
    wt (block seed A out d₀ hp he hl) x y ((a,t),0) =
      (1/8 : ℝ)^n * (seed.pmf a * (A a).prob x y t) := by
  simp only [wt, block, bit, coin, Pi.zero_apply, ite_true, FullProtocol.prob]
  rw [mul_assoc, ← prod_mul_distrib, mul_left_comm]
  congr 1
  rw [show (1/8 : ℝ)^n = ∏ _i : Fin n, (1/8 : ℝ) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  linarith only [cancel (A a) d₀ (hp a) t i (.inl x), cancel (A a) d₀ (hp a) t i (.inr y)]

end
end Simulation

namespace Simulation
noncomputable section
variable {P : Task} {n T m s : ℕ} {ε : ℝ}

variable {S : Type} [Fintype S] (B : Block P n ε S) (x : Fin P.a) (y : Fin P.b)

def select (b : Fin P.c) : (L : ℕ) → (Fin L → Ω S n) → Fin P.c
  | 0, _ => b
  | L+1, v => if (v 0).2 = 0 then B.readout (v 0).1 else select b L (fun i => v i.succ)

def loss (a : Fin P.c) : ℝ := if P.rel x y a then 0 else 1

def risk (b : Fin P.c) (L : ℕ) : ℝ :=
  ∑ v : Fin L → Ω S n, (∏ i, wt B x y (v i)) * loss x y (select B b L v)

theorem many (b : Fin P.c) (p : ℝ) (hp : p ≤ 1)
    (ha : ∑ a, wt B x y (a,0) = p)
    (hb : ∑ a, wt B x y (a,0) * loss x y (B.readout a) ≤ p * (1/4)) (L : ℕ) :
    risk B x y b L ≤ 1/4 + (1-p)^L := by
  induction L with
  | zero =>
    cases h : P.rel x y b <;> norm_num [risk, select, loss, h]
  | succ L ih =>
    let W := wt B x y
    let V (v : Fin L → Ω S n) := ∏ i, W (v i)
    let R (v : Fin L → Ω S n) := loss x y (select B b L v)
    let Q := ∑ a, W (a,0) * loss x y (B.readout a)
    have hv : ∑ v, V v = 1 := by
      unfold V
      rw [← Fintype.prod_sum (fun _ : Fin L => W)]
      simp [W, wtSum]
    have step (v : Fin L → Ω S n) :
        (∑ z : Ω S n, (∏ i, W ((Fin.consEquiv (fun _ : Fin (L+1) => Ω S n)) (z,v) i)) *
          loss x y (select B b (L+1) ((Fin.consEquiv (fun _ => Ω S n)) (z,v)))) =
          V v * Q + (1-p) * (V v * R v) := by
      have e (z : Ω S n) :
          (∏ i, W ((Fin.consEquiv (fun _ : Fin (L+1) => Ω S n)) (z,v) i)) *
          loss x y (select B b (L+1) ((Fin.consEquiv (fun _ => Ω S n)) (z,v))) =
          W z * (V v * R v) + V v * (if z.2 = 0 then
            W z * loss x y (B.readout z.1) - W z * R v else 0) := by
        simp only [Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
          Fin.cons_succ, select, V, R]
        split <;> ring
      simp_rw [e]
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, show ∑ z, W z = 1 from wtSum B x y,
        Fintype.sum_prod_type]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rw [sum_sub_distrib, ← sum_mul, show ∑ a, W (a,0) = p from ha]
      unfold Q
      ring
    unfold risk
    rw [← (Fin.consEquiv (fun _ : Fin (L+1) => Ω S n)).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    change (∑ v : Fin L → Ω S n, ∑ z : Ω S n,
      (∏ i, W ((Fin.consEquiv (fun _ : Fin (L+1) => Ω S n)) (z,v) i)) *
       loss x y (select B b (L+1) ((Fin.consEquiv (fun _ => Ω S n)) (z,v)))) ≤ _
    simp_rw [step]
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, hv, one_mul, pow_succ]
    change Q + (1-p) * risk B x y b L ≤ _
    have hq : Q ≤ p * (1/4) := hb
    linarith only [hq, mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp)]

end
end Simulation

namespace Simulation
noncomputable section
variable {P : Task} {n T m s : ℕ} {ε : ℝ}

variable {S : Type} [Fintype S] (B : Block P n ε S) (L : ℕ)

def join (S : Type) (L n : ℕ) :
    ((Fin L → S) × (Fin (L*n) → Fin 2)) ≃ (Fin L → Ω S n) where
  toFun z i := (z.1 i, fun j => z.2 (finProdFinEquiv (i,j)))
  invFun v := (fun i => (v i).1, fun u =>
    (v (finProdFinEquiv.symm u).1).2 (finProdFinEquiv.symm u).2)
  left_inv z := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv v := by simp

def flat (a : Fin L → S) : SeqProtocol (Datum P) (L*n) 2 where
  rand u _ := B.send (a (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2

theorem flatten (x : Fin P.a) (y : Fin P.b) (b : Fin P.c)
    (a : Fin L → S) (t : Fin (L*n) → Fin 2) :
    (∏ i, B.seed.pmf (a i)) * (if P.rel x y (select B b L (join S L n (a,t))) then 0
      else (flat B L a).prob x y t) =
    (∏ i, wt B x y (join S L n (a,t) i)) * loss x y (select B b L (join S L n (a,t))) := by
  unfold loss
  split
  · simp
  rw [mul_one]
  unfold SeqProtocol.prob
  rw [← (finProdFinEquiv (m := L) (n := n)).prod_comp, Fintype.prod_prod_type,
    ← prod_mul_distrib]
  simp only [flat, wt, bit, join, Equiv.symm_apply_apply, Equiv.coe_fn_mk]

theorem implement (b : Fin P.c) (h : ∀ x y, risk B x y b L ≤ 1/3) :
    SeqSolves P ε (1/3) (L*n) := by
  classical
  let e := Fintype.equivFin (Fin L → S)
  let seed : FinDist (Fin (Fintype.card (Fin L → S))) := {
    pmf := fun σ => ∏ i, B.seed.pmf (e.symm σ i)
    nonneg := fun σ => prod_nonneg fun _ _ => B.seed.nonneg _
    sum_one := by
      rw [e.symm.sum_comp (fun a => ∏ i, B.seed.pmf (a i)),
        ← Fintype.prod_sum (fun _ : Fin L => B.seed.pmf)]
      simp [B.seed.sum_one] }
  refine ⟨2, _, seed, fun σ => flat B L (e.symm σ),
    fun σ t => select B b L (join S L n (e.symm σ,t)), ?_, ?_⟩
  · intro σ i _ d d' j
    exact B.dp _ _ _ _ _
  intro x y
  apply le_trans _ (h x y)
  unfold risk
  rw [← (join S L n).sum_comp, Fintype.sum_prod_type, ← e.sum_comp]
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  simp only [seed, Equiv.symm_apply_apply, mul_sum]
  exact sum_congr rfl fun t _ => flatten B L x y b a t

end
end Simulation

namespace Simulation
noncomputable section
variable {P : Task} {n T m s : ℕ} {ε : ℝ}

theorem miss (n : ℕ) : (1 - (1/8 : ℝ)^n)^(12*8^n : ℕ) ≤ 1/12 := by
  let p := (1/8 : ℝ)^n
  let L := (12*8^n : ℕ)
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hL : (L : ℝ) * p = 12 := by
    unfold L p
    push_cast
    rw [mul_assoc, ← mul_pow]
    norm_num
  have hx := one_add_mul_le_pow (a := p) (by linarith) L
  have h1 : (1-p)^L * (1+p)^L ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg p])
  change (1-p)^L ≤ _
  linarith [mul_le_mul_of_nonneg_left (show 12 ≤ (1+p)^L by linarith)
    (pow_nonneg (sub_nonneg.mpr hq) L)]

theorem cost (n : ℕ) : ((12*8^n*n : ℕ) : ℝ) ≤ Real.exp (21 * n) := by
  by_cases hz : n = 0
  · simp [hz]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have h₁ : (12 : ℝ) ≤ Real.exp (12*n) := by linarith [Real.add_one_le_exp (12*n)]
  have h₂ : (8 : ℝ)^n ≤ Real.exp (n*8) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 8]) n
  have h₃ : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
  push_cast
  rw [show (21:ℝ) * n = 12*n+n*8+n by ring, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)

theorem simulate (hl : 0 < ε) (he : ε ≤ 1) (h : FullSolves P ε (1/4) n) :
    ∃ N : ℕ, (N : ℝ) ≤ Real.exp (21*n) ∧ SeqSolves P ε (1/3) N := by
  classical
  obtain ⟨T,m,s,seed,A,out,hp,err⟩ := h
  cases isEmpty_or_nonempty (Datum P) with
  | inl h0 =>
    refine ⟨1, ?_, 0, s, seed, fun _ => ⟨fun _ _ d => isEmptyElim d⟩,
      fun _ t => Fin.elim0 (t 0), fun _ _ _ d => isEmptyElim d, fun x => ?_⟩
    · push_cast
      linarith [Real.add_one_le_exp (21*n), Nat.cast_nonneg (α := ℝ) n]
    · exact isEmptyElim (Sum.inl x : Datum P)
  | inr h0 =>
    let d₀ := h0.some
    let B := block seed A out d₀ hp he hl
    have hS : Nonempty (Fin s × (Fin T → Fin m)) := by
      by_contra! hn
      have hh := B.seed.sum_one
      simp at hh
    let b := B.readout hS.some
    refine ⟨_, cost n, implement B _ b ?_⟩
    intro x y
    apply le_trans (many B x y b ((1/8:ℝ)^n) (pow_le_one₀ (by norm_num) (by norm_num)) ?_ ?_ _)
    · linarith [miss n]
    · rw [Fintype.sum_prod_type]
      dsimp only [B]
      simp_rw [accept, ← mul_sum, total, mul_one, seed.sum_one, mul_one]
    · rw [Fintype.sum_prod_type]
      apply le_trans _ (mul_le_mul_of_nonneg_left (err x y) (pow_nonneg (by norm_num) n))
      rw [mul_sum]
      refine le_of_eq (sum_congr rfl fun a _ => ?_)
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      dsimp only [B]
      rw [accept]
      cases ht : P.rel x y (out a t) <;> simp [loss,block,ht]

end
end Simulation

theorem BR.solution : ¬ (Boundless.Problems.Curated.SuperExponentialSequentialFullLdpSeparation.Goal) := by
  rintro ⟨ε, P, n, hl, he, full, gap⟩
  obtain ⟨k, hk⟩ := gap 21 (by norm_num)
  obtain ⟨N, cost, sol⟩ := Simulation.simulate hl he (full k)
  exact hk k le_rfl N cost sol
