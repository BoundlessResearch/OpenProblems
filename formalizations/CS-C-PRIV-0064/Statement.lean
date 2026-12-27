import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Open Problem CS-C-PRIV-0064:
Exact Instance Testing for Two-Class Hypotheses under Local Privacy.

Primary source:
- Pensia, Asadi, Jog, and Loh, "Simple Binary Hypothesis Testing under Local Differential
  Privacy and Communication Constraints" (https://arxiv.org/abs/2301.03566).

Conventions:
- Symmetric Bayes testing error `(1/2) * (Type I + Type II)` (equivalently
  `(1/2) * (1 - TV)` at the optimal test, within a factor of 2 of worst-case
  `max(Type I, Type II)`).
- Privacy parameter `ε > 0`, sample size `n : Nat` (at `n = 0`, the empty transcript
  yields `TV = 0` and testing error `1/2`).
- Protocols are one-access sequential (adaptive) `ε`-LDP protocols where channel `Q_i`
  may depend arbitrarily on prior released messages `(Y_0, ..., Y_{i-1})`.
-/

namespace Boundless.Curated.CS_C_PRIV_0064

noncomputable section

/-- A finite probability distribution on a finite type `α`. -/
structure FinPMF (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x, prob x = 1

/-- A Markov kernel from finite type `α` to finite type `β`. -/
structure MarkovKernel (α β : Type*) [Fintype α] [Fintype β] where
  k : α → β → ℝ
  nonneg : ∀ x y, 0 ≤ k x y
  sum_one : ∀ x, ∑ y, k x y = 1

/-- An `ε`-locally differentially private channel from `X` to `Y`. -/
def IsLDP {X Y : Type*} [Fintype X] [Fintype Y] (ε : ℝ) (Q : MarkovKernel X Y) : Prop :=
  ∀ x x' : X, ∀ y : Y, Q.k x y ≤ Real.exp ε * Q.k x' y

/-- Pushforward of a finite PMF through a Markov kernel. -/
def pushforward {α β : Type*} [Fintype α] [Fintype β]
    (K : MarkovKernel α β) (P : FinPMF α) : FinPMF β where
  prob y := ∑ x, P.prob x * K.k x y
  nonneg y := Finset.sum_nonneg (fun x _ => mul_nonneg (P.nonneg x) (K.nonneg x y))
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, K.sum_one, mul_one]
    exact P.sum_one

/-- Product PMF on `Fin n → α` from a sequence of finite PMFs. -/
def prodPMF {α : Type*} [Fintype α] (n : Nat) (Ps : Fin n → FinPMF α) : FinPMF (Fin n → α) where
  prob ys := ∏ i, (Ps i).prob (ys i)
  nonneg ys := Finset.prod_nonneg (fun i _ => (Ps i).nonneg (ys i))
  sum_one := by
    have h := (Fintype.prod_sum (fun (i : Fin n) (y : α) => (Ps i).prob y)).symm
    rw [h]
    apply Finset.prod_eq_one
    intro i _
    exact (Ps i).sum_one

/-- A one-access sequential (adaptive) `n`-round local protocol where user `i`'s channel
    may depend on the transcript of previous users' outputs `Fin i.val → Y`. -/
structure SeqProtocol (X Y : Type*) [Fintype X] [Fintype Y] (n : Nat) where
  channel : (i : Fin n) → (Fin i.val → Y) → MarkovKernel X Y

/-- A sequential protocol is `ε`-LDP iff every conditional channel is `ε`-LDP for every
    possible prior transcript. -/
def IsSeqLDP {X Y : Type*} [Fintype X] [Fintype Y] {n : Nat}
    (ε : ℝ) (P : SeqProtocol X Y n) : Prop :=
  ∀ (i : Fin n) (hist : Fin i.val → Y), IsLDP ε (P.channel i hist)

/-- Chain-rule transcript probability under a one-access sequential protocol `P` on i.i.d.
    samples from `D`. -/
def seqProb {X Y : Type*} [Fintype X] [Fintype Y] :
    (n : Nat) → SeqProtocol X Y n → FinPMF X → (Fin n → Y) → ℝ
  | 0, _, _, _ => 1
  | n + 1, P, D, ys =>
      let init : Fin n → Y := fun j => ys j.castSucc
      let prevP : SeqProtocol X Y n :=
        { channel := fun i hist => P.channel i.castSucc hist }
      seqProb n prevP D init *
        (pushforward (P.channel (Fin.last n) init) D).prob (ys (Fin.last n))

private theorem seqProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y] :
    ∀ (n : Nat) (P : SeqProtocol X Y n) (D : FinPMF X) (ys : Fin n → Y),
      0 ≤ seqProb n P D ys
  | 0, _, _, _ => by simp [seqProb]
  | n + 1, P, D, ys =>
      mul_nonneg (seqProb_nonneg n _ D _)
        ((pushforward (P.channel (Fin.last n) _) D).nonneg _)

private theorem seqProb_sum_one {X Y : Type*} [Fintype X] [Fintype Y] :
    ∀ (n : Nat) (P : SeqProtocol X Y n) (D : FinPMF X),
      ∑ ys : Fin n → Y, seqProb n P D ys = 1
  | 0, _, _ => by simp [seqProb]
  | n + 1, P, D => by
      let e : (Fin (n + 1) → Y) ≃ (Fin n → Y) × Y :=
        { toFun := fun ys => (fun j => ys j.castSucc, ys (Fin.last n))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun ys => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp
          right_inv := fun p => by
            ext i
            · simp
            · simp }
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type]
      simp_rw [e, seqProb, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [← Finset.mul_sum]
      have hlast : ∀ init : Fin n → Y,
          ∑ y : Y, (pushforward (P.channel (Fin.last n) init) D).prob y = 1 :=
        fun init => (pushforward (P.channel (Fin.last n) init) D).sum_one
      simp_rw [hlast, mul_one]
      exact seqProb_sum_one n { channel := fun i hist => P.channel i.castSucc hist } D

/-- Transcript distribution of a one-access sequential protocol `P` on `n` i.i.d. samples from `D`. -/
def seqTranscriptPMF {X Y : Type*} [Fintype X] [Fintype Y] {n : Nat}
    (P : SeqProtocol X Y n) (D : FinPMF X) : FinPMF (Fin n → Y) where
  prob := seqProb n P D
  nonneg := seqProb_nonneg n P D
  sum_one := seqProb_sum_one n P D

/-- Total variation distance between two finite PMFs. -/
def tvDist {α : Type*} [Fintype α] (P Q : FinPMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |P.prob x - Q.prob x|

/-- Two public hypotheses sharing conditional laws `P_A`, `P_B` on disjoint classes
    defined by `inA : X → Bool`, with class-A probabilities `p0`, `p1 ∈ [0, 1]`. -/
structure TwoClassHypotheses (X : Type*) [Fintype X] where
  inA : X → Bool
  P_A : FinPMF X
  P_B : FinPMF X
  supp_A : ∀ x, inA x = false → P_A.prob x = 0
  supp_B : ∀ x, inA x = true → P_B.prob x = 0
  p0 : ℝ
  p1 : ℝ
  p0_nonneg : 0 ≤ p0
  p0_le_one : p0 ≤ 1
  p1_nonneg : 0 ≤ p1
  p1_le_one : p1 ≤ 1

/-- Mixture distribution `p * P_A + (1 - p) * P_B`. -/
def mixturePMF {X : Type*} [Fintype X] (H : TwoClassHypotheses X)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinPMF X where
  prob x := p * H.P_A.prob x + (1 - p) * H.P_B.prob x
  nonneg x := add_nonneg (mul_nonneg hp0 (H.P_A.nonneg x))
    (mul_nonneg (by linarith) (H.P_B.nonneg x))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, H.P_A.sum_one, H.P_B.sum_one]
    ring

/-- Hypothesis 0 and Hypothesis 1 distributions. -/
def H0 {X : Type*} [Fintype X] (H : TwoClassHypotheses X) : FinPMF X :=
  mixturePMF H H.p0 H.p0_nonneg H.p0_le_one

def H1 {X : Type*} [Fintype X] (H : TwoClassHypotheses X) : FinPMF X :=
  mixturePMF H H.p1 H.p1_nonneg H.p1_le_one

/-- Binary randomized response retention probability `q_ε = e^ε / (e^ε + 1)`. -/
noncomputable def rrKeep (ε : ℝ) : ℝ := Real.exp ε / (Real.exp ε + 1)

/-- Effective Bernoulli parameter `r(ε, p) = q_ε * p + (1 - q_ε) * (1 - p)`. -/
noncomputable def rrBernParam (ε p : ℝ) : ℝ :=
  rrKeep ε * p + (1 - rrKeep ε) * (1 - p)

private theorem rrKeep_pos (ε : ℝ) : 0 < rrKeep ε := by
  unfold rrKeep
  have he : 0 < Real.exp ε := Real.exp_pos ε
  positivity

private theorem rrKeep_lt_one (ε : ℝ) : rrKeep ε < 1 := by
  unfold rrKeep
  have he : 0 < Real.exp ε := Real.exp_pos ε
  rw [div_lt_one (by linarith)]
  linarith

/-- Bernoulli PMF on `Bool` with `prob true = r`, `prob false = 1 - r`. -/
def bernPMF (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : FinPMF Bool where
  prob b := if b then r else 1 - r
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

private theorem rrBernParam_nonneg (ε p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ rrBernParam ε p := by
  unfold rrBernParam
  have h1 : 0 < rrKeep ε := rrKeep_pos ε
  have h2 : rrKeep ε < 1 := rrKeep_lt_one ε
  nlinarith

private theorem rrBernParam_le_one (ε p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rrBernParam ε p ≤ 1 := by
  unfold rrBernParam
  have h1 : 0 < rrKeep ε := rrKeep_pos ε
  have h2 : rrKeep ε < 1 := rrKeep_lt_one ε
  nlinarith

/-- Binary randomized response channel applied to the class indicator `inA`. -/
noncomputable def rrChannel {X : Type*} [Fintype X] (ε : ℝ) (inA : X → Bool) :
    MarkovKernel X Bool where
  k x b := if b = inA x then rrKeep ε else 1 - rrKeep ε
  nonneg x b := by
    have h1 : 0 < rrKeep ε := rrKeep_pos ε
    have h2 : rrKeep ε < 1 := rrKeep_lt_one ε
    split_ifs <;> linarith
  sum_one x := by
    cases hx : inA x <;> simp

/-- Symmetric Bayes testing error `(1/2) * (Type I + Type II)` of a randomized test
    `φ : α → ℝ` (`0 ≤ φ ≤ 1`) between `P0` and `P1`. -/
def testError {α : Type*} [Fintype α] (P0 P1 : FinPMF α) (φ : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ y, P0.prob y * φ y + ∑ y, P1.prob y * (1 - φ y))

/-- Exact statement of `CS-C-PRIV-0064`:
    1. Exact finite minimax testing error under one-access sequential (adaptive) `ε`-LDP:
       for every `n : Nat`, `ε > 0`, and two-class hypothesis pair `H`, binary randomized
       response `rrChannel ε H.inA` is `ε`-LDP and achieves symmetric Bayes testing error
       `(1/2) * (1 - TV(Bern(r0)^⊗n, Bern(r1)^⊗n))`, and every one-access sequential `ε`-LDP
       protocol `P` and test `φ ∈ [0, 1]` incurs testing error at least this quantity.
    2. All-budget rare-event sample complexity: there exist universal constants `c1, c2 > 0`
       such that for every rare-event instance (`p0 = 0`, `0 < p1 = τ ≤ 1/2`) and all `ε > 0`,
       with `q = 1 / (exp ε + 1)` and `lam = (exp ε - 1) / (exp ε + 1)`, the minimax sample
       complexity for testing error `≤ 1/3` scales as `(q + lam * τ) / (lam^2 * τ^2)`. -/
def OpenProblem : Prop :=
  (∀ {X : Type} [Fintype X] (H : TwoClassHypotheses X) (n : Nat) (ε : ℝ), 0 < ε →
    let B0 : FinPMF (Fin n → Bool) := prodPMF n (fun _ =>
      bernPMF (rrBernParam ε H.p0) (rrBernParam_nonneg ε H.p0 H.p0_nonneg H.p0_le_one)
        (rrBernParam_le_one ε H.p0 H.p0_nonneg H.p0_le_one))
    let B1 : FinPMF (Fin n → Bool) := prodPMF n (fun _ =>
      bernPMF (rrBernParam ε H.p1) (rrBernParam_nonneg ε H.p1 H.p1_nonneg H.p1_le_one)
        (rrBernParam_le_one ε H.p1 H.p1_nonneg H.p1_le_one))
    (IsLDP ε (rrChannel ε H.inA) ∧
      ∃ φ : (Fin n → Bool) → ℝ, (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
        testError (prodPMF n (fun _ => pushforward (rrChannel ε H.inA) (H0 H)))
                  (prodPMF n (fun _ => pushforward (rrChannel ε H.inA) (H1 H))) φ =
          (1 / 2 : ℝ) * (1 - tvDist B0 B1)) ∧
    (∀ {Y : Type} [Fintype Y] (P : SeqProtocol X Y n),
      IsSeqLDP ε P →
      ∀ φ : (Fin n → Y) → ℝ, (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
        (1 / 2 : ℝ) * (1 - tvDist B0 B1) ≤
          testError (seqTranscriptPMF P (H0 H)) (seqTranscriptPMF P (H1 H)) φ)) ∧
  (∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
    ∀ {X : Type} [Fintype X] (H : TwoClassHypotheses X) (ε : ℝ),
      0 < ε → H.p0 = 0 → 0 < H.p1 → H.p1 ≤ 1 / 2 →
      let τ : ℝ := H.p1
      let q : ℝ := 1 / (Real.exp ε + 1)
      let lam : ℝ := (Real.exp ε - 1) / (Real.exp ε + 1)
      let Nstar : ℝ := (q + lam * τ) / (lam ^ 2 * τ ^ 2)
      (∀ n : Nat, c2 * Nstar ≤ (n : ℝ) →
        ∃ φ : (Fin n → Bool) → ℝ, (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
          testError (prodPMF n (fun _ => pushforward (rrChannel ε H.inA) (H0 H)))
                    (prodPMF n (fun _ => pushforward (rrChannel ε H.inA) (H1 H))) φ ≤ 1 / 3) ∧
      (∀ n : Nat, (n : ℝ) ≤ c1 * Nstar →
        ∀ {Y : Type} [Fintype Y] (P : SeqProtocol X Y n),
          IsSeqLDP ε P →
          ∀ φ : (Fin n → Y) → ℝ, (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
            1 / 3 ≤ testError (seqTranscriptPMF P (H0 H)) (seqTranscriptPMF P (H1 H)) φ))

end

end Boundless.Curated.CS_C_PRIV_0064
