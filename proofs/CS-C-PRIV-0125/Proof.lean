import Boundless.Problems.Curated.InteractiveLDPParityLearning
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

-- Fourier

open scoped BigOperators
open Finset
namespace Boundless.Problems.Curated.InteractiveLDPParityLearning
noncomputable section
abbrev Cube (d : ℕ) := Fin d → Bool

theorem cube_card (d : ℕ) : Fintype.card (Cube d) = 2 ^ d := by
  simp [Cube, Fintype.card_fun]

def chi {d : ℕ} (s x : Cube d) : ℝ :=
  ∏ i, if s i && x i then (-1 : ℝ) else 1

theorem chi_parity {d : ℕ} (s x : Cube d) :
    chi s x = if parity s x then -1 else 1 := by
  classical
  unfold chi parity
  rw [← Finset.prod_filter, Finset.prod_const, neg_one_pow_eq_ite]
  simp only [beq_iff_eq, Nat.even_iff]
  split_ifs <;> first | rfl | omega

theorem chi_orthog {d : ℕ} (x y : Cube d) :
    ∑ s : Cube d, chi s x * chi s y = if x = y then (2 : ℝ)^d else 0 := by
  classical
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin d) (b : Bool) =>
    (if b && x i then (-1:ℝ) else 1) * (if b && y i then -1 else 1))]
  by_cases h : x = y
  · subst y
    simp only [ite_true]
    calc
      _ = ∏ _ : Fin d, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [Fintype.sum_bool]
        cases x i <;> norm_num
      _ = _ := by simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hc
      exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Fintype.sum_bool]
    cases hx : x i <;> cases hy : y i <;> simp_all

def fourier {d : ℕ} (b : Cube d → ℝ) (s : Cube d) : ℝ :=
  (∑ x : Cube d, chi s x * b x) / (2:ℝ)^d

theorem parseval {d : ℕ} (b : Cube d → ℝ) :
    ∑ s : Cube d, fourier b s ^ 2 = (∑ x : Cube d, b x ^ 2) / (2:ℝ)^d := by
  classical
  let N : ℝ := (2:ℝ)^d
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hc : (∑ s : Cube d, (∑ x : Cube d, chi s x * b x)^2) =
      N * (∑ x : Cube d, b x ^ 2) := by
    calc
      _ = ∑ s : Cube d, ∑ x : Cube d, ∑ y : Cube d,
          (chi s x * chi s y) * (b x * b y) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = ∑ x : Cube d, ∑ y : Cube d, ∑ s : Cube d,
          (chi s x * chi s y) * (b x * b y) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ x : Cube d, ∑ y : Cube d, (if x = y then N else 0) * (b x * b y) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_mul, chi_orthog]
      _ = N * (∑ x : Cube d, b x ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp [ite_mul, Finset.sum_ite_eq, pow_two]
  unfold fourier
  change ∑ s : Cube d, ((∑ x : Cube d, chi s x * b x) / N)^2 = _ / N
  simp_rw [div_pow, ← Finset.sum_div]
  rw [hc]
  field_simp

theorem fourier_abs_bound {d : ℕ} (b : Cube d → ℝ) (E T : ℝ)
    (hE : 0 ≤ E) (hT : 0 ≤ T) (hT2 : T^2 = (2:ℝ)^d)
    (hb : ∀ x, |b x| ≤ E) :
    ∑ s : Cube d, |fourier b s| ≤ E * T := by
  classical
  have hN : 0 < (2:ℝ)^d := by positivity
  have henergy : ∑ s : Cube d, fourier b s ^ 2 ≤ E^2 := by
    rw [parseval, div_le_iff₀ hN]
    calc
      _ ≤ ∑ _ : Cube d, E^2 := by
        apply Finset.sum_le_sum
        intro x _
        have h := hb x
        nlinarith [abs_nonneg (b x), sq_abs (b x)]
      _ = _ := by simp [cube_card]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube d))
      (fun s => |fourier b s|) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, cube_card, Nat.cast_pow, Nat.cast_ofNat, sq_abs] at hcs
  have h := mul_le_mul_of_nonneg_right henergy hN.le
  have hsum : 0 ≤ ∑ s : Cube d, |fourier b s| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hET : 0 ≤ E * T := mul_nonneg hE hT
  have hs : (∑ s : Cube d, |fourier b s|)^2 ≤ (E*T)^2 := by
    calc
      _ ≤ (∑ s : Cube d, fourier b s ^ 2) * (2:ℝ)^d := hcs
      _ ≤ E^2 * (2:ℝ)^d := h
      _ = _ := by rw [← hT2]; ring
  nlinarith
end
end Boundless.Problems.Curated.InteractiveLDPParityLearning

-- Rectangle

open scoped BigOperators
open Finset
namespace Boundless.Problems.Curated.InteractiveLDPParityLearning
noncomputable section
variable {d n R msgCard : ℕ}

abbrev Example (d : ℕ) := Cube d × Bool
abbrev Transcript (R msgCard : ℕ) := Fin R → Fin msgCard

def userFor (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (r : Fin R) : Fin n :=
  P.userOf r (fun j => tr ⟨j.val, lt_trans j.isLt r.isLt⟩)

def roundProb (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (r : Fin R)
    (v : Example d) : ℝ :=
  (P.randOf r (fun j => tr ⟨j.val, lt_trans j.isLt r.isLt⟩) v).prob (tr r)

def factor (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n)
    (v : Example d) : ℝ :=
  ∏ r ∈ Finset.univ.filter (fun r => userFor P tr r = i), roundProb P tr r v

theorem factor_nonneg (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n)
    (v : Example d) : 0 ≤ factor P tr i v := by
  apply Finset.prod_nonneg
  intro r _
  exact (P.randOf r _ v).nonneg _

theorem rectangle (P : Protocol d n R msgCard) (D : Fin n → Example d) (tr : Transcript R msgCard) :
    P.transcriptProb D tr = ∏ i, factor P tr i (D i) := by
  classical
  unfold Protocol.transcriptProb factor
  change (∏ r, roundProb P tr r (D (userFor P tr r))) = _
  rw [← Finset.prod_fiberwise Finset.univ (userFor P tr) (fun r => roundProb P tr r (D (userFor P tr r)))]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2]

theorem trans_nonneg (P : Protocol d n R msgCard) (D : Fin n → Example d) (tr : Transcript R msgCard) :
    0 ≤ P.transcriptProb D tr := by
  rw [rectangle]
  exact Finset.prod_nonneg (fun _ _ => factor_nonneg _ _ _ _)

def restrictLast (P : Protocol d n (R+1) msgCard) : Protocol d n R msgCard where
  userOf r h := P.userOf r.castSucc h
  randOf r h := P.randOf r.castSucc h
  output _ := fun _ => false

theorem trans_snoc (P : Protocol d n (R+1) msgCard) (D : Fin n → Example d)
    (tr : Transcript R msgCard) (b : Fin msgCard) :
    P.transcriptProb D (Fin.snoc tr b) =
      (restrictLast P).transcriptProb D tr *
        (P.randOf (Fin.last R) tr (D (P.userOf (Fin.last R) tr))).prob b := by
  unfold Protocol.transcriptProb restrictLast
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro r _
    have hh : (fun j : Fin r.val => Fin.snoc (α := fun _ => Fin msgCard) tr b
        ⟨j.val, lt_trans j.isLt r.castSucc.isLt⟩) =
        (fun j : Fin r.val => tr ⟨j.val, lt_trans j.isLt r.isLt⟩) := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => Fin msgCard) b tr ⟨j.val, lt_trans j.isLt r.isLt⟩
    exact congrArg (fun h => (P.randOf r.castSucc h (D (P.userOf r.castSucc h))).prob (tr r)) hh
  · have hh : (fun j : Fin R => Fin.snoc (α := fun _ => Fin msgCard) tr b ⟨j.val, lt_trans j.isLt (Fin.last R).isLt⟩) = tr := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => Fin msgCard) b tr j
    exact congrArg (fun h => (P.randOf (Fin.last R) h (D (P.userOf (Fin.last R) h))).prob b) hh

theorem transcript_sum (P : Protocol d n R msgCard) (D : Fin n → Example d) :
    ∑ tr : Transcript R msgCard, P.transcriptProb D tr = 1 := by
  classical
  induction R with
  | zero => simp [Protocol.transcriptProb]
  | succ R ih =>
    let e : (Fin msgCard × Transcript R msgCard) ≃ Transcript (R+1) msgCard :=
      Fin.snocEquiv (fun _ => Fin msgCard)
    rw [← e.sum_comp]
    simp only [e, Fin.snocEquiv_apply, trans_snoc]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinPMF.sum_one, mul_one]
    exact ih (restrictLast P)

def avg (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n) : ℝ :=
  (∑ v : Example d, factor P tr i v) / (2 * (2:ℝ)^d)

def parAvg (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n) (s : Cube d) : ℝ :=
  (∑ x : Cube d, factor P tr i (x, parity s x)) / (2:ℝ)^d

def Q (P : Protocol d n R msgCard) (tr : Transcript R msgCard) : ℝ := ∏ i, avg P tr i
def Qs (P : Protocol d n R msgCard) (s : Cube d) (tr : Transcript R msgCard) : ℝ := ∏ i, parAvg P tr i s

theorem avg_nonneg (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n) :
    0 ≤ avg P tr i := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => factor_nonneg _ _ _ _)) (by positivity)

theorem parAvg_nonneg (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n) (s : Cube d) :
    0 ≤ parAvg P tr i s := by
  unfold parAvg
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => factor_nonneg _ _ _ _)) (by positivity)

theorem Q_nonneg (P : Protocol d n R msgCard) (tr : Transcript R msgCard) : 0 ≤ Q P tr :=
  Finset.prod_nonneg (fun i _ => avg_nonneg _ _ _)

theorem Qs_nonneg (P : Protocol d n R msgCard) (s : Cube d) (tr : Transcript R msgCard) : 0 ≤ Qs P s tr :=
  Finset.prod_nonneg (fun i _ => parAvg_nonneg _ _ _ _)

theorem Q_eq (P : Protocol d n R msgCard) (tr : Transcript R msgCard) :
    Q P tr = (∑ D : Fin n → Example d, P.transcriptProb D tr) / (2 * (2:ℝ)^d)^n := by
  unfold Q avg
  rw [Finset.prod_div_distrib, Fintype.prod_sum]
  simp_rw [← rectangle]
  simp

theorem Qs_eq (P : Protocol d n R msgCard) (s : Cube d) (tr : Transcript R msgCard) :
    Qs P s tr = (∑ xs : Fin n → Cube d,
      P.transcriptProb (fun i => (xs i, parity s (xs i))) tr) / (2:ℝ)^(n*d) := by
  unfold Qs parAvg
  rw [Finset.prod_div_distrib, Fintype.prod_sum]
  simp_rw [← rectangle]
  simp [← pow_mul, Nat.mul_comm]

theorem Q_sum_one (P : Protocol d n R msgCard) : ∑ tr, Q P tr = 1 := by
  simp_rw [Q_eq, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [transcript_sum]
  simp [Fintype.card_fun, Fintype.card_prod, cube_card]
  rw [mul_comm ((2:ℝ)^d) 2]
  exact div_self (by positivity)

theorem Qs_sum_one (P : Protocol d n R msgCard) (s : Cube d) : ∑ tr, Qs P s tr = 1 := by
  simp_rw [Qs_eq, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [transcript_sum]
  simp [Fintype.card_fun, cube_card, ← pow_mul, Nat.mul_comm]

theorem success_eq (P : Protocol d n R msgCard) (s : Cube d) :
    P.successProb s = ∑ tr ∈ Finset.univ.filter (fun tr => P.output tr = s), Qs P s tr := by
  classical
  unfold Protocol.successProb
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tr _
  rw [Qs_eq]
  ring

theorem factor_ratio (P : Protocol d n R msgCard) (ε : ℝ) (hL : P.IsLDP ε)
    (tr : Transcript R msgCard) (hQ : 0 < Q P tr) (i : Fin n) (v w : Example d) :
    factor P tr i v ≤ Real.exp ε * factor P tr i w := by
  classical
  have hpos : ∀ j, 0 < avg P tr j := by
    intro j
    have h0 := avg_nonneg P tr j
    by_contra! h
    have hz : avg P tr j = 0 := le_antisymm h h0
    have : Q P tr = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
    linarith
  have hex : ∀ j, ∃ a, 0 < factor P tr j a := by
    intro j
    by_contra! hh
    have hs : ∑ a : Example d, factor P tr j a ≤ 0 :=
      Finset.sum_nonpos (fun a _ => hh a)
    have := hpos j
    unfold avg at this
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hs (by positivity))) this
  choose D hD using hex
  let Dv := Function.update D i v
  let Dw := Function.update D i w
  have heq : ∀ j, j ≠ i → Dv j = Dw j := by
    intro j hj
    simp [Dv, Dw, hj]
  have h := hL i Dv Dw heq tr
  rw [rectangle, rectangle] at h
  let other := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, factor P tr j (D j)
  have ho : 0 < other := Finset.prod_pos (fun j _ => hD j)
  have hprod (a : Example d) :
      (∏ j, factor P tr j (Function.update D i a j)) = factor P tr i a * other := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  change (∏ j, factor P tr j (Function.update D i v j)) ≤
    Real.exp ε * (∏ j, factor P tr j (Function.update D i w j)) at h
  rw [hprod, hprod, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h ho

end
end Boundless.Problems.Curated.InteractiveLDPParityLearning

-- Bound
open scoped BigOperators
open Finset
namespace Boundless.Problems.Curated.InteractiveLDPParityLearning
noncomputable section

variable {d n R msgCard : ℕ}

theorem one_sub_prod_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 - ∏ i, a i ≤ ∑ i, |a i - 1| := by
  classical
  let b := fun i => min 1 (a i)
  have h0 : ∀ i, 0 ≤ b i := fun i => le_min (by norm_num) (ha i)
  have h1 : ∀ i, b i ≤ 1 := fun i => min_le_left _ _
  have hprod : ∏ i, b i ≤ ∏ i, a i :=
    Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => min_le_right _ _)
  have haux (I : Finset ι) : 1 - ∏ i ∈ I, b i ≤ ∑ i ∈ I, |a i - 1| := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hpb : 0 ≤ ∏ j ∈ I, b j := Finset.prod_nonneg (fun j _ => h0 j)
      have hpl : ∏ j ∈ I, b j ≤ 1 := Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j)
      have hd : 1 - b i ≤ |a i - 1| := by
        by_cases h : a i ≤ 1
        · rw [show b i = a i by exact min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
          linarith
        · rw [show b i = 1 by exact min_eq_left (le_of_lt (lt_of_not_ge h))]
          simpa using abs_nonneg (a i - 1)
      have ht := mul_le_mul_of_nonneg_right hpl (sub_nonneg.mpr (h1 i))
      nlinarith
  have := haux Finset.univ
  linarith

theorem avg_pos_of_Q_pos (P : Protocol d n R msgCard) (tr : Transcript R msgCard)
    (hQ : 0 < Q P tr) (i : Fin n) : 0 < avg P tr i := by
  have hn := avg_nonneg P tr i
  by_contra! h
  have hz : avg P tr i = 0 := le_antisymm h hn
  have : Q P tr = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
  linarith

def balance (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n)
    (x : Cube d) : ℝ :=
  (factor P tr i (x,false) - factor P tr i (x,true)) / (2 * avg P tr i)

theorem factor_avg_bound (P : Protocol d n R msgCard) (ε : ℝ) (hL : P.IsLDP ε)
    (tr : Transcript R msgCard) (hQ : 0 < Q P tr) (i : Fin n) (v : Example d) :
    factor P tr i v ≤ Real.exp ε * avg P tr i := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Example d))) (fun w _ =>
    factor_ratio P ε hL tr hQ i v w)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, cube_card,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at h
  unfold avg
  have hN : 0 < 2 * (2:ℝ)^d := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hN]
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

theorem balance_bound (P : Protocol d n R msgCard) (ε : ℝ) (hL : P.IsLDP ε)
    (tr : Transcript R msgCard) (hQ : 0 < Q P tr) (i : Fin n) (x : Cube d) :
    |balance P tr i x| ≤ Real.exp ε := by
  have hm := avg_pos_of_Q_pos P tr hQ i
  have h0 := factor_nonneg P tr i (x,false)
  have h1 := factor_nonneg P tr i (x,true)
  have h0' := factor_avg_bound P ε hL tr hQ i (x,false)
  have h1' := factor_avg_bound P ε hL tr hQ i (x,true)
  unfold balance
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * avg P tr i), div_le_iff₀ (by positivity)]
  rw [abs_le]
  constructor <;> nlinarith [Real.exp_pos ε]

theorem avg_expand (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n) :
    avg P tr i = (∑ x : Cube d, (factor P tr i (x,false) + factor P tr i (x,true))/2) / (2:ℝ)^d := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp_rw [add_comm (factor P tr i (_,true)) (factor P tr i (_,false))]
  simp_rw [← Finset.sum_div]
  ring

theorem deviation (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (hQ : 0 < Q P tr)
    (i : Fin n) (s : Cube d) :
    parAvg P tr i s / avg P tr i - 1 = fourier (balance P tr i) s := by
  have hm := avg_pos_of_Q_pos P tr hQ i
  have hN : (2:ℝ)^d ≠ 0 := by positivity
  unfold fourier
  have hptwise (x : Cube d) :
      chi s x * balance P tr i x =
        (factor P tr i (x,parity s x) -
          (factor P tr i (x,false) + factor P tr i (x,true))/2) / avg P tr i := by
    rw [chi_parity]
    unfold balance
    cases h : parity s x <;> simp <;> ring
  simp_rw [hptwise, ← Finset.sum_div, Finset.sum_sub_distrib]
  have ha := avg_expand P tr i
  unfold parAvg
  field_simp
  -- ha gives mass of the unlabelled pair average
  have he := (eq_div_iff hN).mp ha
  nlinarith

def err (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (s : Cube d) : ℝ :=
  ∑ i, |parAvg P tr i s / avg P tr i - 1|

theorem err_nonneg (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (s : Cube d) :
    0 ≤ err P tr s := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem deficit (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (s : Cube d) :
    Q P tr - Qs P s tr ≤ Q P tr * err P tr s := by
  by_cases hQ : 0 < Q P tr
  · have h := one_sub_prod_le (fun i => parAvg P tr i s / avg P tr i)
      (fun i => div_nonneg (parAvg_nonneg _ _ _ _) (avg_nonneg _ _ _))
    rw [Finset.prod_div_distrib] at h
    change 1 - Qs P s tr / Q P tr ≤ err P tr s at h
    have hh := mul_le_mul_of_nonneg_right h (le_of_lt hQ)
    field_simp at hh
    nlinarith
  · have hz : Q P tr = 0 := le_antisymm (le_of_not_gt hQ) (Q_nonneg _ _)
    rw [hz, zero_mul, zero_sub, neg_nonpos]
    exact Qs_nonneg _ _ _

theorem err_sum (P : Protocol d n R msgCard) (ε T : ℝ) (hL : P.IsLDP ε) (hT : 0 ≤ T)
    (hT2 : T^2 = (2:ℝ)^d) (tr : Transcript R msgCard) (hQ : 0 < Q P tr) :
    ∑ s : Cube d, err P tr s ≤ (n:ℝ) * Real.exp ε * T := by
  unfold err
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, Real.exp ε * T := by
      apply Finset.sum_le_sum
      intro i _
      simp_rw [deviation P tr hQ i]
      exact fourier_abs_bound (balance P tr i) (Real.exp ε) T (Real.exp_pos ε).le hT hT2
        (balance_bound P ε hL tr hQ i)
    _ = _ := by simp; ring

theorem success_upper (P : Protocol d n R msgCard) (s : Cube d) :
    P.successProb s ≤ (∑ tr ∈ Finset.univ.filter (fun tr => P.output tr = s), Q P tr) +
      ∑ tr : Transcript R msgCard, Q P tr * err P tr s := by
  classical
  let A := (Finset.univ : Finset (Transcript R msgCard)).filter (fun tr => P.output tr = s)
  let B := (Finset.univ : Finset (Transcript R msgCard)).filter (fun tr => ¬ P.output tr = s)
  have hA : ∑ tr ∈ A, Q P tr + ∑ tr ∈ B, Q P tr = 1 := by
    dsimp only [A, B]
    rw [Finset.sum_filter_add_sum_filter_not, Q_sum_one]
  have hB : ∑ tr ∈ A, Qs P s tr + ∑ tr ∈ B, Qs P s tr = 1 := by
    dsimp only [A, B]
    rw [Finset.sum_filter_add_sum_filter_not, Qs_sum_one]
  have h := Finset.sum_le_sum (s := B) (fun tr _ => deficit P tr s)
  rw [Finset.sum_sub_distrib] at h
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun tr _ _ => mul_nonneg (Q_nonneg P tr) (err_nonneg P tr s))
  rw [success_eq]
  change ∑ tr ∈ A, Qs P s tr ≤ ∑ tr ∈ A, Q P tr + _
  linarith

theorem sum_success_upper (P : Protocol d n R msgCard) (ε T : ℝ) (hL : P.IsLDP ε)
    (hT : 0 ≤ T) (hT2 : T^2 = (2:ℝ)^d) :
    ∑ s : Cube d, P.successProb s ≤ 1 + (n:ℝ) * Real.exp ε * T := by
  classical
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube d)))
    (fun s _ => success_upper P s)
  rw [Finset.sum_add_distrib] at h
  have hbase : (∑ s : Cube d, ∑ tr ∈ Finset.univ.filter (fun tr => P.output tr = s), Q P tr) = 1 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact Q_sum_one P
  rw [hbase, Finset.sum_comm] at h
  simp_rw [← Finset.mul_sum] at h
  have hErr : ∑ tr : Transcript R msgCard, Q P tr * (∑ s : Cube d, err P tr s) ≤
      (n:ℝ) * Real.exp ε * T := by
    calc
      _ ≤ ∑ tr : Transcript R msgCard, Q P tr * ((n:ℝ) * Real.exp ε * T) := by
        apply Finset.sum_le_sum
        intro tr _
        by_cases ht : 0 < Q P tr
        · exact mul_le_mul_of_nonneg_left (err_sum P ε T hL hT hT2 tr ht) ht.le
        · have hz : Q P tr = 0 := le_antisymm (le_of_not_gt ht) (Q_nonneg _ _)
          simp [hz]
      _ = _ := by rw [← Finset.sum_mul, Q_sum_one, one_mul]
  linarith

end
end Boundless.Problems.Curated.InteractiveLDPParityLearning

-- Sharp

open scoped BigOperators
open Finset
namespace Boundless.Problems.Curated.InteractiveLDPParityLearning
noncomputable section
variable {d n R msgCard : ℕ}

def ratio (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n) (s : Cube d) : ℝ :=
  parAvg P tr i s / avg P tr i

theorem avg_zero_factor (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n)
    (h : avg P tr i = 0) (v : Example d) : factor P tr i v = 0 := by
  unfold avg at h
  have hN : 2 * (2:ℝ)^d ≠ 0 := by positivity
  have hsum : (∑ v : Example d, factor P tr i v) = 0 := (div_eq_zero_iff.mp h).resolve_right hN
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => factor_nonneg P tr i a)).mp hsum v (Finset.mem_univ v)

theorem avg_zero_parAvg (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n)
    (h : avg P tr i = 0) (s : Cube d) : parAvg P tr i s = 0 := by
  unfold parAvg
  simp_rw [avg_zero_factor P tr i h]
  simp

theorem exists_avg_zero (P : Protocol d n R msgCard) (tr : Transcript R msgCard)
    (h : Q P tr = 0) : ∃ i, avg P tr i = 0 := by
  classical
  unfold Q at h
  exact Finset.prod_eq_zero_iff.mp h |>.imp (fun i hi => hi.2)

theorem Q_zero_Qs_zero (P : Protocol d n R msgCard) (tr : Transcript R msgCard)
    (h : Q P tr = 0) (s : Cube d) : Qs P s tr = 0 := by
  obtain ⟨i, hi⟩ := exists_avg_zero P tr h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (avg_zero_parAvg P tr i hi s)

theorem ratio_lower (P : Protocol d n R msgCard) (ε : ℝ) (hL : P.IsLDP ε)
    (tr : Transcript R msgCard) (hQ : 0 < Q P tr) (i : Fin n) (s : Cube d) :
    1 / Real.exp ε ≤ ratio P tr i s := by
  have hm := avg_pos_of_Q_pos P tr hQ i
  have he := Real.exp_pos ε
  have hfactor (v : Example d) : avg P tr i ≤ Real.exp ε * factor P tr i v := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Example d))) (fun w _ =>
      factor_ratio P ε hL tr hQ i w v)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, cube_card,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
    unfold avg
    rw [div_le_iff₀ (by positivity : 0 < 2 * (2:ℝ)^d)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hs
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube d))) (fun x _ =>
    hfactor (x, parity s x))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, cube_card,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at h
  unfold ratio parAvg
  rw [le_div_iff₀ hm, le_div_iff₀ (by positivity : 0 < (2:ℝ)^d)]
  calc
    _ = ((2:ℝ)^d * avg P tr i) / Real.exp ε := by ring
    _ ≤ _ := (div_le_iff₀ he).2 (by simpa [mul_comm] using h)

theorem ratio_pos (P : Protocol d n R msgCard) (ε : ℝ) (hL : P.IsLDP ε)
    (tr : Transcript R msgCard) (hQ : 0 < Q P tr) (i : Fin n) (s : Cube d) :
    0 < ratio P tr i s := lt_of_lt_of_le (by positivity : 0 < 1 / Real.exp ε) (ratio_lower P ε hL tr hQ i s)

theorem ratio_prod (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (s : Cube d) :
    ∏ i, ratio P tr i s = Qs P s tr / Q P tr := by
  simp [ratio, Finset.prod_div_distrib, Q, Qs]

theorem normalize_product (P : Protocol d n R msgCard) (w : Fin n → Example d → ℝ)
    (hw : ∀ j, ∑ v, w j v = 1) :
    ∑ tr : Transcript R msgCard, ∏ j, ∑ v, w j v * factor P tr j v = 1 := by
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, ← rectangle]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, transcript_sum, mul_one]
  rw [← Fintype.prod_sum]
  simp [hw]

def hybrid (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n) (s : Cube d) : ℝ :=
  ∏ j, if j = i then parAvg P tr j s else avg P tr j

def hybridWeight (i : Fin n) (s : Cube d) (j : Fin n) (v : Example d) : ℝ :=
  if j = i then (if v.2 = parity s v.1 then 1 / (2:ℝ)^d else 0)
  else 1 / (2 * (2:ℝ)^d)

theorem hybridWeight_sum (i : Fin n) (s : Cube d) (j : Fin n) :
    ∑ v, hybridWeight i s j v = 1 := by
  classical
  unfold hybridWeight
  by_cases h : j = i
  · simp only [h, ite_true]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hterm (x : Cube d) :
        (if true = parity s x then 1 / (2:ℝ)^d else 0) +
          (if false = parity s x then 1 / (2:ℝ)^d else 0) = 1/(2:ℝ)^d := by cases parity s x <;> simp
    simp_rw [hterm]
    simp
  · simp only [h, ite_false, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      cube_card, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp

theorem hybridWeight_factor (P : Protocol d n R msgCard) (tr : Transcript R msgCard)
    (i : Fin n) (s : Cube d) (j : Fin n) :
    (∑ v, hybridWeight i s j v * factor P tr j v) =
      if j = i then parAvg P tr j s else avg P tr j := by
  classical
  unfold hybridWeight
  by_cases h : j = i
  · subst j
    simp only [ite_true, parAvg]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hh (x : Cube d) :
        (if true = parity s x then 1 / (2:ℝ)^d else 0) * factor P tr i (x,true) +
        (if false = parity s x then 1 / (2:ℝ)^d else 0) * factor P tr i (x,false) =
        factor P tr i (x,parity s x) / (2:ℝ)^d := by
      cases parity s x <;> simp <;> ring
    simp_rw [hh, ← Finset.sum_div]
  · simp only [h, ite_false, avg]
    rw [← Finset.mul_sum]
    ring

theorem hybrid_sum (P : Protocol d n R msgCard) (i : Fin n) (s : Cube d) :
    ∑ tr : Transcript R msgCard, hybrid P tr i s = 1 := by
  have h := normalize_product P (hybridWeight i s) (hybridWeight_sum i s)
  simpa only [hybridWeight_factor, hybrid] using h

theorem hybrid_eq (P : Protocol d n R msgCard) (tr : Transcript R msgCard) (i : Fin n) (s : Cube d) :
    hybrid P tr i s = Q P tr * ratio P tr i s := by
  classical
  by_cases hQ : 0 < Q P tr
  · have hm := avg_pos_of_Q_pos P tr hQ i
    unfold hybrid Q ratio
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    have hh : ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        (if j = i then parAvg P tr j s else avg P tr j) =
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, avg P tr j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    rw [hh]
    field_simp
  · have hz : Q P tr = 0 := le_antisymm (le_of_not_gt hQ) (Q_nonneg _ _)
    obtain ⟨j, hj⟩ := exists_avg_zero P tr hz
    rw [hz, zero_mul]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    split_ifs <;> simp [hj, avg_zero_parAvg P tr j hj s]

theorem weighted_ratio_center (P : Protocol d n R msgCard) (i : Fin n) (s : Cube d) :
    ∑ tr : Transcript R msgCard, Q P tr * (1 - ratio P tr i s) = 0 := by
  simp_rw [mul_sub, mul_one, ← hybrid_eq]
  rw [Finset.sum_sub_distrib, Q_sum_one, hybrid_sum, sub_self]

def KL (P : Protocol d n R msgCard) (s : Cube d) : ℝ :=
  ∑ tr : Transcript R msgCard, Q P tr * ∑ i, -Real.log (ratio P tr i s)

def HS (P : Protocol d n R msgCard) (s : Cube d) : ℝ :=
  ∑ tr : Transcript R msgCard, (Real.sqrt (Qs P s tr) - Real.sqrt (Q P tr))^2

theorem log_quad {E r : ℝ} (hE : 0 < E) (hr : 0 < r) (hl : 1/E ≤ r) :
    -Real.log r ≤ 1-r+E*(r-1)^2 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  have hE' : 1 / r ≤ E := by
    apply (div_le_iff₀ hr).2
    have := (div_le_iff₀ hE).mp hl
    simpa [mul_comm] using this
  have hh := mul_le_mul_of_nonneg_right hE' (sq_nonneg (r-1))
  have hid : r⁻¹ - 1 = 1-r+(1/r)*(r-1)^2 := by field_simp; ring
  linarith

theorem KL_upper (P : Protocol d n R msgCard) (ε : ℝ) (hL : P.IsLDP ε) (s : Cube d) :
    KL P s ≤ Real.exp ε * (∑ tr : Transcript R msgCard, Q P tr * ∑ i, (ratio P tr i s - 1)^2) := by
  unfold KL
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Transcript R msgCard))) (fun tr _ => show
    Q P tr * (∑ i, -Real.log (ratio P tr i s)) ≤
    Q P tr * (∑ i, ((1-ratio P tr i s)+Real.exp ε*(ratio P tr i s-1)^2)) from by
      by_cases hp : 0 < Q P tr
      · apply mul_le_mul_of_nonneg_left _ hp.le
        exact Finset.sum_le_sum (fun i _ => log_quad (Real.exp_pos ε)
          (ratio_pos P ε hL tr hp i s) (ratio_lower P ε hL tr hp i s))
      · have hz : Q P tr = 0 := le_antisymm (le_of_not_gt hp) (Q_nonneg _ _)
        simp [hz])
  simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at h
  have hz : ∑ tr : Transcript R msgCard, Q P tr * ∑ i, (1 - ratio P tr i s) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [weighted_ratio_center]
    simp
  have hq : (∑ tr : Transcript R msgCard, Q P tr * (Real.exp ε * ∑ i, (ratio P tr i s - 1)^2)) =
    Real.exp ε * (∑ tr : Transcript R msgCard, Q P tr * ∑ i, (ratio P tr i s - 1)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tr _
      ring
  rw [Finset.sum_add_distrib, hz, zero_add, hq] at h
  exact h

theorem balance_bound_tight (P : Protocol d n R msgCard) (ε : ℝ) (hε : 0 ≤ ε)
    (hL : P.IsLDP ε) (tr : Transcript R msgCard) (hQ : 0 < Q P tr) (i : Fin n) (x : Cube d) :
    |balance P tr i x| ≤ (Real.exp ε - 1)/2 := by
  let E := Real.exp ε
  have hE : 0 ≤ E-1 := by dsimp [E]; linarith [Real.one_le_exp_iff.mpr hε]
  have hm := avg_pos_of_Q_pos P tr hQ i
  have hdif (v w z : Example d) : factor P tr i v - factor P tr i w ≤ (E-1)*factor P tr i z := by
    by_cases h : factor P tr i z ≤ factor P tr i w
    · have hr := factor_ratio P ε hL tr hQ i v z
      change factor P tr i v ≤ E*factor P tr i z at hr
      linarith
    · have hw := le_of_lt (lt_of_not_ge h)
      have hr := factor_ratio P ε hL tr hQ i v w
      change factor P tr i v ≤ E*factor P tr i w at hr
      have hl := mul_le_mul_of_nonneg_left hw hE
      linarith
  have hmean (v w : Example d) : factor P tr i v - factor P tr i w ≤ (E-1)*avg P tr i := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Example d))) (fun z _ => hdif v w z)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, cube_card,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at h
    unfold avg
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * (2:ℝ)^d)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  unfold balance
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * avg P tr i), div_le_iff₀ (by positivity)]
  rw [abs_le]
  constructor
  · have h := hmean (x,true) (x,false)
    change factor P tr i (x,true) - factor P tr i (x,false) ≤ (Real.exp ε-1)*avg P tr i at h
    linarith
  · have h := hmean (x,false) (x,true)
    change factor P tr i (x,false) - factor P tr i (x,true) ≤ (Real.exp ε-1)*avg P tr i at h
    linarith

theorem energy_bound (P : Protocol d n R msgCard) (ε : ℝ) (hε : 0 ≤ ε) (hL : P.IsLDP ε)
    (tr : Transcript R msgCard) (hQ : 0 < Q P tr) (i : Fin n) :
    ∑ s : Cube d, (ratio P tr i s - 1)^2 ≤ ((Real.exp ε-1)/2)^2 := by
  have hp : (0:ℝ) < 2^d := by positivity
  simp_rw [ratio, deviation P tr hQ i]
  rw [parseval, div_le_iff₀ hp]
  calc
    _ ≤ ∑ _ : Cube d, ((Real.exp ε-1)/2)^2 := by
      apply Finset.sum_le_sum
      intro x _
      have h := balance_bound_tight P ε hε hL tr hQ i x
      nlinarith [abs_nonneg (balance P tr i x), sq_abs (balance P tr i x)]
    _ = _ := by simp; ring

theorem KL_sum_bound (P : Protocol d n R msgCard) (ε : ℝ) (hε : 0 ≤ ε) (hL : P.IsLDP ε) :
    ∑ s : Cube d, KL P s ≤ (n:ℝ) * Real.exp ε * ((Real.exp ε-1)/2)^2 := by
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube d))) (fun s _ => KL_upper P ε hL s)
  rw [← Finset.mul_sum, Finset.sum_comm] at hb
  simp_rw [← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Cube d)))] at hb
  have hsum : ∑ tr : Transcript R msgCard, Q P tr * (∑ i, ∑ s : Cube d, (ratio P tr i s - 1)^2) ≤
      (n:ℝ) * ((Real.exp ε-1)/2)^2 := by
    calc
      _ ≤ ∑ tr : Transcript R msgCard, Q P tr * ((n:ℝ) * ((Real.exp ε-1)/2)^2) := by
        apply Finset.sum_le_sum
        intro tr _
        by_cases ht : 0 < Q P tr
        · apply mul_le_mul_of_nonneg_left _ ht.le
          calc
            _ ≤ ∑ _ : Fin n, ((Real.exp ε-1)/2)^2 := Finset.sum_le_sum (fun i _ => energy_bound P ε hε hL tr ht i)
            _ = _ := by simp
        · have hz : Q P tr = 0 := le_antisymm (le_of_not_gt ht) (Q_nonneg _ _)
          simp [hz]
      _ = _ := by rw [← Finset.sum_mul, Q_sum_one, one_mul]
  calc
    _ ≤ Real.exp ε * (∑ tr : Transcript R msgCard, Q P tr * (∑ i, ∑ s : Cube d, (ratio P tr i s - 1)^2)) := hb
    _ ≤ Real.exp ε * ((n:ℝ) * ((Real.exp ε-1)/2)^2) := mul_le_mul_of_nonneg_left hsum (Real.exp_pos ε).le
    _ = _ := by ring

end
end Boundless.Problems.Curated.InteractiveLDPParityLearning

-- SharpFinish
open scoped BigOperators
open Finset
namespace Boundless.Problems.Curated.InteractiveLDPParityLearning
noncomputable section
variable {d n R msgCard : ℕ}

theorem sqrt_log_bound {r : ℝ} (hr : 0 < r) :
    2 * (1 - Real.sqrt r) ≤ -Real.log r := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr)
  rw [Real.log_sqrt hr.le] at h
  linarith

theorem HS_le_KL (P : Protocol d n R msgCard) (ε : ℝ) (hL : P.IsLDP ε) (s : Cube d) :
    HS P s ≤ KL P s := by
  unfold HS KL
  have hpt (tr : Transcript R msgCard) :
      (Real.sqrt (Qs P s tr) - Real.sqrt (Q P tr))^2 + Q P tr - Qs P s tr ≤
      Q P tr * ∑ i, -Real.log (ratio P tr i s) := by
    by_cases hQ : 0 < Q P tr
    · have hratio (i : Fin n) := ratio_pos P ε hL tr hQ i s
      have hr : 0 < Qs P s tr / Q P tr := by
        rw [← ratio_prod]
        exact Finset.prod_pos (fun i _ => hratio i)
      have hlog : ∑ i, -Real.log (ratio P tr i s) = -Real.log (Qs P s tr / Q P tr) := by
        rw [Finset.sum_neg_distrib, ← Real.log_prod (fun i _ => (hratio i).ne'), ratio_prod]
      have hl := mul_le_mul_of_nonneg_left (sqrt_log_bound hr) hQ.le
      rw [hlog, Real.sqrt_div (Qs_nonneg _ _ _)] at *
      have hsq := Real.sq_sqrt (Qs_nonneg P s tr)
      have hq := Real.sq_sqrt hQ.le
      have hmul : Q P tr * (2 * (1 - Real.sqrt (Qs P s tr) / Real.sqrt (Q P tr))) =
        2 * Q P tr - 2 * Real.sqrt (Qs P s tr) * Real.sqrt (Q P tr) := by
        have hqpos : 0 < Real.sqrt (Q P tr) := Real.sqrt_pos.mpr hQ
        field_simp
        nlinarith [show Q P tr * Real.sqrt (Qs P s tr) =
          Real.sqrt (Q P tr)^2 * Real.sqrt (Qs P s tr) by rw [hq]]
      rw [hmul] at hl
      nlinarith
    · have hz : Q P tr = 0 := le_antisymm (le_of_not_gt hQ) (Q_nonneg _ _)
      simp [hz, Q_zero_Qs_zero P tr hz s]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Transcript R msgCard))) (fun tr _ => hpt tr)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Q_sum_one, Qs_sum_one, add_sub_cancel_right] at h
  exact h

def nullSuccess (P : Protocol d n R msgCard) (s : Cube d) : ℝ :=
  ∑ tr ∈ Finset.univ.filter (fun tr => P.output tr = s), Q P tr

theorem nullSuccess_sum (P : Protocol d n R msgCard) : ∑ s : Cube d, nullSuccess P s = 1 := by
  unfold nullSuccess
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Q_sum_one P

theorem success_sq_gap (P : Protocol d n R msgCard) (ε : ℝ) (hL : P.IsLDP ε) (s : Cube d) :
    (P.successProb s - nullSuccess P s)^2 ≤ 4 * KL P s := by
  classical
  let A := (Finset.univ : Finset (Transcript R msgCard)).filter (fun tr => P.output tr = s)
  let f := fun tr : Transcript R msgCard => Real.sqrt (Qs P s tr) - Real.sqrt (Q P tr)
  let g := fun tr : Transcript R msgCard => Real.sqrt (Qs P s tr) + Real.sqrt (Q P tr)
  have hfg (tr : Transcript R msgCard) : f tr * g tr = Qs P s tr - Q P tr := by
    dsimp [f,g]
    nlinarith [Real.sq_sqrt (Qs_nonneg P s tr), Real.sq_sqrt (Q_nonneg P tr)]
  have hg (tr : Transcript R msgCard) : g tr ^ 2 ≤ 2*(Qs P s tr + Q P tr) := by
    dsimp [g]
    nlinarith [Real.sq_sqrt (Qs_nonneg P s tr), Real.sq_sqrt (Q_nonneg P tr), sq_nonneg (f tr)]
  have hsumg : ∑ tr ∈ A, g tr ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ tr : Transcript R msgCard, g tr ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun tr _ _ => sq_nonneg _)
      _ ≤ ∑ tr : Transcript R msgCard, 2*(Qs P s tr + Q P tr) := Finset.sum_le_sum (fun tr _ => hg tr)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Qs_sum_one, Q_sum_one]; norm_num
  have hf : ∑ tr ∈ A, f tr ^ 2 ≤ KL P s := by
    apply le_trans _ (HS_le_KL P ε hL s)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun tr _ _ => sq_nonneg _)
  have hk : 0 ≤ KL P s := le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hf
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A f g
  simp_rw [hfg, Finset.sum_sub_distrib] at hcs
  rw [success_eq, nullSuccess]
  change ((∑ tr ∈ A, Qs P s tr) - (∑ tr ∈ A, Q P tr))^2 ≤ _
  refine hcs.trans ?_
  nlinarith only [mul_le_mul hf hsumg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hk]

theorem sum_success_sq_gap (P : Protocol d n R msgCard) (ε : ℝ) (hε : 0 ≤ ε) (hL : P.IsLDP ε) :
    ∑ s : Cube d, (P.successProb s - nullSuccess P s)^2 ≤ (n:ℝ) * Real.exp ε * (Real.exp ε-1)^2 := by
  calc
    _ ≤ ∑ s : Cube d, 4 * KL P s := Finset.sum_le_sum (fun s _ => success_sq_gap P ε hL s)
    _ = 4 * ∑ s : Cube d, KL P s := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (KL_sum_bound P ε hε hL) (by norm_num : 0 ≤ (4:ℝ))
      linarith

/-- A stronger lower bound: for d≥2, success for every secret requires
    n ≥ 2^d/(9 exp(ε)(exp(ε)-1)^2), with no dependence on R. -/
theorem sharp_samples (P : Protocol d n R msgCard) (ε : ℝ) (hε : 0 ≤ ε) (hL : P.IsLDP ε)
    (hd : 2 ≤ d) (hs : ∀ s, 2/3 ≤ P.successProb s) :
    (2:ℝ)^d ≤ 9 * (n:ℝ) * Real.exp ε * (Real.exp ε-1)^2 := by
  classical
  let N : ℝ := (2:ℝ)^d
  have hN : 4 ≤ N := by
    dsimp [N]
    calc
      (4:ℝ) = 2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  have hsum : N * (2/3) - 1 ≤ ∑ s : Cube d, (P.successProb s - nullSuccess P s) := by
    rw [Finset.sum_sub_distrib, nullSuccess_sum]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube d))) (fun s _ => hs s)
    simpa [N] using h
  have hsum' : N/3 ≤ ∑ s : Cube d, (P.successProb s - nullSuccess P s) := by linarith
  have hlo : 0 ≤ N / 3 := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube d))
    (fun s => P.successProb s - nullSuccess P s) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, cube_card, Nat.cast_pow, Nat.cast_ofNat] at hcs
  have hsq : (N/3)^2 ≤ (∑ s : Cube d, (P.successProb s - nullSuccess P s))^2 := by
    nlinarith [mul_nonneg hlo (sub_nonneg.mpr hsum')]
  have h := hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right (sum_success_sq_gap P ε hε hL) (by positivity)))
  change (N/3)^2 ≤ (n:ℝ) * Real.exp ε * (Real.exp ε-1)^2 * N at h
  have hr : N/9 * N ≤ ((n:ℝ) * Real.exp ε * (Real.exp ε-1)^2) * N := by nlinarith
  have hres := le_of_mul_le_mul_right hr (show 0 < N by linarith)
  linarith

end
end Boundless.Problems.Curated.InteractiveLDPParityLearning

-- Solution
open scoped BigOperators
open Finset
namespace Boundless.Problems.Curated.InteractiveLDPParityLearning

theorem exponential_lower : Goal := by
  classical
  intro ε hε
  let c : ℝ := Real.log 2 / 4
  have hc : 0 < c := by dsimp [c]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨c, hc, ?_⟩
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt ((ε + Real.log 6) / c)
  refine ⟨d₀, ?_⟩
  intro d hd n R msgCard hn hn' P hL
  by_contra! hsucc
  let A := Real.exp (c * d)
  have hA : 0 < A := Real.exp_pos _
  have hAp : 6 * Real.exp ε < A := by
    have hdc : ε + Real.log 6 < c * d₀ := by
      rw [div_lt_iff₀ hc] at hd₀
      simpa [mul_comm] using hd₀
    have hd' : (d₀:ℝ) ≤ d := by exact_mod_cast hd
    have hh : ε + Real.log 6 < c * d := lt_of_lt_of_le hdc (mul_le_mul_of_nonneg_left hd' hc.le)
    have he := Real.exp_lt_exp.mpr hh
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 6)] at he
    simpa [A, mul_comm] using he
  have hE : 1 < Real.exp ε := by simpa using Real.exp_lt_exp.mpr hε
  have hA6 : 6 < A := by linarith
  have hpow : A^4 = (2:ℝ)^d := by
    unfold A c
    rw [← Real.exp_nat_mul]
    have heq : (4:ℝ) * (Real.log 2 / 4 * (d:ℝ)) = (d:ℝ) * Real.log 2 := by ring
    norm_num
    rw [heq, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  -- establish N = A^4 directly using exponent arithmetic
  have hT : (A^2)^2 = (2:ℝ)^d := by rw [← pow_mul]; norm_num; exact hpow
  have h := sum_success_upper P ε (A^2) hL (sq_nonneg A) hT
  have hlo : (2:ℝ)/3 * (2:ℝ)^d ≤ ∑ s : Cube d, P.successProb s := by
    calc
      _ = ∑ _ : Cube d, (2:ℝ)/3 := by simp [cube_card]; ring
      _ ≤ _ := Finset.sum_le_sum (fun s _ => hsucc s)
  have hN : (n:ℝ) ≤ A := hn'
  have hne : (n:ℝ) * Real.exp ε ≤ A * Real.exp ε := mul_le_mul_of_nonneg_right hN (Real.exp_pos ε).le
  have hne2 : (n:ℝ) * Real.exp ε * A^2 ≤ A * Real.exp ε * A^2 :=
    mul_le_mul_of_nonneg_right hne (sq_nonneg A)
  have hAE : A * (Real.exp ε) * A^2 < A^4 / 6 := by
    have hm := mul_lt_mul_of_pos_right hAp (show 0 < A^3 by positivity)
    nlinarith only [hm]
  have hbig : 1 < A^4/2 := by
    have hsq : 36 < A^2 := by nlinarith
    have hq : 1296 < A^2 * A^2 := by nlinarith
    nlinarith
  rw [← hpow] at hlo
  linarith

end Boundless.Problems.Curated.InteractiveLDPParityLearning

theorem BR.solution : Boundless.Problems.Curated.InteractiveLDPParityLearning.Goal :=
  Boundless.Problems.Curated.InteractiveLDPParityLearning.exponential_lower
