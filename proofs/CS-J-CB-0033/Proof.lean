import Boundless.Problems.Curated.CatenarySingularLocus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open Matrix

namespace CSJ33

theorem dpos {α : Sort*} {c : Prop} [Decidable c] (h : c) {t : c → α} {e : ¬c → α} :
    dite c t e = t h := by simp [h]

theorem dneg {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) {t : c → α} {e : ¬c → α} :
    dite c t e = e h := by simp [h]

theorem ipos {α : Sort*} {c : Prop} [Decidable c] (h : c) {t e : α} : ite c t e = t := by simp [h]

theorem ineg {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) {t e : α} : ite c t e = e := by
  simp [h]

/-- the `J'`-part of column `c` of the Jacobian. -/
def Wc (k : ℕ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (c : Fin (2 * k + 3))
    (s : Fin (2 * k + 1)) : ℝ :=
  if c.val = 0 ∨ c.val = 2 then 0
  else if c.val = 1 then J' s ⟨0, by omega⟩ else J' s ⟨c.val - 2, by omega⟩

def dP (k : ℕ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (c : Fin (2 * k + 3)) (s : ℕ) :
    ℝ := if h : s < k + 1 then Wc k J' c ⟨s, by omega⟩ else 0

def dQ (k : ℕ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (c : Fin (2 * k + 3)) (s : ℕ) :
    ℝ := if h : s < k then Wc k J' c ⟨k + 1 + s, by omega⟩ else 0

def dl {N : ℕ} (c : Fin N) (i : ℕ) : ℝ := if c.val = i then 1 else 0

/-- the explicit Jacobian of the `(k+2)`-compartment model. -/
def Jc (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  Matrix.of fun r c =>
    if r.val < k + 2 then
      (if r.val = 0 then 0 else dP k J' c (r.val - 1)) + (dl c 0 + dl c 2) * p r +
        a * dP k J' c r - (dl c 1 * d + u * dl c 2) * q r - u * d * dQ k J' c r
    else dP k J' c (r.val - (k + 2))

theorem Jc_zero (k : ℕ) (a d : ℝ) (p q : ℕ → ℝ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    (Jc k a 0 d p q J').det = 0 := by
  apply Matrix.det_zero_of_column_eq (i := (⟨0, by omega⟩ : Fin (2 * k + 3))) (j := ⟨2, by omega⟩)
  · simp [Fin.ext_iff]
  · intro r
    simp [Jc, dP, dQ, Wc, dl]

theorem sum_single {N : ℕ} (f : Fin N → ℝ) (v : ℕ) (b : ℝ) :
    ∑ s : Fin N, (if s.val = v then b else 0) * f s = if h : v < N then b * f ⟨v, h⟩ else 0 := by
  by_cases h : v < N
  · rw [dpos h, Finset.sum_eq_single (⟨v, h⟩ : Fin N)]
    · simp
    · intro s _ hs
      have : s.val ≠ v := fun e => hs (Fin.ext e)
      simp [this]
    · simp
  · rw [dneg h]
    apply Finset.sum_eq_zero
    intro s _
    have : s.val ≠ v := by omega
    simp [this]

/-- the row operation matrix. -/
def Erow (k : ℕ) (a : ℝ) : Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  Matrix.of fun r s => (if s.val = r.val then 1 else 0) +
    (if s.val = k + 1 + r.val then (if 1 ≤ r.val then -1 else 0) else 0) +
    (if s.val = k + 2 + r.val then -a else 0)

theorem Erow_det (k : ℕ) (a : ℝ) : (Erow k a).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro r _
    simp [Erow]
  · intro i j hji
    have hlt : j.val < i.val := hji
    have h1 : j.val ≠ i.val := by omega
    have h2 : j.val ≠ k + 1 + i.val := by omega
    have h3 : j.val ≠ k + 2 + i.val := by omega
    simp [Erow, h1, h2, h3]


def Jr (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  Matrix.of fun r c =>
    if r.val < k + 2 then
      (dl c 0 + dl c 2) * p r - (dl c 1 * d + u * dl c 2) * q r - u * d * dQ k J' c r
    else Jc k a u d p q J' r c

theorem dP_ge (k : ℕ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (c : Fin (2 * k + 3))
    (s : ℕ) (h : k + 1 ≤ s) : dP k J' c s = 0 := by
  unfold dP; rw [dneg (by omega)]

theorem dQ_ge (k : ℕ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (c : Fin (2 * k + 3))
    (s : ℕ) (h : k ≤ s) : dQ k J' c s = 0 := by
  unfold dQ; rw [dneg (by omega)]

theorem Erow_mul (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ)
    (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    Erow k a * Jc k a u d p q J' = Jr k a u d p q J' := by
  ext r c
  simp only [Matrix.mul_apply, Erow, Matrix.of_apply, add_mul, Finset.sum_add_distrib, sum_single]
  have hr := r.isLt
  rw [dpos hr, one_mul]
  by_cases h1 : r.val < k + 2
  · have e1 : Jr k a u d p q J' r c =
        (dl c 0 + dl c 2) * p r - (dl c 1 * d + u * dl c 2) * q r - u * d * dQ k J' c r := by
      simp only [Jr, Matrix.of_apply]; rw [ipos h1]
    have e2 : Jc k a u d p q J' r c =
        (if r.val = 0 then 0 else dP k J' c (r.val - 1)) + (dl c 0 + dl c 2) * p r +
        a * dP k J' c r - (dl c 1 * d + u * dl c 2) * q r - u * d * dQ k J' c r := by
      simp only [Jc, Matrix.of_apply]; rw [ipos h1]
    have e3 : (⟨r.val, hr⟩ : Fin (2 * k + 3)) = r := rfl
    rw [e3, e1, e2]
    rcases Nat.eq_zero_or_pos r.val with h0 | h0
    · rw [ipos h0, ineg (show ¬ (1 ≤ r.val) by omega), dpos (show k + 2 + r.val < 2 * k + 3 by omega)]
      have e4 : Jc k a u d p q J' ⟨k + 2 + r.val, by omega⟩ c = dP k J' c r.val := by
        simp only [Jc, Matrix.of_apply]
        rw [ineg (show ¬ (k + 2 + r.val < k + 2) by omega)]
        congr 1; omega
      rw [e4]
      split_ifs <;> ring
    · rw [ineg (show ¬ (r.val = 0) by omega), ipos (show 1 ≤ r.val by omega),
        dpos (show k + 1 + r.val < 2 * k + 3 by omega)]
      have e4 : Jc k a u d p q J' ⟨k + 1 + r.val, by omega⟩ c = dP k J' c (r.val - 1) := by
        simp only [Jc, Matrix.of_apply]
        rw [ineg (show ¬ (k + 1 + r.val < k + 2) by omega)]
        congr 1; omega
      rw [e4]
      by_cases h2 : k + 2 + r.val < 2 * k + 3
      · rw [dpos h2]
        have e5 : Jc k a u d p q J' ⟨k + 2 + r.val, h2⟩ c = dP k J' c r.val := by
          simp only [Jc, Matrix.of_apply]
          rw [ineg (show ¬ (k + 2 + r.val < k + 2) by omega)]
          congr 1; omega
        rw [e5]; ring
      · rw [dneg h2, dP_ge k J' c r.val (by omega)]; ring
  · have e1 : Jr k a u d p q J' r c = Jc k a u d p q J' r c := by
      simp only [Jr, Matrix.of_apply]; rw [ineg h1]
    rw [e1, dneg (show ¬ (k + 1 + r.val < 2 * k + 3) by omega),
      dneg (show ¬ (k + 2 + r.val < 2 * k + 3) by omega)]
    simp

theorem det_Jr (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ)
    (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    (Jr k a u d p q J').det = (Jc k a u d p q J').det := by
  rw [← Erow_mul, Matrix.det_mul, Erow_det, one_mul]

def i0 (k : ℕ) : Fin (2 * k + 3) := ⟨0, by omega⟩
def i1 (k : ℕ) : Fin (2 * k + 3) := ⟨1, by omega⟩
def i2 (k : ℕ) : Fin (2 * k + 3) := ⟨2, by omega⟩

def M1 (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  updateCol (Jr k a u d p q J') (i2 k)
    (fun r => Jr k a u d p q J' r (i2 k) + (-1 : ℝ) • Jr k a u d p q J' r (i0 k))

def Jm (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  updateCol (M1 k a u d p q J') (i1 k)
    (u • (fun r => M1 k a u d p q J' r (i1 k)) + (-d) • (fun r => M1 k a u d p q J' r (i2 k)))

theorem det_Jm (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ)
    (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    (Jm k a u d p q J').det = u * (Jc k a u d p q J').det := by
  have h12 : i1 k ≠ i2 k := by simp [i1, i2, Fin.ext_iff]
  have h20 : i2 k ≠ i0 k := by simp [i0, i2, Fin.ext_iff]
  rw [Jm, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul,
    Matrix.updateCol_eq_self]
  have hz : (updateCol (M1 k a u d p q J') (i1 k) fun r => M1 k a u d p q J' r (i2 k)).det = 0 := by
    apply Matrix.det_zero_of_column_eq h12
    intro r
    rw [Matrix.updateCol_self, Matrix.updateCol_ne h12.symm]
  rw [hz, M1, Matrix.det_updateCol_add_smul_self _ h20, det_Jr]
  ring


theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  by_cases h : i.castSucc < p
  · rw [ipos h, ipos (by simpa [Fin.lt_def] using h)]; simp
  · rw [ineg h, ineg (by simpa [Fin.lt_def] using h)]; simp

/-- general entry formula for `Jm`. -/
theorem Jm_apply (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ)
    (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (r c : Fin (2 * k + 3)) :
    Jm k a u d p q J' r c =
      if c.val = 1 then u * Jr k a u d p q J' r (i1 k) +
        (-d) * (Jr k a u d p q J' r (i2 k) - Jr k a u d p q J' r (i0 k))
      else if c.val = 2 then Jr k a u d p q J' r (i2 k) - Jr k a u d p q J' r (i0 k)
      else Jr k a u d p q J' r c := by
  have h12 : i1 k ≠ i2 k := by simp [i1, i2, Fin.ext_iff]
  by_cases hc1 : c.val = 1
  · have : c = i1 k := Fin.ext hc1
    subst this
    rw [ipos hc1]
    simp only [Jm, Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M1,
      Matrix.updateCol_ne h12, Matrix.updateCol_self]
    ring
  · rw [ineg hc1]
    have hc1' : c ≠ i1 k := fun e => hc1 (by rw [e]; rfl)
    by_cases hc2 : c.val = 2
    · have : c = i2 k := Fin.ext hc2
      subst this
      rw [ipos hc2]
      simp only [Jm, Matrix.updateCol_ne hc1', M1, Matrix.updateCol_self, smul_eq_mul]
      ring
    · rw [ineg hc2]
      have hc2' : c ≠ i2 k := fun e => hc2 (by rw [e]; rfl)
      simp only [Jm, Matrix.updateCol_ne hc1', M1, Matrix.updateCol_ne hc2']

section
variable (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ)

theorem Jr_low (r c : Fin (2 * k + 3)) (h : r.val < k + 2) :
    Jr k a u d p q J' r c =
      (dl c 0 + dl c 2) * p r - (dl c 1 * d + u * dl c 2) * q r - u * d * dQ k J' c r := by
  simp only [Jr, Matrix.of_apply]; rw [ipos h]

theorem Jr_high (r c : Fin (2 * k + 3)) (h : ¬ r.val < k + 2) :
    Jr k a u d p q J' r c = dP k J' c (r.val - (k + 2)) := by
  simp only [Jr, Jc, Matrix.of_apply]; rw [ineg h, ineg h]

theorem Jm_row_k1 (hp : p (k + 1) = 1) (hq : q (k + 1) = 0) (c : Fin (2 * k + 3)) :
    Jm k a u d p q J' ⟨k + 1, by omega⟩ c = if c.val = 0 then 1 else 0 := by
  rw [Jm_apply]
  have hrow : ∀ c, Jr k a u d p q J' ⟨k + 1, by omega⟩ c = (dl c 0 + dl c 2) * p (k + 1) -
      (dl c 1 * d + u * dl c 2) * q (k + 1) - u * d * dQ k J' c (k + 1) :=
    fun c => Jr_low k a u d p q J' _ c (show k + 1 < k + 2 by omega)
  simp only [hrow, hp, hq, dQ_ge k J' _ (k + 1) (by omega)]
  simp only [dl, i0, i1, i2]
  by_cases h1 : c.val = 1
  · simp [h1]
  · by_cases h2 : c.val = 2
    · simp [h2]
    · by_cases h0 : c.val = 0
      · simp [h0]
      · simp [h0, h1, h2]

theorem Jm_row_k (hq : q k = 1) (c : Fin (2 * k + 3)) :
    Jm k a u d p q J' ⟨k, by omega⟩ c =
      if c.val = 0 then p k else if c.val = 2 then -u else 0 := by
  rw [Jm_apply]
  have hrow : ∀ c, Jr k a u d p q J' ⟨k, by omega⟩ c = (dl c 0 + dl c 2) * p k -
      (dl c 1 * d + u * dl c 2) * q k - u * d * dQ k J' c k :=
    fun c => Jr_low k a u d p q J' _ c (show k < k + 2 by omega)
  simp only [hrow, hq, dQ_ge k J' _ k (le_refl k)]
  simp only [dl, i0, i1, i2]
  by_cases h1 : c.val = 1
  · simp [h1]; ring
  · by_cases h2 : c.val = 2
    · simp [h2]
    · by_cases h0 : c.val = 0
      · simp [h0]
      · simp [h0, h1, h2]

/-- the remaining minor after the two Laplace expansions. -/
def M4 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  ((Jm k a u d p q J').submatrix (Fin.succAbove (⟨k + 1, by omega⟩ : Fin (2 * k + 3)))
    Fin.succ).submatrix (Fin.succAbove (⟨k, by omega⟩ : Fin (2 * k + 2))) (Fin.succAbove 1)

theorem det_Jm_laplace (hp : p (k + 1) = 1) (hq : q (k + 1) = 0) (hqk : q k = 1) :
    (Jm k a u d p q J').det = (-1) ^ (k + 1) * ((-1) ^ (k + 1) * (-u) * (M4 k a u d p q J').det) := by
  rw [Matrix.det_succ_row (Jm k a u d p q J') ⟨k + 1, by omega⟩,
    Finset.sum_eq_single (0 : Fin (2 * k + 3))]
  · rw [Jm_row_k1 k a u d p q J' hp hq]
    simp only [Fin.val_zero, ite_true, add_zero, mul_one, Fin.succAbove_zero]
    congr 1
    rw [Matrix.det_succ_row _ ⟨k, by omega⟩, Finset.sum_eq_single (1 : Fin (2 * k + 2))]
    · have : ((Jm k a u d p q J').submatrix (Fin.succAbove (⟨k + 1, by omega⟩ : Fin (2 * k + 3)))
          Fin.succ) ⟨k, by omega⟩ 1 = -u := by
        simp only [Matrix.submatrix_apply]
        have e1 : (Fin.succAbove (⟨k + 1, by omega⟩ : Fin (2 * k + 3)) ⟨k, by omega⟩) =
            ⟨k, by omega⟩ := by
          ext; rw [val_succAbove]; simp
        rw [e1, Jm_row_k k a u d p q J' hqk,
          ineg (show ¬ ((1 : Fin (2 * k + 2)).succ.val = 0) by rw [Fin.val_succ, Fin.val_one]; omega),
          ipos (show (1 : Fin (2 * k + 2)).succ.val = 2 by rw [Fin.val_succ, Fin.val_one])]
      rw [this, M4]
      simp
    · intro j _ hj
      have hj' : j.val ≠ 1 := fun e => hj (Fin.ext (by simpa using e))
      have : ((Jm k a u d p q J').submatrix (Fin.succAbove (⟨k + 1, by omega⟩ : Fin (2 * k + 3)))
          Fin.succ) ⟨k, by omega⟩ j = 0 := by
        simp only [Matrix.submatrix_apply]
        have e1 : (Fin.succAbove (⟨k + 1, by omega⟩ : Fin (2 * k + 3)) ⟨k, by omega⟩) =
            ⟨k, by omega⟩ := by
          ext; rw [val_succAbove]; simp
        rw [e1, Jm_row_k k a u d p q J' hqk]
        simp [Fin.val_succ, hj']
      rw [this]; ring
    · simp
  · intro j _ hj
    have hj' : j.val ≠ 0 := fun e => hj (Fin.ext e)
    rw [Jm_row_k1 k a u d p q J' hp hq, ineg hj']
    ring
  · simp

end

/-- the row permutation relating the final minor to `J'`. -/
def sig (k : ℕ) : Equiv.Perm (Fin (2 * k + 1)) where
  toFun r := ⟨if r.val < k then k + 1 + r.val else r.val - k, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val < k + 1 then j.val + k else j.val - (k + 1), by split_ifs <;> omega⟩
  left_inv r := by
    apply Fin.ext
    simp only
    by_cases h : r.val < k
    · rw [ipos h, ineg (show ¬ (k + 1 + r.val < k + 1) by omega)]; omega
    · rw [ineg h, ipos (show r.val - k < k + 1 by omega)]; omega
  right_inv j := by
    apply Fin.ext
    simp only
    by_cases h : j.val < k + 1
    · rw [ipos h, ineg (show ¬ (j.val + k < k) by omega)]; omega
    · rw [ineg h, ipos (show j.val - (k + 1) < k by omega)]; omega

theorem sig_val (k : ℕ) (r : Fin (2 * k + 1)) :
    (sig k r).val = if r.val < k then k + 1 + r.val else r.val - k := rfl

section
variable (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ) (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ)

theorem M4_apply (r c : Fin (2 * k + 1)) :
    M4 k a u d p q J' r c = Jm k a u d p q J'
      ⟨if r.val < k then r.val else r.val + 2, by split_ifs <;> omega⟩
      ⟨if c.val = 0 then 1 else c.val + 2, by split_ifs <;> omega⟩ := by
  simp only [M4, Matrix.submatrix_apply]
  congr 1
  · apply Fin.ext
    rw [val_succAbove, val_succAbove]
    simp only
    split_ifs <;> omega
  · apply Fin.ext
    rw [Fin.val_succ, val_succAbove]
    by_cases h : c.val = 0 <;> simp [h]

theorem M4_eq (hJ0 : ∀ s (h : s < k), J' ⟨k + 1 + s, by omega⟩ ⟨0, by omega⟩ = 0) :
    M4 k a u d p q J' = Matrix.diagonal (fun r : Fin (2 * k + 1) => if r.val < k then -(u * d) else 1) *
      (J'.submatrix (sig k) id) *
      Matrix.diagonal (fun c : Fin (2 * k + 1) => if c.val = 0 then u else 1) := by
  ext r c
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, M4_apply]
  simp only [Matrix.submatrix_apply, id]
  by_cases hr : r.val < k
  · have hR : (⟨if r.val < k then r.val else r.val + 2, by rw [ipos hr]; omega⟩ : Fin (2 * k + 3)) =
        ⟨r.val, by omega⟩ := Fin.ext (by simp [hr])
    have hs : sig k r = ⟨k + 1 + r.val, by omega⟩ := Fin.ext (by rw [sig_val, ipos hr])
    rw [hR, hs, ipos hr]
    have hl : ∀ cc : Fin (2 * k + 3), Jr k a u d p q J' ⟨r.val, by omega⟩ cc =
        (dl cc 0 + dl cc 2) * p r - (dl cc 1 * d + u * dl cc 2) * q r -
          u * d * dQ k J' cc r := fun cc => Jr_low k a u d p q J' _ cc (show r.val < k + 2 by omega)
    by_cases hc : c.val = 0
    · have hC : (⟨if c.val = 0 then 1 else c.val + 2, by rw [ipos hc]; omega⟩ : Fin (2 * k + 3)) =
          i1 k := Fin.ext (by simp [hc, i1])
      have hc' : c = ⟨0, by omega⟩ := Fin.ext hc
      rw [hC, Jm_apply, ipos (show (i1 k).val = 1 from rfl), hl, hl, hl, hc', hJ0 r.val hr]
      simp only [dl, dQ, Wc, i0, i1, i2]
      rw [dpos hr, dpos hr, dpos hr]
      simp only [hJ0 r.val hr]
      simp
      ring
    · have hC : (⟨if c.val = 0 then 1 else c.val + 2, by rw [ineg hc]; omega⟩ : Fin (2 * k + 3)) =
          ⟨c.val + 2, by omega⟩ := Fin.ext (by simp [hc])
      rw [hC, Jm_apply, ineg (show ¬ (c.val + 2 = 1) by omega),
        ineg (show ¬ (c.val + 2 = 2) by omega), hl, ineg hc]
      simp only [dl, dQ, Wc]
      rw [dpos hr]
      simp only [show ¬ (c.val + 2 = 0) by omega, show ¬ (c.val + 2 = 1) by omega,
        show ¬ (c.val + 2 = 2) by omega, false_or]
      simp
  · have hR : (⟨if r.val < k then r.val else r.val + 2, by rw [ineg hr]; omega⟩ : Fin (2 * k + 3)) =
        ⟨r.val + 2, by omega⟩ := Fin.ext (by simp [hr])
    have hs : sig k r = ⟨r.val - k, by omega⟩ := Fin.ext (by rw [sig_val, ineg hr])
    rw [hR, hs, ineg hr]
    have hl : ∀ cc : Fin (2 * k + 3), Jr k a u d p q J' ⟨r.val + 2, by omega⟩ cc =
        dP k J' cc (r.val - k) := by
      intro cc
      rw [Jr_high k a u d p q J' _ cc (show ¬ (r.val + 2 < k + 2) by omega)]
      congr 1
      simp only
      omega
    have hrk : r.val - k < k + 1 := by omega
    by_cases hc : c.val = 0
    · have hC : (⟨if c.val = 0 then 1 else c.val + 2, by rw [ipos hc]; omega⟩ : Fin (2 * k + 3)) =
          i1 k := Fin.ext (by simp [hc, i1])
      have hc' : c = ⟨0, by omega⟩ := Fin.ext hc
      rw [hC, Jm_apply, ipos (show (i1 k).val = 1 from rfl), hl, hl, hl, hc']
      simp only [dP, Wc, i0, i1, i2]
      rw [dpos hrk, dpos hrk, dpos hrk]
      simp only [show ¬ (0 = 1) by omega, show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega,
        show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, true_or, or_true, false_or, ite_true]
      simp
      ring
    · have hC : (⟨if c.val = 0 then 1 else c.val + 2, by rw [ineg hc]; omega⟩ : Fin (2 * k + 3)) =
          ⟨c.val + 2, by omega⟩ := Fin.ext (by simp [hc])
      rw [hC, Jm_apply, ineg (show ¬ (c.val + 2 = 1) by omega),
        ineg (show ¬ (c.val + 2 = 2) by omega), hl, ineg hc]
      simp only [dP, Wc]
      rw [dpos hrk]
      simp only [show ¬ (c.val + 2 = 0) by omega, show ¬ (c.val + 2 = 1) by omega,
        show ¬ (c.val + 2 = 2) by omega, false_or]
      simp

end

theorem prod_range_ite_aux (x : ℝ) (N : ℕ) :
    ∏ i ∈ Finset.range N, (if i < N then x else 1) = x ^ N := by
  rw [Finset.prod_congr rfl (fun i hi => ipos (Finset.mem_range.mp hi)), Finset.prod_const,
    Finset.card_range]

theorem prod_range_ite (x : ℝ) (k : ℕ) : ∀ N, k ≤ N →
    ∏ i ∈ Finset.range N, (if i < k then x else 1) = x ^ k := by
  intro N hN
  induction N with
  | zero => have : k = 0 := by omega
            subst this; simp
  | succ N ih =>
    rcases Nat.lt_or_ge N k with h | h
    · -- N < k ≤ N+1, so k = N + 1
      have hk : k = N + 1 := by omega
      subst hk
      rw [Finset.prod_range_succ, ipos (show N < N + 1 by omega)]
      have : ∀ i ∈ Finset.range N, (if i < N + 1 then x else 1) = (if i < N then x else 1) := by
        intro i hi
        have := Finset.mem_range.mp hi
        rw [ipos (by omega), ipos this]
      rw [Finset.prod_congr rfl this, prod_range_ite_aux x N, pow_succ]
    · rw [Finset.prod_range_succ, ih h, ineg (show ¬ N < k by omega), mul_one]

theorem prod_s (k : ℕ) (x : ℝ) :
    ∏ r : Fin (2 * k + 1), (if r.val < k then x else 1) = x ^ k := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < k then x else 1) (2 * k + 1)]
  exact prod_range_ite x k (2 * k + 1) (by omega)

theorem prod_t (k : ℕ) (u : ℝ) :
    ∏ c : Fin (2 * k + 1), (if c.val = 0 then u else 1) = u := by
  rw [Fin.prod_univ_succ]
  simp

theorem C_main (k : ℕ) (a u d : ℝ) (p q : ℕ → ℝ)
    (J' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ)
    (hp : p (k + 1) = 1) (hq : q (k + 1) = 0) (hqk : q k = 1)
    (hJ0 : ∀ s (h : s < k), J' ⟨k + 1 + s, by omega⟩ ⟨0, by omega⟩ = 0) :
    u * (Jc k a u d p q J').det =
      -((Equiv.Perm.sign (sig k) : ℤ) : ℝ) * u ^ 2 * (-(u * d)) ^ k * J'.det := by
  rw [← det_Jm, det_Jm_laplace k a u d p q J' hp hq hqk, M4_eq k a u d p q J' hJ0,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_permute,
    prod_s, prod_t]
  have h1 : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (-(u * ((-(u * d)) ^ k * (((Equiv.Perm.sign (sig k) : ℤ) : ℝ) * J'.det) * u))) * h1

end CSJ33
section PartA

open Boundless.Problems.Curated.CatenarySingularLocus Polynomial Matrix

namespace CSJ33

/-- parameters of the sub-model on compartments 2..n (leak = θ 1). -/
def sh (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) : Fin (2 * (k + 1) - 1) → ℝ :=
  fun i => if i.val = 0 then θ ⟨1, by omega⟩ else θ ⟨i.val + 2, by omega⟩

theorem par_lt {n : ℕ} (θ : Fin (2 * n - 1) → ℝ) {i : ℕ} (h : i < 2 * n - 1) :
    par n θ i = θ ⟨i, h⟩ := by
  unfold par; simp [h]

theorem par_ge {n : ℕ} (θ : Fin (2 * n - 1) → ℝ) {i : ℕ} (h : ¬ i < 2 * n - 1) :
    par n θ i = 0 := by
  unfold par; simp [h]

theorem par_sh (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) (j : ℕ) :
    par (k + 1) (sh k θ) j = if j = 0 then par (k + 2) θ 1 else par (k + 2) θ (j + 2) := by
  by_cases hj : j = 0
  · subst hj
    rw [par_lt _ (by omega), par_lt _ (by omega)]
    simp [sh]
  · by_cases h : j < 2 * (k + 1) - 1
    · rw [par_lt _ h, par_lt (n := k + 2) θ (i := j + 2) (by omega)]
      simp [sh, hj]
    · rw [par_ge _ h, par_ge (n := k + 2) θ (i := j + 2) (by omega)]
      simp [hj]

/-- the catenary matrix entries as a function of natural indices. -/
def catN (n : ℕ) (θ : Fin (2 * n - 1) → ℝ) (i j : ℕ) : ℝ :=
  if i = j then
      -((if i = 0 then par n θ 0 else 0) + par n θ (2 * i + 2) +
        (if 0 < i then par n θ (2 * (i - 1) + 1) else 0))
    else if i + 1 = j then par n θ (2 * i + 1)
    else if j + 1 = i then par n θ (2 * j + 2)
    else 0

theorem cat_eq (n : ℕ) (θ : Fin (2 * n - 1) → ℝ) (i j : Fin n) :
    catenaryMatrix n θ i j = catN n θ i j := by
  simp only [catenaryMatrix, catN, Matrix.of_apply, Fin.ext_iff]

theorem catN_succ (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) (i j : ℕ) :
    catN (k + 2) θ (i + 1) (j + 1) = catN (k + 1) (sh k θ) i j := by
  unfold catN
  simp only [par_sh]
  rcases i with _ | i <;> rcases j with _ | j <;> simp <;> ring_nf

theorem cat_succ (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) (i j : Fin (k + 1)) :
    catenaryMatrix (k + 2) θ i.succ j.succ = catenaryMatrix (k + 1) (sh k θ) i j := by
  rw [cat_eq, cat_eq, Fin.val_succ, Fin.val_succ, catN_succ]

theorem charPoly_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : charPoly M = M.charpoly := by
  unfold charPoly Matrix.charpoly
  congr 1

theorem minor_eq (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) :
    minorMatrix (k + 2) θ = catenaryMatrix (k + 1) (sh k θ) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [minorMatrix, Matrix.of_apply]
  rw [dpos ⟨by omega, by omega⟩]
  have := cat_succ k θ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  simpa [Fin.succ] using this

theorem I2 (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) :
    charPoly (minorMatrix (k + 2) θ) = charPoly (catenaryMatrix (k + 1) (sh k θ)) := by
  rw [minor_eq]

theorem minor_succ (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) (i j : Fin k) :
    catenaryMatrix (k + 2) θ i.succ.succ j.succ.succ = minorMatrix (k + 1) (sh k θ) i j := by
  rw [cat_succ]
  simp only [minorMatrix, Matrix.of_apply]
  rw [dpos ⟨by omega, by omega⟩]
  rfl

theorem tri_det {R : Type*} [CommRing R] (k : ℕ) (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R)
    (h0 : ∀ i : Fin k, M 0 i.succ.succ = 0) (h1 : ∀ i : Fin k, M i.succ.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      M 0 1 * M 1 0 * (M.submatrix (fun i : Fin k => i.succ.succ) (fun i => i.succ.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun i _ => by rw [h0 i]; ring),
    Matrix.det_succ_column_zero (M.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))),
    Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ => by
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.one_succAbove_zero]
      rw [h1 i]; ring)]
  have e : (M.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ =
      M.submatrix (fun i : Fin k => i.succ.succ) (fun i => i.succ.succ) := by
    ext i j
    simp [Fin.one_succAbove_succ]
  rw [e]
  simp [Fin.succ_zero_eq_one]
  ring

theorem I1 (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) :
    charPoly (catenaryMatrix (k + 2) θ) =
      (X + C (θ ⟨0, by omega⟩ + θ ⟨2, by omega⟩)) * charPoly (catenaryMatrix (k + 1) (sh k θ)) -
        C (θ ⟨1, by omega⟩ * θ ⟨2, by omega⟩) * charPoly (minorMatrix (k + 1) (sh k θ)) := by
  conv_lhs => unfold charPoly
  rw [tri_det]
  · have hA : (Matrix.of fun i j : Fin (k + 2) =>
        (if i = j then (X : ℝ[X]) else 0) - C (catenaryMatrix (k + 2) θ i j)).submatrix Fin.succ
          Fin.succ = Matrix.of fun i j : Fin (k + 1) =>
        (if i = j then (X : ℝ[X]) else 0) - C (catenaryMatrix (k + 1) (sh k θ) i j) := by
      ext i j
      simp [cat_succ]
    have hB : (Matrix.of fun i j : Fin (k + 2) =>
        (if i = j then (X : ℝ[X]) else 0) - C (catenaryMatrix (k + 2) θ i j)).submatrix
          (fun i : Fin k => i.succ.succ) (fun i => i.succ.succ) =
        Matrix.of fun i j : Fin k =>
          (if i = j then (X : ℝ[X]) else 0) - C (minorMatrix (k + 1) (sh k θ) i j) := by
      ext i j
      simp [minor_succ]
    rw [hA, hB]
    change _ = _ * charPoly _ - _ * charPoly _
    have e00 : catenaryMatrix (k + 2) θ 0 0 = -(θ ⟨0, by omega⟩ + θ ⟨2, by omega⟩) := by
      rw [cat_eq]; unfold catN; simp [par_lt _ (show 0 < 2 * (k + 2) - 1 by omega),
        par_lt _ (show 2 < 2 * (k + 2) - 1 by omega)]
    have e01 : catenaryMatrix (k + 2) θ 0 1 = θ ⟨1, by omega⟩ := by
      rw [cat_eq]; unfold catN; simp [par_lt _ (show 1 < 2 * (k + 2) - 1 by omega)]
    have e10 : catenaryMatrix (k + 2) θ 1 0 = θ ⟨2, by omega⟩ := by
      rw [cat_eq]; unfold catN; simp [par_lt _ (show 2 < 2 * (k + 2) - 1 by omega)]
    simp only [Matrix.of_apply, e00, e01, e10,
      show (0 : Fin (k + 2)) ≠ 1 from by simp,
      show (1 : Fin (k + 2)) ≠ 0 from by simp, zero_sub, map_neg, map_add,
      map_mul, ite_true, ite_false]
    unfold charPoly
    ring_nf
    rfl
  · intro i
    simp only [Matrix.of_apply, cat_eq]
    unfold catN
    simp [(Fin.succ_ne_zero _).symm]
  · intro i
    simp only [Matrix.of_apply, cat_eq]
    unfold catN
    simp

end CSJ33
end PartA

/-! ## Part B: derivatives and assembly -/

namespace CSJ33

open Boundless.Problems.Curated.CatenarySingularLocus Polynomial Matrix

theorem cp_top {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : (charPoly M).coeff m = 1 := by
  rw [charPoly_eq]
  have h := (Matrix.charpoly_monic M).coeff_natDegree
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h

theorem cp_high {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (s : ℕ) (hs : m < s) :
    (charPoly M).coeff s = 0 := by
  rw [charPoly_eq]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact hs

section
variable (k : ℕ)

noncomputable def pc (θ : Fin (2 * (k + 2) - 1) → ℝ) (s : ℕ) : ℝ :=
  (charPoly (catenaryMatrix (k + 1) (sh k θ))).coeff s

noncomputable def qc (θ : Fin (2 * (k + 2) - 1) → ℝ) (s : ℕ) : ℝ :=
  (charPoly (minorMatrix (k + 1) (sh k θ))).coeff s

theorem coeffMap_succ (θ : Fin (2 * (k + 2) - 1) → ℝ) (r : Fin (2 * (k + 2) - 1)) :
    coeffMap (k + 2) θ r =
      if r.val < k + 2 then
        (if r.val = 0 then 0 else pc k θ (r.val - 1)) +
          (θ ⟨0, by omega⟩ + θ ⟨2, by omega⟩) * pc k θ r.val -
          θ ⟨1, by omega⟩ * θ ⟨2, by omega⟩ * qc k θ r.val
      else pc k θ (r.val - (k + 2)) := by
  unfold coeffMap
  by_cases h : r.val < k + 2
  · rw [ipos h, ipos h, I1]
    rw [Polynomial.coeff_sub, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul]
    unfold pc qc
    rcases Nat.eq_zero_or_pos r.val with h0 | h0
    · rw [ipos h0, h0, Polynomial.coeff_X_mul_zero]
    · rw [ineg (show ¬ r.val = 0 by omega)]
      obtain ⟨s, hs⟩ : ∃ s, r.val = s + 1 := ⟨r.val - 1, by omega⟩
      rw [hs, Polynomial.coeff_X_mul]
      simp
  · rw [ineg h, ineg h, I2]
    rfl

theorem pc_eq (θ : Fin (2 * (k + 2) - 1) → ℝ) (s : ℕ) (hs : s < k + 1) :
    pc k θ s = coeffMap (k + 1) (sh k θ) ⟨s, by omega⟩ := by
  unfold coeffMap pc
  rw [ipos (show (⟨s, by omega⟩ : Fin (2 * (k + 1) - 1)).val < k + 1 from hs)]

theorem qc_eq (θ : Fin (2 * (k + 2) - 1) → ℝ) (s : ℕ) (hs : s < k) :
    qc k θ s = coeffMap (k + 1) (sh k θ) ⟨k + 1 + s, by omega⟩ := by
  unfold coeffMap qc
  rw [ineg (show ¬ (k + 1 + s < k + 1) by omega)]
  congr 1
  simp

theorem pc_hi (θ : Fin (2 * (k + 2) - 1) → ℝ) (s : ℕ) (hs : ¬ s < k + 1) :
    pc k θ s = if s = k + 1 then 1 else 0 := by
  unfold pc
  by_cases h : s = k + 1
  · rw [ipos h, h, cp_top]
  · rw [ineg h, cp_high _ _ (by omega)]

theorem qc_hi (θ : Fin (2 * (k + 2) - 1) → ℝ) (s : ℕ) (hs : ¬ s < k) :
    qc k θ s = if s = k then 1 else 0 := by
  unfold qc
  by_cases h : s = k
  · rw [ipos h, h]
    exact cp_top (m := k) _
  · rw [ineg h]
    exact cp_high (m := k) _ _ (by omega)

theorem sh_update_02 (θ : Fin (2 * (k + 2) - 1) → ℝ) (c : Fin (2 * (k + 2) - 1)) (t : ℝ)
    (hc : c.val = 0 ∨ c.val = 2) : sh k (Function.update θ c t) = sh k θ := by
  funext i
  simp only [sh, Function.update_apply, Fin.ext_iff]
  by_cases hi : i.val = 0
  · have h1 : ¬ (1 = c.val) := by omega
    simp [hi, h1]
  · have h2 : ¬ (i.val + 2 = c.val) := by omega
    simp [hi, h2]

theorem sh_update_1 (θ : Fin (2 * (k + 2) - 1) → ℝ) (c : Fin (2 * (k + 2) - 1)) (t : ℝ)
    (hc : c.val = 1) :
    sh k (Function.update θ c t) = Function.update (sh k θ) ⟨0, by omega⟩ t := by
  funext i
  simp only [sh, Function.update_apply, Fin.ext_iff]
  by_cases hi : i.val = 0
  · simp [hi, hc]
  · have h2 : ¬ (i.val + 2 = c.val) := by omega
    simp [hi, h2]

theorem sh_update_3 (θ : Fin (2 * (k + 2) - 1) → ℝ) (c : Fin (2 * (k + 2) - 1)) (t : ℝ)
    (hc : 3 ≤ c.val) :
    sh k (Function.update θ c t) = Function.update (sh k θ) ⟨c.val - 2, by omega⟩ t := by
  funext i
  simp only [sh, Function.update_apply, Fin.ext_iff]
  by_cases hi : i.val = 0
  · have h1 : ¬ (1 = c.val) := by omega
    have h2 : ¬ (0 = c.val - 2) := by omega
    simp [hi, h1, h2]
  · by_cases h : i.val = c.val - 2
    · have hc2 : ¬ (c.val - 2 = 0) := by omega
      have h3 : c.val - 2 + 2 = c.val := by omega
      simp [h, hc2, h3]
    · have h2 : ¬ (i.val + 2 = c.val) := by omega
      simp [hi, h, h2]

/-- derivative of a coefficient of the sub-model along a coordinate line of `θ`. -/
theorem hasDeriv_W (θ : Fin (2 * (k + 2) - 1) → ℝ)
    (J' : Matrix (Fin (2 * (k + 1) - 1)) (Fin (2 * (k + 1) - 1)) ℝ)
    (hJ' : IsJacobianAt (k + 1) (sh k θ) J') (c : Fin (2 * (k + 2) - 1)) (g : Fin (2 * k + 1)) :
    HasDerivAt (fun t => coeffMap (k + 1) (sh k (Function.update θ c t)) g) (Wc k J' c g)
      (θ c) := by
  by_cases h02 : c.val = 0 ∨ c.val = 2
  · simp only [sh_update_02 k θ c _ h02]
    unfold Wc
    rw [ipos h02]
    exact hasDerivAt_const _ _
  · by_cases h1 : c.val = 1
    · simp only [sh_update_1 k θ c _ h1]
      unfold Wc
      rw [ineg h02, ipos h1]
      have hv : sh k θ ⟨0, by omega⟩ = θ c := by
        unfold sh; rw [ipos rfl]; congr 1; exact Fin.ext h1.symm
      have := hJ' g ⟨0, by omega⟩
      rw [hv] at this
      exact this
    · have h3 : 3 ≤ c.val := by omega
      simp only [sh_update_3 k θ c _ h3]
      unfold Wc
      rw [ineg h02, ineg h1]
      have hv : sh k θ ⟨c.val - 2, by omega⟩ = θ c := by
        unfold sh; rw [ineg (show ¬ (c.val - 2 = 0) by omega)]; congr 1; apply Fin.ext; simp; omega
      have := hJ' g ⟨c.val - 2, by omega⟩
      rw [hv] at this
      exact this

theorem hasDeriv_pc (θ : Fin (2 * (k + 2) - 1) → ℝ)
    (J' : Matrix (Fin (2 * (k + 1) - 1)) (Fin (2 * (k + 1) - 1)) ℝ)
    (hJ' : IsJacobianAt (k + 1) (sh k θ) J') (c : Fin (2 * (k + 2) - 1)) (s : ℕ) :
    HasDerivAt (fun t => pc k (Function.update θ c t) s) (dP k J' c s) (θ c) := by
  by_cases hs : s < k + 1
  · simp only [pc_eq k _ s hs]
    unfold dP
    rw [dpos hs]
    exact hasDeriv_W k θ J' hJ' c ⟨s, by omega⟩
  · simp only [pc_hi k _ s hs]
    unfold dP
    rw [dneg hs]
    exact hasDerivAt_const _ _

theorem hasDeriv_qc (θ : Fin (2 * (k + 2) - 1) → ℝ)
    (J' : Matrix (Fin (2 * (k + 1) - 1)) (Fin (2 * (k + 1) - 1)) ℝ)
    (hJ' : IsJacobianAt (k + 1) (sh k θ) J') (c : Fin (2 * (k + 2) - 1)) (s : ℕ) :
    HasDerivAt (fun t => qc k (Function.update θ c t) s) (dQ k J' c s) (θ c) := by
  by_cases hs : s < k
  · simp only [qc_eq k _ s hs]
    unfold dQ
    rw [dpos hs]
    exact hasDeriv_W k θ J' hJ' c ⟨k + 1 + s, by omega⟩
  · simp only [qc_hi k _ s hs]
    unfold dQ
    rw [dneg hs]
    exact hasDerivAt_const _ _

theorem hasDeriv_coord {N : ℕ} (θ : Fin N → ℝ) (c : Fin N) (i : ℕ) (hi : i < N) :
    HasDerivAt (fun t => Function.update θ c t ⟨i, hi⟩) (dl c i) (θ c) := by
  unfold dl
  by_cases h : c.val = i
  · have : c = ⟨i, hi⟩ := Fin.ext h
    subst this
    rw [ipos rfl]
    simp only [Function.update_self]
    exact hasDerivAt_id _
  · rw [ineg h]
    have : ∀ t, Function.update θ c t ⟨i, hi⟩ = θ ⟨i, hi⟩ := by
      intro t
      rw [Function.update_apply, ineg]
      intro e; exact h (by rw [← e])
    simp only [this]
    exact hasDerivAt_const _ _

theorem hasDeriv_main (θ : Fin (2 * (k + 2) - 1) → ℝ)
    (J' : Matrix (Fin (2 * (k + 1) - 1)) (Fin (2 * (k + 1) - 1)) ℝ)
    (hJ' : IsJacobianAt (k + 1) (sh k θ) J') (r c : Fin (2 * (k + 2) - 1)) :
    HasDerivAt (fun t => coeffMap (k + 2) (Function.update θ c t) r)
      (Jc k (θ ⟨0, by omega⟩ + θ ⟨2, by omega⟩) (θ ⟨1, by omega⟩) (θ ⟨2, by omega⟩)
        (pc k θ) (qc k θ) J' r c) (θ c) := by
  simp only [coeffMap_succ]
  by_cases hr : r.val < k + 2
  · simp only [ipos hr]
    have hite : HasDerivAt (fun t => if r.val = 0 then (0 : ℝ) else
        pc k (Function.update θ c t) (r.val - 1))
        (if r.val = 0 then 0 else dP k J' c (r.val - 1)) (θ c) := by
      by_cases h0 : r.val = 0
      · simp only [ipos h0]; exact hasDerivAt_const _ _
      · simp only [ineg h0]; exact hasDeriv_pc k θ J' hJ' c _
    have H0 := HasDerivAt.add (hasDeriv_coord θ c 0 (by omega)) (hasDeriv_coord θ c 2 (by omega))
    have H1 := HasDerivAt.mul H0 (hasDeriv_pc k θ J' hJ' c r.val)
    have H2 := HasDerivAt.mul (hasDeriv_coord θ c 1 (by omega)) (hasDeriv_coord θ c 2 (by omega))
    have H3 := HasDerivAt.mul H2 (hasDeriv_qc k θ J' hJ' c r.val)
    have H := HasDerivAt.sub (HasDerivAt.add hite H1) H3
    convert H using 1
    simp only [Function.update_eq_self, Jc, Matrix.of_apply, Pi.add_apply, Pi.mul_apply]
    rw [ipos hr]
    ring
  · simp only [ineg hr]
    convert hasDeriv_pc k θ J' hJ' c (r.val - (k + 2)) using 1
    simp only [Jc, Matrix.of_apply]
    rw [ineg hr]

end

end CSJ33

/-! ## Part D: induction -/

namespace CSJ33

open Boundless.Problems.Curated.CatenarySingularLocus Matrix

theorem par_update {n : ℕ} (θ : Fin (2 * n - 1) → ℝ) (c : Fin (2 * n - 1)) (t : ℝ) (j : ℕ) :
    par n (Function.update θ c t) j = if j = c.val then t else par n θ j := by
  by_cases h : j < 2 * n - 1
  · rw [par_lt _ h, par_lt _ h, Function.update_apply]
    by_cases hj : j = c.val
    · rw [ipos (Fin.ext hj), ipos hj]
    · rw [ineg (fun e => hj (by rw [← e])), ineg hj]
  · rw [par_ge _ h, par_ge _ h, ineg (by have := c.isLt; omega)]

theorem minor_update0 (n : ℕ) (θ : Fin (2 * n - 1) → ℝ) (h0 : 0 < 2 * n - 1) (t : ℝ) :
    minorMatrix n (Function.update θ ⟨0, h0⟩ t) = minorMatrix n θ := by
  ext i j
  simp only [minorMatrix, Matrix.of_apply]
  by_cases hij : i.val + 1 < n ∧ j.val + 1 < n
  · rw [dpos hij, dpos hij, cat_eq, cat_eq]
    unfold catN
    simp only [par_update]
    simp
  · rw [dneg hij, dneg hij]

theorem hJ0_of (k : ℕ) (θ' : Fin (2 * (k + 1) - 1) → ℝ)
    (J' : Matrix (Fin (2 * (k + 1) - 1)) (Fin (2 * (k + 1) - 1)) ℝ)
    (hJ' : IsJacobianAt (k + 1) θ' J') (s : ℕ) (hs : s < k) :
    J' ⟨k + 1 + s, by omega⟩ ⟨0, by omega⟩ = 0 := by
  have h := hJ' ⟨k + 1 + s, by omega⟩ ⟨0, by omega⟩
  have hf : (fun t => coeffMap (k + 1) (Function.update θ' ⟨0, by omega⟩ t) ⟨k + 1 + s, by omega⟩) =
      fun _ => coeffMap (k + 1) θ' ⟨k + 1 + s, by omega⟩ := by
    funext t
    unfold coeffMap
    rw [ineg (show ¬ (k + 1 + s < k + 1) by omega), ineg (show ¬ (k + 1 + s < k + 1) by omega),
      minor_update0]
  rw [hf] at h
  exact h.unique (hasDerivAt_const _ _)

theorem mono_rec (k : ℕ) (θ : Fin (2 * (k + 2) - 1) → ℝ) :
    monomial (k + 2) θ =
      θ ⟨1, by omega⟩ ^ (k + 1) * θ ⟨2, by omega⟩ ^ k * monomial (k + 1) (sh k θ) := by
  have p1 : par (k + 2) θ 1 = θ ⟨1, by omega⟩ := par_lt _ (by omega)
  have p2 : par (k + 2) θ 2 = θ ⟨2, by omega⟩ := par_lt _ (by omega)
  rcases k with _ | k
  · unfold monomial
    simp [p1]
  · unfold monomial
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => (par (k + 1 + 2) θ (2 * j + 2) *
        par (k + 1 + 2) θ (2 * j + 3)) ^ (k + 1 + 2 - (j + 2))) (k + 1 + 2 - 2),
      Fin.prod_univ_eq_prod_range (fun j : ℕ => (par (k + 1 + 1) (sh (k + 1) θ) (2 * j + 2) *
        par (k + 1 + 1) (sh (k + 1) θ) (2 * j + 3)) ^ (k + 1 + 1 - (j + 2))) (k + 1 + 1 - 2),
      show k + 1 + 2 - 2 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
      Finset.prod_range_succ']
    have hp : ∀ j ∈ Finset.range k,
        (par (k + 1 + 2) θ (2 * (j + 1) + 2) * par (k + 1 + 2) θ (2 * (j + 1) + 3)) ^
          (k + 1 + 2 - ((j + 1) + 2)) =
        (par (k + 1 + 1) (sh (k + 1) θ) (2 * j + 2) *
          par (k + 1 + 1) (sh (k + 1) θ) (2 * j + 3)) ^ (k + 1 + 1 - (j + 2)) := by
      intro j _
      rw [par_sh, par_sh, ineg (by omega), ineg (by omega),
        show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by ring, show 2 * j + 3 + 2 = 2 * (j + 1) + 3 by ring,
        show k + 1 + 1 - (j + 2) = k + 1 + 2 - ((j + 1) + 2) by omega]
    rw [Finset.prod_congr rfl hp]
    have p3 : par (k + 1 + 1) (sh (k + 1) θ) 1 = par (k + 1 + 2) θ 3 := by
      rw [par_sh, ineg (by omega)]
    rw [p3, p1, p2]
    have e1 : k + 1 + 2 - 1 = k + 1 + 1 := by omega
    have e2 : k + 1 + 2 - (0 + 2) = k + 1 := by omega
    have e3 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [e1, e2, e3]
    simp only [mul_zero, zero_add]
    ring

/-- base case `n = 1`. -/
theorem coeffMap_one (θ : Fin (2 * 1 - 1) → ℝ) (r : Fin (2 * 1 - 1)) : coeffMap 1 θ r = θ 0 := by
  have hr : r.val = 0 := by have := r.isLt; omega
  unfold coeffMap
  rw [ipos (show r.val < 1 by omega), hr]
  unfold charPoly
  rw [Matrix.det_fin_one]
  simp [catenaryMatrix, par]

theorem base :
    (∀ θ : Fin (2 * (0 + 1) - 1) → ℝ, ∃ J, IsJacobianAt (0 + 1) θ J) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ ∀ θ J, IsJacobianAt (0 + 1) θ J → J.det = κ * monomial (0 + 1) θ := by
  have hd : ∀ (θ : Fin (2 * 1 - 1) → ℝ) (r k : Fin (2 * 1 - 1)),
      HasDerivAt (fun t => coeffMap 1 (Function.update θ k t) r) 1 (θ k) := by
    intro θ r k
    have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
    subst hk
    simp only [coeffMap_one, Function.update_self]
    exact hasDerivAt_id _
  refine ⟨fun θ => ⟨Matrix.of fun _ _ => 1, fun r k => hd θ r k⟩, 1, one_ne_zero, ?_⟩
  intro θ J hJ
  have hJ00 : J 0 0 = 1 := (hJ 0 0).unique (hd θ 0 0)
  have hm : monomial 1 θ = 1 := by simp [monomial]
  show J.det = 1 * monomial 1 θ
  rw [hm, Matrix.det_fin_one, hJ00]
  ring

theorem step (k : ℕ)
    (ih : (∀ θ : Fin (2 * (k + 1) - 1) → ℝ, ∃ J, IsJacobianAt (k + 1) θ J) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ ∀ θ J, IsJacobianAt (k + 1) θ J → J.det = κ * monomial (k + 1) θ) :
    (∀ θ : Fin (2 * (k + 2) - 1) → ℝ, ∃ J, IsJacobianAt (k + 2) θ J) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ ∀ θ J, IsJacobianAt (k + 2) θ J → J.det = κ * monomial (k + 2) θ := by
  obtain ⟨hex, κ', hκ', hdet⟩ := ih
  refine ⟨fun θ => ?_, -((Equiv.Perm.sign (sig k) : ℤ) : ℝ) * (-1) ^ k * κ', ?_, ?_⟩
  · obtain ⟨J', hJ'⟩ := hex (sh k θ)
    exact ⟨_, fun r c => hasDeriv_main k θ J' hJ' r c⟩
  · have hs : ((Equiv.Perm.sign (sig k) : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (sig k)) with h | h <;> simp [h]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero _ (by norm_num))) hκ'
  · intro θ J hJ
    obtain ⟨J', hJ'⟩ := hex (sh k θ)
    have hJeq : J = Jc k (θ ⟨0, by omega⟩ + θ ⟨2, by omega⟩) (θ ⟨1, by omega⟩) (θ ⟨2, by omega⟩)
        (pc k θ) (qc k θ) J' := by
      ext r c
      exact (hJ r c).unique (hasDeriv_main k θ J' hJ' r c)
    rw [hJeq, mono_rec]
    by_cases hu : θ ⟨1, by omega⟩ = 0
    · rw [hu, Jc_zero]
      simp
    · have hp : pc k θ (k + 1) = 1 := by
        rw [pc_hi k θ (k + 1) (by omega), ipos rfl]
      have hq : qc k θ (k + 1) = 0 := by
        rw [qc_hi k θ (k + 1) (by omega), ineg (by omega)]
      have hqk : qc k θ k = 1 := by
        rw [qc_hi k θ k (by omega), ipos rfl]
      have H := C_main k (θ ⟨0, by omega⟩ + θ ⟨2, by omega⟩) (θ ⟨1, by omega⟩) (θ ⟨2, by omega⟩)
        (pc k θ) (qc k θ) J' hp hq hqk (fun s hs => hJ0_of k (sh k θ) J' hJ' s hs)
      rw [hdet (sh k θ) J' hJ'] at H
      apply mul_left_cancel₀ hu
      rw [H]
      ring

theorem main : ∀ k : ℕ, (∀ θ : Fin (2 * (k + 1) - 1) → ℝ, ∃ J, IsJacobianAt (k + 1) θ J) ∧
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ θ J, IsJacobianAt (k + 1) θ J → J.det = κ * monomial (k + 1) θ := by
  intro k
  induction k with
  | zero => exact base
  | succ k ih => exact step k ih

end CSJ33

theorem BR.solution : Boundless.Problems.Curated.CatenarySingularLocus.Goal := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact (CSJ33.main (k + 1)).2
