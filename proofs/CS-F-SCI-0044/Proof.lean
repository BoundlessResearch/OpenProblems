import Boundless.Problems.Curated.SchurOrderingPerturbationSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic

open scoped BigOperators
open Matrix

namespace SOPS

variable {n : ℕ}

lemma abs_sum_le' {f : Fin n → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ n * B := by
  calc |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => h i
  _ = n * B := by simp

lemma colsum {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (b : Fin n) :
    ∑ k, Q k b ^ 2 = 1 := by
  have h := congrFun (congrFun hQ b) b
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h
  rw [← h]; exact Finset.sum_congr rfl fun k _ => sq _

lemma Q_le_one {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (a b : Fin n) : |Q a b| ≤ 1 := by
  have h := colsum hQ b
  have : Q a b ^ 2 ≤ ∑ k, Q k b ^ 2 :=
    Finset.single_le_sum (f := fun k => Q k b ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ a)
  rw [h] at this
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma R_apply (Q S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Qᵀ * S * Q) i j = ∑ l, ∑ k, Q k i * S k l * Q l j := by
  simp [Matrix.mul_apply, Finset.sum_mul]

lemma R_le {Q S : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (hS : ∀ i j, |S i j| ≤ 1)
    (i j : Fin n) : |(Qᵀ * S * Q) i j| ≤ (n : ℝ) ^ 2 := by
  rw [R_apply]
  have : |∑ l, ∑ k, Q k i * S k l * Q l j| ≤ n * (n * 1) := by
    apply abs_sum_le'; intro l
    apply abs_sum_le'; intro k
    rw [abs_mul, abs_mul]
    calc |Q k i| * |S k l| * |Q l j| ≤ 1 * 1 * 1 := by
          gcongr
          · exact Q_le_one hQ _ _
          · exact hS _ _
          · exact Q_le_one hQ _ _
      _ = 1 := by ring
  calc _ ≤ (n : ℝ) * (n * 1) := this
    _ = (n : ℝ) ^ 2 := by ring


/-- Common hypotheses: `T` is a Schur form of `D + ε S`. -/
lemma identities (S Q T : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (hskew : Sᵀ = -S)
    (hQ2 : Q * Qᵀ = 1)
    (hT : T = Qᵀ * (diagonal (fun i : Fin n => ((i : ℕ) : ℝ) + 1) + ε • S) * Q) :
    (∀ i j, T i j - T j i = 2 * ε * (Qᵀ * S * Q) i j) ∧
    (∀ k i, ∑ j, Q k j * (T j i + T i j) = 2 * ((((k : ℕ) : ℝ) + 1) * Q k i)) := by
  set D := diagonal (fun i : Fin n => ((i : ℕ) : ℝ) + 1) with hD
  have hDt : Dᵀ = D := diagonal_transpose _
  have hTt : Tᵀ = Qᵀ * (D - ε • S) * Q := by
    rw [hT, transpose_mul, transpose_mul, transpose_transpose, transpose_add, transpose_smul,
      hskew, hDt, smul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
  have h1 : T - Tᵀ = (2 * ε) • (Qᵀ * S * Q) := by
    rw [hTt, hT, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have : (D + ε • S) - (D - ε • S) = (2 * ε) • S := by rw [two_mul, add_smul]; abel
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have hQT : Q * T = (D + ε • S) * Q := by
    rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  have hQTt : Q * Tᵀ = (D - ε • S) * Q := by
    rw [hTt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  have h2 : Q * (T + Tᵀ) = (2 : ℝ) • (D * Q) := by
    rw [Matrix.mul_add, hQT, hQTt, ← Matrix.add_mul]
    have : (D + ε • S) + (D - ε • S) = (2 : ℝ) • D := by rw [two_smul]; abel
    rw [this, Matrix.smul_mul]
  refine ⟨fun i j => ?_, fun k i => ?_⟩
  · have := congrFun (congrFun h1 i) j
    simpa [sub_apply, transpose_apply, smul_apply, smul_eq_mul] using this
  · have := congrFun (congrFun h2 k) i
    rw [Matrix.smul_apply, hD, diagonal_mul] at this
    simpa [Matrix.mul_apply, add_apply, transpose_apply, smul_eq_mul] using this


lemma offdiag_small (S Q T : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) (ε : ℝ)
    (hε : 0 ≤ ε) (hS : ∀ i j, |S i j| ≤ 1) (hQ1 : Qᵀ * Q = 1)
    (hup : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → T i j = 0)
    (hdiag : ∀ i, |T i i - (((π i : ℕ) : ℝ) + 1)| < 1 / 4)
    (hid1 : ∀ i j, T i j - T j i = 2 * ε * (Qᵀ * S * Q) i j)
    (hid2 : ∀ k i, ∑ j, Q k j * (T j i + T i j) = 2 * ((((k : ℕ) : ℝ) + 1) * Q k i))
    (k i : Fin n) (hk : k ≠ π i) : |Q k i| ≤ 2 * ε * (n : ℝ) ^ 3 := by
  set u : Fin n → ℝ := fun j => T j i + T i j - if j = i then 2 * T i i else 0 with hu
  have hsum : ∑ j, Q k j * u j = 2 * ((((k : ℕ) : ℝ) + 1) - T i i) * Q k i := by
    simp only [hu, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hid2]
    ring
  have hub : ∀ j, |u j| ≤ 2 * ε * (n : ℝ) ^ 2 := by
    intro j
    rcases lt_trichotomy (j : ℕ) (i : ℕ) with h | h | h
    · have hji : j ≠ i := fun e => by rw [e] at h; exact lt_irrefl _ h
      have h0 := hup i j h
      have : u j = 2 * ε * (Qᵀ * S * Q) j i := by
        rw [hu]; simp only [hji, ↓reduceIte]; rw [← hid1, h0]; ring
      rw [this, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ε)]
      exact mul_le_mul_of_nonneg_left (R_le hQ1 hS j i) (by positivity)
    · have : j = i := Fin.ext h
      subst this
      have : u j = 0 := by rw [hu]; simp only [↓reduceIte]; ring
      rw [this, abs_zero]; positivity
    · have hji : j ≠ i := fun e => by rw [e] at h; exact lt_irrefl _ h
      have h0 := hup j i h
      have : u j = 2 * ε * (Qᵀ * S * Q) i j := by
        rw [hu]; simp only [hji, ↓reduceIte]; rw [← hid1, h0]; ring
      rw [this, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ε)]
      exact mul_le_mul_of_nonneg_left (R_le hQ1 hS i j) (by positivity)
  have hbound : |∑ j, Q k j * u j| ≤ n * (2 * ε * (n : ℝ) ^ 2) := by
    apply abs_sum_le'; intro j
    rw [abs_mul]
    calc |Q k j| * |u j| ≤ 1 * (2 * ε * (n : ℝ) ^ 2) :=
          mul_le_mul (Q_le_one hQ1 k j) (hub j) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [hsum, abs_mul, abs_mul] at hbound
  have hgap : 3 / 4 ≤ |(((k : ℕ) : ℝ) + 1) - T i i| := by
    have hne : (k : ℕ) ≠ (π i : ℕ) := fun e => hk (Fin.ext e)
    have hd := abs_lt.mp (hdiag i)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : ((k : ℕ) : ℝ) + 1 ≤ ((π i : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm]; exact le_abs.mpr (Or.inl (by linarith))
    · have : ((π i : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h
      exact le_abs.mpr (Or.inl (by linarith))
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [h2] at hbound
  have hQ0 := abs_nonneg (Q k i)
  have : 3 / 4 * |Q k i| ≤ |(((k : ℕ) : ℝ) + 1) - T i i| * |Q k i| :=
    mul_le_mul_of_nonneg_right hgap hQ0
  have hpos : 0 ≤ ε * (n : ℝ) ^ 3 := by positivity
  nlinarith


lemma entry_close (S Q : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hS : ∀ i j, |S i j| ≤ 1) (hQ1 : Qᵀ * Q = 1)
    (hoff : ∀ k i, k ≠ π i → |Q k i| ≤ δ) (i j : Fin n) :
    |(Qᵀ * S * Q) i j - Q (π i) i * S (π i) (π j) * Q (π j) j| ≤ n * (n * δ) := by
  have hZ : Q (π i) i * S (π i) (π j) * Q (π j) j =
      ∑ l, ∑ k, (if l = π j then (if k = π i then Q k i * S k l * Q l j else 0) else 0) := by
    simp [Finset.sum_ite_eq']
  rw [R_apply, hZ, ← Finset.sum_sub_distrib]
  apply abs_sum_le'; intro l
  rw [← Finset.sum_sub_distrib]
  apply abs_sum_le'; intro k
  by_cases hl : l = π j
  · by_cases hk : k = π i
    · simp only [hl, hk, ↓reduceIte, sub_self, abs_zero]; exact hδ
    · simp only [hl, hk, ↓reduceIte, sub_zero]
      rw [abs_mul, abs_mul]
      calc |Q k i| * |S k (π j)| * |Q (π j) j| ≤ δ * 1 * 1 := by
            gcongr
            · exact hoff k i hk
            · exact hS _ _
            · exact Q_le_one hQ1 _ _
        _ = δ := by ring
  · simp only [hl, ↓reduceIte, sub_zero]
    rw [abs_mul, abs_mul]
    calc |Q k i| * |S k l| * |Q l j| ≤ 1 * 1 * δ := by
          gcongr
          · exact Q_le_one hQ1 _ _
          · exact hS _ _
          · exact hoff l j hl
      _ = δ := by ring

lemma diag_large (Q : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) (δ : ℝ)
    (hQ1 : Qᵀ * Q = 1) (hoff : ∀ k i, k ≠ π i → |Q k i| ≤ δ) (i : Fin n) :
    1 - n * δ ^ 2 ≤ Q (π i) i ^ 2 := by
  have h := colsum hQ1 i
  have : ∑ k, Q k i ^ 2 ≤ ∑ k, ((if k = π i then Q k i ^ 2 else 0) + δ ^ 2) := by
    apply Finset.sum_le_sum; intro k _
    by_cases hk : k = π i
    · simp only [hk, ↓reduceIte]; nlinarith [sq_nonneg δ]
    · simp only [hk, ↓reduceIte, zero_add]
      have h1 := hoff k i hk
      nlinarith [abs_nonneg (Q k i), sq_abs (Q k i)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at this
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at this
  linarith


lemma entry_sq_close (S Q : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hn : (1 : ℝ) ≤ n) (hS : ∀ i j, |S i j| ≤ 1)
    (hQ1 : Qᵀ * Q = 1) (hoff : ∀ k i, k ≠ π i → |Q k i| ≤ δ) (i j : Fin n) :
    |(Qᵀ * S * Q) i j ^ 2 - S (π i) (π j) ^ 2| ≤ 4 * (n : ℝ) ^ 4 * δ := by
  set r := (Qᵀ * S * Q) i j
  set s := S (π i) (π j)
  set a := Q (π i) i
  set b := Q (π j) j
  have hrz : |r - a * s * b| ≤ n * (n * δ) := entry_close S Q π δ hδ hS hQ1 hoff i j
  have hr : |r| ≤ (n : ℝ) ^ 2 := R_le hQ1 hS i j
  have ha : |a| ≤ 1 := Q_le_one hQ1 _ _
  have hb : |b| ≤ 1 := Q_le_one hQ1 _ _
  have hs : |s| ≤ 1 := hS _ _
  have hz : |a * s * b| ≤ 1 := by
    rw [abs_mul, abs_mul]
    calc |a| * |s| * |b| ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have ha2 : 1 - n * δ ^ 2 ≤ a ^ 2 := diag_large Q π δ hQ1 hoff i
  have hb2 : 1 - n * δ ^ 2 ≤ b ^ 2 := diag_large Q π δ hQ1 hoff j
  have ha1 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hb1 : b ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have hs1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hab : |a ^ 2 * b ^ 2 - 1| ≤ 2 * n * δ ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith [sq_nonneg a, sq_nonneg b])]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hsplit : r ^ 2 - s ^ 2 = (r - a * s * b) * (r + a * s * b) + (a ^ 2 * b ^ 2 - 1) * s ^ 2 := by
    ring
  have h1 : |(r - a * s * b) * (r + a * s * b)| ≤ n * (n * δ) * ((n : ℝ) ^ 2 + 1) := by
    rw [abs_mul]
    apply mul_le_mul hrz _ (abs_nonneg _) (by positivity)
    calc |r + a * s * b| ≤ |r| + |a * s * b| := abs_add_le _ _
      _ ≤ (n : ℝ) ^ 2 + 1 := add_le_add hr hz
  have h2 : |(a ^ 2 * b ^ 2 - 1) * s ^ 2| ≤ 2 * n * δ ^ 2 * 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul hab hs1 (sq_nonneg s) (by positivity)
  rw [hsplit]
  have h3 := abs_add_le ((r - a * s * b) * (r + a * s * b)) ((a ^ 2 * b ^ 2 - 1) * s ^ 2)
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn (by norm_num)
  have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    have := pow_le_pow_right₀ hn (show 1 ≤ 4 by norm_num); rwa [pow_one] at this
  have e1 := mul_le_mul_of_nonneg_right hn2 hδ
  have e2 := mul_le_mul_of_nonneg_right hn1 hδ
  have e3 : (n : ℝ) * δ ^ 2 ≤ n * δ :=
    mul_le_mul_of_nonneg_left (by nlinarith) hn0
  nlinarith

lemma key (S Q T : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hn : 1 ≤ n) (hsmall : 16 * ε * (n : ℝ) ^ 9 < 1)
    (hS : ∀ i j, |S i j| ≤ 1) (hskew : Sᵀ = -S)
    (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1)
    (hT : T = Qᵀ * (diagonal (fun i : Fin n => ((i : ℕ) : ℝ) + 1) + ε • S) * Q)
    (hup : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → T i j = 0)
    (hdiag : ∀ i, |T i i - (((π i : ℕ) : ℝ) + 1)| < 1 / 4)
    (w : Fin n → Fin n → ℝ) (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1) :
    (∀ i j, T i j - T j i = 2 * ε * (Qᵀ * S * Q) i j) ∧
    |∑ i, ∑ j, w i j * (Qᵀ * S * Q) i j ^ 2 - ∑ i, ∑ j, w i j * S (π i) (π j) ^ 2| < 1 / 2 := by
  obtain ⟨hid1, hid2⟩ := identities S Q T ε hskew hQ2 hT
  refine ⟨hid1, ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set δ := 2 * ε * (n : ℝ) ^ 3 with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hn39 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 9 := pow_le_pow_right₀ hn' (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hn39 (by positivity : (0 : ℝ) ≤ 2 * ε)
    nlinarith
  have hoff : ∀ k i, k ≠ π i → |Q k i| ≤ δ := fun k i hk =>
    offdiag_small S Q T π ε hε.le hS hQ1 hup hdiag hid1 hid2 k i hk
  have hent := entry_sq_close S Q π δ hδ hδ1 hn' hS hQ1 hoff
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  have hb : |∑ i, ∑ j, w i j * ((Qᵀ * S * Q) i j ^ 2 - S (π i) (π j) ^ 2)|
      ≤ n * (n * (4 * (n : ℝ) ^ 4 * δ)) := by
    apply abs_sum_le'; intro i
    apply abs_sum_le'; intro j
    rw [abs_mul, abs_of_nonneg (hw0 i j)]
    calc w i j * |(Qᵀ * S * Q) i j ^ 2 - S (π i) (π j) ^ 2| ≤ 1 * (4 * (n : ℝ) ^ 4 * δ) :=
          mul_le_mul (hw1 i j) (hent i j) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have : (n : ℝ) * (n * (4 * (n : ℝ) ^ 4 * δ)) = 8 * ε * (n : ℝ) ^ 9 := by rw [hδdef]; ring
  rw [this] at hb
  linarith


open Boundless.Problems.Curated.SchurOrderingPerturbationSign

lemma skew_bound {m : ℕ} (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj] (i j : Fin (2 * m)) :
    |skewAdj G i j| ≤ 1 := by
  unfold skewAdj; split_ifs <;> norm_num

lemma skew_skew {m : ℕ} (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj] :
    (skewAdj G)ᵀ = -skewAdj G := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, skewAdj]
  by_cases hij : G.Adj i j
  · have hji : G.Adj j i := G.adj_symm hij
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · simp [hij, hji, h, not_lt.mpr h.le]
    · have : i = j := Fin.ext h
      subst this; exact absurd hij G.irrefl
    · simp [hij, hji, h, not_lt.mpr h.le]
  · have hji : ¬ G.Adj j i := fun h => hij (G.adj_symm h)
    simp [hij, hji]

lemma cut_int {m : ℕ} (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin (2 * m))) : ∃ z : ℤ, cutCount G π = z := by
  unfold cutCount
  apply Finset.sum_induction _ (fun x : ℝ => ∃ z : ℤ, x = z)
  · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
  · exact ⟨0, by norm_num⟩
  intro i _
  apply Finset.sum_induction _ (fun x : ℝ => ∃ z : ℤ, x = z)
  · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
  · exact ⟨0, by norm_num⟩
  intro j _
  unfold mask skewAdj
  split_ifs <;> first | (refine ⟨0, ?_⟩; push_cast; linarith) | (refine ⟨1, ?_⟩; push_cast; linarith)

lemma close {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin (2 * m))) (ε : ℝ) (hε : 0 < ε)
    (hsmall : 16 * ε * (((2 * m : ℕ)) : ℝ) ^ 9 < 1)
    (T : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (hT : IsPermSchurForm G ε π T) :
    ∃ x : ℝ, loss T = 4 * ε ^ 2 * x ∧ |x - cutCount G π| < 1 / 2 := by
  obtain ⟨hup, ⟨Q, hQ1, hQ2, hTQ⟩, hdiag⟩ := hT
  unfold weight at hTQ
  have hn : 1 ≤ 2 * m := by omega
  obtain ⟨hid, hclose⟩ := key (skewAdj G) Q T π ε hε hn hsmall (skew_bound G) (skew_skew G)
    hQ1 hQ2 hTQ hup hdiag (mask m) (fun i j => by unfold mask; split_ifs <;> norm_num)
    (fun i j => by unfold mask; split_ifs <;> norm_num)
  refine ⟨∑ i, ∑ j, mask m i j * (Qᵀ * skewAdj G * Q) i j ^ 2, ?_, ?_⟩
  · unfold loss
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (i : ℕ) < m ∧ m ≤ (j : ℕ)
    · have h0 : T j i = 0 := hup j i (by omega)
      have := hid i j
      rw [h0, sub_zero] at this
      simp only [mask, h, and_self, ↓reduceIte, this]
      ring
    · simp only [mask, h, ↓reduceIte]
      ring
  · have hcut : cutCount G π = ∑ i, ∑ j, mask m i j * skewAdj G (π i) (π j) ^ 2 := by
      unfold cutCount
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : (i : ℕ) < (j : ℕ)
      · simp only [h, ↓reduceIte]
      · have : ¬ ((i : ℕ) < m ∧ m ≤ (j : ℕ)) := by omega
        simp only [h, ↓reduceIte, mask, this, zero_mul]
    rw [hcut]; exact hclose

end SOPS

theorem BR.solution : Boundless.Problems.Curated.SchurOrderingPerturbationSign.Goal := by
  refine ⟨16, 9, by norm_num, ?_⟩
  intro m hm G _ π₁ π₂ hne ε hε hεs T₁ T₂ h1 h2
  set N : ℝ := (((2 * m : ℕ)) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hpos : (0 : ℝ) < 16 * (N + 1) ^ 9 := by positivity
  have hsmall : 16 * ε * N ^ 9 < 1 := by
    have h := mul_lt_mul_of_pos_right hεs hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h
    have h9 : N ^ 9 ≤ (N + 1) ^ 9 := pow_le_pow_left₀ hN0 (by linarith) 9
    have := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 16 * ε)
    nlinarith
  obtain ⟨x₁, hl₁, hx₁⟩ := SOPS.close hm G π₁ ε hε hsmall T₁ h1
  obtain ⟨x₂, hl₂, hx₂⟩ := SOPS.close hm G π₂ ε hε hsmall T₂ h2
  obtain ⟨z₁, hz₁⟩ := SOPS.cut_int G π₁
  obtain ⟨z₂, hz₂⟩ := SOPS.cut_int G π₂
  have he : 0 < 4 * ε ^ 2 := by positivity
  have a1 := abs_lt.mp hx₁
  have a2 := abs_lt.mp hx₂
  rw [hl₁, hl₂, hz₁, hz₂]
  rw [hz₁] at a1
  rw [hz₂] at a2
  constructor
  · intro hlt
    have : z₁ + 1 ≤ z₂ := by exact_mod_cast hlt
    have : (z₁ : ℝ) + 1 ≤ z₂ := by exact_mod_cast this
    exact mul_lt_mul_of_pos_left (by linarith) he
  · intro hlt
    have : z₂ + 1 ≤ z₁ := by exact_mod_cast hlt
    have : (z₂ : ℝ) + 1 ≤ z₁ := by exact_mod_cast this
    exact mul_lt_mul_of_pos_left (by linarith) he
