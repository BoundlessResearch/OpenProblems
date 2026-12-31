import Boundless.Problems.Curated.CompletenessOfTheBenAmramEtAl2019Algorithm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace BR.VER0103

open DriveCurated.Batch238.SE1005

theorem dot2 (a x : Fin 2 → ℚ) : dotVec 2 a x = a 0 * x 0 + a 1 * x 1 := by
  simp [dotVec]

/-- `v ≥ 0` -/
def c1 : RatTransConstraint 2 := ⟨![0, 1], ![0, 0], 0⟩
/-- `u - v ≥ 0` -/
def c2 : RatTransConstraint 2 := ⟨![1, -1], ![0, 0], 0⟩
/-- `u' - 3/2 u ≥ 0` -/
def c3 : RatTransConstraint 2 := ⟨![-3/2, 0], ![1, 0], 0⟩
/-- `3/2 u - u' ≥ 0` -/
def c4 : RatTransConstraint 2 := ⟨![3/2, 0], ![-1, 0], 0⟩
/-- `v' - 2 v ≥ 0` -/
def c5 : RatTransConstraint 2 := ⟨![0, -2], ![0, 1], 0⟩
/-- `2 v - v' ≥ 0` -/
def c6 : RatTransConstraint 2 := ⟨![0, 2], ![0, -1], 0⟩
/-- `-v ≥ 0` -/
def c7 : RatTransConstraint 2 := ⟨![0, -1], ![0, 0], 0⟩

/-- The loop `v ≥ 0, u ≥ v, u' = 3/2 u, v' = 2 v`. -/
def Q : RatLoop 2 := [c1, c2, c3, c4, c5, c6]

/-- The recurrent set `Q ∧ v ≤ 0`. -/
def G : RatPoly2 2 := Q ++ [c7]

theorem holds1 (x x' : Fin 2 → ℚ) : c1.holds x x' ↔ 0 ≤ x 1 := by
  simp [c1, RatTransConstraint.holds, dot2]
theorem holds2 (x x' : Fin 2 → ℚ) : c2.holds x x' ↔ 0 ≤ x 0 - x 1 := by
  simp [c2, RatTransConstraint.holds, dot2]
theorem holds3 (x x' : Fin 2 → ℚ) : c3.holds x x' ↔ 0 ≤ x' 0 - 3/2 * x 0 := by
  simp [c3, RatTransConstraint.holds, dot2]
  constructor <;> intro h <;> linarith
theorem holds4 (x x' : Fin 2 → ℚ) : c4.holds x x' ↔ 0 ≤ 3/2 * x 0 - x' 0 := by
  simp [c4, RatTransConstraint.holds, dot2]
theorem holds5 (x x' : Fin 2 → ℚ) : c5.holds x x' ↔ 0 ≤ x' 1 - 2 * x 1 := by
  simp [c5, RatTransConstraint.holds, dot2]
theorem holds6 (x x' : Fin 2 → ℚ) : c6.holds x x' ↔ 0 ≤ 2 * x 1 - x' 1 := by
  simp [c6, RatTransConstraint.holds, dot2]
theorem holds7 (x x' : Fin 2 → ℚ) : c7.holds x x' ↔ x 1 ≤ 0 := by
  simp [c7, RatTransConstraint.holds, dot2]

theorem mem_Q_iff (x x' : Fin 2 → ℚ) :
    memPoly Q x x' ↔ (x' 0 = 3/2 * x 0 ∧ x' 1 = 2 * x 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0) := by
  constructor
  · intro h
    have h1 := (holds1 x x').mp (h c1 (by simp [Q]))
    have h2 := (holds2 x x').mp (h c2 (by simp [Q]))
    have h3 := (holds3 x x').mp (h c3 (by simp [Q]))
    have h4 := (holds4 x x').mp (h c4 (by simp [Q]))
    have h5 := (holds5 x x').mp (h c5 (by simp [Q]))
    have h6 := (holds6 x x').mp (h c6 (by simp [Q]))
    refine ⟨by linarith, by linarith, h1, by linarith⟩
  · rintro ⟨e0, e1, hv, huv⟩ c hc
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (holds1 x x').mpr hv
    · exact (holds2 x x').mpr (by linarith)
    · exact (holds3 x x').mpr (by linarith)
    · exact (holds4 x x').mpr (by linarith)
    · exact (holds5 x x').mpr (by linarith)
    · exact (holds6 x x').mpr (by linarith)

theorem mem_G_iff (x x' : Fin 2 → ℚ) :
    memPoly G x x' ↔ (x' 0 = 3/2 * x 0 ∧ x' 1 = 2 * x 1 ∧ x 1 = 0 ∧ 0 ≤ x 0) := by
  have hsplit : memPoly G x x' ↔ memPoly Q x x' ∧ c7.holds x x' := by
    constructor
    · intro h
      exact ⟨fun c hc => h c (List.mem_append_left _ hc), h c7 (by simp [G])⟩
    · rintro ⟨hQ, h7⟩ c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hQ c hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        exact h7
  rw [hsplit, mem_Q_iff, holds7]
  constructor
  · rintro ⟨⟨e0, e1, hv, huv⟩, h7⟩
    exact ⟨e0, e1, by linarith, by linarith⟩
  · rintro ⟨e0, e1, hv, hu⟩
    exact ⟨⟨e0, e1, by linarith, by linarith⟩, by linarith⟩

/-- A linear function of `t` bounded below on `t ≥ 0` has nonnegative slope. -/
theorem slope_nonneg (c b : ℚ) (H : ∀ t : ℚ, 0 ≤ t → 0 ≤ c * t + b) : 0 ≤ c := by
  by_contra hc
  have hc' : c < 0 := not_le.mp hc
  have hpos : 0 < -c := by linarith
  have hne : -c ≠ 0 := ne_of_gt hpos
  have ht : 0 ≤ (|b| + 1) * (-c)⁻¹ := by positivity
  have h := H _ ht
  have hct : c * ((|b| + 1) * (-c)⁻¹) = -(|b| + 1) := by
    calc c * ((|b| + 1) * (-c)⁻¹) = -(|b| + 1) * ((-c) * (-c)⁻¹) := by ring
      _ = -(|b| + 1) := by rw [mul_inv_cancel₀ hne, mul_one]
  rw [hct] at h
  have hb : b ≤ |b| := le_abs_self b
  linarith

/-- The iterates of the algorithm on `Q`. -/
theorem iter_iff (k : ℕ) (x x' : Fin 2 → ℚ) :
    benAmramIter Q k x x' ↔
      (x' 0 = 3/2 * x 0 ∧ x' 1 = 2 * x 1 ∧ 0 ≤ x 1 ∧ (2 : ℚ) ^ k * x 1 ≤ x 0) := by
  induction k generalizing x x' with
  | zero =>
    show memPoly Q x x' ↔ _
    rw [mem_Q_iff]
    simp
  | succ k ih =>
    show benAmramStep (benAmramIter Q k) x x' ↔ _
    have hpk : (0 : ℚ) < 2 ^ k := by positivity
    have hpow : (2 : ℚ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    constructor
    · rintro ⟨hk, hmono⟩
      obtain ⟨e0, e1, hv, hu⟩ := (ih x x').mp hk
      have hle := hmono ![1, -(2 ^ k)] 0 (by
        intro y y' hy
        obtain ⟨_, _, _, hyu⟩ := (ih y y').mp hy
        rw [dot2]
        simp
        linarith)
      rw [dot2, dot2] at hle
      simp at hle
      rw [e0, e1] at hle
      refine ⟨e0, e1, hv, ?_⟩
      rw [hpow]
      nlinarith
    · rintro ⟨e0, e1, hv, hu⟩
      have hk2 : (2 : ℚ) ^ k * x 1 ≤ x 0 := by
        rw [hpow] at hu
        nlinarith [mul_nonneg hpk.le hv]
      refine ⟨(ih x x').mpr ⟨e0, e1, hv, hk2⟩, ?_⟩
      intro a b hab
      -- slope along the ray `(t, 0)`
      have ha0 : 0 ≤ a 0 := by
        apply slope_nonneg (a 0) b
        intro t ht
        have h := hab ![t, 0] ![3/2 * t, 0] ((ih _ _).mpr (by simp; exact ht))
        rw [dot2] at h
        simpa using h
      -- slope along the ray `(2^k t, t)`
      have hc : 0 ≤ 2 ^ k * a 0 + a 1 := by
        apply slope_nonneg (2 ^ k * a 0 + a 1) b
        intro t ht
        have h := hab ![2 ^ k * t, t] ![3/2 * (2 ^ k * t), 2 * t]
          ((ih _ _).mpr (by simp; exact ht))
        rw [dot2] at h
        simp at h
        linarith
      rw [dot2, dot2, e0, e1]
      have hx : 0 ≤ x 0 / 2 - 2 ^ k * x 1 := by rw [hpow] at hu; linarith
      nlinarith [mul_nonneg ha0 hx, mul_nonneg hc hv]

theorem G_recurrent : IsMonotonePolyRecurrent Q G := by
  refine ⟨⟨fun _ => 0, fun _ => 0, (mem_G_iff _ _).mpr ⟨by simp, by simp, rfl, le_refl _⟩⟩,
    ?_, ?_, ?_⟩
  · intro x x' h
    obtain ⟨e0, e1, hv, hu⟩ := (mem_G_iff x x').mp h
    exact (mem_Q_iff x x').mpr ⟨e0, e1, by rw [hv], by rw [hv]; exact hu⟩
  · intro x x' h
    obtain ⟨e0, e1, hv, hu⟩ := (mem_G_iff x x').mp h
    refine ⟨![3/2 * x' 0, 2 * x' 1], (mem_G_iff _ _).mpr ⟨by simp, by simp, ?_, ?_⟩⟩
    · rw [e1, hv]; ring
    · rw [e0]; linarith
  · intro a b hab x x' h
    obtain ⟨e0, e1, hv, hu⟩ := (mem_G_iff x x').mp h
    have ha0 : 0 ≤ a 0 := by
      apply slope_nonneg (a 0) b
      intro t ht
      have h := hab ![t, 0] ![3/2 * t, 0] ((mem_G_iff _ _).mpr (by simp; exact ht))
      rw [dot2] at h
      simpa using h
    rw [dot2, dot2, e0, e1, hv]
    nlinarith [mul_nonneg ha0 hu]

end BR.VER0103

open DriveCurated.Batch238.SE1005 in
theorem BR.solution : ¬ BenAmramAlgorithmCompleteness := by
  intro h
  obtain ⟨k, _, hfix⟩ := h 2 BR.VER0103.Q ⟨BR.VER0103.G, BR.VER0103.G_recurrent⟩
  have hpk : (0 : ℚ) < 2 ^ k := by positivity
  have hpow : (2 : ℚ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have hin : benAmramIter BR.VER0103.Q k ![2 ^ k, 1] ![3/2 * 2 ^ k, 2] :=
    (BR.VER0103.iter_iff k _ _).mpr (by simp)
  have hnext : benAmramIter BR.VER0103.Q (k + 1) ![2 ^ k, 1] ![3/2 * 2 ^ k, 2] :=
    (hfix _ _).mpr hin
  obtain ⟨_, _, _, hbad⟩ := (BR.VER0103.iter_iff (k + 1) _ _).mp hnext
  simp at hbad
  rw [hpow] at hbad
  linarith
