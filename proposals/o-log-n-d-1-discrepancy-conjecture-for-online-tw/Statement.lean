import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# TC1092: O((log n)^(d+1)) Discrepancy Conjecture for Online Two-Thinning

Primary source:
  Raaz Dwivedi, Ohad N. Feldheim, Ori Gurel-Gurevich, and Aaditya Ramdas,
  "The power of online thinning in reducing discrepancy",
  arXiv:1608.02895v4 [math.PR] (Probab. Theory Relat. Fields 174 (2019), 103–121),
  Section 1 / Section 2, Conjecture 2.
  URL: https://arxiv.org/abs/1608.02895

Verbatim open quote:
  "In addition, we suggest an improved and simplified strategy which we conjecture to guarantee
  discrepancy of O(\log^{d+1} n) (compare with \theta(\log^d n), the best known construction of
  a low discrepancy sequence)."

Formalization notes:
  - `unitProbMeasure` is Lebesgue measure restricted to `[0, 1] ⊂ ℝ`, proven to be a
    probability measure (`isProbabilityMeasure_unitProbMeasure`).
  - `arrivalCoinMeasure d` is the product measure on `(Fin d → ℝ) × ℝ` representing a uniform
    arrival in `[0, 1]^d` paired with an independent uniform coin in `[0, 1]`.
  - `iidStreamMeasure d` is the countable i.i.d. product measure `Measure.infinitePi` over
    `ℕ → (Fin d → ℝ) × ℝ`.
  - `OnlineTwoThinningStrategy d` models measurable randomized online two-thinning rules
    (`keep_after_reject` enforces keeping at least one of every two consecutive arrivals).
  - `simulateThinning_invariant` and `firstNKept_length` prove that `firstNKept S ω n` always
    produces exactly `n` kept points within `2 * n` arrivals.
  - `boxDiscrepancy` computes the supremum axis-aligned box discrepancy over `[0, 1]^d`,
    with sanity theorem `boxDiscrepancy_nonneg` and explicit inhabitant `alternatingStrategy`.
-/

namespace DriveCurated.Batch208.TC1092

/-- Uniform probability measure on `[0, 1] ⊂ ℝ`. -/
noncomputable def unitProbMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_unitProbMeasure :
    MeasureTheory.IsProbabilityMeasure unitProbMeasure := by
  rw [MeasureTheory.isProbabilityMeasure_iff, unitProbMeasure,
    MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Product probability measure on `[0, 1]^d × [0, 1]` for one arrival point and one random coin. -/
noncomputable def arrivalCoinMeasure (d : ℕ) :
    MeasureTheory.Measure ((Fin d → ℝ) × ℝ) :=
  (MeasureTheory.Measure.pi (fun _ : Fin d => unitProbMeasure)).prod unitProbMeasure

instance isProbabilityMeasure_arrivalCoinMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (arrivalCoinMeasure d) := by
  unfold arrivalCoinMeasure
  infer_instance

/-- Infinite i.i.d. product probability measure over arrival-coin streams `ℕ → (Fin d → ℝ) × ℝ`. -/
noncomputable def iidStreamMeasure (d : ℕ) :
    MeasureTheory.Measure (ℕ → (Fin d → ℝ) × ℝ) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ => arrivalCoinMeasure d)

instance isProbabilityMeasure_iidStreamMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (iidStreamMeasure d) := by
  unfold iidStreamMeasure
  infer_instance

/-- Measurable randomized online two-thinning strategy on `[0, 1]^d`:
given the `m` previously kept points, whether the immediately preceding arrival was kept,
the new arrival `x ∈ [0, 1]^d`, and an independent coin `u ∈ [0, 1]`, decides whether to keep `x`,
subject to keeping whenever the previous arrival was rejected (`prevKept = false`). -/
structure OnlineTwoThinningStrategy (d : ℕ) where
  decideKeep : (m : ℕ) → (Fin m → Fin d → ℝ) → Bool → (Fin d → ℝ) → ℝ → Bool
  measurable_decideKeep :
    ∀ (m : ℕ) (prevKept : Bool),
      Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) × ℝ =>
        decideKeep m p.1 prevKept p.2.1 p.2.2)
  keep_after_reject :
    ∀ (m : ℕ) (hist : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (u : ℝ),
      decideKeep m hist false x u = true

/-- Simulate `t` steps of an online two-thinning strategy on stream `ω`, returning the list of
kept points together with a flag recording whether the `t`-th point was kept (initially `true`). -/
def simulateThinning {d : ℕ} (S : OnlineTwoThinningStrategy d)
    (ω : ℕ → (Fin d → ℝ) × ℝ) : ℕ → List (Fin d → ℝ) × Bool
  | 0 => ([], true)
  | t + 1 =>
      let st := simulateThinning S ω t
      let hist : Fin st.1.length → Fin d → ℝ := fun i => st.1[i.val]'i.isLt
      if S.decideKeep st.1.length hist st.2 (ω t).1 (ω t).2 then
        (st.1 ++ [(ω t).1], true)
      else
        (st.1, false)

/-- Take the first `n` points kept by strategy `S` along stream `ω` (guaranteed to exist within
at most `2 * n` arrivals by `simulateThinning_invariant`). -/
def firstNKept {d : ℕ} (S : OnlineTwoThinningStrategy d)
    (ω : ℕ → (Fin d → ℝ) × ℝ) (n : ℕ) : List (Fin d → ℝ) :=
  (simulateThinning S ω (2 * n)).1.take n

/-- Membership in the closed axis-aligned box `∏ i, [a i, b i]`. -/
def inBox {d : ℕ} (a b x : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, a i ≤ x i ∧ x i ≤ b i

/-- Lebesgue volume `∏ i, (b i - a i)` of the box `∏ i, [a i, b i]`. -/
def boxVol {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (b i - a i)

section
open Classical

/-- Unnormalized axis-aligned box discrepancy of a point list `pts` in `[0, 1]^d`:
`sup_{0 ≤ a ≤ b ≤ 1} |#{x ∈ pts | x ∈ [a, b]} - |pts| * vol([a, b])|`. -/
noncomputable def boxDiscrepancy (d : ℕ) (pts : List (Fin d → ℝ)) : ℝ :=
  sSup { r : ℝ | ∃ (a b : Fin d → ℝ),
    (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) ∧
    r = |((pts.filter (fun x => decide (inBox a b x))).length : ℝ) -
          (pts.length : ℝ) * boxVol a b| }

end

/--
**Dwivedi–Feldheim–Gurel-Gurevich–Ramdas Conjecture 2** (`arXiv:1608.02895`, PTRF 2019):
For every dimension `d ≥ 1`, there exists a measurable online two-thinning strategy `S` such
that almost surely over an i.i.d. uniform arrival stream in `[0, 1]^d`, the axis-aligned box
discrepancy of the first `n` kept points is `O((log n)^(d + 1))`.
-/
def OnlineTwoThinningDiscrepancyConjecture : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ S : OnlineTwoThinningStrategy d,
      ∀ᵐ ω ∂(iidStreamMeasure d),
        ∃ C : ℝ, 0 < C ∧
          ∀ n : ℕ, 2 ≤ n →
            boxDiscrepancy d (firstNKept S ω n) ≤ C * (Real.log (n : ℝ)) ^ (d + 1)

/-! ### Sanity Theorems -/

/-- Sanity check 1: invariant tracking kept count and two-thinning lower bound after `t` arrivals. -/
theorem simulateThinning_invariant {d : ℕ} (S : OnlineTwoThinningStrategy d)
    (ω : ℕ → (Fin d → ℝ) × ℝ) (t : ℕ) :
    (simulateThinning S ω t).1.length ≤ t ∧
      t ≤ 2 * (simulateThinning S ω t).1.length +
        (if (simulateThinning S ω t).2 then 0 else 1) := by
  induction t with
  | zero => simp [simulateThinning]
  | succ t ih =>
      rcases ih with ⟨ih₁, ih₂⟩
      by_cases hkeep : S.decideKeep (simulateThinning S ω t).1.length
          (fun i => (simulateThinning S ω t).1[i.val]'i.isLt)
          (simulateThinning S ω t).2 (ω t).1 (ω t).2 = true
      · simp [simulateThinning, hkeep]
        constructor
        · omega
        · cases hp : (simulateThinning S ω t).2 <;> simp [hp] at ih₂ <;> omega
      · have hprev : (simulateThinning S ω t).2 = true := by
          cases hp : (simulateThinning S ω t).2
          · exfalso
            exact hkeep (by rw [hp]; exact S.keep_after_reject _ _ _ _)
          · rfl
        simp [simulateThinning, hkeep]
        simp [hprev] at ih₂
        omega

/-- Sanity check 2: `firstNKept S ω n` always produces exactly `n` points. -/
theorem firstNKept_length {d : ℕ} (S : OnlineTwoThinningStrategy d)
    (ω : ℕ → (Fin d → ℝ) × ℝ) (n : ℕ) :
    (firstNKept S ω n).length = n := by
  have hinv := (simulateThinning_invariant S ω (2 * n)).2
  have hle : n ≤ (simulateThinning S ω (2 * n)).1.length := by
    cases hp : (simulateThinning S ω (2 * n)).2 <;> rw [hp] at hinv <;> simp at hinv <;> omega
  exact List.length_take_of_le hle

/-- Sanity check 3: `boxDiscrepancy` is always non-negative. -/
theorem boxDiscrepancy_nonneg (d : ℕ) (pts : List (Fin d → ℝ)) :
    0 ≤ boxDiscrepancy d pts := by
  unfold boxDiscrepancy
  refine Real.sSup_nonneg ?_
  rintro r ⟨a, b, _, rfl⟩
  exact abs_nonneg _

/-- Sanity check 4: explicit alternating online two-thinning strategy (rejects iff previous kept). -/
def alternatingStrategy (d : ℕ) : OnlineTwoThinningStrategy d where
  decideKeep _ _ prevKept _ _ := !prevKept
  measurable_decideKeep _ _ := measurable_const
  keep_after_reject _ _ _ _ := rfl

end DriveCurated.Batch208.TC1092
