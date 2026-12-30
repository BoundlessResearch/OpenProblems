import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# TC1194: Existence of Rational-Center (1+epsilon)-Approximate Solutions for 2D Disk Geometric Knapsack

Primary source:
  Pritam Acharya, Sujoy Bhore, Aaryan Gupta, Arindam Khan, Bratin Mondal, and Andreas Wiese,
  "Approximation Schemes for Geometric Knapsack for Packing Spheres and Fat Objects",
  ICALP 2024; arXiv:2404.03981v2 (Dec 23, 2024),
  Abstract, Section 1.2, and Section 5.
  URL: https://arxiv.org/abs/2404.03981

Verbatim open quote (arXiv:2404.03981v2, Abstract):
  "However, it is unclear whether there always exists a $(1+\eps)$-approximate solution
   that uses only rational coordinates for the disks' centers."

Formalization notes:
  - Re-formalized cleanly against Mathlib `v4.36.0` using standard `ℝ` and `ℚ` (eliminating
    the custom `CompleteOrderedField` / `ExactRat` boilerplate from Batch 234
    `Domain6_TheoryCS.lean`).
  - Sanity theorem verifies a valid rational-center packing of two disks of radius `1/4`
    inside the unit square `[0, 1]^2` with profit `2`.
-/

namespace DriveCurated.Batch234.TC1194

/-- A 2D disk geometric knapsack instance in the unit square `[0, 1]^2` with positive
    rational radii and non-negative rational profits. -/
structure DiskKnapsackInstance (n : Nat) where
  radii : Fin n → ℚ
  radiusPos : ∀ i : Fin n, 0 < radii i
  profit : Fin n → ℚ
  profitNonneg : ∀ i : Fin n, 0 ≤ profit i

/-- Squared Euclidean distance between two points in `ℝ × ℝ`. -/
def sqDist2 (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

/-- Feasibility of packing the selected subset of disks (`sel i = true`) inside `[0, 1]^2`
    at centers `ctr i` without pairwise interior overlap. -/
def ValidDiskPacking {n : Nat} (inst : DiskKnapsackInstance n)
    (sel : Fin n → Bool) (ctr : Fin n → ℝ × ℝ) : Prop :=
  (∀ i : Fin n, sel i = true →
    let ri : ℝ := inst.radii i
    ri ≤ (ctr i).1 ∧ (ctr i).1 + ri ≤ 1 ∧
    ri ≤ (ctr i).2 ∧ (ctr i).2 + ri ≤ 1) ∧
  (∀ i j : Fin n, i ≠ j → sel i = true → sel j = true →
    let rsum : ℝ := (inst.radii i : ℝ) + (inst.radii j : ℝ)
    rsum * rsum ≤ sqDist2 (ctr i) (ctr j))

/-- Total profit achieved by selection `sel`. -/
def totalProfit {n : Nat} (inst : DiskKnapsackInstance n) (sel : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if sel i = true then (inst.profit i : ℝ) else 0

/--
**Open Problem TC1194 (`arXiv:2404.03981v2`, Abstract & §1.2)**:
For every 2D disk geometric knapsack instance with rational radii, every valid (possibly
irrational-center) packing `sel, ctr`, and every `ε > 0`, there exists a valid packing
`selQ, ctrQ` using purely rational center coordinates `(ctrQ i : ℚ × ℚ)` whose profit is
within a `(1 + ε)` factor of `totalProfit inst sel`.
-/
def RationalCenterDiskKnapsackPTAS : Prop :=
  ∀ (n : Nat) (inst : DiskKnapsackInstance n)
    (sel : Fin n → Bool) (ctr : Fin n → ℝ × ℝ),
    ValidDiskPacking inst sel ctr →
    ∀ eps : ℝ, 0 < eps →
      ∃ (selQ : Fin n → Bool) (ctrQ : Fin n → ℚ × ℚ),
        ValidDiskPacking inst selQ (fun i => ((ctrQ i).1, (ctrQ i).2)) ∧
        totalProfit inst sel ≤ (1 + eps) * totalProfit inst selQ

/-- Two equal disks of radius `1/4` and unit profit pack cleanly at `(1/4, 1/4)` and `(3/4, 3/4)`. -/
private def twoQuarterDisks : DiskKnapsackInstance 2 where
  radii _ := 1 / 4
  radiusPos _ := by norm_num
  profit _ := 1
  profitNonneg _ := by norm_num

/-- Centers `(1/4, 1/4)` and `(3/4, 3/4)` for the two-disk sanity witness. -/
private def twoQuarterCtr (i : Fin 2) : ℚ × ℚ :=
  if i.val = 0 then (1 / 4, 1 / 4) else (3 / 4, 3 / 4)

theorem tc1194_sanity_two_disk_rational_packing :
    ValidDiskPacking twoQuarterDisks (fun _ => true)
      (fun i => ((twoQuarterCtr i).1, (twoQuarterCtr i).2)) ∧
    totalProfit twoQuarterDisks (fun _ => true) = 2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i _
    fin_cases i <;> simp [twoQuarterDisks, twoQuarterCtr] <;> norm_num
  · intro i j hij _ _
    fin_cases i <;> fin_cases j <;>
      simp [sqDist2, twoQuarterDisks, twoQuarterCtr] at hij ⊢ <;>
      norm_num
  · simp [totalProfit, twoQuarterDisks]

end DriveCurated.Batch234.TC1194
