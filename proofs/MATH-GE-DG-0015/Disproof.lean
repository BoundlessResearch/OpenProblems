import Boundless.Problems.Curated.HadwigerDebrunnerFourThree

/-!
Refutation of `Goal` (`HD₂(4,3) ≤ 3`) for MATH-GE-DG-0015.

The counterexample is the eleven-polygon family of D. Lee, "The planar Hadwiger–Debrunner (4,3)
number equals 4" (arXiv:2612.11695): eleven convex polygons with integer vertices, written here as
intersections of half-planes. They have the `(4,3)`-property (an explicit common point is given for
sixteen maximal intersecting subfamilies) but cannot be pierced by three points (every colouring
of the polygons by three piercing points puts an empty triple into one colour class).
-/

namespace Boundless.Problems.Curated.HadwigerDebrunnerFourThree.Refute

open Boundless.Problems.Curated.HadwigerDebrunnerFourThree

/-- The closed half-plane `a * X + b * Y ≤ c`. -/
def hp (a b c : ℝ) : Set Plane := {p | a * p 0 + b * p 1 ≤ c}

lemma convex_hp (a b c : ℝ) : Convex ℝ (hp a b c) := by
  intro u hu v hv s t hs ht hst
  change a * u 0 + b * u 1 ≤ c at hu
  change a * v 0 + b * v 1 ≤ c at hv
  change a * (s • u + t • v) 0 + b * (s • u + t • v) 1 ≤ c
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hu hs
  have h2 := mul_le_mul_of_nonneg_left hv ht
  have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  nlinarith

/-- A point with given coordinates. -/
noncomputable def pt (a b : ℝ) : Plane := EuclideanSpace.single 0 a + EuclideanSpace.single 1 b

@[simp] lemma pt0 (a b : ℝ) : pt a b 0 = a := by simp [pt]
@[simp] lemma pt1 (a b : ℝ) : pt a b 1 = b := by simp [pt]

def P0 : Set Plane := hp (-4:ℝ) (-1:ℝ) (53:ℝ) ∩ hp (0:ℝ) (-1:ℝ) (13:ℝ) ∩ hp (11:ℝ) (21:ℝ) (-86:ℝ) ∩ hp (1:ℝ) (2:ℝ) (-8:ℝ)
def P1 : Set Plane := hp (0:ℝ) (-1:ℝ) (13:ℝ) ∩ hp (21:ℝ) (-1:ℝ) (370:ℝ) ∩ hp (-3:ℝ) (4:ℝ) (-22:ℝ)
def P2 : Set Plane := hp (-21:ℝ) (-19:ℝ) (-85:ℝ) ∩ hp (-2:ℝ) (-3:ℝ) (5:ℝ) ∩ hp (21:ℝ) (-1:ℝ) (370:ℝ) ∩ hp (2:ℝ) (23:ℝ) (220:ℝ)
def P3 : Set Plane := hp (-1:ℝ) (-16:ℝ) (-34:ℝ) ∩ hp (1:ℝ) (-5:ℝ) (-8:ℝ) ∩ hp (5:ℝ) (-11:ℝ) (2:ℝ) ∩ hp (2:ℝ) (23:ℝ) (220:ℝ) ∩ hp (-7:ℝ) (9:ℝ) (125:ℝ)
def P4 : Set Plane := hp (-4:ℝ) (-1:ℝ) (53:ℝ) ∩ hp (15:ℝ) (-8:ℝ) (-46:ℝ) ∩ hp (8:ℝ) (3:ℝ) (-10:ℝ) ∩ hp (-7:ℝ) (9:ℝ) (125:ℝ)
def P5 : Set Plane := hp (-1:ℝ) (-2:ℝ) (8:ℝ) ∩ hp (10:ℝ) (9:ℝ) (41:ℝ) ∩ hp (4:ℝ) (19:ℝ) (1:ℝ)
def P6 : Set Plane := hp (4:ℝ) (-9:ℝ) (77:ℝ) ∩ hp (4:ℝ) (-3:ℝ) (23:ℝ) ∩ hp (2:ℝ) (-1:ℝ) (11:ℝ) ∩ hp (-1:ℝ) (5:ℝ) (8:ℝ) ∩ hp (-5:ℝ) (4:ℝ) (-2:ℝ)
def P7 : Set Plane := hp (-7:ℝ) (-3:ℝ) (8:ℝ) ∩ hp (-13:ℝ) (-16:ℝ) (-6:ℝ) ∩ hp (-2:ℝ) (-3:ℝ) (5:ℝ) ∩ hp (1:ℝ) (1:ℝ) (4:ℝ)
def P8 : Set Plane := hp (-1:ℝ) (-2:ℝ) (8:ℝ) ∩ hp (5:ℝ) (-11:ℝ) (2:ℝ) ∩ hp (-3:ℝ) (10:ℝ) (26:ℝ) ∩ hp (-3:ℝ) (4:ℝ) (14:ℝ)
def P9 : Set Plane := hp (-11:ℝ) (-1:ℝ) (46:ℝ) ∩ hp (-7:ℝ) (-3:ℝ) (34:ℝ) ∩ hp (4:ℝ) (-3:ℝ) (23:ℝ) ∩ hp (15:ℝ) (7:ℝ) (-5:ℝ) ∩ hp (-1:ℝ) (0:ℝ) (5:ℝ)
def P10 : Set Plane := hp (-4:ℝ) (-1:ℝ) (53:ℝ) ∩ hp (1:ℝ) (-12:ℝ) (146:ℝ) ∩ hp (1:ℝ) (2:ℝ) (-8:ℝ)

/-- The eleven polygons `A₀..A₄, C₀..C₄, B₀`. -/
def P : Fin 11 → Set Plane := ![P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10]

lemma P_convex (i : Fin 11) : Convex ℝ (P i) := by
  fin_cases i
  · exact (((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact ((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact (((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact ((((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact (((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact ((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact ((((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact (((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact (((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact ((((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)
  · exact ((convex_hp _ _ _).inter (convex_hp _ _ _)).inter (convex_hp _ _ _)

lemma mem_hp (p : Plane) (a b c : ℝ) : p ∈ hp a b c ↔ a * p 0 + b * p 1 ≤ c := Iff.rfl

noncomputable def w : Fin 16 → Plane := ![pt (17:ℝ) (-13:ℝ), pt (-10:ℝ) (-13:ℝ), pt (-1:ℝ) (-9:ℝ), pt (-14:ℝ) (3:ℝ), pt (-6:ℝ) (-1:ℝ), pt (-4:ℝ) (-2:ℝ), pt (18:ℝ) (8:ℝ), pt (14:ℝ) (-11:ℝ), pt (2:ℝ) (-5:ℝ), pt (-5:ℝ) (10:ℝ), pt (7:ℝ) (3:ℝ), pt (5:ℝ) (-1:ℝ), pt (-5:ℝ) (9:ℝ), pt (2:ℝ) (2:ℝ), pt (-62/17:ℝ) (13/17:ℝ), pt (-2:ℝ) (2:ℝ)]

def masks : Fin 16 → ℕ := ![135, 1107, 1603, 1081, 1329, 1825, 270, 1190, 1634, 540, 332, 228, 664, 456, 816, 912]

def inc (k : Fin 16) (i : Fin 11) : Bool := Nat.testBit (masks k) i

lemma w_0_0 : w 0 ∈ P 0 := by
  show pt (17:ℝ) (-13:ℝ) ∈ P0
  simp only [P0, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_0_1 : w 0 ∈ P 1 := by
  show pt (17:ℝ) (-13:ℝ) ∈ P1
  simp only [P1, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_0_2 : w 0 ∈ P 2 := by
  show pt (17:ℝ) (-13:ℝ) ∈ P2
  simp only [P2, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_0_7 : w 0 ∈ P 7 := by
  show pt (17:ℝ) (-13:ℝ) ∈ P7
  simp only [P7, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_1_0 : w 1 ∈ P 0 := by
  show pt (-10:ℝ) (-13:ℝ) ∈ P0
  simp only [P0, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_1_1 : w 1 ∈ P 1 := by
  show pt (-10:ℝ) (-13:ℝ) ∈ P1
  simp only [P1, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_1_4 : w 1 ∈ P 4 := by
  show pt (-10:ℝ) (-13:ℝ) ∈ P4
  simp only [P4, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_1_6 : w 1 ∈ P 6 := by
  show pt (-10:ℝ) (-13:ℝ) ∈ P6
  simp only [P6, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_1_10 : w 1 ∈ P 10 := by
  show pt (-10:ℝ) (-13:ℝ) ∈ P10
  simp only [P10, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_2_0 : w 2 ∈ P 0 := by
  show pt (-1:ℝ) (-9:ℝ) ∈ P0
  simp only [P0, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_2_1 : w 2 ∈ P 1 := by
  show pt (-1:ℝ) (-9:ℝ) ∈ P1
  simp only [P1, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_2_6 : w 2 ∈ P 6 := by
  show pt (-1:ℝ) (-9:ℝ) ∈ P6
  simp only [P6, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_2_9 : w 2 ∈ P 9 := by
  show pt (-1:ℝ) (-9:ℝ) ∈ P9
  simp only [P9, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_2_10 : w 2 ∈ P 10 := by
  show pt (-1:ℝ) (-9:ℝ) ∈ P10
  simp only [P10, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_3_0 : w 3 ∈ P 0 := by
  show pt (-14:ℝ) (3:ℝ) ∈ P0
  simp only [P0, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_3_3 : w 3 ∈ P 3 := by
  show pt (-14:ℝ) (3:ℝ) ∈ P3
  simp only [P3, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_3_4 : w 3 ∈ P 4 := by
  show pt (-14:ℝ) (3:ℝ) ∈ P4
  simp only [P4, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_3_5 : w 3 ∈ P 5 := by
  show pt (-14:ℝ) (3:ℝ) ∈ P5
  simp only [P5, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_3_10 : w 3 ∈ P 10 := by
  show pt (-14:ℝ) (3:ℝ) ∈ P10
  simp only [P10, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_4_0 : w 4 ∈ P 0 := by
  show pt (-6:ℝ) (-1:ℝ) ∈ P0
  simp only [P0, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_4_4 : w 4 ∈ P 4 := by
  show pt (-6:ℝ) (-1:ℝ) ∈ P4
  simp only [P4, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_4_5 : w 4 ∈ P 5 := by
  show pt (-6:ℝ) (-1:ℝ) ∈ P5
  simp only [P5, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_4_8 : w 4 ∈ P 8 := by
  show pt (-6:ℝ) (-1:ℝ) ∈ P8
  simp only [P8, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_4_10 : w 4 ∈ P 10 := by
  show pt (-6:ℝ) (-1:ℝ) ∈ P10
  simp only [P10, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_5_0 : w 5 ∈ P 0 := by
  show pt (-4:ℝ) (-2:ℝ) ∈ P0
  simp only [P0, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_5_5 : w 5 ∈ P 5 := by
  show pt (-4:ℝ) (-2:ℝ) ∈ P5
  simp only [P5, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_5_8 : w 5 ∈ P 8 := by
  show pt (-4:ℝ) (-2:ℝ) ∈ P8
  simp only [P8, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_5_9 : w 5 ∈ P 9 := by
  show pt (-4:ℝ) (-2:ℝ) ∈ P9
  simp only [P9, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_5_10 : w 5 ∈ P 10 := by
  show pt (-4:ℝ) (-2:ℝ) ∈ P10
  simp only [P10, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_6_1 : w 6 ∈ P 1 := by
  show pt (18:ℝ) (8:ℝ) ∈ P1
  simp only [P1, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_6_2 : w 6 ∈ P 2 := by
  show pt (18:ℝ) (8:ℝ) ∈ P2
  simp only [P2, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_6_3 : w 6 ∈ P 3 := by
  show pt (18:ℝ) (8:ℝ) ∈ P3
  simp only [P3, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_6_8 : w 6 ∈ P 8 := by
  show pt (18:ℝ) (8:ℝ) ∈ P8
  simp only [P8, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_7_1 : w 7 ∈ P 1 := by
  show pt (14:ℝ) (-11:ℝ) ∈ P1
  simp only [P1, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_7_2 : w 7 ∈ P 2 := by
  show pt (14:ℝ) (-11:ℝ) ∈ P2
  simp only [P2, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_7_5 : w 7 ∈ P 5 := by
  show pt (14:ℝ) (-11:ℝ) ∈ P5
  simp only [P5, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_7_7 : w 7 ∈ P 7 := by
  show pt (14:ℝ) (-11:ℝ) ∈ P7
  simp only [P7, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_7_10 : w 7 ∈ P 10 := by
  show pt (14:ℝ) (-11:ℝ) ∈ P10
  simp only [P10, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_8_1 : w 8 ∈ P 1 := by
  show pt (2:ℝ) (-5:ℝ) ∈ P1
  simp only [P1, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_8_5 : w 8 ∈ P 5 := by
  show pt (2:ℝ) (-5:ℝ) ∈ P5
  simp only [P5, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_8_6 : w 8 ∈ P 6 := by
  show pt (2:ℝ) (-5:ℝ) ∈ P6
  simp only [P6, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_8_9 : w 8 ∈ P 9 := by
  show pt (2:ℝ) (-5:ℝ) ∈ P9
  simp only [P9, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_8_10 : w 8 ∈ P 10 := by
  show pt (2:ℝ) (-5:ℝ) ∈ P10
  simp only [P10, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_9_2 : w 9 ∈ P 2 := by
  show pt (-5:ℝ) (10:ℝ) ∈ P2
  simp only [P2, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_9_3 : w 9 ∈ P 3 := by
  show pt (-5:ℝ) (10:ℝ) ∈ P3
  simp only [P3, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_9_4 : w 9 ∈ P 4 := by
  show pt (-5:ℝ) (10:ℝ) ∈ P4
  simp only [P4, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_9_9 : w 9 ∈ P 9 := by
  show pt (-5:ℝ) (10:ℝ) ∈ P9
  simp only [P9, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_10_2 : w 10 ∈ P 2 := by
  show pt (7:ℝ) (3:ℝ) ∈ P2
  simp only [P2, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_10_3 : w 10 ∈ P 3 := by
  show pt (7:ℝ) (3:ℝ) ∈ P3
  simp only [P3, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_10_6 : w 10 ∈ P 6 := by
  show pt (7:ℝ) (3:ℝ) ∈ P6
  simp only [P6, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_10_8 : w 10 ∈ P 8 := by
  show pt (7:ℝ) (3:ℝ) ∈ P8
  simp only [P8, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_11_2 : w 11 ∈ P 2 := by
  show pt (5:ℝ) (-1:ℝ) ∈ P2
  simp only [P2, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_11_5 : w 11 ∈ P 5 := by
  show pt (5:ℝ) (-1:ℝ) ∈ P5
  simp only [P5, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_11_6 : w 11 ∈ P 6 := by
  show pt (5:ℝ) (-1:ℝ) ∈ P6
  simp only [P6, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_11_7 : w 11 ∈ P 7 := by
  show pt (5:ℝ) (-1:ℝ) ∈ P7
  simp only [P7, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_12_3 : w 12 ∈ P 3 := by
  show pt (-5:ℝ) (9:ℝ) ∈ P3
  simp only [P3, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_12_4 : w 12 ∈ P 4 := by
  show pt (-5:ℝ) (9:ℝ) ∈ P4
  simp only [P4, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_12_7 : w 12 ∈ P 7 := by
  show pt (-5:ℝ) (9:ℝ) ∈ P7
  simp only [P7, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_12_9 : w 12 ∈ P 9 := by
  show pt (-5:ℝ) (9:ℝ) ∈ P9
  simp only [P9, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_13_3 : w 13 ∈ P 3 := by
  show pt (2:ℝ) (2:ℝ) ∈ P3
  simp only [P3, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_13_6 : w 13 ∈ P 6 := by
  show pt (2:ℝ) (2:ℝ) ∈ P6
  simp only [P6, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_13_7 : w 13 ∈ P 7 := by
  show pt (2:ℝ) (2:ℝ) ∈ P7
  simp only [P7, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_13_8 : w 13 ∈ P 8 := by
  show pt (2:ℝ) (2:ℝ) ∈ P8
  simp only [P8, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_14_4 : w 14 ∈ P 4 := by
  show pt (-62/17:ℝ) (13/17:ℝ) ∈ P4
  simp only [P4, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_14_5 : w 14 ∈ P 5 := by
  show pt (-62/17:ℝ) (13/17:ℝ) ∈ P5
  simp only [P5, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_14_8 : w 14 ∈ P 8 := by
  show pt (-62/17:ℝ) (13/17:ℝ) ∈ P8
  simp only [P8, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_14_9 : w 14 ∈ P 9 := by
  show pt (-62/17:ℝ) (13/17:ℝ) ∈ P9
  simp only [P9, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_15_4 : w 15 ∈ P 4 := by
  show pt (-2:ℝ) (2:ℝ) ∈ P4
  simp only [P4, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_15_7 : w 15 ∈ P 7 := by
  show pt (-2:ℝ) (2:ℝ) ∈ P7
  simp only [P7, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_15_8 : w 15 ∈ P 8 := by
  show pt (-2:ℝ) (2:ℝ) ∈ P8
  simp only [P8, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num
lemma w_15_9 : w 15 ∈ P 9 := by
  show pt (-2:ℝ) (2:ℝ) ∈ P9
  simp only [P9, Set.mem_inter_iff, mem_hp, pt0, pt1]
  norm_num

lemma w_mem (k : Fin 16) (i : Fin 11) (h : inc k i = true) : w k ∈ P i := by
  fin_cases k <;> fin_cases i
  · exact w_0_0
  · exact w_0_1
  · exact w_0_2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_0_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_1_0
  · exact w_1_1
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_1_4
  · exact absurd h (by decide)
  · exact w_1_6
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_1_10
  · exact w_2_0
  · exact w_2_1
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_2_6
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_2_9
  · exact w_2_10
  · exact w_3_0
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_3_3
  · exact w_3_4
  · exact w_3_5
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_3_10
  · exact w_4_0
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_4_4
  · exact w_4_5
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_4_8
  · exact absurd h (by decide)
  · exact w_4_10
  · exact w_5_0
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_5_5
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_5_8
  · exact w_5_9
  · exact w_5_10
  · exact absurd h (by decide)
  · exact w_6_1
  · exact w_6_2
  · exact w_6_3
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_6_8
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_7_1
  · exact w_7_2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_7_5
  · exact absurd h (by decide)
  · exact w_7_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_7_10
  · exact absurd h (by decide)
  · exact w_8_1
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_8_5
  · exact w_8_6
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_8_9
  · exact w_8_10
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_9_2
  · exact w_9_3
  · exact w_9_4
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_9_9
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_10_2
  · exact w_10_3
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_10_6
  · exact absurd h (by decide)
  · exact w_10_8
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_11_2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_11_5
  · exact w_11_6
  · exact w_11_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_12_3
  · exact w_12_4
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_12_7
  · exact absurd h (by decide)
  · exact w_12_9
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_13_3
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_13_6
  · exact w_13_7
  · exact w_13_8
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_14_4
  · exact w_14_5
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_14_8
  · exact w_14_9
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_15_4
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact w_15_7
  · exact w_15_8
  · exact w_15_9
  · exact absurd h (by decide)

def G (a b c : Fin 11) : Bool :=
  (List.finRange 16).any fun k => inc k a && inc k b && inc k c

lemma comb : ∀ a b c d : Fin 11, a < b → b < c → c < d →
    G a b c = true ∨ G a b d = true ∨ G a c d = true ∨ G b c d = true := by
  decide +kernel

lemma G_sound {a b c : Fin 11} (h : G a b c = true) :
    ∃ x : Plane, x ∈ P a ∧ x ∈ P b ∧ x ∈ P c := by
  simp only [G, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨k, -, ⟨ha, hb⟩, hc⟩ := h
  exact ⟨w k, w_mem k a ha, w_mem k b hb, w_mem k c hc⟩

lemma triple {s : Finset (Fin 11)} {a b c : Fin 11} (hab : a < b) (hbc : b < c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (h : G a b c = true) :
    ∃ t ⊆ s, t.card = 3 ∧ ∃ x : Plane, ∀ i ∈ t, x ∈ P i := by
  obtain ⟨x, hxa, hxb, hxc⟩ := G_sound h
  refine ⟨{a, b, c}, ?_, ?_, x, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  · exact Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption

lemma P_fourThree : FourThree P := by
  intro s hs
  set e := s.orderEmbOfFin hs
  have m : ∀ j, e j ∈ s := fun j => Finset.orderEmbOfFin_mem s hs j
  have l01 : e 0 < e 1 := e.strictMono (by decide)
  have l12 : e 1 < e 2 := e.strictMono (by decide)
  have l23 : e 2 < e 3 := e.strictMono (by decide)
  rcases comb (e 0) (e 1) (e 2) (e 3) l01 l12 l23 with h | h | h | h
  · exact triple l01 l12 (m 0) (m 1) (m 2) h
  · exact triple l01 (l12.trans l23) (m 0) (m 1) (m 3) h
  · exact triple (l01.trans l12) l23 (m 0) (m 2) (m 3) h
  · exact triple l12 l23 (m 1) (m 2) (m 3) h

lemma e_0_1_3 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 1) (hc : p ∈ P 3) : False := by
  change p ∈ P0 at ha
  change p ∈ P1 at hb
  change p ∈ P3 at hc
  simp only [P0, P1, P3, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_0_1_5 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 1) (hc : p ∈ P 5) : False := by
  change p ∈ P0 at ha
  change p ∈ P1 at hb
  change p ∈ P5 at hc
  simp only [P0, P1, P5, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_0_1_8 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 1) (hc : p ∈ P 8) : False := by
  change p ∈ P0 at ha
  change p ∈ P1 at hb
  change p ∈ P8 at hc
  simp only [P0, P1, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_2_3 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 2) (hc : p ∈ P 3) : False := by
  change p ∈ P0 at ha
  change p ∈ P2 at hb
  change p ∈ P3 at hc
  simp only [P0, P2, P3, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_0_2_4 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 2) (hc : p ∈ P 4) : False := by
  change p ∈ P0 at ha
  change p ∈ P2 at hb
  change p ∈ P4 at hc
  simp only [P0, P2, P4, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_2_5 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 2) (hc : p ∈ P 5) : False := by
  change p ∈ P0 at ha
  change p ∈ P2 at hb
  change p ∈ P5 at hc
  simp only [P0, P2, P5, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_0_2_6 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 2) (hc : p ∈ P 6) : False := by
  change p ∈ P0 at ha
  change p ∈ P2 at hb
  change p ∈ P6 at hc
  simp only [P0, P2, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_0_2_8 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 2) (hc : p ∈ P 8) : False := by
  change p ∈ P0 at ha
  change p ∈ P2 at hb
  change p ∈ P8 at hc
  simp only [P0, P2, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_2_10 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 2) (hc : p ∈ P 10) : False := by
  change p ∈ P0 at ha
  change p ∈ P2 at hb
  change p ∈ P10 at hc
  simp only [P0, P2, P10, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_0_3_6 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 3) (hc : p ∈ P 6) : False := by
  change p ∈ P0 at ha
  change p ∈ P3 at hb
  change p ∈ P6 at hc
  simp only [P0, P3, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_0_3_7 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 3) (hc : p ∈ P 7) : False := by
  change p ∈ P0 at ha
  change p ∈ P3 at hb
  change p ∈ P7 at hc
  simp only [P0, P3, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_3_8 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 3) (hc : p ∈ P 8) : False := by
  change p ∈ P0 at ha
  change p ∈ P3 at hb
  change p ∈ P8 at hc
  simp only [P0, P3, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_3_9 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 3) (hc : p ∈ P 9) : False := by
  change p ∈ P0 at ha
  change p ∈ P3 at hb
  change p ∈ P9 at hc
  simp only [P0, P3, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_0_4_7 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 4) (hc : p ∈ P 7) : False := by
  change p ∈ P0 at ha
  change p ∈ P4 at hb
  change p ∈ P7 at hc
  simp only [P0, P4, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_4_9 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 4) (hc : p ∈ P 9) : False := by
  change p ∈ P0 at ha
  change p ∈ P4 at hb
  change p ∈ P9 at hc
  simp only [P0, P4, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_0_5_6 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 5) (hc : p ∈ P 6) : False := by
  change p ∈ P0 at ha
  change p ∈ P5 at hb
  change p ∈ P6 at hc
  simp only [P0, P5, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_0_5_7 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 5) (hc : p ∈ P 7) : False := by
  change p ∈ P0 at ha
  change p ∈ P5 at hb
  change p ∈ P7 at hc
  simp only [P0, P5, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_6_7 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 6) (hc : p ∈ P 7) : False := by
  change p ∈ P0 at ha
  change p ∈ P6 at hb
  change p ∈ P7 at hc
  simp only [P0, P6, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_6_8 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 6) (hc : p ∈ P 8) : False := by
  change p ∈ P0 at ha
  change p ∈ P6 at hb
  change p ∈ P8 at hc
  simp only [P0, P6, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_7_8 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 7) (hc : p ∈ P 8) : False := by
  change p ∈ P0 at ha
  change p ∈ P7 at hb
  change p ∈ P8 at hc
  simp only [P0, P7, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_0_7_10 (p : Plane) (ha : p ∈ P 0) (hb : p ∈ P 7) (hc : p ∈ P 10) : False := by
  change p ∈ P0 at ha
  change p ∈ P7 at hb
  change p ∈ P10 at hc
  simp only [P0, P7, P10, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_1_2_4 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 2) (hc : p ∈ P 4) : False := by
  change p ∈ P1 at ha
  change p ∈ P2 at hb
  change p ∈ P4 at hc
  simp only [P1, P2, P4, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_1_2_6 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 2) (hc : p ∈ P 6) : False := by
  change p ∈ P1 at ha
  change p ∈ P2 at hb
  change p ∈ P6 at hc
  simp only [P1, P2, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_1_2_9 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 2) (hc : p ∈ P 9) : False := by
  change p ∈ P1 at ha
  change p ∈ P2 at hb
  change p ∈ P9 at hc
  simp only [P1, P2, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_1_3_4 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 3) (hc : p ∈ P 4) : False := by
  change p ∈ P1 at ha
  change p ∈ P3 at hb
  change p ∈ P4 at hc
  simp only [P1, P3, P4, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_1_3_6 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 3) (hc : p ∈ P 6) : False := by
  change p ∈ P1 at ha
  change p ∈ P3 at hb
  change p ∈ P6 at hc
  simp only [P1, P3, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_1_3_7 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 3) (hc : p ∈ P 7) : False := by
  change p ∈ P1 at ha
  change p ∈ P3 at hb
  change p ∈ P7 at hc
  simp only [P1, P3, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_1_3_9 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 3) (hc : p ∈ P 9) : False := by
  change p ∈ P1 at ha
  change p ∈ P3 at hb
  change p ∈ P9 at hc
  simp only [P1, P3, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_1_4_5 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 4) (hc : p ∈ P 5) : False := by
  change p ∈ P1 at ha
  change p ∈ P4 at hb
  change p ∈ P5 at hc
  simp only [P1, P4, P5, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_1_4_7 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 4) (hc : p ∈ P 7) : False := by
  change p ∈ P1 at ha
  change p ∈ P4 at hb
  change p ∈ P7 at hc
  simp only [P1, P4, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_1_4_9 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 4) (hc : p ∈ P 9) : False := by
  change p ∈ P1 at ha
  change p ∈ P4 at hb
  change p ∈ P9 at hc
  simp only [P1, P4, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_1_5_8 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 5) (hc : p ∈ P 8) : False := by
  change p ∈ P1 at ha
  change p ∈ P5 at hb
  change p ∈ P8 at hc
  simp only [P1, P5, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_1_6_7 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 6) (hc : p ∈ P 7) : False := by
  change p ∈ P1 at ha
  change p ∈ P6 at hb
  change p ∈ P7 at hc
  simp only [P1, P6, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_1_6_8 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 6) (hc : p ∈ P 8) : False := by
  change p ∈ P1 at ha
  change p ∈ P6 at hb
  change p ∈ P8 at hc
  simp only [P1, P6, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_1_7_8 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 7) (hc : p ∈ P 8) : False := by
  change p ∈ P1 at ha
  change p ∈ P7 at hb
  change p ∈ P8 at hc
  simp only [P1, P7, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_1_7_9 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 7) (hc : p ∈ P 9) : False := by
  change p ∈ P1 at ha
  change p ∈ P7 at hb
  change p ∈ P9 at hc
  simp only [P1, P7, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_1_8_9 (p : Plane) (ha : p ∈ P 1) (hb : p ∈ P 8) (hc : p ∈ P 9) : False := by
  change p ∈ P1 at ha
  change p ∈ P8 at hb
  change p ∈ P9 at hc
  simp only [P1, P8, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_2_3_5 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 3) (hc : p ∈ P 5) : False := by
  change p ∈ P2 at ha
  change p ∈ P3 at hb
  change p ∈ P5 at hc
  simp only [P2, P3, P5, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_2_3_7 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 3) (hc : p ∈ P 7) : False := by
  change p ∈ P2 at ha
  change p ∈ P3 at hb
  change p ∈ P7 at hc
  simp only [P2, P3, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_2_4_5 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 4) (hc : p ∈ P 5) : False := by
  change p ∈ P2 at ha
  change p ∈ P4 at hb
  change p ∈ P5 at hc
  simp only [P2, P4, P5, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_2_4_6 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 4) (hc : p ∈ P 6) : False := by
  change p ∈ P2 at ha
  change p ∈ P4 at hb
  change p ∈ P6 at hc
  simp only [P2, P4, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_2_5_8 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 5) (hc : p ∈ P 8) : False := by
  change p ∈ P2 at ha
  change p ∈ P5 at hb
  change p ∈ P8 at hc
  simp only [P2, P5, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_2_5_9 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 5) (hc : p ∈ P 9) : False := by
  change p ∈ P2 at ha
  change p ∈ P5 at hb
  change p ∈ P9 at hc
  simp only [P2, P5, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_2_6_9 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 6) (hc : p ∈ P 9) : False := by
  change p ∈ P2 at ha
  change p ∈ P6 at hb
  change p ∈ P9 at hc
  simp only [P2, P6, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_2_7_8 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 7) (hc : p ∈ P 8) : False := by
  change p ∈ P2 at ha
  change p ∈ P7 at hb
  change p ∈ P8 at hc
  simp only [P2, P7, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_2_7_9 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 7) (hc : p ∈ P 9) : False := by
  change p ∈ P2 at ha
  change p ∈ P7 at hb
  change p ∈ P9 at hc
  simp only [P2, P7, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_2_8_9 (p : Plane) (ha : p ∈ P 2) (hb : p ∈ P 8) (hc : p ∈ P 9) : False := by
  change p ∈ P2 at ha
  change p ∈ P8 at hb
  change p ∈ P9 at hc
  simp only [P2, P8, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_3_4_6 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 4) (hc : p ∈ P 6) : False := by
  change p ∈ P3 at ha
  change p ∈ P4 at hb
  change p ∈ P6 at hc
  simp only [P3, P4, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_3_4_8 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 4) (hc : p ∈ P 8) : False := by
  change p ∈ P3 at ha
  change p ∈ P4 at hb
  change p ∈ P8 at hc
  simp only [P3, P4, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_3_5_6 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 5) (hc : p ∈ P 6) : False := by
  change p ∈ P3 at ha
  change p ∈ P5 at hb
  change p ∈ P6 at hc
  simp only [P3, P5, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_3_5_7 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 5) (hc : p ∈ P 7) : False := by
  change p ∈ P3 at ha
  change p ∈ P5 at hb
  change p ∈ P7 at hc
  simp only [P3, P5, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_3_5_8 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 5) (hc : p ∈ P 8) : False := by
  change p ∈ P3 at ha
  change p ∈ P5 at hb
  change p ∈ P8 at hc
  simp only [P3, P5, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_3_5_9 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 5) (hc : p ∈ P 9) : False := by
  change p ∈ P3 at ha
  change p ∈ P5 at hb
  change p ∈ P9 at hc
  simp only [P3, P5, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_3_6_9 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 6) (hc : p ∈ P 9) : False := by
  change p ∈ P3 at ha
  change p ∈ P6 at hb
  change p ∈ P9 at hc
  simp only [P3, P6, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_3_6_10 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 6) (hc : p ∈ P 10) : False := by
  change p ∈ P3 at ha
  change p ∈ P6 at hb
  change p ∈ P10 at hc
  simp only [P3, P6, P10, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_3_8_9 (p : Plane) (ha : p ∈ P 3) (hb : p ∈ P 8) (hc : p ∈ P 9) : False := by
  change p ∈ P3 at ha
  change p ∈ P8 at hb
  change p ∈ P9 at hc
  simp only [P3, P8, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_4_5_6 (p : Plane) (ha : p ∈ P 4) (hb : p ∈ P 5) (hc : p ∈ P 6) : False := by
  change p ∈ P4 at ha
  change p ∈ P5 at hb
  change p ∈ P6 at hc
  simp only [P4, P5, P6, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_4_5_7 (p : Plane) (ha : p ∈ P 4) (hb : p ∈ P 5) (hc : p ∈ P 7) : False := by
  change p ∈ P4 at ha
  change p ∈ P5 at hb
  change p ∈ P7 at hc
  simp only [P4, P5, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_4_6_7 (p : Plane) (ha : p ∈ P 4) (hb : p ∈ P 6) (hc : p ∈ P 7) : False := by
  change p ∈ P4 at ha
  change p ∈ P6 at hb
  change p ∈ P7 at hc
  simp only [P4, P6, P7, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_4_6_8 (p : Plane) (ha : p ∈ P 4) (hb : p ∈ P 6) (hc : p ∈ P 8) : False := by
  change p ∈ P4 at ha
  change p ∈ P6 at hb
  change p ∈ P8 at hc
  simp only [P4, P6, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_4_6_9 (p : Plane) (ha : p ∈ P 4) (hb : p ∈ P 6) (hc : p ∈ P 9) : False := by
  change p ∈ P4 at ha
  change p ∈ P6 at hb
  change p ∈ P9 at hc
  simp only [P4, P6, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_4_9_10 (p : Plane) (ha : p ∈ P 4) (hb : p ∈ P 9) (hc : p ∈ P 10) : False := by
  change p ∈ P4 at ha
  change p ∈ P9 at hb
  change p ∈ P10 at hc
  simp only [P4, P9, P10, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  linarith
lemma e_5_6_8 (p : Plane) (ha : p ∈ P 5) (hb : p ∈ P 6) (hc : p ∈ P 8) : False := by
  change p ∈ P5 at ha
  change p ∈ P6 at hb
  change p ∈ P8 at hc
  simp only [P5, P6, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_5_7_8 (p : Plane) (ha : p ∈ P 5) (hb : p ∈ P 7) (hc : p ∈ P 8) : False := by
  change p ∈ P5 at ha
  change p ∈ P7 at hb
  change p ∈ P8 at hc
  simp only [P5, P7, P8, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  linarith
lemma e_5_7_9 (p : Plane) (ha : p ∈ P 5) (hb : p ∈ P 7) (hc : p ∈ P 9) : False := by
  change p ∈ P5 at ha
  change p ∈ P7 at hb
  change p ∈ P9 at hc
  simp only [P5, P7, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_6_7_9 (p : Plane) (ha : p ∈ P 6) (hb : p ∈ P 7) (hc : p ∈ P 9) : False := by
  change p ∈ P6 at ha
  change p ∈ P7 at hb
  change p ∈ P9 at hc
  simp only [P6, P7, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith
lemma e_6_8_9 (p : Plane) (ha : p ∈ P 6) (hb : p ∈ P 8) (hc : p ∈ P 9) : False := by
  change p ∈ P6 at ha
  change p ∈ P8 at hb
  change p ∈ P9 at hc
  simp only [P6, P8, P9, Set.mem_inter_iff, mem_hp] at ha hb hc
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := ha
  obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hb
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hc
  linarith

lemma P_not_pierced : ¬ PiercedBy P 3 := by
  rintro ⟨x, hx⟩
  have h : ∀ i, x 0 ∈ P i ∨ x 1 ∈ P i ∨ x 2 ∈ P i := by
    intro i
    obtain ⟨j, hj⟩ := hx i
    fin_cases j
    exacts [Or.inl hj, Or.inr (Or.inl hj), Or.inr (Or.inr hj)]
  rcases h 5 with q5_0 | q5_1 | q5_2
  · rcases h 6 with q6_0 | q6_1 | q6_2
    · rcases h 8 with q8_0 | q8_1 | q8_2
      · exact e_5_6_8 (x 0) q5_0 q6_0 q8_0
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · exact e_3_5_6 (x 0) q3_0 q5_0 q6_0
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · exact e_4_5_6 (x 0) q4_0 q5_0 q6_0
          · exact e_3_4_8 (x 1) q3_1 q4_1 q8_1
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · rcases h 7 with q7_0 | q7_1 | q7_2
              · exact e_5_7_9 (x 0) q5_0 q7_0 q9_0
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_2_5_9 (x 0) q2_0 q5_0 q9_0
                · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
                  · exact e_0_3_7 (x 1) q0_1 q3_1 q7_1
                  · exact e_0_2_4 (x 2) q0_2 q2_2 q4_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
                · exact e_0_3_8 (x 1) q0_1 q3_1 q8_1
                · exact e_0_4_7 (x 2) q0_2 q4_2 q7_2
            · exact e_3_8_9 (x 1) q3_1 q8_1 q9_1
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
              · exact e_0_3_8 (x 1) q0_1 q3_1 q8_1
              · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · exact e_5_7_9 (x 0) q5_0 q7_0 q9_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
              · exact e_1_8_9 (x 1) q1_1 q8_1 q9_1
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_4_5_6 (x 0) q4_0 q5_0 q6_0
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
                  · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
                  · exact e_0_1_3 (x 2) q0_2 q1_2 q3_2
                · exact e_1_3_4 (x 2) q1_2 q3_2 q4_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
                · exact e_0_1_8 (x 1) q0_1 q1_1 q8_1
                · exact e_1_3_9 (x 2) q1_2 q3_2 q9_2
              · exact e_0_3_9 (x 2) q0_2 q3_2 q9_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
            · exact e_0_7_8 (x 1) q0_1 q7_1 q8_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
                · exact e_2_7_8 (x 1) q2_1 q7_1 q8_1
                · exact e_0_2_3 (x 2) q0_2 q2_2 q3_2
              · exact e_1_7_8 (x 1) q1_1 q7_1 q8_1
              · exact e_0_1_3 (x 2) q0_2 q1_2 q3_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
                · exact e_0_2_8 (x 1) q0_1 q2_1 q8_1
                · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
              · exact e_0_1_8 (x 1) q0_1 q1_1 q8_1
              · exact e_1_3_7 (x 2) q1_2 q3_2 q7_2
            · exact e_0_3_7 (x 2) q0_2 q3_2 q7_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · exact e_3_5_6 (x 0) q3_0 q5_0 q6_0
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · exact e_5_7_9 (x 0) q5_0 q7_0 q9_0
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
              · exact e_0_3_9 (x 1) q0_1 q3_1 q9_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
                · exact e_1_3_9 (x 1) q1_1 q3_1 q9_1
                · exact e_0_1_8 (x 2) q0_2 q1_2 q8_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_4_5_6 (x 0) q4_0 q5_0 q6_0
                · exact e_1_3_4 (x 1) q1_1 q3_1 q4_1
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
                  · exact e_0_1_3 (x 1) q0_1 q1_1 q3_1
                  · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
              · exact e_1_8_9 (x 2) q1_2 q8_2 q9_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
            · exact e_0_3_7 (x 1) q0_1 q3_1 q7_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
                · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                · exact e_0_2_8 (x 2) q0_2 q2_2 q8_2
              · exact e_1_3_7 (x 1) q1_1 q3_1 q7_1
              · exact e_0_1_8 (x 2) q0_2 q1_2 q8_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
                · exact e_0_2_3 (x 1) q0_1 q2_1 q3_1
                · exact e_2_7_8 (x 2) q2_2 q7_2 q8_2
              · exact e_0_1_3 (x 1) q0_1 q1_1 q3_1
              · exact e_1_7_8 (x 2) q1_2 q7_2 q8_2
            · exact e_0_7_8 (x 2) q0_2 q7_2 q8_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · exact e_4_5_6 (x 0) q4_0 q5_0 q6_0
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · rcases h 7 with q7_0 | q7_1 | q7_2
              · exact e_5_7_9 (x 0) q5_0 q7_0 q9_0
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
                · exact e_0_4_7 (x 1) q0_1 q4_1 q7_1
                · exact e_0_3_8 (x 2) q0_2 q3_2 q8_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_2_5_9 (x 0) q2_0 q5_0 q9_0
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
                  · exact e_0_2_4 (x 1) q0_1 q2_1 q4_1
                  · exact e_0_3_7 (x 2) q0_2 q3_2 q7_2
                · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_5_6 (x 0) q0_0 q5_0 q6_0
              · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
              · exact e_0_3_8 (x 2) q0_2 q3_2 q8_2
            · exact e_3_8_9 (x 2) q3_2 q8_2 q9_2
          · exact e_3_4_8 (x 2) q3_2 q4_2 q8_2
    · rcases h 9 with q9_0 | q9_1 | q9_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · exact e_3_5_9 (x 0) q3_0 q5_0 q9_0
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 10 with q10_0 | q10_1 | q10_2
            · exact e_4_9_10 (x 0) q4_0 q9_0 q10_0
            · exact e_3_6_10 (x 1) q3_1 q6_1 q10_1
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
              · exact e_0_3_6 (x 1) q0_1 q3_1 q6_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
                · exact e_1_3_6 (x 1) q1_1 q3_1 q6_1
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · exact e_2_4_5 (x 0) q2_0 q4_0 q5_0
                  · rcases h 7 with q7_0 | q7_1 | q7_2
                    · exact e_4_5_7 (x 0) q4_0 q5_0 q7_0
                    · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                    · exact e_0_7_10 (x 2) q0_2 q7_2 q10_2
                  · exact e_0_2_10 (x 2) q0_2 q2_2 q10_2
          · exact e_3_4_6 (x 1) q3_1 q4_1 q6_1
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
              · exact e_1_3_6 (x 1) q1_1 q3_1 q6_1
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_0_2_5 (x 0) q0_0 q2_0 q5_0
                · rcases h 7 with q7_0 | q7_1 | q7_2
                  · exact e_0_5_7 (x 0) q0_0 q5_0 q7_0
                  · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                  · exact e_1_4_7 (x 2) q1_2 q4_2 q7_2
                · exact e_1_2_4 (x 2) q1_2 q2_2 q4_2
            · exact e_0_3_6 (x 1) q0_1 q3_1 q6_1
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_5_9 (x 0) q2_0 q5_0 q9_0
              · rcases h 7 with q7_0 | q7_1 | q7_2
                · exact e_5_7_9 (x 0) q5_0 q7_0 q9_0
                · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                · exact e_0_4_7 (x 2) q0_2 q4_2 q7_2
              · exact e_0_2_4 (x 2) q0_2 q2_2 q4_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_5_7_9 (x 0) q5_0 q7_0 q9_0
          · rcases h 4 with q4_0 | q4_1 | q4_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
              · exact e_0_6_7 (x 1) q0_1 q6_1 q7_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
                · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
                · exact e_0_1_3 (x 2) q0_2 q1_2 q3_2
            · exact e_4_6_7 (x 1) q4_1 q6_1 q7_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
                · exact e_0_6_7 (x 1) q0_1 q6_1 q7_1
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · exact e_1_2_9 (x 0) q1_0 q2_0 q9_0
                  · rcases h 8 with q8_0 | q8_1 | q8_2
                    · exact e_1_5_8 (x 0) q1_0 q5_0 q8_0
                    · exact e_2_7_8 (x 1) q2_1 q7_1 q8_1
                    · exact e_0_3_8 (x 2) q0_2 q3_2 q8_2
                  · exact e_0_2_3 (x 2) q0_2 q2_2 q3_2
              · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
              · exact e_1_3_4 (x 2) q1_2 q3_2 q4_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_5_9 (x 0) q2_0 q5_0 q9_0
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
                · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
                · exact e_1_3_7 (x 2) q1_2 q3_2 q7_2
              · exact e_0_2_6 (x 1) q0_1 q2_1 q6_1
              · exact e_0_3_7 (x 2) q0_2 q3_2 q7_2
            · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_5_7_8 (x 0) q5_0 q7_0 q8_0
          · exact e_6_7_9 (x 1) q6_1 q7_1 q9_1
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_5_8 (x 0) q3_0 q5_0 q8_0
            · exact e_3_6_9 (x 1) q3_1 q6_1 q9_1
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_5_8 (x 0) q2_0 q5_0 q8_0
              · exact e_2_6_9 (x 1) q2_1 q6_1 q9_1
              · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
        · exact e_6_8_9 (x 1) q6_1 q8_1 q9_1
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_5_7 (x 0) q3_0 q5_0 q7_0
            · exact e_3_6_9 (x 1) q3_1 q6_1 q9_1
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_4_5_7 (x 0) q4_0 q5_0 q7_0
              · exact e_4_6_9 (x 1) q4_1 q6_1 q9_1
              · exact e_3_4_8 (x 2) q3_2 q4_2 q8_2
          · exact e_6_7_9 (x 1) q6_1 q7_1 q9_1
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · rcases h 3 with q3_0 | q3_1 | q3_2
              · exact e_2_3_5 (x 0) q2_0 q3_0 q5_0
              · exact e_3_6_9 (x 1) q3_1 q6_1 q9_1
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_2_4_5 (x 0) q2_0 q4_0 q5_0
                · exact e_4_6_9 (x 1) q4_1 q6_1 q9_1
                · exact e_3_4_8 (x 2) q3_2 q4_2 q8_2
            · exact e_2_6_9 (x 1) q2_1 q6_1 q9_1
            · exact e_2_7_8 (x 2) q2_2 q7_2 q8_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_5_7_8 (x 0) q5_0 q7_0 q8_0
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · exact e_1_5_8 (x 0) q1_0 q5_0 q8_0
            · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_5_8 (x 0) q2_0 q5_0 q8_0
              · rcases h 3 with q3_0 | q3_1 | q3_2
                · exact e_3_5_8 (x 0) q3_0 q5_0 q8_0
                · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                · exact e_1_3_9 (x 2) q1_2 q3_2 q9_2
              · exact e_1_2_9 (x 2) q1_2 q2_2 q9_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_5_8 (x 0) q2_0 q5_0 q8_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_5_8 (x 0) q1_0 q5_0 q8_0
              · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
              · exact e_1_7_9 (x 2) q1_2 q7_2 q9_2
            · exact e_2_7_9 (x 2) q2_2 q7_2 q9_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 7 with q7_0 | q7_1 | q7_2
            · exact e_4_5_7 (x 0) q4_0 q5_0 q7_0
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_4_5 (x 0) q2_0 q4_0 q5_0
              · exact e_2_7_8 (x 1) q2_1 q7_1 q8_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
                · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
                · exact e_1_2_9 (x 2) q1_2 q2_2 q9_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
              · exact e_1_6_8 (x 1) q1_1 q6_1 q8_1
              · exact e_1_7_9 (x 2) q1_2 q7_2 q9_2
          · exact e_4_6_8 (x 1) q4_1 q6_1 q8_1
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
              · exact e_1_6_8 (x 1) q1_1 q6_1 q8_1
              · exact e_1_4_9 (x 2) q1_2 q4_2 q9_2
            · exact e_0_6_8 (x 1) q0_1 q6_1 q8_1
            · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
        · rcases h 2 with q2_0 | q2_1 | q2_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_2_3_5 (x 0) q2_0 q3_0 q5_0
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_2_4_5 (x 0) q2_0 q4_0 q5_0
              · exact e_3_4_6 (x 1) q3_1 q4_1 q6_1
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_2_5 (x 0) q0_0 q2_0 q5_0
                · exact e_0_3_6 (x 1) q0_1 q3_1 q6_1
                · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
            · exact e_3_8_9 (x 2) q3_2 q8_2 q9_2
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
              · exact e_2_4_6 (x 1) q2_1 q4_1 q6_1
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
                · exact e_0_2_6 (x 1) q0_1 q2_1 q6_1
                · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
            · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
            · exact e_1_8_9 (x 2) q1_2 q8_2 q9_2
          · exact e_2_8_9 (x 2) q2_2 q8_2 q9_2
    · rcases h 9 with q9_0 | q9_1 | q9_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · exact e_3_5_9 (x 0) q3_0 q5_0 q9_0
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_5_7_9 (x 0) q5_0 q7_0 q9_0
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_5_9 (x 0) q2_0 q5_0 q9_0
            · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
                · exact e_1_3_7 (x 1) q1_1 q3_1 q7_1
                · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
              · exact e_0_3_7 (x 1) q0_1 q3_1 q7_1
              · exact e_0_2_6 (x 2) q0_2 q2_2 q6_2
          · rcases h 4 with q4_0 | q4_1 | q4_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
                · exact e_0_1_3 (x 1) q0_1 q1_1 q3_1
                · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
              · exact e_0_6_7 (x 2) q0_2 q6_2 q7_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · exact e_1_2_9 (x 0) q1_0 q2_0 q9_0
                  · exact e_0_2_3 (x 1) q0_1 q2_1 q3_1
                  · rcases h 8 with q8_0 | q8_1 | q8_2
                    · exact e_1_5_8 (x 0) q1_0 q5_0 q8_0
                    · exact e_0_3_8 (x 1) q0_1 q3_1 q8_1
                    · exact e_2_7_8 (x 2) q2_2 q7_2 q8_2
                · exact e_0_6_7 (x 2) q0_2 q6_2 q7_2
              · exact e_1_3_4 (x 1) q1_1 q3_1 q4_1
              · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
            · exact e_4_6_7 (x 2) q4_2 q6_2 q7_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 10 with q10_0 | q10_1 | q10_2
            · exact e_4_9_10 (x 0) q4_0 q9_0 q10_0
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · exact e_2_4_5 (x 0) q2_0 q4_0 q5_0
                  · exact e_0_2_10 (x 1) q0_1 q2_1 q10_1
                  · rcases h 7 with q7_0 | q7_1 | q7_2
                    · exact e_4_5_7 (x 0) q4_0 q5_0 q7_0
                    · exact e_0_7_10 (x 1) q0_1 q7_1 q10_1
                    · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
                · exact e_1_3_6 (x 2) q1_2 q3_2 q6_2
              · exact e_0_3_6 (x 2) q0_2 q3_2 q6_2
            · exact e_3_6_10 (x 2) q3_2 q6_2 q10_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_0_2_5 (x 0) q0_0 q2_0 q5_0
                · exact e_1_2_4 (x 1) q1_1 q2_1 q4_1
                · rcases h 7 with q7_0 | q7_1 | q7_2
                  · exact e_0_5_7 (x 0) q0_0 q5_0 q7_0
                  · exact e_1_4_7 (x 1) q1_1 q4_1 q7_1
                  · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
              · exact e_1_3_6 (x 2) q1_2 q3_2 q6_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_5_9 (x 0) q2_0 q5_0 q9_0
              · exact e_0_2_4 (x 1) q0_1 q2_1 q4_1
              · rcases h 7 with q7_0 | q7_1 | q7_2
                · exact e_5_7_9 (x 0) q5_0 q7_0 q9_0
                · exact e_0_4_7 (x 1) q0_1 q4_1 q7_1
                · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
            · exact e_0_3_6 (x 2) q0_2 q3_2 q6_2
          · exact e_3_4_6 (x 2) q3_2 q4_2 q6_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_5_7_8 (x 0) q5_0 q7_0 q8_0
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_5_8 (x 0) q2_0 q5_0 q8_0
            · exact e_2_7_9 (x 1) q2_1 q7_1 q9_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_5_8 (x 0) q1_0 q5_0 q8_0
              · exact e_1_7_9 (x 1) q1_1 q7_1 q9_1
              · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · exact e_1_5_8 (x 0) q1_0 q5_0 q8_0
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_5_8 (x 0) q2_0 q5_0 q8_0
              · exact e_1_2_9 (x 1) q1_1 q2_1 q9_1
              · rcases h 3 with q3_0 | q3_1 | q3_2
                · exact e_3_5_8 (x 0) q3_0 q5_0 q8_0
                · exact e_1_3_9 (x 1) q1_1 q3_1 q9_1
                · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
            · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
        · rcases h 2 with q2_0 | q2_1 | q2_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_2_3_5 (x 0) q2_0 q3_0 q5_0
            · exact e_3_8_9 (x 1) q3_1 q8_1 q9_1
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_2_4_5 (x 0) q2_0 q4_0 q5_0
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_2_5 (x 0) q0_0 q2_0 q5_0
                · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
                · exact e_0_3_6 (x 2) q0_2 q3_2 q6_2
              · exact e_3_4_6 (x 2) q3_2 q4_2 q6_2
          · exact e_2_8_9 (x 1) q2_1 q8_1 q9_1
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
                · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
                · exact e_0_2_6 (x 2) q0_2 q2_2 q6_2
              · exact e_2_4_6 (x 2) q2_2 q4_2 q6_2
            · exact e_1_8_9 (x 1) q1_1 q8_1 q9_1
            · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 7 with q7_0 | q7_1 | q7_2
            · exact e_4_5_7 (x 0) q4_0 q5_0 q7_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
              · exact e_1_7_9 (x 1) q1_1 q7_1 q9_1
              · exact e_1_6_8 (x 2) q1_2 q6_2 q8_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_4_5 (x 0) q2_0 q4_0 q5_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_4_5 (x 0) q1_0 q4_0 q5_0
                · exact e_1_2_9 (x 1) q1_1 q2_1 q9_1
                · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
              · exact e_2_7_8 (x 2) q2_2 q7_2 q8_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_0_1_5 (x 0) q0_0 q1_0 q5_0
              · exact e_1_4_9 (x 1) q1_1 q4_1 q9_1
              · exact e_1_6_8 (x 2) q1_2 q6_2 q8_2
            · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
            · exact e_0_6_8 (x 2) q0_2 q6_2 q8_2
          · exact e_4_6_8 (x 2) q4_2 q6_2 q8_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_5_7_8 (x 0) q5_0 q7_0 q8_0
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_5_8 (x 0) q3_0 q5_0 q8_0
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_5_8 (x 0) q2_0 q5_0 q8_0
              · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
              · exact e_2_6_9 (x 2) q2_2 q6_2 q9_2
            · exact e_3_6_9 (x 2) q3_2 q6_2 q9_2
          · exact e_6_7_9 (x 2) q6_2 q7_2 q9_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_5_7 (x 0) q3_0 q5_0 q7_0
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_4_5_7 (x 0) q4_0 q5_0 q7_0
              · exact e_3_4_8 (x 1) q3_1 q4_1 q8_1
              · exact e_4_6_9 (x 2) q4_2 q6_2 q9_2
            · exact e_3_6_9 (x 2) q3_2 q6_2 q9_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · rcases h 3 with q3_0 | q3_1 | q3_2
              · exact e_2_3_5 (x 0) q2_0 q3_0 q5_0
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_2_4_5 (x 0) q2_0 q4_0 q5_0
                · exact e_3_4_8 (x 1) q3_1 q4_1 q8_1
                · exact e_4_6_9 (x 2) q4_2 q6_2 q9_2
              · exact e_3_6_9 (x 2) q3_2 q6_2 q9_2
            · exact e_2_7_8 (x 1) q2_1 q7_1 q8_1
            · exact e_2_6_9 (x 2) q2_2 q6_2 q9_2
          · exact e_6_7_9 (x 2) q6_2 q7_2 q9_2
        · exact e_6_8_9 (x 2) q6_2 q8_2 q9_2
  · rcases h 6 with q6_0 | q6_1 | q6_2
    · rcases h 9 with q9_0 | q9_1 | q9_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · exact e_6_8_9 (x 0) q6_0 q8_0 q9_0
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_6_7_9 (x 0) q6_0 q7_0 q9_0
          · exact e_5_7_8 (x 1) q5_1 q7_1 q8_1
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_6_9 (x 0) q3_0 q6_0 q9_0
            · exact e_3_5_8 (x 1) q3_1 q5_1 q8_1
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_6_9 (x 0) q2_0 q6_0 q9_0
              · exact e_2_5_8 (x 1) q2_1 q5_1 q8_1
              · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_6_7_9 (x 0) q6_0 q7_0 q9_0
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_6_9 (x 0) q3_0 q6_0 q9_0
            · exact e_3_5_7 (x 1) q3_1 q5_1 q7_1
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_4_6_9 (x 0) q4_0 q6_0 q9_0
              · exact e_4_5_7 (x 1) q4_1 q5_1 q7_1
              · exact e_3_4_8 (x 2) q3_2 q4_2 q8_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_6_9 (x 0) q2_0 q6_0 q9_0
            · rcases h 3 with q3_0 | q3_1 | q3_2
              · exact e_3_6_9 (x 0) q3_0 q6_0 q9_0
              · exact e_2_3_5 (x 1) q2_1 q3_1 q5_1
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_4_6_9 (x 0) q4_0 q6_0 q9_0
                · exact e_2_4_5 (x 1) q2_1 q4_1 q5_1
                · exact e_3_4_8 (x 2) q3_2 q4_2 q8_2
            · exact e_2_7_8 (x 2) q2_2 q7_2 q8_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · exact e_3_4_6 (x 0) q3_0 q4_0 q6_0
          · rcases h 10 with q10_0 | q10_1 | q10_2
            · exact e_3_6_10 (x 0) q3_0 q6_0 q10_0
            · exact e_4_9_10 (x 1) q4_1 q9_1 q10_1
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_3_6 (x 0) q0_0 q3_0 q6_0
              · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_3_6 (x 0) q1_0 q3_0 q6_0
                · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · rcases h 7 with q7_0 | q7_1 | q7_2
                    · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                    · exact e_4_5_7 (x 1) q4_1 q5_1 q7_1
                    · exact e_0_7_10 (x 2) q0_2 q7_2 q10_2
                  · exact e_2_4_5 (x 1) q2_1 q4_1 q5_1
                  · exact e_0_2_10 (x 2) q0_2 q2_2 q10_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_3_6 (x 0) q0_0 q3_0 q6_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_3_6 (x 0) q1_0 q3_0 q6_0
              · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · rcases h 7 with q7_0 | q7_1 | q7_2
                  · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                  · exact e_0_5_7 (x 1) q0_1 q5_1 q7_1
                  · exact e_1_4_7 (x 2) q1_2 q4_2 q7_2
                · exact e_0_2_5 (x 1) q0_1 q2_1 q5_1
                · exact e_1_2_4 (x 2) q1_2 q2_2 q4_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · rcases h 7 with q7_0 | q7_1 | q7_2
                · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                · exact e_5_7_9 (x 1) q5_1 q7_1 q9_1
                · exact e_0_4_7 (x 2) q0_2 q4_2 q7_2
              · exact e_2_5_9 (x 1) q2_1 q5_1 q9_1
              · exact e_0_2_4 (x 2) q0_2 q2_2 q4_2
        · exact e_3_5_9 (x 1) q3_1 q5_1 q9_1
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 4 with q4_0 | q4_1 | q4_2
            · exact e_4_6_7 (x 0) q4_0 q6_0 q7_0
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_6_7 (x 0) q0_0 q6_0 q7_0
              · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
                · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
                · exact e_0_1_3 (x 2) q0_2 q1_2 q3_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_6_7 (x 0) q0_0 q6_0 q7_0
                · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · rcases h 8 with q8_0 | q8_1 | q8_2
                    · exact e_2_7_8 (x 0) q2_0 q7_0 q8_0
                    · exact e_1_5_8 (x 1) q1_1 q5_1 q8_1
                    · exact e_0_3_8 (x 2) q0_2 q3_2 q8_2
                  · exact e_1_2_9 (x 1) q1_1 q2_1 q9_1
                  · exact e_0_2_3 (x 2) q0_2 q2_2 q3_2
              · exact e_1_3_4 (x 2) q1_2 q3_2 q4_2
          · exact e_5_7_9 (x 1) q5_1 q7_1 q9_1
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_2_6 (x 0) q0_0 q2_0 q6_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
                · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
                · exact e_1_3_7 (x 2) q1_2 q3_2 q7_2
              · exact e_0_3_7 (x 2) q0_2 q3_2 q7_2
            · exact e_2_5_9 (x 1) q2_1 q5_1 q9_1
            · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · exact e_4_6_8 (x 0) q4_0 q6_0 q8_0
          · rcases h 7 with q7_0 | q7_1 | q7_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_7_8 (x 0) q2_0 q7_0 q8_0
              · exact e_2_4_5 (x 1) q2_1 q4_1 q5_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
                · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
                · exact e_1_2_9 (x 2) q1_2 q2_2 q9_2
            · exact e_4_5_7 (x 1) q4_1 q5_1 q7_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_6_8 (x 0) q1_0 q6_0 q8_0
              · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
              · exact e_1_7_9 (x 2) q1_2 q7_2 q9_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_6_8 (x 0) q0_0 q6_0 q8_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_6_8 (x 0) q1_0 q6_0 q8_0
              · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
              · exact e_1_4_9 (x 2) q1_2 q4_2 q9_2
            · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
            · exact e_1_5_8 (x 1) q1_1 q5_1 q8_1
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · rcases h 3 with q3_0 | q3_1 | q3_2
                · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                · exact e_3_5_8 (x 1) q3_1 q5_1 q8_1
                · exact e_1_3_9 (x 2) q1_2 q3_2 q9_2
              · exact e_2_5_8 (x 1) q2_1 q5_1 q8_1
              · exact e_1_2_9 (x 2) q1_2 q2_2 q9_2
          · exact e_5_7_8 (x 1) q5_1 q7_1 q8_1
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
              · exact e_1_5_8 (x 1) q1_1 q5_1 q8_1
              · exact e_1_7_9 (x 2) q1_2 q7_2 q9_2
            · exact e_2_5_8 (x 1) q2_1 q5_1 q8_1
            · exact e_2_7_9 (x 2) q2_2 q7_2 q9_2
        · rcases h 2 with q2_0 | q2_1 | q2_2
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_2_4_6 (x 0) q2_0 q4_0 q6_0
              · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_2_6 (x 0) q0_0 q2_0 q6_0
                · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
                · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
            · exact e_1_8_9 (x 2) q1_2 q8_2 q9_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_3_4_6 (x 0) q3_0 q4_0 q6_0
              · exact e_2_4_5 (x 1) q2_1 q4_1 q5_1
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_3_6 (x 0) q0_0 q3_0 q6_0
                · exact e_0_2_5 (x 1) q0_1 q2_1 q5_1
                · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
            · exact e_2_3_5 (x 1) q2_1 q3_1 q5_1
            · exact e_3_8_9 (x 2) q3_2 q8_2 q9_2
          · exact e_2_8_9 (x 2) q2_2 q8_2 q9_2
    · rcases h 8 with q8_0 | q8_1 | q8_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · exact e_3_4_8 (x 0) q3_0 q4_0 q8_0
          · exact e_4_5_6 (x 1) q4_1 q5_1 q6_1
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · exact e_3_8_9 (x 0) q3_0 q8_0 q9_0
            · rcases h 7 with q7_0 | q7_1 | q7_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                · exact e_2_5_9 (x 1) q2_1 q5_1 q9_1
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_3_7 (x 0) q0_0 q3_0 q7_0
                  · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
                  · exact e_0_2_4 (x 2) q0_2 q2_2 q4_2
              · exact e_5_7_9 (x 1) q5_1 q7_1 q9_1
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_3_8 (x 0) q0_0 q3_0 q8_0
                · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
                · exact e_0_4_7 (x 2) q0_2 q4_2 q7_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_3_8 (x 0) q0_0 q3_0 q8_0
              · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
              · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
        · exact e_3_5_6 (x 1) q3_1 q5_1 q6_1
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_7_8 (x 0) q0_0 q7_0 q8_0
            · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_7_8 (x 0) q1_0 q7_0 q8_0
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_2_7_8 (x 0) q2_0 q7_0 q8_0
                · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
                · exact e_0_2_3 (x 2) q0_2 q2_2 q3_2
              · exact e_0_1_3 (x 2) q0_2 q1_2 q3_2
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_8_9 (x 0) q1_0 q8_0 q9_0
              · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
                  · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
                  · exact e_0_1_3 (x 2) q0_2 q1_2 q3_2
                · exact e_4_5_6 (x 1) q4_1 q5_1 q6_1
                · exact e_1_3_4 (x 2) q1_2 q3_2 q4_2
            · exact e_5_7_9 (x 1) q5_1 q7_1 q9_1
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_0_1_8 (x 0) q0_0 q1_0 q8_0
                · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
                · exact e_1_3_9 (x 2) q1_2 q3_2 q9_2
              · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
              · exact e_0_3_9 (x 2) q0_2 q3_2 q9_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_0_1_8 (x 0) q0_0 q1_0 q8_0
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_0_2_8 (x 0) q0_0 q2_0 q8_0
                · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
                · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
              · exact e_1_3_7 (x 2) q1_2 q3_2 q7_2
            · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
            · exact e_0_3_7 (x 2) q0_2 q3_2 q7_2
      · exact e_5_6_8 (x 1) q5_1 q6_1 q8_1
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_3_7 (x 0) q0_0 q3_0 q7_0
            · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_3_7 (x 0) q1_0 q3_0 q7_0
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
                · exact e_0_2_8 (x 2) q0_2 q2_2 q8_2
              · exact e_0_1_8 (x 2) q0_2 q1_2 q8_2
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_3_9 (x 0) q0_0 q3_0 q9_0
              · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_3_9 (x 0) q1_0 q3_0 q9_0
                · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
                · exact e_0_1_8 (x 2) q0_2 q1_2 q8_2
            · exact e_5_7_9 (x 1) q5_1 q7_1 q9_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_1_3_4 (x 0) q1_0 q3_0 q4_0
                · exact e_4_5_6 (x 1) q4_1 q5_1 q6_1
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_1_3 (x 0) q0_0 q1_0 q3_0
                  · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
                  · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
              · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
              · exact e_1_8_9 (x 2) q1_2 q8_2 q9_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_0_1_3 (x 0) q0_0 q1_0 q3_0
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_0_2_3 (x 0) q0_0 q2_0 q3_0
                · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
                · exact e_2_7_8 (x 2) q2_2 q7_2 q8_2
              · exact e_1_7_8 (x 2) q1_2 q7_2 q8_2
            · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
            · exact e_0_7_8 (x 2) q0_2 q7_2 q8_2
        · exact e_3_5_6 (x 1) q3_1 q5_1 q6_1
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
              · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
              · exact e_0_3_8 (x 2) q0_2 q3_2 q8_2
            · rcases h 7 with q7_0 | q7_1 | q7_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_4_7 (x 0) q0_0 q4_0 q7_0
                · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
                · exact e_0_3_8 (x 2) q0_2 q3_2 q8_2
              · exact e_5_7_9 (x 1) q5_1 q7_1 q9_1
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_2_4 (x 0) q0_0 q2_0 q4_0
                  · exact e_0_5_6 (x 1) q0_1 q5_1 q6_1
                  · exact e_0_3_7 (x 2) q0_2 q3_2 q7_2
                · exact e_2_5_9 (x 1) q2_1 q5_1 q9_1
                · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
            · exact e_3_8_9 (x 2) q3_2 q8_2 q9_2
          · exact e_4_5_6 (x 1) q4_1 q5_1 q6_1
          · exact e_3_4_8 (x 2) q3_2 q4_2 q8_2
    · rcases h 9 with q9_0 | q9_1 | q9_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 2 with q2_0 | q2_1 | q2_2
          · exact e_2_8_9 (x 0) q2_0 q8_0 q9_0
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_8_9 (x 0) q3_0 q8_0 q9_0
            · exact e_2_3_5 (x 1) q2_1 q3_1 q5_1
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
                · exact e_0_2_5 (x 1) q0_1 q2_1 q5_1
                · exact e_0_3_6 (x 2) q0_2 q3_2 q6_2
              · exact e_2_4_5 (x 1) q2_1 q4_1 q5_1
              · exact e_3_4_6 (x 2) q3_2 q4_2 q6_2
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · exact e_1_8_9 (x 0) q1_0 q8_0 q9_0
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
                · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
                · exact e_0_2_6 (x 2) q0_2 q2_2 q6_2
              · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
              · exact e_2_4_6 (x 2) q2_2 q4_2 q6_2
            · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_7_9 (x 0) q2_0 q7_0 q9_0
            · exact e_2_5_8 (x 1) q2_1 q5_1 q8_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_7_9 (x 0) q1_0 q7_0 q9_0
              · exact e_1_5_8 (x 1) q1_1 q5_1 q8_1
              · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
          · exact e_5_7_8 (x 1) q5_1 q7_1 q8_1
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_1_2_9 (x 0) q1_0 q2_0 q9_0
              · exact e_2_5_8 (x 1) q2_1 q5_1 q8_1
              · rcases h 3 with q3_0 | q3_1 | q3_2
                · exact e_1_3_9 (x 0) q1_0 q3_0 q9_0
                · exact e_3_5_8 (x 1) q3_1 q5_1 q8_1
                · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
            · exact e_1_5_8 (x 1) q1_1 q5_1 q8_1
            · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_4_9 (x 0) q1_0 q4_0 q9_0
              · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
              · exact e_1_6_8 (x 2) q1_2 q6_2 q8_2
            · exact e_0_6_8 (x 2) q0_2 q6_2 q8_2
          · rcases h 7 with q7_0 | q7_1 | q7_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_7_9 (x 0) q1_0 q7_0 q9_0
              · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
              · exact e_1_6_8 (x 2) q1_2 q6_2 q8_2
            · exact e_4_5_7 (x 1) q4_1 q5_1 q7_1
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_2_9 (x 0) q1_0 q2_0 q9_0
                · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
                · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
              · exact e_2_4_5 (x 1) q2_1 q4_1 q5_1
              · exact e_2_7_8 (x 2) q2_2 q7_2 q8_2
          · exact e_4_6_8 (x 2) q4_2 q6_2 q8_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
            · exact e_2_5_9 (x 1) q2_1 q5_1 q9_1
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_3_7 (x 0) q0_0 q3_0 q7_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_3_7 (x 0) q1_0 q3_0 q7_0
                · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
                · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
              · exact e_0_2_6 (x 2) q0_2 q2_2 q6_2
          · exact e_5_7_9 (x 1) q5_1 q7_1 q9_1
          · rcases h 4 with q4_0 | q4_1 | q4_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_3_4 (x 0) q1_0 q3_0 q4_0
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · exact e_0_2_3 (x 0) q0_0 q2_0 q3_0
                  · exact e_1_2_9 (x 1) q1_1 q2_1 q9_1
                  · rcases h 8 with q8_0 | q8_1 | q8_2
                    · exact e_0_3_8 (x 0) q0_0 q3_0 q8_0
                    · exact e_1_5_8 (x 1) q1_1 q5_1 q8_1
                    · exact e_2_7_8 (x 2) q2_2 q7_2 q8_2
                · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
                · exact e_0_6_7 (x 2) q0_2 q6_2 q7_2
              · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_0_1_3 (x 0) q0_0 q1_0 q3_0
                · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
                · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
              · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
              · exact e_0_6_7 (x 2) q0_2 q6_2 q7_2
            · exact e_4_6_7 (x 2) q4_2 q6_2 q7_2
        · exact e_3_5_9 (x 1) q3_1 q5_1 q9_1
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_0_2_4 (x 0) q0_0 q2_0 q4_0
              · exact e_2_5_9 (x 1) q2_1 q5_1 q9_1
              · rcases h 7 with q7_0 | q7_1 | q7_2
                · exact e_0_4_7 (x 0) q0_0 q4_0 q7_0
                · exact e_5_7_9 (x 1) q5_1 q7_1 q9_1
                · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_1_2_4 (x 0) q1_0 q2_0 q4_0
                · exact e_0_2_5 (x 1) q0_1 q2_1 q5_1
                · rcases h 7 with q7_0 | q7_1 | q7_2
                  · exact e_1_4_7 (x 0) q1_0 q4_0 q7_0
                  · exact e_0_5_7 (x 1) q0_1 q5_1 q7_1
                  · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
              · exact e_0_1_5 (x 1) q0_1 q1_1 q5_1
              · exact e_1_3_6 (x 2) q1_2 q3_2 q6_2
            · exact e_0_3_6 (x 2) q0_2 q3_2 q6_2
          · rcases h 10 with q10_0 | q10_1 | q10_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · exact e_0_2_10 (x 0) q0_0 q2_0 q10_0
                  · exact e_2_4_5 (x 1) q2_1 q4_1 q5_1
                  · rcases h 7 with q7_0 | q7_1 | q7_2
                    · exact e_0_7_10 (x 0) q0_0 q7_0 q10_0
                    · exact e_4_5_7 (x 1) q4_1 q5_1 q7_1
                    · exact e_2_3_7 (x 2) q2_2 q3_2 q7_2
                · exact e_1_4_5 (x 1) q1_1 q4_1 q5_1
                · exact e_1_3_6 (x 2) q1_2 q3_2 q6_2
              · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
              · exact e_0_3_6 (x 2) q0_2 q3_2 q6_2
            · exact e_4_9_10 (x 1) q4_1 q9_1 q10_1
            · exact e_3_6_10 (x 2) q3_2 q6_2 q10_2
          · exact e_3_4_6 (x 2) q3_2 q4_2 q6_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_7_8 (x 0) q2_0 q7_0 q8_0
            · rcases h 3 with q3_0 | q3_1 | q3_2
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_3_4_8 (x 0) q3_0 q4_0 q8_0
                · exact e_2_4_5 (x 1) q2_1 q4_1 q5_1
                · exact e_4_6_9 (x 2) q4_2 q6_2 q9_2
              · exact e_2_3_5 (x 1) q2_1 q3_1 q5_1
              · exact e_3_6_9 (x 2) q3_2 q6_2 q9_2
            · exact e_2_6_9 (x 2) q2_2 q6_2 q9_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_3_4_8 (x 0) q3_0 q4_0 q8_0
              · exact e_4_5_7 (x 1) q4_1 q5_1 q7_1
              · exact e_4_6_9 (x 2) q4_2 q6_2 q9_2
            · exact e_3_5_7 (x 1) q3_1 q5_1 q7_1
            · exact e_3_6_9 (x 2) q3_2 q6_2 q9_2
          · exact e_6_7_9 (x 2) q6_2 q7_2 q9_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
              · exact e_2_5_8 (x 1) q2_1 q5_1 q8_1
              · exact e_2_6_9 (x 2) q2_2 q6_2 q9_2
            · exact e_3_5_8 (x 1) q3_1 q5_1 q8_1
            · exact e_3_6_9 (x 2) q3_2 q6_2 q9_2
          · exact e_5_7_8 (x 1) q5_1 q7_1 q8_1
          · exact e_6_7_9 (x 2) q6_2 q7_2 q9_2
        · exact e_6_8_9 (x 2) q6_2 q8_2 q9_2
  · rcases h 6 with q6_0 | q6_1 | q6_2
    · rcases h 9 with q9_0 | q9_1 | q9_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · exact e_6_8_9 (x 0) q6_0 q8_0 q9_0
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_6_7_9 (x 0) q6_0 q7_0 q9_0
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_6_9 (x 0) q2_0 q6_0 q9_0
            · exact e_2_7_8 (x 1) q2_1 q7_1 q8_1
            · rcases h 3 with q3_0 | q3_1 | q3_2
              · exact e_3_6_9 (x 0) q3_0 q6_0 q9_0
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_4_6_9 (x 0) q4_0 q6_0 q9_0
                · exact e_3_4_8 (x 1) q3_1 q4_1 q8_1
                · exact e_2_4_5 (x 2) q2_2 q4_2 q5_2
              · exact e_2_3_5 (x 2) q2_2 q3_2 q5_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_6_9 (x 0) q3_0 q6_0 q9_0
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_4_6_9 (x 0) q4_0 q6_0 q9_0
              · exact e_3_4_8 (x 1) q3_1 q4_1 q8_1
              · exact e_4_5_7 (x 2) q4_2 q5_2 q7_2
            · exact e_3_5_7 (x 2) q3_2 q5_2 q7_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · exact e_6_7_9 (x 0) q6_0 q7_0 q9_0
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_6_9 (x 0) q3_0 q6_0 q9_0
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_6_9 (x 0) q2_0 q6_0 q9_0
              · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
              · exact e_2_5_8 (x 2) q2_2 q5_2 q8_2
            · exact e_3_5_8 (x 2) q3_2 q5_2 q8_2
          · exact e_5_7_8 (x 2) q5_2 q7_2 q8_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · exact e_4_6_8 (x 0) q4_0 q6_0 q8_0
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_6_8 (x 0) q0_0 q6_0 q8_0
            · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_6_8 (x 0) q1_0 q6_0 q8_0
              · exact e_1_4_9 (x 1) q1_1 q4_1 q9_1
              · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
          · rcases h 7 with q7_0 | q7_1 | q7_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_7_8 (x 0) q2_0 q7_0 q8_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
                · exact e_1_2_9 (x 1) q1_1 q2_1 q9_1
                · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
              · exact e_2_4_5 (x 2) q2_2 q4_2 q5_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_6_8 (x 0) q1_0 q6_0 q8_0
              · exact e_1_7_9 (x 1) q1_1 q7_1 q9_1
              · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
            · exact e_4_5_7 (x 2) q4_2 q5_2 q7_2
        · rcases h 2 with q2_0 | q2_1 | q2_2
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
            · exact e_1_8_9 (x 1) q1_1 q8_1 q9_1
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_2_4_6 (x 0) q2_0 q4_0 q6_0
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_2_6 (x 0) q0_0 q2_0 q6_0
                · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
                · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
              · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
          · exact e_2_8_9 (x 1) q2_1 q8_1 q9_1
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_3_4_6 (x 0) q3_0 q4_0 q6_0
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_3_6 (x 0) q0_0 q3_0 q6_0
                · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
                · exact e_0_2_5 (x 2) q0_2 q2_2 q5_2
              · exact e_2_4_5 (x 2) q2_2 q4_2 q5_2
            · exact e_3_8_9 (x 1) q3_1 q8_1 q9_1
            · exact e_2_3_5 (x 2) q2_2 q3_2 q5_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · rcases h 3 with q3_0 | q3_1 | q3_2
                · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                · exact e_1_3_9 (x 1) q1_1 q3_1 q9_1
                · exact e_3_5_8 (x 2) q3_2 q5_2 q8_2
              · exact e_1_2_9 (x 1) q1_1 q2_1 q9_1
              · exact e_2_5_8 (x 2) q2_2 q5_2 q8_2
            · exact e_1_5_8 (x 2) q1_2 q5_2 q8_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
              · exact e_1_7_9 (x 1) q1_1 q7_1 q9_1
              · exact e_1_5_8 (x 2) q1_2 q5_2 q8_2
            · exact e_2_7_9 (x 1) q2_1 q7_1 q9_1
            · exact e_2_5_8 (x 2) q2_2 q5_2 q8_2
          · exact e_5_7_8 (x 2) q5_2 q7_2 q8_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · exact e_3_4_6 (x 0) q3_0 q4_0 q6_0
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_3_6 (x 0) q0_0 q3_0 q6_0
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · rcases h 7 with q7_0 | q7_1 | q7_2
                · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                · exact e_0_4_7 (x 1) q0_1 q4_1 q7_1
                · exact e_5_7_9 (x 2) q5_2 q7_2 q9_2
              · exact e_0_2_4 (x 1) q0_1 q2_1 q4_1
              · exact e_2_5_9 (x 2) q2_2 q5_2 q9_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_3_6 (x 0) q1_0 q3_0 q6_0
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · rcases h 7 with q7_0 | q7_1 | q7_2
                  · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                  · exact e_1_4_7 (x 1) q1_1 q4_1 q7_1
                  · exact e_0_5_7 (x 2) q0_2 q5_2 q7_2
                · exact e_1_2_4 (x 1) q1_1 q2_1 q4_1
                · exact e_0_2_5 (x 2) q0_2 q2_2 q5_2
              · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
          · rcases h 10 with q10_0 | q10_1 | q10_2
            · exact e_3_6_10 (x 0) q3_0 q6_0 q10_0
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_3_6 (x 0) q0_0 q3_0 q6_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_3_6 (x 0) q1_0 q3_0 q6_0
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · rcases h 7 with q7_0 | q7_1 | q7_2
                    · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                    · exact e_0_7_10 (x 1) q0_1 q7_1 q10_1
                    · exact e_4_5_7 (x 2) q4_2 q5_2 q7_2
                  · exact e_0_2_10 (x 1) q0_1 q2_1 q10_1
                  · exact e_2_4_5 (x 2) q2_2 q4_2 q5_2
                · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
              · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
            · exact e_4_9_10 (x 2) q4_2 q9_2 q10_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 4 with q4_0 | q4_1 | q4_2
            · exact e_4_6_7 (x 0) q4_0 q6_0 q7_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
              · exact e_1_3_4 (x 1) q1_1 q3_1 q4_1
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_6_7 (x 0) q0_0 q6_0 q7_0
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · rcases h 8 with q8_0 | q8_1 | q8_2
                    · exact e_2_7_8 (x 0) q2_0 q7_0 q8_0
                    · exact e_0_3_8 (x 1) q0_1 q3_1 q8_1
                    · exact e_1_5_8 (x 2) q1_2 q5_2 q8_2
                  · exact e_0_2_3 (x 1) q0_1 q2_1 q3_1
                  · exact e_1_2_9 (x 2) q1_2 q2_2 q9_2
                · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_6_7 (x 0) q0_0 q6_0 q7_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_6_7 (x 0) q1_0 q6_0 q7_0
                · exact e_0_1_3 (x 1) q0_1 q1_1 q3_1
                · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
              · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_2_6 (x 0) q0_0 q2_0 q6_0
              · exact e_0_3_7 (x 1) q0_1 q3_1 q7_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_2_6 (x 0) q1_0 q2_0 q6_0
                · exact e_1_3_7 (x 1) q1_1 q3_1 q7_1
                · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
            · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
            · exact e_2_5_9 (x 2) q2_2 q5_2 q9_2
          · exact e_5_7_9 (x 2) q5_2 q7_2 q9_2
        · exact e_3_5_9 (x 2) q3_2 q5_2 q9_2
    · rcases h 9 with q9_0 | q9_1 | q9_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 2 with q2_0 | q2_1 | q2_2
          · exact e_2_8_9 (x 0) q2_0 q8_0 q9_0
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · exact e_1_8_9 (x 0) q1_0 q8_0 q9_0
            · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
                · exact e_0_2_6 (x 1) q0_1 q2_1 q6_1
                · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
              · exact e_2_4_6 (x 1) q2_1 q4_1 q6_1
              · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · exact e_3_8_9 (x 0) q3_0 q8_0 q9_0
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
                · exact e_0_3_6 (x 1) q0_1 q3_1 q6_1
                · exact e_0_2_5 (x 2) q0_2 q2_2 q5_2
              · exact e_3_4_6 (x 1) q3_1 q4_1 q6_1
              · exact e_2_4_5 (x 2) q2_2 q4_2 q5_2
            · exact e_2_3_5 (x 2) q2_2 q3_2 q5_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
            · exact e_0_6_8 (x 1) q0_1 q6_1 q8_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_4_9 (x 0) q1_0 q4_0 q9_0
              · exact e_1_6_8 (x 1) q1_1 q6_1 q8_1
              · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
          · exact e_4_6_8 (x 1) q4_1 q6_1 q8_1
          · rcases h 7 with q7_0 | q7_1 | q7_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_7_9 (x 0) q1_0 q7_0 q9_0
              · exact e_1_6_8 (x 1) q1_1 q6_1 q8_1
              · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_2_9 (x 0) q1_0 q2_0 q9_0
                · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
                · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
              · exact e_2_7_8 (x 1) q2_1 q7_1 q8_1
              · exact e_2_4_5 (x 2) q2_2 q4_2 q5_2
            · exact e_4_5_7 (x 2) q4_2 q5_2 q7_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_7_9 (x 0) q2_0 q7_0 q9_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_7_9 (x 0) q1_0 q7_0 q9_0
              · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
              · exact e_1_5_8 (x 2) q1_2 q5_2 q8_2
            · exact e_2_5_8 (x 2) q2_2 q5_2 q8_2
          · rcases h 1 with q1_0 | q1_1 | q1_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_1_2_9 (x 0) q1_0 q2_0 q9_0
              · rcases h 3 with q3_0 | q3_1 | q3_2
                · exact e_1_3_9 (x 0) q1_0 q3_0 q9_0
                · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                · exact e_3_5_8 (x 2) q3_2 q5_2 q8_2
              · exact e_2_5_8 (x 2) q2_2 q5_2 q8_2
            · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
            · exact e_1_5_8 (x 2) q1_2 q5_2 q8_2
          · exact e_5_7_8 (x 2) q5_2 q7_2 q8_2
      · rcases h 8 with q8_0 | q8_1 | q8_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_7_8 (x 0) q2_0 q7_0 q8_0
            · exact e_2_6_9 (x 1) q2_1 q6_1 q9_1
            · rcases h 3 with q3_0 | q3_1 | q3_2
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_3_4_8 (x 0) q3_0 q4_0 q8_0
                · exact e_4_6_9 (x 1) q4_1 q6_1 q9_1
                · exact e_2_4_5 (x 2) q2_2 q4_2 q5_2
              · exact e_3_6_9 (x 1) q3_1 q6_1 q9_1
              · exact e_2_3_5 (x 2) q2_2 q3_2 q5_2
          · exact e_6_7_9 (x 1) q6_1 q7_1 q9_1
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · rcases h 4 with q4_0 | q4_1 | q4_2
              · exact e_3_4_8 (x 0) q3_0 q4_0 q8_0
              · exact e_4_6_9 (x 1) q4_1 q6_1 q9_1
              · exact e_4_5_7 (x 2) q4_2 q5_2 q7_2
            · exact e_3_6_9 (x 1) q3_1 q6_1 q9_1
            · exact e_3_5_7 (x 2) q3_2 q5_2 q7_2
        · exact e_6_8_9 (x 1) q6_1 q8_1 q9_1
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 3 with q3_0 | q3_1 | q3_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
              · exact e_2_6_9 (x 1) q2_1 q6_1 q9_1
              · exact e_2_5_8 (x 2) q2_2 q5_2 q8_2
            · exact e_3_6_9 (x 1) q3_1 q6_1 q9_1
            · exact e_3_5_8 (x 2) q3_2 q5_2 q8_2
          · exact e_6_7_9 (x 1) q6_1 q7_1 q9_1
          · exact e_5_7_8 (x 2) q5_2 q7_2 q8_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 2 with q2_0 | q2_1 | q2_2
            · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_3_7 (x 0) q0_0 q3_0 q7_0
              · exact e_0_2_6 (x 1) q0_1 q2_1 q6_1
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_3_7 (x 0) q1_0 q3_0 q7_0
                · exact e_1_2_6 (x 1) q1_1 q2_1 q6_1
                · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
            · exact e_2_5_9 (x 2) q2_2 q5_2 q9_2
          · rcases h 4 with q4_0 | q4_1 | q4_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_3_4 (x 0) q1_0 q3_0 q4_0
              · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · exact e_0_2_3 (x 0) q0_0 q2_0 q3_0
                  · rcases h 8 with q8_0 | q8_1 | q8_2
                    · exact e_0_3_8 (x 0) q0_0 q3_0 q8_0
                    · exact e_2_7_8 (x 1) q2_1 q7_1 q8_1
                    · exact e_1_5_8 (x 2) q1_2 q5_2 q8_2
                  · exact e_1_2_9 (x 2) q1_2 q2_2 q9_2
                · exact e_0_6_7 (x 1) q0_1 q6_1 q7_1
                · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
            · exact e_4_6_7 (x 1) q4_1 q6_1 q7_1
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_0_1_3 (x 0) q0_0 q1_0 q3_0
                · exact e_1_6_7 (x 1) q1_1 q6_1 q7_1
                · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
              · exact e_0_6_7 (x 1) q0_1 q6_1 q7_1
              · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
          · exact e_5_7_9 (x 2) q5_2 q7_2 q9_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 2 with q2_0 | q2_1 | q2_2
              · exact e_0_2_4 (x 0) q0_0 q2_0 q4_0
              · rcases h 7 with q7_0 | q7_1 | q7_2
                · exact e_0_4_7 (x 0) q0_0 q4_0 q7_0
                · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                · exact e_5_7_9 (x 2) q5_2 q7_2 q9_2
              · exact e_2_5_9 (x 2) q2_2 q5_2 q9_2
            · exact e_0_3_6 (x 1) q0_1 q3_1 q6_1
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_1_2_4 (x 0) q1_0 q2_0 q4_0
                · rcases h 7 with q7_0 | q7_1 | q7_2
                  · exact e_1_4_7 (x 0) q1_0 q4_0 q7_0
                  · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                  · exact e_0_5_7 (x 2) q0_2 q5_2 q7_2
                · exact e_0_2_5 (x 2) q0_2 q2_2 q5_2
              · exact e_1_3_6 (x 1) q1_1 q3_1 q6_1
              · exact e_0_1_5 (x 2) q0_2 q1_2 q5_2
          · exact e_3_4_6 (x 1) q3_1 q4_1 q6_1
          · rcases h 10 with q10_0 | q10_1 | q10_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · rcases h 2 with q2_0 | q2_1 | q2_2
                  · exact e_0_2_10 (x 0) q0_0 q2_0 q10_0
                  · rcases h 7 with q7_0 | q7_1 | q7_2
                    · exact e_0_7_10 (x 0) q0_0 q7_0 q10_0
                    · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                    · exact e_4_5_7 (x 2) q4_2 q5_2 q7_2
                  · exact e_2_4_5 (x 2) q2_2 q4_2 q5_2
                · exact e_1_3_6 (x 1) q1_1 q3_1 q6_1
                · exact e_1_4_5 (x 2) q1_2 q4_2 q5_2
              · exact e_0_3_6 (x 1) q0_1 q3_1 q6_1
              · exact e_0_4_9 (x 2) q0_2 q4_2 q9_2
            · exact e_3_6_10 (x 1) q3_1 q6_1 q10_1
            · exact e_4_9_10 (x 2) q4_2 q9_2 q10_2
        · exact e_3_5_9 (x 2) q3_2 q5_2 q9_2
    · rcases h 8 with q8_0 | q8_1 | q8_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · exact e_3_4_8 (x 0) q3_0 q4_0 q8_0
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · exact e_3_8_9 (x 0) q3_0 q8_0 q9_0
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_3_8 (x 0) q0_0 q3_0 q8_0
              · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
              · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
            · rcases h 7 with q7_0 | q7_1 | q7_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_3_7 (x 0) q0_0 q3_0 q7_0
                  · exact e_0_2_4 (x 1) q0_1 q2_1 q4_1
                  · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
                · exact e_2_5_9 (x 2) q2_2 q5_2 q9_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_3_8 (x 0) q0_0 q3_0 q8_0
                · exact e_0_4_7 (x 1) q0_1 q4_1 q7_1
                · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
              · exact e_5_7_9 (x 2) q5_2 q7_2 q9_2
          · exact e_4_5_6 (x 2) q4_2 q5_2 q6_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_7_8 (x 0) q0_0 q7_0 q8_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_7_8 (x 0) q1_0 q7_0 q8_0
              · exact e_0_1_3 (x 1) q0_1 q1_1 q3_1
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_2_7_8 (x 0) q2_0 q7_0 q8_0
                · exact e_0_2_3 (x 1) q0_1 q2_1 q3_1
                · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
            · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_0_1_8 (x 0) q0_0 q1_0 q8_0
              · exact e_1_3_7 (x 1) q1_1 q3_1 q7_1
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_0_2_8 (x 0) q0_0 q2_0 q8_0
                · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
            · exact e_0_3_7 (x 1) q0_1 q3_1 q7_1
            · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_8_9 (x 0) q1_0 q8_0 q9_0
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
                  · exact e_0_1_3 (x 1) q0_1 q1_1 q3_1
                  · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
                · exact e_1_3_4 (x 1) q1_1 q3_1 q4_1
                · exact e_4_5_6 (x 2) q4_2 q5_2 q6_2
              · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_0_1_8 (x 0) q0_0 q1_0 q8_0
                · exact e_1_3_9 (x 1) q1_1 q3_1 q9_1
                · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
              · exact e_0_3_9 (x 1) q0_1 q3_1 q9_1
              · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
            · exact e_5_7_9 (x 2) q5_2 q7_2 q9_2
        · exact e_3_5_6 (x 2) q3_2 q5_2 q6_2
      · rcases h 3 with q3_0 | q3_1 | q3_2
        · rcases h 7 with q7_0 | q7_1 | q7_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · exact e_0_3_7 (x 0) q0_0 q3_0 q7_0
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_1_3_7 (x 0) q1_0 q3_0 q7_0
              · exact e_0_1_8 (x 1) q0_1 q1_1 q8_1
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_2_3_7 (x 0) q2_0 q3_0 q7_0
                · exact e_0_2_8 (x 1) q0_1 q2_1 q8_1
                · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
            · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
          · rcases h 0 with q0_0 | q0_1 | q0_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · exact e_0_1_3 (x 0) q0_0 q1_0 q3_0
              · exact e_1_7_8 (x 1) q1_1 q7_1 q8_1
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · exact e_0_2_3 (x 0) q0_0 q2_0 q3_0
                · exact e_2_7_8 (x 1) q2_1 q7_1 q8_1
                · exact e_1_2_6 (x 2) q1_2 q2_2 q6_2
            · exact e_0_7_8 (x 1) q0_1 q7_1 q8_1
            · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_3_9 (x 0) q0_0 q3_0 q9_0
              · rcases h 1 with q1_0 | q1_1 | q1_2
                · exact e_1_3_9 (x 0) q1_0 q3_0 q9_0
                · exact e_0_1_8 (x 1) q0_1 q1_1 q8_1
                · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
              · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
            · rcases h 1 with q1_0 | q1_1 | q1_2
              · rcases h 4 with q4_0 | q4_1 | q4_2
                · exact e_1_3_4 (x 0) q1_0 q3_0 q4_0
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_1_3 (x 0) q0_0 q1_0 q3_0
                  · exact e_0_4_9 (x 1) q0_1 q4_1 q9_1
                  · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
                · exact e_4_5_6 (x 2) q4_2 q5_2 q6_2
              · exact e_1_8_9 (x 1) q1_1 q8_1 q9_1
              · exact e_1_6_7 (x 2) q1_2 q6_2 q7_2
            · exact e_5_7_9 (x 2) q5_2 q7_2 q9_2
        · rcases h 4 with q4_0 | q4_1 | q4_2
          · rcases h 9 with q9_0 | q9_1 | q9_2
            · rcases h 0 with q0_0 | q0_1 | q0_2
              · exact e_0_4_9 (x 0) q0_0 q4_0 q9_0
              · exact e_0_3_8 (x 1) q0_1 q3_1 q8_1
              · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
            · exact e_3_8_9 (x 1) q3_1 q8_1 q9_1
            · rcases h 7 with q7_0 | q7_1 | q7_2
              · rcases h 0 with q0_0 | q0_1 | q0_2
                · exact e_0_4_7 (x 0) q0_0 q4_0 q7_0
                · exact e_0_3_8 (x 1) q0_1 q3_1 q8_1
                · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
              · rcases h 2 with q2_0 | q2_1 | q2_2
                · rcases h 0 with q0_0 | q0_1 | q0_2
                  · exact e_0_2_4 (x 0) q0_0 q2_0 q4_0
                  · exact e_0_3_7 (x 1) q0_1 q3_1 q7_1
                  · exact e_0_5_6 (x 2) q0_2 q5_2 q6_2
                · exact e_2_3_7 (x 1) q2_1 q3_1 q7_1
                · exact e_2_5_9 (x 2) q2_2 q5_2 q9_2
              · exact e_5_7_9 (x 2) q5_2 q7_2 q9_2
          · exact e_3_4_8 (x 1) q3_1 q4_1 q8_1
          · exact e_4_5_6 (x 2) q4_2 q5_2 q6_2
        · exact e_3_5_6 (x 2) q3_2 q5_2 q6_2
      · exact e_5_6_8 (x 2) q5_2 q6_2 q8_2

lemma P_nonempty (i : Fin 11) : (P i).Nonempty := by
  fin_cases i
  · exact ⟨_, w_0_0⟩
  · exact ⟨_, w_0_1⟩
  · exact ⟨_, w_0_2⟩
  · exact ⟨_, w_3_3⟩
  · exact ⟨_, w_1_4⟩
  · exact ⟨_, w_3_5⟩
  · exact ⟨_, w_1_6⟩
  · exact ⟨_, w_0_7⟩
  · exact ⟨_, w_4_8⟩
  · exact ⟨_, w_2_9⟩
  · exact ⟨_, w_1_10⟩

end Boundless.Problems.Curated.HadwigerDebrunnerFourThree.Refute

open Boundless.Problems.Curated.HadwigerDebrunnerFourThree.Refute in
theorem BR.solution : ¬ Boundless.Problems.Curated.HadwigerDebrunnerFourThree.Goal := fun hG =>
  P_not_pierced (hG 11 P P_convex P_nonempty P_fourThree)

