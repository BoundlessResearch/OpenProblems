import Boundless.Problems.Curated.RamseyFourColorTriangle
import Mathlib.Data.Fin.Basic

namespace MATH_CO_RAM_0021_Lower

open Boundless.Problems.Curated.RamseyFourColorTriangle

private def c16 : Nat → Fin 3
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 1
  | 8 => 0
  | 9 => 2
  | 10 => 0
  | 11 => 1
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 0
  | _ => 0

private lemma c16_no_mono_tri :
    ∀ x y z : Fin 16, x ≠ y → y ≠ z → x ≠ z →
      ¬ (c16 (x.val ^^^ y.val) = c16 (y.val ^^^ z.val) ∧
         c16 (y.val ^^^ z.val) = c16 (x.val ^^^ z.val)) := by
  decide

private def fin3To4 : Nat → Fin 4
  | 0 => 0
  | 1 => 1
  | _ => 2

private def blockColor (ru rv : Fin 4) (eqx : Bool) (g : Fin 3) : Fin 4 :=
  if ru.val = 3 then 3
  else if rv.val = 3 then fin3To4 ru.val
  else if ru = rv then
    if g = 2 then 3 else fin3To4 ((ru.val + g.val + 1) % 3)
  else
    let r := if rv.val = (ru.val + 1) % 3 then ru.val else rv.val
    if eqx then fin3To4 ((r + 2) % 3)
    else if g = 2 then 3
    else if g = 0 then fin3To4 ((r + 1) % 3)
    else fin3To4 r

private def validBlockTriple
    (r1 r2 r3 : Fin 4) (e12 e23 e13 : Bool) (g12 g23 g13 : Fin 3) : Bool :=
  decide (r1.val ≤ r2.val) &&
  decide (r2.val ≤ r3.val) &&
  !(decide (r1.val = 3)) &&
  (!decide (r1 = r2) || !e12) &&
  (!decide (r2 = r3) || !e23) &&
  (!decide (r1 = r3) || !e13) &&
  (!(e12 && e23) || e13) &&
  (!(e12 && e13) || e23) &&
  (!(e23 && e13) || e12) &&
  (!(!e12 && !e23 && !e13) || !(decide (g12 = g23) && decide (g23 = g13))) &&
  (!e12 || decide (g23 = g13)) &&
  (!e23 || decide (g12 = g13)) &&
  (!e13 || decide (g12 = g23))

private lemma blockColor_no_tri (r1 r2 r3 : Fin 4) (e12 e23 e13 : Bool) (g12 g23 g13 : Fin 3) :
    validBlockTriple r1 r2 r3 e12 e23 e13 g12 g23 g13 = true →
      ¬ (blockColor r1 r2 e12 g12 = blockColor r2 r3 e23 g23 ∧
         blockColor r2 r3 e23 g23 = blockColor r1 r3 e13 g13) := by
  cases e12 <;> cases e23 <;> cases e13 <;> revert r1 r2 r3 g12 g23 g13 <;> decide

private def blk (i : Fin 50) : Fin 4 :=
  ⟨i.val / 16, by omega⟩

private def loc (i : Fin 50) : Fin 16 :=
  ⟨i.val % 16, Nat.mod_lt _ (by omega)⟩

private def color50Ord (i j : Fin 50) : Fin 4 :=
  blockColor (blk i) (blk j) (decide (loc i = loc j)) (c16 ((loc i).val ^^^ (loc j).val))

private def color50 (i j : Fin 50) : Fin 4 :=
  if i.val ≤ j.val then color50Ord i j else color50Ord j i

private lemma color50_symm (i j : Fin 50) : color50 i j = color50 j i := by
  unfold color50
  by_cases h : i.val ≤ j.val
  · by_cases h2 : j.val ≤ i.val
    · have hij : i = j := Fin.ext (Nat.le_antisymm h h2)
      subst hij
      simp
    · simp [h, h2]
  · have h2 : j.val ≤ i.val := by omega
    simp [h, h2]

private lemma color50_lt {i j : Fin 50} (h : i.val < j.val) :
    color50 i j = color50Ord i j := by
  simp [color50, Nat.le_of_lt h]

private lemma loc_ne_of_blk_eq {i j : Fin 50} (hlt : i.val < j.val) (hblk : blk i = blk j) :
    loc i ≠ loc j := by
  intro hloc
  have h1 : i.val / 16 = j.val / 16 := congrArg Fin.val hblk
  have h2 : i.val % 16 = j.val % 16 := congrArg Fin.val hloc
  omega

private lemma color50Ord_no_tri_lt (i j k : Fin 50) (hij : i.val < j.val) (hjk : j.val < k.val) :
    ¬ (color50Ord i j = color50Ord j k ∧ color50Ord j k = color50Ord i k) := by
  have hik : i.val < k.val := Nat.lt_trans hij hjk
  apply blockColor_no_tri (blk i) (blk j) (blk k)
    (decide (loc i = loc j)) (decide (loc j = loc k)) (decide (loc i = loc k))
    (c16 ((loc i).val ^^^ (loc j).val))
    (c16 ((loc j).val ^^^ (loc k).val))
    (c16 ((loc i).val ^^^ (loc k).val))
  have hr12 : (blk i).val ≤ (blk j).val := Nat.div_le_div_right (Nat.le_of_lt hij)
  have hr23 : (blk j).val ≤ (blk k).val := Nat.div_le_div_right (Nat.le_of_lt hjk)
  have hr1ne3 : (blk i).val ≠ 3 := by simp [blk]; omega
  unfold validBlockTriple
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.not_eq_false']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr12, hr23⟩, hr1ne3⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases h : blk i = blk j
    · exact Or.inr (loc_ne_of_blk_eq hij h)
    · exact Or.inl h
  · by_cases h : blk j = blk k
    · exact Or.inr (loc_ne_of_blk_eq hjk h)
    · exact Or.inl h
  · by_cases h : blk i = blk k
    · exact Or.inr (loc_ne_of_blk_eq hik h)
    · exact Or.inl h
  · by_cases h1 : loc i = loc j
    · by_cases h2 : loc j = loc k
      · exact Or.inr (h1.trans h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  · by_cases h1 : loc i = loc j
    · by_cases h2 : loc i = loc k
      · exact Or.inr (h1.symm.trans h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  · by_cases h1 : loc j = loc k
    · by_cases h2 : loc i = loc k
      · exact Or.inr (h2.trans h1.symm)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  · by_cases h1 : loc i = loc j
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : loc j = loc k
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : loc i = loc k
        · exact Or.inl (Or.inr h3)
        · right
          have hnt := c16_no_mono_tri (loc i) (loc j) (loc k) h1 h2 h3
          by_cases hg : c16 ((loc i).val ^^^ (loc j).val) = c16 ((loc j).val ^^^ (loc k).val)
          · exact Or.inr (fun hg2 => hnt ⟨hg, hg2⟩)
          · exact Or.inl hg
  · by_cases h1 : loc i = loc j
    · exact Or.inr (by rw [h1])
    · exact Or.inl h1
  · by_cases h1 : loc j = loc k
    · exact Or.inr (by rw [h1])
    · exact Or.inl h1
  · by_cases h1 : loc i = loc k
    · exact Or.inr (by rw [h1, Nat.xor_comm])
    · exact Or.inl h1

private lemma color50_no_tri (i j k : Fin 50) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ (color50 i j = color50 j k ∧ color50 j k = color50 i k) := by
  have hne1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hne2 : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hne3 : i.val ≠ k.val := fun h => hik (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne1 with h1 | h1 <;>
  rcases Nat.lt_or_gt_of_ne hne2 with h2 | h2 <;>
  rcases Nat.lt_or_gt_of_ne hne3 with h3 | h3
  · rw [color50_lt h1, color50_lt h2, color50_lt h3]
    exact color50Ord_no_tri_lt i j k h1 h2
  · omega
  · rw [color50_lt h1, color50_symm j k, color50_lt h2, color50_lt h3]
    intro ⟨a, b⟩
    exact color50Ord_no_tri_lt i k j h3 h2 ⟨b.symm, a.symm⟩
  · rw [color50_lt h1, color50_symm j k, color50_lt h2, color50_symm i k, color50_lt h3]
    intro ⟨a, b⟩
    exact color50Ord_no_tri_lt k i j h3 h1 ⟨b.symm.trans a.symm, a⟩
  · rw [color50_symm i j, color50_lt h1, color50_lt h2, color50_lt h3]
    intro ⟨a, b⟩
    exact color50Ord_no_tri_lt j i k h1 h3 ⟨a.trans b, b.symm⟩
  · rw [color50_symm i j, color50_lt h1, color50_lt h2, color50_symm i k, color50_lt h3]
    intro ⟨a, b⟩
    exact color50Ord_no_tri_lt j k i h2 h3 ⟨b, b.symm.trans a.symm⟩
  · omega
  · rw [color50_symm i j, color50_lt h1, color50_symm j k, color50_lt h2, color50_symm i k, color50_lt h3]
    intro ⟨a, b⟩
    exact color50Ord_no_tri_lt k j i h2 h1 ⟨a.symm, a.trans b⟩

end MATH_CO_RAM_0021_Lower

/-- Chung (1973) four-coloring of K_50 with no monochromatic triangle: R(3,3,3,3) >= 51. -/
theorem BR.solution : Boundless.Problems.Curated.RamseyFourColorTriangle.Lower :=
  ⟨MATH_CO_RAM_0021_Lower.color50,
   MATH_CO_RAM_0021_Lower.color50_symm,
   MATH_CO_RAM_0021_Lower.color50_no_tri⟩
