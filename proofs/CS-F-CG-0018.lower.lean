import Boundless.Problems.Zip.UpwardPlanarPageNumber
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Boundless.Problems.Zip.UpwardPlanarPageNumber

private inductive NVert (N : ℕ) : Type
  | grid (l r : Fin N) : NVert N
  | nL (l r : Fin (N - 1)) : NVert N
  | nR (l r : Fin (N - 1)) : NVert N
  deriving DecidableEq

private def nVertEquiv (N : ℕ) :
    NVert N ≃ (Fin N × Fin N) ⊕ ((Fin (N - 1) × Fin (N - 1)) ⊕ (Fin (N - 1) × Fin (N - 1))) where
  toFun
    | .grid l r => Sum.inl (l, r)
    | .nL l r => Sum.inr (Sum.inl (l, r))
    | .nR l r => Sum.inr (Sum.inr (l, r))
  invFun
    | Sum.inl (l, r) => .grid l r
    | Sum.inr (Sum.inl (l, r)) => .nL l r
    | Sum.inr (Sum.inr (l, r)) => .nR l r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨l, r⟩ | (⟨l, r⟩ | ⟨l, r⟩) <;> rfl

private instance instFintypeNVert (N : ℕ) : Fintype (NVert N) :=
  Fintype.ofEquiv _ (nVertEquiv N).symm

private def ngEdgeB {N : ℕ} : NVert N → NVert N → Bool
  | .grid l₁ r₁, .grid l₂ r₂ =>
      (decide (l₂.val = l₁.val + 1) && decide (r₂.val = r₁.val)) ||
      (decide (l₂.val = l₁.val) && decide (r₂.val = r₁.val + 1)) ||
      (decide (l₂.val = l₁.val + 1) && decide (r₂.val = r₁.val + 1))
  | .grid l₁ r₁, .nL l₂ r₂ =>
      if (l₂.val + r₂.val) % 2 = 0 then
        decide (l₁.val = l₂.val) && decide (r₁.val = r₂.val)
      else
        (decide (l₁.val = l₂.val) && decide (r₁.val = r₂.val)) ||
        (decide (l₁.val = l₂.val + 1) && decide (r₁.val = r₂.val))
  | .nL l₁ r₁, .grid l₂ r₂ =>
      if (l₁.val + r₁.val) % 2 = 0 then
        (decide (l₂.val = l₁.val + 1) && decide (r₂.val = r₁.val)) ||
        (decide (l₂.val = l₁.val + 1) && decide (r₂.val = r₁.val + 1))
      else
        decide (l₂.val = l₁.val + 1) && decide (r₂.val = r₁.val + 1)
  | .grid l₁ r₁, .nR l₂ r₂ =>
      if (l₂.val + r₂.val) % 2 = 0 then
        (decide (l₁.val = l₂.val) && decide (r₁.val = r₂.val)) ||
        (decide (l₁.val = l₂.val) && decide (r₁.val = r₂.val + 1))
      else
        decide (l₁.val = l₂.val) && decide (r₁.val = r₂.val)
  | .nR l₁ r₁, .grid l₂ r₂ =>
      if (l₁.val + r₁.val) % 2 = 0 then
        decide (l₂.val = l₁.val + 1) && decide (r₂.val = r₁.val + 1)
      else
        (decide (l₂.val = l₁.val) && decide (r₂.val = r₁.val + 1)) ||
        (decide (l₂.val = l₁.val + 1) && decide (r₂.val = r₁.val + 1))
  | _, _ => false

private abbrev ngEdge {N : ℕ} (u v : NVert N) : Prop := ngEdgeB u v = true

private noncomputable def gpos {N : ℕ} : NVert N → ℝ × ℝ
  | .grid l r => ((l.val : ℝ), (r.val : ℝ))
  | .nL l r =>
      if (l.val + r.val) % 2 = 0 then ((l.val : ℝ) + 1 / 2, (r.val : ℝ) + 1 / 4)
      else ((l.val : ℝ) + 3 / 4, (r.val : ℝ) + 1 / 2)
  | .nR l r =>
      if (l.val + r.val) % 2 = 0 then ((l.val : ℝ) + 1 / 2, (r.val : ℝ) + 3 / 4)
      else ((l.val : ℝ) + 1 / 4, (r.val : ℝ) + 1 / 2)

private noncomputable def upPos {N : ℕ} (v : NVert N) : ℝ × ℝ :=
  ((gpos v).2 - (gpos v).1, (gpos v).1 + (gpos v).2)

private noncomputable def invUp (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.2 - z.1) / 2, (z.2 + z.1) / 2)

private lemma invUp_upPos {N : ℕ} (v : NVert N) : invUp (upPos v) = gpos v := by
  ext <;> simp [invUp, upPos] <;> ring

private lemma nat_eq_of_open_unit {a b : ℕ} {x : ℝ}
    (ha1 : (a : ℝ) < x) (ha2 : x < (a : ℝ) + 1)
    (hb1 : (b : ℝ) < x) (hb2 : x < (b : ℝ) + 1) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    linarith
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
    linarith

private lemma nat_not_in_open_unit (a b : ℕ) (x : ℝ)
    (h1 : (a : ℝ) < x) (h2 : x < (a : ℝ) + 1) (hx : x = (b : ℝ)) : False := by
  subst hx
  have hlt1 : a < b := by exact_mod_cast h1
  have hlt2 : b < a + 1 := by exact_mod_cast h2
  omega

private lemma gpos_injective {N : ℕ} : Function.Injective (@gpos N) := by
  intro u v huv
  have h1 : (gpos u).1 = (gpos v).1 := congrArg Prod.fst huv
  have h2 : (gpos u).2 = (gpos v).2 := congrArg Prod.snd huv
  have hnL_rng : ∀ (l r : Fin (N - 1)),
      (l.val : ℝ) < (gpos (.nL l r)).1 ∧ (gpos (.nL l r)).1 < (l.val : ℝ) + 1 ∧
      (r.val : ℝ) < (gpos (.nL l r)).2 ∧ (gpos (.nL l r)).2 < (r.val : ℝ) + 1 ∧
      (gpos (.nL l r)).2 - (r.val : ℝ) < (gpos (.nL l r)).1 - (l.val : ℝ) := by
    intro l r; simp only [gpos]; split_ifs <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hnR_rng : ∀ (l r : Fin (N - 1)),
      (l.val : ℝ) < (gpos (.nR l r)).1 ∧ (gpos (.nR l r)).1 < (l.val : ℝ) + 1 ∧
      (r.val : ℝ) < (gpos (.nR l r)).2 ∧ (gpos (.nR l r)).2 < (r.val : ℝ) + 1 ∧
      (gpos (.nR l r)).1 - (l.val : ℝ) < (gpos (.nR l r)).2 - (r.val : ℝ) := by
    intro l r; simp only [gpos]; split_ifs <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  cases u <;> cases v
  · simp only [gpos] at h1 h2
    exact congrArg₂ NVert.grid (Fin.ext (Nat.cast_injective h1)) (Fin.ext (Nat.cast_injective h2))
  · rename_i l₁ r₁ l₂ r₂
    have hr := hnL_rng l₂ r₂
    exact absurd h1.symm (nat_not_in_open_unit l₂.val l₁.val _ hr.1 hr.2.1)
  · rename_i l₁ r₁ l₂ r₂
    have hr := hnR_rng l₂ r₂
    exact absurd h1.symm (nat_not_in_open_unit l₂.val l₁.val _ hr.1 hr.2.1)
  · rename_i l₁ r₁ l₂ r₂
    have hr := hnL_rng l₁ r₁
    exact absurd h1 (nat_not_in_open_unit l₁.val l₂.val _ hr.1 hr.2.1)
  · rename_i l₁ r₁ l₂ r₂
    have ha := hnL_rng l₁ r₁
    have hb := hnL_rng l₂ r₂
    have hl := nat_eq_of_open_unit ha.1 ha.2.1 (h1 ▸ hb.1) (h1 ▸ hb.2.1)
    have hr := nat_eq_of_open_unit ha.2.2.1 ha.2.2.2.1 (h2 ▸ hb.2.2.1) (h2 ▸ hb.2.2.2.1)
    exact congrArg₂ NVert.nL (Fin.ext hl) (Fin.ext hr)
  · rename_i l₁ r₁ l₂ r₂
    have ha := hnL_rng l₁ r₁
    have hb := hnR_rng l₂ r₂
    have hl := nat_eq_of_open_unit ha.1 ha.2.1 (h1 ▸ hb.1) (h1 ▸ hb.2.1)
    have hr := nat_eq_of_open_unit ha.2.2.1 ha.2.2.2.1 (h2 ▸ hb.2.2.1) (h2 ▸ hb.2.2.2.1)
    have hlt := ha.2.2.2.2
    have hgt := hb.2.2.2.2
    rw [← hl, ← hr, ← h1, ← h2] at hgt
    linarith
  · rename_i l₁ r₁ l₂ r₂
    have hr := hnR_rng l₁ r₁
    exact absurd h1 (nat_not_in_open_unit l₁.val l₂.val _ hr.1 hr.2.1)
  · rename_i l₁ r₁ l₂ r₂
    have ha := hnR_rng l₁ r₁
    have hb := hnL_rng l₂ r₂
    have hl := nat_eq_of_open_unit ha.1 ha.2.1 (h1 ▸ hb.1) (h1 ▸ hb.2.1)
    have hr := nat_eq_of_open_unit ha.2.2.1 ha.2.2.2.1 (h2 ▸ hb.2.2.1) (h2 ▸ hb.2.2.2.1)
    have hgt := ha.2.2.2.2
    have hlt := hb.2.2.2.2
    rw [← hl, ← hr, ← h1, ← h2] at hlt
    linarith
  · rename_i l₁ r₁ l₂ r₂
    have ha := hnR_rng l₁ r₁
    have hb := hnR_rng l₂ r₂
    have hl := nat_eq_of_open_unit ha.1 ha.2.1 (h1 ▸ hb.1) (h1 ▸ hb.2.1)
    have hr := nat_eq_of_open_unit ha.2.2.1 ha.2.2.2.1 (h2 ▸ hb.2.2.1) (h2 ▸ hb.2.2.2.1)
    exact congrArg₂ NVert.nR (Fin.ext hl) (Fin.ext hr)

private lemma upPos_injective {N : ℕ} : Function.Injective (@upPos N) := by
  intro u v h
  apply gpos_injective
  rw [← invUp_upPos u, ← invUp_upPos v, h]

private lemma ngEdge_upward {N : ℕ} {u v : NVert N} (h : ngEdge u v) :
    (upPos u).2 < (upPos v).2 := by
  simp only [upPos]
  cases u <;> cases v <;> simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at h
  · rename_i l₁ r₁ l₂ r₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [gpos]
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) := by exact_mod_cast h2
      linarith
    · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) := by exact_mod_cast h1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
      linarith
    · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
      linarith
  · rename_i l₁ r₁ l₂ r₂
    simp only [gpos]
    split_ifs at h ⊢ with hp
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h.1
      have h2 : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h.2
      linarith
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h1
        have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h2
        linarith
      · have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h2
        linarith
  · rename_i l₁ r₁ l₂ r₂
    simp only [gpos]
    split_ifs at h ⊢ with hp
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h1
        have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h2
        linarith
      · have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h1
        have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) + 1 := by exact_mod_cast h2
        linarith
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h.1
      have h2 : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h.2
      linarith
  · rename_i l₁ r₁ l₂ r₂
    simp only [gpos]
    split_ifs at h ⊢ with hp
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) := by exact_mod_cast h2
        linarith
      · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
        linarith
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h.1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h.2
      linarith
  · rename_i l₁ r₁ l₂ r₂
    simp only [gpos]
    split_ifs at h ⊢ with hp
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h.1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h.2
      linarith
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) := by exact_mod_cast h1
        have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
        linarith
      · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
        linarith

private lemma mem_seg_invUp {N : ℕ} {u v : NVert N} {z : ℝ × ℝ}
    (hz : z ∈ seg (upPos u) (upPos v)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (invUp z).1 = (1 - t) * (gpos u).1 + t * (gpos v).1 ∧
      (invUp z).2 = (1 - t) * (gpos u).2 + t * (gpos v).2 := by
  rcases hz with ⟨a, b, ha, hb, hab, hcomb⟩
  refine ⟨b, hb, by linarith, ?_, ?_⟩
  · have h1 : a * (upPos u).1 + b * (upPos v).1 = z.1 := congrArg Prod.fst hcomb
    have h2 : a * (upPos u).2 + b * (upPos v).2 = z.2 := congrArg Prod.snd hcomb
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq] at h1 h2
    simp only [invUp, upPos] at h1 h2 ⊢
    linarith
  · have h1 : a * (upPos u).1 + b * (upPos v).1 = z.1 := congrArg Prod.fst hcomb
    have h2 : a * (upPos u).2 + b * (upPos v).2 = z.2 := congrArg Prod.snd hcomb
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq] at h1 h2
    simp only [invUp, upPos] at h1 h2 ⊢
    linarith

private inductive OpenRegion
  | horiz (l r : ℕ)
  | vertR (l r : ℕ)
  | diag (l r : ℕ)
  | leftT (l r : ℕ)
  | rightT (l r : ℕ)
  deriving DecidableEq

private def inRegion (z : ℝ × ℝ) : OpenRegion → Prop
  | .horiz l r => (l : ℝ) < z.1 ∧ z.1 < (l : ℝ) + 1 ∧ z.2 = (r : ℝ)
  | .vertR l r => z.1 = (l : ℝ) ∧ (r : ℝ) < z.2 ∧ z.2 < (r : ℝ) + 1
  | .diag l r => (l : ℝ) < z.1 ∧ z.1 < (l : ℝ) + 1 ∧ (r : ℝ) < z.2 ∧ z.2 < (r : ℝ) + 1 ∧
      z.1 - (l : ℝ) = z.2 - (r : ℝ)
  | .leftT l r => (l : ℝ) < z.1 ∧ z.1 < (l : ℝ) + 1 ∧ (r : ℝ) < z.2 ∧ z.2 < (r : ℝ) + 1 ∧
      z.2 - (r : ℝ) < z.1 - (l : ℝ)
  | .rightT l r => (l : ℝ) < z.1 ∧ z.1 < (l : ℝ) + 1 ∧ (r : ℝ) < z.2 ∧ z.2 < (r : ℝ) + 1 ∧
      z.1 - (l : ℝ) < z.2 - (r : ℝ)

private lemma region_unique {z : ℝ × ℝ} {R₁ R₂ : OpenRegion}
    (h1 : inRegion z R₁) (h2 : inRegion z R₂) : R₁ = R₂ := by
  cases R₁ <;> cases R₂ <;> simp only [inRegion] at h1 h2
  · exact congrArg₂ OpenRegion.horiz
      (nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1)
      (Nat.cast_injective (h1.2.2.symm.trans h2.2.2))
  · exact absurd h2.1 (nat_not_in_open_unit _ _ _ h1.1 h1.2.1)
  · exact absurd h1.2.2 (nat_not_in_open_unit _ _ _ h2.2.2.1 h2.2.2.2.1)
  · exact absurd h1.2.2 (nat_not_in_open_unit _ _ _ h2.2.2.1 h2.2.2.2.1)
  · exact absurd h1.2.2 (nat_not_in_open_unit _ _ _ h2.2.2.1 h2.2.2.2.1)
  · exact absurd h1.1 (nat_not_in_open_unit _ _ _ h2.1 h2.2.1)
  · exact congrArg₂ OpenRegion.vertR
      (Nat.cast_injective (h1.1.symm.trans h2.1))
      (nat_eq_of_open_unit h1.2.1 h1.2.2 h2.2.1 h2.2.2)
  · exact absurd h1.1 (nat_not_in_open_unit _ _ _ h2.1 h2.2.1)
  · exact absurd h1.1 (nat_not_in_open_unit _ _ _ h2.1 h2.2.1)
  · exact absurd h1.1 (nat_not_in_open_unit _ _ _ h2.1 h2.2.1)
  · exact absurd h2.2.2 (nat_not_in_open_unit _ _ _ h1.2.2.1 h1.2.2.2.1)
  · exact absurd h2.1 (nat_not_in_open_unit _ _ _ h1.1 h1.2.1)
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    exact congrArg₂ OpenRegion.diag hl hr
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    subst hl; subst hr; linarith
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    subst hl; subst hr; linarith
  · exact absurd h2.2.2 (nat_not_in_open_unit _ _ _ h1.2.2.1 h1.2.2.2.1)
  · exact absurd h2.1 (nat_not_in_open_unit _ _ _ h1.1 h1.2.1)
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    subst hl; subst hr; linarith
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    exact congrArg₂ OpenRegion.leftT hl hr
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    subst hl; subst hr; linarith
  · exact absurd h2.2.2 (nat_not_in_open_unit _ _ _ h1.2.2.1 h1.2.2.2.1)
  · exact absurd h2.1 (nat_not_in_open_unit _ _ _ h1.1 h1.2.1)
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    subst hl; subst hr; linarith
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    subst hl; subst hr; linarith
  · have hl := nat_eq_of_open_unit h1.1 h1.2.1 h2.1 h2.2.1
    have hr := nat_eq_of_open_unit h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    exact congrArg₂ OpenRegion.rightT hl hr

private def edgeRegion {N : ℕ} : NVert N → NVert N → OpenRegion
  | .grid l₁ r₁, .grid l₂ r₂ =>
      if l₂.val = l₁.val + 1 ∧ r₂.val = r₁.val then .horiz l₁.val r₁.val
      else if l₂.val = l₁.val ∧ r₂.val = r₁.val + 1 then .vertR l₁.val r₁.val
      else .diag l₁.val r₁.val
  | .grid _ _, .nL l r => .leftT l.val r.val
  | .nL l r, .grid _ _ => .leftT l.val r.val
  | .grid _ _, .nR l r => .rightT l.val r.val
  | .nR l r, .grid _ _ => .rightT l.val r.val
  | _, _ => .horiz 0 0

private lemma open_edge_in_region {N : ℕ} {u v : NVert N} (h : ngEdge u v)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {z : ℝ × ℝ}
    (hx : z.1 = (1 - t) * (gpos u).1 + t * (gpos v).1)
    (hy : z.2 = (1 - t) * (gpos u).2 + t * (gpos v).2) :
    inRegion z (edgeRegion u v) := by
  cases u <;> cases v <;> simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at h
  · rename_i l₁ r₁ l₂ r₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [gpos] at hx hy
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) := by exact_mod_cast h2
      simp only [edgeRegion]
      split_ifs <;> try omega
      simp only [inRegion]
      rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
      refine ⟨by linarith, by linarith, by linarith⟩
    · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) := by exact_mod_cast h1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
      simp only [edgeRegion]
      split_ifs <;> try omega
      simp only [inRegion]
      rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
      refine ⟨by linarith, by linarith, by linarith⟩
    · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
      simp only [edgeRegion]
      split_ifs <;> try omega
      simp only [inRegion]
      rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rename_i l₁ r₁ l₂ r₂
    simp only [edgeRegion, inRegion]
    simp only [gpos] at hx hy
    split_ifs at h hx hy with hp
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h.1
      have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h.2
      rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h1
        have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h2
        rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h2
        rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rename_i l₁ r₁ l₂ r₂
    simp only [edgeRegion, inRegion]
    simp only [gpos] at hx hy
    split_ifs at h hx hy with hp
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h1
        have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h2
        rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h1
        have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) + 1 := by exact_mod_cast h2
        rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1r : (l₁.val : ℝ) = (l₂.val : ℝ) := by exact_mod_cast h.1
      have h2r : (r₁.val : ℝ) = (r₂.val : ℝ) := by exact_mod_cast h.2
      rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rename_i l₁ r₁ l₂ r₂
    simp only [edgeRegion, inRegion]
    simp only [gpos] at hx hy
    split_ifs at h hx hy with hp
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) := by exact_mod_cast h2
        rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
        rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h.1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h.2
      rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rename_i l₁ r₁ l₂ r₂
    simp only [edgeRegion, inRegion]
    simp only [gpos] at hx hy
    split_ifs at h hx hy with hp
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h.1
      have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h.2
      rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) := by exact_mod_cast h1
        have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
        rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · have h1r : (l₂.val : ℝ) = (l₁.val : ℝ) + 1 := by exact_mod_cast h1
        have h2r : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast h2
        rw [h1r] at hx; rw [h2r] at hy; ring_nf at hx hy
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma no_vertex_on_open_edge {N : ℕ} {a b w : NVert N} (hab : ngEdge a b)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hx : (gpos w).1 = (1 - t) * (gpos a).1 + t * (gpos b).1)
    (hy : (gpos w).2 = (1 - t) * (gpos a).2 + t * (gpos b).2) : False := by
  have hreg := open_edge_in_region hab ht0 ht1 hx hy
  cases w with
  | grid l r =>
    simp only [gpos] at hreg
    cases hR : edgeRegion a b <;> rw [hR] at hreg <;> simp only [inRegion] at hreg
    · exact nat_not_in_open_unit _ l.val _ hreg.1 hreg.2.1 rfl
    · exact nat_not_in_open_unit _ r.val _ hreg.2.1 hreg.2.2 rfl
    · exact nat_not_in_open_unit _ l.val _ hreg.1 hreg.2.1 rfl
    · exact nat_not_in_open_unit _ l.val _ hreg.1 hreg.2.1 rfl
    · exact nat_not_in_open_unit _ l.val _ hreg.1 hreg.2.1 rfl
  | nL l r =>
    have hw_reg : inRegion (gpos (.nL l r)) (.leftT l.val r.val) := by
      simp only [inRegion, gpos]; split_ifs <;> refine ⟨by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    have hreq := region_unique hreg hw_reg
    cases a <;> cases b <;> simp only [edgeRegion] at hreq <;>
      simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at hab
    · split_ifs at hreq
    · injection hreq with hl hr
      rename_i l₁ r₁ l₂ r₂
      rw [show l₂ = l from Fin.ext hl, show r₂ = r from Fin.ext hr] at hx hy
      have hne : gpos (.grid l₁ r₁) ≠ gpos (.nL l r) := fun h => by
        cases gpos_injective h
      have h1 : (1 - t) * ((gpos (.grid l₁ r₁)).1 - (gpos (.nL l r)).1) = 0 := by linarith
      have h2 : (1 - t) * ((gpos (.grid l₁ r₁)).2 - (gpos (.nL l r)).2) = 0 := by linarith
      exact hne (Prod.ext (by nlinarith) (by nlinarith))
    · cases hreq
    · injection hreq with hl hr
      rename_i l₁ r₁ l₂ r₂
      rw [show l₁ = l from Fin.ext hl, show r₁ = r from Fin.ext hr] at hx hy
      have hne : gpos (.grid l₂ r₂) ≠ gpos (.nL l r) := fun h => by
        cases gpos_injective h
      have h1 : t * ((gpos (.grid l₂ r₂)).1 - (gpos (.nL l r)).1) = 0 := by linarith
      have h2 : t * ((gpos (.grid l₂ r₂)).2 - (gpos (.nL l r)).2) = 0 := by linarith
      exact hne (Prod.ext (by nlinarith) (by nlinarith))
    · cases hreq
  | nR l r =>
    have hw_reg : inRegion (gpos (.nR l r)) (.rightT l.val r.val) := by
      simp only [inRegion, gpos]; split_ifs <;> refine ⟨by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    have hreq := region_unique hreg hw_reg
    cases a <;> cases b <;> simp only [edgeRegion] at hreq <;>
      simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at hab
    · split_ifs at hreq
    · cases hreq
    · injection hreq with hl hr
      rename_i l₁ r₁ l₂ r₂
      rw [show l₂ = l from Fin.ext hl, show r₂ = r from Fin.ext hr] at hx hy
      have hne : gpos (.grid l₁ r₁) ≠ gpos (.nR l r) := fun h => by
        cases gpos_injective h
      have h1 : (1 - t) * ((gpos (.grid l₁ r₁)).1 - (gpos (.nR l r)).1) = 0 := by linarith
      have h2 : (1 - t) * ((gpos (.grid l₁ r₁)).2 - (gpos (.nR l r)).2) = 0 := by linarith
      exact hne (Prod.ext (by nlinarith) (by nlinarith))
    · cases hreq
    · injection hreq with hl hr
      rename_i l₁ r₁ l₂ r₂
      rw [show l₁ = l from Fin.ext hl, show r₁ = r from Fin.ext hr] at hx hy
      have hne : gpos (.grid l₂ r₂) ≠ gpos (.nR l r) := fun h => by
        cases gpos_injective h
      have h1 : t * ((gpos (.grid l₂ r₂)).1 - (gpos (.nR l r)).1) = 0 := by linarith
      have h2 : t * ((gpos (.grid l₂ r₂)).2 - (gpos (.nR l r)).2) = 0 := by linarith
      exact hne (Prod.ext (by nlinarith) (by nlinarith))

private lemma ray_disjoint_of_cross_ne {px py dx₁ dy₁ dx₂ dy₂ s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hx : px + s₁ * dx₁ = px + s₂ * dx₂)
    (hy : py + s₁ * dy₁ = py + s₂ * dy₂)
    (hcross : dx₁ * dy₂ ≠ dy₁ * dx₂) : False := by
  have h1 : s₁ * dx₁ = s₂ * dx₂ := by linarith
  have h2 : s₁ * dy₁ = s₂ * dy₂ := by linarith
  have hmul : s₁ * s₂ * (dx₁ * dy₂ - dy₁ * dx₂) = 0 := by
    linear_combination s₂ * dy₂ * h1 - s₂ * dx₂ * h2
  rcases mul_eq_zero.mp hmul with h12 | h0
  · linarith [mul_pos hs₁ hs₂]
  · exact hcross (by linarith)

private lemma no_open_edge_crossing {N : ℕ} {a b c d : NVert N}
    (hab : ngEdge a b) (hcd : ngEdge c d) (hne : (a, b) ≠ (c, d))
    {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < 1) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < 1)
    {z : ℝ × ℝ}
    (hx₁ : z.1 = (1 - t₁) * (gpos a).1 + t₁ * (gpos b).1)
    (hy₁ : z.2 = (1 - t₁) * (gpos a).2 + t₁ * (gpos b).2)
    (hx₂ : z.1 = (1 - t₂) * (gpos c).1 + t₂ * (gpos d).1)
    (hy₂ : z.2 = (1 - t₂) * (gpos c).2 + t₂ * (gpos d).2) : False := by
  have hr₁ := open_edge_in_region hab ht₁0 ht₁1 hx₁ hy₁
  have hr₂ := open_edge_in_region hcd ht₂0 ht₂1 hx₂ hy₂
  have hreq : edgeRegion a b = edgeRegion c d := region_unique hr₁ hr₂
  cases hR : edgeRegion a b
  · rename_i l r
    rw [hR] at hreq
    have huniq : ∀ {u v : NVert N}, ngEdge u v → edgeRegion u v = .horiz l r →
        ∃ (hl : l < N) (hl1 : l + 1 < N) (hr : r < N),
          u = .grid ⟨l, hl⟩ ⟨r, hr⟩ ∧ v = .grid ⟨l + 1, hl1⟩ ⟨r, hr⟩ := by
      intro u v huv he
      cases u <;> cases v <;> simp only [edgeRegion] at he <;>
        simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at huv <;> try cases he
      rename_i l₁ r₁ l₂ r₂
      split_ifs at he with h1 h2; cases he
      exact ⟨l₁.isLt, by omega, r₁.isLt, rfl,
        congrArg₂ NVert.grid (Fin.ext h1.1) (Fin.ext h1.2)⟩
    obtain ⟨hl, hl1, hrr, rfl, rfl⟩ := huniq hab hR
    obtain ⟨_, _, _, hc, hd⟩ := huniq hcd hreq.symm
    exact hne (by subst hc; subst hd; rfl)
  · rename_i l r
    rw [hR] at hreq
    have huniq : ∀ {u v : NVert N}, ngEdge u v → edgeRegion u v = .vertR l r →
        ∃ (hl : l < N) (hr : r < N) (hr1 : r + 1 < N),
          u = .grid ⟨l, hl⟩ ⟨r, hr⟩ ∧ v = .grid ⟨l, hl⟩ ⟨r + 1, hr1⟩ := by
      intro u v huv he
      cases u <;> cases v <;> simp only [edgeRegion] at he <;>
        simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at huv <;> try cases he
      rename_i l₁ r₁ l₂ r₂
      split_ifs at he with h1 h2; cases he
      exact ⟨l₁.isLt, r₁.isLt, by omega, rfl,
        congrArg₂ NVert.grid (Fin.ext h2.1) (Fin.ext h2.2)⟩
    obtain ⟨hl, hrr, hr1, rfl, rfl⟩ := huniq hab hR
    obtain ⟨_, _, _, hc, hd⟩ := huniq hcd hreq.symm
    exact hne (by subst hc; subst hd; rfl)
  · rename_i l r
    rw [hR] at hreq
    have huniq : ∀ {u v : NVert N}, ngEdge u v → edgeRegion u v = .diag l r →
        ∃ (hl : l < N) (hl1 : l + 1 < N) (hr : r < N) (hr1 : r + 1 < N),
          u = .grid ⟨l, hl⟩ ⟨r, hr⟩ ∧ v = .grid ⟨l + 1, hl1⟩ ⟨r + 1, hr1⟩ := by
      intro u v huv he
      cases u <;> cases v <;> simp only [edgeRegion] at he <;>
        simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at huv <;> try cases he
      rename_i l₁ r₁ l₂ r₂
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
      split_ifs at he with h1 h2; cases he
      rcases huv with (h | h) | h
      · exact absurd h h1
      · exact absurd h h2
      · exact ⟨l₁.isLt, by omega, r₁.isLt, by omega, rfl,
          congrArg₂ NVert.grid (Fin.ext h.1) (Fin.ext h.2)⟩
    obtain ⟨hl, hl1, hrr, hr1, rfl, rfl⟩ := huniq hab hR
    obtain ⟨_, _, _, _, hc, hd⟩ := huniq hcd hreq.symm
    exact hne (by subst hc; subst hd; rfl)
  · rename_i l r
    rw [hR] at hreq
    have hL : ∀ {u v : NVert N}, ngEdge u v → edgeRegion u v = .leftT l r →
        ∀ {t : ℝ}, 0 < t → t < 1 →
        z.1 = (1 - t) * (gpos u).1 + t * (gpos v).1 →
        z.2 = (1 - t) * (gpos u).2 + t * (gpos v).2 →
        ∃ (cl cr : ℕ) (s : ℝ), 0 < s ∧
          ((cl = l ∧ cr = r) ∨ (cl = l + 1 ∧ cr = r) ∨ (cl = l + 1 ∧ cr = r + 1)) ∧
          (∃ (hl : cl < N) (hr : cr < N) (hl' : l < N - 1) (hr' : r < N - 1),
            (u = .grid ⟨cl, hl⟩ ⟨cr, hr⟩ ∧ v = .nL ⟨l, hl'⟩ ⟨r, hr'⟩) ∨
            (u = .nL ⟨l, hl'⟩ ⟨r, hr'⟩ ∧ v = .grid ⟨cl, hl⟩ ⟨cr, hr⟩)) ∧
          z.1 = (if (l + r) % 2 = 0 then (l : ℝ) + 1 / 2 else (l : ℝ) + 3 / 4) +
            s * ((cl : ℝ) - (if (l + r) % 2 = 0 then (l : ℝ) + 1 / 2 else (l : ℝ) + 3 / 4)) ∧
          z.2 = (if (l + r) % 2 = 0 then (r : ℝ) + 1 / 4 else (r : ℝ) + 1 / 2) +
            s * ((cr : ℝ) - (if (l + r) % 2 = 0 then (r : ℝ) + 1 / 4 else (r : ℝ) + 1 / 2)) := by
      intro u v huv he t ht0 ht1 hxu hyu
      cases u <;> cases v <;> simp only [edgeRegion] at he <;>
        simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at huv
      · split_ifs at he
      · injection he with hl hr
        rename_i l₁ r₁ l₂ r₂
        subst hl; subst hr
        refine ⟨l₁.val, r₁.val, 1 - t, by linarith, ?_,
          ⟨l₁.isLt, r₁.isLt, l₂.isLt, r₂.isLt, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
        · split_ifs at huv
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at huv; exact Or.inl huv
          · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
            rcases huv with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        · simp only [gpos] at hxu; split_ifs at hxu ⊢ <;> linarith
        · simp only [gpos] at hyu; split_ifs at hyu ⊢ <;> linarith
      · cases he
      · injection he with hl hr
        rename_i l₁ r₁ l₂ r₂
        subst hl; subst hr
        refine ⟨l₂.val, r₂.val, t, ht0, ?_,
          ⟨l₂.isLt, r₂.isLt, l₁.isLt, r₁.isLt, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
        · split_ifs at huv
          · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
            rcases huv with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at huv; exact Or.inr (Or.inr huv)
        · simp only [gpos] at hxu; split_ifs at hxu ⊢ <;> linarith
        · simp only [gpos] at hyu; split_ifs at hyu ⊢ <;> linarith
      · cases he
    obtain ⟨cl₁, cr₁, s₁, hs₁, hc₁, ⟨hl₁, hr₁, hl', hr', huv₁⟩, hzx₁, hzy₁⟩ :=
      hL hab hR ht₁0 ht₁1 hx₁ hy₁
    obtain ⟨cl₂, cr₂, s₂, hs₂, hc₂, ⟨hl₂, hr₂, _, _, huv₂⟩, hzx₂, hzy₂⟩ :=
      hL hcd hreq.symm ht₂0 ht₂1 hx₂ hy₂
    have hce : cl₁ = cl₂ ∧ cr₁ = cr₂ := by
      by_contra hne_c
      have hx := hzx₁.symm.trans hzx₂
      have hy := hzy₁.symm.trans hzy₂
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_c ⟨rfl, rfl⟩
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · exact hne_c ⟨rfl, rfl⟩
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · exact hne_c ⟨rfl, rfl⟩
    rcases hce with ⟨rfl, rfl⟩
    rcases huv₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · have h1 := ngEdge_upward hab
      have h2 := ngEdge_upward hcd
      linarith
    · have h1 := ngEdge_upward hab
      have h2 := ngEdge_upward hcd
      linarith
    · exact hne rfl
  · rename_i l r
    rw [hR] at hreq
    have hRr : ∀ {u v : NVert N}, ngEdge u v → edgeRegion u v = .rightT l r →
        ∀ {t : ℝ}, 0 < t → t < 1 →
        z.1 = (1 - t) * (gpos u).1 + t * (gpos v).1 →
        z.2 = (1 - t) * (gpos u).2 + t * (gpos v).2 →
        ∃ (cl cr : ℕ) (s : ℝ), 0 < s ∧
          ((cl = l ∧ cr = r) ∨ (cl = l ∧ cr = r + 1) ∨ (cl = l + 1 ∧ cr = r + 1)) ∧
          (∃ (hl : cl < N) (hr : cr < N) (hl' : l < N - 1) (hr' : r < N - 1),
            (u = .grid ⟨cl, hl⟩ ⟨cr, hr⟩ ∧ v = .nR ⟨l, hl'⟩ ⟨r, hr'⟩) ∨
            (u = .nR ⟨l, hl'⟩ ⟨r, hr'⟩ ∧ v = .grid ⟨cl, hl⟩ ⟨cr, hr⟩)) ∧
          z.1 = (if (l + r) % 2 = 0 then (l : ℝ) + 1 / 2 else (l : ℝ) + 1 / 4) +
            s * ((cl : ℝ) - (if (l + r) % 2 = 0 then (l : ℝ) + 1 / 2 else (l : ℝ) + 1 / 4)) ∧
          z.2 = (if (l + r) % 2 = 0 then (r : ℝ) + 3 / 4 else (r : ℝ) + 1 / 2) +
            s * ((cr : ℝ) - (if (l + r) % 2 = 0 then (r : ℝ) + 3 / 4 else (r : ℝ) + 1 / 2)) := by
      intro u v huv he t ht0 ht1 hxu hyu
      cases u <;> cases v <;> simp only [edgeRegion] at he <;>
        simp only [ngEdge, ngEdgeB, Bool.false_eq_true] at huv
      · split_ifs at he
      · cases he
      · injection he with hl hr
        rename_i l₁ r₁ l₂ r₂
        subst hl; subst hr
        refine ⟨l₁.val, r₁.val, 1 - t, by linarith, ?_,
          ⟨l₁.isLt, r₁.isLt, l₂.isLt, r₂.isLt, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
        · split_ifs at huv
          · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
            rcases huv with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at huv; exact Or.inl huv
        · simp only [gpos] at hxu; split_ifs at hxu ⊢ <;> linarith
        · simp only [gpos] at hyu; split_ifs at hyu ⊢ <;> linarith
      · cases he
      · injection he with hl hr
        rename_i l₁ r₁ l₂ r₂
        subst hl; subst hr
        refine ⟨l₂.val, r₂.val, t, ht0, ?_,
          ⟨l₂.isLt, r₂.isLt, l₁.isLt, r₁.isLt, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
        · split_ifs at huv
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at huv; exact Or.inr (Or.inr huv)
          · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
            rcases huv with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
        · simp only [gpos] at hxu; split_ifs at hxu ⊢ <;> linarith
        · simp only [gpos] at hyu; split_ifs at hyu ⊢ <;> linarith
    obtain ⟨cl₁, cr₁, s₁, hs₁, hc₁, ⟨hl₁, hr₁, hl', hr', huv₁⟩, hzx₁, hzy₁⟩ :=
      hRr hab hR ht₁0 ht₁1 hx₁ hy₁
    obtain ⟨cl₂, cr₂, s₂, hs₂, hc₂, ⟨hl₂, hr₂, _, _, huv₂⟩, hzx₂, hzy₂⟩ :=
      hRr hcd hreq.symm ht₂0 ht₂1 hx₂ hy₂
    have hce : cl₁ = cl₂ ∧ cr₁ = cr₂ := by
      by_contra hne_c
      have hx := hzx₁.symm.trans hzx₂
      have hy := hzy₁.symm.trans hzy₂
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_c ⟨rfl, rfl⟩
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · exact hne_c ⟨rfl, rfl⟩
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · split_ifs at hx hy <;>
          exact ray_disjoint_of_cross_ne hs₁ hs₂ hx hy (by push_cast; linarith)
      · exact hne_c ⟨rfl, rfl⟩
    rcases hce with ⟨rfl, rfl⟩
    rcases huv₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · have h1 := ngEdge_upward hab
      have h2 := ngEdge_upward hcd
      linarith
    · have h1 := ngEdge_upward hab
      have h2 := ngEdge_upward hcd
      linarith
    · exact hne rfl

private lemma ng_upward_drawing {N : ℕ} :
    Function.Injective (@upPos N) ∧
    (∀ u v : NVert N, ngEdge u v → (upPos u).2 < (upPos v).2) ∧
    (∀ a b c d : NVert N, ngEdge a b → ngEdge c d → (a, b) ≠ (c, d) →
      seg (upPos a) (upPos b) ∩ seg (upPos c) (upPos d) ⊆
        {z | ∃ w, (w = a ∨ w = b) ∧ (w = c ∨ w = d) ∧ z = upPos w}) ∧
    (∀ a b w : NVert N, ngEdge a b → w ≠ a → w ≠ b → upPos w ∉ seg (upPos a) (upPos b)) := by
  refine ⟨upPos_injective, fun u v h => ngEdge_upward h, ?_, ?_⟩
  · intro a b c d hab hcd hne z ⟨hz1, hz2⟩
    obtain ⟨t₁, ht₁0, ht₁1, hx₁, hy₁⟩ := mem_seg_invUp hz1
    obtain ⟨t₂, ht₂0, ht₂1, hx₂, hy₂⟩ := mem_seg_invUp hz2
    have hpt1 : t₁ = 0 ∨ t₁ = 1 := by
      by_contra hmid
      push Not at hmid
      have h10 : 0 < t₁ := lt_of_le_of_ne ht₁0 (Ne.symm hmid.1)
      have h11 : t₁ < 1 := lt_of_le_of_ne ht₁1 hmid.2
      by_cases h20 : t₂ = 0
      · subst h20
        have heq : invUp z = gpos c := Prod.ext (by linarith) (by linarith)
        rw [heq] at hx₁ hy₁
        exact no_vertex_on_open_edge hab h10 h11 hx₁ hy₁
      · by_cases h21 : t₂ = 1
        · subst h21
          have heq : invUp z = gpos d := Prod.ext (by linarith) (by linarith)
          rw [heq] at hx₁ hy₁
          exact no_vertex_on_open_edge hab h10 h11 hx₁ hy₁
        · exact no_open_edge_crossing hab hcd hne h10 h11
            (lt_of_le_of_ne ht₂0 (Ne.symm h20)) (lt_of_le_of_ne ht₂1 h21) hx₁ hy₁ hx₂ hy₂
    have hpt2 : t₂ = 0 ∨ t₂ = 1 := by
      by_contra hmid
      push Not at hmid
      have h20 : 0 < t₂ := lt_of_le_of_ne ht₂0 (Ne.symm hmid.1)
      have h21 : t₂ < 1 := lt_of_le_of_ne ht₂1 hmid.2
      rcases hpt1 with rfl | rfl
      · have heq : invUp z = gpos a := Prod.ext (by linarith) (by linarith)
        rw [heq] at hx₂ hy₂
        exact no_vertex_on_open_edge hcd h20 h21 hx₂ hy₂
      · have heq : invUp z = gpos b := Prod.ext (by linarith) (by linarith)
        rw [heq] at hx₂ hy₂
        exact no_vertex_on_open_edge hcd h20 h21 hx₂ hy₂
    have hz_eq : ∀ u : NVert N, invUp z = gpos u → z = upPos u := by
      intro u hu
      have h1 : (z.2 - z.1) / 2 = (gpos u).1 := congrArg Prod.fst hu
      have h2 : (z.2 + z.1) / 2 = (gpos u).2 := congrArg Prod.snd hu
      exact Prod.ext (by simp only [upPos]; linarith) (by simp only [upPos]; linarith)
    rcases hpt1 with rfl | rfl <;> rcases hpt2 with rfl | rfl
    · have hza : invUp z = gpos a := Prod.ext (by linarith) (by linarith)
      have hzc : invUp z = gpos c := Prod.ext (by linarith) (by linarith)
      have hac : a = c := gpos_injective (hza.symm.trans hzc)
      exact ⟨a, Or.inl rfl, Or.inl hac, hz_eq a hza⟩
    · have hza : invUp z = gpos a := Prod.ext (by linarith) (by linarith)
      have hzd : invUp z = gpos d := Prod.ext (by linarith) (by linarith)
      have had : a = d := gpos_injective (hza.symm.trans hzd)
      exact ⟨a, Or.inl rfl, Or.inr had, hz_eq a hza⟩
    · have hzb : invUp z = gpos b := Prod.ext (by linarith) (by linarith)
      have hzc : invUp z = gpos c := Prod.ext (by linarith) (by linarith)
      have hbc : b = c := gpos_injective (hzb.symm.trans hzc)
      exact ⟨b, Or.inr rfl, Or.inl hbc, hz_eq b hzb⟩
    · have hzb : invUp z = gpos b := Prod.ext (by linarith) (by linarith)
      have hzd : invUp z = gpos d := Prod.ext (by linarith) (by linarith)
      have hbd : b = d := gpos_injective (hzb.symm.trans hzd)
      exact ⟨b, Or.inr rfl, Or.inr hbd, hz_eq b hzb⟩
  · intro a b w hab hwa hwb hmem
    obtain ⟨t, ht0, ht1, hx, hy⟩ := mem_seg_invUp hmem
    rw [invUp_upPos] at hx hy
    by_cases h0 : t = 0
    · subst h0
      exact hwa (gpos_injective (Prod.ext (by linarith) (by linarith)))
    · by_cases h1 : t = 1
      · subst h1
        exact hwb (gpos_injective (Prod.ext (by linarith) (by linarith)))
      · exact no_vertex_on_open_edge hab (lt_of_le_of_ne ht0 (Ne.symm h0))
          (lt_of_le_of_ne ht1 h1) hx hy

private lemma no_five_twist_of_four_book {V : Type} {G : V → V → Prop}
    {σ : V → ℕ} {col : V → V → Fin 4}
    (hcross : ∀ a b c d, G a b → G c d → col a b = col c d →
      ¬ (σ a < σ c ∧ σ c < σ b ∧ σ b < σ d))
    {w v : Fin 5 → V}
    (hedge : ∀ i : Fin 5, G (w i) (v i))
    (hw : StrictMono (σ ∘ w)) (hv : StrictMono (σ ∘ v))
    (hsep : σ (w ⟨4, by omega⟩) < σ (v ⟨0, by omega⟩)) : False := by
  have hinj : Function.Injective (fun i : Fin 5 => col (w i) (v i)) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have h1 : σ (w i) < σ (w j) := hw hlt
      have h2 : σ (w j) < σ (v i) :=
        lt_of_le_of_lt (hw.monotone (show j ≤ ⟨4, by omega⟩ from
            Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt)))
          (lt_of_lt_of_le hsep (hv.monotone (show (⟨0, by omega⟩ : Fin 5) ≤ i from
            Fin.le_def.mpr (Nat.zero_le _))))
      have h3 : σ (v i) < σ (v j) := hv hlt
      exact hcross _ _ _ _ (hedge i) (hedge j) hij ⟨h1, h2, h3⟩
    · have h1 : σ (w j) < σ (w i) := hw hgt
      have h2 : σ (w i) < σ (v j) :=
        lt_of_le_of_lt (hw.monotone (show i ≤ ⟨4, by omega⟩ from
            Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt)))
          (lt_of_lt_of_le hsep (hv.monotone (show (⟨0, by omega⟩ : Fin 5) ≤ j from
            Fin.le_def.mpr (Nat.zero_le _))))
      have h3 : σ (v j) < σ (v i) := hv hgt
      exact hcross _ _ _ _ (hedge j) (hedge i) hij.symm ⟨h1, h2, h3⟩
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

private lemma five_fence_force {V : Type} {G : V → V → Prop}
    {σ : V → ℕ} {col : V → V → Fin 4}
    (hσ_inj : Function.Injective σ)
    (hcross : ∀ a b c d, G a b → G c d → col a b = col c d →
      ¬ (σ a < σ c ∧ σ c < σ b ∧ σ b < σ d))
    {w₁ w₂ w₃ w₄ w₅ v₁ v₂ v₃ v₄ v₅ : V}
    (hw12 : σ w₁ < σ w₂) (hw23 : σ w₂ < σ w₃) (hw34 : σ w₃ < σ w₄) (hw45 : σ w₄ < σ w₅)
    (hv12 : σ v₁ < σ v₂) (hv23 : σ v₂ < σ v₃) (hv34 : σ v₃ < σ v₄) (hv45 : σ v₄ < σ v₅)
    (he1 : G w₁ v₁) (he2 : G w₂ v₂) (he3 : G w₃ v₃) (he4 : G w₄ v₄) (he5 : G w₅ v₅)
    (hne : v₁ ≠ w₅) : σ v₁ < σ w₅ := by
  by_contra hle
  push Not at hle
  have hlt : σ w₅ < σ v₁ := lt_of_le_of_ne hle (fun h => hne (hσ_inj h.symm))
  let w : Fin 5 → V := ![w₁, w₂, w₃, w₄, w₅]
  let v : Fin 5 → V := ![v₁, v₂, v₃, v₄, v₅]
  have hw_mono : StrictMono (σ ∘ w) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [w] at hab ⊢ <;> omega
  have hv_mono : StrictMono (σ ∘ v) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [v] at hab ⊢ <;> omega
  have hedge : ∀ i : Fin 5, G (w i) (v i) := by
    intro i; fin_cases i <;> assumption
  exact no_five_twist_of_four_book hcross hedge hw_mono hv_mono hlt

private lemma ngEdge_left {N : ℕ} {l r : ℕ} (hl : l + 1 < N) (hr : r < N) :
    ngEdge (.grid ⟨l, by omega⟩ ⟨r, hr⟩) (.grid ⟨l + 1, hl⟩ ⟨r, hr⟩) := by
  simp [ngEdge, ngEdgeB]

private lemma ngEdge_right {N : ℕ} {l r : ℕ} (hl : l < N) (hr : r + 1 < N) :
    ngEdge (.grid ⟨l, hl⟩ ⟨r, by omega⟩) (.grid ⟨l, hl⟩ ⟨r + 1, hr⟩) := by
  simp [ngEdge, ngEdgeB]

private lemma ngEdge_vert {N : ℕ} {l r : ℕ} (hl : l + 1 < N) (hr : r + 1 < N) :
    ngEdge (.grid ⟨l, by omega⟩ ⟨r, by omega⟩) (.grid ⟨l + 1, hl⟩ ⟨r + 1, hr⟩) := by
  simp [ngEdge, ngEdgeB]

private lemma level_separation_induction {N : ℕ} {σ : NVert N → ℕ} {col : NVert N → NVert N → Fin 4}
    (hσ_inj : Function.Injective σ)
    (htop : ∀ u v, ngEdge u v → σ u < σ v)
    (hcross : ∀ a b c d, ngEdge a b → ngEdge c d → col a b = col c d →
      ¬ (σ a < σ c ∧ σ c < σ b ∧ σ b < σ d)) :
    ∀ (i : ℕ), 1 ≤ i →
      ∀ (lv rv lw rw : Fin N),
        i - 1 ≤ lv.val → lv.val + i ≤ N →
        i - 1 ≤ rv.val → rv.val + i ≤ N →
        i - 1 ≤ lw.val → lw.val + i ≤ N →
        i - 1 ≤ rw.val → rw.val + i ≤ N →
        lw.val + rw.val = lv.val + rv.val + 1 →
        (∃ j : ℕ, 1 ≤ j ∧ j ≤ i ∧ (rw.val = rv.val + j ∨ lw.val = lv.val + j)) →
        σ (.grid lv rv) < σ (.grid lw rw) := by
  intro i hi
  induction i with
  | zero => omega
  | succ m ih =>
    intro lv rv lw rw hlv1 hlv2 hrv1 hrv2 hlw1 hlw2 hrw1 hrw2 hlev ⟨j, hj1, hjm, hdir⟩
    by_cases hbase : m = 0
    · subst hbase
      have hj : j = 1 := by omega
      subst hj
      rcases hdir with hr | hl
      · have hrv_lt : rv.val + 1 < N := by omega
        have hle : lw = lv := Fin.ext (by omega)
        have hre : rw = ⟨rv.val + 1, hrv_lt⟩ := Fin.ext hr
        rw [hle, hre]
        exact htop _ _ (ngEdge_right lv.isLt hrv_lt)
      · have hlv_lt : lv.val + 1 < N := by omega
        have hle : lw = ⟨lv.val + 1, hlv_lt⟩ := Fin.ext hl
        have hre : rw = rv := Fin.ext (by omega)
        rw [hle, hre]
        exact htop _ _ (ngEdge_left hlv_lt rv.isLt)
    · have hm1 : 1 ≤ m := by omega
      by_cases hlt_j : j ≤ m
      · exact ih hm1 lv rv lw rw (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hlev ⟨j, hj1, hlt_j, hdir⟩
      · have hj_eq : j = m + 1 := by omega
        subst hj_eq
        have hne_vw : NVert.grid lv rv ≠ NVert.grid lw rw := by
          intro h; injection h with h1 h2; omega
        by_cases hpar : (lv.val + rv.val) % 2 = 0
        · rcases hdir with hright | hleft
          · have hodd : ((lv.val - 1) + rv.val) % 2 = 1 := by omega
            let w₁ : NVert N := .grid ⟨lv.val - 1, by omega⟩ ⟨rv.val - 1, by omega⟩
            let w₂ : NVert N := .grid ⟨lv.val - 1, by omega⟩ rv
            let w₃ : NVert N := .nR ⟨lv.val - 1, by omega⟩ ⟨rv.val, by omega⟩
            let w₄ : NVert N := .grid ⟨lv.val - 1, by omega⟩ ⟨rv.val + 1, by omega⟩
            let w₅ : NVert N := .grid lw rw
            let v₁ : NVert N := .grid lv rv
            let v₂ : NVert N := .nL ⟨lv.val - 1, by omega⟩ ⟨rv.val, by omega⟩
            let v₃ : NVert N := .grid lv ⟨rv.val + 1, by omega⟩
            let v₄ : NVert N := .grid lv ⟨rv.val + 2, by omega⟩
            let v₅ : NVert N := .grid ⟨lw.val + 1, by omega⟩ ⟨rw.val + 1, by omega⟩
            have hw12 : σ w₁ < σ w₂ := htop _ _ (by simp [w₁, w₂, ngEdge, ngEdgeB]; omega)
            have hw23 : σ w₂ < σ w₃ := htop _ _ (by simp [w₂, w₃, ngEdge, ngEdgeB, hodd])
            have hw34 : σ w₃ < σ w₄ := htop _ _ (by simp [w₃, w₄, ngEdge, ngEdgeB, hodd])
            have hw45 : σ w₄ < σ w₅ := ih hm1 ⟨lv.val - 1, by omega⟩ ⟨rv.val + 1, by omega⟩ lw rw
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by omega) (by omega) (by omega) (by omega) (by dsimp; omega)
              ⟨m, hm1, le_rfl, Or.inl (by dsimp; omega)⟩
            have hv12 : σ v₁ < σ v₂ := htop _ _ (by
              simp [v₁, v₂, ngEdge, ngEdgeB, hodd]; omega)
            have hv23 : σ v₂ < σ v₃ := htop _ _ (by
              simp [v₂, v₃, ngEdge, ngEdgeB, hodd]; omega)
            have hv34 : σ v₃ < σ v₄ := htop _ _ (by simp [v₃, v₄, ngEdge, ngEdgeB])
            have hv45 : σ v₄ < σ v₅ := ih hm1 lv ⟨rv.val + 2, by omega⟩
              ⟨lw.val + 1, by omega⟩ ⟨rw.val + 1, by omega⟩
              (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) ⟨m, hm1, le_rfl, Or.inl (by dsimp; omega)⟩
            exact five_fence_force hσ_inj hcross hw12 hw23 hw34 hw45 hv12 hv23 hv34 hv45
              (by simp [w₁, ngEdge, ngEdgeB]; omega)
              (by simp [w₂, v₂, ngEdge, ngEdgeB, hodd])
              (by simp [w₃, v₃, ngEdge, ngEdgeB, hodd]; omega)
              (by simp [w₄, v₄, ngEdge, ngEdgeB]; omega)
              (by simp [v₅, ngEdge, ngEdgeB])
              hne_vw
          · have heven : ((lw.val - 1) + rw.val) % 2 = 0 := by omega
            let w₁ : NVert N := .grid ⟨lv.val - 1, by omega⟩ ⟨rv.val - 1, by omega⟩
            let w₂ : NVert N := .grid ⟨lw.val - 2, by omega⟩ rw
            let w₃ : NVert N := .grid ⟨lw.val - 1, by omega⟩ rw
            let w₄ : NVert N := .nL ⟨lw.val - 1, by omega⟩ ⟨rw.val, by omega⟩
            let w₅ : NVert N := .grid lw rw
            let v₁ : NVert N := .grid lv rv
            let v₂ : NVert N := .grid ⟨lw.val - 1, by omega⟩ ⟨rw.val + 1, by omega⟩
            let v₃ : NVert N := .nR ⟨lw.val - 1, by omega⟩ ⟨rw.val, by omega⟩
            let v₄ : NVert N := .grid lw ⟨rw.val + 1, by omega⟩
            let v₅ : NVert N := .grid ⟨lw.val + 1, by omega⟩ ⟨rw.val + 1, by omega⟩
            have hw12 : σ w₁ < σ w₂ := ih hm1 ⟨lv.val - 1, by omega⟩ ⟨rv.val - 1, by omega⟩
              ⟨lw.val - 2, by omega⟩ rw
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) (by dsimp; omega) (by omega) (by omega)
              (by dsimp; omega) ⟨m, hm1, le_rfl, Or.inr (by dsimp; omega)⟩
            have hw23 : σ w₂ < σ w₃ := htop _ _ (by simp [w₂, w₃, ngEdge, ngEdgeB]; omega)
            have hw34 : σ w₃ < σ w₄ := htop _ _ (by simp [w₃, w₄, ngEdge, ngEdgeB, heven])
            have hw45 : σ w₄ < σ w₅ := htop _ _ (by
              simp [w₄, w₅, ngEdge, ngEdgeB, heven]; omega)
            have hv12 : σ v₁ < σ v₂ := ih hm1 lv rv
              ⟨lw.val - 1, by omega⟩ ⟨rw.val + 1, by omega⟩
              (by omega) (by omega) (by omega) (by omega)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) ⟨m, hm1, le_rfl, Or.inr (by dsimp; omega)⟩
            have hv23 : σ v₂ < σ v₃ := htop _ _ (by simp [v₂, v₃, ngEdge, ngEdgeB, heven])
            have hv34 : σ v₃ < σ v₄ := htop _ _ (by
              simp [v₃, v₄, ngEdge, ngEdgeB, heven]; omega)
            have hv45 : σ v₄ < σ v₅ := htop _ _ (by simp [v₄, v₅, ngEdge, ngEdgeB])
            exact five_fence_force hσ_inj hcross hw12 hw23 hw34 hw45 hv12 hv23 hv34 hv45
              (by simp [w₁, ngEdge, ngEdgeB]; omega)
              (by simp [w₂, v₂, ngEdge, ngEdgeB]; omega)
              (by simp [w₃, v₃, ngEdge, ngEdgeB, heven])
              (by simp [w₄, v₄, ngEdge, ngEdgeB, heven]; omega)
              (by simp [v₅, ngEdge, ngEdgeB])
              hne_vw
        · have hpar_odd : (lv.val + rv.val) % 2 = 1 := by omega
          rcases hdir with hright | hleft
          · have hodd : (lw.val + (rw.val - 1)) % 2 = 1 := by omega
            let w₁ : NVert N := .grid ⟨lv.val - 1, by omega⟩ ⟨rv.val - 1, by omega⟩
            let w₂ : NVert N := .grid lw ⟨rw.val - 2, by omega⟩
            let w₃ : NVert N := .grid lw ⟨rw.val - 1, by omega⟩
            let w₄ : NVert N := .nR ⟨lw.val, by omega⟩ ⟨rw.val - 1, by omega⟩
            let w₅ : NVert N := .grid lw rw
            let v₁ : NVert N := .grid lv rv
            let v₂ : NVert N := .grid ⟨lw.val + 1, by omega⟩ ⟨rw.val - 1, by omega⟩
            let v₃ : NVert N := .nL ⟨lw.val, by omega⟩ ⟨rw.val - 1, by omega⟩
            let v₄ : NVert N := .grid ⟨lw.val + 1, by omega⟩ rw
            let v₅ : NVert N := .grid ⟨lw.val + 1, by omega⟩ ⟨rw.val + 1, by omega⟩
            have hw12 : σ w₁ < σ w₂ := ih hm1 ⟨lv.val - 1, by omega⟩ ⟨rv.val - 1, by omega⟩
              lw ⟨rw.val - 2, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) ⟨m, hm1, le_rfl, Or.inl (by dsimp; omega)⟩
            have hw23 : σ w₂ < σ w₃ := htop _ _ (by simp [w₂, w₃, ngEdge, ngEdgeB]; omega)
            have hw34 : σ w₃ < σ w₄ := htop _ _ (by simp [w₃, w₄, ngEdge, ngEdgeB, hodd])
            have hw45 : σ w₄ < σ w₅ := htop _ _ (by
              simp [w₄, w₅, ngEdge, ngEdgeB, hodd]; omega)
            have hv12 : σ v₁ < σ v₂ := ih hm1 lv rv
              ⟨lw.val + 1, by omega⟩ ⟨rw.val - 1, by omega⟩
              (by omega) (by omega) (by omega) (by omega)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) ⟨m, hm1, le_rfl, Or.inl (by dsimp; omega)⟩
            have hv23 : σ v₂ < σ v₃ := htop _ _ (by simp [v₂, v₃, ngEdge, ngEdgeB, hodd])
            have hv34 : σ v₃ < σ v₄ := htop _ _ (by
              simp [v₃, v₄, ngEdge, ngEdgeB, hodd]; omega)
            have hv45 : σ v₄ < σ v₅ := htop _ _ (by simp [v₄, v₅, ngEdge, ngEdgeB])
            exact five_fence_force hσ_inj hcross hw12 hw23 hw34 hw45 hv12 hv23 hv34 hv45
              (by simp [w₁, ngEdge, ngEdgeB]; omega)
              (by simp [w₂, v₂, ngEdge, ngEdgeB]; omega)
              (by simp [w₃, v₃, ngEdge, ngEdgeB, hodd])
              (by simp [w₄, v₄, ngEdge, ngEdgeB, hodd]; omega)
              (by simp [v₅, ngEdge, ngEdgeB])
              hne_vw
          · have heven : (lv.val + (rv.val - 1)) % 2 = 0 := by omega
            let w₁ : NVert N := .grid ⟨lv.val - 1, by omega⟩ ⟨rv.val - 1, by omega⟩
            let w₂ : NVert N := .grid lv ⟨rv.val - 1, by omega⟩
            let w₃ : NVert N := .nL ⟨lv.val, by omega⟩ ⟨rv.val - 1, by omega⟩
            let w₄ : NVert N := .grid ⟨lv.val + 1, by omega⟩ ⟨rv.val - 1, by omega⟩
            let w₅ : NVert N := .grid lw rw
            let v₁ : NVert N := .grid lv rv
            let v₂ : NVert N := .nR ⟨lv.val, by omega⟩ ⟨rv.val - 1, by omega⟩
            let v₃ : NVert N := .grid ⟨lv.val + 1, by omega⟩ rv
            let v₄ : NVert N := .grid ⟨lv.val + 2, by omega⟩ rv
            let v₅ : NVert N := .grid ⟨lw.val + 1, by omega⟩ ⟨rw.val + 1, by omega⟩
            have hw12 : σ w₁ < σ w₂ := htop _ _ (by simp [w₁, w₂, ngEdge, ngEdgeB]; omega)
            have hw23 : σ w₂ < σ w₃ := htop _ _ (by simp [w₂, w₃, ngEdge, ngEdgeB, heven])
            have hw34 : σ w₃ < σ w₄ := htop _ _ (by simp [w₃, w₄, ngEdge, ngEdgeB, heven])
            have hw45 : σ w₄ < σ w₅ := ih hm1 ⟨lv.val + 1, by omega⟩ ⟨rv.val - 1, by omega⟩ lw rw
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by omega) (by omega) (by omega) (by omega) (by dsimp; omega)
              ⟨m, hm1, le_rfl, Or.inr (by dsimp; omega)⟩
            have hv12 : σ v₁ < σ v₂ := htop _ _ (by
              simp [v₁, v₂, ngEdge, ngEdgeB, heven]; omega)
            have hv23 : σ v₂ < σ v₃ := htop _ _ (by
              simp [v₂, v₃, ngEdge, ngEdgeB, heven]; omega)
            have hv34 : σ v₃ < σ v₄ := htop _ _ (by simp [v₃, v₄, ngEdge, ngEdgeB])
            have hv45 : σ v₄ < σ v₅ := ih hm1 ⟨lv.val + 2, by omega⟩ rv
              ⟨lw.val + 1, by omega⟩ ⟨rw.val + 1, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by omega) (by omega)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega) ⟨m, hm1, le_rfl, Or.inr (by dsimp; omega)⟩
            exact five_fence_force hσ_inj hcross hw12 hw23 hw34 hw45 hv12 hv23 hv34 hv45
              (by simp [w₁, ngEdge, ngEdgeB]; omega)
              (by simp [w₂, v₂, ngEdge, ngEdgeB, heven])
              (by simp [w₃, v₃, ngEdge, ngEdgeB, heven]; omega)
              (by simp [w₄, v₄, ngEdge, ngEdgeB]; omega)
              (by simp [v₅, ngEdge, ngEdgeB])
              hne_vw

private def lisLen {m : ℕ} (f : Fin m → ℕ) : ∀ i : ℕ, i < m → ℕ
  | i, hi => 1 + (Finset.univ.filter fun j : Fin m => j.val < i ∧ f j < f ⟨i, hi⟩).sup
      fun j => if _ : j.val < i then lisLen f j.val j.isLt else 0

private def ldsLen {m : ℕ} (f : Fin m → ℕ) : ∀ i : ℕ, i < m → ℕ
  | i, hi => 1 + (Finset.univ.filter fun j : Fin m => j.val < i ∧ f ⟨i, hi⟩ < f j).sup
      fun j => if _ : j.val < i then ldsLen f j.val j.isLt else 0

private lemma lisLen_pos {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : 1 ≤ lisLen f i.val i.isLt := by
  unfold lisLen; omega

private lemma ldsLen_pos {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : 1 ≤ ldsLen f i.val i.isLt := by
  unfold ldsLen; omega

private lemma lisLen_step {m : ℕ} (f : Fin m → ℕ) {i j : Fin m}
    (hij : i.val < j.val) (hf : f i < f j) :
    lisLen f i.val i.isLt < lisLen f j.val j.isLt := by
  conv_rhs => unfold lisLen
  simp only [Fin.eta]
  have hmem : i ∈ Finset.univ.filter fun k : Fin m => k.val < j.val ∧ f k < f j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hf⟩
  have hle := Finset.le_sup (f := fun k : Fin m =>
    if _ : k.val < j.val then lisLen f k.val k.isLt else 0) hmem
  simp only [hij, ↓reduceDIte] at hle
  omega

private lemma ldsLen_step {m : ℕ} (f : Fin m → ℕ) {i j : Fin m}
    (hij : i.val < j.val) (hf : f j < f i) :
    ldsLen f i.val i.isLt < ldsLen f j.val j.isLt := by
  conv_rhs => unfold ldsLen
  simp only [Fin.eta]
  have hmem : i ∈ Finset.univ.filter fun k : Fin m => k.val < j.val ∧ f j < f k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hf⟩
  have hle := Finset.le_sup (f := fun k : Fin m =>
    if _ : k.val < j.val then ldsLen f k.val k.isLt else 0) hmem
  simp only [hij, ↓reduceDIte] at hle
  omega

private lemma exists_inc_chain {m : ℕ} (f : Fin m → ℕ) :
    ∀ (k : ℕ) (i : Fin m), k + 1 ≤ lisLen f i.val i.isLt →
      ∃ g : Fin (k + 1) → Fin m, StrictMono g ∧ StrictMono (f ∘ g) ∧ g ⟨k, by omega⟩ = i
  | 0, i, _ => ⟨fun _ => i, fun a b h => by omega, fun a b h => by omega, rfl⟩
  | k + 1, i, hk => by
    have hsup_ge : k + 1 ≤ (Finset.univ.filter fun j : Fin m => j.val < i.val ∧ f j < f i).sup
        fun j => if _ : j.val < i.val then lisLen f j.val j.isLt else 0 := by
      unfold lisLen at hk; simp only [Fin.eta] at hk; omega
    obtain ⟨j, hj_mem, hj_ge⟩ :
        ∃ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val ∧ f j < f i),
          k + 1 ≤ if _ : j.val < i.val then lisLen f j.val j.isLt else 0 := by
      by_contra hall
      push Not at hall
      have hle : (Finset.univ.filter fun j : Fin m => j.val < i.val ∧ f j < f i).sup
          (fun j => if _ : j.val < i.val then lisLen f j.val j.isLt else 0) ≤ k := by
        refine Finset.sup_le fun j hj => ?_
        have := hall j hj; omega
      omega
    have hj_lt : j.val < i.val ∧ f j < f i := (Finset.mem_filter.mp hj_mem).2
    simp only [hj_lt.1, ↓reduceDIte] at hj_ge
    obtain ⟨g, hg_m, hfg_m, hg_last⟩ := exists_inc_chain f k j hj_ge
    refine ⟨Fin.snoc g i, ?_, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab; exact absurd hab (lt_irrefl _)
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hle_j : g a' ≤ j := by
            rw [← hg_last]
            exact hg_m.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ a'.isLt))
          exact lt_of_le_of_lt hle_j hj_lt.1
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab
          have := Fin.lt_def.mp hab
          simp only [Fin.val_last, Fin.val_castSucc] at this
          omega
        · intro hab
          simp only [Fin.snoc_castSucc]
          exact hg_m (Fin.castSucc_lt_castSucc_iff.mp hab)
    · intro a b
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab; exact absurd hab (lt_irrefl _)
        · intro _
          simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last]
          have hle_j : f (g a') ≤ f j := by
            rw [← hg_last]
            exact hfg_m.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ a'.isLt))
          exact lt_of_le_of_lt hle_j hj_lt.2
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab
          have := Fin.lt_def.mp hab
          simp only [Fin.val_last, Fin.val_castSucc] at this
          omega
        · intro hab
          simp only [Function.comp_apply, Fin.snoc_castSucc]
          exact hfg_m (Fin.castSucc_lt_castSucc_iff.mp hab)
    · exact Fin.snoc_last (α := fun _ => Fin m) i g

private lemma exists_dec_chain {m : ℕ} (f : Fin m → ℕ) :
    ∀ (k : ℕ) (i : Fin m), k + 1 ≤ ldsLen f i.val i.isLt →
      ∃ g : Fin (k + 1) → Fin m, StrictMono g ∧ StrictAnti (f ∘ g) ∧ g ⟨k, by omega⟩ = i
  | 0, i, _ => ⟨fun _ => i, fun a b h => by omega, fun a b h => by omega, rfl⟩
  | k + 1, i, hk => by
    have hsup_ge : k + 1 ≤ (Finset.univ.filter fun j : Fin m => j.val < i.val ∧ f i < f j).sup
        fun j => if _ : j.val < i.val then ldsLen f j.val j.isLt else 0 := by
      unfold ldsLen at hk; simp only [Fin.eta] at hk; omega
    obtain ⟨j, hj_mem, hj_ge⟩ :
        ∃ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val ∧ f i < f j),
          k + 1 ≤ if _ : j.val < i.val then ldsLen f j.val j.isLt else 0 := by
      by_contra hall
      push Not at hall
      have hle : (Finset.univ.filter fun j : Fin m => j.val < i.val ∧ f i < f j).sup
          (fun j => if _ : j.val < i.val then ldsLen f j.val j.isLt else 0) ≤ k := by
        refine Finset.sup_le fun j hj => ?_
        have := hall j hj; omega
      omega
    have hj_lt : j.val < i.val ∧ f i < f j := (Finset.mem_filter.mp hj_mem).2
    simp only [hj_lt.1, ↓reduceDIte] at hj_ge
    obtain ⟨g, hg_m, hfg_m, hg_last⟩ := exists_dec_chain f k j hj_ge
    refine ⟨Fin.snoc g i, ?_, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab; exact absurd hab (lt_irrefl _)
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hle_j : g a' ≤ j := by
            rw [← hg_last]
            exact hg_m.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ a'.isLt))
          exact lt_of_le_of_lt hle_j hj_lt.1
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab
          have := Fin.lt_def.mp hab
          simp only [Fin.val_last, Fin.val_castSucc] at this
          omega
        · intro hab
          simp only [Fin.snoc_castSucc]
          exact hg_m (Fin.castSucc_lt_castSucc_iff.mp hab)
    · intro a b
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab; exact absurd hab (lt_irrefl _)
        · intro _
          simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last]
          have hle_j : f j ≤ f (g a') := by
            rw [← hg_last]
            exact hfg_m.antitone (Fin.le_def.mpr (Nat.le_of_lt_succ a'.isLt))
          exact lt_of_lt_of_le hj_lt.2 hle_j
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab
          have := Fin.lt_def.mp hab
          simp only [Fin.val_last, Fin.val_castSucc] at this
          omega
        · intro hab
          simp only [Function.comp_apply, Fin.snoc_castSucc]
          exact hfg_m (Fin.castSucc_lt_castSucc_iff.mp hab)
    · exact Fin.snoc_last (α := fun _ => Fin m) i g

private lemma erdos_szekeres_fin {a b : ℕ} (f : Fin (a * b + 1) → ℕ) (hf : Function.Injective f) :
    (∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ StrictMono (f ∘ g)) ∨
    (∃ g : Fin (b + 1) → Fin (a * b + 1), StrictMono g ∧ StrictAnti (f ∘ g)) := by
  by_cases ha : ∃ i : Fin (a * b + 1), a + 1 ≤ lisLen f i.val i.isLt
  · rcases ha with ⟨i, hi⟩
    obtain ⟨g, h1, h2, _⟩ := exists_inc_chain f a i hi
    exact Or.inl ⟨g, h1, h2⟩
  · by_cases hb : ∃ i : Fin (a * b + 1), b + 1 ≤ ldsLen f i.val i.isLt
    · rcases hb with ⟨i, hi⟩
      obtain ⟨g, h1, h2, _⟩ := exists_dec_chain f b i hi
      exact Or.inr ⟨g, h1, h2⟩
    · push Not at ha hb
      let φ : Fin (a * b + 1) → Fin a × Fin b := fun i =>
        (⟨lisLen f i.val i.isLt - 1, by have := ha i; have := lisLen_pos f i; omega⟩,
         ⟨ldsLen f i.val i.isLt - 1, by have := hb i; have := ldsLen_pos f i; omega⟩)
      have hinj : Function.Injective φ := by
        intro i j hij
        have h1 : lisLen f i.val i.isLt = lisLen f j.val j.isLt := by
          have := congrArg (fun p => p.1.val) hij
          have pi := lisLen_pos f i
          have pj := lisLen_pos f j
          dsimp [φ] at this
          omega
        have h2 : ldsLen f i.val i.isLt = ldsLen f j.val j.isLt := by
          have := congrArg (fun p => p.2.val) hij
          have pi := ldsLen_pos f i
          have pj := ldsLen_pos f j
          dsimp [φ] at this
          omega
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · rcases Nat.lt_or_gt_of_ne (fun h => hne (hf h)) with hfl | hfg
          · exact absurd h1 (ne_of_lt (lisLen_step f hlt hfl))
          · exact absurd h2 (ne_of_lt (ldsLen_step f hlt hfg))
        · rcases Nat.lt_or_gt_of_ne (fun h => hne (hf h.symm)) with hfl | hfg
          · exact absurd h1.symm (ne_of_lt (lisLen_step f hgt hfl))
          · exact absurd h2.symm (ne_of_lt (ldsLen_step f hgt hfg))
      have hcard := Fintype.card_le_of_injective φ hinj
      simp at hcard

private lemma exists_sorted_equiv {m : ℕ} (f : Fin m → ℕ) (hf : Function.Injective f) :
    ∃ e : Fin m ≃ Fin m, StrictMono (f ∘ e) := by
  let S : Finset ℕ := Finset.univ.image f
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let iso : Fin m ≃o S := S.orderIsoOfFin hcard
  have hmem : ∀ k : Fin m, ∃ j : Fin m, f j = (iso k).val := by
    intro k
    have h := (iso k).property
    rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose g hg using hmem
  have hg_inj : Function.Injective g := by
    intro a b hab
    apply iso.injective
    apply Subtype.ext
    rw [← hg a, ← hg b, hab]
  let e : Fin m ≃ Fin m := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨e, fun a b hab => ?_⟩
  change f (g a) < f (g b)
  rw [hg a, hg b]
  exact iso.strictMono hab

theorem BR.solution : Boundless.Problems.Zip.UpwardPlanarPageNumber.Lower := by
  let N : ℕ := 196
  let eV : NVert N ≃ Fin (Fintype.card (NVert N)) := Fintype.equivFin (NVert N)
  let M : ℕ := Fintype.card (NVert N)
  let G : Fin M → Fin M → Prop := fun i j => ngEdge (eV.symm i) (eV.symm j)
  refine ⟨M, G, ?_, ?_⟩
  · refine ⟨fun i => upPos (eV.symm i), ?_, ?_, ?_, ?_⟩
    · intro i j h
      exact eV.symm.injective (upPos_injective h)
    · intro i j h
      exact ngEdge_upward h
    · intro a b c d hab hcd hne z hz
      have hne' : (eV.symm a, eV.symm b) ≠ (eV.symm c, eV.symm d) := by
        intro h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact hne (Prod.ext (eV.symm.injective h1) (eV.symm.injective h2))
      rcases ng_upward_drawing.2.2.1 _ _ _ _ hab hcd hne' hz with ⟨w, hw1, hw2, rfl⟩
      refine ⟨eV w, ?_, ?_, by simp⟩
      · rcases hw1 with rfl | rfl
        · exact Or.inl (eV.apply_symm_apply a)
        · exact Or.inr (eV.apply_symm_apply b)
      · rcases hw2 with rfl | rfl
        · exact Or.inl (eV.apply_symm_apply c)
        · exact Or.inr (eV.apply_symm_apply d)
    · intro a b w hab hwa hwb
      exact ng_upward_drawing.2.2.2 _ _ _ hab
        (fun h => hwa (eV.symm.injective h))
        (fun h => hwb (eV.symm.injective h))
  · rintro ⟨σ0, col0, htop0, hcross0⟩
    let σ : NVert N → ℕ := fun v => (σ0 (eV v)).val
    let col : NVert N → NVert N → Fin 4 := fun u v => col0 (eV u) (eV v)
    have hσ_inj : Function.Injective σ := fun u v h =>
      eV.injective (σ0.injective (Fin.ext h))
    have htop : ∀ u v : NVert N, ngEdge u v → σ u < σ v := by
      intro u v huv
      have h : G (eV u) (eV v) := by simpa [G] using huv
      exact htop0 _ _ h
    have hcross : ∀ a b c d : NVert N, ngEdge a b → ngEdge c d → col a b = col c d →
        ¬ (σ a < σ c ∧ σ c < σ b ∧ σ b < σ d) := by
      intro a b c d hab hcd hcol hord
      have ha : G (eV a) (eV b) := by simpa [G] using hab
      have hc : G (eV c) (eV d) := by simpa [G] using hcd
      exact hcross0 _ _ _ _ ha hc hcol hord
    have hsep_consec : ∀ (lv rv lw rw : Fin N),
        65 ≤ lv.val → lv.val ≤ 130 → 65 ≤ rv.val → rv.val ≤ 130 →
        65 ≤ lw.val → lw.val ≤ 130 → 65 ≤ rw.val → rw.val ≤ 130 →
        lw.val + rw.val = lv.val + rv.val + 1 →
        σ (.grid lv rv) < σ (.grid lw rw) := by
      intro lv rv lw rw hlv1 hlv2 hrv1 hrv2 hlw1 hlw2 hrw1 hrw2 hlev
      have hdir : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 66 ∧ (rw.val = rv.val + j ∨ lw.val = lv.val + j) := by
        by_cases hr : rv.val < rw.val
        · exact ⟨rw.val - rv.val, by omega, by omega, Or.inl (by omega)⟩
        · exact ⟨lw.val - lv.val, by omega, by omega, Or.inr (by omega)⟩
      exact level_separation_induction hσ_inj htop hcross 66 (by omega)
        lv rv lw rw (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hlev hdir
    let vx : Fin 65 → NVert N := fun k => .grid ⟨129 - k.val, by omega⟩ ⟨65 + k.val, by omega⟩
    let vy : Fin 65 → NVert N := fun k => .grid ⟨129 - k.val, by omega⟩ ⟨66 + k.val, by omega⟩
    let vz : Fin 65 → NVert N := fun k => .grid ⟨130 - k.val, by omega⟩ ⟨66 + k.val, by omega⟩
    have hvx_inj : Function.Injective (fun k : Fin 65 => σ (vx k)) := by
      intro a b h
      have hv := hσ_inj h
      injection hv with hl _
      have := congrArg Fin.val hl
      dsimp at this
      exact Fin.ext (by omega)
    obtain ⟨es, hes_mono⟩ := exists_sorted_equiv (fun k : Fin 65 => σ (vx k)) hvx_inj
    let fy : Fin (4 * 16 + 1) → ℕ := fun t => σ (vy (es t))
    have hfy_inj : Function.Injective fy := by
      intro a b h
      have hv := hσ_inj h
      injection hv with _ hr
      have := congrArg Fin.val hr
      dsimp at this
      exact es.injective (Fin.ext (by omega))
    have hsep_xy : ∀ a b : Fin 65, σ (vx a) < σ (vy b) := by
      intro a b
      exact hsep_consec _ _ _ _ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have hsep_xz : ∀ a b : Fin 65, σ (vx a) < σ (vz b) := by
      intro a b
      have hmid : σ (vx a) < σ (vy b) := hsep_xy a b
      have h2 : σ (vy b) < σ (vz b) := hsep_consec _ _ _ _ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      exact lt_trans hmid h2
    have hsep_yz : ∀ a b : Fin 65, σ (vy a) < σ (vz b) := by
      intro a b
      exact hsep_consec _ _ _ _ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    rcases erdos_szekeres_fin fy hfy_inj with ⟨g₁, hg₁_m, hfy_m⟩ | ⟨g₁, hg₁_m, hfy_a⟩
    · exact no_five_twist_of_four_book hcross (w := fun i => vx (es (g₁ i)))
        (v := fun i => vy (es (g₁ i)))
        (fun i => by simp [vx, vy, ngEdge, ngEdgeB]; omega)
        (fun a b h => hes_mono (hg₁_m h)) hfy_m (hsep_xy _ _)
    · let fz : Fin (4 * 4 + 1) → ℕ := fun t => σ (vz (es (g₁ t)))
      have hfz_inj : Function.Injective fz := by
        intro a b h
        have hv := hσ_inj h
        injection hv with _ hr
        have := congrArg Fin.val hr
        dsimp at this
        exact hg₁_m.injective (es.injective (Fin.ext (by omega)))
      rcases erdos_szekeres_fin fz hfz_inj with ⟨g₂, hg₂_m, hfz_m⟩ | ⟨g₂, hg₂_m, hfz_a⟩
      · exact no_five_twist_of_four_book hcross (w := fun i => vx (es (g₁ (g₂ i))))
          (v := fun i => vz (es (g₁ (g₂ i))))
          (fun i => by simp [vx, vz, ngEdge, ngEdgeB]; omega)
          (fun a b h => hes_mono (hg₁_m (hg₂_m h))) hfz_m (hsep_xz _ _)
      · let rev : Fin 5 → Fin 5 := fun i => ⟨4 - i.val, by omega⟩
        exact no_five_twist_of_four_book hcross
          (w := fun i => vy (es (g₁ (g₂ (rev i)))))
          (v := fun i => vz (es (g₁ (g₂ (rev i)))))
          (fun i => by simp [vy, vz, ngEdge, ngEdgeB]; omega)
          (fun a b hab => hfy_a (hg₂_m (show rev b < rev a by simp [rev, Fin.lt_def]; omega)))
          (fun a b hab => hfz_a (show rev b < rev a by simp [rev, Fin.lt_def]; omega))
          (hsep_yz _ _)
