import Boundless.Problems.Curated.LorentzMirrorModel
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.SeparableMeasure

namespace LMMFullyOccupiedProof

open Boundless.Problems.Curated.LorentzMirrorModel
open MeasureTheory Set Finset

abbrev Coord := ℤ × ℤ
abbrev Bond := Coord × Bool

lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  match a with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

def toEven (a b : ℤ) : Coord := ((a + b) / 2, (a - b) / 2)

def siteOfBond (b : Bond) : Coord :=
  if b.2 then (b.1.1 + b.1.2 + 1, b.1.1 - b.1.2)
  else (b.1.1 + b.1.2 + 1, b.1.1 - b.1.2 + 1)

def bondOfSite (v : Coord) : Bond :=
  if (v.1 + v.2) % 2 = 0 then (((v.1 + v.2) / 2 - 1, (v.1 - v.2) / 2), false)
  else (((v.1 + v.2 - 1) / 2, (v.1 - v.2 - 1) / 2), true)

lemma bondOfSite_siteOfBond (b : Bond) : bondOfSite (siteOfBond b) = b := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv
  · dsimp only [siteOfBond, bondOfSite]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hpar
    · ext <;> simp <;> omega
    · omega
  · dsimp only [siteOfBond, bondOfSite]
    simp only [↓reduceIte]
    split_ifs with hpar
    · omega
    · ext <;> simp <;> omega

lemma siteOfBond_bondOfSite (v : Coord) : siteOfBond (bondOfSite v) = v := by
  rcases v with ⟨x, y⟩
  dsimp only [bondOfSite]
  split_ifs with hpar
  · dsimp only [siteOfBond]; simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> simp <;> omega
  · dsimp only [siteOfBond]; simp only [↓reduceIte]; ext <;> simp <;> omega

def siteEquiv : Bond ≃ Coord where
  toFun := siteOfBond
  invFun := bondOfSite
  left_inv := bondOfSite_siteOfBond
  right_inv := siteOfBond_bondOfSite

def cornerOf (v d : Coord) : Coord :=
  let x := v.1; let y := v.2
  if (x + y) % 2 = 0 then
    if (d.1 = 1 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2 = 1) then
      toEven (x - 1) (y - 1)
    else toEven x y
  else
    if (d.1 = 1 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2 = -1) then
      toEven (x - 1) y
    else toEven x (y - 1)

def isOpenPrimal (ω : Config) (b : Bond) : Prop :=
  if b.2 then ω (siteOfBond b) = 2 else ω (siteOfBond b) = 1

instance (ω : Config) (b : Bond) : Decidable (isOpenPrimal ω b) := by
  dsimp only [isOpenPrimal]
  infer_instance

def bondStart (b : Bond) : Coord := b.1

def bondEnd (b : Bond) : Coord :=
  if b.2 then (b.1.1, b.1.2 + 1) else (b.1.1 + 1, b.1.2)

def bondAdj (ω : Config) (u w : Coord) : Prop :=
  ∃ b : Bond, isOpenPrimal ω b ∧
    ((bondStart b = u ∧ bondEnd b = w) ∨ (bondStart b = w ∧ bondEnd b = u))

lemma isOpenPrimal_bondOfSite (ω : Config) (v : Coord) :
    isOpenPrimal ω (bondOfSite v) ↔
      if (v.1 + v.2) % 2 = 0 then ω v = 1 else ω v = 2 := by
  have hsite := siteOfBond_bondOfSite v
  have hb : (bondOfSite v).2 = decide ((v.1 + v.2) % 2 ≠ 0) := by
    dsimp only [bondOfSite]
    split_ifs with hp <;> simp [hp]
  by_cases hp : (v.1 + v.2) % 2 = 0 <;> simp [isOpenPrimal, hsite, hb, hp]

lemma cornerOf_even (x y : ℤ) (d : Coord) (hp : (x + y) % 2 = 0) :
    (d = (1, 0) → cornerOf (x, y) d = toEven (x - 1) (y - 1)) ∧
    (d = (0, 1) → cornerOf (x, y) d = toEven (x - 1) (y - 1)) ∧
    (d = (-1, 0) → cornerOf (x, y) d = toEven x y) ∧
    (d = (0, -1) → cornerOf (x, y) d = toEven x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [cornerOf, hp]

lemma cornerOf_odd (x y : ℤ) (d : Coord) (hp : (x + y) % 2 ≠ 0) :
    (d = (1, 0) → cornerOf (x, y) d = toEven (x - 1) y) ∧
    (d = (0, -1) → cornerOf (x, y) d = toEven (x - 1) y) ∧
    (d = (-1, 0) → cornerOf (x, y) d = toEven x (y - 1)) ∧
    (d = (0, 1) → cornerOf (x, y) d = toEven x (y - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [cornerOf, hp]

lemma bondStartEnd_even {x y : ℤ} (hp : (x + y) % 2 = 0) :
    bondStart (bondOfSite (x, y)) = toEven (x - 1) (y - 1) ∧
    bondEnd (bondOfSite (x, y)) = toEven x y := by
  dsimp only [bondStart, bondEnd, bondOfSite, toEven]
  simp only [hp, ↓reduceIte, Bool.false_eq_true]
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

lemma bondStartEnd_odd {x y : ℤ} (hp : (x + y) % 2 ≠ 0) :
    bondStart (bondOfSite (x, y)) = toEven (x - 1) y ∧
    bondEnd (bondOfSite (x, y)) = toEven x (y - 1) := by
  dsimp only [bondStart, bondEnd, bondOfSite, toEven]
  simp only [hp, ↓reduceIte]
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

lemma step_eq {ω : Config} {x y dx dy a b : ℤ} (nx ny : ℤ)
    (hm : reflect (ω (x, y)) (dx, dy) = (a, b)) (hx : x + a = nx) (hy : y + b = ny) :
    step ω ((x, y), (dx, dy)) = ((nx, ny), (a, b)) := by
  simp only [step, hm]; exact Prod.ext (Prod.ext hx hy) rfl

lemma cornerOf_step (ω : Config) (hnz : ∀ v : Coord, ω v ≠ 0) (v d : Coord)
    (hd : IsUnitDir d) :
    let s := step ω (v, d)
    IsUnitDir s.2 ∧
      (cornerOf s.1 s.2 = cornerOf v d ∨ bondAdj ω (cornerOf v d) (cornerOf s.1 s.2)) := by
  rcases v with ⟨x, y⟩
  dsimp only
  have hm : ω (x, y) = 1 ∨ ω (x, y) = 2 := by
    rcases fin3_cases (ω (x, y)) with h0 | h1 | h2
    · exact absurd h0 (hnz (x, y))
    · exact Or.inl h1
    · exact Or.inr h2
  have hs_dir : ∀ m, m = 1 ∨ m = 2 → IsUnitDir (reflect m d) := by
    intro m hm'
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hm' with rfl | rfl <;>
      simp [reflect, IsUnitDir]
  refine ⟨hs_dir (ω (x, y)) hm, ?_⟩
  by_cases hp : (x + y) % 2 = 0
  · have hbe := bondStartEnd_even hp
    rcases hm with hm | hm
    · right
      refine ⟨bondOfSite (x, y), (isOpenPrimal_bondOfSite ω (x, y)).mpr (by simp [hp, hm]), ?_⟩
      rcases hd with rfl | rfl | rfl | rfl
      · have hs := step_eq x (y + 1) (by simp [reflect, hm] : reflect (ω (x, y)) (1, 0) = (0, 1))
          (add_zero x) rfl
        rw [hs, (cornerOf_even x y (1, 0) hp).1 rfl,
          (cornerOf_odd x (y + 1) (0, 1) (by omega)).2.2.2 rfl, hbe.1, hbe.2]
        have hc : toEven x (y + 1 - 1) = toEven x y := by
          dsimp [toEven]
          exact Prod.ext (congrArg (· / 2) (by omega)) (congrArg (· / 2) (by omega))
        exact Or.inl ⟨rfl, hc.symm⟩
      · have hs := step_eq x (y - 1) (by simp [reflect, hm] : reflect (ω (x, y)) (-1, 0) = (0, -1))
          (add_zero x) (sub_eq_add_neg y 1).symm
        rw [hs, (cornerOf_even x y (-1, 0) hp).2.2.1 rfl,
          (cornerOf_odd x (y - 1) (0, -1) (by omega)).2.1 rfl, hbe.1, hbe.2]
        exact Or.inr ⟨rfl, rfl⟩
      · have hs := step_eq (x + 1) y (by simp [reflect, hm] : reflect (ω (x, y)) (0, 1) = (1, 0))
          rfl (add_zero y)
        rw [hs, (cornerOf_even x y (0, 1) hp).2.1 rfl,
          (cornerOf_odd (x + 1) y (1, 0) (by omega)).1 rfl, hbe.1, hbe.2]
        have hc : toEven (x + 1 - 1) y = toEven x y := by
          dsimp [toEven]
          exact Prod.ext (congrArg (· / 2) (by omega)) (congrArg (· / 2) (by omega))
        exact Or.inl ⟨rfl, hc.symm⟩
      · have hs := step_eq (x - 1) y (by simp [reflect, hm] : reflect (ω (x, y)) (0, -1) = (-1, 0))
          (sub_eq_add_neg x 1).symm (add_zero y)
        rw [hs, (cornerOf_even x y (0, -1) hp).2.2.2 rfl,
          (cornerOf_odd (x - 1) y (-1, 0) (by omega)).2.2.1 rfl, hbe.1, hbe.2]
        exact Or.inr ⟨rfl, rfl⟩
    · left
      rcases hd with rfl | rfl | rfl | rfl
      · have hs := step_eq x (y - 1) (by simp [reflect, hm] : reflect (ω (x, y)) (1, 0) = (0, -1))
          (add_zero x) (sub_eq_add_neg y 1).symm
        rw [hs, (cornerOf_even x y (1, 0) hp).1 rfl,
          (cornerOf_odd x (y - 1) (0, -1) (by omega)).2.1 rfl]
      · have hs := step_eq x (y + 1) (by simp [reflect, hm] : reflect (ω (x, y)) (-1, 0) = (0, 1))
          (add_zero x) rfl
        rw [hs, (cornerOf_even x y (-1, 0) hp).2.2.1 rfl,
          (cornerOf_odd x (y + 1) (0, 1) (by omega)).2.2.2 rfl]
        dsimp [toEven]; exact Prod.ext (congrArg (· / 2) (by omega)) (congrArg (· / 2) (by omega))
      · have hs := step_eq (x - 1) y (by simp [reflect, hm] : reflect (ω (x, y)) (0, 1) = (-1, 0))
          (sub_eq_add_neg x 1).symm (add_zero y)
        rw [hs, (cornerOf_even x y (0, 1) hp).2.1 rfl,
          (cornerOf_odd (x - 1) y (-1, 0) (by omega)).2.2.1 rfl]
      · have hs := step_eq (x + 1) y (by simp [reflect, hm] : reflect (ω (x, y)) (0, -1) = (1, 0))
          rfl (add_zero y)
        rw [hs, (cornerOf_even x y (0, -1) hp).2.2.2 rfl,
          (cornerOf_odd (x + 1) y (1, 0) (by omega)).1 rfl]
        dsimp [toEven]; exact Prod.ext (congrArg (· / 2) (by omega)) (congrArg (· / 2) (by omega))
  · have hbo := bondStartEnd_odd hp
    rcases hm with hm | hm
    · left
      rcases hd with rfl | rfl | rfl | rfl
      · have hs := step_eq x (y + 1) (by simp [reflect, hm] : reflect (ω (x, y)) (1, 0) = (0, 1))
          (add_zero x) rfl
        rw [hs, (cornerOf_odd x y (1, 0) hp).1 rfl,
          (cornerOf_even x (y + 1) (0, 1) (by omega)).2.1 rfl]
        dsimp [toEven]; exact Prod.ext (congrArg (· / 2) (by omega)) (congrArg (· / 2) (by omega))
      · have hs := step_eq x (y - 1) (by simp [reflect, hm] : reflect (ω (x, y)) (-1, 0) = (0, -1))
          (add_zero x) (sub_eq_add_neg y 1).symm
        rw [hs, (cornerOf_odd x y (-1, 0) hp).2.2.1 rfl,
          (cornerOf_even x (y - 1) (0, -1) (by omega)).2.2.2 rfl]
      · have hs := step_eq (x + 1) y (by simp [reflect, hm] : reflect (ω (x, y)) (0, 1) = (1, 0))
          rfl (add_zero y)
        rw [hs, (cornerOf_odd x y (0, 1) hp).2.2.2 rfl,
          (cornerOf_even (x + 1) y (1, 0) (by omega)).1 rfl]
        dsimp [toEven]; exact Prod.ext (congrArg (· / 2) (by omega)) (congrArg (· / 2) (by omega))
      · have hs := step_eq (x - 1) y (by simp [reflect, hm] : reflect (ω (x, y)) (0, -1) = (-1, 0))
          (sub_eq_add_neg x 1).symm (add_zero y)
        rw [hs, (cornerOf_odd x y (0, -1) hp).2.1 rfl,
          (cornerOf_even (x - 1) y (-1, 0) (by omega)).2.2.1 rfl]
    · right
      refine ⟨bondOfSite (x, y), (isOpenPrimal_bondOfSite ω (x, y)).mpr (by simp [hp, hm]), ?_⟩
      rcases hd with rfl | rfl | rfl | rfl
      · have hs := step_eq x (y - 1) (by simp [reflect, hm] : reflect (ω (x, y)) (1, 0) = (0, -1))
          (add_zero x) (sub_eq_add_neg y 1).symm
        rw [hs, (cornerOf_odd x y (1, 0) hp).1 rfl,
          (cornerOf_even x (y - 1) (0, -1) (by omega)).2.2.2 rfl, hbo.1, hbo.2]
        exact Or.inl ⟨rfl, rfl⟩
      · have hs := step_eq x (y + 1) (by simp [reflect, hm] : reflect (ω (x, y)) (-1, 0) = (0, 1))
          (add_zero x) rfl
        rw [hs, (cornerOf_odd x y (-1, 0) hp).2.2.1 rfl,
          (cornerOf_even x (y + 1) (0, 1) (by omega)).2.1 rfl, hbo.1, hbo.2]
        have hc : toEven (x - 1) (y + 1 - 1) = toEven (x - 1) y := by
          dsimp [toEven]; exact Prod.ext (congrArg (· / 2) (by omega)) (congrArg (· / 2) (by omega))
        exact Or.inr ⟨hc.symm, rfl⟩
      · have hs := step_eq (x - 1) y (by simp [reflect, hm] : reflect (ω (x, y)) (0, 1) = (-1, 0))
          (sub_eq_add_neg x 1).symm (add_zero y)
        rw [hs, (cornerOf_odd x y (0, 1) hp).2.2.2 rfl,
          (cornerOf_even (x - 1) y (-1, 0) (by omega)).2.2.1 rfl, hbo.1, hbo.2]
        exact Or.inr ⟨rfl, rfl⟩
      · have hs := step_eq (x + 1) y (by simp [reflect, hm] : reflect (ω (x, y)) (0, -1) = (1, 0))
          rfl (add_zero y)
        rw [hs, (cornerOf_odd x y (0, -1) hp).2.1 rfl,
          (cornerOf_even (x + 1) y (1, 0) (by omega)).1 rfl, hbo.1, hbo.2]
        have hc : toEven (x + 1 - 1) (y - 1) = toEven x (y - 1) := by
          dsimp [toEven]; exact Prod.ext (congrArg (· / 2) (by omega)) (congrArg (· / 2) (by omega))
        exact Or.inl ⟨rfl, hc.symm⟩

inductive Reach (ω : Config) : Coord → Coord → Prop where
  | refl (u : Coord) : Reach ω u u
  | step {u w z : Coord} : Reach ω u w → bondAdj ω w z → Reach ω u z

lemma cornerOf_iterate_reach (ω : Config) (hnz : ∀ v : Coord, ω v ≠ 0) (v d : Coord)
    (hd : IsUnitDir d) :
    ∀ n : ℕ, IsUnitDir ((step ω)^[n] (v, d)).2 ∧
      Reach ω (cornerOf v d) (cornerOf ((step ω)^[n] (v, d)).1 ((step ω)^[n] (v, d)).2) := by
  intro n
  induction n with
  | zero => exact ⟨hd, Reach.refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hdn, hrn⟩
    have hcs := cornerOf_step ω hnz ((step ω)^[n] (v, d)).1 ((step ω)^[n] (v, d)).2 hdn
    refine ⟨hcs.1, ?_⟩
    rcases hcs.2 with heq | hadj
    · rwa [heq]
    · exact Reach.step hrn hadj

lemma reflect_involution (m : Fin 3) (hm : m ≠ 0) (d : Coord) :
    reflect m (reflect m d) = d := by
  rcases fin3_cases m with rfl | rfl | rfl
  · exact absurd rfl hm
  · simp [reflect]
  · simp [reflect]

lemma step_injOn (ω : Config) (hnz : ∀ v : Coord, ω v ≠ 0)
    {s₁ s₂ : Coord × Coord} (hs : step ω s₁ = step ω s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨v₁, d₁⟩
  rcases s₂ with ⟨v₂, d₂⟩
  simp only [step, Prod.mk.injEq] at hs
  have hv : v₁ = v₂ := by
    have h1 : (v₁ + reflect (ω v₁) d₁).1 = (v₂ + reflect (ω v₂) d₂).1 ∧
        (v₁ + reflect (ω v₁) d₁).2 = (v₂ + reflect (ω v₂) d₂).2 :=
      ⟨congrArg Prod.fst hs.1, congrArg Prod.snd hs.1⟩
    rw [hs.2] at h1
    simp only [Prod.fst_add, Prod.snd_add] at h1
    exact Prod.ext (by omega) (by omega)
  subst hv
  have hd : d₁ = d₂ := by
    have h2 := congrArg (reflect (ω v₁)) hs.2
    rwa [reflect_involution (ω v₁) (hnz v₁), reflect_involution (ω v₁) (hnz v₁)] at h2
  exact Prod.ext rfl hd

def unitDirsFin : Finset Coord := {(1, 0), (-1, 0), (0, 1), (0, -1)}

def statesAroundCorner (u : Coord) : Finset (Coord × Coord) :=
  let a := u.1 + u.2; let b := u.1 - u.2
  ({(a, b), (a + 1, b), (a, b + 1), (a + 1, b + 1)} : Finset Coord) ×ˢ unitDirsFin

lemma mem_statesAroundCorner (v d : Coord) (hd : IsUnitDir d) :
    (v, d) ∈ statesAroundCorner (cornerOf v d) := by
  have hd_mem : d ∈ unitDirsFin := by
    rcases hd with rfl | rfl | rfl | rfl <;> simp [unitDirsFin]
  refine Finset.mem_product.mpr ⟨?_, hd_mem⟩
  rcases v with ⟨x, y⟩
  simp only [cornerOf, toEven]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega

lemma finite_orbit_periodic {α : Type} (f : α → α) (hf : Function.Injective f) (x : α)
    (hfin : (Set.range fun n : ℕ => f^[n] x).Finite) :
    ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
  classical
  let S := hfin.toFinset
  have hmaps : ∀ n ∈ Finset.range (S.card + 1), f^[n] x ∈ S := fun n _ =>
    hfin.mem_toFinset.mpr ⟨n, rfl⟩
  obtain ⟨i, _, j, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : S.card < (Finset.range (S.card + 1)).card) hmaps
  have iter_per : ∀ a b : ℕ, a < b → f^[a] x = f^[b] x → ∃ n : ℕ, 0 < n ∧ f^[n] x = x :=
    fun a b hab he => ⟨b - a, Nat.sub_pos_of_lt hab, Function.Injective.iterate hf a (by
      rw [← Function.iterate_add_apply f a (b - a) x, Nat.add_sub_cancel' hab.le, he.symm])⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact iter_per i j hij heq
  · exact iter_per j i hji heq.symm

lemma allTrajectoriesFinite_of_finite_comp (ω : Config) (hnz : ∀ v : Coord, ω v ≠ 0)
    (hfin : ∀ u : Coord, {w : Coord | Reach ω u w}.Finite) :
    AllTrajectoriesFinite ω := by
  intro v d hd
  let K : Set Coord := {w | Reach ω (cornerOf v d) w}
  have hK : K.Finite := hfin (cornerOf v d)
  let S : Set (Coord × Coord) := ⋃ u ∈ K, (statesAroundCorner u : Set (Coord × Coord))
  have hS : S.Finite := hK.biUnion fun u _ => (statesAroundCorner u).finite_toSet
  have hsub : (Set.range fun n : ℕ => (step ω)^[n] (v, d)) ⊆ S := by
    rintro s ⟨n, rfl⟩
    have hcr := cornerOf_iterate_reach ω hnz v d hd n
    refine Set.mem_iUnion.mpr ⟨cornerOf ((step ω)^[n] (v, d)).1 ((step ω)^[n] (v, d)).2,
      Set.mem_iUnion.mpr ⟨hcr.2, Finset.mem_coe.mpr (mem_statesAroundCorner _ _ hcr.1)⟩⟩
  have hinj : Function.Injective (step ω) := fun _ _ h => step_injOn ω hnz h
  exact finite_orbit_periodic (step ω) hinj (v, d) (hS.subset hsub)

section ProbabilityFoundation

lemma weight_half_one : weight (1 / 2) 1 = ENNReal.ofReal (1 / 2) := by
  simp [weight]

lemma weight_half_two : weight (1 / 2) 2 = ENNReal.ofReal (1 / 2) := by
  simp [weight]

lemma weight_half_ne_zero (a : Fin 3) (ha : a ≠ 0) :
    weight (1 / 2) a = ENNReal.ofReal (1 / 2) := by
  rcases fin3_cases a with rfl | rfl | rfl
  · exact absurd rfl ha
  · exact weight_half_one
  · exact weight_half_two

lemma ae_nonzero {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) :
    ∀ᵐ ω ∂μ, ∀ v : Coord, ω v ≠ 0 := by
  rw [ae_iff]
  have hsub : {ω : Config | ¬ ∀ v : Coord, ω v ≠ 0} = ⋃ v : Coord, {ω : Config | ω v = 0} := by
    ext ω; simp
  rw [hsub, measure_iUnion_null_iff]
  intro v
  have hsing : {ω : Config | ω v = 0} = {ω : Config | ∀ u ∈ ({v} : Finset Coord), ω u = 0} := by
    ext ω; simp
  rw [hsing, hμ.2 {v} (fun _ => 0)]
  simp [weight]

def mapCfg (e : Coord ≃ Coord) (σ : Equiv.Perm (Fin 3)) (ω : Config) : Config :=
  fun v => σ (ω (e v))

lemma measurable_mapCfg (e : Coord ≃ Coord) (σ : Equiv.Perm (Fin 3)) :
    Measurable (mapCfg e σ) := by
  rw [measurable_pi_iff]
  intro v
  exact (measurable_of_countable σ).comp (measurable_pi_apply (e v))

lemma map_config_eq_self {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (e : Coord ≃ Coord) (σ : Equiv.Perm (Fin 3)) (hσ0 : σ 0 = 0) :
    μ.map (mapCfg e σ) = μ := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hm : Measurable (mapCfg e σ) := measurable_mapCfg e σ
  refine ext_of_generate_finite (measurableCylinders fun _ : Coord => Fin 3)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro t ht
    rw [Measure.map_apply hm (MeasurableSet.of_mem_measurableCylinders ht)]
    rw [measurableCylinders.eq_cylinder ht]
    let s := measurableCylinders.finset ht
    let S := measurableCylinders.set ht
    let Sfin : Finset (∀ v : s, Fin 3) := Finset.univ.filter fun a => a ∈ S
    have hcyl : cylinder s S = ⋃ a ∈ Sfin, {ω : Config | ∀ v : Coord, (hv : v ∈ s) →
        ω v = a ⟨v, hv⟩} := by
      ext ω
      simp only [mem_cylinder, Set.mem_iUnion, Set.mem_ofPred_eq, Sfin, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hS
        exact ⟨s.restrict ω, hS, fun _ _ => rfl⟩
      · rintro ⟨a, haS, heq⟩
        have hrestrict : s.restrict ω = a := funext fun v => heq v.1 v.2
        rwa [hrestrict]
    have hdisj : (Sfin : Set (∀ v : s, Fin 3)).PairwiseDisjoint
        fun a => {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} := by
      intro a₁ _ a₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 =>
        hne (funext fun v => (h1 v.1 v.2).symm.trans (h2 v.1 v.2))
    have hmeas_piece : ∀ a : ∀ v : s, Fin 3,
        MeasurableSet {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} := fun a => by
      have heq : {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} =
          ⋂ v : s, (fun ω : Config => ω v.1) ⁻¹' {a v} := by
        ext ω; simp [Subtype.forall]
      rw [heq]
      exact MeasurableSet.iInter fun v => (measurableSet_singleton _).preimage
        (measurable_pi_apply v.1)
    have hpre_piece : ∀ a : ∀ v : s, Fin 3,
        μ ((mapCfg e σ) ⁻¹' {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) =
        μ {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} := fun a => by
      let f_right : Coord → Fin 3 := fun v => if hv : v ∈ s then a ⟨v, hv⟩ else 0
      let f_left : Coord → Fin 3 := fun u => σ.symm (f_right (e.symm u))
      have hr_set : {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} =
          {ω : Config | ∀ v ∈ s, ω v = f_right v} := by
        ext ω
        simp only [Set.mem_ofPred_eq, f_right]
        exact ⟨fun h v hv => by simp [hv, h v hv], fun h v hv => by simpa [hv] using h v hv⟩
      have hl_set : (mapCfg e σ) ⁻¹'
          {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} =
          {ω : Config | ∀ u ∈ s.image e, ω u = f_left u} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_image, mapCfg, f_left, f_right]
        constructor
        · rintro h u ⟨v, hv, rfl⟩
          rw [Equiv.symm_apply_apply]
          simp only [hv, ↓reduceDIte]
          exact (Equiv.eq_symm_apply σ).mpr (h v hv)
        · intro h v hv
          have h1 := h (e v) ⟨v, hv, rfl⟩
          rw [Equiv.symm_apply_apply] at h1
          simp only [hv, ↓reduceDIte] at h1
          exact (Equiv.eq_symm_apply σ).mp h1
      rw [hl_set, hr_set, hμ.2 (s.image e) f_left, hμ.2 s f_right]
      rw [Finset.prod_image (fun x _ y _ h => e.injective h)]
      refine Finset.prod_congr rfl fun v hv => ?_
      simp only [f_left, f_right, Equiv.symm_apply_apply, hv, ↓reduceDIte]
      have h0 : σ.symm (a ⟨v, hv⟩) = 0 ↔ a ⟨v, hv⟩ = 0 := by
        constructor
        · intro h; calc a ⟨v, hv⟩ = σ (σ.symm (a ⟨v, hv⟩)) := (σ.apply_symm_apply _).symm
            _ = σ 0 := by rw [h]
            _ = 0 := hσ0
        · intro h; rw [h]; exact (Equiv.symm_apply_eq σ).mpr hσ0.symm
      by_cases ha0 : a ⟨v, hv⟩ = 0
      · have hs0 : σ.symm (a ⟨v, hv⟩) = 0 := h0.mpr ha0
        rw [hs0, ha0]
      · rw [weight_half_ne_zero _ (fun h => ha0 (h0.mp h)), weight_half_ne_zero _ ha0]
    rw [hcyl, Set.preimage_iUnion₂]
    have hdisj_pre : (Sfin : Set (∀ v : s, Fin 3)).PairwiseDisjoint (fun a =>
        (mapCfg e σ) ⁻¹' {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) :=
      fun a₁ ha1 a₂ ha2 hne => (hdisj ha1 ha2 hne).preimage (mapCfg e σ)
    rw [measure_biUnion_finset hdisj_pre fun a _ => (hmeas_piece a).preimage hm]
    rw [measure_biUnion_finset hdisj fun a _ => hmeas_piece a]
    exact Finset.sum_congr rfl fun a _ => hpre_piece a
  · rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]

def swap12 : Equiv.Perm (Fin 3) where
  toFun a := if a = 1 then 2 else if a = 2 then 1 else 0
  invFun a := if a = 1 then 2 else if a = 2 then 1 else 0
  left_inv a := by rcases fin3_cases a with rfl | rfl | rfl <;> rfl
  right_inv a := by rcases fin3_cases a with rfl | rfl | rfl <;> rfl

lemma swap12_zero : swap12 0 = 0 := rfl

def transSiteEquiv (dx dy : ℤ) : Coord ≃ Coord where
  toFun v := (v.1 + dx + dy, v.2 + dx - dy)
  invFun v := (v.1 - dx - dy, v.2 - dx + dy)
  left_inv v := by ext <;> simp <;> omega
  right_inv v := by ext <;> simp <;> omega

def transBond (dx dy : ℤ) (b : Bond) : Bond :=
  ((b.1.1 + dx, b.1.2 + dy), b.2)

lemma siteOfBond_transBond (dx dy : ℤ) (b : Bond) :
    siteOfBond (transBond dx dy b) = transSiteEquiv dx dy (siteOfBond b) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv <;> (dsimp only [siteOfBond, transBond, transSiteEquiv]; ext <;> simp <;> omega)

def transCfg (dx dy : ℤ) : Config → Config :=
  mapCfg (transSiteEquiv dx dy) (Equiv.refl (Fin 3))

lemma isOpenPrimal_transCfg (dx dy : ℤ) (ω : Config) (b : Bond) :
    isOpenPrimal (transCfg dx dy ω) b ↔ isOpenPrimal ω (transBond dx dy b) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv <;> simp only [isOpenPrimal, transCfg, mapCfg, Equiv.refl_apply, ← siteOfBond_transBond,
    transBond, Bool.false_eq_true, ↓reduceIte]

def rot90SiteEquiv : Coord ≃ Coord where
  toFun v := (v.2, 1 - v.1)
  invFun v := (1 - v.2, v.1)
  left_inv v := by dsimp only; ext <;> omega
  right_inv v := by dsimp only; ext <;> omega

def rot90Pt (u : Coord) : Coord := (-u.2, u.1)

def rot90Bond (b : Bond) : Bond :=
  if b.2 then ((-b.1.2 - 1, b.1.1), false) else ((-b.1.2, b.1.1), true)

lemma siteOfBond_rot90Bond (b : Bond) :
    siteOfBond (rot90Bond b) = rot90SiteEquiv (siteOfBond b) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv <;> (dsimp only [siteOfBond, rot90Bond, rot90SiteEquiv]; ext <;> simp <;> omega)

def rotCfg : Config → Config :=
  mapCfg rot90SiteEquiv swap12

lemma isOpenPrimal_rotCfg (ω : Config) (b : Bond) :
    isOpenPrimal (rotCfg ω) b ↔ isOpenPrimal ω (rot90Bond b) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv
  · simp only [isOpenPrimal, rotCfg, mapCfg, Bool.false_eq_true, ↓reduceIte,
      ← siteOfBond_rot90Bond]
    have hb : rot90Bond ((i, j), false) = ((-j, i), true) := rfl
    rw [hb]
    simp only [↓reduceIte]
    rcases fin3_cases (ω (siteOfBond ((-j, i), true))) with h | h | h <;> simp [swap12, h]
  · simp only [isOpenPrimal, rotCfg, mapCfg, ↓reduceIte, ← siteOfBond_rot90Bond]
    have hb : rot90Bond ((i, j), true) = ((-j - 1, i), false) := rfl
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases fin3_cases (ω (siteOfBond ((-j - 1, i), false))) with h | h | h <;> simp [swap12, h]

def dualSiteEquiv : Coord ≃ Coord where
  toFun v := (v.1 + 1, v.2)
  invFun v := (v.1 - 1, v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

def dualShiftCfg : Config → Config :=
  mapCfg dualSiteEquiv (Equiv.refl (Fin 3))

def dualCrossBond (b : Bond) : Bond :=
  if b.2 then ((b.1.1, b.1.2 + 1), false) else ((b.1.1 + 1, b.1.2), true)

lemma siteOfBond_dualCrossBond (b : Bond) :
    siteOfBond (dualCrossBond b) = dualSiteEquiv (siteOfBond b) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv <;> (dsimp only [siteOfBond, dualCrossBond, dualSiteEquiv]; ext <;> simp <;> omega)

lemma isOpenPrimal_dualShiftCfg (ω : Config) (hnz : ∀ v : Coord, ω v ≠ 0) (b : Bond) :
    isOpenPrimal (dualShiftCfg ω) b ↔ ¬ isOpenPrimal ω (dualCrossBond b) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv
  · simp only [isOpenPrimal, dualShiftCfg, mapCfg, Equiv.refl_apply, Bool.false_eq_true,
      ↓reduceIte, ← siteOfBond_dualCrossBond]
    have hb : dualCrossBond ((i, j), false) = ((i + 1, j), true) := rfl
    rw [hb]
    simp only [↓reduceIte]
    have hn := hnz (siteOfBond ((i + 1, j), true))
    rcases fin3_cases (ω (siteOfBond ((i + 1, j), true))) with h | h | h
    · exact absurd h hn
    · simp [h]
    · simp [h]
  · simp only [isOpenPrimal, dualShiftCfg, mapCfg, Equiv.refl_apply, ↓reduceIte,
      ← siteOfBond_dualCrossBond]
    have hb : dualCrossBond ((i, j), true) = ((i, j + 1), false) := rfl
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn := hnz (siteOfBond ((i, j + 1), false))
    rcases fin3_cases (ω (siteOfBond ((i, j + 1), false))) with h | h | h
    · exact absurd h hn
    · simp [h]
    · simp [h]

lemma measurable_mask_indep {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (F : Finset Coord) (a₀ : Coord → Fin 3) (E : Set Config) (hEm : MeasurableSet E)
    (hE_out : ∀ ω₁ ω₂ : Config, (∀ v ∉ F, ω₁ v = ω₂ v) → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    μ (E ∩ {ω : Config | ∀ v ∈ F, ω v = a₀ v}) =
      μ E * μ {ω : Config | ∀ v ∈ F, ω v = a₀ v} := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.1
  let cyl : Set Config := {ω : Config | ∀ v ∈ F, ω v = a₀ v}
  let mask : Config → Config := fun ω v => if v ∈ F then 0 else ω v
  have hmask_m : Measurable mask := by
    rw [measurable_pi_iff]
    intro v
    by_cases hv : v ∈ F
    · have hf : (fun ω => mask ω v) = fun _ => 0 := by ext ω; simp [mask, hv]
      rw [hf]; exact measurable_const
    · have hf : (fun ω => mask ω v) = fun ω => ω v := by ext ω; simp [mask, hv]
      rw [hf]; exact measurable_pi_apply v
  have hcyl_m : MeasurableSet cyl := by
    have heq : cyl = ⋂ v ∈ F, (fun ω : Config => ω v) ⁻¹' {a₀ v} := by
      ext ω; simp [cyl]
    rw [heq]
    exact Finset.measurableSet_biInter F fun v _ =>
      (measurableSet_singleton _).preimage (measurable_pi_apply v)
  have hpreE : mask ⁻¹' E = E := by
    ext ω
    exact hE_out (mask ω) ω fun v hv => by simp [mask, hv]
  have hmap_eq : (μ.restrict cyl).map mask = (μ cyl) • (μ.map mask) := by
    have hfin_r : IsFiniteMeasure (μ.restrict cyl) := inferInstance
    refine ext_of_generate_finite (measurableCylinders fun _ : Coord => Fin 3)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro t ht
      have htm := MeasurableSet.of_mem_measurableCylinders ht
      rw [Measure.map_apply hmask_m htm, Measure.restrict_apply (htm.preimage hmask_m)]
      rw [smul_apply, smul_eq_mul, Measure.map_apply hmask_m htm]
      rw [measurableCylinders.eq_cylinder ht]
      let s := measurableCylinders.finset ht
      let S := measurableCylinders.set ht
      let Sfin : Finset (∀ v : s, Fin 3) := Finset.univ.filter fun a => a ∈ S
      have hcyl_eq : cylinder s S = ⋃ a ∈ Sfin, {ω : Config | ∀ v : Coord, (hv : v ∈ s) →
          ω v = a ⟨v, hv⟩} := by
        ext ω
        simp only [mem_cylinder, Set.mem_iUnion, Set.mem_ofPred_eq, Sfin, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hS; exact ⟨s.restrict ω, hS, fun _ _ => rfl⟩
        · rintro ⟨a, haS, heq⟩
          have hr : s.restrict ω = a := funext fun v => heq v.1 v.2
          rwa [hr]
      have hdisj : (Sfin : Set (∀ v : s, Fin 3)).PairwiseDisjoint
          fun a => {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} := by
        intro a₁ _ a₂ _ hne
        exact Set.disjoint_left.mpr fun ω h1 h2 =>
          hne (funext fun v => (h1 v.1 v.2).symm.trans (h2 v.1 v.2))
      have hmeas_piece : ∀ a : ∀ v : s, Fin 3,
          MeasurableSet {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} := fun a => by
        have heq : {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} =
            ⋂ v : s, (fun ω : Config => ω v.1) ⁻¹' {a v} := by
          ext ω; simp [Subtype.forall]
        rw [heq]
        exact MeasurableSet.iInter fun v => (measurableSet_singleton _).preimage
          (measurable_pi_apply v.1)
      have hpiece : ∀ a : ∀ v : s, Fin 3,
          μ ((mask ⁻¹' {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) ∩ cyl) =
          μ cyl * μ (mask ⁻¹' {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) :=
        fun a => by
          by_cases h0 : ∀ v : Coord, (hv : v ∈ s) → v ∈ F → a ⟨v, hv⟩ = 0
          · let g : Coord → Fin 3 := fun v => if hv : v ∈ s then a ⟨v, hv⟩ else 0
            let h : Coord → Fin 3 := fun v => if v ∈ F then a₀ v else g v
            have hmask_eq : mask ⁻¹'
                {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩} =
                {ω : Config | ∀ v ∈ s \ F, ω v = g v} := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_sdiff, mask, g]
              constructor
              · intro hw v ⟨hvs, hvF⟩
                have := hw v hvs
                simpa only [hvF, ↓reduceIte, hvs, ↓reduceDIte] using this
              · intro hw v hvs
                by_cases hvF : v ∈ F
                · simp only [hvF, ↓reduceIte, h0 v hvs hvF]
                · simpa only [hvF, ↓reduceIte, hvs, ↓reduceDIte] using hw v ⟨hvs, hvF⟩
            have hinter_eq : (mask ⁻¹'
                {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) ∩ cyl =
                {ω : Config | ∀ v ∈ F ∪ (s \ F), ω v = h v} := by
              rw [hmask_eq]
              ext ω
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union,
                Finset.mem_sdiff, cyl, h]
              constructor
              · rintro ⟨hsF, hF⟩ v (hvF | ⟨hvs, hvF⟩)
                · simp [hvF, hF v hvF]
                · simp [hvF, hsF v ⟨hvs, hvF⟩]
              · intro hall
                refine ⟨fun v ⟨hvs, hvF⟩ => ?_, fun v hvF => ?_⟩
                · simpa [hvF] using hall v (Or.inr ⟨hvs, hvF⟩)
                · simpa [hvF] using hall v (Or.inl hvF)
            rw [hinter_eq, hmask_eq, hμ.2 (F ∪ (s \ F)) h, hμ.2 F a₀, hμ.2 (s \ F) g]
            rw [Finset.prod_union disjoint_sdiff_self_right]
            congr 1
            · refine Finset.prod_congr rfl fun v hv => ?_; simp [h, hv]
            · refine Finset.prod_congr rfl fun v hv => ?_
              simp [h, (Finset.mem_sdiff.mp hv).2]
          · push Not at h0
            rcases h0 with ⟨v, hvs, hvF, hne⟩
            have hemp' : mask ⁻¹' {ω : Config | ∀ w : Coord, (hw : w ∈ s) → ω w = a ⟨w, hw⟩} =
                ∅ := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro hw
              have := hw v hvs
              simp only [mask, hvF, ↓reduceIte] at this
              exact hne this.symm
            rw [hemp', Set.empty_inter, measure_empty, mul_zero]
      rw [hcyl_eq, Set.preimage_iUnion₂]
      have hdisj_pre : (Sfin : Set (∀ v : s, Fin 3)).PairwiseDisjoint (fun a =>
          mask ⁻¹' {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) :=
        fun a₁ ha1 a₂ ha2 hne => (hdisj ha1 ha2 hne).preimage mask
      have hdisj_inter : (Sfin : Set (∀ v : s, Fin 3)).PairwiseDisjoint (fun a =>
          (mask ⁻¹' {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) ∩ cyl) :=
        fun a₁ ha1 a₂ ha2 hne => ((hdisj_pre ha1 ha2 hne).mono inter_subset_left inter_subset_left)
      have hinter_union : (⋃ a ∈ Sfin, mask ⁻¹'
          {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) ∩ cyl =
          ⋃ a ∈ Sfin, (mask ⁻¹'
            {ω : Config | ∀ v : Coord, (hv : v ∈ s) → ω v = a ⟨v, hv⟩}) ∩ cyl := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        exact ⟨fun ⟨⟨a, ha, hmem⟩, hc⟩ => ⟨a, ha, hmem, hc⟩,
          fun ⟨a, ha, hmem, hc⟩ => ⟨⟨a, ha, hmem⟩, hc⟩⟩
      rw [hinter_union]
      rw [measure_biUnion_finset hdisj_inter fun a _ =>
        ((hmeas_piece a).preimage hmask_m).inter hcyl_m]
      rw [measure_biUnion_finset hdisj_pre fun a _ => (hmeas_piece a).preimage hmask_m]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => hpiece a
    · simp only [Measure.map_apply hmask_m MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_apply, smul_eq_mul,
        measure_univ, mul_one]
  have h1 := congrArg (fun m : Measure Config => m E) hmap_eq
  rw [Measure.map_apply hmask_m hEm, hpreE, Measure.restrict_apply hEm, smul_apply,
    smul_eq_mul, Measure.map_apply hmask_m hEm, hpreE, mul_comm] at h1
  exact h1

lemma measurableSet_finset_dep {P : Config → Prop} (B : Finset Coord)
    (hdep : ∀ ω₁ ω₂ : Config, (∀ v ∈ B, ω₁ v = ω₂ v) → (P ω₁ ↔ P ω₂)) :
    MeasurableSet {ω : Config | P ω} := by
  classical
  let A : Finset (∀ v : B, Fin 3) := Finset.univ.filter fun a =>
    P fun v => if hv : v ∈ B then a ⟨v, hv⟩ else 0
  have heq : {ω : Config | P ω} = ⋃ a ∈ A,
      ⋂ v : B, (fun ω : Config => ω v.1) ⁻¹' {a v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hP
      refine ⟨fun v => ω v.1, ?_, fun v => rfl⟩
      exact (hdep _ ω fun v hv => by simp [hv]).mpr hP
    · rintro ⟨a, haP, heq'⟩
      exact (hdep ω _ fun v hv => by simpa [hv] using heq' ⟨v, hv⟩).mpr haP
  rw [heq]
  exact Finset.measurableSet_biUnion A fun a _ =>
    MeasurableSet.iInter fun v => (measurableSet_singleton _).preimage (measurable_pi_apply v.1)

end ProbabilityFoundation

section ZeroOneAndFKG

open scoped symmDiff

lemma measurableCylinders_isSetAlgebra :
    IsSetAlgebra (measurableCylinders fun _ : Coord => Fin 3) where
  empty_mem := empty_mem_measurableCylinders _
  compl_mem _ hs := compl_mem_measurableCylinders hs
  union_mem _ _ hs ht := union_mem_measurableCylinders hs ht

lemma cylinder_depends_on_finset (t : Set Config)
    (ht : t ∈ measurableCylinders fun _ : Coord => Fin 3) :
    ∀ ω₁ ω₂ : Config, (∀ v ∈ measurableCylinders.finset ht, ω₁ v = ω₂ v) →
      (ω₁ ∈ t ↔ ω₂ ∈ t) := by
  intro ω₁ ω₂ heq
  rw [measurableCylinders.eq_cylinder ht]
  simp only [mem_cylinder]
  have hr : (measurableCylinders.finset ht).restrict ω₁ =
      (measurableCylinders.finset ht).restrict ω₂ :=
    funext fun v => heq v.1 v.2
  rw [hr]

lemma measure_cylinder_inter_disjoint {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (s₁ s₂ : Finset Coord) (t₁ t₂ : Set Config)
    (_ht1m : MeasurableSet t₁) (ht2m : MeasurableSet t₂)
    (hd1 : ∀ ω₁ ω₂ : Config, (∀ v ∈ s₁, ω₁ v = ω₂ v) → (ω₁ ∈ t₁ ↔ ω₂ ∈ t₁))
    (hd2 : ∀ ω₁ ω₂ : Config, (∀ v ∈ s₂, ω₁ v = ω₂ v) → (ω₁ ∈ t₂ ↔ ω₂ ∈ t₂))
    (hdisj : Disjoint s₁ s₂) :
    μ (t₁ ∩ t₂) = μ t₁ * μ t₂ := by
  classical
  let A : Finset (∀ v : s₁, Fin 3) := Finset.univ.filter fun a =>
    (fun v => if hv : v ∈ s₁ then a ⟨v, hv⟩ else 0) ∈ t₁
  let cyl : (∀ v : s₁, Fin 3) → Set Config := fun a =>
    {ω : Config | ∀ v ∈ s₁, ω v = if hv : v ∈ s₁ then a ⟨v, hv⟩ else 0}
  have ht1_eq : t₁ = ⋃ a ∈ A, cyl a := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A, cyl, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h1
      refine ⟨s₁.restrict ω, ?_, fun v hv => by simp [hv]⟩
      exact (hd1 _ ω fun v hv => by simp [hv]).mpr h1
    · rintro ⟨a, ha, heq⟩
      exact (hd1 ω _ fun v hv => by simpa [hv] using heq v hv).mpr ha
  have hdisj_c : (A : Set (∀ v : s₁, Fin 3)).PairwiseDisjoint cyl := by
    intro a₁ _ a₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 => hne (funext fun v => by
      have e1 := h1 v.1 v.2; have e2 := h2 v.1 v.2
      simp only [v.2, ↓reduceDIte] at e1 e2
      exact e1.symm.trans e2)
  have hmc : ∀ a : ∀ v : s₁, Fin 3, MeasurableSet (cyl a) := fun a => by
    have heq : cyl a = ⋂ v : s₁, (fun ω : Config => ω v.1) ⁻¹' {a v} := by
      ext ω
      simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h v => by simpa [v.2] using h v.1 v.2, fun h v hv => by simp [hv, h ⟨v, hv⟩]⟩
    rw [heq]
    exact MeasurableSet.iInter fun v => (measurableSet_singleton _).preimage
      (measurable_pi_apply v.1)
  have ht2_out : ∀ ω₁ ω₂ : Config, (∀ v ∉ s₁, ω₁ v = ω₂ v) → (ω₁ ∈ t₂ ↔ ω₂ ∈ t₂) := by
    intro ω₁ ω₂ h
    exact hd2 ω₁ ω₂ fun v hv => h v (Finset.disjoint_right.mp hdisj hv)
  have hinter : t₁ ∩ t₂ = ⋃ a ∈ A, t₂ ∩ cyl a := by
    rw [ht1_eq]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨⟨a, ha, h⟩, h2⟩ => ⟨a, ha, h2, h⟩,
      fun ⟨a, ha, h2, h⟩ => ⟨⟨a, ha, h⟩, h2⟩⟩
  have hdisj_i : (A : Set (∀ v : s₁, Fin 3)).PairwiseDisjoint fun a => t₂ ∩ cyl a :=
    fun a₁ ha1 a₂ ha2 hne => (hdisj_c ha1 ha2 hne).mono inter_subset_right inter_subset_right
  rw [hinter, measure_biUnion_finset hdisj_i fun a _ => ht2m.inter (hmc a)]
  have hterm : ∀ a ∈ A, μ (t₂ ∩ cyl a) = μ t₂ * μ (cyl a) := fun a _ =>
    measurable_mask_indep hμ s₁ _ t₂ ht2m ht2_out
  have hsum := Finset.sum_congr rfl hterm
  rw [hsum, ← Finset.mul_sum, mul_comm]
  congr 1
  rw [ht1_eq, measure_biUnion_finset hdisj_c fun a _ => hmc a]

lemma zero_one_of_trans_invariant {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    {E : Set Config} (hEm : MeasurableSet E)
    (htrans : ∀ dx : ℤ, transCfg dx 0 ⁻¹' E = E) :
    μ E = 0 ∨ μ E = 1 := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hdense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
    measurableCylinders_isSetAlgebra generateFrom_measurableCylinders.symm
  have hmul_eq : (μ E).toReal = (μ E).toReal * (μ E).toReal := by
    refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε => ?_
    all_goals
      obtain ⟨t, ht_cyl, hlt⟩ := hdense.approx E hEm (measure_ne_top μ E) (ε / 4) (by linarith)
      have htm : MeasurableSet t := MeasurableSet.of_mem_measurableCylinders ht_cyl
      let s := measurableCylinders.finset ht_cyl
      let m_sup : ℕ := s.sup fun v => v.1.natAbs
      let dx : ℤ := 1 + 2 * (m_sup : ℤ)
      let f := transCfg dx 0
      have hm_f : Measurable f := measurable_mapCfg (transSiteEquiv dx 0) (Equiv.refl (Fin 3))
      have hmap_f : μ.map f = μ :=
        map_config_eq_self hμ (transSiteEquiv dx 0) (Equiv.refl (Fin 3)) rfl
      let t' := f ⁻¹' t
      have ht'm : MeasurableSet t' := htm.preimage hm_f
      have hμt' : μ t' = μ t := by
        rw [← Measure.map_apply hm_f htm, hmap_f]
      have hdisj : Disjoint s (s.image (transSiteEquiv dx 0)) := by
        rw [Finset.disjoint_left]
        intro u hu hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, heq⟩
        have hu1 : u.1.natAbs ≤ m_sup := Finset.le_sup (f := fun w : Coord => w.1.natAbs) hu
        have hv1 : v.1.natAbs ≤ m_sup := Finset.le_sup (f := fun w : Coord => w.1.natAbs) hv
        have heq1 := congrArg Prod.fst heq
        simp only [transSiteEquiv, Equiv.coe_fn_mk, add_zero] at heq1
        omega
      have ht'dep : ∀ ω₁ ω₂ : Config,
          (∀ w ∈ s.image (transSiteEquiv dx 0), ω₁ w = ω₂ w) → (ω₁ ∈ t' ↔ ω₂ ∈ t') := by
        intro ω₁ ω₂ heq
        refine cylinder_depends_on_finset t ht_cyl (f ω₁) (f ω₂) fun v hv => ?_
        exact heq (transSiteEquiv dx 0 v) (Finset.mem_image_of_mem _ hv)
      have hindep : μ (t ∩ t') = μ t * μ t' := measure_cylinder_inter_disjoint hμ s
        (s.image (transSiteEquiv dx 0)) t t' htm ht'm
        (cylinder_depends_on_finset t ht_cyl) ht'dep hdisj
      have hE' : ∀ ω : Config, f ω ∈ E ↔ ω ∈ E := fun ω => by
        rw [← Set.mem_preimage, htrans dx]
      have hsymm_t' : μ (E ∆ t') = μ (E ∆ t) := by
        have hpre : f ⁻¹' (E ∆ t) = E ∆ t' := by
          ext ω; simp [symmDiff, hE', t']
        rw [← hpre, ← Measure.map_apply hm_f (hEm.symmDiff htm), hmap_f]
      have hdiff_inter : (E ∆ (t ∩ t')) ⊆ (E ∆ t) ∪ (E ∆ t') := by
        intro ω hω; simp only [symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] at *
        tauto
      have h1_abs : |(μ E).toReal - (μ t).toReal| ≤ (μ (E ∆ t)).toReal := by
        rw [abs_sub_le_iff]
        have he_le : μ E ≤ μ t + μ (E ∆ t) := by
          refine (measure_mono ?_).trans (measure_union_le t (E ∆ t))
          intro ω hω; by_cases h : ω ∈ t; exact Or.inl h; exact Or.inr (Or.inl ⟨hω, h⟩)
        have ht_le : μ t ≤ μ E + μ (E ∆ t) := by
          refine (measure_mono ?_).trans (measure_union_le E (E ∆ t))
          intro ω hω; by_cases h : ω ∈ E; exact Or.inl h; exact Or.inr (Or.inr ⟨hω, h⟩)
        have heR : (μ E).toReal ≤ (μ t).toReal + (μ (E ∆ t)).toReal := by
          simpa [ENNReal.toReal_add (measure_ne_top μ t) (measure_ne_top μ (E ∆ t))] using
            ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ t, measure_ne_top μ (E ∆ t)⟩) he_le
        have htR : (μ t).toReal ≤ (μ E).toReal + (μ (E ∆ t)).toReal := by
          simpa [ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top μ (E ∆ t))] using
            ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ E, measure_ne_top μ (E ∆ t)⟩) ht_le
        exact ⟨by linarith, by linarith⟩
      have h2_real : |(μ E).toReal - (μ (t ∩ t')).toReal| ≤ 2 * (μ (E ∆ t)).toReal := by
        have hm1 : μ E ≤ μ (t ∩ t') + μ (E ∆ (t ∩ t')) := by
          refine (measure_mono ?_).trans (measure_union_le (t ∩ t') (E ∆ (t ∩ t')))
          intro ω hω; by_cases h : ω ∈ t ∩ t'; exact Or.inl h; exact Or.inr (Or.inl ⟨hω, h⟩)
        have hm2 : μ (t ∩ t') ≤ μ E + μ (E ∆ (t ∩ t')) := by
          refine (measure_mono ?_).trans (measure_union_le E (E ∆ (t ∩ t')))
          intro ω hω; by_cases h : ω ∈ E; exact Or.inl h; exact Or.inr (Or.inr ⟨hω, h⟩)
        have hdel : (μ (E ∆ (t ∩ t'))).toReal ≤ 2 * (μ (E ∆ t)).toReal := by
          have hle := (measure_mono (μ := μ) hdiff_inter).trans (measure_union_le (E ∆ t) (E ∆ t'))
          rw [hsymm_t'] at hle
          have hleR := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ (E ∆ t), measure_ne_top μ (E ∆ t)⟩) hle
          rw [ENNReal.toReal_add (measure_ne_top μ (E ∆ t)) (measure_ne_top μ (E ∆ t))] at hleR
          linarith
        have h1' : (μ E).toReal ≤ (μ (t ∩ t')).toReal + (μ (E ∆ (t ∩ t'))).toReal := by
          simpa [ENNReal.toReal_add (measure_ne_top μ (t ∩ t'))
            (measure_ne_top μ (E ∆ (t ∩ t')))] using
            ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr
                ⟨measure_ne_top μ (t ∩ t'), measure_ne_top μ (E ∆ (t ∩ t'))⟩) hm1
        have h2' : (μ (t ∩ t')).toReal ≤ (μ E).toReal + (μ (E ∆ (t ∩ t'))).toReal := by
          simpa [ENNReal.toReal_add (measure_ne_top μ E)
            (measure_ne_top μ (E ∆ (t ∩ t')))] using
            ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr
                ⟨measure_ne_top μ E, measure_ne_top μ (E ∆ (t ∩ t'))⟩) hm2
        rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
      have hsq_real : (μ (t ∩ t')).toReal = (μ t).toReal * (μ t).toReal := by
        rw [hindep, hμt', ENNReal.toReal_mul]
      have hltR : (μ (E ∆ t)).toReal < ε / 4 := by
        have hp : ENNReal.ofReal (ε / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
        have := ENNReal.toReal_strict_mono hp hlt
        rwa [ENNReal.toReal_ofReal (by linarith)] at this
      have hleE1 : (μ E).toReal ≤ 1 := by
        have hmE : μ E ≤ 1 := (measure_mono (Set.subset_univ E)).trans_eq measure_univ
        simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hmE
      have hlet1 : (μ t).toReal ≤ 1 := by
        have hmt : μ t ≤ 1 := (measure_mono (Set.subset_univ t)).trans_eq measure_univ
        simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hmt
      have hE0 : 0 ≤ (μ E).toReal := ENNReal.toReal_nonneg
      have ht0 : 0 ≤ (μ t).toReal := ENNReal.toReal_nonneg
      have hdiff_sq : |(μ E).toReal * (μ E).toReal - (μ t).toReal * (μ t).toReal| ≤
          2 * (μ (E ∆ t)).toReal := by
        have heq : (μ E).toReal * (μ E).toReal - (μ t).toReal * (μ t).toReal =
            ((μ E).toReal + (μ t).toReal) * ((μ E).toReal - (μ t).toReal) := by ring
        rw [heq, abs_mul]
        have hsum : |(μ E).toReal + (μ t).toReal| ≤ 2 := by
          rw [abs_of_nonneg (by linarith)]; linarith
        exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans (by linarith)
      rw [abs_sub_le_iff] at h2_real hdiff_sq
      linarith
  have h01 : (μ E).toReal = 0 ∨ (μ E).toReal = 1 := by
    have hfac : (μ E).toReal * ((μ E).toReal - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases h01 with h0 | h1
  · left; exact (ENNReal.toReal_eq_zero_iff (μ E)).mp h0 |>.resolve_right (measure_ne_top μ E)
  · right
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), h1, ENNReal.ofReal_one]

def sumBool : List Bond → ((Bond → Bool) → ℝ) → (Bond → Bool) → ℝ
  | [], f, g₀ => f g₀
  | b :: L, f, g₀ =>
    sumBool L f (Function.update g₀ b false) + sumBool L f (Function.update g₀ b true)

noncomputable def avgBool (L : List Bond) (f : (Bond → Bool) → ℝ) (g₀ : Bond → Bool) : ℝ :=
  sumBool L f g₀ / (2 : ℝ) ^ L.length

lemma avgBool_nonneg (L : List Bond) {f : (Bond → Bool) → ℝ} (hf : ∀ g, 0 ≤ f g)
    (g₀ : Bond → Bool) : 0 ≤ avgBool L f g₀ := by
  have hs : ∀ L' : List Bond, ∀ g', 0 ≤ sumBool L' f g' := by
    intro L'
    induction L' with
    | nil => intro g'; exact hf g'
    | cons b L' ih =>
      intro g'
      exact add_nonneg (ih _) (ih _)
  exact div_nonneg (hs L g₀) (by positivity)

lemma avgBool_le_avgBool (L : List Bond) {f₁ f₂ : (Bond → Bool) → ℝ} (hle : ∀ g, f₁ g ≤ f₂ g)
    (g₀ : Bond → Bool) : avgBool L f₁ g₀ ≤ avgBool L f₂ g₀ := by
  have hs : ∀ L' : List Bond, ∀ g', sumBool L' f₁ g' ≤ sumBool L' f₂ g' := by
    intro L'
    induction L' with
    | nil => intro g'; exact hle g'
    | cons b L' ih =>
      intro g'
      exact add_le_add (ih _) (ih _)
  exact div_le_div_of_nonneg_right (hs L g₀) (by positivity)

lemma avgBool_neg (L : List Bond) (f : (Bond → Bool) → ℝ) (g₀ : Bond → Bool) :
    avgBool L (fun g => -f g) g₀ = - avgBool L f g₀ := by
  have hs : ∀ L' : List Bond, ∀ g', sumBool L' (fun g => -f g) g' = - sumBool L' f g' := by
    intro L'
    induction L' with
    | nil => intro g'; rfl
    | cons b L' ih =>
      intro g'; dsimp only [sumBool]; rw [ih _, ih _]; ring
  simp only [avgBool, hs, neg_div]

def IncrOnList (L : List Bond) (f : (Bond → Bool) → ℝ) : Prop :=
  ∀ b ∈ L, ∀ g : Bond → Bool, f (Function.update g b false) ≤ f (Function.update g b true)

def DecrOnList (L : List Bond) (f : (Bond → Bool) → ℝ) : Prop :=
  ∀ b ∈ L, ∀ g : Bond → Bool, f (Function.update g b true) ≤ f (Function.update g b false)

lemma fkg_bool_incr : ∀ (L : List Bond) (f₁ f₂ : (Bond → Bool) → ℝ),
    IncrOnList L f₁ → IncrOnList L f₂ →
    ∀ g₀ : Bond → Bool, avgBool L f₁ g₀ * avgBool L f₂ g₀ ≤
      avgBool L (fun g => f₁ g * f₂ g) g₀ := by
  intro L
  induction L with
  | nil => intro f₁ f₂ _ _ g₀; simp [avgBool, sumBool]
  | cons b L ih =>
    intro f₁ f₂ h1 h2 g₀
    have h1' : IncrOnList L f₁ := fun x hx => h1 x (List.mem_cons_of_mem b hx)
    have h2' : IncrOnList L f₂ := fun x hx => h2 x (List.mem_cons_of_mem b hx)
    have ih_f := ih f₁ f₂ h1' h2' (Function.update g₀ b false)
    have ih_t := ih f₁ f₂ h1' h2' (Function.update g₀ b true)
    have hstep1 : ∀ (L' : List Bond) (hnd_b : True) (f : (Bond → Bool) → ℝ),
        (∀ g, f (Function.update g b false) ≤ f (Function.update g b true)) →
        ∀ g', avgBool L' f (Function.update g' b false) ≤
          avgBool L' f (Function.update g' b true) := by
      intro L' _ f hf_b g'
      have hs : ∀ K : List Bond, ∀ h : Bond → Bool,
          sumBool K f (Function.update h b false) ≤ sumBool K f (Function.update h b true) := by
        intro K
        induction K with
        | nil => intro h; exact hf_b h
        | cons y K ihK =>
          intro h
          dsimp only [sumBool]
          by_cases hyb : y = b
          · subst hyb
            simp only [Function.update_idem]
            exact add_le_add (le_rfl) (le_rfl)
          · have hsw : ∀ c₁ c₂ : Bool,
                Function.update (Function.update h b c₂) y c₁ =
                Function.update (Function.update h y c₁) b c₂ :=
              fun c₁ c₂ => Function.update_comm (Ne.symm hyb) c₂ c₁ h
            rw [hsw false false, hsw false true, hsw true false, hsw true true]
            exact add_le_add (ihK _) (ihK _)
      exact div_le_div_of_nonneg_right (hs L' g') (by positivity)
    have ha := hstep1 L trivial f₁ (h1 b (List.mem_cons_self)) g₀
    have hb := hstep1 L trivial f₂ (h2 b (List.mem_cons_self)) g₀
    have hcheb : ((avgBool L f₁ (Function.update g₀ b false) +
          avgBool L f₁ (Function.update g₀ b true)) / 2) *
        ((avgBool L f₂ (Function.update g₀ b false) +
          avgBool L f₂ (Function.update g₀ b true)) / 2) ≤
        (avgBool L f₁ (Function.update g₀ b false) *
          avgBool L f₂ (Function.update g₀ b false) +
          avgBool L f₁ (Function.update g₀ b true) *
          avgBool L f₂ (Function.update g₀ b true)) / 2 := by
      nlinarith
    have heq1 : avgBool (b :: L) f₁ g₀ =
        (avgBool L f₁ (Function.update g₀ b false) +
          avgBool L f₁ (Function.update g₀ b true)) / 2 := by
      simp only [avgBool, sumBool, List.length_cons, pow_succ']; ring
    have heq2 : avgBool (b :: L) f₂ g₀ =
        (avgBool L f₂ (Function.update g₀ b false) +
          avgBool L f₂ (Function.update g₀ b true)) / 2 := by
      simp only [avgBool, sumBool, List.length_cons, pow_succ']; ring
    have heq12 : avgBool (b :: L) (fun g => f₁ g * f₂ g) g₀ =
        (avgBool L (fun g => f₁ g * f₂ g) (Function.update g₀ b false) +
          avgBool L (fun g => f₁ g * f₂ g) (Function.update g₀ b true)) / 2 := by
      simp only [avgBool, sumBool, List.length_cons, pow_succ']; ring
    rw [heq1, heq2, heq12]
    linarith

lemma fkg_bool_decr (L : List Bond) (f₁ f₂ : (Bond → Bool) → ℝ)
    (h1 : DecrOnList L f₁) (h2 : DecrOnList L f₂) (g₀ : Bond → Bool) :
    avgBool L f₁ g₀ * avgBool L f₂ g₀ ≤ avgBool L (fun g => f₁ g * f₂ g) g₀ := by
  have hn1 : IncrOnList L fun g => -f₁ g := fun b hb g => neg_le_neg (h1 b hb g)
  have hn2 : IncrOnList L fun g => -f₂ g := fun b hb g => neg_le_neg (h2 b hb g)
  have h := fkg_bool_incr L (fun g => -f₁ g) (fun g => -f₂ g) hn1 hn2 g₀
  simpa [avgBool_neg] using h

def openCode (b : Bond) (flag : Bool) : Fin 3 :=
  if b.2 then (if flag then 2 else 1) else (if flag then 1 else 2)

def bondCfg (ω : Config) (b : Bond) : Bool :=
  decide (isOpenPrimal ω b)

lemma openCode_ne_zero (b : Bond) (flag : Bool) : openCode b flag ≠ 0 := by
  cases hb : b.2 <;> cases flag <;> simp [openCode, hb]

lemma openCode_isOpenPrimal {ω : Config} {b : Bond} {flag : Bool}
    (h : ω (siteOfBond b) = openCode b flag) :
    bondCfg ω b = flag := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv <;> cases flag <;> simp [bondCfg, isOpenPrimal, openCode] at h ⊢ <;> simp [h]

lemma eq_openCode_of_bondCfg {ω : Config} (hnz : ω (siteOfBond b) ≠ 0) {flag : Bool}
    (h : bondCfg ω b = flag) : ω (siteOfBond b) = openCode b flag := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  rcases fin3_cases (ω (siteOfBond ((i, j), bv))) with h0 | h1 | h2
  · exact absurd h0 hnz
  · cases bv <;> cases flag <;> simp [bondCfg, isOpenPrimal, openCode, h1] at h ⊢
  · cases bv <;> cases flag <;> simp [bondCfg, isOpenPrimal, openCode, h2] at h ⊢

lemma prob_bond_eq_avgBool {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (L : List Bond) (hnd : L.Nodup) (P : (Bond → Bool) → Prop) [DecidablePred P]
    (hdep : ∀ g₁ g₂ : Bond → Bool, (∀ b ∈ L, g₁ b = g₂ b) → (P g₁ ↔ P g₂)) :
    μ {ω : Config | P (bondCfg ω)} =
      ENNReal.ofReal (avgBool L (fun g => if P g then (1 : ℝ) else 0) (fun _ => false)) := by
  classical
  have hae : μ {ω : Config | P (bondCfg ω)} =
      μ {ω : Config | (∀ b ∈ L, ω (siteOfBond b) ≠ 0) ∧ P (bondCfg ω)} := by
    refine measure_congr ?_
    filter_upwards [ae_nonzero hμ] with ω hnz
    exact ⟨fun h => ⟨fun b _ => hnz (siteOfBond b), h⟩, fun h => h.2⟩
  rw [hae]
  let B := L.toFinset
  let A : Finset (∀ b : B, Bool) := Finset.univ.filter fun c =>
    P fun b => if hb : b ∈ B then c ⟨b, hb⟩ else false
  let cell : (∀ b : B, Bool) → Set Config := fun c =>
    {ω : Config | ∀ v ∈ B.image siteOfBond, ω v = openCode (bondOfSite v)
      (if hv : bondOfSite v ∈ B then c ⟨bondOfSite v, hv⟩ else false)}
  have hpart : {ω : Config | (∀ b ∈ L, ω (siteOfBond b) ≠ 0) ∧ P (bondCfg ω)} =
      ⋃ c ∈ A, cell c := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, cell, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hnzL, hP⟩
      refine ⟨fun b => bondCfg ω b.1, ?_, ?_⟩
      · refine (hdep _ (bondCfg ω) fun b hb => ?_).mpr hP
        have hbB : b ∈ B := List.mem_toFinset.mpr hb
        simp [hbB]
      · rintro v ⟨b, hbB, rfl⟩
        rw [bondOfSite_siteOfBond]
        simp only [hbB, ↓reduceDIte]
        exact eq_openCode_of_bondCfg (hnzL b (List.mem_toFinset.mp hbB)) rfl
    · rintro ⟨c, hcP, heq⟩
      have hbc : ∀ (b : Bond) (hb : b ∈ L),
          bondCfg ω b = c ⟨b, List.mem_toFinset.mpr hb⟩ := fun b hb => by
        have hbB : b ∈ B := List.mem_toFinset.mpr hb
        have he := heq (siteOfBond b) ⟨b, hbB, rfl⟩
        rw [bondOfSite_siteOfBond] at he
        simp only [hbB, ↓reduceDIte] at he
        exact openCode_isOpenPrimal he
      refine ⟨fun b hb => ?_, ?_⟩
      · have hbB : b ∈ B := List.mem_toFinset.mpr hb
        have he := heq (siteOfBond b) ⟨b, hbB, rfl⟩
        rw [bondOfSite_siteOfBond] at he
        rw [he]
        exact openCode_ne_zero _ _
      · exact (hdep (bondCfg ω) _ fun b hb => by
          have hbB : b ∈ B := List.mem_toFinset.mpr hb
          simp only [hbB, ↓reduceDIte]; exact hbc b hb).mpr hcP
  have hdisj : (A : Set (∀ b : B, Bool)).PairwiseDisjoint cell := by
    intro c₁ _ c₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 => hne (funext fun b => by
      have e1 := h1 (siteOfBond b.1) (Finset.mem_image_of_mem _ b.2)
      have e2 := h2 (siteOfBond b.1) (Finset.mem_image_of_mem _ b.2)
      rw [bondOfSite_siteOfBond] at e1 e2
      simp only [b.2, ↓reduceDIte] at e1 e2
      have hb1 := openCode_isOpenPrimal e1
      have hb2 := openCode_isOpenPrimal e2
      exact hb1.symm.trans hb2)
  have hmc : ∀ c : ∀ b : B, Bool, MeasurableSet (cell c) := fun c => by
    have heq : cell c = ⋂ v : B.image siteOfBond, (fun ω : Config => ω v.1) ⁻¹'
        {openCode (bondOfSite v.1) (if hv : bondOfSite v.1 ∈ B then c ⟨bondOfSite v.1, hv⟩
          else false)} := by
      ext ω; simp [cell, Subtype.forall]
    rw [heq]
    exact MeasurableSet.iInter fun v => (measurableSet_singleton _).preimage
      (measurable_pi_apply v.1)
  have hcell_m : ∀ c : ∀ b : B, Bool, μ (cell c) = ENNReal.ofReal ((1 / 2 : ℝ) ^ L.length) := by
    intro c
    rw [hμ.2 (B.image siteOfBond) _]
    have hcard : (B.image siteOfBond).card = L.length := by
      have hinj : Function.Injective siteOfBond := siteEquiv.injective
      rw [Finset.card_image_of_injective B hinj, List.toFinset_card_of_nodup hnd]
    have hprod : ∏ v ∈ B.image siteOfBond, weight (1 / 2)
        (openCode (bondOfSite v) (if hv : bondOfSite v ∈ B then c ⟨bondOfSite v, hv⟩ else false)) =
        ∏ _v ∈ B.image siteOfBond, ENNReal.ofReal (1 / 2) :=
      Finset.prod_congr rfl fun v _ => weight_half_ne_zero _ (openCode_ne_zero _ _)
    rw [hprod, Finset.prod_const, hcard, ← ENNReal.ofReal_pow (by positivity)]
  rw [hpart, measure_biUnion_finset hdisj fun c _ => hmc c]
  simp_rw [hcell_m, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A.card)]
  have hsum_eq : sumBool L (fun g => if P g then (1 : ℝ) else 0) (fun _ => false) =
      (A.card : ℝ) := by
    have hgen : ∀ (K : List Bond), K.Nodup → ∀ (g₀ : Bond → Bool),
        sumBool K (fun g => if P g then (1 : ℝ) else 0) g₀ =
          ((Finset.univ.filter fun c : ∀ b : K.toFinset, Bool =>
            P fun b => if hb : b ∈ K.toFinset then c ⟨b, hb⟩ else g₀ b).card : ℝ) := by
      intro K
      induction K with
      | nil =>
        intro _ g₀
        dsimp only [sumBool]
        let S0 : Finset (∀ b : ([] : List Bond).toFinset, Bool) :=
          Finset.univ.filter fun c =>
            P fun b => if hb : b ∈ ([] : List Bond).toFinset then c ⟨b, hb⟩ else g₀ b
        change (if P g₀ then (1 : ℝ) else 0) = (S0.card : ℝ)
        by_cases hp : P g₀
        · have h1 : (if P g₀ then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
          have hS0 : S0 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun c => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert hp using 1; ext b; simp
          have hcard1 : S0.card = 1 := by
            rw [hS0, Finset.card_univ, Fintype.card_eq_one_iff]
            exact ⟨fun b => absurd b.2 (by simp),
              fun x => funext fun b => absurd b.2 (by simp)⟩
          rw [h1, hcard1]; simp
        · have h0 : (if P g₀ then (1 : ℝ) else 0) = 0 := by split_ifs; rfl
          have hS0 : S0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => hp (by
            convert (Finset.mem_filter.mp hc).2 using 1; ext b; simp)
          rw [h0, hS0, Finset.card_empty, Nat.cast_zero]
      | cons b K ih =>
        intro hndK g₀
        rw [List.nodup_cons] at hndK
        dsimp only [sumBool]
        rw [ih hndK.2 (Function.update g₀ b false), ih hndK.2 (Function.update g₀ b true)]
        let F_all := Finset.univ.filter fun c : ∀ x : (b :: K).toFinset, Bool =>
          P fun x => if hx : x ∈ (b :: K).toFinset then c ⟨x, hx⟩ else g₀ x
        let F_f := F_all.filter fun c => c ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩ = false
        let F_t := F_all.filter fun c => c ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩ = true
        have hpartF : F_f.card + F_t.card = F_all.card := by
          have hdisjF : Disjoint F_f F_t := by
            rw [Finset.disjoint_left]; intro c hc1 hc2
            have h1 := (Finset.mem_filter.mp hc1).2
            have h2 := (Finset.mem_filter.mp hc2).2
            rw [h1] at h2; cases h2
          have hunion : F_f ∪ F_t = F_all := by
            ext c
            simp only [Finset.mem_union, F_f, F_t, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hc
              by_cases hcb : c ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩ = false
              · exact Or.inl ⟨hc, hcb⟩
              · exact Or.inr ⟨hc, Bool.eq_true_of_not_eq_false hcb⟩
          rw [← Finset.card_union_of_disjoint hdisjF, hunion]
        have hcard_c : ∀ flag : Bool,
            (F_all.filter fun c =>
              c ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩ = flag).card =
            (Finset.univ.filter fun c : ∀ x : K.toFinset, Bool =>
              P fun x => if hx : x ∈ K.toFinset then c ⟨x, hx⟩ else
                Function.update g₀ b flag x).card := by
          intro flag
          refine Finset.card_bij
            (fun c _ x => c ⟨x.1, List.mem_toFinset.mpr (List.mem_cons_of_mem b
              (List.mem_toFinset.mp x.2))⟩) ?_ ?_ ?_
          · intro c hc
            rcases Finset.mem_filter.mp hc with ⟨hc_all, hcb⟩
            have hcP := (Finset.mem_filter.mp hc_all).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert hcP using 1
            ext x
            by_cases hxb : x = b
            · subst hxb
              have hxK : x ∉ K.toFinset := by simp [hndK.1]
              simp only [hxK, ↓reduceDIte, Function.update_self,
                List.mem_toFinset.mpr List.mem_cons_self, hcb]
            · by_cases hxK : x ∈ K.toFinset
              · have hxBK : x ∈ (b :: K).toFinset :=
                  List.mem_toFinset.mpr (List.mem_cons_of_mem b (List.mem_toFinset.mp hxK))
                simp only [hxK, hxBK, ↓reduceDIte]
              · have hxBK : x ∉ (b :: K).toFinset := by
                  simp only [List.toFinset_cons, Finset.mem_insert, not_or]
                  exact ⟨hxb, hxK⟩
                simp only [hxK, hxBK, ↓reduceDIte, Function.update_of_ne hxb]
          · intro c₁ hc1 c₂ hc2 heq
            ext ⟨x, hx⟩
            by_cases hxb : x = b
            · subst hxb
              have e1 := (Finset.mem_filter.mp hc1).2
              have e2 := (Finset.mem_filter.mp hc2).2
              exact e1.trans e2.symm
            · have hxK : x ∈ K.toFinset := by simpa [hxb] using hx
              exact congrFun heq ⟨x, hxK⟩
          · intro c' hc'
            have hcP := (Finset.mem_filter.mp hc').2
            refine ⟨fun x => if hx : x.1 ∈ K.toFinset then c' ⟨x.1, hx⟩ else flag, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · convert hcP using 1
                ext x
                by_cases hxb : x = b
                · subst hxb; have hxK : x ∉ K.toFinset := by simp [hndK.1]
                  simp [hxK]
                · by_cases hxK : x ∈ K.toFinset
                  · have hxBK : x ∈ (b :: K).toFinset :=
                      List.mem_toFinset.mpr (List.mem_cons_of_mem b (List.mem_toFinset.mp hxK))
                    simp only [hxK, hxBK, ↓reduceDIte]
                  · simp [hxK, hxb]
              · have hbK : b ∉ K.toFinset := by simp [hndK.1]
                simp [hbK]
            · ext ⟨x, hx⟩; simp [List.mem_toFinset.mp hx]
        have hcast : ((F_f.card : ℝ) + (F_t.card : ℝ)) = (F_all.card : ℝ) := by
          exact_mod_cast hpartF
        have hf' := hcard_c false
        have ht' := hcard_c true
        dsimp only [F_f, F_t] at hcast
        rw [hf', ht'] at hcast
        exact hcast
    exact hgen L hnd (fun _ => false)
  rw [← hsum_eq]
  congr 1
  simp only [avgBool, div_eq_mul_inv]
  rw [show (1 * 2⁻¹ : ℝ) ^ L.length = (2 ^ L.length)⁻¹ by simp [inv_pow]]

lemma fkg_bond_incr {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (B : Finset Bond) (P₁ P₂ : (Bond → Bool) → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hd1 : ∀ g₁ g₂, (∀ b ∈ B, g₁ b = g₂ b) → (P₁ g₁ ↔ P₁ g₂))
    (hd2 : ∀ g₁ g₂, (∀ b ∈ B, g₁ b = g₂ b) → (P₂ g₁ ↔ P₂ g₂))
    (hm1 : ∀ b ∈ B, ∀ g, P₁ (Function.update g b false) → P₁ (Function.update g b true))
    (hm2 : ∀ b ∈ B, ∀ g, P₂ (Function.update g b false) → P₂ (Function.update g b true)) :
    μ {ω : Config | P₁ (bondCfg ω)} * μ {ω : Config | P₂ (bondCfg ω)} ≤
      μ {ω : Config | P₁ (bondCfg ω) ∧ P₂ (bondCfg ω)} := by
  let L := B.toList
  have hnd : L.Nodup := Finset.nodup_toList B
  have hdep1 : ∀ g₁ g₂, (∀ b ∈ L, g₁ b = g₂ b) → (P₁ g₁ ↔ P₁ g₂) :=
    fun g₁ g₂ h => hd1 g₁ g₂ fun b hb => h b (Finset.mem_toList.mpr hb)
  have hdep2 : ∀ g₁ g₂, (∀ b ∈ L, g₁ b = g₂ b) → (P₂ g₁ ↔ P₂ g₂) :=
    fun g₁ g₂ h => hd2 g₁ g₂ fun b hb => h b (Finset.mem_toList.mpr hb)
  have hdep12 : ∀ g₁ g₂, (∀ b ∈ L, g₁ b = g₂ b) → ((P₁ g₁ ∧ P₂ g₁) ↔ (P₁ g₂ ∧ P₂ g₂)) :=
    fun g₁ g₂ h => and_congr (hdep1 g₁ g₂ h) (hdep2 g₁ g₂ h)
  rw [prob_bond_eq_avgBool hμ L hnd P₁ hdep1, prob_bond_eq_avgBool hμ L hnd P₂ hdep2,
    prob_bond_eq_avgBool hμ L hnd (fun g => P₁ g ∧ P₂ g) hdep12]
  have hi1 : IncrOnList L (fun g => if P₁ g then (1 : ℝ) else 0) := fun b hb g => by
    dsimp only
    by_cases h1f : P₁ (Function.update g b false) <;>
      by_cases h1t : P₁ (Function.update g b true) <;> simp [h1f, h1t]
    exact False.elim (h1t (hm1 b (Finset.mem_toList.mp hb) g h1f))
  have hi2 : IncrOnList L (fun g => if P₂ g then (1 : ℝ) else 0) := fun b hb g => by
    dsimp only
    by_cases h2f : P₂ (Function.update g b false) <;>
      by_cases h2t : P₂ (Function.update g b true) <;> simp [h2f, h2t]
    exact False.elim (h2t (hm2 b (Finset.mem_toList.mp hb) g h2f))
  have hfkg := fkg_bool_incr L _ _ hi1 hi2 (fun _ => false)
  have hprod : (fun g => (if P₁ g then (1 : ℝ) else 0) * (if P₂ g then 1 else 0)) =
      fun g => if P₁ g ∧ P₂ g then (1 : ℝ) else 0 := by
    ext g; by_cases h1 : P₁ g <;> by_cases h2 : P₂ g <;> simp [h1, h2]
  rw [hprod] at hfkg
  rw [← ENNReal.ofReal_mul (avgBool_nonneg L (fun g => by split_ifs <;> norm_num) _)]
  exact ENNReal.ofReal_le_ofReal hfkg

lemma fkg_bond_decr {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (B : Finset Bond) (P₁ P₂ : (Bond → Bool) → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hd1 : ∀ g₁ g₂, (∀ b ∈ B, g₁ b = g₂ b) → (P₁ g₁ ↔ P₁ g₂))
    (hd2 : ∀ g₁ g₂, (∀ b ∈ B, g₁ b = g₂ b) → (P₂ g₁ ↔ P₂ g₂))
    (hm1 : ∀ b ∈ B, ∀ g, P₁ (Function.update g b true) → P₁ (Function.update g b false))
    (hm2 : ∀ b ∈ B, ∀ g, P₂ (Function.update g b true) → P₂ (Function.update g b false)) :
    μ {ω : Config | P₁ (bondCfg ω)} * μ {ω : Config | P₂ (bondCfg ω)} ≤
      μ {ω : Config | P₁ (bondCfg ω) ∧ P₂ (bondCfg ω)} := by
  let L := B.toList
  have hnd : L.Nodup := Finset.nodup_toList B
  have hdep1 : ∀ g₁ g₂, (∀ b ∈ L, g₁ b = g₂ b) → (P₁ g₁ ↔ P₁ g₂) :=
    fun g₁ g₂ h => hd1 g₁ g₂ fun b hb => h b (Finset.mem_toList.mpr hb)
  have hdep2 : ∀ g₁ g₂, (∀ b ∈ L, g₁ b = g₂ b) → (P₂ g₁ ↔ P₂ g₂) :=
    fun g₁ g₂ h => hd2 g₁ g₂ fun b hb => h b (Finset.mem_toList.mpr hb)
  have hdep12 : ∀ g₁ g₂, (∀ b ∈ L, g₁ b = g₂ b) → ((P₁ g₁ ∧ P₂ g₁) ↔ (P₁ g₂ ∧ P₂ g₂)) :=
    fun g₁ g₂ h => and_congr (hdep1 g₁ g₂ h) (hdep2 g₁ g₂ h)
  rw [prob_bond_eq_avgBool hμ L hnd P₁ hdep1, prob_bond_eq_avgBool hμ L hnd P₂ hdep2,
    prob_bond_eq_avgBool hμ L hnd (fun g => P₁ g ∧ P₂ g) hdep12]
  have hd1' : DecrOnList L (fun g => if P₁ g then (1 : ℝ) else 0) := fun b hb g => by
    dsimp only
    by_cases h1t : P₁ (Function.update g b true) <;>
      by_cases h1f : P₁ (Function.update g b false) <;> simp [h1t, h1f]
    exact False.elim (h1f (hm1 b (Finset.mem_toList.mp hb) g h1t))
  have hd2' : DecrOnList L (fun g => if P₂ g then (1 : ℝ) else 0) := fun b hb g => by
    dsimp only
    by_cases h2t : P₂ (Function.update g b true) <;>
      by_cases h2f : P₂ (Function.update g b false) <;> simp [h2t, h2f]
    exact False.elim (h2f (hm2 b (Finset.mem_toList.mp hb) g h2t))
  have hfkg := fkg_bool_decr L _ _ hd1' hd2' (fun _ => false)
  have hprod : (fun g => (if P₁ g then (1 : ℝ) else 0) * (if P₂ g then 1 else 0)) =
      fun g => if P₁ g ∧ P₂ g then (1 : ℝ) else 0 := by
    ext g; by_cases h1 : P₁ g <;> by_cases h2 : P₂ g <;> simp [h1, h2]
  rw [hprod] at hfkg
  rw [← ENNReal.ofReal_mul (avgBool_nonneg L (fun g => by split_ifs <;> norm_num) _)]
  exact ENNReal.ofReal_le_ofReal hfkg

end ZeroOneAndFKG

section BurtonKeane

def boxVerts (n : ℕ) : Finset Coord :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

lemma mem_boxVerts {n : ℕ} {u : Coord} :
    u ∈ boxVerts n ↔ -(n : ℤ) ≤ u.1 ∧ u.1 ≤ n ∧ -(n : ℤ) ≤ u.2 ∧ u.2 ≤ n := by
  simp only [boxVerts, Finset.mem_product, Finset.mem_Icc]
  tauto

lemma origin_mem_boxVerts (n : ℕ) : (0, 0) ∈ boxVerts n := by
  rw [mem_boxVerts]; omega

lemma boxVerts_mono {m n : ℕ} (h : m ≤ n) : boxVerts m ⊆ boxVerts n := by
  intro u hu
  rw [mem_boxVerts] at hu ⊢
  omega

def bdryVerts (n : ℕ) : Finset Coord :=
  (boxVerts n).filter fun u =>
    u.1 = -(n : ℤ) ∨ u.1 = (n : ℤ) ∨ u.2 = -(n : ℤ) ∨ u.2 = (n : ℤ)

lemma mem_bdryVerts {n : ℕ} {u : Coord} :
    u ∈ bdryVerts n ↔ u ∈ boxVerts n ∧
      (u.1 = -(n : ℤ) ∨ u.1 = (n : ℤ) ∨ u.2 = -(n : ℤ) ∨ u.2 = (n : ℤ)) := by
  simp only [bdryVerts, Finset.mem_filter]

lemma bdryVerts_sub_boxVerts (n : ℕ) : bdryVerts n ⊆ boxVerts n :=
  Finset.filter_subset _ _

lemma card_boxVerts_ge (n : ℕ) : 2 * n + 1 ≤ (Finset.Icc (-(n : ℤ)) n).card := by
  have hc : (Finset.Icc (-(n : ℤ)) n).card = (n + 1 - (-(n : ℤ))).toNat := Int.card_Icc _ _
  omega

lemma card_boxVerts_eq (n : ℕ) : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
  have hc : (Finset.Icc (-(n : ℤ)) n).card = (n + 1 - (-(n : ℤ))).toNat := Int.card_Icc _ _
  omega

lemma card_bdryVerts_le (n : ℕ) : (bdryVerts n).card ≤ 4 * (2 * n + 1) := by
  let I := Finset.Icc (-(n : ℤ)) n
  let E : Finset ℤ := {-(n : ℤ), (n : ℤ)}
  have hsub : bdryVerts n ⊆ (E ×ˢ I) ∪ (I ×ˢ E) := by
    intro u hu
    rw [mem_bdryVerts, mem_boxVerts] at hu
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc, E, I]
    rcases hu.2 with h | h | h | h
    · left; refine ⟨Or.inl h, hu.1.2.2.1, hu.1.2.2.2⟩
    · left; refine ⟨Or.inr h, hu.1.2.2.1, hu.1.2.2.2⟩
    · right; refine ⟨⟨hu.1.1, hu.1.2.1⟩, Or.inl h⟩
    · right; refine ⟨⟨hu.1.1, hu.1.2.1⟩, Or.inr h⟩
  calc (bdryVerts n).card
      ≤ ((E ×ˢ I) ∪ (I ×ˢ E)).card := Finset.card_le_card hsub
    _ ≤ (E ×ˢ I).card + (I ×ˢ E).card := Finset.card_union_le _ _
    _ = E.card * I.card + I.card * E.card := by simp only [Finset.card_product]
    _ ≤ 2 * (2 * n + 1) + (2 * n + 1) * 2 := by
        have hE : E.card ≤ 2 := Finset.card_insert_le _ _
        have hI : I.card = 2 * n + 1 := card_boxVerts_eq n
        rw [hI]
        gcongr
    _ = 4 * (2 * n + 1) := by ring

def boxBonds (n : ℕ) : Finset Bond :=
  ((boxVerts n ×ˢ ({false, true} : Finset Bool))).filter fun b =>
    bondEnd b ∈ boxVerts n

lemma mem_boxBonds {n : ℕ} {b : Bond} :
    b ∈ boxBonds n ↔ bondStart b ∈ boxVerts n ∧ bondEnd b ∈ boxVerts n := by
  rcases b with ⟨p, bv⟩
  simp only [boxBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, bondStart]
  constructor
  · intro ⟨⟨hp, _⟩, he⟩; exact ⟨hp, he⟩
  · intro ⟨hp, he⟩
    refine ⟨⟨hp, ?_⟩, he⟩
    cases bv <;> simp

lemma boxBonds_mono {m n : ℕ} (h : m ≤ n) : boxBonds m ⊆ boxBonds n := by
  intro b hb
  rw [mem_boxBonds] at hb ⊢
  exact ⟨boxVerts_mono h hb.1, boxVerts_mono h hb.2⟩

def adjOn (g : Bond → Bool) (allowed : Coord → Prop) (u w : Coord) : Prop :=
  allowed u ∧ allowed w ∧ ∃ b : Bond, g b = true ∧
    ((bondStart b = u ∧ bondEnd b = w) ∨ (bondStart b = w ∧ bondEnd b = u))

lemma adjOn_symm {g allowed u w} (h : adjOn g allowed u w) : adjOn g allowed w u := by
  rcases h with ⟨hu, hw, b, hb, hs | hs⟩
  · exact ⟨hw, hu, b, hb, Or.inr hs⟩
  · exact ⟨hw, hu, b, hb, Or.inl hs⟩

lemma adjOn_step_dist {g allowed u w} (h : adjOn g allowed u w) :
    (u.1 - w.1).natAbs + (u.2 - w.2).natAbs = 1 := by
  rcases h with ⟨_, _, ⟨⟨x, y⟩, bv⟩, _, hs | hs⟩ <;>
    rcases hs with ⟨h1, h2⟩ <;> cases bv <;>
    simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
    subst h1 h2 <;> omega

lemma adjOn_box_bdry {g allowed R u w} (h : adjOn g allowed u w)
    (hu : u ∈ boxVerts R) (hw : w ∉ boxVerts R) : u ∈ bdryVerts R := by
  have hd := adjOn_step_dist h
  rw [mem_boxVerts] at hu hw
  rw [mem_bdryVerts]
  refine ⟨mem_boxVerts.mpr hu, ?_⟩
  omega

inductive ReachOn (g : Bond → Bool) (allowed : Coord → Prop) (u : Coord) : Coord → Prop where
  | refl : ReachOn g allowed u u
  | step {w z : Coord} : ReachOn g allowed u w → adjOn g allowed w z → ReachOn g allowed u z

lemma ReachOn.head {g allowed u w z} (hadj : adjOn g allowed u w)
    (h : ReachOn g allowed w z) : ReachOn g allowed u z := by
  induction h with
  | refl => exact ReachOn.step ReachOn.refl hadj
  | step _ hxy ih => exact ReachOn.step ih hxy

lemma ReachOn.symm {g allowed u w} (h : ReachOn g allowed u w) : ReachOn g allowed w u := by
  induction h with
  | refl => exact ReachOn.refl
  | step _ hyz ih => exact ReachOn.head (adjOn_symm hyz) ih

lemma ReachOn.trans {g allowed u w z}
    (h1 : ReachOn g allowed u w) (h2 : ReachOn g allowed w z) : ReachOn g allowed u z := by
  induction h2 with
  | refl => exact h1
  | step _ hxy ih => exact ReachOn.step ih hxy

lemma ReachOn.mono_allowed {g : Bond → Bool} {a₁ a₂ : Coord → Prop}
    (ha : ∀ x, a₁ x → a₂ x) {u w : Coord} (h : ReachOn g a₁ u w) : ReachOn g a₂ u w := by
  induction h with
  | refl => exact ReachOn.refl
  | step _ hadj ih =>
    rcases hadj with ⟨h1, h2, b, hb, hs⟩
    exact ReachOn.step ih ⟨ha _ h1, ha _ h2, b, hb, hs⟩

lemma ReachOn.mono_cfg {g₁ g₂ : Bond → Bool} (hg : ∀ b, g₁ b = true → g₂ b = true)
    {allowed : Coord → Prop} {u w : Coord} (h : ReachOn g₁ allowed u w) :
    ReachOn g₂ allowed u w := by
  induction h with
  | refl => exact ReachOn.refl
  | step _ hadj ih =>
    rcases hadj with ⟨h1, h2, b, hb, hs⟩
    exact ReachOn.step ih ⟨h1, h2, b, hg b hb, hs⟩

lemma ReachOn.allowed_endpoints {g allowed u w} (h : ReachOn g allowed u w) (hne : u ≠ w) :
    allowed u ∧ allowed w := by
  induction h with
  | refl => exact absurd rfl hne
  | @step y z hyz hadj ih =>
    by_cases hxy : u = y
    · subst hxy; exact ⟨hadj.1, hadj.2.1⟩
    · exact ⟨(ih hxy).1, hadj.2.1⟩

lemma ReachOn.avoid_of_not_reach {g : Bond → Bool} {allowed : Coord → Prop} {a b v : Coord}
    (h : ReachOn g allowed a b) (hn : ¬ ReachOn g allowed a v) :
    ReachOn g (fun x => allowed x ∧ x ≠ v) a b := by
  induction h with
  | refl => exact ReachOn.refl
  | @step y z hyz hadj ih =>
    have hyv : y ≠ v := fun he => hn (he ▸ hyz)
    have hzv : z ≠ v := fun he => hn (he ▸ ReachOn.step hyz hadj)
    exact ReachOn.step ih ⟨⟨hadj.1, hyv⟩, ⟨hadj.2.1, hzv⟩, hadj.2.2⟩

lemma reach_iff_reachOn (ω : Config) (u w : Coord) :
    Reach ω u w ↔ ReachOn (bondCfg ω) (fun _ => True) u w := by
  constructor
  · intro h
    induction h with
    | refl => exact ReachOn.refl
    | step _ hadj ih =>
      rcases hadj with ⟨b, hb, hs⟩
      exact ReachOn.step ih ⟨trivial, trivial, b, decide_eq_true hb, hs⟩
  · intro h
    induction h with
    | refl => exact Reach.refl u
    | step _ hadj ih =>
      rcases hadj with ⟨_, _, b, hb, hs⟩
      exact Reach.step ih ⟨b, of_decide_eq_true hb, hs⟩

def ReachInBox (g : Bond → Bool) (allowed : Coord → Prop) (R : ℕ) (u w : Coord) : Prop :=
  ReachOn g (fun z => allowed z ∧ z ∈ boxVerts R) u w

lemma ReachInBox.to_reachOn {g allowed R u w} (h : ReachInBox g allowed R u w) :
    ReachOn g allowed u w :=
  h.mono_allowed (fun _ hz => hz.1)

lemma reachOn_iff_exists_reachInBox (g : Bond → Bool) (allowed : Coord → Prop) (u w : Coord) :
    ReachOn g allowed u w ↔ ∃ R : ℕ, ReachInBox g allowed R u w := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, ReachOn.refl⟩
    | @step y z hyz hadj ih =>
      rcases ih with ⟨R₀, hR₀⟩
      let R := max R₀ (max (max y.1.natAbs y.2.natAbs) (max z.1.natAbs z.2.natAbs))
      have hyR : y ∈ boxVerts R := by rw [mem_boxVerts]; omega
      have hzR : z ∈ boxVerts R := by rw [mem_boxVerts]; omega
      have hsub : ReachInBox g allowed R u y :=
        hR₀.mono_allowed (fun _ hx => ⟨hx.1, boxVerts_mono (le_max_left _ _) hx.2⟩)
      exact ⟨R, ReachOn.step hsub ⟨⟨hadj.1, hyR⟩, ⟨hadj.2.1, hzR⟩, hadj.2.2⟩⟩
  · intro ⟨_, h⟩; exact h.to_reachOn

lemma reachInBox_depends_boxBonds {g₁ g₂ : Bond → Bool} {allowed R u w}
    (hg : ∀ b ∈ boxBonds R, g₁ b = g₂ b) :
    ReachInBox g₁ allowed R u w ↔ ReachInBox g₂ allowed R u w := by
  suffices aux : ∀ a₁ a₂ : Bond → Bool, (∀ b ∈ boxBonds R, a₁ b = a₂ b) →
      ∀ {x y}, ReachInBox a₁ allowed R x y → ReachInBox a₂ allowed R x y by
    exact ⟨aux g₁ g₂ hg, aux g₂ g₁ (fun b hb => (hg b hb).symm)⟩
  intro a₁ a₂ ha x y h
  induction h with
  | refl => exact ReachOn.refl
  | step _ hadj ih =>
    rcases hadj with ⟨⟨hp1, hb1⟩, ⟨hp2, hb2⟩, b, hb, hs⟩
    have hb_in : b ∈ boxBonds R := by
      rw [mem_boxBonds]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hb1, h2 ▸ hb2⟩
      · exact ⟨h1 ▸ hb2, h2 ▸ hb1⟩
    exact ReachOn.step ih ⟨⟨hp1, hb1⟩, ⟨hp2, hb2⟩, b, (ha b hb_in) ▸ hb, hs⟩

lemma reachOn_exit_bdry {g : Bond → Bool} {allowed : Coord → Prop} {R : ℕ} {x y : Coord}
    (h : ReachOn g allowed x y) (hx : x ∈ boxVerts R) :
    ReachInBox g allowed R x y ∨ ∃ w ∈ bdryVerts R, ReachInBox g allowed R x w := by
  induction h with
  | refl => exact Or.inl ReachOn.refl
  | @step p q hpq hadj ih =>
    rcases ih with hin | hex
    · by_cases hq : q ∈ boxVerts R
      · have hp : p ∈ boxVerts R := by
          by_cases hxp : x = p
          · exact hxp ▸ hx
          · exact (hin.allowed_endpoints hxp).2.2
        exact Or.inl (ReachOn.step hin ⟨⟨hadj.1, hp⟩, ⟨hadj.2.1, hq⟩, hadj.2.2⟩)
      · have hp : p ∈ boxVerts R := by
          by_cases hxp : x = p
          · exact hxp ▸ hx
          · exact (hin.allowed_endpoints hxp).2.2
        exact Or.inr ⟨p, adjOn_box_bdry hadj hp hq, hin⟩
    · exact Or.inr hex

def InfOn (g : Bond → Bool) (allowed : Coord → Prop) (u : Coord) : Prop :=
  {w : Coord | ReachOn g allowed u w}.Infinite

lemma infOn_iff_forall_hitsBdry (g : Bond → Bool) (allowed : Coord → Prop) (u : Coord) :
    InfOn g allowed u ↔
      ∀ R : ℕ, u ∈ boxVerts R → ∃ w ∈ bdryVerts R, ReachInBox g allowed R u w := by
  constructor
  · intro hinf R huR
    have hnot : ¬ {w : Coord | ReachOn g allowed u w} ⊆ (boxVerts R : Set Coord) := by
      intro hsub
      exact hinf ((boxVerts R).finite_toSet.subset hsub)
    obtain ⟨z, hz, hz_not⟩ := Set.not_subset.mp hnot
    rcases reachOn_exit_bdry hz huR with hin | ⟨w, hw, hxw⟩
    · have hne : u ≠ z := fun he => hz_not (he ▸ huR)
      exact absurd (hin.allowed_endpoints hne).2.2 hz_not
    · exact ⟨w, hw, hxw⟩
  · intro hR hfin
    let M : ℕ := hfin.toFinset.sup (fun w => max w.1.natAbs w.2.natAbs)
    let R := max (max u.1.natAbs u.2.natAbs) (M + 1)
    have huR : u ∈ boxVerts R := by rw [mem_boxVerts]; omega
    obtain ⟨w, hw_b, hxw⟩ := hR R huR
    have hw_in : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr hxw.to_reachOn
    have hle : max w.1.natAbs w.2.natAbs ≤ M :=
      Finset.le_sup (f := fun z : Coord => max z.1.natAbs z.2.natAbs) hw_in
    rw [mem_bdryVerts, mem_boxVerts] at hw_b
    rcases hw_b.2 with h | h | h | h <;> omega

lemma infOn_mono_allowed {g : Bond → Bool} {a₁ a₂ : Coord → Prop}
    (ha : ∀ x, a₁ x → a₂ x) {u : Coord} (h : InfOn g a₁ u) : InfOn g a₂ u := by
  have hsub : {w : Coord | ReachOn g a₁ u w} ⊆ {w : Coord | ReachOn g a₂ u w} :=
    fun _ hw => hw.mono_allowed ha
  exact Set.Infinite.mono hsub h

lemma infOn_mono_cfg {g₁ g₂ : Bond → Bool} (hg : ∀ b, g₁ b = true → g₂ b = true)
    {allowed : Coord → Prop} {u : Coord} (h : InfOn g₁ allowed u) : InfOn g₂ allowed u := by
  have hsub : {w : Coord | ReachOn g₁ allowed u w} ⊆ {w : Coord | ReachOn g₂ allowed u w} :=
    fun _ hw => hw.mono_cfg hg
  exact Set.Infinite.mono hsub h

lemma infOn_reachOn {g allowed u v} (h : ReachOn g allowed u v) :
    InfOn g allowed u ↔ InfOn g allowed v := by
  have heq : {w | ReachOn g allowed u w} = {w | ReachOn g allowed v w} := by
    ext w
    exact ⟨fun hw => h.symm.trans hw, fun hw => h.trans hw⟩
  simp only [InfOn, heq]

def Connected (g : Bond → Bool) (u v : Coord) : Prop :=
  ReachOn g (fun _ => True) u v

def InfCluster (g : Bond → Bool) (u : Coord) : Prop :=
  InfOn g (fun _ => True) u

lemma measurableSet_bondFinset_dep {P : (Bond → Bool) → Prop} (B : Finset Bond)
    (hdep : ∀ g₁ g₂ : Bond → Bool, (∀ b ∈ B, g₁ b = g₂ b) → (P g₁ ↔ P g₂)) :
    MeasurableSet {ω : Config | P (bondCfg ω)} := by
  refine measurableSet_finset_dep (B.image siteOfBond) ?_
  intro ω₁ ω₂ heq
  apply hdep
  intro b hb
  have hsite : ω₁ (siteOfBond b) = ω₂ (siteOfBond b) :=
    heq (siteOfBond b) (Finset.mem_image_of_mem siteOfBond hb)
  simp only [bondCfg, isOpenPrimal, hsite]

lemma measurableSet_reachInBox (allowed : Coord → Prop) (R : ℕ) (u w : Coord) :
    MeasurableSet {ω : Config | ReachInBox (bondCfg ω) allowed R u w} :=
  measurableSet_bondFinset_dep (boxBonds R) fun _ _ hg =>
    reachInBox_depends_boxBonds hg

lemma measurableSet_reachOn (allowed : Coord → Prop) (u w : Coord) :
    MeasurableSet {ω : Config | ReachOn (bondCfg ω) allowed u w} := by
  have heq : {ω : Config | ReachOn (bondCfg ω) allowed u w} =
      ⋃ R : ℕ, {ω : Config | ReachInBox (bondCfg ω) allowed R u w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, reachOn_iff_exists_reachInBox]
  rw [heq]
  exact MeasurableSet.iUnion (fun R => measurableSet_reachInBox allowed R u w)

lemma measurableSet_infOn (allowed : Coord → Prop) (u : Coord) :
    MeasurableSet {ω : Config | InfOn (bondCfg ω) allowed u} := by
  let R₀ := max u.1.natAbs u.2.natAbs
  have heq : {ω : Config | InfOn (bondCfg ω) allowed u} =
      ⋂ R : ℕ, ⋃ w ∈ bdryVerts (R + R₀),
        {ω : Config | ReachInBox (bondCfg ω) allowed (R + R₀) u w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop,
      infOn_iff_forall_hitsBdry]
    constructor
    · intro h R
      have hu : u ∈ boxVerts (R + R₀) := by rw [mem_boxVerts]; omega
      exact h (R + R₀) hu
    · intro h R huR
      by_cases hle : R₀ ≤ R
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hle
        subst hk
        exact h k
      · rw [mem_boxVerts] at huR
        omega
  rw [heq]
  refine MeasurableSet.iInter fun R => ?_
  refine Finset.measurableSet_biUnion _ fun w _ => measurableSet_reachInBox allowed (R + R₀) u w

lemma measurableSet_connected (u v : Coord) :
    MeasurableSet {ω : Config | Connected (bondCfg ω) u v} :=
  measurableSet_reachOn _ u v

lemma measurableSet_infCluster (u : Coord) :
    MeasurableSet {ω : Config | InfCluster (bondCfg ω) u} :=
  measurableSet_infOn _ u

lemma adjOn_transBond {dx dy : ℤ} {ω : Config} {a : Coord → Prop} {u w : Coord}
    (ha : ∀ z : Coord, a (z.1 + dx, z.2 + dy) ↔ a z) :
    adjOn (bondCfg (transCfg dx dy ω)) a u w ↔
      adjOn (bondCfg ω) a (u.1 + dx, u.2 + dy) (w.1 + dx, w.2 + dy) := by
  rcases u with ⟨ux, uy⟩
  rcases w with ⟨wx, wy⟩
  constructor
  · rintro ⟨hu, hw, b, hb, hs⟩
    refine ⟨(ha (ux, uy)).mpr hu, (ha (wx, wy)).mpr hw, transBond dx dy b, ?_, ?_⟩
    · simp only [bondCfg, decide_eq_true_iff] at hb ⊢
      exact (isOpenPrimal_transCfg dx dy ω b).mp hb
    · rcases b with ⟨⟨i, j⟩, bv⟩
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases bv <;>
        simp only [bondStart, bondEnd, transBond, Bool.false_eq_true, ↓reduceIte,
          Prod.mk.injEq] at h1 h2 ⊢
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨hu, hw, ⟨⟨i, j⟩, bv⟩, hb, hs⟩
    refine ⟨(ha (ux, uy)).mp hu, (ha (wx, wy)).mp hw, ((i - dx, j - dy), bv), ?_, ?_⟩
    · have htr : transBond dx dy ((i - dx, j - dy), bv) = ((i, j), bv) := by
        simp only [transBond, sub_add_cancel]
      simp only [bondCfg, decide_eq_true_iff] at hb ⊢
      exact (isOpenPrimal_transCfg dx dy ω ((i - dx, j - dy), bv)).mpr (htr ▸ hb)
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases bv <;>
        simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h1 h2 ⊢
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

lemma reachOn_transCfg (dx dy : ℤ) (ω : Config) (a : Coord → Prop)
    (ha : ∀ z : Coord, a (z.1 + dx, z.2 + dy) ↔ a z) (u w : Coord) :
    ReachOn (bondCfg (transCfg dx dy ω)) a u w ↔
      ReachOn (bondCfg ω) a (u.1 + dx, u.2 + dy) (w.1 + dx, w.2 + dy) := by
  constructor
  · intro h
    induction h with
    | refl => exact ReachOn.refl
    | step _ hadj ih => exact ReachOn.step ih ((adjOn_transBond ha).mp hadj)
  · intro h
    have aux : ∀ p q, ReachOn (bondCfg ω) a p q →
        ReachOn (bondCfg (transCfg dx dy ω)) a (p.1 - dx, p.2 - dy) (q.1 - dx, q.2 - dy) := by
      intro p q hpq
      induction hpq with
      | refl => exact ReachOn.refl
      | @step y z _ hadj ih =>
        have hadj' : adjOn (bondCfg (transCfg dx dy ω)) a
            (y.1 - dx, y.2 - dy) (z.1 - dx, z.2 - dy) := by
          rw [adjOn_transBond ha]
          have hy : ((y.1 - dx, y.2 - dy).1 + dx, (y.1 - dx, y.2 - dy).2 + dy) = y :=
            Prod.ext (by omega) (by omega)
          have hz : ((z.1 - dx, z.2 - dy).1 + dx, (z.1 - dx, z.2 - dy).2 + dy) = z :=
            Prod.ext (by omega) (by omega)
          rwa [hy, hz]
        exact ReachOn.step ih hadj'
    have h' := aux _ _ h
    have hu : ((u.1 + dx, u.2 + dy).1 - dx, (u.1 + dx, u.2 + dy).2 - dy) = u :=
      Prod.ext (by omega) (by omega)
    have hw : ((w.1 + dx, w.2 + dy).1 - dx, (w.1 + dx, w.2 + dy).2 - dy) = w :=
      Prod.ext (by omega) (by omega)
    rwa [hu, hw] at h'

lemma infOn_transCfg (dx dy : ℤ) (ω : Config) (u : Coord) :
    InfOn (bondCfg (transCfg dx dy ω)) (fun _ => True) u ↔
      InfOn (bondCfg ω) (fun _ => True) (u.1 + dx, u.2 + dy) := by
  have h1 : ∀ a : Coord, (fun _ : Coord => True) (a.1 + dx, a.2 + dy) ↔
      (fun _ : Coord => True) a := fun _ => Iff.rfl
  let f : Coord → Coord := fun z => (z.1 + dx, z.2 + dy)
  have hf_inj : Function.Injective f := fun a b h =>
    Prod.ext (by have := congrArg Prod.fst h; dsimp [f] at this; omega)
      (by have := congrArg Prod.snd h; dsimp [f] at this; omega)
  have himg : f '' {w | ReachOn (bondCfg (transCfg dx dy ω)) (fun _ => True) u w} =
      {w | ReachOn (bondCfg ω) (fun _ => True) (u.1 + dx, u.2 + dy) w} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (reachOn_transCfg dx dy ω _ h1 u x).mp hx
    · intro hw
      refine ⟨(w.1 - dx, w.2 - dy), ?_, Prod.ext (by omega) (by omega)⟩
      rw [reachOn_transCfg dx dy ω _ h1]
      have hweq : ((w.1 - dx, w.2 - dy).1 + dx, (w.1 - dx, w.2 - dy).2 + dy) = w :=
        Prod.ext (by omega) (by omega)
      rwa [hweq]
  unfold InfOn
  rw [← himg]
  exact (Set.infinite_image_iff hf_inj.injOn).symm

section FiniteEnergy

noncomputable def patchCfg (B : Finset Bond) (a : Bond → Bool) (ω : Config) : Config :=
  fun v => if bondOfSite v ∈ B then openCode (bondOfSite v) (a (bondOfSite v)) else ω v

lemma measurable_patchCfg (B : Finset Bond) (a : Bond → Bool) :
    Measurable (patchCfg B a) := by
  rw [measurable_pi_iff]
  intro v
  by_cases hv : bondOfSite v ∈ B
  · simp only [patchCfg, hv, ↓reduceIte]; exact measurable_const
  · simp only [patchCfg, hv, ↓reduceIte]; exact measurable_pi_apply v

lemma patchCfg_agrees_outside (B : Finset Bond) (a : Bond → Bool) (ω : Config)
    {b : Bond} (hb : b ∉ B) :
    patchCfg B a ω (siteOfBond b) = ω (siteOfBond b) := by
  have hbo : bondOfSite (siteOfBond b) ∉ B := by rwa [bondOfSite_siteOfBond]
  dsimp only [patchCfg]
  simp only [hbo, ↓reduceIte]

lemma bondCfg_patchCfg (B : Finset Bond) (a : Bond → Bool) (ω : Config) (b : Bond) :
    bondCfg (patchCfg B a ω) b = if b ∈ B then a b else bondCfg ω b := by
  by_cases hb : b ∈ B
  · simp only [hb, ↓reduceIte]
    apply openCode_isOpenPrimal
    dsimp only [patchCfg]
    rw [bondOfSite_siteOfBond]
    simp only [hb, ↓reduceIte]
  · simp only [hb, ↓reduceIte, bondCfg, isOpenPrimal, patchCfg_agrees_outside B a ω hb]

lemma finite_energy_patch {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (B : Finset Bond) (E : Set Config) (hEm : MeasurableSet E) (hpos : 0 < μ E)
    (c : Bond → Bool) :
    ∃ a₀ : Bond → Bool,
      0 < μ ((patchCfg B a₀ ⁻¹' E) ∩ {ω : Config | ∀ b ∈ B, bondCfg ω b = c b}) := by
  classical
  let F := B.image siteOfBond
  let cellOf (a : B → Bool) : Set Config :=
    {ω : Config | ∀ v ∈ F, ω v =
      openCode (bondOfSite v) (if hv : bondOfSite v ∈ B then a ⟨_, hv⟩ else false)}
  have hae : ∀ᵐ ω ∂μ, ∀ v ∈ F, ω v ≠ 0 := by
    filter_upwards [ae_nonzero hμ] with ω hω v _; exact hω v
  have hsub : {ω : Config | (∀ v ∈ F, ω v ≠ 0) ∧ ω ∈ E} ⊆ ⋃ a : B → Bool, (E ∩ cellOf a) := by
    intro ω ⟨hnz, hωE⟩
    let a : B → Bool := fun b => bondCfg ω b.1
    refine Set.mem_iUnion.mpr ⟨a, hωE, ?_⟩
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hbo : bondOfSite (siteOfBond b) ∈ B := by rwa [bondOfSite_siteOfBond]
    simp only [bondOfSite_siteOfBond, hb, ↓reduceDIte, a]
    exact eq_openCode_of_bondCfg (b := b)
      (hnz _ (Finset.mem_image_of_mem siteOfBond hb)) rfl
  have hE_ae : μ {ω : Config | (∀ v ∈ F, ω v ≠ 0) ∧ ω ∈ E} = μ E := by
    apply measure_congr
    filter_upwards [hae] with ω hω
    exact ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩
  have hpos_union : 0 < μ (⋃ a : B → Bool, (E ∩ cellOf a)) := by
    rw [← hE_ae] at hpos
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  have hex_a : ∃ a : B → Bool, 0 < μ (E ∩ cellOf a) := by
    by_contra hnone
    push Not at hnone
    have h0 : μ (⋃ a : B → Bool, (E ∩ cellOf a)) = 0 :=
      measure_iUnion_null (fun a => le_antisymm (hnone a) (bot_le))
    rw [h0] at hpos_union
    exact lt_irrefl _ hpos_union
  obtain ⟨a, ha_pos⟩ := hex_a
  let a₀ : Bond → Bool := fun b => if hb : b ∈ B then a ⟨b, hb⟩ else false
  refine ⟨a₀, ?_⟩
  let H : Set Config := patchCfg B a₀ ⁻¹' E
  have hHm : MeasurableSet H := hEm.preimage (measurable_patchCfg B a₀)
  have hH_out : ∀ ω₁ ω₂ : Config, (∀ v ∉ F, ω₁ v = ω₂ v) → (ω₁ ∈ H ↔ ω₂ ∈ H) := by
    intro ω₁ ω₂ heq
    have hpeq : patchCfg B a₀ ω₁ = patchCfg B a₀ ω₂ := by
      funext v
      by_cases hv : bondOfSite v ∈ B
      · simp [patchCfg, hv]
      · have hvF : v ∉ F := by
          intro hmem
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmem
          exact hv (by rwa [bondOfSite_siteOfBond])
        simp [patchCfg, hv, heq v hvF]
    simp only [H, Set.mem_preimage, hpeq]
  have heq_inter : E ∩ cellOf a = H ∩ cellOf a := by
    ext ω
    simp only [Set.mem_inter_iff, H, Set.mem_preimage]
    constructor
    · rintro ⟨hωE, hcell⟩
      refine ⟨?_, hcell⟩
      have hpeq : patchCfg B a₀ ω = ω := by
        funext v
        by_cases hv : bondOfSite v ∈ B
        · have hvF : v ∈ F := by
            rw [← siteOfBond_bondOfSite v]
            exact Finset.mem_image_of_mem siteOfBond hv
          have hc := hcell v hvF
          simp only [hv, ↓reduceDIte] at hc
          simp only [patchCfg, hv, ↓reduceIte, a₀, ↓reduceDIte]
          exact hc.symm
        · simp [patchCfg, hv]
      rwa [hpeq]
    · rintro ⟨hωH, hcell⟩
      refine ⟨?_, hcell⟩
      have hpeq : patchCfg B a₀ ω = ω := by
        funext v
        by_cases hv : bondOfSite v ∈ B
        · have hvF : v ∈ F := by
            rw [← siteOfBond_bondOfSite v]
            exact Finset.mem_image_of_mem siteOfBond hv
          have hc := hcell v hvF
          simp only [hv, ↓reduceDIte] at hc
          simp only [patchCfg, hv, ↓reduceIte, a₀, ↓reduceDIte]
          exact hc.symm
        · simp [patchCfg, hv]
      rwa [hpeq] at hωH
  let code₀ : Coord → Fin 3 := fun v => openCode (bondOfSite v) (a₀ (bondOfSite v))
  have hcell_eq : cellOf a = {ω : Config | ∀ v ∈ F, ω v = code₀ v} := by
    ext ω
    simp only [cellOf, Set.mem_ofPred_eq, code₀, a₀]
  rw [heq_inter, hcell_eq] at ha_pos
  rw [measurable_mask_indep hμ F code₀ H hHm hH_out] at ha_pos
  have hH_pos : 0 < μ H := by
    by_contra hle
    have h0 : μ H = 0 := le_antisymm (not_lt.mp hle) (bot_le)
    rw [h0, zero_mul] at ha_pos
    exact lt_irrefl _ ha_pos
  let code_c : Coord → Fin 3 := fun v => openCode (bondOfSite v) (c (bondOfSite v))
  let C_c : Set Config := {ω : Config | ∀ v ∈ F, ω v = code_c v}
  have hCc_sub : C_c ⊆ {ω : Config | ∀ b ∈ B, bondCfg ω b = c b} := by
    intro ω hω b hb
    apply openCode_isOpenPrimal
    have hv := hω (siteOfBond b) (Finset.mem_image_of_mem siteOfBond hb)
    simpa [code_c, bondOfSite_siteOfBond] using hv
  have hCc_prob : 0 < μ C_c := by
    let L := B.toList
    have hLnd : L.Nodup := Finset.nodup_toList B
    let P_c : (Bond → Bool) → Prop := fun g => ∀ b ∈ B, g b = c b
    have hP_eq : C_c ⊆ {ω : Config | P_c (bondCfg ω)} := by
      intro ω hω b hb; exact hCc_sub hω b hb
    have hP_sub : {ω : Config | (∀ b ∈ B, ω (siteOfBond b) ≠ 0) ∧ P_c (bondCfg ω)} ⊆ C_c := by
      intro ω ⟨hnz, hω⟩ v hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have := eq_openCode_of_bondCfg (b := b) (hnz b hb) (hω b hb)
      simpa [code_c, bondOfSite_siteOfBond] using this
    have hae_B : μ {ω : Config | P_c (bondCfg ω)} =
        μ {ω : Config | (∀ b ∈ B, ω (siteOfBond b) ≠ 0) ∧ P_c (bondCfg ω)} := by
      apply measure_congr
      filter_upwards [ae_nonzero hμ] with ω hω
      exact ⟨fun h => ⟨fun b _ => hω _, h⟩, fun h => h.2⟩
    have h_eq_C : μ C_c = μ {ω : Config | P_c (bondCfg ω)} := by
      apply le_antisymm (measure_mono hP_eq)
      rw [hae_B]
      exact measure_mono hP_sub
    rw [h_eq_C, prob_bond_eq_avgBool hμ L hLnd P_c (fun g₁ g₂ heq => by
      simp only [P_c]
      constructor <;> intro h b hb
      · rw [← heq b (Finset.mem_toList.mpr hb)]; exact h b hb
      · rw [heq b (Finset.mem_toList.mpr hb)]; exact h b hb)]
    have havg_pos : 0 < avgBool L (fun g => if P_c g then (1 : ℝ) else 0) (fun _ => false) := by
      have aux : ∀ L' : List Bond, L'.Nodup → ∀ g₀ : Bond → Bool,
          (∀ b ∈ B, b ∉ L' → g₀ b = c b) →
          1 ≤ sumBool L' (fun g => if P_c g then (1 : ℝ) else 0) g₀ := by
        intro L'
        induction L' with
        | nil =>
          intro _ g₀ hg
          have hP : P_c g₀ := fun b hb => hg b hb (List.not_mem_nil)
          simp [sumBool, hP]
        | cons b L' ih =>
          intro hnd' g₀ hg
          rcases List.nodup_cons.mp hnd' with ⟨hb_not, hL'nd⟩
          dsimp only [sumBool]
          have h0 : 0 ≤ sumBool L' (fun g => if P_c g then (1 : ℝ) else 0)
              (Function.update g₀ b false) := by
            have aux0 : ∀ M : List Bond, ∀ g',
                0 ≤ sumBool M (fun g => if P_c g then (1 : ℝ) else 0) g' := by
              intro M
              induction M with
              | nil => intro g'; dsimp only [sumBool]; split_ifs <;> norm_num
              | cons _ _ ihM => intro g'; exact add_nonneg (ihM _) (ihM _)
            exact aux0 L' _
          have h0' : 0 ≤ sumBool L' (fun g => if P_c g then (1 : ℝ) else 0)
              (Function.update g₀ b true) := by
            have aux0 : ∀ M : List Bond, ∀ g',
                0 ≤ sumBool M (fun g => if P_c g then (1 : ℝ) else 0) g' := by
              intro M
              induction M with
              | nil => intro g'; dsimp only [sumBool]; split_ifs <;> norm_num
              | cons _ _ ihM => intro g'; exact add_nonneg (ihM _) (ihM _)
            exact aux0 L' _
          cases hcb : c b
          · have ihf := ih hL'nd (Function.update g₀ b false) (fun b' hb' hb'L => by
              by_cases hbe : b' = b
              · subst hbe; simp [hcb]
              · rw [Function.update_of_ne hbe]; exact hg b' hb' (by simp [hbe, hb'L]))
            linarith
          · have iht := ih hL'nd (Function.update g₀ b true) (fun b' hb' hb'L => by
              by_cases hbe : b' = b
              · subst hbe; simp [hcb]
              · rw [Function.update_of_ne hbe]; exact hg b' hb' (by simp [hbe, hb'L]))
            linarith
      have h1 := aux L hLnd (fun _ => false) (fun b hb hbL =>
        absurd (Finset.mem_toList.mpr hb) hbL)
      unfold avgBool
      have hpow : (0 : ℝ) < (2 : ℝ) ^ L.length := by positivity
      exact div_pos (lt_of_lt_of_le zero_lt_one h1) hpow
    exact ENNReal.ofReal_pos.mpr havg_pos
  have hHC : 0 < μ (H ∩ C_c) := by
    rw [measurable_mask_indep hμ F code_c H hHm hH_out]
    exact ENNReal.mul_pos hH_pos.ne' hCc_prob.ne'
  exact lt_of_lt_of_le hHC (measure_mono (Set.inter_subset_inter_right H hCc_sub))

end FiniteEnergy

section TreePartition

def CompatAt {β : Type} (A B : Fin 3 → Finset β) (inA inB : Option (Fin 3)) : Prop :=
  (∀ i j : Fin 3, (some i ≠ inA) → (some j ≠ inB) → Disjoint (A i) (B j)) ∧
  (∀ i₀ : Fin 3, inA = some i₀ → ∀ j : Fin 3, (some j ≠ inB) → B j ⊆ A i₀) ∧
  (∀ j₀ : Fin 3, inB = some j₀ → ∀ i : Fin 3, (some i ≠ inA) → A i ⊆ B j₀)

lemma compatAt_inter {β : Type} [DecidableEq β] {A B : Fin 3 → Finset β}
    {inA inB : Option (Fin 3)} (h : CompatAt A B inA inB) (S : Finset β) :
    CompatAt (fun i => A i ∩ S) (fun j => B j ∩ S) inA inB := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    exact (h.1 i j hi hj).mono Finset.inter_subset_left Finset.inter_subset_left
  · intro i₀ hi₀ j hj
    exact Finset.inter_subset_inter_right (h.2.1 i₀ hi₀ j hj)
  · intro j₀ hj₀ i hi
    exact Finset.inter_subset_inter_right (h.2.2 j₀ hj₀ i hi)

lemma exists_two_ne_opt (x : Option (Fin 3)) :
    ∃ a b : Fin 3, a ≠ b ∧ some a ≠ x ∧ some b ≠ x := by
  rcases x with _ | k
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · rcases fin3_cases k with rfl | rfl | rfl
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩

lemma exists_ne_pair (a : Fin 3) (x : Option (Fin 3)) :
    ∃ b : Fin 3, b ≠ a ∧ some b ≠ x := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases x with _ | k
  · exact ⟨1, by decide, by decide⟩
  · rcases fin3_cases k with rfl | rfl | rfl <;> [exact ⟨1, by decide, by decide⟩;
      exact ⟨2, by decide, by decide⟩; exact ⟨1, by decide, by decide⟩]
  · exact ⟨0, by decide, by decide⟩
  · rcases fin3_cases k with rfl | rfl | rfl <;> [exact ⟨2, by decide, by decide⟩;
      exact ⟨0, by decide, by decide⟩; exact ⟨0, by decide, by decide⟩]
  · exact ⟨0, by decide, by decide⟩
  · rcases fin3_cases k with rfl | rfl | rfl <;> [exact ⟨1, by decide, by decide⟩;
      exact ⟨0, by decide, by decide⟩; exact ⟨0, by decide, by decide⟩]

lemma tree_partition_card_le {α β : Type} [DecidableEq α] [DecidableEq β] :
    ∀ (n : ℕ) (S : Finset β) (F : Finset α) (br : α → Fin 3 → Finset β),
      F.card ≤ n →
      (∀ v ∈ F, ∀ i : Fin 3, (br v i ∩ S).Nonempty) →
      (∀ v ∈ F, ∀ i j : Fin 3, i ≠ j → Disjoint (br v i ∩ S) (br v j ∩ S)) →
      (∀ v ∈ F, ∀ w ∈ F, v ≠ w → ∃ inA inB : Option (Fin 3),
        CompatAt (fun i => br v i ∩ S) (fun j => br w j ∩ S) inA inB) →
      F.card ≤ S.card := by
  intro n
  induction n with
  | zero =>
    intro S F _ hle _ _ _
    have h0 : F.card = 0 := Nat.le_zero.mp hle
    omega
  | succ n ih =>
    intro S F br hle hne hdisj hcomp
    by_cases hF : F = ∅
    · subst hF; simp
    have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
    let pairs : Finset (α × Fin 3) := F ×ˢ Finset.univ
    have hp_ne : pairs.Nonempty := by
      rcases hFne with ⟨v, hv⟩
      exact ⟨(v, 0), Finset.mem_product.mpr ⟨hv, Finset.mem_univ 0⟩⟩
    obtain ⟨⟨v₀, i₀⟩, hv₀p, hmin⟩ :=
      Finset.exists_min_image pairs (fun p => (br p.1 p.2 ∩ S).card) hp_ne
    have hv₀ : v₀ ∈ F := (Finset.mem_product.mp hv₀p).1
    let S' : Finset β := S \ (br v₀ i₀ ∩ S)
    let F' : Finset α := F.erase v₀
    have hF'card : F'.card ≤ n := by
      have hc : F'.card + 1 = F.card := Finset.card_erase_add_one hv₀
      omega
    have hS'sub : S' ⊆ S := Finset.sdiff_subset
    have hS'card : S'.card < S.card := by
      have hne0 := hne v₀ hv₀ i₀
      have hsub0 : br v₀ i₀ ∩ S ⊆ S := Finset.inter_subset_right
      have hcs : S'.card + (br v₀ i₀ ∩ S).card = S.card := by
        simpa [S', Finset.inter_eq_right.mpr hsub0] using
          Finset.card_sdiff_add_card_inter S (br v₀ i₀ ∩ S)
      have hcpos : 0 < (br v₀ i₀ ∩ S).card := Finset.card_pos.mpr hne0
      omega
    have hbr_inter : ∀ v i, br v i ∩ S' = (br v i ∩ S) \ (br v₀ i₀ ∩ S) := by
      intro v i
      ext x
      simp only [S', Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hne' : ∀ w ∈ F', ∀ j : Fin 3, (br w j ∩ S').Nonempty := by
      intro w hwF' j
      have hwF : w ∈ F := Finset.mem_of_mem_erase hwF'
      have hvw : v₀ ≠ w := (Finset.ne_of_mem_erase hwF').symm
      rw [hbr_inter w j, Finset.sdiff_nonempty]
      intro hsub
      obtain ⟨inA, inB, hcab⟩ := hcomp v₀ hv₀ w hwF hvw
      have hni₀ : some i₀ ≠ inA := by
        intro heq
        obtain ⟨k₁, k₂, hkne, hk1, hk2⟩ := exists_two_ne_opt inB
        have hs1 : br w k₁ ∩ S ⊆ br v₀ i₀ ∩ S := hcab.2.1 i₀ heq.symm k₁ hk1
        have hs2 : br w k₂ ∩ S ⊆ br v₀ i₀ ∩ S := hcab.2.1 i₀ heq.symm k₂ hk2
        have hdj : Disjoint (br w k₁ ∩ S) (br w k₂ ∩ S) := hdisj w hwF k₁ k₂ hkne
        have hsum : (br w k₁ ∩ S).card + (br w k₂ ∩ S).card ≤ (br v₀ i₀ ∩ S).card := by
          rw [← Finset.card_union_of_disjoint hdj]
          exact Finset.card_le_card (Finset.union_subset hs1 hs2)
        have hmin1 : (br v₀ i₀ ∩ S).card ≤ (br w k₁ ∩ S).card :=
          hmin (w, k₁) (Finset.mem_product.mpr ⟨hwF, Finset.mem_univ k₁⟩)
        have hpos2 : 0 < (br w k₂ ∩ S).card := Finset.card_pos.mpr (hne w hwF k₂)
        omega
      by_cases hj : some j = inB
      · obtain ⟨i₁, hi₁_ne, hi₁_opt⟩ := exists_ne_pair i₀ inA
        have hi₁_sub : br v₀ i₁ ∩ S ⊆ br w j ∩ S := hcab.2.2 j hj.symm i₁ hi₁_opt
        have hdj : Disjoint (br v₀ i₁ ∩ S) (br v₀ i₀ ∩ S) := hdisj v₀ hv₀ i₁ i₀ hi₁_ne
        have hsub' : br v₀ i₁ ∩ S ⊆ br v₀ i₀ ∩ S := hi₁_sub.trans hsub
        obtain ⟨x, hx⟩ := hne v₀ hv₀ i₁
        exact Finset.disjoint_left.mp hdj hx (hsub' hx)
      · have hdj : Disjoint (br v₀ i₀ ∩ S) (br w j ∩ S) := hcab.1 i₀ j hni₀ hj
        obtain ⟨x, hx⟩ := hne w hwF j
        exact Finset.disjoint_right.mp hdj hx (hsub hx)
    have hdisj' : ∀ w ∈ F', ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
        Disjoint (br w j₁ ∩ S') (br w j₂ ∩ S') := by
      intro w hwF' j₁ j₂ hjne
      have hwF := Finset.mem_of_mem_erase hwF'
      exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
        Finset.disjoint_left.mp (hdisj w hwF j₁ j₂ hjne)
          (Finset.inter_subset_inter_left hS'sub hx1)
          (Finset.inter_subset_inter_left hS'sub hx2)
    have hcomp' : ∀ u ∈ F', ∀ w ∈ F', u ≠ w → ∃ inA inB : Option (Fin 3),
        CompatAt (fun i => br u i ∩ S') (fun j => br w j ∩ S') inA inB := by
      intro u huF' w hwF' huw
      obtain ⟨inA, inB, hc⟩ := hcomp u (Finset.mem_of_mem_erase huF') w
        (Finset.mem_of_mem_erase hwF') huw
      refine ⟨inA, inB, ?_⟩
      have heq_s : ∀ v i, br v i ∩ S' = (br v i ∩ S) ∩ S' := by
        intro v i
        ext x
        simp only [Finset.mem_inter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hS'sub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      simp only [heq_s]
      exact compatAt_inter hc S'
    have hrec := ih S' F' br hF'card hne' hdisj' hcomp'
    have hFc : F.card = F'.card + 1 := (Finset.card_erase_add_one hv₀).symm
    omega

end TreePartition

section TrifAndComb

def unitNeighbors (v : Coord) : Finset Coord :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)}

lemma adjOn_mem_unitNeighbors {g : Bond → Bool} {a : Coord → Prop} {v u : Coord}
    (h : adjOn g a v u) : u ∈ unitNeighbors v := by
  have hd := adjOn_step_dist h
  rcases v with ⟨vx, vy⟩
  rcases u with ⟨ux, uy⟩
  simp only [unitNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

lemma unitNeighbors_trans (dx dy : ℤ) (v u : Coord) :
    u ∈ unitNeighbors v ↔ (u.1 + dx, u.2 + dy) ∈ unitNeighbors (v.1 + dx, v.2 + dy) := by
  rcases v with ⟨vx, vy⟩
  rcases u with ⟨ux, uy⟩
  simp only [unitNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

lemma adjOn_transBond_rel {dx dy : ℤ} {ω : Config} {a b : Coord → Prop}
    (hab : ∀ z : Coord, a z ↔ b (z.1 + dx, z.2 + dy)) {u w : Coord} :
    adjOn (bondCfg (transCfg dx dy ω)) a u w ↔
      adjOn (bondCfg ω) b (u.1 + dx, u.2 + dy) (w.1 + dx, w.2 + dy) := by
  rcases u with ⟨ux, uy⟩
  rcases w with ⟨wx, wy⟩
  constructor
  · rintro ⟨hu, hw, e, he, hs⟩
    refine ⟨(hab (ux, uy)).mp hu, (hab (wx, wy)).mp hw, transBond dx dy e, ?_, ?_⟩
    · simp only [bondCfg, decide_eq_true_iff] at he ⊢
      exact (isOpenPrimal_transCfg dx dy ω e).mp he
    · rcases e with ⟨⟨i, j⟩, bv⟩
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases bv <;>
        simp only [bondStart, bondEnd, transBond, Bool.false_eq_true, ↓reduceIte,
          Prod.mk.injEq] at h1 h2 ⊢
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨hu, hw, ⟨⟨i, j⟩, bv⟩, he, hs⟩
    refine ⟨(hab (ux, uy)).mpr hu, (hab (wx, wy)).mpr hw, ((i - dx, j - dy), bv), ?_, ?_⟩
    · have htr : transBond dx dy ((i - dx, j - dy), bv) = ((i, j), bv) := by
        simp only [transBond, sub_add_cancel]
      simp only [bondCfg, decide_eq_true_iff] at he ⊢
      exact (isOpenPrimal_transCfg dx dy ω ((i - dx, j - dy), bv)).mpr (htr ▸ he)
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases bv <;>
        simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h1 h2 ⊢
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

lemma reachOn_transCfg_rel (dx dy : ℤ) (ω : Config) (a b : Coord → Prop)
    (hab : ∀ z : Coord, a z ↔ b (z.1 + dx, z.2 + dy)) (u w : Coord) :
    ReachOn (bondCfg (transCfg dx dy ω)) a u w ↔
      ReachOn (bondCfg ω) b (u.1 + dx, u.2 + dy) (w.1 + dx, w.2 + dy) := by
  constructor
  · intro h
    induction h with
    | refl => exact ReachOn.refl
    | step _ hadj ih => exact ReachOn.step ih ((adjOn_transBond_rel hab).mp hadj)
  · intro h
    have aux : ∀ p q, ReachOn (bondCfg ω) b p q →
        ReachOn (bondCfg (transCfg dx dy ω)) a (p.1 - dx, p.2 - dy) (q.1 - dx, q.2 - dy) := by
      intro p q hpq
      induction hpq with
      | refl => exact ReachOn.refl
      | @step y z _ hadj ih =>
        have hadj' : adjOn (bondCfg (transCfg dx dy ω)) a
            (y.1 - dx, y.2 - dy) (z.1 - dx, z.2 - dy) := by
          rw [adjOn_transBond_rel hab]
          have hy : ((y.1 - dx, y.2 - dy).1 + dx, (y.1 - dx, y.2 - dy).2 + dy) = y :=
            Prod.ext (by omega) (by omega)
          have hz : ((z.1 - dx, z.2 - dy).1 + dx, (z.1 - dx, z.2 - dy).2 + dy) = z :=
            Prod.ext (by omega) (by omega)
          rwa [hy, hz]
        exact ReachOn.step ih hadj'
    have h' := aux _ _ h
    have hu : ((u.1 + dx, u.2 + dy).1 - dx, (u.1 + dx, u.2 + dy).2 - dy) = u :=
      Prod.ext (by omega) (by omega)
    have hw : ((w.1 + dx, w.2 + dy).1 - dx, (w.1 + dx, w.2 + dy).2 - dy) = w :=
      Prod.ext (by omega) (by omega)
    rwa [hu, hw] at h'

lemma infOn_transCfg_rel (dx dy : ℤ) (ω : Config) (a b : Coord → Prop)
    (hab : ∀ z : Coord, a z ↔ b (z.1 + dx, z.2 + dy)) (u : Coord) :
    InfOn (bondCfg (transCfg dx dy ω)) a u ↔
      InfOn (bondCfg ω) b (u.1 + dx, u.2 + dy) := by
  let f : Coord → Coord := fun z => (z.1 + dx, z.2 + dy)
  have hf_inj : Function.Injective f := fun p q h =>
    Prod.ext (by have := congrArg Prod.fst h; dsimp [f] at this; omega)
      (by have := congrArg Prod.snd h; dsimp [f] at this; omega)
  have himg : f '' {w | ReachOn (bondCfg (transCfg dx dy ω)) a u w} =
      {w | ReachOn (bondCfg ω) b (u.1 + dx, u.2 + dy) w} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (reachOn_transCfg_rel dx dy ω a b hab u x).mp hx
    · intro hw
      refine ⟨(w.1 - dx, w.2 - dy), ?_, Prod.ext (by omega) (by omega)⟩
      rw [reachOn_transCfg_rel dx dy ω a b hab]
      have hweq : ((w.1 - dx, w.2 - dy).1 + dx, (w.1 - dx, w.2 - dy).2 + dy) = w :=
        Prod.ext (by omega) (by omega)
      rwa [hweq]
  unfold InfOn
  rw [← himg]
  exact (Set.infinite_image_iff hf_inj.injOn).symm

def IsTrif (g : Bond → Bool) (v : Coord) : Prop :=
  ∃ u : Fin 3 → Coord,
    (∀ k : Fin 3, u k ∈ unitNeighbors v) ∧
    (∀ k : Fin 3, adjOn g (fun _ => True) v (u k)) ∧
    (∀ k : Fin 3, InfOn g (fun z => z ≠ v) (u k)) ∧
    (∀ i j : Fin 3, i ≠ j → ¬ ReachOn g (fun z => z ≠ v) (u i) (u j))

lemma adjOn_true_iff_reachInBox1 (g : Bond → Bool) (v u : Coord) :
    adjOn g (fun _ => True) v u ↔
      ∃ b ∈ boxBonds (max (max v.1.natAbs v.2.natAbs) (max u.1.natAbs u.2.natAbs)),
        g b = true ∧
        ((bondStart b = v ∧ bondEnd b = u) ∨ (bondStart b = u ∧ bondEnd b = v)) := by
  let R := max (max v.1.natAbs v.2.natAbs) (max u.1.natAbs u.2.natAbs)
  constructor
  · rintro ⟨_, _, b, hb, hs⟩
    have hvR : v ∈ boxVerts R := by rw [mem_boxVerts]; omega
    have huR : u ∈ boxVerts R := by rw [mem_boxVerts]; omega
    have hbR : b ∈ boxBonds R := by
      rw [mem_boxBonds]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hvR, h2 ▸ huR⟩
      · exact ⟨h1 ▸ huR, h2 ▸ hvR⟩
    exact ⟨b, hbR, hb, hs⟩
  · rintro ⟨b, _, hb, hs⟩
    exact ⟨trivial, trivial, b, hb, hs⟩

lemma measurableSet_adjOn_true (v u : Coord) :
    MeasurableSet {ω : Config | adjOn (bondCfg ω) (fun _ => True) v u} := by
  let R := max (max v.1.natAbs v.2.natAbs) (max u.1.natAbs u.2.natAbs)
  let P : (Bond → Bool) → Prop := fun g => adjOn g (fun _ => True) v u
  change MeasurableSet {ω : Config | P (bondCfg ω)}
  refine measurableSet_bondFinset_dep (boxBonds R) fun g₁ g₂ hg => ?_
  dsimp only [P]
  rw [adjOn_true_iff_reachInBox1 g₁ v u, adjOn_true_iff_reachInBox1 g₂ v u]
  constructor <;> rintro ⟨b, hbR, hb, hs⟩ <;> refine ⟨b, hbR, ?_, hs⟩
  · rw [← hg b hbR]; exact hb
  · rw [hg b hbR]; exact hb

lemma measurableSet_isTrif (v : Coord) :
    MeasurableSet {ω : Config | IsTrif (bondCfg ω) v} := by
  have heq : {ω : Config | IsTrif (bondCfg ω) v} =
      ⋃ u₀ ∈ unitNeighbors v, ⋃ u₁ ∈ unitNeighbors v, ⋃ u₂ ∈ unitNeighbors v,
        ({ω | adjOn (bondCfg ω) (fun _ => True) v u₀} ∩
          {ω | adjOn (bondCfg ω) (fun _ => True) v u₁} ∩
          {ω | adjOn (bondCfg ω) (fun _ => True) v u₂} ∩
          {ω | InfOn (bondCfg ω) (fun z => z ≠ v) u₀} ∩
          {ω | InfOn (bondCfg ω) (fun z => z ≠ v) u₁} ∩
          {ω | InfOn (bondCfg ω) (fun z => z ≠ v) u₂} ∩
          {ω | ¬ ReachOn (bondCfg ω) (fun z => z ≠ v) u₀ u₁} ∩
          {ω | ¬ ReachOn (bondCfg ω) (fun z => z ≠ v) u₀ u₂} ∩
          {ω | ¬ ReachOn (bondCfg ω) (fun z => z ≠ v) u₁ u₂}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, IsTrif]
    constructor
    · rintro ⟨u, hun, hadj, hinf, hdis⟩
      refine ⟨u 0, hun 0, u 1, hun 1, u 2, hun 2, ?_⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨hadj 0, hadj 1⟩, hadj 2⟩, hinf 0⟩, hinf 1⟩, hinf 2⟩,
        hdis 0 1 (by decide)⟩, hdis 0 2 (by decide)⟩, hdis 1 2 (by decide)⟩
    · rintro ⟨u₀, hu0, u₁, hu1, u₂, hu2,
        ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, i0⟩, i1⟩, i2⟩, d01⟩, d02⟩, d12⟩⟩
      let u : Fin 3 → Coord := ![u₀, u₁, u₂]
      refine ⟨u, ?_, ?_, ?_, ?_⟩
      · intro k; rcases fin3_cases k with rfl | rfl | rfl <;> assumption
      · intro k; rcases fin3_cases k with rfl | rfl | rfl <;> assumption
      · intro k; rcases fin3_cases k with rfl | rfl | rfl <;> assumption
      · intro i j hij
        rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          try (exact absurd rfl hij)
        · exact d01
        · exact d02
        · exact fun h => d01 h.symm
        · exact d12
        · exact fun h => d02 h.symm
        · exact fun h => d12 h.symm
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun u₀ _ =>
    Finset.measurableSet_biUnion _ fun u₁ _ =>
    Finset.measurableSet_biUnion _ fun u₂ _ => ?_
  exact (((((((((measurableSet_adjOn_true v u₀).inter
    (measurableSet_adjOn_true v u₁)).inter
    (measurableSet_adjOn_true v u₂)).inter
    (measurableSet_infOn _ u₀)).inter
    (measurableSet_infOn _ u₁)).inter
    (measurableSet_infOn _ u₂)).inter
    (measurableSet_reachOn _ u₀ u₁).compl).inter
    (measurableSet_reachOn _ u₀ u₂).compl).inter
    (measurableSet_reachOn _ u₁ u₂).compl)

lemma isTrif_transCfg (dx dy : ℤ) (ω : Config) (v : Coord) :
    IsTrif (bondCfg (transCfg dx dy ω)) v ↔ IsTrif (bondCfg ω) (v.1 + dx, v.2 + dy) := by
  have hab : ∀ z : Coord, (z ≠ v) ↔ ((z.1 + dx, z.2 + dy) ≠ (v.1 + dx, v.2 + dy)) := by
    intro z
    simp only [ne_eq, Prod.ext_iff]
    constructor <;> intro h ⟨h1, h2⟩ <;> apply h <;> exact ⟨by omega, by omega⟩
  have habT : ∀ z : Coord, (fun _ : Coord => True) z ↔
      (fun _ : Coord => True) (z.1 + dx, z.2 + dy) := fun _ => Iff.rfl
  constructor
  · rintro ⟨u, hun, hadj, hinf, hdis⟩
    let u' : Fin 3 → Coord := fun k => ((u k).1 + dx, (u k).2 + dy)
    refine ⟨u', ?_, ?_, ?_, ?_⟩
    · intro k; exact (unitNeighbors_trans dx dy v (u k)).mp (hun k)
    · intro k
      exact (adjOn_transBond_rel (b := fun _ : Coord => True) habT).mp (hadj k)
    · intro k
      exact (infOn_transCfg_rel dx dy ω (fun z => z ≠ v)
        (fun z => z ≠ (v.1 + dx, v.2 + dy)) hab (u k)).mp (hinf k)
    · intro i j hij hr
      exact hdis i j hij ((reachOn_transCfg_rel dx dy ω _ _ hab (u i) (u j)).mpr hr)
  · rintro ⟨u', hun', hadj', hinf', hdis'⟩
    let u : Fin 3 → Coord := fun k => ((u' k).1 - dx, (u' k).2 - dy)
    have hu'_eq : ∀ k, ((u k).1 + dx, (u k).2 + dy) = u' k := fun k =>
      Prod.ext (by dsimp [u]; omega) (by dsimp [u]; omega)
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [unitNeighbors_trans dx dy v (u k), hu'_eq k]
      exact hun' k
    · intro k
      rw [adjOn_transBond_rel (b := fun _ : Coord => True) habT, hu'_eq k]
      exact hadj' k
    · intro k
      rw [infOn_transCfg_rel dx dy ω (fun z => z ≠ v)
        (fun z => z ≠ (v.1 + dx, v.2 + dy)) hab (u k), hu'_eq k]
      exact hinf' k
    · intro i j hij hr
      apply hdis' i j hij
      rw [← hu'_eq i, ← hu'_eq j]
      exact (reachOn_transCfg_rel dx dy ω _ _ hab (u i) (u j)).mp hr

def optBranch {β : Type} [DecidableEq β] (b : Fin 3 → Finset β) (x : β) : Option (Fin 3) :=
  if x ∈ b 0 then some 0 else if x ∈ b 1 then some 1 else if x ∈ b 2 then some 2 else none

lemma optBranch_spec {β : Type} [DecidableEq β] {b : Fin 3 → Finset β}
    (hd : ∀ i j : Fin 3, i ≠ j → Disjoint (b i) (b j)) (x : β) :
    (∀ k : Fin 3, optBranch b x = some k → x ∈ b k) ∧
    (∀ i : Fin 3, some i ≠ optBranch b x → x ∉ b i) := by
  dsimp only [optBranch]
  constructor
  · intro k hk
    by_cases h0 : x ∈ b 0
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hk; rwa [← hk]
    · by_cases h1 : x ∈ b 1
      · simp only [h0, ↓reduceIte, h1, Option.some.injEq] at hk; rwa [← hk]
      · by_cases h2 : x ∈ b 2
        · simp only [h0, ↓reduceIte, h1, h2, Option.some.injEq] at hk; rwa [← hk]
        · simp only [h0, ↓reduceIte, h1, h2, reduceCtorEq] at hk
  · intro i hi hxi
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [hxi, ↓reduceIte, ne_eq, not_true_eq_false] at hi
    · by_cases h0 : x ∈ b 0
      · exact Finset.disjoint_left.mp (hd 0 1 (by decide)) h0 hxi
      · simp only [h0, ↓reduceIte, hxi, ne_eq, not_true_eq_false] at hi
    · by_cases h0 : x ∈ b 0
      · exact Finset.disjoint_left.mp (hd 0 2 (by decide)) h0 hxi
      · by_cases h1 : x ∈ b 1
        · exact Finset.disjoint_left.mp (hd 1 2 (by decide)) h1 hxi
        · simp only [h0, ↓reduceIte, h1, hxi, ne_eq, not_true_eq_false] at hi

lemma isTrif_box_card_le (g : Bond → Bool) {M : ℕ} (hM : 1 ≤ M)
    [DecidablePred fun v => IsTrif g v] :
    ((boxVerts (M - 1)).filter fun v => IsTrif g v).card ≤ 4 * (2 * M + 1) := by
  classical
  let F := (boxVerts (M - 1)).filter fun v => IsTrif g v
  let uOf : Coord → Fin 3 → Coord := fun v =>
    if hv : IsTrif g v then Classical.choose hv else fun _ => v
  have huOf_spec : ∀ v ∈ F, (∀ k : Fin 3, uOf v k ∈ unitNeighbors v) ∧
      (∀ k : Fin 3, adjOn g (fun _ => True) v (uOf v k)) ∧
      (∀ k : Fin 3, InfOn g (fun z => z ≠ v) (uOf v k)) ∧
      (∀ i j : Fin 3, i ≠ j → ¬ ReachOn g (fun z => z ≠ v) (uOf v i) (uOf v j)) := by
    intro v hv
    have hv' : IsTrif g v := (Finset.mem_filter.mp hv).2
    simp only [uOf, hv', ↓reduceDIte]
    exact Classical.choose_spec hv'
  let br : Coord → Fin 3 → Finset Coord := fun v k =>
    (boxVerts M).filter fun z => ReachInBox g (fun x => x ≠ v) M (uOf v k) z
  have hu_box : ∀ v ∈ F, ∀ k : Fin 3, uOf v k ∈ boxVerts M ∧ uOf v k ≠ v := by
    intro v hv k
    have hvM1 : v ∈ boxVerts (M - 1) := (Finset.mem_filter.mp hv).1
    have hspec := huOf_spec v hv
    have hun := hspec.1 k
    have hadj := hspec.2.1 k
    have hne : uOf v k ≠ v := by
      have hd := adjOn_step_dist hadj
      intro he
      rw [he] at hd
      omega
    have huM : uOf v k ∈ boxVerts M := by
      rw [mem_boxVerts] at hvM1 ⊢
      simp only [unitNeighbors, Finset.mem_insert, Finset.mem_singleton] at hun
      rcases hun with h | h | h | h <;>
        (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
         dsimp at h1 h2; omega)
    exact ⟨huM, hne⟩
  have hne : ∀ v ∈ F, ∀ k : Fin 3, (br v k ∩ bdryVerts M).Nonempty := by
    intro v hv k
    have hinf := (huOf_spec v hv).2.2.1 k
    have ⟨huM, _⟩ := hu_box v hv k
    obtain ⟨w, hw_b, hxw⟩ := (infOn_iff_forall_hitsBdry g _ _).mp hinf M huM
    refine ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨bdryVerts_sub_boxVerts M hw_b, hxw⟩, hw_b⟩⟩
  have hdisj : ∀ v ∈ F, ∀ i j : Fin 3, i ≠ j → Disjoint (br v i) (br v j) := by
    intro v hv i j hij
    refine Finset.disjoint_left.mpr fun z hzi hzj => ?_
    have hi : ReachInBox g (fun x => x ≠ v) M (uOf v i) z := (Finset.mem_filter.mp hzi).2
    have hj : ReachInBox g (fun x => x ≠ v) M (uOf v j) z := (Finset.mem_filter.mp hzj).2
    exact (huOf_spec v hv).2.2.2 i j hij (hi.to_reachOn.trans hj.to_reachOn.symm)
  have hcomp_raw : ∀ v ∈ F, ∀ w ∈ F, v ≠ w →
      CompatAt (br v) (br w) (optBranch (br v) w) (optBranch (br w) v) := by
    intro v hv w hw hvw
    have hvw_mem : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
        ∀ i j : Fin 3, some i ≠ optBranch (br a) b → some j ≠ optBranch (br b) a →
        Disjoint (br a i) (br b j) := by
      intro a ha b hb hab i j hi hj
      have ha_sp := optBranch_spec (hdisj a ha) b
      have hb_sp := optBranch_spec (hdisj b hb) a
      have hba : b ∉ br a i := ha_sp.2 i hi
      have hab_not : a ∉ br b j := hb_sp.2 j hj
      refine Finset.disjoint_left.mpr fun z hza hzb => ?_
      have hza_r : ReachInBox g (fun x => x ≠ a) M (uOf a i) z := (Finset.mem_filter.mp hza).2
      have hzb_r : ReachInBox g (fun x => x ≠ b) M (uOf b j) z := (Finset.mem_filter.mp hzb).2
      have haM : a ∈ boxVerts M :=
        boxVerts_mono (Nat.sub_le M 1) (Finset.mem_filter.mp ha).1
      have hbM : b ∈ boxVerts M :=
        boxVerts_mono (Nat.sub_le M 1) (Finset.mem_filter.mp hb).1
      have hnot_r : ¬ ReachInBox g (fun x => x ≠ b) M (uOf b j) a := fun hr =>
        hab_not (Finset.mem_filter.mpr ⟨haM, hr⟩)
      have hzb_av : ReachInBox g (fun x => x ≠ a) M (uOf b j) z :=
        (hzb_r.avoid_of_not_reach hnot_r).mono_allowed fun _ hx => ⟨hx.2, hx.1.2⟩
      have hu_in_bj : uOf b j ∈ br b j := Finset.mem_filter.mpr
        ⟨(hu_box b hb j).1, ReachOn.refl⟩
      have hu_ne_a : uOf b j ≠ a := fun he => hab_not (he ▸ hu_in_bj)
      have hadj_bu : adjOn g (fun x => x ≠ a ∧ x ∈ boxVerts M) (uOf b j) b := by
        have h1 := adjOn_symm ((huOf_spec b hb).2.1 j)
        exact ⟨⟨hu_ne_a, (hu_box b hb j).1⟩, ⟨hab.symm, hbM⟩, h1.2.2⟩
      have hab_r : ReachInBox g (fun x => x ≠ a) M (uOf a i) b :=
        ReachOn.step (hza_r.trans hzb_av.symm) hadj_bu
      exact hba (Finset.mem_filter.mpr ⟨hbM, hab_r⟩)
    have hnest : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
        ∀ i₀ : Fin 3, optBranch (br a) b = some i₀ →
        ∀ j : Fin 3, some j ≠ optBranch (br b) a → br b j ⊆ br a i₀ := by
      intro a ha b hb hab i₀ hi₀ j hj z hz
      have hwa : b ∈ br a i₀ := (optBranch_spec (hdisj a ha) b).1 i₀ hi₀
      have hab_not : a ∉ br b j := (optBranch_spec (hdisj b hb) a).2 j hj
      have haM : a ∈ boxVerts M :=
        boxVerts_mono (Nat.sub_le M 1) (Finset.mem_filter.mp ha).1
      have hbM : b ∈ boxVerts M :=
        boxVerts_mono (Nat.sub_le M 1) (Finset.mem_filter.mp hb).1
      have hzM : z ∈ boxVerts M := (Finset.mem_filter.mp hz).1
      have hzb_r : ReachInBox g (fun x => x ≠ b) M (uOf b j) z := (Finset.mem_filter.mp hz).2
      have hnot_r : ¬ ReachInBox g (fun x => x ≠ b) M (uOf b j) a := fun hr =>
        hab_not (Finset.mem_filter.mpr ⟨haM, hr⟩)
      have hzb_av : ReachInBox g (fun x => x ≠ a) M (uOf b j) z :=
        (hzb_r.avoid_of_not_reach hnot_r).mono_allowed fun _ hx => ⟨hx.2, hx.1.2⟩
      have hu_in_bj : uOf b j ∈ br b j := Finset.mem_filter.mpr
        ⟨(hu_box b hb j).1, ReachOn.refl⟩
      have hu_ne_a : uOf b j ≠ a := fun he => hab_not (he ▸ hu_in_bj)
      have hadj_bu : adjOn g (fun x => x ≠ a ∧ x ∈ boxVerts M) b (uOf b j) := by
        have h1 := (huOf_spec b hb).2.1 j
        exact ⟨⟨hab.symm, hbM⟩, ⟨hu_ne_a, (hu_box b hb j).1⟩, h1.2.2⟩
      have haw_r : ReachInBox g (fun x => x ≠ a) M (uOf a i₀) b := (Finset.mem_filter.mp hwa).2
      have haz_r : ReachInBox g (fun x => x ≠ a) M (uOf a i₀) z :=
        (ReachOn.step haw_r hadj_bu).trans hzb_av
      exact Finset.mem_filter.mpr ⟨hzM, haz_r⟩
    refine ⟨hvw_mem v hv w hw hvw, hnest v hv w hw hvw, ?_⟩
    intro j₀ hj₀ i hi
    exact hnest w hw v hv hvw.symm j₀ hj₀ i hi
  have hle_bdry : F.card ≤ (bdryVerts M).card := by
    refine tree_partition_card_le F.card (bdryVerts M) F br le_rfl hne ?_ ?_
    · intro v hv i j hij
      exact (hdisj v hv i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
    · intro v hv w hw hvw
      exact ⟨optBranch (br v) w, optBranch (br w) v,
        compatAt_inter (hcomp_raw v hv w hw hvw) (bdryVerts M)⟩
  exact hle_bdry.trans (card_bdryVerts_le M)

lemma prob_isTrif_eq_zero {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) (v : Coord) :
    μ {ω : Config | IsTrif (bondCfg ω) v} = 0 := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.1
  let E : Coord → Set Config := fun z => {ω : Config | IsTrif (bondCfg ω) z}
  have htrans_m : ∀ z : Coord, μ (E z) = μ (E (0, 0)) := by
    intro z
    have hpre : transCfg z.1 z.2 ⁻¹' E (0, 0) = E z := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, isTrif_transCfg, zero_add]
    rw [← hpre]
    have hmap := congrArg (fun ν => ν (E (0, 0)))
      (map_config_eq_self hμ (transSiteEquiv z.1 z.2) (Equiv.refl (Fin 3)) rfl)
    have hmeas : Measurable (transCfg z.1 z.2) := measurable_mapCfg _ _
    change (μ.map (transCfg z.1 z.2)) (E (0, 0)) = μ (E (0, 0)) at hmap
    rw [Measure.map_apply hmeas (measurableSet_isTrif (0, 0))] at hmap
    exact hmap
  by_contra hne0
  have hpos : 0 < μ (E (0, 0)) := lt_of_le_of_ne bot_le (fun h => hne0 (htrans_m v ▸ h.symm))
  have hne_top : μ (E (0, 0)) ≠ ⊤ := measure_ne_top μ _
  have hr_pos : 0 < (μ (E (0, 0))).toReal := ENNReal.toReal_pos hpos.ne' hne_top
  obtain ⟨N, hN⟩ := exists_nat_gt (12 / (μ (E (0, 0))).toReal)
  let M := max N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N 1
  have hM_real : 12 / (μ (E (0, 0))).toReal < (M : ℝ) := lt_of_lt_of_le hN hNM
  have hM_mul : 12 < (M : ℝ) * (μ (E (0, 0))).toReal := (div_lt_iff₀ hr_pos).mp hM_real
  have hbound : ∀ ω : Config,
      (∑ z ∈ boxVerts (M - 1), (E z).indicator (fun _ => (1 : ENNReal)) ω) ≤
        ((4 * (2 * M + 1) : ℕ) : ENNReal) := by
    intro ω
    simp only [Set.indicator_apply]
    rw [Finset.sum_boole]
    exact Nat.cast_le.mpr (isTrif_box_card_le (bondCfg ω) hM1)
  have hsum_le : (∑ z ∈ boxVerts (M - 1), μ (E z)) ≤ ((4 * (2 * M + 1) : ℕ) : ENNReal) := by
    have h1 : ∀ z ∈ boxVerts (M - 1),
        μ (E z) = ∫⁻ ω, (E z).indicator (fun _ => (1 : ENNReal)) ω ∂μ := fun z _ =>
      (lintegral_indicator_one (measurableSet_isTrif z)).symm
    rw [Finset.sum_congr rfl h1]
    rw [← lintegral_finsetSum _ fun z _ =>
      Measurable.indicator measurable_const (measurableSet_isTrif z)]
    calc ∫⁻ ω, ∑ z ∈ boxVerts (M - 1), (E z).indicator (fun _ => (1 : ENNReal)) ω ∂μ
        ≤ ∫⁻ _, ((4 * (2 * M + 1) : ℕ) : ENNReal) ∂μ := lintegral_mono hbound
      _ = ((4 * (2 * M + 1) : ℕ) : ENNReal) * μ Set.univ := lintegral_const _
      _ = ((4 * (2 * M + 1) : ℕ) : ENNReal) := by simp [measure_univ]
  have hbox_card : (boxVerts (M - 1)).card = (2 * M - 1) ^ 2 := by
    simp only [boxVerts, Finset.card_product, card_boxVerts_eq]
    have hc : 2 * (M - 1) + 1 = 2 * M - 1 := by omega
    rw [hc, sq]
  have hsum_eq : (∑ z ∈ boxVerts (M - 1), μ (E z)) =
      (((2 * M - 1) ^ 2 : ℕ) : ENNReal) * μ (E (0, 0)) := by
    simp only [htrans_m, Finset.sum_const, nsmul_eq_mul, hbox_card]
  rw [hsum_eq] at hsum_le
  have hleft_eq : (((2 * M - 1) ^ 2 : ℕ) : ENNReal) * μ (E (0, 0)) =
      ENNReal.ofReal (((((2 * M - 1) ^ 2 : ℕ) : ℝ) * (μ (E (0, 0))).toReal)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal hne_top]
  have hright_eq : ((4 * (2 * M + 1) : ℕ) : ENNReal) =
      ENNReal.ofReal (((4 * (2 * M + 1) : ℕ) : ℝ)) := (ENNReal.ofReal_natCast _).symm
  rw [hleft_eq, hright_eq] at hsum_le
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_le
  have h4M : ((4 * (2 * M + 1) : ℕ) : ℝ) ≤ 12 * (M : ℝ) := by
    have : 4 * (2 * M + 1) ≤ 12 * M := by omega
    exact_mod_cast this
  have hM2 : (M : ℝ) ^ 2 ≤ (((2 * M - 1) ^ 2 : ℕ) : ℝ) := by
    have hnat : M ^ 2 ≤ (2 * M - 1) ^ 2 := by
      apply Nat.pow_le_pow_left
      omega
    exact_mod_cast hnat
  have hlt1 : 12 * (M : ℝ) < ((M : ℝ) ^ 2) * (μ (E (0, 0))).toReal := by
    nlinarith [show (0 : ℝ) < (M : ℝ) by exact_mod_cast (by omega : 0 < M)]
  have hlt2 : ((M : ℝ) ^ 2) * (μ (E (0, 0))).toReal ≤
      (((2 * M - 1) ^ 2 : ℕ) : ℝ) * (μ (E (0, 0))).toReal :=
    mul_le_mul_of_nonneg_right hM2 hr_pos.le
  linarith

def combDist (u : Coord) : ℕ := u.1.natAbs + u.2.natAbs

def combParent (u : Coord) : Coord :=
  if u.1 > 0 then (u.1 - 1, u.2)
  else if u.1 < 0 then (u.1 + 1, u.2)
  else if u.2 > 0 then (u.1, u.2 - 1)
  else if u.2 < 0 then (u.1, u.2 + 1)
  else (0, 0)

def combBond (u : Coord) : Bond :=
  if u.1 > 0 then ((u.1 - 1, u.2), false)
  else if u.1 < 0 then (u, false)
  else if u.2 > 0 then ((u.1, u.2 - 1), true)
  else (u, true)

lemma combParent_zero : combParent (0, 0) = (0, 0) := by
  simp [combParent]

lemma combDist_combParent {u : Coord} (hu : u ≠ (0, 0)) :
    combDist (combParent u) + 1 = combDist u := by
  rcases u with ⟨x, y⟩
  simp only [ne_eq, Prod.mk.injEq] at hu
  dsimp only [combParent, combDist]
  split_ifs <;> omega

lemma combParent_mem_boxVerts {n : ℕ} {u : Coord} (hu : u ∈ boxVerts n) :
    combParent u ∈ boxVerts n := by
  rcases u with ⟨x, y⟩
  rw [mem_boxVerts] at hu ⊢
  dsimp only [combParent]
  split_ifs <;> omega

lemma combBond_endpoints {u : Coord} (hu : u ≠ (0, 0)) :
    (bondStart (combBond u) = combParent u ∧ bondEnd (combBond u) = u) ∨
      (bondStart (combBond u) = u ∧ bondEnd (combBond u) = combParent u) := by
  rcases u with ⟨x, y⟩
  simp only [ne_eq, Prod.mk.injEq] at hu
  dsimp only [combBond, combParent, bondStart, bondEnd]
  by_cases h1 : x > 0
  · left; simp [h1]
  · by_cases h2 : x < 0
    · right; simp [h1, h2]
    · by_cases h3 : y > 0
      · left; simp [h1, h2, h3]
      · right; simp [h1, h2, h3, show y < 0 by omega]

lemma combBond_mem_boxBonds {n : ℕ} {u : Coord} (hu : u ∈ boxVerts n) (hnz : u ≠ (0, 0)) :
    combBond u ∈ boxBonds n := by
  rw [mem_boxBonds]
  have hp := combParent_mem_boxVerts hu
  rcases combBond_endpoints hnz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact ⟨hp, hu⟩
  · rw [h1, h2]; exact ⟨hu, hp⟩

lemma combDist_iter (u : Coord) : ∀ k : ℕ, k ≤ combDist u →
    combDist (combParent^[k] u) + k = combDist u := by
  intro k
  induction k generalizing u with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hnz : u ≠ (0, 0) := by
      intro he; subst he; simp [combDist] at hk
    have hd := combDist_combParent hnz
    have hk' : k ≤ combDist (combParent u) := by omega
    rw [Function.iterate_succ_apply]
    have := ih (combParent u) hk'
    omega

lemma combParent_iter_zero (u : Coord) : combParent^[combDist u] u = (0, 0) := by
  have hd := combDist_iter u (combDist u) le_rfl
  rcases h : combParent^[combDist u] u with ⟨x, y⟩
  rw [h] at hd
  dsimp only [combDist] at hd
  exact Prod.ext (by omega) (by omega)

def ancComb (u : Coord) : Finset Coord :=
  (Finset.range (combDist u + 1)).image fun k => combParent^[k] u

lemma self_mem_ancComb (u : Coord) : u ∈ ancComb u := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩

lemma zero_mem_ancComb (u : Coord) : (0, 0) ∈ ancComb u := by
  refine Finset.mem_image.mpr ⟨combDist u, Finset.mem_range.mpr (by omega), combParent_iter_zero u⟩

lemma ancComb_mem_boxVerts {n : ℕ} {u x : Coord} (hu : u ∈ boxVerts n) (hx : x ∈ ancComb u) :
    x ∈ boxVerts n := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  clear hx hk
  induction k generalizing u with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (combParent_mem_boxVerts hu)

lemma combParent_mem_ancComb {u x : Coord} (hx : x ∈ ancComb u) :
    combParent x ∈ ancComb u := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hk
  by_cases hkl : k < combDist u
  · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Function.iterate_succ_apply']
  · have hke : k = combDist u := by omega
    subst hke
    rw [combParent_iter_zero, combParent_zero]
    exact zero_mem_ancComb u

lemma ancComb_combDist_le {u x : Coord} (hx : x ∈ ancComb u) :
    combDist x ≤ combDist u := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hk
  have := combDist_iter u k (by omega)
  omega

lemma ancComb_subset_of_le {u x y : Coord} (hx : x ∈ ancComb u) (hy : y ∈ ancComb u)
    (hle : combDist y ≤ combDist x) : y ∈ ancComb x := by
  obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k₂, hk2, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hk1 hk2
  have hd1 := combDist_iter u k₁ (by omega)
  have hd2 := combDist_iter u k₂ (by omega)
  have hle_k : k₁ ≤ k₂ := by omega
  refine Finset.mem_image.mpr ⟨k₂ - k₁, Finset.mem_range.mpr (by omega), ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle_k]

lemma ancComb_inj_dist {u x y : Coord} (hx : x ∈ ancComb u) (hy : y ∈ ancComb u)
    (heq : combDist x = combDist y) : x = y := by
  obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k₂, hk2, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hk1 hk2
  have hd1 := combDist_iter u k₁ (by omega)
  have hd2 := combDist_iter u k₂ (by omega)
  have : k₁ = k₂ := by omega
  subst this
  rfl

lemma ancComb_trans {u x y : Coord} (hx : x ∈ ancComb u) (hy : y ∈ ancComb x) :
    y ∈ ancComb u := by
  obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k₂, hk2, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hk1 hk2
  have hd1 := combDist_iter u k₁ (by omega)
  refine Finset.mem_image.mpr ⟨k₂ + k₁, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Function.iterate_add_apply]

def radBonds (n : ℕ) : Finset Bond :=
  ((boxVerts (n + 1)) ×ˢ ({false, true} : Finset Bool)).filter fun b =>
    (bondStart b ∈ boxVerts n ∧ bondEnd b ∉ boxVerts n) ∨
      (bondEnd b ∈ boxVerts n ∧ bondStart b ∉ boxVerts n)

lemma bond_touching_mem {n : ℕ} {b : Bond}
    (h : bondStart b ∈ boxVerts n ∨ bondEnd b ∈ boxVerts n) :
    b ∈ boxBonds n ∪ radBonds n := by
  by_cases hs : bondStart b ∈ boxVerts n <;> by_cases he : bondEnd b ∈ boxVerts n
  · exact Finset.mem_union_left _ (mem_boxBonds.mpr ⟨hs, he⟩)
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, Or.inl ⟨hs, he⟩⟩)
    rcases b with ⟨p, bv⟩
    exact Finset.mem_product.mpr ⟨boxVerts_mono (Nat.le_succ n) hs, by
      cases bv
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, Or.inr ⟨he, hs⟩⟩)
    rcases b with ⟨p, bv⟩
    have hp : p ∈ boxVerts (n + 1) := by
      rw [mem_boxVerts] at he ⊢
      cases bv <;> simp only [bondEnd, Bool.false_eq_true, ↓reduceIte] at he <;> omega
    exact Finset.mem_product.mpr ⟨hp, by
      cases bv
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  · exact absurd h (by tauto)

lemma combBond_not_mem_radBonds {n : ℕ} {x : Coord} (hx : x ∈ boxVerts n) (hnz : x ≠ (0, 0)) :
    combBond x ∉ radBonds n := by
  intro hr
  have hmem := combBond_mem_boxBonds hx hnz
  rw [mem_boxBonds] at hmem
  rcases (Finset.mem_filter.mp hr).2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2 (by tauto)

def radIn (n : ℕ) (b : Bond) : Coord :=
  if bondStart b ∈ boxVerts n then bondStart b else bondEnd b

def radOut (n : ℕ) (b : Bond) : Coord :=
  if bondStart b ∈ boxVerts n then bondEnd b else bondStart b

lemma radInOut_spec {n : ℕ} {b : Bond} (hb : b ∈ radBonds n) :
    radIn n b ∈ boxVerts n ∧ radOut n b ∉ boxVerts n ∧
      ((bondStart b = radIn n b ∧ bondEnd b = radOut n b) ∨
        (bondStart b = radOut n b ∧ bondEnd b = radIn n b)) := by
  rcases (Finset.mem_filter.mp hb).2 with ⟨hs, he⟩ | ⟨he, hs⟩
  · simp only [radIn, radOut, hs, ↓reduceIte]
    exact ⟨trivial, he, Or.inl ⟨trivial, trivial⟩⟩
  · simp only [radIn, radOut, hs, ↓reduceIte]
    exact ⟨he, fun h => h, Or.inr ⟨trivial, trivial⟩⟩

lemma reach_last_exit_rad {g : Bond → Bool} {n : ℕ} {a b : Coord}
    (h : ReachOn g (fun _ => True) a b) (ha : a ∈ boxVerts n) (hb : b ∉ boxVerts n) :
    ∃ e ∈ radBonds n, g e = true ∧ ReachOn g (fun _ => True) a (radIn n e) ∧
      ReachOn g (fun z => z ∉ boxVerts n) (radOut n e) b := by
  induction h with
  | refl => exact absurd ha hb
  | @step y z hyz hadj ih =>
    by_cases hy : y ∈ boxVerts n
    · rcases hadj with ⟨_, _, e, he_g, hes⟩
      have he_rad : e ∈ radBonds n := by
        have hmem : e ∈ boxBonds n ∪ radBonds n := by
          apply bond_touching_mem
          rcases hes with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl (h1 ▸ hy)
          · exact Or.inr (h2 ▸ hy)
        refine (Finset.mem_union.mp hmem).elim (fun hbox => by
          rw [mem_boxBonds] at hbox
          rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h2 ▸ hbox.2) hb
          · exact absurd (h1 ▸ hbox.1) hb) id
      have hy_in : radIn n e = y := by
        rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [radIn, h1, hy, ↓reduceIte]
        · have hz_out : bondStart e ∉ boxVerts n := h1 ▸ hb
          simp only [radIn, hz_out, ↓reduceIte]; exact h2
      have hz_out : radOut n e = z := by
        rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [radOut, h1, hy, ↓reduceIte]; exact h2
        · have hz0 : bondStart e ∉ boxVerts n := h1 ▸ hb
          simp only [radOut, hz0, ↓reduceIte]; exact h1
      refine ⟨e, he_rad, he_g, hy_in ▸ hyz, hz_out ▸ ReachOn.refl⟩
    · obtain ⟨e, he_rad, he_g, h_in, h_out⟩ := ih hy
      rcases hadj with ⟨_, _, e', he'_g, hes⟩
      have hadj' : adjOn g (fun z => z ∉ boxVerts n) y z := ⟨hy, hb, e', he'_g, hes⟩
      exact ⟨e, he_rad, he_g, h_in, ReachOn.step h_out hadj'⟩

lemma reachOn_notBox_infOn_rad {g : Bond → Bool} {n : ℕ} {u : Coord}
    (hu : u ∈ boxVerts n) (hinf : InfOn g (fun _ => True) u) :
    ∃ e ∈ radBonds n, g e = true ∧ ReachOn g (fun _ => True) u (radIn n e) ∧
      InfOn g (fun z => z ∉ boxVerts n) (radOut n e) := by
  classical
  let S_out := {w : Coord | ReachOn g (fun _ => True) u w} \ (boxVerts n : Set Coord)
  have hS_inf : S_out.Infinite := Set.Infinite.sdiff hinf (boxVerts n).finite_toSet
  let E_fin := (radBonds n).filter fun e => g e = true ∧ ReachOn g (fun _ => True) u (radIn n e)
  let fiber (e : Bond) : Set Coord :=
    {w : Coord | ReachOn g (fun z => z ∉ boxVerts n) (radOut n e) w}
  have hcov : S_out ⊆ ⋃ e ∈ E_fin, fiber e := by
    intro w ⟨hw_r, hw_out⟩
    obtain ⟨e, he_rad, he_g, h_in, h_out⟩ := reach_last_exit_rad hw_r hu hw_out
    exact Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he_rad, he_g, h_in⟩, h_out⟩
  have hex : ∃ e ∈ E_fin, (fiber e).Infinite := by
    by_contra hnone
    push Not at hnone
    have hfin_u : (⋃ e ∈ E_fin, fiber e).Finite :=
      E_fin.finite_toSet.biUnion fun e he => hnone e he
    exact hS_inf (hfin_u.subset hcov)
  obtain ⟨e, he_f, hfib_inf⟩ := hex
  rcases Finset.mem_filter.mp he_f with ⟨he_rad, he_g, h_in⟩
  exact ⟨e, he_rad, he_g, h_in, hfib_inf⟩

end TrifAndComb

section Uniqueness

private lemma comb_walk_down_aux {g : Bond → Bool} {p : Coord}
    (hg : ∀ z ∈ ancComb p, z ≠ (0, 0) → g (combBond z) = true) :
    ∀ (k : ℕ) (x : Coord), x ∈ ancComb p → k ≤ combDist x →
      ∀ d : ℕ, d ≤ combDist (combParent^[k] x) →
        ReachOn g (fun z => z ∈ ancComb p ∧ d ≤ combDist z) x (combParent^[k] x) := by
  intro k
  induction k with
  | zero => intro x _ _ _ _; exact ReachOn.refl
  | succ k ih =>
    intro x hx hk d hd
    have hx_nz : x ≠ (0, 0) := by
      have hd0 : combDist (0, 0) = 0 := rfl
      intro h0
      rw [h0, hd0] at hk
      omega
    have hpx_anc : combParent x ∈ ancComb p := combParent_mem_ancComb hx
    have hpx_d : combDist (combParent x) + 1 = combDist x := combDist_combParent hx_nz
    have hd_it : combDist (combParent^[k] (combParent x)) + k = combDist (combParent x) :=
      combDist_iter (combParent x) k (by omega)
    rw [Function.iterate_succ_apply] at hd
    have hdx : d ≤ combDist x := by omega
    have hdpx : d ≤ combDist (combParent x) := by omega
    have hadj : adjOn g (fun z => z ∈ ancComb p ∧ d ≤ combDist z) x (combParent x) :=
      ⟨⟨hx, hdx⟩, ⟨hpx_anc, hdpx⟩, combBond x, hg x hx hx_nz,
        Or.symm (combBond_endpoints hx_nz)⟩
    rw [Function.iterate_succ_apply]
    exact ReachOn.head hadj (ih (combParent x) hpx_anc (by omega) d hd)

lemma comb_walk_down {g : Bond → Bool} {p x : Coord}
    (hx : x ∈ ancComb p) (hg : ∀ z ∈ ancComb p, z ≠ (0, 0) → g (combBond z) = true) :
    ∀ k : ℕ, k ≤ combDist x →
      ReachOn g (fun z => z ∈ ancComb x ∧ combDist (combParent^[k] x) ≤ combDist z)
        x (combParent^[k] x) := fun k hk =>
  comb_walk_down_aux (fun z hz hznz => hg z (ancComb_trans hx hz) hznz)
    k x (self_mem_ancComb x) hk (combDist (combParent^[k] x)) le_rfl

private def combSide (g : Bond → Bool) (n : ℕ) (p q : Fin 3 → Coord) (m : Coord)
    (k : Fin 3) (x : Coord) : Prop :=
  match k with
  | 0 => (x ∈ ancComb (p 0) ∧ combDist m < combDist x) ∨
      ReachOn g (fun z => z ∉ boxVerts n) (q 0) x
  | 1 => (x ∈ ancComb (p 1) ∧ combDist m < combDist x) ∨
      ReachOn g (fun z => z ∉ boxVerts n) (q 1) x
  | 2 => ((m ∈ ancComb (p 2) ∧ x ∈ ancComb (p 2) ∧ combDist m < combDist x) ∨
        (m ∉ ancComb (p 2) ∧ (x ∈ ancComb (p 2) ∨ (x ∈ ancComb m ∧ x ≠ m)))) ∨
      ReachOn g (fun z => z ∉ boxVerts n) (q 2) x

private lemma combSide_out {g : Bond → Bool} {n : ℕ} {q : Fin 3 → Coord}
    (hq_out : ∀ k : Fin 3, q k ∉ boxVerts n) (k : Fin 3) (x : Coord)
    (hrx : ReachOn g (fun z => z ∉ boxVerts n) (q k) x) : x ∉ boxVerts n := by
  by_cases hxq : q k = x
  · rw [← hxq]; exact hq_out k
  · exact (hrx.allowed_endpoints hxq).2

private lemma combSide_disj {g : Bond → Bool} {n : ℕ} {p q : Fin 3 → Coord} {m : Coord}
    (hp_box : ∀ k : Fin 3, p k ∈ boxVerts n)
    (hq_out : ∀ k : Fin 3, q k ∉ boxVerts n)
    (hm_box : m ∈ boxVerts n)
    (hq_dis : ∀ i j : Fin 3, i ≠ j →
      ¬ ReachOn g (fun z => z ∉ boxVerts n) (q i) (q j))
    (hm_max : ∀ z ∈ (ancComb (p 0) ∩ ancComb (p 1)) ∪
        (ancComb (p 0) ∩ ancComb (p 2)) ∪
        (ancComb (p 1) ∩ ancComb (p 2)), combDist z ≤ combDist m) :
    ∀ i j : Fin 3, i ≠ j → ∀ x, combSide g n p q m i x → combSide g n p q m j x → False := by
  have hside_in_box : ∀ r x, x ∈ ancComb (p r) → x ∈ boxVerts n := fun r x hx =>
    ancComb_mem_boxVerts (hp_box r) hx
  have hp_max : ∀ r s : Fin 3, r ≠ s → ∀ x,
      x ∈ ancComb (p r) → x ∈ ancComb (p s) → combDist x ≤ combDist m := by
    intro r s hrs x hxr hxs
    apply hm_max
    rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl <;>
      try (exact absurd rfl hrs)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxr, hxs⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxr, hxs⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxs, hxr⟩))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxr, hxs⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxs, hxr⟩))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxs, hxr⟩)
  have aux02 : ∀ x,
      ((x ∈ ancComb (p 0) ∧ combDist m < combDist x) ∨
        ReachOn g (fun z => z ∉ boxVerts n) (q 0) x) →
      (((m ∈ ancComb (p 2) ∧ x ∈ ancComb (p 2) ∧ combDist m < combDist x) ∨
        (m ∉ ancComb (p 2) ∧ (x ∈ ancComb (p 2) ∨ (x ∈ ancComb m ∧ x ≠ m)))) ∨
        ReachOn g (fun z => z ∉ boxVerts n) (q 2) x) → False := by
    intro x hs0 hs2
    rcases hs0 with ⟨hx0, _⟩ | hq0 <;> rcases hs2 with (⟨_, hx2, _⟩ | ⟨_, hx2 | ⟨hxm, _⟩⟩) | hq2
    · have := hp_max 0 2 (by decide) x hx0 hx2; omega
    · have := hp_max 0 2 (by decide) x hx0 hx2; omega
    · have := ancComb_combDist_le hxm; omega
    · exact combSide_out hq_out 2 x hq2 (hside_in_box 0 x hx0)
    · exact combSide_out hq_out 0 x hq0 (hside_in_box 2 x hx2)
    · exact combSide_out hq_out 0 x hq0 (hside_in_box 2 x hx2)
    · exact combSide_out hq_out 0 x hq0 (ancComb_mem_boxVerts hm_box hxm)
    · exact hq_dis 0 2 (by decide) (hq0.trans hq2.symm)
  have aux12 : ∀ x,
      ((x ∈ ancComb (p 1) ∧ combDist m < combDist x) ∨
        ReachOn g (fun z => z ∉ boxVerts n) (q 1) x) →
      (((m ∈ ancComb (p 2) ∧ x ∈ ancComb (p 2) ∧ combDist m < combDist x) ∨
        (m ∉ ancComb (p 2) ∧ (x ∈ ancComb (p 2) ∨ (x ∈ ancComb m ∧ x ≠ m)))) ∨
        ReachOn g (fun z => z ∉ boxVerts n) (q 2) x) → False := by
    intro x hs1 hs2
    rcases hs1 with ⟨hx1, _⟩ | hq1 <;> rcases hs2 with (⟨_, hx2, _⟩ | ⟨_, hx2 | ⟨hxm, _⟩⟩) | hq2
    · have := hp_max 1 2 (by decide) x hx1 hx2; omega
    · have := hp_max 1 2 (by decide) x hx1 hx2; omega
    · have := ancComb_combDist_le hxm; omega
    · exact combSide_out hq_out 2 x hq2 (hside_in_box 1 x hx1)
    · exact combSide_out hq_out 1 x hq1 (hside_in_box 2 x hx2)
    · exact combSide_out hq_out 1 x hq1 (hside_in_box 2 x hx2)
    · exact combSide_out hq_out 1 x hq1 (ancComb_mem_boxVerts hm_box hxm)
    · exact hq_dis 1 2 (by decide) (hq1.trans hq2.symm)
  intro i j hij x hsi hsj
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    try (exact absurd rfl hij)
  all_goals dsimp only [combSide] at hsi hsj
  · rcases hsi with ⟨hx0, _⟩ | hq0 <;> rcases hsj with ⟨hx1, _⟩ | hq1
    · have := hp_max 0 1 (by decide) x hx0 hx1; omega
    · exact combSide_out hq_out 1 x hq1 (hside_in_box 0 x hx0)
    · exact combSide_out hq_out 0 x hq0 (hside_in_box 1 x hx1)
    · exact hq_dis 0 1 (by decide) (hq0.trans hq1.symm)
  · exact aux02 x hsi hsj
  · rcases hsi with ⟨hx1, _⟩ | hq1 <;> rcases hsj with ⟨hx0, _⟩ | hq0
    · have := hp_max 0 1 (by decide) x hx0 hx1; omega
    · exact combSide_out hq_out 0 x hq0 (hside_in_box 1 x hx1)
    · exact combSide_out hq_out 1 x hq1 (hside_in_box 0 x hx0)
    · exact hq_dis 1 0 (by decide) (hq1.trans hq0.symm)
  · exact aux12 x hsi hsj
  · exact aux02 x hsj hsi
  · exact aux12 x hsj hsi

private lemma combSide_step {g : Bond → Bool} {n : ℕ} (e : Fin 3 → Bond) (m : Coord)
    (he_rad : ∀ k : Fin 3, e k ∈ radBonds n)
    (hq_dis : ∀ i j : Fin 3, i ≠ j →
      ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n (e i)) (radOut n (e j)))
    (hm_mem : m ∈ ancComb (radIn n (e 0)) ∧ m ∈ ancComb (radIn n (e 1)))
    (hm_max : ∀ z ∈ (ancComb (radIn n (e 0)) ∩ ancComb (radIn n (e 1))) ∪
        (ancComb (radIn n (e 0)) ∩ ancComb (radIn n (e 2))) ∪
        (ancComb (radIn n (e 1)) ∩ ancComb (radIn n (e 2))), combDist z ≤ combDist m)
    (hg_rad : ∀ b ∈ radBonds n, g b = true ↔ b = e 0 ∨ b = e 1 ∨ b = e 2)
    (hg_box : ∀ b ∈ boxBonds n, g b = true ↔
      ∃ x ∈ ancComb (radIn n (e 0)) ∪ ancComb (radIn n (e 1)) ∪ ancComb (radIn n (e 2)),
        x ≠ (0, 0) ∧ b = combBond x)
    (hp_side : ∀ k : Fin 3, radIn n (e k) ≠ m →
      combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m k (radIn n (e k))) :
    ∀ k : Fin 3, ∀ x y : Coord, adjOn g (fun z => z ≠ m) x y →
      combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m k x →
      combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m k y := by
  let p : Fin 3 → Coord := fun i => radIn n (e i)
  let q : Fin 3 → Coord := fun i => radOut n (e i)
  have hp_box : ∀ k : Fin 3, p k ∈ boxVerts n := fun k => (radInOut_spec (he_rad k)).1
  have hq_out : ∀ k : Fin 3, q k ∉ boxVerts n := fun k => (radInOut_spec (he_rad k)).2.1
  have hm_box : m ∈ boxVerts n := ancComb_mem_boxVerts (hp_box 0) hm_mem.1
  have hside_disj := combSide_disj hp_box hq_out hm_box hq_dis hm_max
  intro k x y ⟨hxm, hym, b, hb_g, hbs⟩ hx_side
  by_cases hx_box : x ∈ boxVerts n <;> by_cases hy_box : y ∈ boxVerts n
  · have hb_box : b ∈ boxBonds n := by
      rw [mem_boxBonds]
      rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hx_box, h2 ▸ hy_box⟩
      · exact ⟨h1 ▸ hy_box, h2 ▸ hx_box⟩
    obtain ⟨z, hz_u, hz_nz, rfl⟩ := (hg_box b hb_box).mp hb_g
    have hzk : ∃ r : Fin 3, z ∈ ancComb (p r) := by
      simp only [Finset.mem_union] at hz_u
      rcases hz_u with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    rcases hzk with ⟨r, hz_pr⟩
    have hz_par := combParent_mem_ancComb hz_pr
    have hbe := combBond_endpoints hz_nz
    have heq_xy : (x = combParent z ∧ y = z) ∨ (x = z ∧ y = combParent z) := by
      rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbe with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; exact ⟨h1.symm.trans e1, h2.symm.trans e2⟩
      · right; exact ⟨h1.symm.trans e1, h2.symm.trans e2⟩
      · right; exact ⟨h2.symm.trans e2, h1.symm.trans e1⟩
      · left; exact ⟨h2.symm.trans e2, h1.symm.trans e1⟩
    have h_down_box : ∀ (a : Fin 3) (_ : m ∈ ancComb (p a)),
        x ∈ ancComb (p a) ∧ combDist m < combDist x →
        y ∈ ancComb (p a) ∧ combDist m < combDist y := by
      intro a ha ⟨hx_pa, hdm_x⟩
      rcases heq_xy with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
      · rw [hx_eq] at hx_pa hdm_x
        rw [hy_eq]
        have hx_le_z := combDist_combParent hz_nz
        have h_z_inter : combParent z ∈ ancComb (p a) ∩ ancComb (p r) :=
          Finset.mem_inter.mpr ⟨hx_pa, hz_par⟩
        have har : a = r := by
          by_contra hne
          have hle : combDist (combParent z) ≤ combDist m := by
            apply hm_max
            rcases fin3_cases a with rfl | rfl | rfl <;>
              rcases fin3_cases r with rfl | rfl | rfl <;>
              try (exact absurd rfl hne)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h_z_inter)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h_z_inter)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hz_par, hx_pa⟩))
            · exact Finset.mem_union_right _ h_z_inter
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨hz_par, hx_pa⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz_par, hx_pa⟩)
          omega
        subst har
        exact ⟨hz_pr, by omega⟩
      · rw [hx_eq] at hx_pa hdm_x
        rw [hy_eq] at hym ⊢
        have hy_pa := combParent_mem_ancComb hx_pa
        have hy_d := combDist_combParent hz_nz
        have h_ne_d : combDist (combParent z) ≠ combDist m := fun hd =>
          hym (ancComb_inj_dist hy_pa ha hd)
        exact ⟨hy_pa, by omega⟩
    rcases fin3_cases k with rfl | rfl | rfl
    · rcases hx_side with h0 | hq
      · exact Or.inl (h_down_box 0 hm_mem.1 h0)
      · exact absurd hx_box (combSide_out hq_out 0 x hq)
    · rcases hx_side with h1 | hq
      · exact Or.inl (h_down_box 1 hm_mem.2 h1)
      · exact absurd hx_box (combSide_out hq_out 1 x hq)
    · dsimp only [combSide]
      rcases hx_side with (⟨hm2, hx2⟩ | ⟨hnm2, hx2⟩) | hq
      · left; left; exact ⟨hm2, h_down_box 2 hm2 hx2⟩
      · left; right; refine ⟨hnm2, ?_⟩
        rcases heq_xy with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
        · rw [hx_eq] at hx2
          rw [hy_eq] at hym ⊢
          have hdz := combDist_combParent hz_nz
          rcases fin3_cases r with rfl | rfl | rfl
          · have h_par_le : combDist (combParent z) < combDist m := by
              rcases hx2 with hcp2 | ⟨hcpm, hcp_ne⟩
              · by_contra hge
                have h_inter : combParent z ∈ ancComb (p 0) ∩ ancComb (p 2) :=
                  Finset.mem_inter.mpr ⟨hz_par, hcp2⟩
                have hle := hm_max (combParent z)
                  (Finset.mem_union_left _ (Finset.mem_union_right _ h_inter))
                have hmeq : combDist m = combDist (combParent z) := by omega
                have hmz := ancComb_inj_dist hz_par hm_mem.1 hmeq.symm
                exact hnm2 (hmz ▸ hcp2)
              · have hle := ancComb_combDist_le hcpm
                have hne_d : combDist (combParent z) ≠ combDist m := fun hd =>
                  hcp_ne (ancComb_inj_dist hcpm (self_mem_ancComb m) hd)
                omega
            have h_z_lt : combDist z < combDist m := by
              by_contra hge
              exact hym (ancComb_inj_dist hz_pr hm_mem.1 (by omega))
            exact Or.inr ⟨ancComb_subset_of_le hm_mem.1 hz_pr (le_of_lt h_z_lt), hym⟩
          · have h_par_le : combDist (combParent z) < combDist m := by
              rcases hx2 with hcp2 | ⟨hcpm, hcp_ne⟩
              · by_contra hge
                have h_inter : combParent z ∈ ancComb (p 1) ∩ ancComb (p 2) :=
                  Finset.mem_inter.mpr ⟨hz_par, hcp2⟩
                have hle := hm_max (combParent z) (Finset.mem_union_right _ h_inter)
                have hmeq : combDist m = combDist (combParent z) := by omega
                have hmz := ancComb_inj_dist hz_par hm_mem.2 hmeq.symm
                exact hnm2 (hmz ▸ hcp2)
              · have hle := ancComb_combDist_le hcpm
                have hne_d : combDist (combParent z) ≠ combDist m := fun hd =>
                  hcp_ne (ancComb_inj_dist hcpm (self_mem_ancComb m) hd)
                omega
            have h_z_lt : combDist z < combDist m := by
              by_contra hge
              exact hym (ancComb_inj_dist hz_pr hm_mem.2 (by omega))
            exact Or.inr ⟨ancComb_subset_of_le hm_mem.2 hz_pr (le_of_lt h_z_lt), hym⟩
          · exact Or.inl hz_pr
        · rw [hx_eq] at hx2
          rw [hy_eq]
          rcases hx2 with hx_p2 | ⟨hx_m, _⟩
          · exact Or.inl (combParent_mem_ancComb hx_p2)
          · have hy_d := combDist_combParent hz_nz
            have hx_le := ancComb_combDist_le hx_m
            right
            exact ⟨combParent_mem_ancComb hx_m, fun h => by rw [h] at hy_d; omega⟩
      · exact absurd hx_box (combSide_out hq_out 2 x hq)
  · have hb_rad : b ∈ radBonds n := by
      refine (Finset.mem_union.mp (bond_touching_mem ?_)).elim (fun hbox => by
        rw [mem_boxBonds] at hbox
        rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h2 ▸ hbox.2) hy_box
        · exact absurd (h1 ▸ hbox.1) hy_box) id
      rcases hbs with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl (h1 ▸ hx_box)
      · exact Or.inr (h2 ▸ hx_box)
    have hb_eq : b = e 0 ∨ b = e 1 ∨ b = e 2 := (hg_rad b hb_rad).mp hb_g
    have hr_match : ∀ r : Fin 3, b = e r → combSide g n p q m k y := by
      intro r hbr
      subst hbr
      have hsp := (radInOut_spec hb_rad).2.2
      have hqo : radOut n (e r) ∉ boxVerts n := hq_out r
      have hx_p : x = p r := by
        rcases hsp with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1.symm.trans s1
        · exact absurd ((h2.symm.trans s2) ▸ hx_box) hqo
        · exact absurd ((h1.symm.trans s1) ▸ hx_box) hqo
        · exact h2.symm.trans s2
      have hy_q : y = q r := by
        rcases hsp with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2.symm.trans s2
        · exact absurd ((h2.symm.trans s2) ▸ hx_box) hqo
        · exact absurd ((h1.symm.trans s1) ▸ hx_box) hqo
        · exact h1.symm.trans s1
      have hkr : k = r := by
        by_contra hne
        have hpx_r : combSide g n p q m r (p r) := hp_side r (fun h => hxm (hx_p.trans h))
        exact hside_disj k r hne x hx_side (hx_p ▸ hpx_r)
      subst hkr
      rw [hy_q]
      rcases fin3_cases k with rfl | rfl | rfl <;> exact Or.inr ReachOn.refl
    rcases hb_eq with h | h | h
    · exact hr_match 0 h
    · exact hr_match 1 h
    · exact hr_match 2 h
  · have hxq : ∃ r : Fin 3, b = e r := by
      have hb_rad : b ∈ radBonds n := by
        refine (Finset.mem_union.mp (bond_touching_mem ?_)).elim (fun hbox => by
          rw [mem_boxBonds] at hbox
          rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h1 ▸ hbox.1) hx_box
          · exact absurd (h2 ▸ hbox.2) hx_box) id
        rcases hbs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (h2 ▸ hy_box)
        · exact Or.inl (h1 ▸ hy_box)
      rcases (hg_rad b hb_rad).mp hb_g with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    rcases hxq with ⟨r, hbr⟩
    subst hbr
    have hsp := (radInOut_spec (he_rad r)).2.2
    have hx_q : x = q r := by
      rcases hsp with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ((h1.symm.trans s1) ▸ hp_box r) hx_box
      · exact h2.symm.trans s2
      · exact h1.symm.trans s1
      · exact absurd ((h2.symm.trans s2) ▸ hp_box r) hx_box
    have hy_p : y = p r := by
      rcases hsp with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ((h1.symm.trans s1) ▸ hp_box r) hx_box
      · exact h1.symm.trans s1
      · exact h2.symm.trans s2
      · exact absurd ((h2.symm.trans s2) ▸ hp_box r) hx_box
    have hkr : k = r := by
      by_contra hne
      have hqx : combSide g n p q m r x := by
        rw [hx_q]
        rcases fin3_cases r with rfl | rfl | rfl <;> exact Or.inr ReachOn.refl
      exact hside_disj k r hne x hx_side hqx
    subst hkr
    rw [hy_p]
    exact hp_side k (fun h => hym (hy_p.trans h))
  · have hxq_r : ReachOn g (fun z => z ∉ boxVerts n) (q k) x := by
      rcases fin3_cases k with rfl | rfl | rfl
      · rcases hx_side with h | h
        · exact absurd (ancComb_mem_boxVerts (hp_box 0) h.1) hx_box
        · exact h
      · rcases hx_side with h | h
        · exact absurd (ancComb_mem_boxVerts (hp_box 1) h.1) hx_box
        · exact h
      · rcases hx_side with (⟨_, hx2, _⟩ | ⟨_, hx2 | ⟨hm3, _⟩⟩) | h
        · exact absurd (ancComb_mem_boxVerts (hp_box 2) hx2) hx_box
        · exact absurd (ancComb_mem_boxVerts (hp_box 2) hx2) hx_box
        · exact absurd (ancComb_mem_boxVerts hm_box hm3) hx_box
        · exact h
    have hadj' : adjOn g (fun z => z ∉ boxVerts n) x y := ⟨hx_box, hy_box, b, hb_g, hbs⟩
    have hy_r := ReachOn.step hxq_r hadj'
    rcases fin3_cases k with rfl | rfl | rfl <;> exact Or.inr hy_r

private def combNextUp (m pk qk : Coord) : Coord :=
  if m = pk then qk else combParent^[combDist pk - combDist m - 1] pk

private lemma combNextUp_spec {g : Bond → Bool} {n : ℕ} {e : Bond} {m : Coord}
    (he_rad : e ∈ radBonds n) (he_open : g e = true)
    (hm_box : m ∈ boxVerts n) (hm_anc : m ∈ ancComb (radIn n e))
    (hcomb : ∀ z ∈ ancComb (radIn n e), z ≠ (0, 0) → g (combBond z) = true) :
    adjOn g (fun _ => True) m (combNextUp m (radIn n e) (radOut n e)) ∧
    ReachOn g (fun z => z ≠ m) (combNextUp m (radIn n e) (radOut n e)) (radOut n e) ∧
    (m ≠ radIn n e → combNextUp m (radIn n e) (radOut n e) ∈ ancComb (radIn n e) ∧
      combDist m < combDist (combNextUp m (radIn n e) (radOut n e))) := by
  have hq_out : radOut n e ∉ boxVerts n := (radInOut_spec he_rad).2.1
  by_cases hmp : m = radIn n e
  · simp only [combNextUp, hmp, ↓reduceIte]
    exact ⟨⟨trivial, trivial, e, he_open, (radInOut_spec he_rad).2.2⟩,
      ReachOn.refl, fun h => absurd rfl h⟩
  · obtain ⟨t, ht, hmt⟩ := Finset.mem_image.mp hm_anc
    rw [Finset.mem_range] at ht
    have hdm : combDist m + t = combDist (radIn n e) := by
      rw [← hmt]; exact combDist_iter (radIn n e) t (by omega)
    have ht_pos : 0 < t := by
      by_contra ht0
      have : t = 0 := by omega
      subst this
      exact hmp hmt.symm
    have ht_eq : combDist (radIn n e) - combDist m - 1 = t - 1 := by omega
    have huk_anc : combParent^[t - 1] (radIn n e) ∈ ancComb (radIn n e) :=
      Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
    have huk_dist : combDist (combParent^[t - 1] (radIn n e)) = combDist m + 1 := by
      have := combDist_iter (radIn n e) (t - 1) (by omega)
      omega
    have huk_nz : combParent^[t - 1] (radIn n e) ≠ (0, 0) := by
      have hd0 : combDist (0, 0) = 0 := rfl
      intro h0
      rw [h0, hd0] at huk_dist
      omega
    have huk_par : combParent (combParent^[t - 1] (radIn n e)) = m := by
      rw [← Function.iterate_succ_apply' combParent, Nat.succ_eq_add_one,
        Nat.sub_add_cancel ht_pos, hmt]
    have hadj_m : adjOn g (fun _ => True) m (combParent^[t - 1] (radIn n e)) := by
      refine ⟨trivial, trivial, combBond (combParent^[t - 1] (radIn n e)),
        hcomb _ huk_anc huk_nz, ?_⟩
      rw [← huk_par]
      exact combBond_endpoints huk_nz
    have hwalk := comb_walk_down_aux hcomb (t - 1) (radIn n e)
      (self_mem_ancComb (radIn n e)) (by omega) (combDist m + 1) (le_of_eq huk_dist.symm)
    have hwalk' : ReachOn g (fun z => z ≠ m) (radIn n e) (combParent^[t - 1] (radIn n e)) := by
      refine hwalk.mono_allowed fun z hz hzm => ?_
      rw [hzm] at hz
      omega
    have hqe : adjOn g (fun z => z ≠ m) (radIn n e) (radOut n e) := by
      have hm_ne_p : radIn n e ≠ m := fun h => hmp h.symm
      have hm_ne_q : radOut n e ≠ m := fun h => hq_out (h ▸ hm_box)
      exact ⟨hm_ne_p, hm_ne_q, e, he_open, (radInOut_spec he_rad).2.2⟩
    have hnext_eq : combNextUp m (radIn n e) (radOut n e) =
        combParent^[t - 1] (radIn n e) := by
      simp only [combNextUp, hmp, ↓reduceIte, ht_eq]
    rw [hnext_eq]
    refine ⟨hadj_m, ReachOn.step hwalk'.symm hqe, fun _ => ⟨huk_anc, by omega⟩⟩

private lemma combSide_hp {g : Bond → Bool} {n : ℕ} (e : Fin 3 → Bond) (m : Coord)
    (hm_mem : m ∈ ancComb (radIn n (e 0)) ∧ m ∈ ancComb (radIn n (e 1))) :
    ∀ k : Fin 3, radIn n (e k) ≠ m →
      combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m k (radIn n (e k)) := by
  intro k hpm
  rcases fin3_cases k with rfl | rfl | rfl
  · refine Or.inl ⟨self_mem_ancComb _, ?_⟩
    have hle := ancComb_combDist_le hm_mem.1
    have hne_d : combDist m ≠ combDist (radIn n (e 0)) := fun hd =>
      hpm (ancComb_inj_dist (self_mem_ancComb _) hm_mem.1 hd.symm)
    omega
  · refine Or.inl ⟨self_mem_ancComb _, ?_⟩
    have hle := ancComb_combDist_le hm_mem.2
    have hne_d : combDist m ≠ combDist (radIn n (e 1)) := fun hd =>
      hpm (ancComb_inj_dist (self_mem_ancComb _) hm_mem.2 hd.symm)
    omega
  · dsimp only [combSide]
    left
    by_cases hm2 : m ∈ ancComb (radIn n (e 2))
    · left
      have hle := ancComb_combDist_le hm2
      have hne_d : combDist m ≠ combDist (radIn n (e 2)) := fun hd =>
        hpm (ancComb_inj_dist (self_mem_ancComb _) hm2 hd.symm)
      exact ⟨hm2, self_mem_ancComb _, by omega⟩
    · right
      exact ⟨hm2, Or.inl (self_mem_ancComb _)⟩

private lemma combBranch2_fallback {g : Bond → Bool} {n : ℕ} (e : Fin 3 → Bond) (m : Coord)
    (he2 : e 2 ∈ radBonds n) (hg2 : g (e 2) = true) (hm_box : m ∈ boxVerts n)
    (hm_mem0 : m ∈ ancComb (radIn n (e 0))) (hm2 : m ∉ ancComb (radIn n (e 2)))
    (hc0 : ∀ z ∈ ancComb (radIn n (e 0)), z ≠ (0, 0) → g (combBond z) = true)
    (hc2 : ∀ z ∈ ancComb (radIn n (e 2)), z ≠ (0, 0) → g (combBond z) = true) :
    adjOn g (fun _ => True) m (combParent m) ∧
    ReachOn g (fun z => z ≠ m) (combParent m) (radOut n (e 2)) ∧
    combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m 2 (combParent m) := by
  have hm_nz : m ≠ (0, 0) := fun h => hm2 (h ▸ zero_mem_ancComb (radIn n (e 2)))
  have hadj : adjOn g (fun _ => True) m (combParent m) :=
    ⟨trivial, trivial, combBond m, hc0 m hm_mem0 hm_nz, Or.symm (combBond_endpoints hm_nz)⟩
  have h1 : ReachOn g (fun z => z ≠ m) (combParent m) (0, 0) := by
    have hw := comb_walk_down (combParent_mem_ancComb hm_mem0) hc0
      (combDist (combParent m)) le_rfl
    rw [combParent_iter_zero] at hw
    refine hw.mono_allowed fun z hz hzm => ?_
    have hzd : combDist z ≤ combDist (combParent m) := ancComb_combDist_le hz.1
    have hpm := combDist_combParent hm_nz
    rw [hzm] at hzd
    omega
  have h2 : ReachOn g (fun z => z ≠ m) (radIn n (e 2)) (0, 0) := by
    have hw := comb_walk_down (self_mem_ancComb (radIn n (e 2))) hc2
      (combDist (radIn n (e 2))) le_rfl
    rw [combParent_iter_zero] at hw
    refine hw.mono_allowed fun z hz hzm => ?_
    exact hm2 (hzm ▸ hz.1)
  have hqe : adjOn g (fun z => z ≠ m) (radIn n (e 2)) (radOut n (e 2)) :=
    ⟨fun h => hm2 (h ▸ self_mem_ancComb (radIn n (e 2))),
     fun h => (radInOut_spec he2).2.1 (h ▸ hm_box),
     e 2, hg2, (radInOut_spec he2).2.2⟩
  refine ⟨hadj, ReachOn.step (h1.trans h2.symm) hqe, ?_⟩
  dsimp only [combSide]
  left; right
  have hd := combDist_combParent hm_nz
  exact ⟨hm2, Or.inr ⟨combParent_mem_ancComb (self_mem_ancComb m),
    fun h => by rw [h] at hd; omega⟩⟩

private lemma isTrif_of_comb_core {g : Bond → Bool} {n : ℕ} (e : Fin 3 → Bond) (m : Coord)
    (u : Fin 3 → Coord)
    (he_rad : ∀ k : Fin 3, e k ∈ radBonds n)
    (hq_inf : ∀ k : Fin 3, InfOn g (fun z => z ∉ boxVerts n) (radOut n (e k)))
    (hq_dis : ∀ i j : Fin 3, i ≠ j →
      ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n (e i)) (radOut n (e j)))
    (hm_mem : m ∈ ancComb (radIn n (e 0)) ∧ m ∈ ancComb (radIn n (e 1)))
    (hm_max : ∀ z ∈ (ancComb (radIn n (e 0)) ∩ ancComb (radIn n (e 1))) ∪
        (ancComb (radIn n (e 0)) ∩ ancComb (radIn n (e 2))) ∪
        (ancComb (radIn n (e 1)) ∩ ancComb (radIn n (e 2))), combDist z ≤ combDist m)
    (hg_rad : ∀ b ∈ radBonds n, g b = true ↔ b = e 0 ∨ b = e 1 ∨ b = e 2)
    (hg_box : ∀ b ∈ boxBonds n, g b = true ↔
      ∃ x ∈ ancComb (radIn n (e 0)) ∪ ancComb (radIn n (e 1)) ∪ ancComb (radIn n (e 2)),
        x ≠ (0, 0) ∧ b = combBond x)
    (hu_adj : ∀ k : Fin 3, adjOn g (fun _ => True) m (u k))
    (hu_reach : ∀ k : Fin 3, ReachOn g (fun z => z ≠ m) (u k) (radOut n (e k)))
    (hu_side : ∀ k : Fin 3,
      combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m k (u k)) :
    IsTrif g m := by
  have hp_box : ∀ k : Fin 3, radIn n (e k) ∈ boxVerts n := fun k => (radInOut_spec (he_rad k)).1
  have hq_out : ∀ k : Fin 3, radOut n (e k) ∉ boxVerts n :=
    fun k => (radInOut_spec (he_rad k)).2.1
  have hm_box : m ∈ boxVerts n := ancComb_mem_boxVerts (hp_box 0) hm_mem.1
  have hu_un : ∀ k : Fin 3, u k ∈ unitNeighbors m := fun k => adjOn_mem_unitNeighbors (hu_adj k)
  have hu_inf : ∀ k : Fin 3, InfOn g (fun z => z ≠ m) (u k) := fun k =>
    (infOn_reachOn (hu_reach k)).mpr
      (infOn_mono_allowed (fun (z : Coord) (hzn : z ∉ boxVerts n) (hzm : z = m) =>
        hzn (hzm ▸ hm_box)) (hq_inf k))
  have hp_side := combSide_hp (g := g) (n := n) e m hm_mem
  have hside_disj := combSide_disj hp_box hq_out hm_box hq_dis hm_max
  have hside_step := combSide_step e m he_rad hq_dis hm_mem hm_max hg_rad hg_box hp_side
  have hside_reach : ∀ k : Fin 3, ∀ y : Coord,
      ReachOn g (fun z => z ≠ m) (u k) y →
        combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m k y := by
    intro k y hr
    induction hr with
    | refl => exact hu_side k
    | step _ hadj ih => exact hside_step k _ _ hadj ih
  refine ⟨u, hu_un, hu_adj, hu_inf, ?_⟩
  intro i j hij hrij
  exact hside_disj i j hij (u j) (hside_reach i (u j) hrij) (hu_side j)

lemma isTrif_of_comb {g : Bond → Bool} {n : ℕ} (e : Fin 3 → Bond) (m : Coord)
    (he_rad : ∀ k : Fin 3, e k ∈ radBonds n)
    (hq_inf : ∀ k : Fin 3, InfOn g (fun z => z ∉ boxVerts n) (radOut n (e k)))
    (hq_dis : ∀ i j : Fin 3, i ≠ j →
      ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n (e i)) (radOut n (e j)))
    (hm_mem : m ∈ ancComb (radIn n (e 0)) ∧ m ∈ ancComb (radIn n (e 1)))
    (hm_max : ∀ z ∈ (ancComb (radIn n (e 0)) ∩ ancComb (radIn n (e 1))) ∪
        (ancComb (radIn n (e 0)) ∩ ancComb (radIn n (e 2))) ∪
        (ancComb (radIn n (e 1)) ∩ ancComb (radIn n (e 2))),
      combDist z ≤ combDist m)
    (hg_rad : ∀ b ∈ radBonds n, g b = true ↔ b = e 0 ∨ b = e 1 ∨ b = e 2)
    (hg_box : ∀ b ∈ boxBonds n, g b = true ↔
      ∃ x ∈ ancComb (radIn n (e 0)) ∪ ancComb (radIn n (e 1)) ∪ ancComb (radIn n (e 2)),
        x ≠ (0, 0) ∧ b = combBond x) :
    IsTrif g m := by
  classical
  have hp_box : ∀ k : Fin 3, radIn n (e k) ∈ boxVerts n := fun k => (radInOut_spec (he_rad k)).1
  have he_open : ∀ k : Fin 3, g (e k) = true := fun k => by
    rw [hg_rad (e k) (he_rad k)]
    rcases fin3_cases k with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hm_box : m ∈ boxVerts n := ancComb_mem_boxVerts (hp_box 0) hm_mem.1
  have hcomb_open : ∀ k : Fin 3, ∀ z ∈ ancComb (radIn n (e k)),
      z ≠ (0, 0) → g (combBond z) = true := by
    intro k z hz hznz
    have hz_box : z ∈ boxVerts n := ancComb_mem_boxVerts (hp_box k) hz
    rw [hg_box (combBond z) (combBond_mem_boxBonds hz_box hznz)]
    refine ⟨z, ?_, hznz, rfl⟩
    rcases fin3_cases k with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
    · exact Finset.mem_union_right _ hz
  have hn0 := combNextUp_spec (he_rad 0) (he_open 0) hm_box hm_mem.1 (hcomb_open 0)
  have hn1 := combNextUp_spec (he_rad 1) (he_open 1) hm_box hm_mem.2 (hcomb_open 1)
  have hs0 : combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m 0
      (combNextUp m (radIn n (e 0)) (radOut n (e 0))) := by
    by_cases hmp : m = radIn n (e 0)
    · simp only [combNextUp, hmp, ↓reduceIte, combSide]; exact Or.inr ReachOn.refl
    · exact Or.inl (hn0.2.2 hmp)
  have hs1 : combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m 1
      (combNextUp m (radIn n (e 1)) (radOut n (e 1))) := by
    by_cases hmp : m = radIn n (e 1)
    · simp only [combNextUp, hmp, ↓reduceIte, combSide]; exact Or.inr ReachOn.refl
    · exact Or.inl (hn1.2.2 hmp)
  by_cases hm2 : m ∈ ancComb (radIn n (e 2))
  · have hn2 := combNextUp_spec (he_rad 2) (he_open 2) hm_box hm2 (hcomb_open 2)
    have hs2 : combSide g n (fun i => radIn n (e i)) (fun i => radOut n (e i)) m 2
        (combNextUp m (radIn n (e 2)) (radOut n (e 2))) := by
      by_cases hmp : m = radIn n (e 2)
      · simp only [combNextUp, hmp, ↓reduceIte, combSide]; exact Or.inr ReachOn.refl
      · dsimp only [combSide]; exact Or.inl (Or.inl ⟨hm2, hn2.2.2 hmp⟩)
    let u : Fin 3 → Coord := ![combNextUp m (radIn n (e 0)) (radOut n (e 0)),
      combNextUp m (radIn n (e 1)) (radOut n (e 1)),
      combNextUp m (radIn n (e 2)) (radOut n (e 2))]
    refine isTrif_of_comb_core e m u he_rad hq_inf hq_dis hm_mem hm_max hg_rad hg_box ?_ ?_ ?_
    · intro k; rcases fin3_cases k with rfl | rfl | rfl; exact hn0.1; exact hn1.1; exact hn2.1
    · intro k; rcases fin3_cases k with rfl | rfl | rfl; exact hn0.2.1; exact hn1.2.1; exact hn2.2.1
    · intro k; rcases fin3_cases k with rfl | rfl | rfl; exact hs0; exact hs1; exact hs2
  · have hb2 := combBranch2_fallback e m (he_rad 2) (he_open 2) hm_box hm_mem.1 hm2
      (hcomb_open 0) (hcomb_open 2)
    let u : Fin 3 → Coord := ![combNextUp m (radIn n (e 0)) (radOut n (e 0)),
      combNextUp m (radIn n (e 1)) (radOut n (e 1)), combParent m]
    refine isTrif_of_comb_core e m u he_rad hq_inf hq_dis hm_mem hm_max hg_rad hg_box ?_ ?_ ?_
    · intro k; rcases fin3_cases k with rfl | rfl | rfl; exact hn0.1; exact hn1.1; exact hb2.1
    · intro k; rcases fin3_cases k with rfl | rfl | rfl; exact hn0.2.1; exact hn1.2.1; exact hb2.2.1
    · intro k; rcases fin3_cases k with rfl | rfl | rfl; exact hs0; exact hs1; exact hb2.2.2

def AtLeastTwoInf (g : Bond → Bool) : Prop :=
  ∃ u v : Coord, InfCluster g u ∧ InfCluster g v ∧ ¬ Connected g u v

def AtLeastThreeInf (g : Bond → Bool) : Prop :=
  ∃ u₀ u₁ u₂ : Coord, InfCluster g u₀ ∧ InfCluster g u₁ ∧ InfCluster g u₂ ∧
    ¬ Connected g u₀ u₁ ∧ ¬ Connected g u₀ u₂ ∧ ¬ Connected g u₁ u₂

lemma measurableSet_atLeastTwoInf :
    MeasurableSet {ω : Config | AtLeastTwoInf (bondCfg ω)} := by
  have heq : {ω : Config | AtLeastTwoInf (bondCfg ω)} =
      ⋃ u : Coord, ⋃ v : Coord,
        ({ω | InfCluster (bondCfg ω) u} ∩ {ω | InfCluster (bondCfg ω) v} ∩
          {ω | ¬ Connected (bondCfg ω) u v}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, AtLeastTwoInf,
      ← and_assoc]
  rw [heq]
  exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
    ((measurableSet_infCluster u).inter (measurableSet_infCluster v)).inter
      (measurableSet_connected u v).compl

lemma measurableSet_atLeastThreeInf :
    MeasurableSet {ω : Config | AtLeastThreeInf (bondCfg ω)} := by
  have heq : {ω : Config | AtLeastThreeInf (bondCfg ω)} =
      ⋃ u₀ : Coord, ⋃ u₁ : Coord, ⋃ u₂ : Coord,
        ({ω | InfCluster (bondCfg ω) u₀} ∩ {ω | InfCluster (bondCfg ω) u₁} ∩
          {ω | InfCluster (bondCfg ω) u₂} ∩ {ω | ¬ Connected (bondCfg ω) u₀ u₁} ∩
          {ω | ¬ Connected (bondCfg ω) u₀ u₂} ∩ {ω | ¬ Connected (bondCfg ω) u₁ u₂}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, AtLeastThreeInf,
      ← and_assoc]
  rw [heq]
  exact MeasurableSet.iUnion fun u₀ => MeasurableSet.iUnion fun u₁ =>
    MeasurableSet.iUnion fun u₂ =>
      (((((measurableSet_infCluster u₀).inter (measurableSet_infCluster u₁)).inter
        (measurableSet_infCluster u₂)).inter
        (measurableSet_connected u₀ u₁).compl).inter
        (measurableSet_connected u₀ u₂).compl).inter
        (measurableSet_connected u₁ u₂).compl

lemma atLeastTwoInf_transCfg (dx dy : ℤ) (ω : Config) :
    AtLeastTwoInf (bondCfg (transCfg dx dy ω)) ↔ AtLeastTwoInf (bondCfg ω) := by
  have hab : ∀ z : Coord, (fun _ : Coord => True) z ↔
      (fun _ : Coord => True) (z.1 + dx, z.2 + dy) := fun _ => Iff.rfl
  constructor
  · rintro ⟨u, v, hu, hv, hnc⟩
    refine ⟨(u.1 + dx, u.2 + dy), (v.1 + dx, v.2 + dy),
      (infOn_transCfg dx dy ω u).mp hu, (infOn_transCfg dx dy ω v).mp hv, fun hc => ?_⟩
    exact hnc ((reachOn_transCfg_rel dx dy ω _ _ hab u v).mpr hc)
  · rintro ⟨u, v, hu, hv, hnc⟩
    let u' := (u.1 - dx, u.2 - dy)
    let v' := (v.1 - dx, v.2 - dy)
    have hueq : (u'.1 + dx, u'.2 + dy) = u :=
      Prod.ext (by dsimp [u']; omega) (by dsimp [u']; omega)
    have hveq : (v'.1 + dx, v'.2 + dy) = v :=
      Prod.ext (by dsimp [v']; omega) (by dsimp [v']; omega)
    refine ⟨u', v', ?_, ?_, fun hc => ?_⟩
    · unfold InfCluster; rw [infOn_transCfg, hueq]; exact hu
    · unfold InfCluster; rw [infOn_transCfg, hveq]; exact hv
    · apply hnc
      rw [← hueq, ← hveq]
      exact (reachOn_transCfg_rel dx dy ω _ _ hab u' v').mp hc

lemma max_natAbs_mem_boxVerts (u : Coord) {n : ℕ} (h : max u.1.natAbs u.2.natAbs ≤ n) :
    u ∈ boxVerts n := by
  rw [mem_boxVerts]
  omega

private lemma goodTriple_isTrif_aux {n : ℕ} (g : Bond → Bool) (m : Coord)
    (e₀ e₁ e₂ f0 f1 f2 : Bond)
    (he0 : e₀ ∈ radBonds n) (he1 : e₁ ∈ radBonds n) (he2 : e₂ ∈ radBonds n)
    (hf0 : f0 ∈ radBonds n) (hf1 : f1 ∈ radBonds n) (hf2 : f2 ∈ radBonds n)
    (hperm : (f0 = e₀ ∧ f1 = e₁ ∧ f2 = e₂) ∨ (f0 = e₀ ∧ f1 = e₂ ∧ f2 = e₁) ∨
      (f0 = e₁ ∧ f1 = e₂ ∧ f2 = e₀))
    (hm_in : m ∈ ancComb (radIn n f0) ∧ m ∈ ancComb (radIn n f1))
    (hm_max : ∀ z ∈ (ancComb (radIn n e₀) ∩ ancComb (radIn n e₁)) ∪
        (ancComb (radIn n e₀) ∩ ancComb (radIn n e₂)) ∪
        (ancComb (radIn n e₁) ∩ ancComb (radIn n e₂)), combDist z ≤ combDist m)
    (hi0 : InfOn g (fun z => z ∉ boxVerts n) (radOut n f0))
    (hi1 : InfOn g (fun z => z ∉ boxVerts n) (radOut n f1))
    (hi2 : InfOn g (fun z => z ∉ boxVerts n) (radOut n f2))
    (hd01 : ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n f0) (radOut n f1))
    (hd02 : ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n f0) (radOut n f2))
    (hd12 : ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n f1) (radOut n f2))
    (hg_c : ∀ b ∈ boxBonds n ∪ radBonds n,
      g b = decide (b = e₀ ∨ b = e₁ ∨ b = e₂ ∨
        ∃ x ∈ ancComb (radIn n e₀) ∪ ancComb (radIn n e₁) ∪ ancComb (radIn n e₂),
          x ≠ (0, 0) ∧ b = combBond x)) :
    IsTrif g m := by
  let f : Fin 3 → Bond := fun k => if k = 0 then f0 else if k = 1 then f1 else f2
  have hdisj_rad_box : Disjoint (radBonds n) (boxBonds n) := by
    refine Finset.disjoint_left.mpr fun b hb_rad hb_box => ?_
    rw [mem_boxBonds] at hb_box
    rcases (Finset.mem_filter.mp hb_rad).2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> tauto
  refine isTrif_of_comb f m ?_ ?_ ?_ hm_in ?_ ?_ ?_
  · intro k; rcases fin3_cases k with rfl | rfl | rfl <;> assumption
  · intro k; rcases fin3_cases k with rfl | rfl | rfl <;> assumption
  · intro i j hij
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      try (exact absurd rfl hij)
    · exact hd01
    · exact hd02
    · exact fun h => hd01 h.symm
    · exact hd12
    · exact fun h => hd02 h.symm
    · exact fun h => hd12 h.symm
  · intro z hz
    apply hm_max
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hz
    · simp only [f, Finset.mem_union, Finset.mem_inter] at hz ⊢
      rcases hz with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · left; right; exact ⟨h1, h2⟩
      · left; left; exact ⟨h1, h2⟩
      · right; exact ⟨h2, h1⟩
    · simp only [f, Finset.mem_union, Finset.mem_inter] at hz ⊢
      rcases hz with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩
      · left; left; exact ⟨h2, h1⟩
      · left; right; exact ⟨h2, h1⟩
  · intro b hb
    rw [hg_c b (Finset.mem_union_right _ hb), decide_eq_true_eq]
    have hf0v : f 0 = f0 := rfl
    have hf1v : f 1 = f1 := rfl
    have hf2v : f 2 = f2 := rfl
    rw [hf0v, hf1v, hf2v]
    constructor
    · rintro (h | h | h | ⟨x, hx, hnz, rfl⟩)
      · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl h)
      · have hx_box : x ∈ boxVerts n := by
          simp only [Finset.mem_union] at hx
          rcases hx with (h | h) | h
          · exact ancComb_mem_boxVerts (radInOut_spec he0).1 h
          · exact ancComb_mem_boxVerts (radInOut_spec he1).1 h
          · exact ancComb_mem_boxVerts (radInOut_spec he2).1 h
        exact absurd hb (combBond_not_mem_radBonds hx_box hnz)
    · rintro (h | h | h)
      · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
  · intro b hb
    rw [hg_c b (Finset.mem_union_left _ hb), decide_eq_true_eq]
    have hf0v : f 0 = f0 := rfl
    have hf1v : f 1 = f1 := rfl
    have hf2v : f 2 = f2 := rfl
    have mem_perm : ∀ x, x ∈ ancComb (radIn n e₀) ∪ ancComb (radIn n e₁) ∪ ancComb (radIn n e₂) ↔
        x ∈ ancComb (radIn n (f 0)) ∪ ancComb (radIn n (f 1)) ∪ ancComb (radIn n (f 2)) := by
      intro x
      rw [hf0v, hf1v, hf2v]
      simp only [Finset.mem_union]
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Iff.rfl
      · constructor
        · rintro ((h0 | h1) | h2)
          · exact Or.inl (Or.inl h0)
          · exact Or.inr h1
          · exact Or.inl (Or.inr h2)
        · rintro ((h0 | h2) | h1)
          · exact Or.inl (Or.inl h0)
          · exact Or.inr h2
          · exact Or.inl (Or.inr h1)
      · constructor
        · rintro ((h0 | h1) | h2)
          · exact Or.inr h0
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
        · rintro ((h1 | h2) | h0)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
          · exact Or.inl (Or.inl h0)
    constructor
    · rintro (rfl | rfl | rfl | ⟨x, hx, hnz, rfl⟩)
      · exact absurd hb (Finset.disjoint_left.mp hdisj_rad_box he0)
      · exact absurd hb (Finset.disjoint_left.mp hdisj_rad_box he1)
      · exact absurd hb (Finset.disjoint_left.mp hdisj_rad_box he2)
      · exact ⟨x, (mem_perm x).mp hx, hnz, rfl⟩
    · rintro ⟨x, hx, hnz, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨x, (mem_perm x).mpr hx, hnz, rfl⟩))

lemma prob_atLeastThreeInf_eq_zero {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) :
    μ {ω : Config | AtLeastThreeInf (bondCfg ω)} = 0 := by
  classical
  by_contra hne0
  have hpos : 0 < μ {ω : Config | AtLeastThreeInf (bondCfg ω)} :=
    lt_of_le_of_ne bot_le (Ne.symm hne0)
  let GoodTriple (n : ℕ) (e₀ e₁ e₂ : Bond) (g : Bond → Bool) : Prop :=
    e₀ ∈ radBonds n ∧ e₁ ∈ radBonds n ∧ e₂ ∈ radBonds n ∧
    radIn n e₀ ≠ radIn n e₁ ∧ radIn n e₀ ≠ radIn n e₂ ∧ radIn n e₁ ≠ radIn n e₂ ∧
    g e₀ = true ∧ g e₁ = true ∧ g e₂ = true ∧
    InfOn g (fun z => z ∉ boxVerts n) (radOut n e₀) ∧
    InfOn g (fun z => z ∉ boxVerts n) (radOut n e₁) ∧
    InfOn g (fun z => z ∉ boxVerts n) (radOut n e₂) ∧
    ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n e₀) (radOut n e₁) ∧
    ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n e₀) (radOut n e₂) ∧
    ¬ ReachOn g (fun z => z ∉ boxVerts n) (radOut n e₁) (radOut n e₂)
  have hcov : {ω : Config | AtLeastThreeInf (bondCfg ω)} ⊆
      ⋃ n : ℕ, ⋃ e₀ : Bond, ⋃ e₁ : Bond, ⋃ e₂ : Bond,
        {ω : Config | GoodTriple n e₀ e₁ e₂ (bondCfg ω)} := by
    intro ω ⟨u₀, u₁, u₂, hi0, hi1, hi2, hd01, hd02, hd12⟩
    let n := max (max u₀.1.natAbs u₀.2.natAbs)
      (max (max u₁.1.natAbs u₁.2.natAbs) (max u₂.1.natAbs u₂.2.natAbs))
    have hu0 : u₀ ∈ boxVerts n := max_natAbs_mem_boxVerts u₀ (le_max_left _ _)
    have hu1 : u₁ ∈ boxVerts n :=
      max_natAbs_mem_boxVerts u₁ (le_trans (le_max_left _ _) (le_max_right _ _))
    have hu2 : u₂ ∈ boxVerts n :=
      max_natAbs_mem_boxVerts u₂ (le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨e₀, he0, hg0, hr0, hinf0⟩ := reachOn_notBox_infOn_rad hu0 hi0
    obtain ⟨e₁, he1, hg1, hr1, hinf1⟩ := reachOn_notBox_infOn_rad hu1 hi1
    obtain ⟨e₂, he2, hg2, hr2, hinf2⟩ := reachOn_notBox_infOn_rad hu2 hi2
    have hadj_e : ∀ b ∈ radBonds n, bondCfg ω b = true →
        Connected (bondCfg ω) (radIn n b) (radOut n b) := by
      intro b hb hbg
      exact ReachOn.step ReachOn.refl ⟨trivial, trivial, b, hbg, (radInOut_spec hb).2.2⟩
    have hdis_in : ∀ (ui uj : Coord) (bi bj : Bond),
        ¬ Connected (bondCfg ω) ui uj →
        ReachOn (bondCfg ω) (fun _ => True) ui (radIn n bi) →
        ReachOn (bondCfg ω) (fun _ => True) uj (radIn n bj) →
        radIn n bi ≠ radIn n bj := fun _ _ _ _ hd hri hrj heq =>
      hd (hri.trans (heq ▸ hrj.symm))
    have hdis_out : ∀ (ui uj : Coord) (bi bj : Bond), bi ∈ radBonds n → bj ∈ radBonds n →
        bondCfg ω bi = true → bondCfg ω bj = true →
        ¬ Connected (bondCfg ω) ui uj →
        ReachOn (bondCfg ω) (fun _ => True) ui (radIn n bi) →
        ReachOn (bondCfg ω) (fun _ => True) uj (radIn n bj) →
        ¬ ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n bi) (radOut n bj) :=
      fun _ _ bi bj hbi hbj hgi hgj hd hri hrj hro =>
        hd ((hri.trans (hadj_e bi hbi hgi)).trans
          ((hro.mono_allowed fun _ _ => trivial).trans
            ((hadj_e bj hbj hgj).symm.trans hrj.symm)))
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨e₀, Set.mem_iUnion.mpr
      ⟨e₁, Set.mem_iUnion.mpr ⟨e₂, he0, he1, he2,
        hdis_in u₀ u₁ e₀ e₁ hd01 hr0 hr1, hdis_in u₀ u₂ e₀ e₂ hd02 hr0 hr2,
        hdis_in u₁ u₂ e₁ e₂ hd12 hr1 hr2, hg0, hg1, hg2, hinf0, hinf1, hinf2,
        hdis_out u₀ u₁ e₀ e₁ he0 he1 hg0 hg1 hd01 hr0 hr1,
        hdis_out u₀ u₂ e₀ e₂ he0 he2 hg0 hg2 hd02 hr0 hr2,
        hdis_out u₁ u₂ e₁ e₂ he1 he2 hg1 hg2 hd12 hr1 hr2⟩⟩⟩⟩
  have hpos_u : 0 < μ (⋃ n : ℕ, ⋃ e₀ : Bond, ⋃ e₁ : Bond, ⋃ e₂ : Bond,
      {ω : Config | GoodTriple n e₀ e₁ e₂ (bondCfg ω)}) :=
    lt_of_lt_of_le hpos (measure_mono hcov)
  have hex : ∃ n : ℕ, ∃ e₀ e₁ e₂ : Bond,
      0 < μ {ω : Config | GoodTriple n e₀ e₁ e₂ (bondCfg ω)} := by
    by_contra hnone
    push Not at hnone
    have h0 : μ (⋃ n : ℕ, ⋃ e₀ : Bond, ⋃ e₁ : Bond, ⋃ e₂ : Bond,
        {ω : Config | GoodTriple n e₀ e₁ e₂ (bondCfg ω)}) = 0 :=
      measure_iUnion_null fun n => measure_iUnion_null fun e₀ =>
        measure_iUnion_null fun e₁ => measure_iUnion_null fun e₂ =>
          le_antisymm (hnone n e₀ e₁ e₂) bot_le
    rw [h0] at hpos_u
    exact lt_irrefl _ hpos_u
  obtain ⟨n, e₀, e₁, e₂, htrip_pos⟩ := hex
  let E_triple : Set Config := {ω : Config | GoodTriple n e₀ e₁ e₂ (bondCfg ω)}
  change 0 < μ E_triple at htrip_pos
  have hne_tr : E_triple.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty] at htrip_pos
    exact lt_irrefl _ htrip_pos
  obtain ⟨ω_w, hw⟩ := hne_tr
  rcases hw with ⟨he0, he1, he2, hp01, hp02, hp12, _⟩
  have hE_meas : MeasurableSet E_triple := by
    let P_fn : (Bond → Bool) → Prop := fun g => g e₀ = true ∧ g e₁ = true ∧ g e₂ = true
    have hP_meas : MeasurableSet {ω : Config | P_fn (bondCfg ω)} :=
      measurableSet_bondFinset_dep {e₀, e₁, e₂} fun g₁ g₂ heq => by
        dsimp only [P_fn]
        have h0 := heq e₀ (Finset.mem_insert_self _ _)
        have h1 := heq e₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have h2 := heq e₂
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rw [h0, h1, h2]
    have hE_eq : E_triple = {ω : Config | P_fn (bondCfg ω)} ∩
        {ω | InfOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₀)} ∩
        {ω | InfOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₁)} ∩
        {ω | InfOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₂)} ∩
        {ω | ¬ ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₀) (radOut n e₁)} ∩
        {ω | ¬ ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₀) (radOut n e₂)} ∩
        {ω | ¬ ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₁) (radOut n e₂)} := by
      ext ω
      simp only [E_triple, GoodTriple, P_fn, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, _, _, _, _, a1, a2, a3, b1, b2, b3, c1, c2, c3⟩
        exact ⟨⟨⟨⟨⟨⟨⟨a1, a2, a3⟩, b1⟩, b2⟩, b3⟩, c1⟩, c2⟩, c3⟩
      · rintro ⟨⟨⟨⟨⟨⟨⟨a1, a2, a3⟩, b1⟩, b2⟩, b3⟩, c1⟩, c2⟩, c3⟩
        exact ⟨he0, he1, he2, hp01, hp02, hp12, a1, a2, a3, b1, b2, b3, c1, c2, c3⟩
    rw [hE_eq]
    exact ((((((hP_meas.inter (measurableSet_infOn _ _)).inter
      (measurableSet_infOn _ _)).inter
      (measurableSet_infOn _ _)).inter
      (measurableSet_reachOn _ _ _).compl).inter
      (measurableSet_reachOn _ _ _).compl).inter
      (measurableSet_reachOn _ _ _).compl)
  let p₀ := radIn n e₀
  let p₁ := radIn n e₁
  let p₂ := radIn n e₂
  let ancU := ancComb p₀ ∪ ancComb p₁ ∪ ancComb p₂
  let interU :=
    (ancComb p₀ ∩ ancComb p₁) ∪ (ancComb p₀ ∩ ancComb p₂) ∪ (ancComb p₁ ∩ ancComb p₂)
  have hinter_ne : interU.Nonempty := by
    refine ⟨(0, 0), Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨zero_mem_ancComb _, zero_mem_ancComb _⟩))⟩
  obtain ⟨m, hm_in, hm_max⟩ := Finset.exists_max_image interU combDist hinter_ne
  let B := boxBonds n ∪ radBonds n
  let c : Bond → Bool := fun b =>
    decide (b = e₀ ∨ b = e₁ ∨ b = e₂ ∨ ∃ x ∈ ancU, x ≠ (0, 0) ∧ b = combBond x)
  obtain ⟨a₀, hpatch_pos⟩ := finite_energy_patch hμ B E_triple hE_meas htrip_pos c
  have htrif_sub : (patchCfg B a₀ ⁻¹' E_triple) ∩ {ω : Config | ∀ b ∈ B, bondCfg ω b = c b} ⊆
      {ω : Config | IsTrif (bondCfg ω) m} := by
    intro ω ⟨hH, hC⟩
    have ha_eq : ∀ b, b ∉ B → bondCfg ω b = bondCfg (patchCfg B a₀ ω) b := fun b hb => by
      rw [bondCfg_patchCfg]
      simp only [hb, ↓reduceIte]
    have h_out_eq : ∀ u w : Coord,
        ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) u w ↔
          ReachOn (bondCfg (patchCfg B a₀ ω)) (fun z => z ∉ boxVerts n) u w := by
      intro u w
      suffices aux : ∀ g₁ g₂ : Bond → Bool,
          (∀ b, b ∉ B → g₁ b = g₂ b) →
          ∀ {x y}, ReachOn g₁ (fun z => z ∉ boxVerts n) x y →
            ReachOn g₂ (fun z => z ∉ boxVerts n) x y by
        exact ⟨aux _ _ ha_eq, aux _ _ fun b hb => (ha_eq b hb).symm⟩
      intro g₁ g₂ hge x y hr
      induction hr with
      | refl => exact ReachOn.refl
      | step _ hadj ih =>
        rcases hadj with ⟨h1, h2, b, hbg, hbs⟩
        have hbB : b ∉ B := fun hb => by
          rcases Finset.mem_union.mp hb with hbox | hrad
          · rw [mem_boxBonds] at hbox
            rcases hbs with ⟨e1, _⟩ | ⟨_, e2⟩
            · exact h1 (e1 ▸ hbox.1)
            · exact h1 (e2 ▸ hbox.2)
          · rcases (Finset.mem_filter.mp hrad).2 with ⟨hs, _⟩ | ⟨he, _⟩
            · rcases hbs with ⟨e1, _⟩ | ⟨e1, _⟩
              · exact h1 (e1 ▸ hs)
              · exact h2 (e1 ▸ hs)
            · rcases hbs with ⟨_, e2⟩ | ⟨_, e2⟩
              · exact h2 (e2 ▸ he)
              · exact h1 (e2 ▸ he)
        exact ReachOn.step ih ⟨h1, h2, b, (hge b hbB) ▸ hbg, hbs⟩
    have hinf_out : ∀ k_u : Coord,
        InfOn (bondCfg (patchCfg B a₀ ω)) (fun z => z ∉ boxVerts n) k_u →
          InfOn (bondCfg ω) (fun z => z ∉ boxVerts n) k_u := by
      intro ku hku
      have heq_s : {w | ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) ku w} =
          {w | ReachOn (bondCfg (patchCfg B a₀ ω)) (fun z => z ∉ boxVerts n) ku w} := by
        ext w; exact h_out_eq ku w
      unfold InfOn at hku ⊢
      rwa [heq_s]
    rcases hH with ⟨_, _, _, _, _, _, _, _, _, hinf0', hinf1', hinf2', hdis01', hdis02', hdis12'⟩
    have hinf0 := hinf_out _ hinf0'
    have hinf1 := hinf_out _ hinf1'
    have hinf2 := hinf_out _ hinf2'
    have hd01 : ¬ ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₀) (radOut n e₁) :=
      fun hr => hdis01' ((h_out_eq _ _).mp hr)
    have hd02 : ¬ ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₀) (radOut n e₂) :=
      fun hr => hdis02' ((h_out_eq _ _).mp hr)
    have hd12 : ¬ ReachOn (bondCfg ω) (fun z => z ∉ boxVerts n) (radOut n e₁) (radOut n e₂) :=
      fun hr => hdis12' ((h_out_eq _ _).mp hr)
    simp only [interU, Finset.mem_union, Finset.mem_inter] at hm_in
    rcases hm_in with (hm01 | hm02) | hm12
    · exact goodTriple_isTrif_aux (bondCfg ω) m e₀ e₁ e₂ e₀ e₁ e₂
        he0 he1 he2 he0 he1 he2 (Or.inl ⟨rfl, rfl, rfl⟩) hm01 hm_max
        hinf0 hinf1 hinf2 hd01 hd02 hd12 hC
    · exact goodTriple_isTrif_aux (bondCfg ω) m e₀ e₁ e₂ e₀ e₂ e₁
        he0 he1 he2 he0 he2 he1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hm02 hm_max
        hinf0 hinf2 hinf1 hd02 hd01 (fun h => hd12 h.symm) hC
    · exact goodTriple_isTrif_aux (bondCfg ω) m e₀ e₁ e₂ e₁ e₂ e₀
        he0 he1 he2 he1 he2 he0 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hm12 hm_max
        hinf1 hinf2 hinf0 hd12 (fun h => hd01 h.symm) (fun h => hd02 h.symm) hC
  have htrif_pos : 0 < μ {ω : Config | IsTrif (bondCfg ω) m} :=
    lt_of_lt_of_le hpatch_pos (measure_mono htrif_sub)
  rw [prob_isTrif_eq_zero hμ m] at htrif_pos
  exact lt_irrefl _ htrif_pos

lemma connected_boxVerts_of_all_open {g : Bond → Bool} {n : ℕ}
    (hg : ∀ b ∈ boxBonds n, g b = true) {u v : Coord}
    (hu : u ∈ boxVerts n) (hv : v ∈ boxVerts n) : Connected g u v := by
  have h0 : ∀ p ∈ boxVerts n, Connected g p (0, 0) := by
    intro p hp
    have hw := comb_walk_down (self_mem_ancComb p) (fun z hz hznz =>
      hg (combBond z) (combBond_mem_boxBonds (ancComb_mem_boxVerts hp hz) hznz))
      (combDist p) le_rfl
    rw [combParent_iter_zero] at hw
    exact hw.mono_allowed fun _ _ => trivial
  exact (h0 u hu).trans (h0 v hv).symm

lemma prob_atLeastTwoInf_eq_zero {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) :
    μ {ω : Config | AtLeastTwoInf (bondCfg ω)} = 0 := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.1
  have htrans : ∀ dx : ℤ,
      transCfg dx 0 ⁻¹' {ω : Config | AtLeastTwoInf (bondCfg ω)} =
        {ω : Config | AtLeastTwoInf (bondCfg ω)} := by
    intro dx
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, atLeastTwoInf_transCfg]
  have h01 := zero_one_of_trans_invariant hμ measurableSet_atLeastTwoInf htrans
  rcases h01 with h0 | h1
  · exact h0
  exfalso
  have h3_zero := prob_atLeastThreeInf_eq_zero hμ
  let HitBoxTwo (n : ℕ) (g : Bond → Bool) : Prop :=
    (∃ u₁ ∈ boxVerts n, ∃ u₂ ∈ boxVerts n,
      InfCluster g u₁ ∧ InfCluster g u₂ ∧ ¬ Connected g u₁ u₂) ∧
    ¬ AtLeastThreeInf g
  have hcov : {ω : Config | AtLeastTwoInf (bondCfg ω)} ∩
      {ω : Config | ¬ AtLeastThreeInf (bondCfg ω)} ⊆
      ⋃ n : ℕ, {ω : Config | HitBoxTwo n (bondCfg ω)} := by
    intro ω ⟨⟨u₁, u₂, hi1, hi2, hdc⟩, hn3⟩
    let n := max (max u₁.1.natAbs u₁.2.natAbs) (max u₂.1.natAbs u₂.2.natAbs)
    have hu1 : u₁ ∈ boxVerts n := max_natAbs_mem_boxVerts u₁ (le_max_left _ _)
    have hu2 : u₂ ∈ boxVerts n := max_natAbs_mem_boxVerts u₂ (le_max_right _ _)
    exact Set.mem_iUnion.mpr ⟨n, ⟨u₁, hu1, u₂, hu2, hi1, hi2, hdc⟩, hn3⟩
  have h_inter_one : μ ({ω : Config | AtLeastTwoInf (bondCfg ω)} ∩
      {ω : Config | ¬ AtLeastThreeInf (bondCfg ω)}) = 1 := by
    have hae : {ω : Config | AtLeastTwoInf (bondCfg ω)} =ᵐ[μ]
        ({ω : Config | AtLeastTwoInf (bondCfg ω)} ∩
          {ω : Config | ¬ AtLeastThreeInf (bondCfg ω)}) := by
      have h3_ae : ∀ᵐ ω ∂μ, ¬ AtLeastThreeInf (bondCfg ω) := by
        rw [ae_iff]; simpa using h3_zero
      filter_upwards [h3_ae] with ω hω
      exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
    rw [← measure_congr hae, h1]
  have hpos_u : 0 < μ (⋃ n : ℕ, {ω : Config | HitBoxTwo n (bondCfg ω)}) := by
    have hlt : (0 : ENNReal) < 1 := zero_lt_one
    rw [← h_inter_one] at hlt
    exact lt_of_lt_of_le hlt (measure_mono hcov)
  have hex_n : ∃ n : ℕ, 0 < μ {ω : Config | HitBoxTwo n (bondCfg ω)} := by
    by_contra hnone
    push Not at hnone
    have h0 : μ (⋃ n : ℕ, {ω : Config | HitBoxTwo n (bondCfg ω)}) = 0 :=
      measure_iUnion_null fun n => le_antisymm (hnone n) bot_le
    rw [h0] at hpos_u
    exact lt_irrefl _ hpos_u
  obtain ⟨n, hn_pos⟩ := hex_n
  let E : Set Config := {ω : Config | HitBoxTwo n (bondCfg ω)}
  have hEm : MeasurableSet E := by
    have heq : E = (⋃ u₁ ∈ boxVerts n, ⋃ u₂ ∈ boxVerts n,
        {ω | InfCluster (bondCfg ω) u₁} ∩ {ω | InfCluster (bondCfg ω) u₂} ∩
          {ω | ¬ Connected (bondCfg ω) u₁ u₂}) ∩
        {ω | ¬ AtLeastThreeInf (bondCfg ω)} := by
      ext ω
      simp only [E, HitBoxTwo, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
        exists_prop]
      constructor
      · rintro ⟨⟨u₁, hu1, u₂, hu2, hi1, hi2, hdc⟩, hn3⟩
        exact ⟨⟨u₁, hu1, u₂, hu2, ⟨hi1, hi2⟩, hdc⟩, hn3⟩
      · rintro ⟨⟨u₁, hu1, u₂, hu2, ⟨hi1, hi2⟩, hdc⟩, hn3⟩
        exact ⟨⟨u₁, hu1, u₂, hu2, hi1, hi2, hdc⟩, hn3⟩
    rw [heq]
    refine (Finset.measurableSet_biUnion _ fun u₁ _ =>
      Finset.measurableSet_biUnion _ fun u₂ _ => ?_).inter measurableSet_atLeastThreeInf.compl
    exact ((measurableSet_infCluster u₁).inter (measurableSet_infCluster u₂)).inter
      (measurableSet_connected u₁ u₂).compl
  obtain ⟨a₀, hpatch_pos⟩ := finite_energy_patch hμ (boxBonds n) E hEm hn_pos (fun _ => true)
  have hfin_pos : 0 < μ ((patchCfg (boxBonds n) a₀ ⁻¹' E) ∩
      {ω : Config | ∀ b ∈ boxBonds n, bondCfg ω b = true} ∩
      {ω : Config | AtLeastTwoInf (bondCfg ω)}) := by
    have hae2 : ∀ᵐ ω ∂μ, AtLeastTwoInf (bondCfg ω) := by
      rw [ae_iff]
      have hc : {ω | ¬ AtLeastTwoInf (bondCfg ω)} = ({ω | AtLeastTwoInf (bondCfg ω)})ᶜ := rfl
      rw [hc, measure_compl measurableSet_atLeastTwoInf (measure_ne_top μ _), h1,
        measure_univ]
      simp
    have hae_eq : ((patchCfg (boxBonds n) a₀ ⁻¹' E) ∩
        {ω : Config | ∀ b ∈ boxBonds n, bondCfg ω b = true}) =ᵐ[μ]
        ((patchCfg (boxBonds n) a₀ ⁻¹' E) ∩
        {ω : Config | ∀ b ∈ boxBonds n, bondCfg ω b = true} ∩
        {ω : Config | AtLeastTwoInf (bondCfg ω)}) := by
      filter_upwards [hae2] with ω hω
      exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
    rwa [← measure_congr hae_eq]
  have hne : (((patchCfg (boxBonds n) a₀ ⁻¹' E) ∩
      {ω : Config | ∀ b ∈ boxBonds n, bondCfg ω b = true}) ∩
      {ω : Config | AtLeastTwoInf (bondCfg ω)}).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty] at hfin_pos
    exact lt_irrefl _ hfin_pos
  obtain ⟨ω, ⟨hωE, hω_true⟩, z₁, z₂, hz1, hz2, hz12⟩ := hne
  let ω₀ := patchCfg (boxBonds n) a₀ ω
  rcases hωE with ⟨⟨u₁, hu1, u₂, hu2, hi1, hi2, hdc⟩, hn3⟩
  have hbox_conn : ∀ p q : Coord, p ∈ boxVerts n → q ∈ boxVerts n →
      Connected (bondCfg ω) p q := fun p q hp hq =>
    connected_boxVerts_of_all_open hω_true hp hq
  have hz_avoid : ∃ z : Coord, InfCluster (bondCfg ω) z ∧
      ∀ p ∈ boxVerts n, ¬ Connected (bondCfg ω) z p := by
    by_cases h10 : Connected (bondCfg ω) z₁ (0, 0)
    · refine ⟨z₂, hz2, fun p hp hzp => ?_⟩
      exact hz12 (h10.trans ((hbox_conn (0, 0) p (origin_mem_boxVerts n) hp).trans hzp.symm))
    · refine ⟨z₁, hz1, fun p hp hzp => ?_⟩
      exact h10 (hzp.trans (hbox_conn p (0, 0) hp (origin_mem_boxVerts n)))
  obtain ⟨z, hz_inf, hz_no_box⟩ := hz_avoid
  have h_ω_le : ∀ b : Bond, bondCfg ω₀ b = true → bondCfg ω b = true := by
    intro b hb
    by_cases hbb : b ∈ boxBonds n
    · exact hω_true b hbb
    · rw [bondCfg_patchCfg] at hb
      simp only [hbb, ↓reduceIte] at hb
      exact hb
  have hz_inf_ω₀ : InfCluster (bondCfg ω₀) z := by
    have hz_av : InfOn (bondCfg ω) (fun x => x ∉ boxVerts n) z := by
      have hsub : {w | ReachOn (bondCfg ω) (fun _ => True) z w} ⊆
          {w | ReachOn (bondCfg ω) (fun x => x ∉ boxVerts n) z w} := by
        intro w hw
        induction hw with
        | refl => exact ReachOn.refl
        | @step y w' hyw hadj ih =>
          rcases hadj with ⟨_, _, b, hb, hs⟩
          have hy_out : y ∉ boxVerts n := fun hy => hz_no_box y hy hyw
          have hw_out : w' ∉ boxVerts n := fun hw' =>
            hz_no_box w' hw' (ReachOn.step hyw ⟨trivial, trivial, b, hb, hs⟩)
          exact ReachOn.step ih ⟨hy_out, hw_out, b, hb, hs⟩
      exact Set.Infinite.mono hsub hz_inf
    have h_av_eq : InfOn (bondCfg ω₀) (fun x => x ∉ boxVerts n) z := by
      have hsub : {w | ReachOn (bondCfg ω) (fun x => x ∉ boxVerts n) z w} ⊆
          {w | ReachOn (bondCfg ω₀) (fun x => x ∉ boxVerts n) z w} := by
        intro w hw
        induction hw with
        | refl => exact ReachOn.refl
        | step _ hadj ih =>
          rcases hadj with ⟨h1, h2, b, hb, hs⟩
          have hbb : b ∉ boxBonds n := fun hbin => by
            rw [mem_boxBonds] at hbin
            rcases hs with ⟨e1, _⟩ | ⟨_, e2⟩
            · exact h1 (e1 ▸ hbin.1)
            · exact h1 (e2 ▸ hbin.2)
          have hb0 : bondCfg ω₀ b = true := by
            rw [bondCfg_patchCfg]
            simp only [hbb, ↓reduceIte]
            exact hb
          exact ReachOn.step ih ⟨h1, h2, b, hb0, hs⟩
      exact Set.Infinite.mono hsub hz_av
    exact infOn_mono_allowed (fun _ _ => trivial) h_av_eq
  have hz_dc1 : ¬ Connected (bondCfg ω₀) z u₁ := fun hc =>
    hz_no_box u₁ hu1 (hc.mono_cfg h_ω_le)
  have hz_dc2 : ¬ Connected (bondCfg ω₀) z u₂ := fun hc =>
    hz_no_box u₂ hu2 (hc.mono_cfg h_ω_le)
  exact hn3 ⟨u₁, u₂, z, hi1, hi2, hz_inf_ω₀, hdc, fun hc => hz_dc1 hc.symm,
    fun hc => hz_dc2 hc.symm⟩

lemma prob_atLeastTwoInf_dual_eq_zero {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) :
    μ {ω : Config | AtLeastTwoInf (bondCfg (dualShiftCfg ω))} = 0 := by
  have hmap := congrArg (fun ν => ν {ω : Config | AtLeastTwoInf (bondCfg ω)})
    (map_config_eq_self hμ dualSiteEquiv (Equiv.refl (Fin 3)) rfl)
  have hmeas : Measurable dualShiftCfg := measurable_mapCfg _ _
  change (μ.map dualShiftCfg) {ω | AtLeastTwoInf (bondCfg ω)} =
    μ {ω | AtLeastTwoInf (bondCfg ω)} at hmap
  rw [Measure.map_apply hmeas measurableSet_atLeastTwoInf] at hmap
  change μ (dualShiftCfg ⁻¹' {ω : Config | AtLeastTwoInf (bondCfg ω)}) = 0
  rw [hmap, prob_atLeastTwoInf_eq_zero hμ]

end Uniqueness

end BurtonKeane

section ZhangSelfDuality

open scoped symmDiff

section Mod2Cycles

lemma bondStart_ne_bondEnd (b : Bond) : bondStart b ≠ bondEnd b := by
  rcases b with ⟨⟨x, y⟩, bv⟩
  cases bv <;> simp [bondStart, bondEnd, Prod.ext_iff]

def incBonds (C : Finset Bond) (u : Coord) : Finset Bond :=
  C.filter fun b => bondStart b = u ∨ bondEnd b = u

def EvenDeg (C : Finset Bond) : Prop :=
  ∀ u : Coord, Even (incBonds C u).card

def OddEndpoints (C : Finset Bond) (a b : Coord) : Prop :=
  ∀ u : Coord, Odd (incBonds C u).card ↔ (a ≠ b ∧ (u = a ∨ u = b))

lemma evenDeg_iff_oddEndpoints_refl (C : Finset Bond) (a : Coord) :
    EvenDeg C ↔ OddEndpoints C a a := by
  simp only [EvenDeg, OddEndpoints, ne_eq, not_true_eq_false, false_and, iff_false,
    Nat.not_odd_iff_even]

lemma incBonds_symmDiff_singleton (C : Finset Bond) (e : Bond) (u : Coord) :
    Even (incBonds (C ∆ {e}) u).card ↔
      ((Even (incBonds C u).card) ↔ ¬ (bondStart e = u ∨ bondEnd e = u)) := by
  classical
  by_cases hu : bondStart e = u ∨ bondEnd e = u
  · by_cases heC : e ∈ C
    · have hpart : incBonds (C ∆ {e}) u = (incBonds C u).erase e := by
        ext b
        simp only [incBonds, Finset.mem_filter, Finset.mem_erase, Finset.mem_symmDiff,
          Finset.mem_singleton]
        by_cases hbe : b = e
        · subst hbe; simp [heC]
        · simp [hbe]
      rw [hpart]
      simp only [hu, not_true_eq_false, iff_false]
      have he_in : e ∈ incBonds C u := Finset.mem_filter.mpr ⟨heC, hu⟩
      have hc := Finset.card_erase_add_one he_in
      rw [← hc, Nat.even_add_one]
      exact not_not.symm
    · have hpart : incBonds (C ∆ {e}) u = insert e (incBonds C u) := by
        ext b
        simp only [incBonds, Finset.mem_filter, Finset.mem_insert, Finset.mem_symmDiff,
          Finset.mem_singleton]
        by_cases hbe : b = e
        · subst hbe; simp [heC, hu]
        · simp [hbe]
      rw [hpart]
      simp only [hu, not_true_eq_false, iff_false]
      have he_not : e ∉ incBonds C u := fun h => heC (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem he_not, Nat.even_add_one]
  · have hsame : incBonds (C ∆ {e}) u = incBonds C u := by
      ext b
      simp only [incBonds, Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hbe : b = e
      · subst hbe; simp [hu]
      · simp [hbe]
    rw [hsame]
    simp only [hu, not_false_eq_true, iff_true]

lemma oddEndpoints_symmDiff_singleton (C : Finset Bond) {e : Bond} {a y z : Coord}
    (hC : OddEndpoints C a y)
    (he : (bondStart e = y ∧ bondEnd e = z) ∨ (bondStart e = z ∧ bondEnd e = y)) :
    OddEndpoints (C ∆ {e}) a z := by
  intro u
  have h1 := incBonds_symmDiff_singleton C e u
  rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even] at h1
  have hyz : y ≠ z := by
    intro h
    rcases he with ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩
    · exact bondStart_ne_bondEnd e (h1e.trans (h ▸ h2e.symm))
    · exact bondStart_ne_bondEnd e (h1e.trans (h ▸ h2e).symm)
  have hu_e : (bondStart e = u ∨ bondEnd e = u) ↔ (u = y ∨ u = z) := by
    rcases he with ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩
    · rw [h1e, h2e]; tauto
    · rw [h1e, h2e]; tauto
  rw [hu_e] at h1
  have h1' : Odd (incBonds (C ∆ {e}) u).card ↔
      (Odd (incBonds C u).card ↔ ¬ (u = y ∨ u = z)) := by tauto
  rw [h1', hC u]
  by_cases hua : u = a <;> by_cases huy : u = y <;> by_cases huz : u = z <;>
    by_cases hay : a = y <;> by_cases haz : a = z <;> simp_all

lemma evenDeg_symmDiff {C D : Finset Bond} (hC : EvenDeg C) (hD : EvenDeg D) :
    EvenDeg (C ∆ D) := by
  intro u
  have heq : incBonds (C ∆ D) u = (incBonds C u) ∆ (incBonds D u) := by
    ext b
    simp only [incBonds, Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [heq]
  have hsd := Finset.card_sdiff_add_card_inter (incBonds C u) (incBonds D u)
  have hds := Finset.card_sdiff_add_card_inter (incBonds D u) (incBonds C u)
  have hc1 := hC u
  have hc2 := hD u
  have hu_card : (incBonds C u ∆ incBonds D u).card =
      (incBonds C u \ incBonds D u).card + (incBonds D u \ incBonds C u).card :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [Finset.inter_comm] at hds
  rw [hu_card]
  rcases hc1 with ⟨k1, hk1⟩
  rcases hc2 with ⟨k2, hk2⟩
  refine ⟨k1 + k2 - (incBonds C u ∩ incBonds D u).card, ?_⟩
  have hle : (incBonds C u ∩ incBonds D u).card ≤ (incBonds C u).card :=
    Finset.card_le_card Finset.inter_subset_left
  omega

lemma oddEndpoints_symmDiff {C D : Finset Bond} {a b : Coord}
    (hC : OddEndpoints C a b) (hD : OddEndpoints D a b) :
    EvenDeg (C ∆ D) := by
  intro u
  have heq : incBonds (C ∆ D) u = (incBonds C u) ∆ (incBonds D u) := by
    ext b
    simp only [incBonds, Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [heq]
  have hc1 := Finset.card_sdiff_add_card_inter (incBonds C u) (incBonds D u)
  have hc2 := Finset.card_sdiff_add_card_inter (incBonds D u) (incBonds C u)
  have hu_card : (incBonds C u ∆ incBonds D u).card =
      (incBonds C u \ incBonds D u).card + (incBonds D u \ incBonds C u).card :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [Finset.inter_comm] at hc2
  rw [hu_card]
  have hparity : Odd (incBonds C u).card ↔ Odd (incBonds D u).card := by
    rw [hC u, hD u]
  by_cases ho : Odd (incBonds C u).card
  · have ho2 := hparity.mp ho
    obtain ⟨k1, hk1⟩ := ho
    obtain ⟨k2, hk2⟩ := ho2
    rw [Nat.even_iff]; omega
  · rw [Nat.not_odd_iff_even] at ho
    have he2 : Even (incBonds D u).card := by rwa [← Nat.not_odd_iff_even, ← hparity,
      Nat.not_odd_iff_even]
    obtain ⟨k1, hk1⟩ := ho
    obtain ⟨k2, hk2⟩ := he2
    rw [Nat.even_iff]; omega

lemma evenDeg_sdiff_of_subset {C B : Finset Bond} (hC : EvenDeg C) (hB : EvenDeg B)
    (hsub : C ⊆ B) : EvenDeg (B \ C) := by
  have heq : B \ C = B ∆ C := by
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
    exact ⟨fun ⟨hb, hc⟩ => Or.inl ⟨hb, hc⟩,
      fun h => h.elim id fun ⟨hc, hb⟩ => absurd (hsub hc) hb⟩
  rw [heq]
  exact evenDeg_symmDiff hB hC

def raySet (C : Finset Bond) (w : Coord) : Finset Bond :=
  C.filter fun c => c.2 = true ∧ w.1 < c.1.1 ∧ c.1.2 = w.2

def dualSide (C : Finset Bond) (w : Coord) : Bool :=
  decide (Odd (raySet C w).card)

lemma raySet_symmDiff (C D : Finset Bond) (w : Coord) :
    raySet (C ∆ D) w = (raySet C w) ∆ (raySet D w) := by
  ext c
  simp only [raySet, Finset.mem_filter, Finset.mem_symmDiff]
  tauto

lemma dualSide_symmDiff (C D : Finset Bond) (w : Coord) :
    dualSide (C ∆ D) w = xor (dualSide C w) (dualSide D w) := by
  simp only [dualSide, raySet_symmDiff]
  have hdisj : Disjoint (raySet C w \ raySet D w) (raySet D w \ raySet C w) :=
    disjoint_sdiff_sdiff
  have hu : (raySet C w ∆ raySet D w).card =
      (raySet C w \ raySet D w).card + (raySet D w \ raySet C w).card :=
    Finset.card_union_of_disjoint hdisj
  have hc1 := Finset.card_sdiff_add_card_inter (raySet C w) (raySet D w)
  have hc2 := Finset.card_sdiff_add_card_inter (raySet D w) (raySet C w)
  rw [Finset.inter_comm] at hc2
  by_cases h1 : Odd (raySet C w).card <;> by_cases h2 : Odd (raySet D w).card <;>
    simp [h1, h2]
  · obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
    rw [Nat.even_iff]; omega
  · obtain ⟨k1, hk1⟩ := h1
    rw [Nat.not_odd_iff_even] at h2; obtain ⟨k2, hk2⟩ := h2
    rw [Nat.odd_iff]; omega
  · rw [Nat.not_odd_iff_even] at h1; obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    rw [Nat.odd_iff]; omega
  · rw [Nat.not_odd_iff_even] at h1 h2
    obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
    rw [Nat.even_iff]; omega

lemma dualSide_outside {C : Finset Bond} {M : ℤ} (hM : ∀ c ∈ C, c.1.1 < M)
    {w : Coord} (hw : M ≤ w.1) : dualSide C w = false := by
  have hem : raySet C w = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have hmc := (Finset.mem_filter.mp hc).1
    have hlt := (Finset.mem_filter.mp hc).2.2.1
    have := hM c hmc
    omega
  simp [dualSide, hem]

lemma sum_incBonds_eq_touchCount (C : Finset Bond) (S : Finset Coord) :
    ∑ u ∈ S, (incBonds C u).card =
      ∑ c ∈ C, ((if bondStart c ∈ S then 1 else 0) + (if bondEnd c ∈ S then 1 else 0)) := by
  have h1 : ∀ u ∈ S, (incBonds C u).card =
      ∑ c ∈ C, ((if u = bondStart c then 1 else 0) + (if u = bondEnd c then 1 else 0)) := by
    intro u _
    rw [incBonds, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hne := bondStart_ne_bondEnd c
    by_cases hs : u = bondStart c <;> by_cases he : u = bondEnd c
    · exact absurd (hs.symm.trans he) hne
    · have hne' : bondEnd c ≠ u := fun h => he h.symm
      simp [hs.symm, hne', he]
    · have hns' : bondStart c ≠ u := fun h => hs h.symm
      simp [he.symm, hns', hs]
    · have hns' : bondStart c ≠ u := fun h => hs h.symm
      have hne' : bondEnd c ≠ u := fun h => he h.symm
      simp [hns', hne', hs, he]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

lemma dualSide_horiz_step {C : Finset Bond} {x y : ℤ}
    (hnot : ((x + 1, y), true) ∉ C) :
    dualSide C (x, y) = dualSide C (x + 1, y) := by
  have hray : raySet C (x, y) = raySet C (x + 1, y) := by
    ext c
    simp only [raySet, Finset.mem_filter]
    constructor
    · rintro ⟨hcC, hc2, hcx, hcy⟩
      refine ⟨hcC, hc2, ?_, hcy⟩
      by_contra hle
      have hxeq : c.1.1 = x + 1 := by omega
      have hceq : c = ((x + 1, y), true) :=
        Prod.ext (Prod.ext hxeq hcy) hc2
      exact hnot (hceq ▸ hcC)
    · rintro ⟨hcC, hc2, hcx, hcy⟩
      exact ⟨hcC, hc2, by omega, hcy⟩
  simp only [dualSide, hray]

lemma dualSide_vert_step {C : Finset Bond} (hC : EvenDeg C) {x y : ℤ}
    (hnot : ((x, y + 1), false) ∉ C) :
    dualSide C (x, y) = dualSide C (x, y + 1) := by
  classical
  let M : ℤ := max (x + 1) (((C.sup (fun c : Bond => c.1.1.natAbs) : ℕ) : ℤ) + 2)
  have hM_c : ∀ c ∈ C, c.1.1 < M := by
    intro c hc
    have hle : c.1.1.natAbs ≤ C.sup (fun b : Bond => b.1.1.natAbs) :=
      Finset.le_sup (f := fun b : Bond => b.1.1.natAbs) hc
    have hleM : ((C.sup (fun b : Bond => b.1.1.natAbs) : ℕ) : ℤ) + 2 ≤ M := le_max_right _ _
    omega
  have hxM : x < M := by
    have : x + 1 ≤ M := le_max_left _ _
    omega
  let S : Finset Coord := (Finset.Ioc x M).image fun t => (t, y + 1)
  have hmemS : ∀ p : Coord, p ∈ S ↔ x < p.1 ∧ p.1 ≤ M ∧ p.2 = y + 1 := by
    intro ⟨a, b⟩
    simp only [S, Finset.mem_image, Finset.mem_Ioc, Prod.mk.injEq]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl, rfl⟩; exact ⟨ht1, ht2, rfl⟩
    · rintro ⟨h1, h2, rfl⟩; exact ⟨a, ⟨h1, h2⟩, rfl, rfl⟩
  let H : Finset Bond := C.filter fun c => c.2 = false ∧ x < c.1.1 ∧ c.1.2 = y + 1
  let R1 : Finset Bond := raySet C (x, y)
  let R2 : Finset Bond := raySet C (x, y + 1)
  have hterm : ∀ c ∈ C,
      ((if bondStart c ∈ S then (1 : ℕ) else 0) + (if bondEnd c ∈ S then 1 else 0)) =
        (if c ∈ R1 then 1 else 0) + (if c ∈ R2 then 1 else 0) + (if c ∈ H then 2 else 0) := by
    intro c hc
    have hcM := hM_c c hc
    rcases c with ⟨⟨i, j⟩, bv⟩
    dsimp only at hcM
    cases bv
    · simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte, hmemS, R1, R2, H, raySet,
        Finset.mem_filter, and_false, false_and]
      by_cases hxi : x < i <;> by_cases hjy : j = y + 1
      · subst hjy
        have hhi : i ≤ M := by omega
        have hi1 : i + 1 ≤ M := by omega
        simp [hc, hxi, hhi, hi1, show x < i + 1 by omega]
      · simp [hjy]
      · subst hjy
        have hneq : i ≠ x := by
          intro hix
          subst hix
          exact hnot hc
        have hx1 : ¬ (x < i + 1) := by omega
        simp [hxi, hx1]
      · simp [hjy]
    · simp only [bondStart, bondEnd, hmemS, R1, R2, H, raySet, Finset.mem_filter,
        Bool.true_eq_false, false_and, ↓reduceIte]
      have hiM : i ≤ M := by omega
      by_cases hxi : x < i
      · by_cases hj0 : j = y <;> by_cases hj1 : j = y + 1
        · omega
        · rw [hj0] at hc
          simp [hc, hxi, hiM, hj0, show y ≠ y + 1 by omega]
        · rw [hj1] at hc
          simp [hc, hxi, hiM, hj1, show y + 1 ≠ y by omega, show y + 1 + 1 ≠ y + 1 by omega]
        · simp [hxi, hj0, hj1, show j + 1 ≠ y + 1 by omega]
      · simp [hxi]
  have hsum_even : Even (∑ u ∈ S, (incBonds C u).card) := by
    exact Finset.sum_induction (fun u => (incBonds C u).card) (fun a => Even a)
      (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ (fun u _ => hC u)
  rw [sum_incBonds_eq_touchCount, Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_even
  have hR1_sub : R1 ⊆ C := Finset.filter_subset _ _
  have hR2_sub : R2 ⊆ C := Finset.filter_subset _ _
  have hs1 : ∑ c ∈ C, (if c ∈ R1 then (1 : ℕ) else 0) = R1.card := by
    rw [← Finset.card_filter]; congr 1; ext c
    simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hR1_sub h
  have hs2 : ∑ c ∈ C, (if c ∈ R2 then (1 : ℕ) else 0) = R2.card := by
    rw [← Finset.card_filter]; congr 1; ext c
    simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hR2_sub h
  have hsH : ∑ c ∈ C, (if c ∈ H then (2 : ℕ) else 0) = 2 * H.card := by
    have hH_sub : H ⊆ C := Finset.filter_subset _ _
    have hfilt : C.filter (fun c => c ∈ H) = H := by
      ext c; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hH_sub h
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hs1, hs2, hsH] at hsum_even
  rcases hsum_even with ⟨k, hk⟩
  simp only [dualSide]
  by_cases ho1 : Odd R1.card <;> by_cases ho2 : Odd R2.card <;> simp [R1, R2, ho1, ho2]
  · obtain ⟨a, ha⟩ := ho1
    rw [Nat.not_odd_iff_even] at ho2; obtain ⟨b, hb⟩ := ho2
    omega
  · rw [Nat.not_odd_iff_even] at ho1; obtain ⟨a, ha⟩ := ho1
    obtain ⟨b, hb⟩ := ho2
    omega

lemma dualSide_adj_of_evenDeg {C : Finset Bond} (hC : EvenDeg C)
    {g_d : Bond → Bool} (hno : ∀ b : Bond, g_d b = true → dualCrossBond b ∉ C)
    {u w : Coord} {a : Coord → Prop} (h : adjOn g_d a u w) :
    dualSide C u = dualSide C w := by
  rcases h with ⟨_, _, ⟨⟨x, y⟩, bv⟩, hbg, hs⟩
  have hnc := hno ((x, y), bv) hbg
  cases bv
  · dsimp only [dualCrossBond, Bool.false_eq_true, ↓reduceIte] at hnc
    have hs' := dualSide_horiz_step hnc
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · rw [← h1, ← h2]; exact hs'
    · rw [← h1, ← h2]; exact hs'.symm
  · dsimp only [dualCrossBond, ↓reduceIte] at hnc
    have hs' := dualSide_vert_step hC hnc
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [bondStart, bondEnd, ↓reduceIte] at h1 h2
    · rw [← h1, ← h2]; exact hs'
    · rw [← h1, ← h2]; exact hs'.symm

lemma dualSide_reach_of_evenDeg {C : Finset Bond} (hC : EvenDeg C)
    {g_d : Bond → Bool} (hno : ∀ b : Bond, g_d b = true → dualCrossBond b ∉ C)
    {a : Coord → Prop} {u w : Coord} (h : ReachOn g_d a u w) :
    dualSide C u = dualSide C w := by
  induction h with
  | refl => rfl
  | step _ hadj ih => exact ih.trans (dualSide_adj_of_evenDeg hC hno hadj)

end Mod2Cycles

section WalkCycles

open scoped symmDiff

private lemma odd_symmDiff_iff (A B : Finset Bond) :
    Odd (A ∆ B).card ↔ (Odd A.card ↔ Even B.card) := by
  have hc1 := Finset.card_sdiff_add_card_inter A B
  have hc2 := Finset.card_sdiff_add_card_inter B A
  have hu : (A ∆ B).card = (A \ B).card + (B \ A).card :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [Finset.inter_comm] at hc2
  simp only [hu, Nat.odd_iff, Nat.even_iff]
  omega

lemma oddEndpoints_symm {C : Finset Bond} {a b : Coord}
    (h : OddEndpoints C a b) : OddEndpoints C b a := fun u => by
  rw [h u]; exact ⟨fun ⟨hne, hmem⟩ => ⟨hne.symm, hmem.symm⟩,
    fun ⟨hne, hmem⟩ => ⟨hne.symm, hmem.symm⟩⟩

lemma oddEndpoints_trans {C D : Finset Bond} {a b c : Coord}
    (hC : OddEndpoints C a b) (hD : OddEndpoints D b c) :
    OddEndpoints (C ∆ D) a c := by
  intro u
  have heq : incBonds (C ∆ D) u = (incBonds C u) ∆ (incBonds D u) := by
    ext x; simp only [incBonds, Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [heq, odd_symmDiff_iff, ← Nat.not_odd_iff_even, hC u, hD u]
  by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;>
    by_cases hua : u = a <;> by_cases hub : u = b <;> by_cases huc : u = c <;>
    simp_all

lemma oddEndpoints_iff_evenDeg_symmDiff {C B : Finset Bond} {a b : Coord}
    (hB : EvenDeg B) : OddEndpoints (C ∆ B) a b ↔ OddEndpoints C a b := by
  refine forall_congr' fun u => ?_
  have heq : incBonds (C ∆ B) u = (incBonds C u) ∆ (incBonds B u) := by
    ext x; simp only [incBonds, Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [heq, odd_symmDiff_iff]
  simp only [hB u, iff_true]

lemma reachOn_exists_oddEndpoints {g : Bond → Bool} {allowed : Coord → Prop} {a b : Coord}
    (h : ReachOn g allowed a b) :
    ∃ C : Finset Bond,
      (∀ c ∈ C, g c = true ∧ allowed (bondStart c) ∧ allowed (bondEnd c)) ∧
      OddEndpoints C a b := by
  induction h with
  | refl =>
    refine ⟨∅, fun _ hc => absurd hc (Finset.notMem_empty _), fun u => ?_⟩
    simp [incBonds]
  | @step y z _ hadj ih =>
    rcases ih with ⟨C, hC_ok, hC_end⟩
    rcases hadj with ⟨hy, hz, e, he_g, hes⟩
    refine ⟨C ∆ {e}, fun c hc => ?_, oddEndpoints_symmDiff_singleton C hC_end hes⟩
    rcases Finset.mem_symmDiff.mp hc with ⟨hcC, _⟩ | ⟨hc_e, _⟩
    · exact hC_ok c hcC
    · rw [Finset.mem_singleton.mp hc_e]
      rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨he_g, hy, hz⟩
      · rw [h1, h2]; exact ⟨he_g, hz, hy⟩

end WalkCycles

section DualWalkSteps

def dualBox (m : ℕ) : Finset Coord :=
  Finset.Icc (-((m : ℤ) + 1)) (m : ℤ) ×ˢ Finset.Icc (-((m : ℤ) + 1)) (m : ℤ)

lemma mem_dualBox {m : ℕ} {w : Coord} :
    w ∈ dualBox m ↔
      -((m : ℤ) + 1) ≤ w.1 ∧ w.1 ≤ m ∧ -((m : ℤ) + 1) ≤ w.2 ∧ w.2 ≤ m := by
  simp only [dualBox, Finset.mem_product, Finset.mem_Icc]
  tauto

lemma boxVerts_sub_dualBox (m : ℕ) : boxVerts m ⊆ dualBox m := by
  intro w hw
  rw [mem_boxVerts] at hw
  rw [mem_dualBox]
  omega

lemma dualBox_mono {m n : ℕ} (h : m ≤ n) : dualBox m ⊆ dualBox n := by
  intro w hw
  rw [mem_dualBox] at hw ⊢
  omega

lemma dualSide_outside_le {C : Finset Bond} {M : ℤ} (hM : ∀ c ∈ C, c.1.1 ≤ M)
    {w : Coord} (hw : M ≤ w.1) : dualSide C w = false := by
  have hem : raySet C w = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have hmc := (Finset.mem_filter.mp hc).1
    have hlt := (Finset.mem_filter.mp hc).2.2.1
    have := hM c hmc
    omega
  simp [dualSide, hem]

lemma dualSide_horiz_nat {C : Finset Bond} {y : ℤ} :
    ∀ (d : ℕ) (a : ℤ), (∀ k : ℕ, k < d → ((a + k + 1, y), true) ∉ C) →
      dualSide C (a, y) = dualSide C (a + d, y)
  | 0, a, _ => by simp
  | d + 1, a, hno => by
    have h1 := dualSide_horiz_nat d a fun k hk => hno k (Nat.lt_succ_of_lt hk)
    have hstep := dualSide_horiz_step (C := C) (x := a + d) (y := y) (by
      have := hno d (Nat.lt_succ_self d)
      simpa [Int.add_assoc] using this)
    rw [h1, hstep]
    simp [Int.add_assoc]

lemma dualSide_horiz_seg {C : Finset Bond} {y a b : ℤ}
    (hno : ∀ i : ℤ, min a b ≤ i → i < max a b → ((i + 1, y), true) ∉ C) :
    dualSide C (a, y) = dualSide C (b, y) := by
  by_cases hab : a ≤ b
  · have hb : a + ((b - a).toNat : ℤ) = b := by omega
    have h := dualSide_horiz_nat (C := C) (y := y) (b - a).toNat a fun k hk =>
      hno (a + k) (by omega) (by omega)
    rwa [hb] at h
  · have ha : b + ((a - b).toNat : ℤ) = a := by omega
    have h := dualSide_horiz_nat (C := C) (y := y) (a - b).toNat b fun k hk =>
      hno (b + k) (by omega) (by omega)
    rw [ha] at h
    exact h.symm

lemma dualSide_vert_nat {C : Finset Bond} (hC : EvenDeg C) {x : ℤ} :
    ∀ (d : ℕ) (a : ℤ), (∀ k : ℕ, k < d → ((x, a + k + 1), false) ∉ C) →
      dualSide C (x, a) = dualSide C (x, a + d)
  | 0, a, _ => by simp
  | d + 1, a, hno => by
    have h1 := dualSide_vert_nat hC d a fun k hk => hno k (Nat.lt_succ_of_lt hk)
    have hstep := dualSide_vert_step hC (x := x) (y := a + d) (by
      have := hno d (Nat.lt_succ_self d)
      simpa [Int.add_assoc] using this)
    rw [h1, hstep]
    simp [Int.add_assoc]

lemma dualSide_vert_seg {C : Finset Bond} (hC : EvenDeg C) {x a b : ℤ}
    (hno : ∀ j : ℤ, min a b ≤ j → j < max a b → ((x, j + 1), false) ∉ C) :
    dualSide C (x, a) = dualSide C (x, b) := by
  by_cases hab : a ≤ b
  · have hb : a + ((b - a).toNat : ℤ) = b := by omega
    have h := dualSide_vert_nat hC (x := x) (b - a).toNat a fun k hk =>
      hno (a + k) (by omega) (by omega)
    rwa [hb] at h
  · have ha : b + ((a - b).toNat : ℤ) = a := by omega
    have h := dualSide_vert_nat hC (x := x) (a - b).toNat b fun k hk =>
      hno (b + k) (by omega) (by omega)
    rw [ha] at h
    exact h.symm

lemma dualSide_eq_false_of_not_dualBox {C : Finset Bond} (hC : EvenDeg C) {M : ℕ}
    (hM : 1 ≤ M) (hsub : C ⊆ boxBonds M) {w : Coord} (hw : w ∉ dualBox (M - 1)) :
    dualSide C w = false := by
  have hC_x : ∀ c ∈ C, c.1.1 ≤ M := by
    intro c hc
    have hcb := mem_boxBonds.mp (hsub hc)
    rw [mem_boxVerts] at hcb
    exact hcb.1.2.1
  have htop_out : ∀ y : ℤ, (M : ℤ) ≤ y → ∀ i : ℤ, ((i + 1, y), true) ∉ C := by
    intro y hy i hc
    have hcb := mem_boxBonds.mp (hsub hc)
    have he := hcb.2
    rw [mem_boxVerts] at he
    simp only [bondEnd, ↓reduceIte] at he
    omega
  have hbot_out : ∀ y : ℤ, y < -(M : ℤ) → ∀ i : ℤ, ((i + 1, y), true) ∉ C := by
    intro y hy i hc
    have hcb := mem_boxBonds.mp (hsub hc)
    have hs := hcb.1
    rw [mem_boxVerts] at hs
    simp only [bondStart] at hs
    omega
  rw [mem_dualBox] at hw
  have hcases : (M : ℤ) ≤ w.1 ∨ (M : ℤ) ≤ w.2 ∨ w.2 < -(M : ℤ) ∨ w.1 < -(M : ℤ) := by
    omega
  rcases hcases with h1 | h2 | h3 | h4
  · exact dualSide_outside_le hC_x h1
  · have hseg := dualSide_horiz_seg (C := C) (y := w.2) (a := w.1) (b := max w.1 (M : ℤ))
      (fun i _ _ => htop_out w.2 h2 i)
    rw [hseg]
    exact dualSide_outside_le hC_x (le_max_right _ _)
  · have hseg := dualSide_horiz_seg (C := C) (y := w.2) (a := w.1) (b := max w.1 (M : ℤ))
      (fun i _ _ => hbot_out w.2 h3 i)
    rw [hseg]
    exact dualSide_outside_le hC_x (le_max_right _ _)
  · have hleft_out : ∀ j : ℤ, ((w.1, j + 1), false) ∉ C := by
      intro j hc
      have hcb := mem_boxBonds.mp (hsub hc)
      have hs := hcb.1
      rw [mem_boxVerts] at hs
      simp only [bondStart] at hs
      omega
    have hv := dualSide_vert_seg hC (x := w.1) (a := w.2) (b := -(M : ℤ) - 1)
      (fun j _ _ => hleft_out j)
    have hh := dualSide_horiz_seg (C := C) (y := -(M : ℤ) - 1) (a := w.1) (b := max w.1 (M : ℤ))
      (fun i _ _ => hbot_out (-(M : ℤ) - 1) (by omega) i)
    rw [hv, hh]
    exact dualSide_outside_le hC_x (le_max_right _ _)

lemma dualSide_cross_flip {C : Finset Bond} {x y : ℤ}
    (hin : ((x + 1, y), true) ∈ C) :
    dualSide C (x, y) = !(dualSide C (x + 1, y)) := by
  have hnot : ((x + 1, y), true) ∉ raySet C (x + 1, y) := by
    intro h
    have hlt := (Finset.mem_filter.mp h).2.2.1
    dsimp only at hlt
    omega
  have hins : raySet C (x, y) = insert ((x + 1, y), true) (raySet C (x + 1, y)) := by
    ext c
    simp only [raySet, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hcC, hc2, hcx, hcy⟩
      by_cases hceq : c = ((x + 1, y), true)
      · exact Or.inl hceq
      · refine Or.inr ⟨hcC, hc2, ?_, hcy⟩
        by_contra hle
        exact hceq (Prod.ext (Prod.ext (by dsimp only; omega) hcy) hc2)
    · rintro (rfl | ⟨hcC, hc2, hcx, hcy⟩)
      · exact ⟨hin, rfl, by dsimp only; omega, rfl⟩
      · exact ⟨hcC, hc2, by omega, hcy⟩
  simp only [dualSide, hins, Finset.card_insert_of_notMem hnot, Nat.odd_add_one]
  by_cases h : Odd (raySet C (x + 1, y)).card <;> simp [h]

end DualWalkSteps

section BoundaryCycle

def bdryBonds (M : ℕ) : Finset Bond :=
  (boxBonds M).filter fun b => bondStart b ∈ bdryVerts M ∧ bondEnd b ∈ bdryVerts M

lemma bdryBonds_sub_boxBonds (M : ℕ) : bdryBonds M ⊆ boxBonds M :=
  Finset.filter_subset _ _

lemma mem_bdryBonds_iff {M : ℕ} (hM : 1 ≤ M) {b : Bond} :
    b ∈ bdryBonds M ↔
      (b.2 = false ∧ -(M : ℤ) ≤ b.1.1 ∧ b.1.1 < M ∧ (b.1.2 = -(M : ℤ) ∨ b.1.2 = M)) ∨
      (b.2 = true ∧ (b.1.1 = -(M : ℤ) ∨ b.1.1 = M) ∧ -(M : ℤ) ≤ b.1.2 ∧ b.1.2 < M) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  simp only [bdryBonds, Finset.mem_filter, mem_boxBonds, mem_bdryVerts, mem_boxVerts,
    bondStart, bondEnd]
  cases bv
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, or_false, true_and]
    constructor
    · intro ⟨⟨hi1, hi2⟩, ⟨_, hs⟩, ⟨_, he⟩⟩
      omega
    · intro ⟨hi1, hi2, hj⟩
      refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega, by omega, by omega⟩, by rcases hj with h | h <;> omega⟩,
        ⟨⟨by omega, by omega, by omega, by omega⟩, by rcases hj with h | h <;> omega⟩⟩
  · simp only [↓reduceIte, Bool.true_eq_false, false_and, false_or, true_and]
    constructor
    · intro ⟨⟨hi1, hi2⟩, ⟨_, hs⟩, ⟨_, he⟩⟩
      omega
    · intro ⟨hi, hj1, hj2⟩
      refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega, by omega, by omega⟩, by rcases hi with h | h <;> omega⟩,
        ⟨⟨by omega, by omega, by omega, by omega⟩, by rcases hi with h | h <;> omega⟩⟩

lemma dualSide_bdryBonds {M : ℕ} (hM : 1 ≤ M) {w : Coord} (hw : w ∈ dualBox (M - 1)) :
    dualSide (bdryBonds M) w = true := by
  rw [mem_dualBox] at hw
  have hray : raySet (bdryBonds M) w = {(((M : ℤ), w.2), true)} := by
    ext c
    simp only [raySet, Finset.mem_filter, mem_bdryBonds_iff hM, Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨h2, _, _, _⟩ | ⟨_, hi, hj1, hj2⟩), hc2, hwx, hwy⟩
      · exact absurd (h2.symm.trans hc2) Bool.false_ne_true
      · have hic : c.1.1 = M := by
          rcases hi with h | h <;> omega
        exact Prod.ext (Prod.ext hic hwy) hc2
    · rintro rfl
      exact ⟨Or.inr ⟨rfl, Or.inr rfl, by dsimp only; omega, by dsimp only; omega⟩,
        rfl, by dsimp only; omega, rfl⟩
  simp [dualSide, hray]

def bdryVert (M k : ℕ) : Coord :=
  let s : ℤ := M
  if k < 2 * M then (-s + k, -s)
  else if k < 4 * M then (s, -s + (k - 2 * M))
  else if k < 6 * M then (s - (k - 4 * M), s)
  else (-s, s - (k - 6 * M))

def bdryEdge (M k : ℕ) : Bond :=
  let s : ℤ := M
  if k < 2 * M then ((-s + k, -s), false)
  else if k < 4 * M then ((s, -s + (k - 2 * M)), true)
  else if k < 6 * M then ((s - (k - 4 * M) - 1, s), false)
  else ((-s, s - (k - 6 * M) - 1), true)

lemma bdryVert_wrap (M : ℕ) : bdryVert M (8 * M) = bdryVert M 0 := by
  by_cases hM : M = 0
  · subst hM; simp [bdryVert]
  · have hm : 1 ≤ M := Nat.pos_of_ne_zero hM
    simp only [bdryVert]
    split_ifs <;> try omega
    refine Prod.ext (by simp) (by omega)

lemma bdryEdge_endpoints {M k : ℕ} (_hk : k < 8 * M) :
    (bondStart (bdryEdge M k) = bdryVert M k ∧
      bondEnd (bdryEdge M k) = bdryVert M (k + 1)) ∨
    (bondStart (bdryEdge M k) = bdryVert M (k + 1) ∧
      bondEnd (bdryEdge M k) = bdryVert M k) := by
  simp only [bdryEdge, bdryVert, bondStart, bondEnd]
  by_cases h1 : k < 2 * M
  · left
    simp only [h1, ↓reduceIte, Bool.false_eq_true]
    by_cases h1' : k + 1 < 2 * M
    · simp only [h1', ↓reduceIte]
      refine ⟨trivial, Prod.ext (by omega) rfl⟩
    · have h2' : k + 1 < 4 * M := by omega
      simp only [h1', h2', ↓reduceIte]
      refine ⟨trivial, Prod.ext (by omega) (by omega)⟩
  · by_cases h2 : k < 4 * M
    · left
      simp only [h1, h2, ↓reduceIte]
      by_cases h2' : k + 1 < 4 * M
      · have h1' : ¬ (k + 1 < 2 * M) := by omega
        simp only [h1', h2', ↓reduceIte]
        refine ⟨trivial, Prod.ext rfl (by omega)⟩
      · have h1' : ¬ (k + 1 < 2 * M) := by omega
        have h3' : k + 1 < 6 * M := by omega
        simp only [h1', h2', h3', ↓reduceIte]
        refine ⟨trivial, Prod.ext (by omega) (by omega)⟩
    · by_cases h3 : k < 6 * M
      · right
        simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
        by_cases h3' : k + 1 < 6 * M
        · have h1' : ¬ (k + 1 < 2 * M) := by omega
          have h2' : ¬ (k + 1 < 4 * M) := by omega
          simp only [h1', h2', h3', ↓reduceIte]
          refine ⟨Prod.ext (by omega) rfl, Prod.ext (by omega) rfl⟩
        · have h1' : ¬ (k + 1 < 2 * M) := by omega
          have h2' : ¬ (k + 1 < 4 * M) := by omega
          simp only [h1', h2', h3', ↓reduceIte]
          refine ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) rfl⟩
      · right
        simp only [h1, h2, h3, ↓reduceIte]
        have h1' : ¬ (k + 1 < 2 * M) := by omega
        have h2' : ¬ (k + 1 < 4 * M) := by omega
        have h3' : ¬ (k + 1 < 6 * M) := by omega
        simp only [h1', h2', h3', ↓reduceIte]
        refine ⟨Prod.ext rfl (by omega), Prod.ext rfl (by omega)⟩

lemma bdryEdge_inj {M i j : ℕ} (hi : i < 8 * M) (hj : j < 8 * M)
    (he : bdryEdge M i = bdryEdge M j) : i = j := by
  simp only [bdryEdge] at he
  by_cases hi1 : i < 2 * M <;> by_cases hi2 : i < 4 * M <;> by_cases hi3 : i < 6 * M <;>
    by_cases hj1 : j < 2 * M <;> by_cases hj2 : j < 4 * M <;> by_cases hj3 : j < 6 * M <;>
    simp only [hi1, hi2, hi3, hj1, hj2, hj3, ↓reduceIte, Prod.mk.injEq] at he
  all_goals
    rcases he with ⟨⟨hx, hy⟩, hbv⟩
    first | exact absurd hbv Bool.false_ne_true | exact absurd hbv Bool.false_ne_true.symm | omega

lemma bdryVert_surj {M : ℕ} (hM : 1 ≤ M) {u : Coord} (hu : u ∈ bdryVerts M) :
    ∃ k < 8 * M, bdryVert M k = u := by
  rw [mem_bdryVerts, mem_boxVerts] at hu
  rcases hu with ⟨⟨hx1, hx2, hy1, hy2⟩, hside⟩
  rcases u with ⟨x, y⟩
  dsimp only at hx1 hx2 hy1 hy2 hside
  by_cases hbot : y = -(M : ℤ) ∧ x < (M : ℤ)
  · refine ⟨(x + M).toNat, by omega, ?_⟩
    have h1 : (x + M).toNat < 2 * M := by omega
    simp only [bdryVert, h1, ↓reduceIte]
    exact Prod.ext (by omega) hbot.1.symm
  · by_cases hright : x = (M : ℤ) ∧ y < (M : ℤ)
    · refine ⟨2 * M + (y + M).toNat, by omega, ?_⟩
      have h1 : ¬ (2 * M + (y + M).toNat < 2 * M) := by omega
      have h2 : 2 * M + (y + M).toNat < 4 * M := by omega
      simp only [bdryVert, h1, h2, ↓reduceIte]
      exact Prod.ext hright.1.symm (by omega)
    · by_cases htop : y = (M : ℤ) ∧ -(M : ℤ) < x
      · refine ⟨4 * M + ((M : ℤ) - x).toNat, by omega, ?_⟩
        have h1 : ¬ (4 * M + ((M : ℤ) - x).toNat < 2 * M) := by omega
        have h2 : ¬ (4 * M + ((M : ℤ) - x).toNat < 4 * M) := by omega
        have h3 : 4 * M + ((M : ℤ) - x).toNat < 6 * M := by omega
        simp only [bdryVert, h1, h2, h3, ↓reduceIte]
        exact Prod.ext (by omega) htop.1.symm
      · have hleft : x = -(M : ℤ) ∧ -(M : ℤ) < y := by
          rcases hside with h | h | h | h <;> omega
        refine ⟨6 * M + ((M : ℤ) - y).toNat, by omega, ?_⟩
        have h1 : ¬ (6 * M + ((M : ℤ) - y).toNat < 2 * M) := by omega
        have h2 : ¬ (6 * M + ((M : ℤ) - y).toNat < 4 * M) := by omega
        have h3 : ¬ (6 * M + ((M : ℤ) - y).toNat < 6 * M) := by omega
        simp only [bdryVert, h1, h2, h3, ↓reduceIte]
        exact Prod.ext hleft.1.symm (by omega)

lemma bdryEdge_image_eq {M : ℕ} (hM : 1 ≤ M) :
    (Finset.range (8 * M)).image (bdryEdge M) = bdryBonds M := by
  ext b
  simp only [Finset.mem_image, Finset.mem_range, mem_bdryBonds_iff hM]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [bdryEdge]
    split_ifs <;> [left; right; left; right] <;> dsimp only
    · exact ⟨rfl, by omega, by omega, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl, by omega, by omega⟩
    · exact ⟨rfl, by omega, by omega, Or.inr rfl⟩
    · exact ⟨rfl, Or.inl rfl, by omega, by omega⟩
  · rintro (⟨hb2, h1, h2, h3⟩ | ⟨hb2, h1, h2, h3⟩)
    · rcases b with ⟨⟨i, j⟩, bv⟩
      dsimp only at hb2 h1 h2 h3
      subst hb2
      rcases h3 with rfl | rfl
      · refine ⟨(i + M).toNat, by omega, ?_⟩
        have hk1 : (i + M).toNat < 2 * M := by omega
        simp only [bdryEdge, hk1, ↓reduceIte, Prod.mk.injEq]
        exact ⟨⟨by omega, trivial⟩, trivial⟩
      · refine ⟨4 * M + ((M : ℤ) - 1 - i).toNat, by omega, ?_⟩
        have hk1 : ¬ (4 * M + ((M : ℤ) - 1 - i).toNat < 2 * M) := by omega
        have hk2 : ¬ (4 * M + ((M : ℤ) - 1 - i).toNat < 4 * M) := by omega
        have hk3 : 4 * M + ((M : ℤ) - 1 - i).toNat < 6 * M := by omega
        simp only [bdryEdge, hk1, hk2, hk3, ↓reduceIte, Prod.mk.injEq]
        exact ⟨⟨by omega, trivial⟩, trivial⟩
    · rcases b with ⟨⟨i, j⟩, bv⟩
      dsimp only at hb2 h1 h2 h3
      subst hb2
      rcases h1 with rfl | rfl
      · refine ⟨6 * M + ((M : ℤ) - 1 - j).toNat, by omega, ?_⟩
        have hk1 : ¬ (6 * M + ((M : ℤ) - 1 - j).toNat < 2 * M) := by omega
        have hk2 : ¬ (6 * M + ((M : ℤ) - 1 - j).toNat < 4 * M) := by omega
        have hk3 : ¬ (6 * M + ((M : ℤ) - 1 - j).toNat < 6 * M) := by omega
        simp only [bdryEdge, hk1, hk2, hk3, ↓reduceIte, Prod.mk.injEq]
        exact ⟨⟨trivial, by omega⟩, trivial⟩
      · refine ⟨2 * M + (j + M).toNat, by omega, ?_⟩
        have hk1 : ¬ (2 * M + (j + M).toNat < 2 * M) := by omega
        have hk2 : 2 * M + (j + M).toNat < 4 * M := by omega
        simp only [bdryEdge, hk1, hk2, ↓reduceIte, Prod.mk.injEq]
        exact ⟨⟨trivial, by omega⟩, trivial⟩

def segBonds (M a d : ℕ) : Finset Bond :=
  (Finset.Ico a (a + d)).image (bdryEdge M)

lemma segBonds_oddEndpoints {M : ℕ} :
    ∀ (d a : ℕ), a + d ≤ 8 * M →
      OddEndpoints (segBonds M a d) (bdryVert M a) (bdryVert M (a + d))
  | 0, a, _ => fun u => by
    have hem : segBonds M a 0 = ∅ := by simp [segBonds]
    rw [hem]
    simp [incBonds]
  | d + 1, a, had => by
    have ih := segBonds_oddEndpoints (M := M) d a (by omega)
    have hnot : bdryEdge M (a + d) ∉ segBonds M a d := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, he⟩
      rw [Finset.mem_Ico] at hi
      have hidx := bdryEdge_inj (M := M) (i := i) (j := a + d) (by omega) (by omega) he
      omega
    have heq : segBonds M a (d + 1) = segBonds M a d ∆ {bdryEdge M (a + d)} := by
      have hins : segBonds M a (d + 1) = insert (bdryEdge M (a + d)) (segBonds M a d) := by
        ext b
        simp only [segBonds, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
          by_cases hid : i = a + d
          · left; exact hid ▸ rfl
          · right; exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
        · rintro (rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
          · exact ⟨a + d, ⟨by omega, by omega⟩, rfl⟩
          · exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
      rw [hins]
      ext b
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hb : b = bdryEdge M (a + d)
      · subst hb; simp [hnot]
      · simp [hb]
    rw [heq]
    have h1 := oddEndpoints_symmDiff_singleton (segBonds M a d) ih
      (bdryEdge_endpoints (M := M) (k := a + d) (by omega))
    simpa [Nat.add_assoc] using h1

lemma evenDeg_bdryBonds (M : ℕ) : EvenDeg (bdryBonds M) := by
  by_cases hM : M = 0
  · subst hM
    have hem : bdryBonds 0 = ∅ := by
      ext b
      rcases b with ⟨⟨i, j⟩, bv⟩
      simp only [bdryBonds, Finset.mem_filter, mem_boxBonds, mem_bdryVerts, mem_boxVerts,
        bondStart, bondEnd, Finset.notMem_empty, iff_false]
      cases bv <;> simp <;> omega
    rw [hem]
    intro u
    simp [incBonds]
  · have hm : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hrng : Finset.Ico 0 (8 * M) = Finset.range (8 * M) := by
      ext x; simp
    have hseg : segBonds M 0 (8 * M) = bdryBonds M := by
      rw [segBonds, zero_add, hrng, bdryEdge_image_eq hm]
    have ho := segBonds_oddEndpoints (M := M) (8 * M) 0 (by omega)
    rw [zero_add, hseg, bdryVert_wrap] at ho
    exact (evenDeg_iff_oddEndpoints_refl (bdryBonds M) (bdryVert M 0)).mpr ho

lemma bdryBonds_arc_decomp {M : ℕ} (hM : 1 ≤ M) {u v : Coord}
    (hu : u ∈ bdryVerts M) (hv : v ∈ bdryVerts M) :
    ∃ Arc1 Arc2 : Finset Bond, Disjoint Arc1 Arc2 ∧ Arc1 ∪ Arc2 = bdryBonds M ∧
      OddEndpoints Arc1 u v ∧ OddEndpoints Arc2 u v := by
  obtain ⟨i, hi, rfl⟩ := bdryVert_surj hM hu
  obtain ⟨j, hj, rfl⟩ := bdryVert_surj hM hv
  let a := min i j
  let b := max i j
  let Arc1 := segBonds M a (b - a)
  let Arc2 := bdryBonds M \ Arc1
  have hsub : Arc1 ⊆ bdryBonds M := by
    rw [← bdryEdge_image_eq hM]
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
    rw [Finset.mem_Ico] at hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  have hArc1 : OddEndpoints Arc1 (bdryVert M i) (bdryVert M j) := by
    have h0 := segBonds_oddEndpoints (M := M) (b - a) a (by omega)
    have hba : a + (b - a) = b := by omega
    rw [hba] at h0
    dsimp only [Arc1]
    by_cases hij : i ≤ j
    · simp only [a, b, min_eq_left hij, max_eq_right hij] at h0 ⊢
      exact h0
    · simp only [a, b, min_eq_right (le_of_not_ge hij), max_eq_left (le_of_not_ge hij)] at h0 ⊢
      exact oddEndpoints_symm h0
  have hArc2 : OddEndpoints Arc2 (bdryVert M i) (bdryVert M j) := by
    have hsd : Arc2 = Arc1 ∆ bdryBonds M := by
      ext e
      simp only [Arc2, Finset.mem_sdiff, Finset.mem_symmDiff]
      exact ⟨fun ⟨hb, ha⟩ => Or.inr ⟨hb, ha⟩,
        fun h => h.elim (fun ⟨ha, hb⟩ => absurd (hsub ha) hb) id⟩
    rw [hsd]
    exact (oddEndpoints_iff_evenDeg_symmDiff (evenDeg_bdryBonds M)).mpr hArc1
  exact ⟨Arc1, Arc2, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub,
    hArc1, hArc2⟩

end BoundaryCycle

section DummyConstruction

def horizSeg (y a b : ℤ) : Finset Bond :=
  (Finset.Ico (min a b) (max a b)).image fun i => ((i, y), false)

def vertSeg (x a b : ℤ) : Finset Bond :=
  (Finset.Ico (min a b) (max a b)).image fun j => ((x, j), true)

lemma mem_horizSeg {y a b : ℤ} {c : Bond} :
    c ∈ horizSeg y a b ↔ c.2 = false ∧ c.1.2 = y ∧ min a b ≤ c.1.1 ∧ c.1.1 < max a b := by
  simp only [horizSeg, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨rfl, rfl, hi1, hi2⟩
  · rintro ⟨h2, h12, hlo, hhi⟩
    refine ⟨c.1.1, ⟨hlo, hhi⟩, Prod.ext (Prod.ext rfl h12.symm) h2.symm⟩

lemma mem_vertSeg {x a b : ℤ} {c : Bond} :
    c ∈ vertSeg x a b ↔ c.2 = true ∧ c.1.1 = x ∧ min a b ≤ c.1.2 ∧ c.1.2 < max a b := by
  simp only [vertSeg, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩; exact ⟨rfl, rfl, hj1, hj2⟩
  · rintro ⟨h2, h11, hlo, hhi⟩
    refine ⟨c.1.2, ⟨hlo, hhi⟩, Prod.ext (Prod.ext h11.symm rfl) h2.symm⟩

private lemma horizSeg_nat {y : ℤ} :
    ∀ (d : ℕ) (a : ℤ),
      OddEndpoints ((Finset.Ico a (a + d)).image fun i => ((i, y), false)) (a, y) (a + d, y)
  | 0, a => fun u => by simp [incBonds]
  | d + 1, a => by
    have ih := horizSeg_nat (y := y) d a
    have heq : (Finset.Ico a (a + ↑(d + 1))).image (fun i => ((i, y), false)) =
        ((Finset.Ico a (a + d)).image fun i => ((i, y), false)) ∆ {((a + d, y), false)} := by
      ext b
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hb : b = ((a + d, y), false)
      · subst hb
        constructor
        · intro _
          right
          refine ⟨rfl, ?_⟩
          rintro ⟨i, ⟨_, hi2⟩, he⟩
          have he1 := congrArg (fun p : Bond => p.1.1) he
          dsimp only at he1
          omega
        · intro _
          exact ⟨a + d, ⟨by omega, by omega⟩, rfl⟩
      · constructor
        · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
          have hne : i ≠ a + d := fun h => hb (h ▸ rfl)
          exact Or.inl ⟨⟨i, ⟨hi1, by omega⟩, rfl⟩, hb⟩
        · rintro (⟨⟨i, ⟨hi1, hi2⟩, rfl⟩, _⟩ | ⟨h1, _⟩)
          · exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
          · exact absurd h1 hb
    rw [heq]
    have hstep : (bondStart ((a + d, y), false) = (a + d, y) ∧
        bondEnd ((a + d, y), false) = (a + d + 1, y)) ∨
        (bondStart ((a + d, y), false) = (a + d + 1, y) ∧
        bondEnd ((a + d, y), false) = (a + d, y)) :=
      Or.inl ⟨rfl, rfl⟩
    simpa [Int.add_assoc] using oddEndpoints_symmDiff_singleton _ ih hstep

lemma horizSeg_oddEndpoints (y a b : ℤ) :
    OddEndpoints (horizSeg y a b) (a, y) (b, y) := by
  by_cases hab : a ≤ b
  · have hb : a + ((b - a).toNat : ℤ) = b := by omega
    have h := horizSeg_nat (y := y) (b - a).toNat a
    simp only [horizSeg, min_eq_left hab, max_eq_right hab]
    rwa [hb] at h
  · have ha : b + ((a - b).toNat : ℤ) = a := by omega
    have h := horizSeg_nat (y := y) (a - b).toNat b
    simp only [horizSeg, min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab)]
    rw [ha] at h
    exact oddEndpoints_symm h

private lemma vertSeg_nat {x : ℤ} :
    ∀ (d : ℕ) (a : ℤ),
      OddEndpoints ((Finset.Ico a (a + d)).image fun j => ((x, j), true)) (x, a) (x, a + d)
  | 0, a => fun u => by simp [incBonds]
  | d + 1, a => by
    have ih := vertSeg_nat (x := x) d a
    have heq : (Finset.Ico a (a + ↑(d + 1))).image (fun j => ((x, j), true)) =
        ((Finset.Ico a (a + d)).image fun j => ((x, j), true)) ∆ {((x, a + d), true)} := by
      ext b
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hb : b = ((x, a + d), true)
      · subst hb
        constructor
        · intro _
          right
          refine ⟨rfl, ?_⟩
          rintro ⟨j, ⟨_, hj2⟩, he⟩
          have he2 := congrArg (fun p : Bond => p.1.2) he
          dsimp only at he2
          omega
        · intro _
          exact ⟨a + d, ⟨by omega, by omega⟩, rfl⟩
      · constructor
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          have hne : j ≠ a + d := fun h => hb (h ▸ rfl)
          exact Or.inl ⟨⟨j, ⟨hj1, by omega⟩, rfl⟩, hb⟩
        · rintro (⟨⟨j, ⟨hj1, hj2⟩, rfl⟩, _⟩ | ⟨h1, _⟩)
          · exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
          · exact absurd h1 hb
    rw [heq]
    have hstep : (bondStart ((x, a + d), true) = (x, a + d) ∧
        bondEnd ((x, a + d), true) = (x, a + d + 1)) ∨
        (bondStart ((x, a + d), true) = (x, a + d + 1) ∧
        bondEnd ((x, a + d), true) = (x, a + d)) :=
      Or.inl ⟨rfl, rfl⟩
    simpa [Int.add_assoc] using oddEndpoints_symmDiff_singleton _ ih hstep

lemma vertSeg_oddEndpoints (x a b : ℤ) :
    OddEndpoints (vertSeg x a b) (x, a) (x, b) := by
  by_cases hab : a ≤ b
  · have hb : a + ((b - a).toNat : ℤ) = b := by omega
    have h := vertSeg_nat (x := x) (b - a).toNat a
    simp only [vertSeg, min_eq_left hab, max_eq_right hab]
    rwa [hb] at h
  · have ha : b + ((a - b).toNat : ℤ) = a := by omega
    have h := vertSeg_nat (x := x) (a - b).toNat b
    simp only [vertSeg, min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab)]
    rw [ha] at h
    exact oddEndpoints_symm h

def dummyPath (n : ℕ) (x_T x_B : ℤ) : Finset Bond :=
  let m : ℤ := (n : ℤ) - 1
  ({((x_T, m), true)} ∆ horizSeg m x_T 0) ∆
    (vertSeg 0 (-m) m ∆ (horizSeg (-m) 0 x_B ∆ {((x_B, -(n : ℤ)), true)}))

lemma dummyPath_oddEndpoints {n : ℕ} (_hn : 2 ≤ n) {x_T x_B : ℤ} :
    OddEndpoints (dummyPath n x_T x_B) (x_T, (n : ℤ)) (x_B, -(n : ℤ)) := by
  let m : ℤ := (n : ℤ) - 1
  have h1 : OddEndpoints ({((x_T, m), true)} : Finset Bond) (x_T, (n : ℤ)) (x_T, m) := by
    have h := oddEndpoints_symmDiff_singleton (∅ : Finset Bond) (a := (x_T, (n : ℤ)))
      (y := (x_T, (n : ℤ))) (z := (x_T, m)) (e := ((x_T, m), true))
      (fun u => by simp [incBonds])
      (Or.inr ⟨rfl, Prod.ext rfl (by simp only [bondEnd, ↓reduceIte]; omega)⟩)
    rwa [show (∅ : Finset Bond) ∆ {((x_T, m), true)} = {((x_T, m), true)} by
      ext c; simp [Finset.mem_symmDiff]] at h
  have h2 := horizSeg_oddEndpoints m x_T 0
  have h3 := oddEndpoints_symm (vertSeg_oddEndpoints 0 (-m) m)
  have h4 := horizSeg_oddEndpoints (-m) 0 x_B
  have h5 : OddEndpoints ({((x_B, -(n : ℤ)), true)} : Finset Bond)
      (x_B, -m) (x_B, -(n : ℤ)) := by
    have h := oddEndpoints_symmDiff_singleton (∅ : Finset Bond) (a := (x_B, -m))
      (y := (x_B, -m)) (z := (x_B, -(n : ℤ))) (e := ((x_B, -(n : ℤ)), true))
      (fun u => by simp [incBonds])
      (Or.inr ⟨rfl, Prod.ext rfl (by simp only [bondEnd, ↓reduceIte]; omega)⟩)
    rwa [show (∅ : Finset Bond) ∆ {((x_B, -(n : ℤ)), true)} = {((x_B, -(n : ℤ)), true)} by
      ext c; simp [Finset.mem_symmDiff]] at h
  dsimp only [dummyPath]
  exact oddEndpoints_trans (oddEndpoints_trans h1 h2)
    (oddEndpoints_trans h3 (oddEndpoints_trans h4 h5))

private lemma mem_dummyPath_cases {n : ℕ} {x_T x_B : ℤ} {c : Bond}
    (hc : c ∈ dummyPath n x_T x_B) :
    c = ((x_T, (n : ℤ) - 1), true) ∨
    c ∈ horizSeg ((n : ℤ) - 1) x_T 0 ∨
    c ∈ vertSeg 0 (-((n : ℤ) - 1)) ((n : ℤ) - 1) ∨
    c ∈ horizSeg (-((n : ℤ) - 1)) 0 x_B ∨
    c = ((x_B, -(n : ℤ)), true) := by
  dsimp only [dummyPath] at hc
  rcases Finset.mem_symmDiff.mp hc with ⟨hL, _⟩ | ⟨hR, _⟩
  · rcases Finset.mem_symmDiff.mp hL with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (Finset.mem_singleton.mp h1)
    · exact Or.inr (Or.inl h2)
  · rcases Finset.mem_symmDiff.mp hR with ⟨h3, _⟩ | ⟨h45, _⟩
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases Finset.mem_symmDiff.mp h45 with ⟨h4, _⟩ | ⟨h5, _⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h5))))

lemma dummyPath_sub_boxBonds {n : ℕ} (hn : 2 ≤ n) {x_T x_B : ℤ}
    (hxT : -((n : ℤ) - 1) ≤ x_T ∧ x_T ≤ (n : ℤ) - 1)
    (hxB : -((n : ℤ) - 1) ≤ x_B ∧ x_B ≤ (n : ℤ) - 1) :
    dummyPath n x_T x_B ⊆ boxBonds n := by
  intro c hc
  rw [mem_boxBonds, mem_boxVerts, mem_boxVerts]
  rcases mem_dummyPath_cases hc with rfl | hc2 | hc3 | hc4 | rfl
  · simp only [bondStart, bondEnd, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · rw [mem_horizSeg] at hc2
    rcases c with ⟨⟨i, j⟩, bv⟩
    dsimp only at hc2
    have hlo : min x_T 0 ≤ i := hc2.2.2.1
    have hhi : i < max x_T 0 := hc2.2.2.2
    rw [min_le_iff] at hlo
    rw [lt_max_iff] at hhi
    rw [hc2.1, hc2.2.1]
    simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · rw [mem_vertSeg] at hc3
    rcases c with ⟨⟨i, j⟩, bv⟩
    dsimp only at hc3
    have hlo : min (-((n : ℤ) - 1)) ((n : ℤ) - 1) ≤ j := hc3.2.2.1
    have hhi : j < max (-((n : ℤ) - 1)) ((n : ℤ) - 1) := hc3.2.2.2
    rw [min_le_iff] at hlo
    rw [lt_max_iff] at hhi
    rw [hc3.1, hc3.2.1]
    simp only [bondStart, bondEnd, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · rw [mem_horizSeg] at hc4
    rcases c with ⟨⟨i, j⟩, bv⟩
    dsimp only at hc4
    have hlo : min 0 x_B ≤ i := hc4.2.2.1
    have hhi : i < max 0 x_B := hc4.2.2.2
    rw [min_le_iff] at hlo
    rw [lt_max_iff] at hhi
    rw [hc4.1, hc4.2.1]
    simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · simp only [bondStart, bondEnd, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

lemma origin_vert_mem_dummyPath {n : ℕ} (hn : 2 ≤ n) (x_T x_B : ℤ) :
    ((0, 0), true) ∈ dummyPath n x_T x_B := by
  dsimp only [dummyPath]
  have hnot1 : ((0, 0), true) ∉ ({((x_T, (n : ℤ) - 1), true)} : Finset Bond) ∆
      horizSeg ((n : ℤ) - 1) x_T 0 := by
    intro hm
    rcases Finset.mem_symmDiff.mp hm with ⟨h1, _⟩ | ⟨h2, _⟩
    · have := Finset.mem_singleton.mp h1
      have h2 := congrArg (fun p : Bond => p.1.2) this
      dsimp only at h2
      omega
    · rw [mem_horizSeg] at h2
      exact Bool.false_ne_true.symm h2.1
  have hnot2 : ((0, 0), true) ∉
      horizSeg (-((n : ℤ) - 1)) 0 x_B ∆ {((x_B, -(n : ℤ)), true)} := by
    intro hm
    rcases Finset.mem_symmDiff.mp hm with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [mem_horizSeg] at h1
      exact Bool.false_ne_true.symm h1.1
    · have := Finset.mem_singleton.mp h2
      have h2 := congrArg (fun p : Bond => p.1.2) this
      dsimp only at h2
      omega
  have hin : ((0, 0), true) ∈ vertSeg 0 (-((n : ℤ) - 1)) ((n : ℤ) - 1) := by
    rw [mem_vertSeg]
    have hlo : min (-((n : ℤ) - 1)) ((n : ℤ) - 1) ≤ (0 : ℤ) :=
      min_le_of_left_le (by omega)
    have hhi : (0 : ℤ) < max (-((n : ℤ) - 1)) ((n : ℤ) - 1) :=
      lt_max_of_lt_right (by omega)
    exact ⟨rfl, rfl, hlo, hhi⟩
  rw [Finset.mem_symmDiff]
  right
  exact ⟨Finset.mem_symmDiff.mpr (Or.inl ⟨hin, hnot2⟩), hnot1⟩

lemma dummyPath_avoids_lr_step {n : ℕ} (hn : 2 ≤ n) {x_T x_B : ℤ}
    (hxT : -((n : ℤ) - 1) ≤ x_T ∧ x_T ≤ (n : ℤ) - 1)
    (hxB : -((n : ℤ) - 1) ≤ x_B ∧ x_B ≤ (n : ℤ) - 1) :
    (∀ j : ℤ, ((-(n : ℤ), j), false) ∉ dummyPath n x_T x_B) ∧
    (∀ j : ℤ, (((n : ℤ) - 1, j), false) ∉ dummyPath n x_T x_B) ∧
    (∀ i : ℤ, i ≠ 0 → ((i, 0), true) ∉ dummyPath n x_T x_B) ∧
    (∀ j : ℤ, ((-(n : ℤ), j), true) ∉ dummyPath n x_T x_B) ∧
    (∀ j : ℤ, (((n : ℤ), j), true) ∉ dummyPath n x_T x_B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hc
    rcases mem_dummyPath_cases hc with h | h | h | h | h
    · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
    · rw [mem_horizSeg] at h; dsimp only at h
      have hlo := min_le_iff.mp h.2.2.1; omega
    · rw [mem_vertSeg] at h; exact absurd h.1 Bool.false_ne_true
    · rw [mem_horizSeg] at h; dsimp only at h
      have hlo := min_le_iff.mp h.2.2.1; omega
    · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
  · intro j hc
    rcases mem_dummyPath_cases hc with h | h | h | h | h
    · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
    · rw [mem_horizSeg] at h; dsimp only at h
      have hhi := lt_max_iff.mp h.2.2.2; omega
    · rw [mem_vertSeg] at h; exact absurd h.1 Bool.false_ne_true
    · rw [mem_horizSeg] at h; dsimp only at h
      have hhi := lt_max_iff.mp h.2.2.2; omega
    · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
  · intro i hne hc
    rcases mem_dummyPath_cases hc with h | h | h | h | h
    · have := congrArg (fun p : Bond => p.1.2) h; dsimp only at this; omega
    · rw [mem_horizSeg] at h; exact absurd h.1 Bool.false_ne_true.symm
    · rw [mem_vertSeg] at h; dsimp only at h; exact hne h.2.1
    · rw [mem_horizSeg] at h; exact absurd h.1 Bool.false_ne_true.symm
    · have := congrArg (fun p : Bond => p.1.2) h; dsimp only at this; omega
  · intro j hc
    rcases mem_dummyPath_cases hc with h | h | h | h | h
    · have := congrArg (fun p : Bond => p.1.1) h; dsimp only at this; omega
    · rw [mem_horizSeg] at h; exact absurd h.1 Bool.false_ne_true.symm
    · rw [mem_vertSeg] at h; dsimp only at h; omega
    · rw [mem_horizSeg] at h; exact absurd h.1 Bool.false_ne_true.symm
    · have := congrArg (fun p : Bond => p.1.1) h; dsimp only at this; omega
  · intro j hc
    rcases mem_dummyPath_cases hc with h | h | h | h | h
    · have := congrArg (fun p : Bond => p.1.1) h; dsimp only at this; omega
    · rw [mem_horizSeg] at h; exact absurd h.1 Bool.false_ne_true.symm
    · rw [mem_vertSeg] at h; dsimp only at h; omega
    · rw [mem_horizSeg] at h; exact absurd h.1 Bool.false_ne_true.symm
    · have := congrArg (fun p : Bond => p.1.1) h; dsimp only at this; omega

end DummyConstruction

section RotSymmetryAndFKG

def rot90PtEquiv : Coord ≃ Coord where
  toFun := rot90Pt
  invFun u := (u.2, -u.1)
  left_inv u := by dsimp only [rot90Pt]; ext <;> omega
  right_inv u := by dsimp only [rot90Pt]; ext <;> omega

lemma rot90Pt_mem_boxVerts {m : ℕ} {u : Coord} :
    rot90Pt u ∈ boxVerts m ↔ u ∈ boxVerts m := by
  simp only [rot90Pt, mem_boxVerts]
  omega

lemma rot90Bond_endpoints (b : Bond) :
    (bondStart (rot90Bond b) = rot90Pt (bondStart b) ∧
      bondEnd (rot90Bond b) = rot90Pt (bondEnd b)) ∨
    (bondStart (rot90Bond b) = rot90Pt (bondEnd b) ∧
      bondEnd (rot90Bond b) = rot90Pt (bondStart b)) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv
  · left
    simp only [rot90Bond, rot90Pt, bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  · right
    simp only [rot90Bond, rot90Pt, bondStart, bondEnd, ↓reduceIte, Bool.false_eq_true]
    exact ⟨Prod.ext (by omega) rfl, Prod.ext (by omega) rfl⟩

lemma rot90Bond_pow4 (b : Bond) :
    rot90Bond (rot90Bond (rot90Bond (rot90Bond b))) = b := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv <;> simp [rot90Bond]

lemma measurable_rotCfg : Measurable rotCfg :=
  measurable_mapCfg rot90SiteEquiv swap12

lemma map_rotCfg_eq_self {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) :
    μ.map rotCfg = μ :=
  map_config_eq_self hμ rot90SiteEquiv swap12 swap12_zero

def dualRotPt (u : Coord) : Coord := (-u.2 - 1, u.1)

def dualRotPtEquiv : Coord ≃ Coord where
  toFun := dualRotPt
  invFun u := (u.2, -u.1 - 1)
  left_inv u := by dsimp only [dualRotPt]; ext <;> omega
  right_inv u := by dsimp only [dualRotPt]; ext <;> omega

lemma dualRotPt_mem_dualBox {m : ℕ} {u : Coord} :
    dualRotPt u ∈ dualBox m ↔ u ∈ dualBox m := by
  simp only [dualRotPt, mem_dualBox]
  omega

def dualRotBond (b : Bond) : Bond :=
  transBond (-1) 0 (rot90Bond b)

lemma dualRotBond_endpoints (b : Bond) :
    (bondStart (dualRotBond b) = dualRotPt (bondStart b) ∧
      bondEnd (dualRotBond b) = dualRotPt (bondEnd b)) ∨
    (bondStart (dualRotBond b) = dualRotPt (bondEnd b) ∧
      bondEnd (dualRotBond b) = dualRotPt (bondStart b)) := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv
  · left
    simp only [dualRotBond, transBond, rot90Bond, dualRotPt, bondStart, bondEnd,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
  · right
    simp only [dualRotBond, transBond, rot90Bond, dualRotPt, bondStart, bondEnd,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

lemma dualRotBond_pow4 (b : Bond) :
    dualRotBond (dualRotBond (dualRotBond (dualRotBond b))) = b := by
  rcases b with ⟨⟨i, j⟩, bv⟩
  cases bv <;>
    simp only [dualRotBond, transBond, rot90Bond, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq] <;>
    exact ⟨⟨by omega, by omega⟩, trivial⟩

def dualRotCfg (ω : Config) : Config :=
  rotCfg (transCfg (-1) 0 ω)

lemma isOpenPrimal_dualRotCfg (ω : Config) (b : Bond) :
    isOpenPrimal (dualRotCfg ω) b ↔ isOpenPrimal ω (dualRotBond b) := by
  rw [dualRotCfg, isOpenPrimal_rotCfg, isOpenPrimal_transCfg]
  rfl

lemma measurable_dualRotCfg : Measurable dualRotCfg :=
  measurable_rotCfg.comp (measurable_mapCfg _ _)

lemma map_dualRotCfg_eq_self {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) :
    μ.map dualRotCfg = μ := by
  have hm_t : Measurable (transCfg (-1) 0) := measurable_mapCfg _ _
  have hm_r : Measurable rotCfg := measurable_rotCfg
  change Measure.map (rotCfg ∘ transCfg (-1) 0) μ = μ
  have ht : Measure.map (transCfg (-1) 0) μ = μ :=
    map_config_eq_self hμ (transSiteEquiv (-1) 0) (Equiv.refl _) rfl
  rw [← Measure.map_map hm_r hm_t, ht, map_rotCfg_eq_self hμ]

def outVert (B : Finset Coord) (b : Bond) : Coord :=
  if bondStart b ∈ B then bondEnd b else bondStart b

lemma outVert_symm {B : Finset Coord} {σPt : Coord ≃ Coord} {σBond : Bond → Bond}
    (hB : ∀ u, σPt u ∈ B ↔ u ∈ B)
    (hend : ∀ b, (bondStart (σBond b) = σPt (bondStart b) ∧
        bondEnd (σBond b) = σPt (bondEnd b)) ∨
      (bondStart (σBond b) = σPt (bondEnd b) ∧
        bondEnd (σBond b) = σPt (bondStart b)))
    {e : Bond}
    (hcross : (bondStart e ∈ B ∧ bondEnd e ∉ B) ∨ (bondEnd e ∈ B ∧ bondStart e ∉ B)) :
    outVert B (σBond e) = σPt (outVert B e) := by
  rcases hcross with ⟨hs, he⟩ | ⟨he, hs⟩ <;> rcases hend e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsin : bondStart (σBond e) ∈ B := h1 ▸ (hB _).mpr hs
    simp only [outVert, hs, hsin, ↓reduceIte, h2]
  · have hsout : bondStart (σBond e) ∉ B := h1 ▸ mt (hB _).mp he
    simp only [outVert, hs, hsout, ↓reduceIte]
    exact h1
  · have hsout : bondStart (σBond e) ∉ B := h1 ▸ mt (hB _).mp hs
    simp only [outVert, hs, hsout, ↓reduceIte]
    exact h1
  · have hsin : bondStart (σBond e) ∈ B := h1 ▸ (hB _).mpr he
    simp only [outVert, hs, hsin, ↓reduceIte, h2]

private lemma reachOn_symm_aux (σPt : Coord ≃ Coord) (σBond : Bond → Bond)
    (hend : ∀ b, (bondStart (σBond b) = σPt (bondStart b) ∧
        bondEnd (σBond b) = σPt (bondEnd b)) ∨
      (bondStart (σBond b) = σPt (bondEnd b) ∧
        bondEnd (σBond b) = σPt (bondStart b)))
    {g₁ g₂ : Bond → Bool} (hg : ∀ b, g₁ b = g₂ (σBond b))
    {allowed : Coord → Prop} (ha : ∀ z, allowed (σPt z) ↔ allowed z)
    {u w : Coord} (h : ReachOn g₁ allowed u w) :
    ReachOn g₂ allowed (σPt u) (σPt w) := by
  induction h with
  | refl => exact ReachOn.refl
  | step _ hadj ih =>
    rcases hadj with ⟨h1, h2, b, hb, hs⟩
    have hb2 : g₂ (σBond b) = true := (hg b).symm ▸ hb
    refine ReachOn.step ih ⟨(ha _).mpr h1, (ha _).mpr h2, σBond b, hb2, ?_⟩
    rcases hend b with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · left; exact ⟨e1.trans (congrArg σPt s1), e2.trans (congrArg σPt s2)⟩
    · right; exact ⟨e1.trans (congrArg σPt s1), e2.trans (congrArg σPt s2)⟩
    · right; exact ⟨e1.trans (congrArg σPt s2), e2.trans (congrArg σPt s1)⟩
    · left; exact ⟨e1.trans (congrArg σPt s2), e2.trans (congrArg σPt s1)⟩

private lemma reachOn_symm_inv (σPt : Coord ≃ Coord) (σBond σBondInv : Bond → Bond)
    (hinv : ∀ b, σBond (σBondInv b) = b)
    (hend : ∀ b, (bondStart (σBond b) = σPt (bondStart b) ∧
        bondEnd (σBond b) = σPt (bondEnd b)) ∨
      (bondStart (σBond b) = σPt (bondEnd b) ∧
        bondEnd (σBond b) = σPt (bondStart b)))
    {g₁ g₂ : Bond → Bool} (hg : ∀ b, g₁ b = g₂ (σBond b))
    {allowed : Coord → Prop} (ha : ∀ z, allowed (σPt z) ↔ allowed z)
    {u w : Coord} (h : ReachOn g₂ allowed (σPt u) (σPt w)) :
    ReachOn g₁ allowed u w := by
  have hpt : ∀ a b c : Coord, a = σPt b → a = c → b = σPt.symm c := fun _ _ c h1 h2 =>
    σPt.injective (by rw [← h1, h2, σPt.apply_symm_apply])
  have h1 : ∀ p q, ReachOn g₂ allowed p q →
      ReachOn g₁ allowed (σPt.symm p) (σPt.symm q) := by
    intro p q hpq
    induction hpq with
    | refl => exact ReachOn.refl
    | step _ hadj ih =>
      rcases hadj with ⟨h1p, h2q, b, hb, hs⟩
      have hb1 : g₁ (σBondInv b) = true := by rw [hg, hinv b]; exact hb
      have he_inv := hend (σBondInv b)
      rw [hinv b] at he_inv
      refine ReachOn.step ih ⟨(ha _).mp (by simpa using h1p),
        (ha _).mp (by simpa using h2q), σBondInv b, hb1, ?_⟩
      rcases he_inv with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · left; exact ⟨hpt _ _ _ e1 s1, hpt _ _ _ e2 s2⟩
      · right; exact ⟨hpt _ _ _ e1 s1, hpt _ _ _ e2 s2⟩
      · right; exact ⟨hpt _ _ _ e2 s2, hpt _ _ _ e1 s1⟩
      · left; exact ⟨hpt _ _ _ e2 s2, hpt _ _ _ e1 s1⟩
  have hr := h1 _ _ h
  simpa only [Equiv.symm_apply_apply] using hr

lemma infOn_symm (σPt : Coord ≃ Coord) (σBond σBondInv : Bond → Bond)
    (hinv : ∀ b, σBond (σBondInv b) = b)
    (hend : ∀ b, (bondStart (σBond b) = σPt (bondStart b) ∧
        bondEnd (σBond b) = σPt (bondEnd b)) ∨
      (bondStart (σBond b) = σPt (bondEnd b) ∧
        bondEnd (σBond b) = σPt (bondStart b)))
    {g₁ g₂ : Bond → Bool} (hg : ∀ b, g₁ b = g₂ (σBond b))
    {allowed : Coord → Prop} (ha : ∀ z, allowed (σPt z) ↔ allowed z)
    (u : Coord) :
    InfOn g₁ allowed u ↔ InfOn g₂ allowed (σPt u) := by
  have himg : σPt '' {w | ReachOn g₁ allowed u w} = {w | ReachOn g₂ allowed (σPt u) w} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact reachOn_symm_aux σPt σBond hend hg ha hv
    · intro hw
      refine ⟨σPt.symm w, ?_, σPt.apply_symm_apply w⟩
      exact reachOn_symm_inv σPt σBond σBondInv hinv hend hg ha
        (by simpa [Equiv.apply_symm_apply] using hw)
  simp only [InfOn, ← himg]
  exact (Set.infinite_image_iff (σPt.injective.injOn)).symm

def HitOnBox (B : Finset Coord) (g : Bond → Bool) (S : Finset Bond) : Prop :=
  ∃ e ∈ S, g e = true ∧ InfOn g (fun z => z ∉ B) (outVert B e)

def HitOnBoxR (B : Finset Coord) (M₀ : ℕ) (g : Bond → Bool) (R : ℕ)
    (S : Finset Bond) : Prop :=
  ∃ e ∈ S, g e = true ∧
    ∃ w ∈ bdryVerts (R + M₀), ReachInBox g (fun z => z ∉ B) (R + M₀) (outVert B e) w

lemma hitOnBox_symm (B : Finset Coord) (σPt : Coord ≃ Coord)
    (σBond σBondInv : Bond → Bond)
    (hinv : ∀ b, σBond (σBondInv b) = b)
    (hB : ∀ u, σPt u ∈ B ↔ u ∈ B)
    (hend : ∀ b, (bondStart (σBond b) = σPt (bondStart b) ∧
        bondEnd (σBond b) = σPt (bondEnd b)) ∨
      (bondStart (σBond b) = σPt (bondEnd b) ∧
        bondEnd (σBond b) = σPt (bondStart b)))
    {g₁ g₂ : Bond → Bool} (hg : ∀ b, g₁ b = g₂ (σBond b))
    {S : Finset Bond}
    (hcross : ∀ e ∈ S,
      (bondStart e ∈ B ∧ bondEnd e ∉ B) ∨ (bondEnd e ∈ B ∧ bondStart e ∉ B)) :
    HitOnBox B g₁ S ↔ HitOnBox B g₂ (S.image σBond) := by
  have ha' : ∀ z, (fun x => x ∉ B) (σPt z) ↔ (fun x => x ∉ B) z := fun z =>
    not_congr (hB z)
  constructor
  · rintro ⟨e, heS, heg, hinf⟩
    refine ⟨σBond e, Finset.mem_image_of_mem σBond heS, ?_, ?_⟩
    · rw [← hg e]; exact heg
    · rw [outVert_symm hB hend (hcross e heS)]
      exact (infOn_symm σPt σBond σBondInv hinv hend hg ha' (outVert B e)).mp hinf
  · rintro ⟨e', he', he'g, hinf⟩
    rcases Finset.mem_image.mp he' with ⟨e, heS, rfl⟩
    refine ⟨e, heS, ?_, ?_⟩
    · rw [hg e]; exact he'g
    · rw [outVert_symm hB hend (hcross e heS)] at hinf
      exact (infOn_symm σPt σBond σBondInv hinv hend hg ha' (outVert B e)).mpr hinf

lemma hitOnBoxR_depends {B : Finset Coord} {M₀ R : ℕ} {S : Finset Bond}
    (hS : S ⊆ boxBonds M₀) {g₁ g₂ : Bond → Bool}
    (hg : ∀ b ∈ boxBonds (R + M₀), g₁ b = g₂ b) :
    HitOnBoxR B M₀ g₁ R S ↔ HitOnBoxR B M₀ g₂ R S := by
  suffices aux : ∀ a₁ a₂ : Bond → Bool, (∀ b ∈ boxBonds (R + M₀), a₁ b = a₂ b) →
      HitOnBoxR B M₀ a₁ R S → HitOnBoxR B M₀ a₂ R S by
    exact ⟨aux g₁ g₂ hg, aux g₂ g₁ fun b hb => (hg b hb).symm⟩
  rintro a₁ a₂ ha ⟨e, heS, he1, w, hw, hr⟩
  have he_in : e ∈ boxBonds (R + M₀) := boxBonds_mono (Nat.le_add_left M₀ R) (hS heS)
  refine ⟨e, heS, (ha e he_in) ▸ he1, w, hw, ?_⟩
  exact (reachInBox_depends_boxBonds ha).mp hr

lemma hitOnBoxR_mono_cfg {B : Finset Coord} {M₀ R : ℕ} {S : Finset Bond}
    {b : Bond} {g : Bond → Bool} :
    HitOnBoxR B M₀ (Function.update g b false) R S →
      HitOnBoxR B M₀ (Function.update g b true) R S := by
  rintro ⟨e, heS, he_g, w, hw, hr⟩
  have hle : ∀ c : Bond, Function.update g b false c = true →
      Function.update g b true c = true := by
    intro c hc
    by_cases hcb : c = b
    · subst hcb; simp
    · simp only [Function.update, hcb] at hc ⊢; exact hc
  exact ⟨e, heS, hle e he_g, w, hw, hr.mono_cfg hle⟩

lemma reachInBox_bdry_anti {B : Finset Coord} {M₀ : ℕ} {g : Bond → Bool} {u : Coord}
    (hu : u ∈ boxVerts M₀) {R R' : ℕ} (hle : R ≤ R') :
    (∃ w ∈ bdryVerts (R' + M₀), ReachInBox g (fun z => z ∉ B) (R' + M₀) u w) →
      ∃ w ∈ bdryVerts (R + M₀), ReachInBox g (fun z => z ∉ B) (R + M₀) u w := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact id
  · rintro ⟨w, hw, hr⟩
    have hu_R : u ∈ boxVerts (R + M₀) := boxVerts_mono (Nat.le_add_left M₀ R) hu
    have hw_not : w ∉ boxVerts (R + M₀) := by
      rw [mem_bdryVerts] at hw
      rw [mem_boxVerts]
      rcases hw.2 with h | h | h | h <;> omega
    rcases reachOn_exit_bdry hr.to_reachOn hu_R with hin | ⟨w₀, hw₀, hr₀⟩
    · exact absurd (hin.allowed_endpoints (fun he => hw_not (he ▸ hu_R))).2.2 hw_not
    · exact ⟨w₀, hw₀, hr₀⟩

lemma hitOnBoxR_anti {B : Finset Coord} {M₀ : ℕ} {S : Finset Bond}
    (hS : S ⊆ boxBonds M₀) {g : Bond → Bool} {R R' : ℕ} (hle : R ≤ R') :
    HitOnBoxR B M₀ g R' S → HitOnBoxR B M₀ g R S := by
  rintro ⟨e, heS, he_g, w, hw, hr⟩
  have hu_in : outVert B e ∈ boxVerts M₀ := by
    have he_box := mem_boxBonds.mp (hS heS)
    dsimp only [outVert]
    split_ifs <;> [exact he_box.2; exact he_box.1]
  obtain ⟨w₀, hw₀, hr₀⟩ := reachInBox_bdry_anti hu_in hle ⟨w, hw, hr⟩
  exact ⟨e, heS, he_g, w₀, hw₀, hr₀⟩

lemma hitOnBox_iff_forall_hitOnBoxR {B : Finset Coord} {M₀ : ℕ} {S : Finset Bond}
    (hS : S ⊆ boxBonds M₀) {g : Bond → Bool} :
    HitOnBox B g S ↔ ∀ R : ℕ, HitOnBoxR B M₀ g R S := by
  constructor
  · rintro ⟨e, heS, he_g, hinf⟩ R
    have hu_in : outVert B e ∈ boxVerts M₀ := by
      have he_box := mem_boxBonds.mp (hS heS)
      dsimp only [outVert]
      split_ifs <;> [exact he_box.2; exact he_box.1]
    have hu_R : outVert B e ∈ boxVerts (R + M₀) :=
      boxVerts_mono (Nat.le_add_left M₀ R) hu_in
    obtain ⟨w, hw, hr⟩ := (infOn_iff_forall_hitsBdry g (fun z => z ∉ B) (outVert B e)).mp
      hinf (R + M₀) hu_R
    exact ⟨e, heS, he_g, w, hw, hr⟩
  · intro hR
    by_contra hnone
    have hbad : ∀ e ∈ S, g e = true →
        ∃ k : ℕ, ∀ w ∈ bdryVerts (k + M₀),
          ¬ ReachInBox g (fun z => z ∉ B) (k + M₀) (outVert B e) w := by
      intro e heS he_g
      have hn : ¬ InfOn g (fun z => z ∉ B) (outVert B e) := fun hi =>
        hnone ⟨e, heS, he_g, hi⟩
      rw [infOn_iff_forall_hitsBdry] at hn
      push Not at hn
      obtain ⟨k₀, hu_k₀, hk₀⟩ := hn
      by_cases hM : M₀ ≤ k₀
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hM
        exact ⟨d, hk₀⟩
      · have he_box := mem_boxBonds.mp (hS heS)
        have hu_M : outVert B e ∈ boxVerts M₀ := by
          dsimp only [outVert]
          split_ifs <;> [exact he_box.2; exact he_box.1]
        have hbad0 : ∀ w ∈ bdryVerts M₀,
            ¬ ReachInBox g (fun z => z ∉ B) M₀ (outVert B e) w := by
          intro w hw hr
          have hw_not : w ∉ boxVerts k₀ := by
            rw [mem_bdryVerts] at hw
            rw [mem_boxVerts]
            rcases hw.2 with h | h | h | h <;> omega
          rcases reachOn_exit_bdry hr.to_reachOn hu_k₀ with hin | ⟨w', hw', hr'⟩
          · exact absurd (hin.allowed_endpoints (fun he => hw_not (he ▸ hu_k₀))).2.2 hw_not
          · exact hk₀ w' hw' hr'
        exact ⟨0, by simpa using hbad0⟩
    classical
    let R_map : Bond → ℕ := fun e =>
      if h : e ∈ S ∧ g e = true then Classical.choose (hbad e h.1 h.2) else 0
    let R := S.sup R_map
    obtain ⟨e, heS, he_g, w, hw, hr⟩ := hR R
    have hle : R_map e ≤ R := Finset.le_sup (f := R_map) heS
    have hr_map_eq : R_map e = Classical.choose (hbad e heS he_g) := by
      simp [R_map, heS, he_g]
    have hu_in : outVert B e ∈ boxVerts M₀ := by
      have he_box := mem_boxBonds.mp (hS heS)
      dsimp only [outVert]
      split_ifs <;> [exact he_box.2; exact he_box.1]
    obtain ⟨w₀, hw₀, hr₀⟩ := reachInBox_bdry_anti hu_in (hr_map_eq ▸ hle) ⟨w, hw, hr⟩
    exact Classical.choose_spec (hbad e heS he_g) w₀ hw₀ hr₀

lemma measurableSet_hitOnBox {B : Finset Coord} {M₀ : ℕ} {S : Finset Bond}
    (hS : S ⊆ boxBonds M₀) :
    MeasurableSet {ω : Config | HitOnBox B (bondCfg ω) S} := by
  have heq : {ω : Config | HitOnBox B (bondCfg ω) S} =
      ⋂ R : ℕ, {ω : Config | HitOnBoxR B M₀ (bondCfg ω) R S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, hitOnBox_iff_forall_hitOnBoxR hS]
  rw [heq]
  exact MeasurableSet.iInter fun R =>
    measurableSet_bondFinset_dep (boxBonds (R + M₀)) (fun _ _ hg => hitOnBoxR_depends hS hg)

lemma four_events_fkg_ge {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (M₀ : ℕ) (H : Fin 4 → (Bond → Bool) → Prop) (HR : Fin 4 → ℕ → (Bond → Bool) → Prop)
    (hdep : ∀ k R g₁ g₂, (∀ b ∈ boxBonds (R + M₀), g₁ b = g₂ b) → (HR k R g₁ ↔ HR k R g₂))
    (hmono : ∀ k R b g, HR k R (Function.update g b false) → HR k R (Function.update g b true))
    (hanti : ∀ k R R' g, R ≤ R' → HR k R' g → HR k R g)
    (hiff : ∀ k g, H k g ↔ ∀ R : ℕ, HR k R g)
    (heq : ∀ k : Fin 4, μ {ω | H k (bondCfg ω)} = μ {ω | H 0 (bondCfg ω)})
    (hclose : μ {ω | ∀ k : Fin 4, ¬ H k (bondCfg ω)} < ENNReal.ofReal (1 / 4096)) :
    ∀ k : Fin 4, μ {ω | ¬ H k (bondCfg ω)} ≤ ENNReal.ofReal (1 / 8) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hm_R : ∀ k R, MeasurableSet {ω | HR k R (bondCfg ω)} := fun k R =>
    measurableSet_bondFinset_dep (boxBonds (R + M₀)) (hdep k R)
  have hm_H : ∀ k, MeasurableSet {ω | H k (bondCfg ω)} := fun k => by
    have hs : {ω : Config | H k (bondCfg ω)} = ⋂ R : ℕ, {ω | HR k R (bondCfg ω)} := by
      ext ω; simp [hiff]
    rw [hs]
    exact MeasurableSet.iInter (hm_R k)
  have hcomp_eq : ∀ k : Fin 4, μ {ω | ¬ H k (bondCfg ω)} = μ {ω | ¬ H 0 (bondCfg ω)} :=
    fun k => by
      have hs : ∀ i : Fin 4, {ω : Config | ¬ H i (bondCfg ω)} =
          {ω : Config | H i (bondCfg ω)}ᶜ := fun i => rfl
      rw [hs k, hs 0, measure_compl (hm_H k) (measure_ne_top μ _),
        measure_compl (hm_H 0) (measure_ne_top μ _), heq k]
  intro k
  by_contra hgt
  rw [not_le, hcomp_eq k] at hgt
  have hsup : ∀ i : Fin 4,
      μ {ω | ¬ H i (bondCfg ω)} = ⨆ R : ℕ, μ {ω | ¬ HR i R (bondCfg ω)} := fun i => by
    have hs : {ω : Config | ¬ H i (bondCfg ω)} = ⋃ R : ℕ, {ω | ¬ HR i R (bondCfg ω)} := by
      ext ω; simp [hiff]
    have hmon : Monotone fun R => {ω : Config | ¬ HR i R (bondCfg ω)} :=
      fun R₁ R₂ hle ω h1 h2 => h1 (hanti i R₁ R₂ _ hle h2)
    rw [hs]
    exact hmon.measure_iUnion
  have hex : ∀ i : Fin 4, ∃ R : ℕ, ENNReal.ofReal (1 / 8) < μ {ω | ¬ HR i R (bondCfg ω)} :=
    fun i => by
      have hi : ENNReal.ofReal (1 / 8) < ⨆ R : ℕ, μ {ω | ¬ HR i R (bondCfg ω)} := by
        rw [← hsup i, hcomp_eq i]; exact hgt
      exact lt_iSup_iff.mp hi
  obtain ⟨R₀, hR₀⟩ := hex 0
  obtain ⟨R₁, hR₁⟩ := hex 1
  obtain ⟨R₂, hR₂⟩ := hex 2
  obtain ⟨R₃, hR₃⟩ := hex 3
  let R := max R₀ (max R₁ (max R₂ R₃))
  have hle_R : ∀ i : Fin 4, ENNReal.ofReal (1 / 8) ≤ μ {ω | ¬ HR i R (bondCfg ω)} := by
    have hmono_m : ∀ i R₁ R₂, R₁ ≤ R₂ →
        μ {ω | ¬ HR i R₁ (bondCfg ω)} ≤ μ {ω | ¬ HR i R₂ (bondCfg ω)} := fun i a b hab =>
      measure_mono fun ω h1 h2 => h1 (hanti i a b _ hab h2)
    intro i
    fin_cases i
    · exact hR₀.le.trans (hmono_m 0 R₀ R (le_max_left _ _))
    · exact hR₁.le.trans (hmono_m 1 R₁ R (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact hR₂.le.trans (hmono_m 2 R₂ R
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact hR₃.le.trans (hmono_m 3 R₃ R
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  classical
  let P₀ : (Bond → Bool) → Prop := fun g => ¬ HR 0 R g
  let P₁ : (Bond → Bool) → Prop := fun g => ¬ HR 1 R g
  let P₂ : (Bond → Bool) → Prop := fun g => ¬ HR 2 R g
  let P₃ : (Bond → Bool) → Prop := fun g => ¬ HR 3 R g
  have hdec : ∀ i : Fin 4, ∀ b ∈ boxBonds (R + M₀), ∀ g,
      ¬ HR i R (Function.update g b true) → ¬ HR i R (Function.update g b false) :=
    fun i _ _ g ht hf => ht (hmono i R _ g hf)
  have hf1 := fkg_bond_decr hμ (boxBonds (R + M₀)) P₀ P₁
    (fun g₁ g₂ hg => not_congr (hdep 0 R g₁ g₂ hg))
    (fun g₁ g₂ hg => not_congr (hdep 1 R g₁ g₂ hg))
    (hdec 0) (hdec 1)
  have hf2 := fkg_bond_decr hμ (boxBonds (R + M₀)) (fun g => P₀ g ∧ P₁ g) P₂
    (fun g₁ g₂ hg => and_congr (not_congr (hdep 0 R g₁ g₂ hg)) (not_congr (hdep 1 R g₁ g₂ hg)))
    (fun g₁ g₂ hg => not_congr (hdep 2 R g₁ g₂ hg))
    (fun b hb g h => ⟨hdec 0 b hb g h.1, hdec 1 b hb g h.2⟩) (hdec 2)
  have hf3 := fkg_bond_decr hμ (boxBonds (R + M₀)) (fun g => (P₀ g ∧ P₁ g) ∧ P₂ g) P₃
    (fun g₁ g₂ hg => and_congr
      (and_congr (not_congr (hdep 0 R g₁ g₂ hg)) (not_congr (hdep 1 R g₁ g₂ hg)))
      (not_congr (hdep 2 R g₁ g₂ hg)))
    (fun g₁ g₂ hg => not_congr (hdep 3 R g₁ g₂ hg))
    (fun b hb g h => ⟨⟨hdec 0 b hb g h.1.1, hdec 1 b hb g h.1.2⟩, hdec 2 b hb g h.2⟩) (hdec 3)
  have hsub_all : {ω | ((P₀ (bondCfg ω) ∧ P₁ (bondCfg ω)) ∧ P₂ (bondCfg ω)) ∧ P₃ (bondCfg ω)} ⊆
      {ω | ∀ i : Fin 4, ¬ H i (bondCfg ω)} := by
    intro ω h i
    have hi : ¬ HR i R (bondCfg ω) := by
      fin_cases i
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    intro hH
    exact hi ((hiff i (bondCfg ω)).mp hH R)
  have hpow : ENNReal.ofReal (1 / 4096) =
      ENNReal.ofReal (1 / 8) * ENNReal.ofReal (1 / 8) *
        ENNReal.ofReal (1 / 8) * ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hchain : ENNReal.ofReal (1 / 4096) ≤ μ {ω | ∀ i : Fin 4, ¬ H i (bondCfg ω)} := calc
    ENNReal.ofReal (1 / 4096)
        = ENNReal.ofReal (1 / 8) * ENNReal.ofReal (1 / 8) *
            ENNReal.ofReal (1 / 8) * ENNReal.ofReal (1 / 8) := hpow
    _ ≤ μ {ω | P₀ (bondCfg ω)} * μ {ω | P₁ (bondCfg ω)} *
          μ {ω | P₂ (bondCfg ω)} * μ {ω | P₃ (bondCfg ω)} :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (hle_R 0) (hle_R 1)) (hle_R 2)) (hle_R 3)
    _ ≤ μ {ω | P₀ (bondCfg ω) ∧ P₁ (bondCfg ω)} *
          μ {ω | P₂ (bondCfg ω)} * μ {ω | P₃ (bondCfg ω)} :=
        mul_le_mul' (mul_le_mul' hf1 le_rfl) le_rfl
    _ ≤ μ {ω | (P₀ (bondCfg ω) ∧ P₁ (bondCfg ω)) ∧ P₂ (bondCfg ω)} *
          μ {ω | P₃ (bondCfg ω)} :=
        mul_le_mul' hf2 le_rfl
    _ ≤ μ {ω | ((P₀ (bondCfg ω) ∧ P₁ (bondCfg ω)) ∧ P₂ (bondCfg ω)) ∧ P₃ (bondCfg ω)} := hf3
    _ ≤ μ {ω | ∀ i : Fin 4, ¬ H i (bondCfg ω)} := measure_mono hsub_all
  exact not_lt_of_ge hchain hclose

def topRad (n : ℕ) : Finset Bond :=
  (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).image fun x => ((x, (n : ℤ) - 1), true)

def leftRad (n : ℕ) : Finset Bond := (topRad n).image rot90Bond

def botRad (n : ℕ) : Finset Bond := (leftRad n).image rot90Bond

def rightRad (n : ℕ) : Finset Bond := (botRad n).image rot90Bond

def primalFace (n : ℕ) : Fin 4 → Finset Bond
  | 0 => topRad n
  | 1 => leftRad n
  | 2 => botRad n
  | 3 => rightRad n

lemma mem_topRad {n : ℕ} {e : Bond} :
    e ∈ topRad n ↔ ∃ x : ℤ, -((n : ℤ) - 1) ≤ x ∧ x ≤ (n : ℤ) - 1 ∧
      e = ((x, (n : ℤ) - 1), true) := by
  simp only [topRad, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx.1, hx.2, rfl⟩
  · rintro ⟨x, hx1, hx2, rfl⟩; exact ⟨x, ⟨hx1, hx2⟩, rfl⟩

lemma mem_leftRad {n : ℕ} {e : Bond} :
    e ∈ leftRad n ↔ ∃ y : ℤ, -((n : ℤ) - 1) ≤ y ∧ y ≤ (n : ℤ) - 1 ∧
      e = ((-(n : ℤ), y), false) := by
  rw [leftRad, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_topRad.mp hb with ⟨x, hx1, hx2, rfl⟩
    refine ⟨x, hx1, hx2, ?_⟩
    simp only [rot90Bond, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, rfl⟩, rfl⟩
  · rintro ⟨y, hy1, hy2, rfl⟩
    refine ⟨((y, (n : ℤ) - 1), true), mem_topRad.mpr ⟨y, hy1, hy2, rfl⟩, ?_⟩
    simp only [rot90Bond, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, rfl⟩, rfl⟩

lemma mem_botRad {n : ℕ} {e : Bond} :
    e ∈ botRad n ↔ ∃ x : ℤ, -((n : ℤ) - 1) ≤ x ∧ x ≤ (n : ℤ) - 1 ∧
      e = ((x, -(n : ℤ)), true) := by
  rw [botRad, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_leftRad.mp hb with ⟨y, hy1, hy2, rfl⟩
    refine ⟨-y, by omega, by omega, ?_⟩
    simp only [rot90Bond, Bool.false_eq_true, ↓reduceIte]
  · rintro ⟨x, hx1, hx2, rfl⟩
    refine ⟨((-(n : ℤ), -x), false), mem_leftRad.mpr ⟨-x, by omega, by omega, rfl⟩, ?_⟩
    simp only [rot90Bond, Bool.false_eq_true, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega⟩, rfl⟩

lemma mem_rightRad {n : ℕ} {e : Bond} :
    e ∈ rightRad n ↔ ∃ y : ℤ, -((n : ℤ) - 1) ≤ y ∧ y ≤ (n : ℤ) - 1 ∧
      e = (((n : ℤ) - 1, y), false) := by
  rw [rightRad, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_botRad.mp hb with ⟨x, hx1, hx2, rfl⟩
    refine ⟨x, hx1, hx2, ?_⟩
    simp only [rot90Bond, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, rfl⟩, rfl⟩
  · rintro ⟨y, hy1, hy2, rfl⟩
    refine ⟨((y, -(n : ℤ)), true), mem_botRad.mpr ⟨y, hy1, hy2, rfl⟩, ?_⟩
    simp only [rot90Bond, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, rfl⟩, rfl⟩

lemma radBonds_cov_faces {n : ℕ} (hn : 1 ≤ n) {e : Bond} (he : e ∈ radBonds (n - 1)) :
    e ∈ topRad n ∨ e ∈ leftRad n ∨ e ∈ botRad n ∨ e ∈ rightRad n := by
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rcases (Finset.mem_filter.mp he).2 with ⟨hs, he_not⟩ | ⟨he_in, hs_not⟩ <;>
    rcases e with ⟨⟨i, j⟩, bv⟩ <;> rw [mem_boxVerts] at * <;> rw [hsub1] at * <;>
    cases bv <;> simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at *
  · right; right; right
    refine mem_rightRad.mpr ⟨j, by omega, by omega, ?_⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨by omega, rfl⟩, rfl⟩
  · left
    refine mem_topRad.mpr ⟨i, by omega, by omega, ?_⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨rfl, by omega⟩, rfl⟩
  · right; left
    refine mem_leftRad.mpr ⟨j, by omega, by omega, ?_⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨by omega, rfl⟩, rfl⟩
  · right; right; left
    refine mem_botRad.mpr ⟨i, by omega, by omega, ?_⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨rfl, by omega⟩, rfl⟩

lemma primalFace_sub_radBonds {n : ℕ} (hn : 1 ≤ n) (k : Fin 4) :
    primalFace n k ⊆ radBonds (n - 1) := by
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have htop : topRad n ⊆ radBonds (n - 1) := by
    intro e he
    rcases mem_topRad.mp he with ⟨x, hx1, hx2, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · rw [mem_boxVerts, Nat.sub_add_cancel hn]; dsimp only; omega
    · simp
    · rw [mem_boxVerts, hsub1]; dsimp only [bondStart]; omega
    · rw [mem_boxVerts, hsub1]; simp only [bondEnd, ↓reduceIte]; omega
  have hrot : ∀ {S : Finset Bond}, S ⊆ radBonds (n - 1) → S.image rot90Bond ⊆ radBonds (n - 1) := by
    intro S hS e he
    rcases Finset.mem_image.mp he with ⟨b, hb, rfl⟩
    have hb_r := hS hb
    have hb_cross := (Finset.mem_filter.mp hb_r).2
    have hpt1 : bondStart (rot90Bond b) ∈ boxVerts n := by
      rcases rot90Bond_endpoints b with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [h1, rot90Pt_mem_boxVerts, mem_boxVerts]
      · rcases hb_cross with ⟨hs, _⟩ | ⟨he, _⟩
        · rw [mem_boxVerts, hsub1] at hs; omega
        · rcases b with ⟨⟨i, j⟩, bv⟩
          rw [mem_boxVerts, hsub1] at he
          cases bv <;> simp only [bondStart, bondEnd, Bool.false_eq_true,
            ↓reduceIte] at he ⊢ <;> omega
      · rcases hb_cross with ⟨hs, _⟩ | ⟨he, _⟩
        · rcases b with ⟨⟨i, j⟩, bv⟩
          rw [mem_boxVerts, hsub1] at hs
          cases bv <;> simp only [bondStart, bondEnd, Bool.false_eq_true,
            ↓reduceIte] at hs ⊢ <;> omega
        · rw [mem_boxVerts, hsub1] at he; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rcases heq_rb : rot90Bond b with ⟨p, bv⟩
      rw [heq_rb] at hpt1
      rw [Nat.sub_add_cancel hn]
      exact hpt1
    · rcases rot90Bond b with ⟨p, bv⟩; cases bv <;> simp
    · rcases hb_cross with ⟨hs, he⟩ | ⟨he, hs⟩ <;>
        rcases rot90Bond_endpoints b with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1 ▸ rot90Pt_mem_boxVerts.mpr hs, h2 ▸ mt rot90Pt_mem_boxVerts.mp he⟩
      · right; exact ⟨h2 ▸ rot90Pt_mem_boxVerts.mpr hs, h1 ▸ mt rot90Pt_mem_boxVerts.mp he⟩
      · right; exact ⟨h2 ▸ rot90Pt_mem_boxVerts.mpr he, h1 ▸ mt rot90Pt_mem_boxVerts.mp hs⟩
      · left; exact ⟨h1 ▸ rot90Pt_mem_boxVerts.mpr he, h2 ▸ mt rot90Pt_mem_boxVerts.mp hs⟩
  fin_cases k
  · exact htop
  · exact hrot htop
  · exact hrot (hrot htop)
  · exact hrot (hrot (hrot htop))

lemma primalFace_sub_boxBonds {n : ℕ} (hn : 1 ≤ n) (k : Fin 4) :
    primalFace n k ⊆ boxBonds n := fun e he => by
  have hr := (Finset.mem_filter.mp (primalFace_sub_radBonds hn k he)).1
  simp only [Finset.mem_product] at hr
  have hs := hr.1
  rw [Nat.sub_add_cancel hn] at hs
  have he_not := (Finset.mem_filter.mp (primalFace_sub_radBonds hn k he)).2
  rw [mem_boxBonds]
  rcases he_not with ⟨hin, _⟩ | ⟨hin, _⟩
  · refine ⟨boxVerts_mono (Nat.sub_le n 1) hin, ?_⟩
    rcases e with ⟨⟨i, j⟩, bv⟩
    rw [mem_boxVerts] at hin ⊢
    cases bv <;> simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at hin ⊢ <;> omega
  · exact ⟨hs, boxVerts_mono (Nat.sub_le n 1) hin⟩

lemma primal_faces_fkg_ge {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    {n : ℕ} (hn : 1 ≤ n)
    (hclose : μ {ω : Config | ∀ u ∈ boxVerts (n - 1), ¬ InfCluster (bondCfg ω) u} <
      ENNReal.ofReal (1 / 4096)) :
    ∀ k : Fin 4,
      μ {ω : Config | ¬ HitOnBox (boxVerts (n - 1)) (bondCfg ω) (primalFace n k)} ≤
        ENNReal.ofReal (1 / 8) := by
  let B := boxVerts (n - 1)
  let H : Fin 4 → (Bond → Bool) → Prop := fun k g => HitOnBox B g (primalFace n k)
  let HR : Fin 4 → ℕ → (Bond → Bool) → Prop := fun k R g => HitOnBoxR B n g R (primalFace n k)
  have hcross : ∀ k, ∀ e ∈ primalFace n k,
      (bondStart e ∈ B ∧ bondEnd e ∉ B) ∨ (bondEnd e ∈ B ∧ bondStart e ∉ B) :=
    fun k e he => (Finset.mem_filter.mp (primalFace_sub_radBonds hn k he)).2
  have hrot_step : ∀ {S : Finset Bond}, S ⊆ boxBonds n →
      (∀ e ∈ S, (bondStart e ∈ B ∧ bondEnd e ∉ B) ∨ (bondEnd e ∈ B ∧ bondStart e ∉ B)) →
      μ {ω | HitOnBox B (bondCfg ω) S} = μ {ω | HitOnBox B (bondCfg ω) (S.image rot90Bond)} := by
    intro S hS hSc
    have hm := measurableSet_hitOnBox (B := B) hS
    have hmap := congrArg (fun ν => ν {ω | HitOnBox B (bondCfg ω) S}) (map_rotCfg_eq_self hμ)
    rw [Measure.map_apply measurable_rotCfg hm] at hmap
    have heq_set : rotCfg ⁻¹' {ω | HitOnBox B (bondCfg ω) S} =
        {ω | HitOnBox B (bondCfg ω) (S.image rot90Bond)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact hitOnBox_symm B rot90PtEquiv rot90Bond
        (fun b => rot90Bond (rot90Bond (rot90Bond b)))
        rot90Bond_pow4 (fun u => rot90Pt_mem_boxVerts) rot90Bond_endpoints
        (fun b => by simp only [bondCfg, decide_eq_decide]; exact isOpenPrimal_rotCfg ω b)
        hSc
    rw [heq_set] at hmap
    exact hmap.symm
  have heq : ∀ k : Fin 4, μ {ω | H k (bondCfg ω)} = μ {ω | H 0 (bondCfg ω)} := by
    intro k
    have h01 := hrot_step (primalFace_sub_boxBonds hn 0) (hcross 0)
    have h12 := hrot_step (primalFace_sub_boxBonds hn 1) (hcross 1)
    have h23 := hrot_step (primalFace_sub_boxBonds hn 2) (hcross 2)
    fin_cases k
    · rfl
    · exact h01.symm
    · exact h12.symm.trans h01.symm
    · exact h23.symm.trans (h12.symm.trans h01.symm)
  have hsub_close : {ω : Config | ∀ k : Fin 4, ¬ H k (bondCfg ω)} ⊆
      {ω : Config | ∀ u ∈ boxVerts (n - 1), ¬ InfCluster (bondCfg ω) u} := by
    intro ω hnone u hu hinf
    obtain ⟨e, he_rad, heg, _, hinf_out⟩ := reachOn_notBox_infOn_rad hu hinf
    rcases radBonds_cov_faces hn he_rad with h0 | h1 | h2 | h3
    · exact hnone 0 ⟨e, h0, heg, hinf_out⟩
    · exact hnone 1 ⟨e, h1, heg, hinf_out⟩
    · exact hnone 2 ⟨e, h2, heg, hinf_out⟩
    · exact hnone 3 ⟨e, h3, heg, hinf_out⟩
  refine four_events_fkg_ge hμ n H HR
    (fun k R _ _ hg => hitOnBoxR_depends (primalFace_sub_boxBonds hn k) hg)
    (fun k R _ _ h => hitOnBoxR_mono_cfg h)
    (fun k R R' _ hle h => hitOnBoxR_anti (primalFace_sub_boxBonds hn k) hle h)
    (fun k g => hitOnBox_iff_forall_hitOnBoxR (primalFace_sub_boxBonds hn k))
    heq ((measure_mono hsub_close).trans_lt hclose)

def dualTopRad (n : ℕ) : Finset Bond :=
  (Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)).image fun x => ((x, (n : ℤ) - 1), true)

def dualLeftRad (n : ℕ) : Finset Bond := (dualTopRad n).image dualRotBond

def dualBotRad (n : ℕ) : Finset Bond := (dualLeftRad n).image dualRotBond

def dualRightRad (n : ℕ) : Finset Bond := (dualBotRad n).image dualRotBond

def dualFace (n : ℕ) : Fin 4 → Finset Bond
  | 0 => dualTopRad n
  | 1 => dualLeftRad n
  | 2 => dualBotRad n
  | 3 => dualRightRad n

def dualRadBonds (n : ℕ) : Finset Bond :=
  dualTopRad n ∪ dualLeftRad n ∪ dualBotRad n ∪ dualRightRad n

lemma mem_dualTopRad {n : ℕ} {e : Bond} :
    e ∈ dualTopRad n ↔ ∃ x : ℤ, -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) - 1 ∧
      e = ((x, (n : ℤ) - 1), true) := by
  simp only [dualTopRad, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx.1, hx.2, rfl⟩
  · rintro ⟨x, hx1, hx2, rfl⟩; exact ⟨x, ⟨hx1, hx2⟩, rfl⟩

lemma mem_dualLeftRad {n : ℕ} {e : Bond} :
    e ∈ dualLeftRad n ↔ ∃ y : ℤ, -(n : ℤ) ≤ y ∧ y ≤ (n : ℤ) - 1 ∧
      e = ((-(n : ℤ) - 1, y), false) := by
  rw [dualLeftRad, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_dualTopRad.mp hb with ⟨x, hx1, hx2, rfl⟩
    refine ⟨x, hx1, hx2, ?_⟩
    simp only [dualRotBond, transBond, rot90Bond, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨y, hy1, hy2, rfl⟩
    refine ⟨((y, (n : ℤ) - 1), true), mem_dualTopRad.mpr ⟨y, hy1, hy2, rfl⟩, ?_⟩
    simp only [dualRotBond, transBond, rot90Bond, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega⟩, rfl⟩

lemma mem_dualBotRad {n : ℕ} {e : Bond} :
    e ∈ dualBotRad n ↔ ∃ x : ℤ, -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) - 1 ∧
      e = ((x, -(n : ℤ) - 1), true) := by
  rw [dualBotRad, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_dualLeftRad.mp hb with ⟨y, hy1, hy2, rfl⟩
    refine ⟨-y - 1, by omega, by omega, ?_⟩
    simp only [dualRotBond, transBond, rot90Bond, Bool.false_eq_true, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨x, hx1, hx2, rfl⟩
    refine ⟨((-(n : ℤ) - 1, -x - 1), false),
      mem_dualLeftRad.mpr ⟨-x - 1, by omega, by omega, rfl⟩, ?_⟩
    simp only [dualRotBond, transBond, rot90Bond, Bool.false_eq_true, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega⟩, rfl⟩

lemma mem_dualRightRad {n : ℕ} {e : Bond} :
    e ∈ dualRightRad n ↔ ∃ y : ℤ, -(n : ℤ) ≤ y ∧ y ≤ (n : ℤ) - 1 ∧
      e = (((n : ℤ) - 1, y), false) := by
  rw [dualRightRad, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_dualBotRad.mp hb with ⟨x, hx1, hx2, rfl⟩
    refine ⟨x, hx1, hx2, ?_⟩
    simp only [dualRotBond, transBond, rot90Bond, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨y, hy1, hy2, rfl⟩
    refine ⟨((y, -(n : ℤ) - 1), true), mem_dualBotRad.mpr ⟨y, hy1, hy2, rfl⟩, ?_⟩
    simp only [dualRotBond, transBond, rot90Bond, ↓reduceIte]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, by omega⟩, rfl⟩

lemma dualFace_cross {n : ℕ} (hn : 1 ≤ n) (k : Fin 4) {e : Bond} (he : e ∈ dualFace n k) :
    (bondStart e ∈ dualBox (n - 1) ∧ bondEnd e ∉ dualBox (n - 1)) ∨
      (bondEnd e ∈ dualBox (n - 1) ∧ bondStart e ∉ dualBox (n - 1)) := by
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have htop : ∀ b ∈ dualTopRad n,
      (bondStart b ∈ dualBox (n - 1) ∧ bondEnd b ∉ dualBox (n - 1)) ∨
        (bondEnd b ∈ dualBox (n - 1) ∧ bondStart b ∉ dualBox (n - 1)) := by
    intro b hb
    rcases mem_dualTopRad.mp hb with ⟨x, hx1, hx2, rfl⟩
    left
    simp only [mem_dualBox, hsub1, bondStart, bondEnd, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    omega
  have hrot : ∀ {S : Finset Bond},
      (∀ b ∈ S, (bondStart b ∈ dualBox (n - 1) ∧ bondEnd b ∉ dualBox (n - 1)) ∨
        (bondEnd b ∈ dualBox (n - 1) ∧ bondStart b ∉ dualBox (n - 1))) →
      ∀ b ∈ S.image dualRotBond,
        (bondStart b ∈ dualBox (n - 1) ∧ bondEnd b ∉ dualBox (n - 1)) ∨
          (bondEnd b ∈ dualBox (n - 1) ∧ bondStart b ∉ dualBox (n - 1)) := by
    intro S hS b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rcases hS a ha with ⟨hs, he_not⟩ | ⟨he_in, hs⟩ <;>
      rcases dualRotBond_endpoints a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1 ▸ dualRotPt_mem_dualBox.mpr hs, h2 ▸ mt dualRotPt_mem_dualBox.mp he_not⟩
    · right; exact ⟨h2 ▸ dualRotPt_mem_dualBox.mpr hs, h1 ▸ mt dualRotPt_mem_dualBox.mp he_not⟩
    · right; exact ⟨h2 ▸ dualRotPt_mem_dualBox.mpr he_in, h1 ▸ mt dualRotPt_mem_dualBox.mp hs⟩
    · left; exact ⟨h1 ▸ dualRotPt_mem_dualBox.mpr he_in, h2 ▸ mt dualRotPt_mem_dualBox.mp hs⟩
  fin_cases k
  · exact htop e he
  · exact hrot htop e he
  · exact hrot (hrot htop) e he
  · exact hrot (hrot (hrot htop)) e he

lemma dualFace_sub_boxBonds {n : ℕ} (_hn : 1 ≤ n) (k : Fin 4) :
    dualFace n k ⊆ boxBonds (n + 1) := by
  intro b hb
  rw [mem_boxBonds, mem_boxVerts, mem_boxVerts]
  fin_cases k
  · rcases mem_dualTopRad.mp hb with ⟨x, hx1, hx2, rfl⟩
    simp only [bondStart, bondEnd, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · rcases mem_dualLeftRad.mp hb with ⟨y, hy1, hy2, rfl⟩
    simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · rcases mem_dualBotRad.mp hb with ⟨x, hx1, hx2, rfl⟩
    simp only [bondStart, bondEnd, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · rcases mem_dualRightRad.mp hb with ⟨y, hy1, hy2, rfl⟩
    simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

lemma cross_dualBox_mem_dualRadBonds {n : ℕ} (hn : 1 ≤ n) {e : Bond}
    (hcross : (bondStart e ∈ dualBox (n - 1) ∧ bondEnd e ∉ dualBox (n - 1)) ∨
      (bondEnd e ∈ dualBox (n - 1) ∧ bondStart e ∉ dualBox (n - 1))) :
    e ∈ dualRadBonds n := by
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  dsimp only [dualRadBonds]
  simp only [Finset.mem_union]
  rcases hcross with ⟨hs, he⟩ | ⟨he, hs⟩ <;> rcases e with ⟨⟨i, j⟩, bv⟩ <;>
    rw [mem_dualBox] at * <;> rw [hsub1] at * <;> cases bv <;>
    simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at hs he
  · right
    refine mem_dualRightRad.mpr ⟨j, by omega, by omega, ?_⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨by omega, rfl⟩, rfl⟩
  · left; left; left
    refine mem_dualTopRad.mpr ⟨i, by omega, by omega, ?_⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨rfl, by omega⟩, rfl⟩
  · left; left; right
    refine mem_dualLeftRad.mpr ⟨j, by omega, by omega, ?_⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨by omega, rfl⟩, rfl⟩
  · left; right
    refine mem_dualBotRad.mpr ⟨i, by omega, by omega, ?_⟩
    rw [Prod.mk.injEq, Prod.mk.injEq]; exact ⟨⟨rfl, by omega⟩, rfl⟩

lemma reach_last_exit_dualRad {g : Bond → Bool} {n : ℕ} (hn : 1 ≤ n) {a b : Coord}
    (h : ReachOn g (fun _ => True) a b) (ha : a ∈ dualBox (n - 1)) (hb : b ∉ dualBox (n - 1)) :
    ∃ e ∈ dualRadBonds n, g e = true ∧
      ReachOn g (fun _ => True) a
        (if bondStart e ∈ dualBox (n - 1) then bondStart e else bondEnd e) ∧
      ReachOn g (fun z => z ∉ dualBox (n - 1)) (outVert (dualBox (n - 1)) e) b := by
  induction h with
  | refl => exact absurd ha hb
  | @step y z hyz hadj ih =>
    by_cases hy : y ∈ dualBox (n - 1)
    · rcases hadj with ⟨_, _, e, he_g, hes⟩
      have hcross : (bondStart e ∈ dualBox (n - 1) ∧ bondEnd e ∉ dualBox (n - 1)) ∨
          (bondEnd e ∈ dualBox (n - 1) ∧ bondStart e ∉ dualBox (n - 1)) := by
        rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h1 ▸ hy, h2 ▸ hb⟩
        · right; exact ⟨h2 ▸ hy, h1 ▸ hb⟩
      have he_rad := cross_dualBox_mem_dualRadBonds hn hcross
      have hin : (if bondStart e ∈ dualBox (n - 1) then bondStart e else bondEnd e) = y := by
        rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, hy]
        · have hsout : bondStart e ∉ dualBox (n - 1) := h1 ▸ hb
          simp only [hsout, ↓reduceIte, h2]
      have hout : outVert (dualBox (n - 1)) e = z := by
        dsimp only [outVert]
        rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, hy, h2]
        · split_ifs with h
          · exact absurd (h1 ▸ h) hb
          · exact h1
      refine ⟨e, he_rad, he_g, hin ▸ hyz, hout ▸ ReachOn.refl⟩
    · obtain ⟨e, he_rad, he_g, h_in, h_out⟩ := ih hy
      rcases hadj with ⟨_, _, e', he'_g, hes⟩
      exact ⟨e, he_rad, he_g, h_in, ReachOn.step h_out ⟨hy, hb, e', he'_g, hes⟩⟩

lemma reachOn_notDualBox_infOn_rad {g : Bond → Bool} {n : ℕ} (hn : 1 ≤ n) {u : Coord}
    (hu : u ∈ dualBox (n - 1)) (hinf : InfOn g (fun _ => True) u) :
    ∃ e ∈ dualRadBonds n, g e = true ∧
      InfOn g (fun z => z ∉ dualBox (n - 1)) (outVert (dualBox (n - 1)) e) := by
  classical
  let S_out := {w : Coord | ReachOn g (fun _ => True) u w} \ (dualBox (n - 1) : Set Coord)
  have hS_inf : S_out.Infinite := Set.Infinite.sdiff hinf (dualBox (n - 1)).finite_toSet
  let E_fin := (dualRadBonds n).filter fun e => g e = true
  let fiber (e : Bond) : Set Coord :=
    {w : Coord | ReachOn g (fun z => z ∉ dualBox (n - 1)) (outVert (dualBox (n - 1)) e) w}
  have hcov : S_out ⊆ ⋃ e ∈ E_fin, fiber e := by
    intro w ⟨hw_r, hw_out⟩
    obtain ⟨e, he_rad, he_g, _, h_out⟩ := reach_last_exit_dualRad hn hw_r hu hw_out
    exact Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he_rad, he_g⟩, h_out⟩
  have hex : ∃ e ∈ E_fin, (fiber e).Infinite := by
    by_contra hnone
    push Not at hnone
    have hfin_u : (⋃ e ∈ E_fin, fiber e).Finite :=
      E_fin.finite_toSet.biUnion fun e he => hnone e he
    exact hS_inf (hfin_u.subset hcov)
  obtain ⟨e, he_f, hfib_inf⟩ := hex
  rcases Finset.mem_filter.mp he_f with ⟨he_rad, he_g⟩
  exact ⟨e, he_rad, he_g, hfib_inf⟩

lemma dual_faces_fkg_ge {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    {n : ℕ} (hn : 1 ≤ n)
    (hclose : μ {ω : Config | ∀ u ∈ dualBox (n - 1), ¬ InfCluster (bondCfg ω) u} <
      ENNReal.ofReal (1 / 4096)) :
    ∀ k : Fin 4,
      μ {ω : Config | ¬ HitOnBox (dualBox (n - 1)) (bondCfg ω) (dualFace n k)} ≤
        ENNReal.ofReal (1 / 8) := by
  let B := dualBox (n - 1)
  let H : Fin 4 → (Bond → Bool) → Prop := fun k g => HitOnBox B g (dualFace n k)
  let HR : Fin 4 → ℕ → (Bond → Bool) → Prop :=
    fun k R g => HitOnBoxR B (n + 1) g R (dualFace n k)
  have hcross : ∀ k, ∀ e ∈ dualFace n k,
      (bondStart e ∈ B ∧ bondEnd e ∉ B) ∨ (bondEnd e ∈ B ∧ bondStart e ∉ B) :=
    fun k e he => dualFace_cross hn k he
  have hrot_step : ∀ {S : Finset Bond}, S ⊆ boxBonds (n + 1) →
      (∀ e ∈ S, (bondStart e ∈ B ∧ bondEnd e ∉ B) ∨ (bondEnd e ∈ B ∧ bondStart e ∉ B)) →
      μ {ω | HitOnBox B (bondCfg ω) S} = μ {ω | HitOnBox B (bondCfg ω) (S.image dualRotBond)} := by
    intro S hS hSc
    have hm := measurableSet_hitOnBox (B := B) hS
    have hmap := congrArg (fun ν => ν {ω | HitOnBox B (bondCfg ω) S})
      (map_dualRotCfg_eq_self hμ)
    rw [Measure.map_apply measurable_dualRotCfg hm] at hmap
    have heq_set : dualRotCfg ⁻¹' {ω | HitOnBox B (bondCfg ω) S} =
        {ω | HitOnBox B (bondCfg ω) (S.image dualRotBond)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact hitOnBox_symm B dualRotPtEquiv dualRotBond
        (fun b => dualRotBond (dualRotBond (dualRotBond b)))
        dualRotBond_pow4 (fun u => dualRotPt_mem_dualBox) dualRotBond_endpoints
        (fun b => by simp only [bondCfg, decide_eq_decide]; exact isOpenPrimal_dualRotCfg ω b)
        hSc
    rw [heq_set] at hmap
    exact hmap.symm
  have heq : ∀ k : Fin 4, μ {ω | H k (bondCfg ω)} = μ {ω | H 0 (bondCfg ω)} := by
    intro k
    have h01 := hrot_step (dualFace_sub_boxBonds hn 0) (hcross 0)
    have h12 := hrot_step (dualFace_sub_boxBonds hn 1) (hcross 1)
    have h23 := hrot_step (dualFace_sub_boxBonds hn 2) (hcross 2)
    fin_cases k
    · rfl
    · exact h01.symm
    · exact h12.symm.trans h01.symm
    · exact h23.symm.trans (h12.symm.trans h01.symm)
  have hsub_close : {ω : Config | ∀ k : Fin 4, ¬ H k (bondCfg ω)} ⊆
      {ω : Config | ∀ u ∈ dualBox (n - 1), ¬ InfCluster (bondCfg ω) u} := by
    intro ω hnone u hu hinf
    obtain ⟨e, he_rad, heg, hinf_out⟩ := reachOn_notDualBox_infOn_rad hn hu hinf
    dsimp only [dualRadBonds] at he_rad
    simp only [Finset.mem_union] at he_rad
    rcases he_rad with ((h0 | h1) | h2) | h3
    · exact hnone 0 ⟨e, h0, heg, hinf_out⟩
    · exact hnone 1 ⟨e, h1, heg, hinf_out⟩
    · exact hnone 2 ⟨e, h2, heg, hinf_out⟩
    · exact hnone 3 ⟨e, h3, heg, hinf_out⟩
  refine four_events_fkg_ge hμ (n + 1) H HR
    (fun k R _ _ hg => hitOnBoxR_depends (dualFace_sub_boxBonds hn k) hg)
    (fun k R _ _ h => hitOnBoxR_mono_cfg h)
    (fun k R R' _ hle h => hitOnBoxR_anti (dualFace_sub_boxBonds hn k) hle h)
    (fun k g => hitOnBox_iff_forall_hitOnBoxR (dualFace_sub_boxBonds hn k))
    heq ((measure_mono hsub_close).trans_lt hclose)

end RotSymmetryAndFKG

section ZhangContradiction

lemma reach_first_exit_dualBox {g : Bond → Bool} {a : Coord → Prop} {B : Finset Coord}
    {u w : Coord} (h : ReachOn g a u w) (hu : u ∈ B) (hw : w ∉ B) :
    ∃ x_in ∈ B, ∃ x_out ∉ B, ∃ e : Bond, g e = true ∧
      ((bondStart e = x_in ∧ bondEnd e = x_out) ∨
        (bondStart e = x_out ∧ bondEnd e = x_in)) ∧
      ReachOn g (fun z => a z ∧ z ∈ B) u x_in := by
  suffices aux : ∀ z, ReachOn g a u z →
      ReachOn g (fun x => a x ∧ x ∈ B) u z ∨
        ∃ x_in ∈ B, ∃ x_out ∉ B, ∃ e : Bond, g e = true ∧
          ((bondStart e = x_in ∧ bondEnd e = x_out) ∨
            (bondStart e = x_out ∧ bondEnd e = x_in)) ∧
          ReachOn g (fun z => a z ∧ z ∈ B) u x_in by
    rcases aux w h with hin | hex
    · by_cases huw : u = w
      · exact absurd (huw ▸ hu) hw
      · exact absurd (hin.allowed_endpoints huw).2.2 hw
    · exact hex
  intro z hz
  induction hz with
  | refl => exact Or.inl ReachOn.refl
  | @step y z' _ hadj ih =>
    rcases ih with hin | hex
    · have hyB : y ∈ B := by
        by_cases huy : u = y
        · exact huy ▸ hu
        · exact (hin.allowed_endpoints huy).2.2
      by_cases hzB : z' ∈ B
      · exact Or.inl (ReachOn.step hin ⟨⟨hadj.1, hyB⟩, ⟨hadj.2.1, hzB⟩, hadj.2.2⟩)
      · rcases hadj with ⟨_, _, e, he_g, hes⟩
        exact Or.inr ⟨y, hyB, z', hzB, e, he_g, hes, hin⟩
    · exact Or.inr hex

lemma dualCrossBond_mem_bdryBonds {M : ℕ} (hM : 2 ≤ M) {e : Bond} {u_in u_out : Coord}
    (hin : u_in ∈ dualBox (M - 1)) (hout : u_out ∉ dualBox (M - 1))
    (hes : (bondStart e = u_in ∧ bondEnd e = u_out) ∨
      (bondStart e = u_out ∧ bondEnd e = u_in)) :
    dualCrossBond e ∈ bdryBonds M := by
  have hsub1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
  rcases e with ⟨⟨i, j⟩, bv⟩
  rw [mem_dualBox, hsub1] at hin hout
  rw [mem_bdryBonds_iff (by omega)]
  cases bv <;>
    simp only [dualCrossBond, bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at hes ⊢
  · rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [subst h1 h2; subst h1 h2]
    · right; exact ⟨trivial, Or.inr (by omega), by omega, by omega⟩
    · right; exact ⟨trivial, Or.inl (by omega), by omega, by omega⟩
  · rcases hes with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [subst h1 h2; subst h1 h2]
    · left; exact ⟨trivial, by omega, by omega, Or.inr (by omega)⟩
    · left; exact ⟨trivial, by omega, by omega, Or.inl (by omega)⟩

lemma dualCrossBond_not_mem_bdryBonds {M : ℕ} (hM : 2 ≤ M) {e : Bond}
    (hs : bondStart e ∈ dualBox (M - 1)) (he : bondEnd e ∈ dualBox (M - 1)) :
    dualCrossBond e ∉ bdryBonds M := by
  have hsub1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
  rcases e with ⟨⟨i, j⟩, bv⟩
  rw [mem_dualBox, hsub1] at hs he
  rw [mem_bdryBonds_iff (by omega)]
  cases bv <;>
    simp only [dualCrossBond, bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at hs he ⊢
  · rintro (⟨h2, _⟩ | ⟨_, hi, _⟩)
    · exact Bool.false_ne_true h2.symm
    · rcases hi with h | h <;> omega
  · rintro (⟨_, _, _, hj⟩ | ⟨h2, _⟩)
    · rcases hj with h | h <;> omega
    · exact h2

lemma dualCrossBond_not_mem_dummyPath {n : ℕ} (hn : 2 ≤ n) {x_T x_B : ℤ}
    (hxT : -((n : ℤ) - 1) ≤ x_T ∧ x_T ≤ (n : ℤ) - 1)
    (hxB : -((n : ℤ) - 1) ≤ x_B ∧ x_B ≤ (n : ℤ) - 1)
    {e : Bond} (hs : bondStart e ∉ dualBox (n - 1)) (he : bondEnd e ∉ dualBox (n - 1)) :
    dualCrossBond e ∉ dummyPath n x_T x_B := by
  intro hc
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rcases e with ⟨⟨i, j⟩, bv⟩
  rw [mem_dualBox, hsub1] at hs he
  cases bv <;>
    simp only [bondStart, bondEnd, dualCrossBond, Bool.false_eq_true, ↓reduceIte] at hs he hc
  · rcases mem_dummyPath_cases hc with h | h | h | h | h
    · rw [Prod.mk.injEq, Prod.mk.injEq] at h; omega
    · rw [mem_horizSeg] at h; exact Bool.false_ne_true.symm h.1
    · rw [mem_vertSeg] at h; dsimp only at h
      have hlo := min_le_iff.mp h.2.2.1; have hhi := lt_max_iff.mp h.2.2.2; omega
    · rw [mem_horizSeg] at h; exact Bool.false_ne_true.symm h.1
    · rw [Prod.mk.injEq, Prod.mk.injEq] at h; omega
  · rcases mem_dummyPath_cases hc with h | h | h | h | h
    · exact Bool.false_ne_true (congrArg Prod.snd h)
    · rw [mem_horizSeg] at h; dsimp only at h
      have hlo := min_le_iff.mp h.2.2.1; have hhi := lt_max_iff.mp h.2.2.2; omega
    · rw [mem_vertSeg] at h; exact Bool.false_ne_true h.1
    · rw [mem_horizSeg] at h; dsimp only at h
      have hlo := min_le_iff.mp h.2.2.1; have hhi := lt_max_iff.mp h.2.2.2; omega
    · exact Bool.false_ne_true (congrArg Prod.snd h)

private lemma symmDiff_cancel_left_eq_union {A B U : Finset Bond} (X : Finset Bond)
    (hdisj : Disjoint A B) (hun : A ∪ B = U) :
    (X ∆ A) ∆ (X ∆ B) = U := by
  ext c
  simp only [Finset.mem_symmDiff]
  have hnot : ∀ x ∈ A, x ∉ B := Finset.disjoint_left.mp hdisj
  have hnot_c : c ∈ A → c ∉ B := hnot c
  have hmemU : c ∈ U ↔ c ∈ A ∨ c ∈ B := by rw [← hun, Finset.mem_union]
  rw [hmemU]
  by_cases hX : c ∈ X <;> by_cases hA : c ∈ A <;> by_cases hB : c ∈ B <;> simp_all

private lemma dualSide_single_edge {C : Finset Bond} (hC : EvenDeg C) {e : Bond} {u w : Coord}
    (hno : dualCrossBond e ∉ C)
    (hes : (bondStart e = u ∧ bondEnd e = w) ∨ (bondStart e = w ∧ bondEnd e = u)) :
    dualSide C u = dualSide C w := by
  classical
  exact dualSide_adj_of_evenDeg hC (g_d := fun b => decide (b = e)) (a := fun _ => True)
    (fun c hc => (of_decide_eq_true hc) ▸ hno) ⟨trivial, trivial, e, decide_eq_true rfl, hes⟩

private lemma mem_symmDiff_4_sub_boxBonds {M : ℕ} {W₁ W₂ W₃ W₄ : Finset Bond}
    (h1 : W₁ ⊆ boxBonds M) (h2 : W₂ ⊆ boxBonds M) (h3 : W₃ ⊆ boxBonds M) (h4 : W₄ ⊆ boxBonds M) :
    ((W₁ ∆ W₂) ∆ W₃) ∆ W₄ ⊆ boxBonds M := by
  intro c hc
  rcases Finset.mem_symmDiff.mp hc with ⟨h123, _⟩ | ⟨hc4, _⟩
  · rcases Finset.mem_symmDiff.mp h123 with ⟨h12, _⟩ | ⟨hc3, _⟩
    · rcases Finset.mem_symmDiff.mp h12 with ⟨hc1, _⟩ | ⟨hc2, _⟩
      · exact h1 hc1
      · exact h2 hc2
    · exact h3 hc3
  · exact h4 hc4

private lemma not_mem_symmDiff_4 {W₁ W₂ W₃ W₄ : Finset Bond} {c : Bond}
    (h1 : c ∉ W₁) (h2 : c ∉ W₂) (h3 : c ∉ W₃) (h4 : c ∉ W₄) :
    c ∉ ((W₁ ∆ W₂) ∆ W₃) ∆ W₄ := by
  intro hc
  rcases Finset.mem_symmDiff.mp hc with ⟨h123, _⟩ | ⟨hc4, _⟩
  · rcases Finset.mem_symmDiff.mp h123 with ⟨h12, _⟩ | ⟨hc3, _⟩
    · rcases Finset.mem_symmDiff.mp h12 with ⟨hc1, _⟩ | ⟨hc2, _⟩
      · exact h1 hc1
      · exact h2 hc2
    · exact h3 hc3
  · exact h4 hc4

private lemma zhang_opp_arc {M : ℕ} (hM : 2 ≤ M) {g g_d : Bond → Bool}
    {t₀ b₀ v_T v_B l₀ r₀ u_L_in u_L_out u_R_in u_R_out : Coord}
    {W_T W_TB W_B ArcA ArcB : Finset Bond} {e_L e_R : Bond}
    (hl₀ : l₀ ∈ dualBox (M - 1))
    (hWT_sub : W_T ⊆ boxBonds M) (hWTB_sub : W_TB ⊆ boxBonds M) (hWB_sub : W_B ⊆ boxBonds M)
    (hA_sub : ArcA ⊆ bdryBonds M) (hB_sub : ArcB ⊆ bdryBonds M)
    (hdisj : Disjoint ArcA ArcB) (hun : ArcA ∪ ArcB = bdryBonds M)
    (hWT_end : OddEndpoints W_T t₀ v_T) (hWTB_end : OddEndpoints W_TB t₀ b₀)
    (hWB_end : OddEndpoints W_B b₀ v_B) (hA_end : OddEndpoints ArcA v_T v_B)
    (hB_end : OddEndpoints ArcB v_T v_B)
    (hWT_g : ∀ c ∈ W_T, g c = true) (hWTB_g : ∀ c ∈ W_TB, g c = true)
    (hWB_g : ∀ c ∈ W_B, g c = true)
    (hdual : ∀ b : Bond, g_d b = true → g (dualCrossBond b) = false)
    (hDL : ReachOn g_d (fun z => z ∈ dualBox (M - 1)) l₀ u_L_in)
    (hWLR : ReachOn g_d (fun z => z ∈ dualBox (M - 1)) l₀ r₀)
    (hDR : ReachOn g_d (fun z => z ∈ dualBox (M - 1)) r₀ u_R_in)
    (huLo : u_L_out ∉ dualBox (M - 1)) (huRo : u_R_out ∉ dualBox (M - 1))
    (heL_g : g_d e_L = true)
    (heL_end : (bondStart e_L = u_L_in ∧ bondEnd e_L = u_L_out) ∨
      (bondStart e_L = u_L_out ∧ bondEnd e_L = u_L_in))
    (heR_g : g_d e_R = true)
    (heR_end : (bondStart e_R = u_R_in ∧ bondEnd e_R = u_R_out) ∨
      (bondStart e_R = u_R_out ∧ bondEnd e_R = u_R_in))
    (heL_notB : dualCrossBond e_L ∉ ArcB) (heR_notA : dualCrossBond e_R ∉ ArcA) : False := by
  let X := (W_T ∆ W_TB) ∆ W_B
  have hX_end : OddEndpoints X v_T v_B :=
    oddEndpoints_trans (oddEndpoints_trans (oddEndpoints_symm hWT_end) hWTB_end) hWB_end
  let C₁ := X ∆ ArcA
  let C₂ := X ∆ ArcB
  have hC1_even : EvenDeg C₁ := oddEndpoints_symmDiff hX_end hA_end
  have hC2_even : EvenDeg C₂ := oddEndpoints_symmDiff hX_end hB_end
  have hC1_sub : C₁ ⊆ boxBonds M := mem_symmDiff_4_sub_boxBonds hWT_sub hWTB_sub hWB_sub
    (hA_sub.trans (bdryBonds_sub_boxBonds M))
  have hC2_sub : C₂ ⊆ boxBonds M := mem_symmDiff_4_sub_boxBonds hWT_sub hWTB_sub hWB_sub
    (hB_sub.trans (bdryBonds_sub_boxBonds M))
  have hno_box : ∀ Arc : Finset Bond, Arc ⊆ bdryBonds M →
      ∀ b : Bond, g_d b = true → bondStart b ∈ dualBox (M - 1) → bondEnd b ∈ dualBox (M - 1) →
        dualCrossBond b ∉ X ∆ Arc := fun Arc hArc b hb hsb heb =>
    not_mem_symmDiff_4
      (fun h => Bool.false_ne_true ((hdual b hb).symm.trans (hWT_g _ h)))
      (fun h => Bool.false_ne_true ((hdual b hb).symm.trans (hWTB_g _ h)))
      (fun h => Bool.false_ne_true ((hdual b hb).symm.trans (hWB_g _ h)))
      (fun h => dualCrossBond_not_mem_bdryBonds hM hsb heb (hArc h))
  have hc_step : ∀ {C : Finset Bond}, EvenDeg C → (∀ b, g_d b = true →
      bondStart b ∈ dualBox (M - 1) → bondEnd b ∈ dualBox (M - 1) → dualCrossBond b ∉ C) →
      ∀ {p q : Coord}, ReachOn g_d (fun z => z ∈ dualBox (M - 1)) p q →
      dualSide C p = dualSide C q := by
    intro C hC hno p q hr
    induction hr with
    | refl => rfl
    | @step y z _ hadj ih =>
      rcases hadj with ⟨hy, hz, b, hbg, hes⟩
      have hs : bondStart b ∈ dualBox (M - 1) := by
        rcases hes with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ hy; exact h1 ▸ hz]
      have he : bondEnd b ∈ dualBox (M - 1) := by
        rcases hes with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ hz; exact h2 ▸ hy]
      have hds := dualSide_single_edge hC (hno b hbg hs he) hes
      exact ih.trans hds
  have he_step : ∀ {C : Finset Bond}, EvenDeg C → dualCrossBond e_L ∉ C →
      dualSide C u_L_in = dualSide C u_L_out := fun hC hno =>
    dualSide_single_edge hC hno heL_end
  have he_stepR : ∀ {C : Finset Bond}, EvenDeg C → dualCrossBond e_R ∉ C →
      dualSide C u_R_in = dualSide C u_R_out := fun hC hno =>
    dualSide_single_edge hC hno heR_end
  have hC2_noL : dualCrossBond e_L ∉ C₂ := not_mem_symmDiff_4
    (fun h => Bool.false_ne_true ((hdual e_L heL_g).symm.trans (hWT_g _ h)))
    (fun h => Bool.false_ne_true ((hdual e_L heL_g).symm.trans (hWTB_g _ h)))
    (fun h => Bool.false_ne_true ((hdual e_L heL_g).symm.trans (hWB_g _ h)))
    heL_notB
  have hC1_noR : dualCrossBond e_R ∉ C₁ := not_mem_symmDiff_4
    (fun h => Bool.false_ne_true ((hdual e_R heR_g).symm.trans (hWT_g _ h)))
    (fun h => Bool.false_ne_true ((hdual e_R heR_g).symm.trans (hWTB_g _ h)))
    (fun h => Bool.false_ne_true ((hdual e_R heR_g).symm.trans (hWB_g _ h)))
    heR_notA
  have hC2_l0 : dualSide C₂ l₀ = false := by
    rw [hc_step hC2_even (hno_box ArcB hB_sub) hDL, he_step hC2_even hC2_noL]
    exact dualSide_eq_false_of_not_dualBox hC2_even (by omega) hC2_sub huLo
  have hC1_l0 : dualSide C₁ l₀ = false := by
    rw [hc_step hC1_even (hno_box ArcA hA_sub) hWLR,
      hc_step hC1_even (hno_box ArcA hA_sub) hDR, he_stepR hC1_even hC1_noR]
    exact dualSide_eq_false_of_not_dualBox hC1_even (by omega) hC1_sub huRo
  have hunion : C₁ ∆ C₂ = bdryBonds M := symmDiff_cancel_left_eq_union X hdisj hun
  have hxor := dualSide_symmDiff C₁ C₂ l₀
  rw [hunion, dualSide_bdryBonds (by omega) hl₀, hC1_l0, hC2_l0] at hxor
  simp at hxor

private lemma boxVerts_touch_not_bdryBonds {n M : ℕ} (hM : n + 2 ≤ M) {c : Bond}
    (hc : bondStart c ∈ boxVerts (n - 1) ∨ bondEnd c ∈ boxVerts (n - 1)) :
    c ∉ bdryBonds M := by
  intro hb
  have hmem := mem_bdryBonds_iff (by omega : 1 ≤ M) |>.mp hb
  rcases c with ⟨⟨i, j⟩, bv⟩
  rw [mem_boxVerts, mem_boxVerts] at hc
  cases bv <;> simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at hc hmem <;> omega

private lemma zhang_same_arc {n M : ℕ} (hn : 2 ≤ n) (hM : n + 2 ≤ M) {g g_d : Bond → Bool}
    {x_T x_B y_L y_R : ℤ}
    (hxT : -((n : ℤ) - 1) ≤ x_T ∧ x_T ≤ (n : ℤ) - 1)
    (hxB : -((n : ℤ) - 1) ≤ x_B ∧ x_B ≤ (n : ℤ) - 1)
    (hyL : -(n : ℤ) ≤ y_L ∧ y_L ≤ (n : ℤ) - 1)
    (hyR : -(n : ℤ) ≤ y_R ∧ y_R ≤ (n : ℤ) - 1)
    {v_T v_B u_L_in u_L_out u_R_in u_R_out : Coord}
    {W_T W_B Arc : Finset Bond} {e_L e_R : Bond}
    (hWT_sub : W_T ⊆ boxBonds M) (hWB_sub : W_B ⊆ boxBonds M) (hArc_sub : Arc ⊆ bdryBonds M)
    (hWT_end : OddEndpoints W_T (x_T, (n : ℤ)) v_T)
    (hWB_end : OddEndpoints W_B (x_B, -(n : ℤ)) v_B)
    (hArc_end : OddEndpoints Arc v_T v_B)
    (hWT_ok : ∀ c ∈ W_T, g c = true ∧ bondStart c ∉ boxVerts (n - 1) ∧ bondEnd c ∉ boxVerts (n - 1))
    (hWB_ok : ∀ c ∈ W_B, g c = true ∧ bondStart c ∉ boxVerts (n - 1) ∧ bondEnd c ∉ boxVerts (n - 1))
    (hdual : ∀ b : Bond, g_d b = true → g (dualCrossBond b) = false)
    (heL0 : g_d ((-(n : ℤ) - 1, y_L), false) = true)
    (heR0 : g_d (((n : ℤ) - 1, y_R), false) = true)
    (hDL : ReachOn g_d (fun z => z ∉ dualBox (n - 1) ∧ z ∈ dualBox (M - 1))
      (-(n : ℤ) - 1, y_L) u_L_in)
    (hDR : ReachOn g_d (fun z => z ∉ dualBox (n - 1) ∧ z ∈ dualBox (M - 1))
      ((n : ℤ), y_R) u_R_in)
    (huLi : u_L_in ∈ dualBox (M - 1)) (huLo : u_L_out ∉ dualBox (M - 1))
    (huRi : u_R_in ∈ dualBox (M - 1)) (huRo : u_R_out ∉ dualBox (M - 1))
    (heL_g : g_d e_L = true)
    (heL_end : (bondStart e_L = u_L_in ∧ bondEnd e_L = u_L_out) ∨
      (bondStart e_L = u_L_out ∧ bondEnd e_L = u_L_in))
    (heR_g : g_d e_R = true)
    (heR_end : (bondStart e_R = u_R_in ∧ bondEnd e_R = u_R_out) ∨
      (bondStart e_R = u_R_out ∧ bondEnd e_R = u_R_in))
    (heL_not : dualCrossBond e_L ∉ Arc) (heR_not : dualCrossBond e_R ∉ Arc) : False := by
  let P := dummyPath n x_T x_B
  let C_dum := ((W_T ∆ P) ∆ W_B) ∆ Arc
  have hP_end : OddEndpoints P (x_T, (n : ℤ)) (x_B, -(n : ℤ)) := dummyPath_oddEndpoints hn
  have hP_sub : P ⊆ boxBonds M := (dummyPath_sub_boxBonds hn hxT hxB).trans
    (boxBonds_mono (by omega : n ≤ M))
  have hC_even : EvenDeg C_dum := oddEndpoints_symmDiff
    (oddEndpoints_trans (oddEndpoints_trans (oddEndpoints_symm hWT_end) hP_end) hWB_end) hArc_end
  have hC_sub : C_dum ⊆ boxBonds M := mem_symmDiff_4_sub_boxBonds hWT_sub hP_sub hWB_sub
    (hArc_sub.trans (bdryBonds_sub_boxBonds M))
  have hno_inner : ∀ {b : Bond}, g_d b = true →
      bondStart b ∉ dualBox (n - 1) → bondEnd b ∉ dualBox (n - 1) →
      bondStart b ∈ dualBox (M - 1) → bondEnd b ∈ dualBox (M - 1) →
      dualCrossBond b ∉ C_dum := fun hbg hsn hen hsm hem =>
    not_mem_symmDiff_4
      (fun h => Bool.false_ne_true ((hdual _ hbg).symm.trans (hWT_ok _ h).1))
      (dualCrossBond_not_mem_dummyPath hn hxT hxB hsn hen)
      (fun h => Bool.false_ne_true ((hdual _ hbg).symm.trans (hWB_ok _ h).1))
      (fun h => dualCrossBond_not_mem_bdryBonds (by omega) hsm hem (hArc_sub h))
  have hreach_ds : ∀ {p q : Coord},
      ReachOn g_d (fun z => z ∉ dualBox (n - 1) ∧ z ∈ dualBox (M - 1)) p q →
      dualSide C_dum p = dualSide C_dum q := by
    intro p q hr
    induction hr with
    | refl => rfl
    | @step y z _ hadj ih =>
      rcases hadj with ⟨⟨hy_out, hy_in⟩, ⟨hz_out, hz_in⟩, b, hbg, hes⟩
      have hsn : bondStart b ∉ dualBox (n - 1) := by
        rcases hes with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ hy_out; exact h1 ▸ hz_out]
      have hen : bondEnd b ∉ dualBox (n - 1) := by
        rcases hes with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ hz_out; exact h2 ▸ hy_out]
      have hsm : bondStart b ∈ dualBox (M - 1) := by
        rcases hes with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ hy_in; exact h1 ▸ hz_in]
      have hem : bondEnd b ∈ dualBox (M - 1) := by
        rcases hes with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ hz_in; exact h2 ▸ hy_in]
      exact ih.trans (dualSide_single_edge hC_even (hno_inner hbg hsn hen hsm hem) hes)
  have hbdry_not_P : ∀ {c : Bond}, c ∈ bdryBonds M → c ∉ P := fun {c} hb hc => by
    have hp := mem_boxBonds.mp (dummyPath_sub_boxBonds hn hxT hxB hc)
    have hmb := mem_bdryBonds_iff (by omega : 1 ≤ M) |>.mp hb
    rw [mem_boxVerts] at hp
    rcases c with ⟨⟨i, j⟩, bv⟩
    cases bv <;> simp only [bondStart, bondEnd, Bool.false_eq_true, ↓reduceIte] at hp hmb <;> omega
  have hL_false : dualSide C_dum (-(n : ℤ) - 1, y_L) = false := by
    have hcb : dualCrossBond e_L ∈ bdryBonds M :=
      dualCrossBond_mem_bdryBonds (by omega) huLi huLo heL_end
    have hno : dualCrossBond e_L ∉ C_dum := not_mem_symmDiff_4
      (fun h => Bool.false_ne_true ((hdual e_L heL_g).symm.trans (hWT_ok _ h).1))
      (hbdry_not_P hcb)
      (fun h => Bool.false_ne_true ((hdual e_L heL_g).symm.trans (hWB_ok _ h).1))
      heL_not
    have hadj := dualSide_single_edge hC_even hno heL_end
    rw [hreach_ds hDL, hadj]
    exact dualSide_eq_false_of_not_dualBox hC_even (by omega) hC_sub huLo
  have hR_false : dualSide C_dum ((n : ℤ), y_R) = false := by
    have hcb : dualCrossBond e_R ∈ bdryBonds M :=
      dualCrossBond_mem_bdryBonds (by omega) huRi huRo heR_end
    have hno : dualCrossBond e_R ∉ C_dum := not_mem_symmDiff_4
      (fun h => Bool.false_ne_true ((hdual e_R heR_g).symm.trans (hWT_ok _ h).1))
      (hbdry_not_P hcb)
      (fun h => Bool.false_ne_true ((hdual e_R heR_g).symm.trans (hWB_ok _ h).1))
      heR_not
    have hadj := dualSide_single_edge hC_even hno heR_end
    rw [hreach_ds hDR, hadj]
    exact dualSide_eq_false_of_not_dualBox hC_even (by omega) hC_sub huRo
  have htouch : ∀ c : Bond, bondStart c ∈ boxVerts (n - 1) ∨ bondEnd c ∈ boxVerts (n - 1) →
      c ∉ W_T ∧ c ∉ W_B ∧ c ∉ Arc := fun c hc =>
    ⟨fun h => hc.elim (hWT_ok _ h).2.1 (hWT_ok _ h).2.2,
     fun h => hc.elim (hWB_ok _ h).2.1 (hWB_ok _ h).2.2,
     fun h => boxVerts_touch_not_bdryBonds hM hc (hArc_sub h)⟩
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hav := dummyPath_avoids_lr_step hn hxT hxB
  have hs1 : dualSide C_dum (-(n : ℤ) - 1, y_L) = dualSide C_dum (-(n : ℤ), y_L) := by
    conv_rhs => rw [show (-(n : ℤ)) = (-(n : ℤ) - 1) + 1 by omega]
    apply dualSide_horiz_step
    rw [show (-(n : ℤ) - 1 + 1, y_L) = (-(n : ℤ), y_L) from Prod.ext (by omega) rfl]
    have hdc : dualCrossBond ((-(n : ℤ) - 1, y_L), false) = ((-(n : ℤ), y_L), true) := by
      simp only [dualCrossBond, Bool.false_eq_true, ↓reduceIte]
      rw [Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨⟨by omega, rfl⟩, rfl⟩
    have hnot_arc : ((-(n : ℤ), y_L), true) ∉ Arc := fun h => by
      have hm := mem_bdryBonds_iff (by omega : 1 ≤ M) |>.mp (hArc_sub h)
      dsimp only at hm; omega
    exact not_mem_symmDiff_4
      (fun h => Bool.false_ne_true ((hdc ▸ hdual _ heL0).symm.trans (hWT_ok _ h).1))
      (hav.2.2.2.1 y_L)
      (fun h => Bool.false_ne_true ((hdc ▸ hdual _ heL0).symm.trans (hWB_ok _ h).1))
      hnot_arc
  have hs2 : dualSide C_dum (-(n : ℤ), y_L) = dualSide C_dum (-(n : ℤ), 0) := by
    refine dualSide_vert_seg hC_even fun j hj1 hj2 => ?_
    have hbd : bondEnd ((-(n : ℤ), j + 1), false) ∈ boxVerts (n - 1) := by
      rw [mem_boxVerts, hsub1]; simp only [bondEnd, Bool.false_eq_true, ↓reduceIte]; omega
    have ht := htouch _ (Or.inr hbd)
    exact not_mem_symmDiff_4 ht.1 (hav.1 (j + 1)) ht.2.1 ht.2.2
  have hs3 : dualSide C_dum (-(n : ℤ), 0) = dualSide C_dum (-1, 0) := by
    refine dualSide_horiz_seg fun i hi1 hi2 => ?_
    have hbd : bondStart ((i + 1, 0), true) ∈ boxVerts (n - 1) := by
      rw [mem_boxVerts, hsub1]; dsimp only [bondStart]; omega
    have ht := htouch _ (Or.inl hbd)
    exact not_mem_symmDiff_4 ht.1 (hav.2.2.1 (i + 1) (by omega)) ht.2.1 ht.2.2
  have hs4 : dualSide C_dum (-1, 0) = !(dualSide C_dum (0, 0)) := by
    apply dualSide_cross_flip (x := -1) (y := 0)
    rw [show ((-1 + 1 : ℤ), (0 : ℤ)) = (0, 0) by norm_num]
    have h0_in : (0, 0) ∈ boxVerts (n - 1) := origin_mem_boxVerts (n - 1)
    have ht := htouch ((0, 0), true) (Or.inl h0_in)
    have hmemP := origin_vert_mem_dummyPath hn x_T x_B
    refine Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_symmDiff.mpr
      (Or.inl ⟨Finset.mem_symmDiff.mpr (Or.inr ⟨hmemP, ht.1⟩), ht.2.1⟩), ht.2.2⟩)
  have hs5 : dualSide C_dum (0, 0) = dualSide C_dum ((n : ℤ) - 1, 0) := by
    refine dualSide_horiz_seg fun i hi1 hi2 => ?_
    have hbd : bondStart ((i + 1, 0), true) ∈ boxVerts (n - 1) := by
      rw [mem_boxVerts, hsub1]; dsimp only [bondStart]; omega
    have ht := htouch _ (Or.inl hbd)
    exact not_mem_symmDiff_4 ht.1 (hav.2.2.1 (i + 1) (by omega)) ht.2.1 ht.2.2
  have hs6 : dualSide C_dum ((n : ℤ) - 1, 0) = dualSide C_dum ((n : ℤ) - 1, y_R) := by
    refine dualSide_vert_seg hC_even fun j hj1 hj2 => ?_
    have hbd : bondStart (((n : ℤ) - 1, j + 1), false) ∈ boxVerts (n - 1) := by
      rw [mem_boxVerts, hsub1]; dsimp only [bondStart]; omega
    have ht := htouch _ (Or.inl hbd)
    exact not_mem_symmDiff_4 ht.1 (hav.2.1 (j + 1)) ht.2.1 ht.2.2
  have hs7 : dualSide C_dum ((n : ℤ) - 1, y_R) = dualSide C_dum ((n : ℤ), y_R) := by
    conv_rhs => rw [show (n : ℤ) = ((n : ℤ) - 1) + 1 by omega]
    apply dualSide_horiz_step
    rw [show (((n : ℤ) - 1 + 1, y_R)) = ((n : ℤ), y_R) from Prod.ext (by omega) rfl]
    have hdc : dualCrossBond (((n : ℤ) - 1, y_R), false) = (((n : ℤ), y_R), true) := by
      simp only [dualCrossBond, Bool.false_eq_true, ↓reduceIte]
      rw [Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨⟨by omega, rfl⟩, rfl⟩
    have hnot_arc : (((n : ℤ), y_R), true) ∉ Arc := fun h => by
      have hm := mem_bdryBonds_iff (by omega : 1 ≤ M) |>.mp (hArc_sub h)
      dsimp only at hm; omega
    exact not_mem_symmDiff_4
      (fun h => Bool.false_ne_true ((hdc ▸ hdual _ heR0).symm.trans (hWT_ok _ h).1))
      (hav.2.2.2.2 y_R)
      (fun h => Bool.false_ne_true ((hdc ▸ hdual _ heR0).symm.trans (hWB_ok _ h).1))
      hnot_arc
  have hchain : dualSide C_dum (-(n : ℤ) - 1, y_L) = !(dualSide C_dum ((n : ℤ), y_R)) := by
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  rw [hL_false, hR_false] at hchain
  exact Bool.false_ne_true hchain

lemma prob_infOrigin_eq_zero {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) :
    μ {ω : Config | InfCluster (bondCfg ω) (0, 0)} = 0 := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  by_contra hpos_ne
  have hpos : 0 < μ {ω : Config | InfCluster (bondCfg ω) (0, 0)} :=
    pos_iff_ne_zero.mpr hpos_ne
  let E_any : Set Config := {ω : Config | ∃ u : Coord, InfCluster (bondCfg ω) u}
  have hm_any : MeasurableSet E_any := by
    have heq : E_any = ⋃ u : Coord, {ω : Config | InfCluster (bondCfg ω) u} := by
      ext ω; simp [E_any]
    rw [heq]
    exact MeasurableSet.iUnion measurableSet_infCluster
  have htrans_any : ∀ dx dy : ℤ, transCfg dx dy ⁻¹' E_any = E_any := fun dx dy => by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_any]
    constructor
    · rintro ⟨u, hu⟩
      dsimp only [InfCluster] at hu
      rw [infOn_transCfg] at hu
      exact ⟨(u.1 + dx, u.2 + dy), hu⟩
    · rintro ⟨v, hv⟩
      refine ⟨(v.1 - dx, v.2 - dy), ?_⟩
      dsimp only [InfCluster] at hv ⊢
      rw [infOn_transCfg]
      simpa [Prod.ext_iff] using hv
  have hpos_any : 0 < μ E_any := lt_of_lt_of_le hpos
    (measure_mono fun ω h0 => ⟨(0, 0), h0⟩)
  have hone : μ E_any = 1 :=
    (zero_one_of_trans_invariant hμ hm_any (fun dx => htrans_any dx 0)).resolve_left hpos_any.ne'
  let E_box : ℕ → Set Config := fun k =>
    {ω : Config | ∃ u ∈ boxVerts (k + 1), InfCluster (bondCfg ω) u}
  have hm_box : ∀ k, MeasurableSet (E_box k) := fun k => by
    have heq : E_box k = ⋃ u ∈ boxVerts (k + 1), {ω : Config | InfCluster (bondCfg ω) u} := by
      ext ω; simp [E_box]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun u _ => measurableSet_infCluster u
  have hun_box : E_any = ⋃ k : ℕ, E_box k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E_any, E_box]
    constructor
    · rintro ⟨⟨x, y⟩, hxy⟩
      refine ⟨max x.natAbs y.natAbs, (x, y), ?_, hxy⟩
      rw [mem_boxVerts]; omega
    · rintro ⟨_, u, _, hu⟩; exact ⟨u, hu⟩
  have hmon_box : Monotone E_box := fun a b hab ω ⟨u, hu, hinf⟩ =>
    ⟨u, boxVerts_mono (Nat.add_le_add_right hab 1) hu, hinf⟩
  have hsup1 : ⨆ k : ℕ, μ (E_box k) = 1 := by
    rw [← hmon_box.measure_iUnion, ← hun_box, hone]
  have hlt1 : ENNReal.ofReal (1 - 1 / 4096) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  obtain ⟨k₀, hk₀⟩ := lt_iSup_iff.mp (hsup1.symm ▸ hlt1)
  let n := k₀ + 2
  have hn : 2 ≤ n := by omega
  have hbox_sub : n - 1 = k₀ + 1 := by omega
  have hcomp_primal : μ {ω : Config | ∀ u ∈ boxVerts (n - 1), ¬ InfCluster (bondCfg ω) u} <
      ENNReal.ofReal (1 / 4096) := by
    have hcm : {ω : Config | ∀ u ∈ boxVerts (n - 1), ¬ InfCluster (bondCfg ω) u} =
        (E_box k₀)ᶜ := by
      ext ω; simp [E_box, hbox_sub]
    rw [hcm, measure_compl (hm_box k₀) (measure_ne_top μ _), measure_univ]
    have hb_le : μ (E_box k₀) ≤ 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ _)
    by_contra hge
    rw [not_lt] at hge
    have hadd : ENNReal.ofReal (1 / 4096) + μ (E_box k₀) ≤
        (1 - μ (E_box k₀)) + μ (E_box k₀) := add_le_add hge le_rfl
    rw [tsub_add_cancel_of_le hb_le] at hadd
    have h1 : (1 : ENNReal) = ENNReal.ofReal (1 / 4096) + ENNReal.ofReal (1 - 1 / 4096) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hstrict : (1 : ENNReal) < ENNReal.ofReal (1 / 4096) + μ (E_box k₀) := by
      rw [h1]
      exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hk₀
    exact lt_irrefl 1 (lt_of_lt_of_le hstrict hadd)
  have hcomp_dual : μ {ω : Config | ∀ u ∈ dualBox (n - 1), ¬ InfCluster (bondCfg ω) u} <
      ENNReal.ofReal (1 / 4096) := by
    refine lt_of_le_of_lt (measure_mono ?_) hcomp_primal
    intro ω hall u hu
    exact hall u (boxVerts_sub_dualBox (n - 1) hu)
  have hPT := primal_faces_fkg_ge hμ (by omega) hcomp_primal 0
  have hPB := primal_faces_fkg_ge hμ (by omega) hcomp_primal 2
  have hDL_0 := dual_faces_fkg_ge hμ (by omega) hcomp_dual 1
  have hDR_0 := dual_faces_fkg_ge hμ (by omega) hcomp_dual 3
  have hdual_pull : ∀ k : Fin 4,
      μ {ω : Config | ¬ HitOnBox (dualBox (n - 1)) (bondCfg (dualShiftCfg ω)) (dualFace n k)} =
        μ {ω : Config | ¬ HitOnBox (dualBox (n - 1)) (bondCfg ω) (dualFace n k)} := by
    intro k
    have hm : MeasurableSet
        {ω : Config | ¬ HitOnBox (dualBox (n - 1)) (bondCfg ω) (dualFace n k)} :=
      (measurableSet_hitOnBox (B := dualBox (n - 1))
        (dualFace_sub_boxBonds (by omega : 1 ≤ n) k)).compl
    have hm_d : Measurable dualShiftCfg := measurable_mapCfg _ _
    have hmap := congrArg (fun ν => ν {ω | ¬ HitOnBox (dualBox (n - 1)) (bondCfg ω) (dualFace n k)})
      (map_config_eq_self hμ dualSiteEquiv (Equiv.refl (Fin 3)) rfl)
    change (μ.map dualShiftCfg) {ω | ¬ HitOnBox (dualBox (n - 1)) (bondCfg ω) (dualFace n k)} =
      μ {ω | ¬ HitOnBox (dualBox (n - 1)) (bondCfg ω) (dualFace n k)} at hmap
    rw [Measure.map_apply hm_d hm] at hmap
    exact hmap
  have hDL : μ {ω | ¬ HitOnBox (dualBox (n - 1)) (bondCfg (dualShiftCfg ω)) (dualFace n 1)} ≤
      ENNReal.ofReal (1 / 8) := by
    rw [hdual_pull 1]; exact hDL_0
  have hDR : μ {ω | ¬ HitOnBox (dualBox (n - 1)) (bondCfg (dualShiftCfg ω)) (dualFace n 3)} ≤
      ENNReal.ofReal (1 / 8) := by
    rw [hdual_pull 3]; exact hDR_0
  let B₁ := {ω : Config | ¬ HitOnBox (boxVerts (n - 1)) (bondCfg ω) (topRad n)}
  let B₂ := {ω : Config | ¬ HitOnBox (boxVerts (n - 1)) (bondCfg ω) (botRad n)}
  let B₃ := {ω : Config | ¬ HitOnBox (dualBox (n - 1)) (bondCfg (dualShiftCfg ω)) (dualLeftRad n)}
  let B₄ := {ω : Config | ¬ HitOnBox (dualBox (n - 1)) (bondCfg (dualShiftCfg ω)) (dualRightRad n)}
  let B₅ := {ω : Config | AtLeastTwoInf (bondCfg ω)}
  let B₆ := {ω : Config | AtLeastTwoInf (bondCfg (dualShiftCfg ω))}
  let B₇ := {ω : Config | ¬ ∀ v : Coord, ω v ≠ 0}
  have hb5 : μ B₅ = 0 := prob_atLeastTwoInf_eq_zero hμ
  have hb6 : μ B₆ = 0 := prob_atLeastTwoInf_dual_eq_zero hμ
  have hb7 : μ B₇ = 0 := ae_iff.mp (ae_nonzero hμ)
  let B_all := B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇
  have hB_le : μ B_all ≤ ENNReal.ofReal (1 / 2) := by
    have h4 : ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) +
        ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    calc μ B_all
        ≤ μ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) + μ B₇ := measure_union_le _ _
      _ = μ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) := by rw [hb7, add_zero]
      _ ≤ μ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) + μ B₆ := measure_union_le _ _
      _ = μ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) := by rw [hb6, add_zero]
      _ ≤ μ (B₁ ∪ B₂ ∪ B₃ ∪ B₄) + μ B₅ := measure_union_le _ _
      _ = μ (B₁ ∪ B₂ ∪ B₃ ∪ B₄) := by rw [hb5, add_zero]
      _ ≤ μ (B₁ ∪ B₂ ∪ B₃) + μ B₄ := measure_union_le _ _
      _ ≤ (μ (B₁ ∪ B₂) + μ B₃) + μ B₄ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ((μ B₁ + μ B₂) + μ B₃) + μ B₄ := by
          gcongr; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) +
            ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by
          gcongr; exacts [hPT, hPB, hDL, hDR]
      _ = ENNReal.ofReal (1 / 2) := h4
  have hne : (B_allᶜ).Nonempty := by
    by_contra hem
    have hem' : B_allᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
    have huniv : B_all = Set.univ := by rw [← compl_compl B_all, hem', Set.compl_empty]
    have huniv' : μ B_all = 1 := huniv ▸ measure_univ
    rw [huniv'] at hB_le
    have hlt : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    exact not_lt_of_ge hB_le hlt
  obtain ⟨ω, hω⟩ := hne
  have h1 : HitOnBox (boxVerts (n - 1)) (bondCfg ω) (topRad n) := by
    by_contra hc; exact hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))))
  have h2 : HitOnBox (boxVerts (n - 1)) (bondCfg ω) (botRad n) := by
    by_contra hc; exact hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
  have h3 : HitOnBox (dualBox (n - 1)) (bondCfg (dualShiftCfg ω)) (dualLeftRad n) := by
    by_contra hc; exact hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
  have h4 : HitOnBox (dualBox (n - 1)) (bondCfg (dualShiftCfg ω)) (dualRightRad n) := by
    by_contra hc; exact hω (Or.inl (Or.inl (Or.inl (Or.inr hc))))
  have h5 : ¬ AtLeastTwoInf (bondCfg ω) := fun hc => hω (Or.inl (Or.inl (Or.inr hc)))
  have h6 : ¬ AtLeastTwoInf (bondCfg (dualShiftCfg ω)) := fun hc => hω (Or.inl (Or.inr hc))
  have h7 : ∀ v : Coord, ω v ≠ 0 := by
    by_contra hc; exact hω (Or.inr hc)
  let g := bondCfg ω
  let g_d := bondCfg (dualShiftCfg ω)
  have hdual : ∀ b : Bond, g_d b = true → g (dualCrossBond b) = false := by
    intro b hb
    simp only [g_d, bondCfg, decide_eq_true_iff, isOpenPrimal_dualShiftCfg ω h7] at hb
    simp only [g, bondCfg, decide_eq_false_iff_not]
    exact hb
  rcases h1 with ⟨e_T, heT_mem, heT_g, hT_inf⟩
  rcases mem_topRad.mp heT_mem with ⟨x_T, hxT1, hxT2, rfl⟩
  rcases h2 with ⟨e_B, heB_mem, heB_g, hB_inf⟩
  rcases mem_botRad.mp heB_mem with ⟨x_B, hxB1, hxB2, rfl⟩
  rcases h3 with ⟨e_L0, heL0_mem, heL0_g, hL_inf⟩
  rcases mem_dualLeftRad.mp heL0_mem with ⟨y_L, hyL1, hyL2, rfl⟩
  rcases h4 with ⟨e_R0, heR0_mem, heR0_g, hR_inf⟩
  rcases mem_dualRightRad.mp heR0_mem with ⟨y_R, hyR1, hyR2, rfl⟩
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have ht0_eq : outVert (boxVerts (n - 1)) ((x_T, (n : ℤ) - 1), true) = (x_T, (n : ℤ)) := by
    have hin : bondStart ((x_T, (n : ℤ) - 1), true) ∈ boxVerts (n - 1) := by
      rw [mem_boxVerts, hsub1]; dsimp only [bondStart]; omega
    simp only [outVert, hin, ↓reduceIte, bondEnd]
    exact Prod.ext rfl (by omega)
  have hb0_eq : outVert (boxVerts (n - 1)) ((x_B, -(n : ℤ)), true) = (x_B, -(n : ℤ)) := by
    have hout : bondStart ((x_B, -(n : ℤ)), true) ∉ boxVerts (n - 1) := by
      rw [mem_boxVerts, hsub1]; dsimp only [bondStart]; omega
    dsimp only [outVert]
    split_ifs
    rfl
  have hl0_eq : outVert (dualBox (n - 1)) ((-(n : ℤ) - 1, y_L), false) =
      (-(n : ℤ) - 1, y_L) := by
    have hout : bondStart ((-(n : ℤ) - 1, y_L), false) ∉ dualBox (n - 1) := by
      rw [mem_dualBox, hsub1]; dsimp only [bondStart]; omega
    dsimp only [outVert]
    split_ifs
    rfl
  have hr0_eq : outVert (dualBox (n - 1)) (((n : ℤ) - 1, y_R), false) = ((n : ℤ), y_R) := by
    have hin : bondStart (((n : ℤ) - 1, y_R), false) ∈ dualBox (n - 1) := by
      rw [mem_dualBox, hsub1]; dsimp only [bondStart]; omega
    dsimp only [outVert]
    split_ifs
    simp only [bondEnd, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext (by omega) rfl
  rw [ht0_eq] at hT_inf
  rw [hb0_eq] at hB_inf
  rw [hl0_eq] at hL_inf
  rw [hr0_eq] at hR_inf
  have hT_c : InfCluster g (x_T, (n : ℤ)) := infOn_mono_allowed (fun _ _ => trivial) hT_inf
  have hB_c : InfCluster g (x_B, -(n : ℤ)) := infOn_mono_allowed (fun _ _ => trivial) hB_inf
  have hL_c : InfCluster g_d (-(n : ℤ) - 1, y_L) := infOn_mono_allowed (fun _ _ => trivial) hL_inf
  have hR_c : InfCluster g_d ((n : ℤ), y_R) := infOn_mono_allowed (fun _ _ => trivial) hR_inf
  have hTB_conn : Connected g (x_T, (n : ℤ)) (x_B, -(n : ℤ)) := by
    by_contra hnc; exact h5 ⟨(x_T, n), (x_B, -n), hT_c, hB_c, hnc⟩
  have hLR_conn : Connected g_d (-(n : ℤ) - 1, y_L) ((n : ℤ), y_R) := by
    by_contra hnc; exact h6 ⟨(-(n : ℤ) - 1, y_L), (n, y_R), hL_c, hR_c, hnc⟩
  obtain ⟨R_TB, hTB_box⟩ := (reachOn_iff_exists_reachInBox g (fun _ => True) _ _).mp hTB_conn
  obtain ⟨R_LR, hLR_box⟩ := (reachOn_iff_exists_reachInBox g_d (fun _ => True) _ _).mp hLR_conn
  let M := max (max n R_TB) R_LR + 2
  have hM2 : 2 ≤ M := by omega
  have hMn2 : n + 2 ≤ M := by omega
  have hR_TB_le : R_TB ≤ M := by omega
  have hR_LR_le : R_LR ≤ M - 1 := by omega
  have hWTB_conn : ReachOn g (fun z => z ∈ boxVerts M) (x_T, (n : ℤ)) (x_B, -(n : ℤ)) :=
    hTB_box.mono_allowed (fun z hz => boxVerts_mono hR_TB_le hz.2)
  have hl0_M : (-(n : ℤ) - 1, y_L) ∈ dualBox (M - 1) := by
    rw [mem_dualBox]; omega
  have hr0_M : ((n : ℤ), y_R) ∈ dualBox (M - 1) := by
    rw [mem_dualBox]; omega
  have hWLR_conn : ReachOn g_d (fun z => z ∈ dualBox (M - 1))
      (-(n : ℤ) - 1, y_L) ((n : ℤ), y_R) :=
    hLR_box.mono_allowed (fun z hz =>
      dualBox_mono hR_LR_le (boxVerts_sub_dualBox R_LR hz.2))
  have ht0_M : (x_T, (n : ℤ)) ∈ boxVerts M := by rw [mem_boxVerts]; omega
  have hb0_M : (x_B, -(n : ℤ)) ∈ boxVerts M := by rw [mem_boxVerts]; omega
  obtain ⟨v_T, hvT_bd, hvT_r⟩ := (infOn_iff_forall_hitsBdry g (fun z => z ∉ boxVerts (n - 1))
    (x_T, (n : ℤ))).mp hT_inf M ht0_M
  obtain ⟨v_B, hvB_bd, hvB_r⟩ := (infOn_iff_forall_hitsBdry g (fun z => z ∉ boxVerts (n - 1))
    (x_B, -(n : ℤ))).mp hB_inf M hb0_M
  obtain ⟨W_T, hWT_ok, hWT_end⟩ := reachOn_exists_oddEndpoints hvT_r
  obtain ⟨W_TB, hWTB_ok, hWTB_end⟩ := reachOn_exists_oddEndpoints hWTB_conn
  obtain ⟨W_B, hWB_ok, hWB_end⟩ := reachOn_exists_oddEndpoints hvB_r
  have hWT_sub : W_T ⊆ boxBonds M := fun c hc => mem_boxBonds.mpr
    ⟨(hWT_ok c hc).2.1.2, (hWT_ok c hc).2.2.2⟩
  have hWTB_sub : W_TB ⊆ boxBonds M := fun c hc => mem_boxBonds.mpr
    ⟨(hWTB_ok c hc).2.1, (hWTB_ok c hc).2.2⟩
  have hWB_sub : W_B ⊆ boxBonds M := fun c hc => mem_boxBonds.mpr
    ⟨(hWB_ok c hc).2.1.2, (hWB_ok c hc).2.2.2⟩
  have hwL_ex : ∃ w ∉ dualBox (M - 1),
      ReachOn g_d (fun z => z ∉ dualBox (n - 1)) (-(n : ℤ) - 1, y_L) w := by
    have hn_sub : ¬ {w | ReachOn g_d (fun z => z ∉ dualBox (n - 1)) (-(n : ℤ) - 1, y_L) w} ⊆
        (dualBox (M - 1) : Set Coord) := fun hs =>
      hL_inf ((dualBox (M - 1)).finite_toSet.subset hs)
    obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp hn_sub
    exact ⟨w, hw2, hw1⟩
  have hwR_ex : ∃ w ∉ dualBox (M - 1),
      ReachOn g_d (fun z => z ∉ dualBox (n - 1)) ((n : ℤ), y_R) w := by
    have hn_sub : ¬ {w | ReachOn g_d (fun z => z ∉ dualBox (n - 1)) ((n : ℤ), y_R) w} ⊆
        (dualBox (M - 1) : Set Coord) := fun hs =>
      hR_inf ((dualBox (M - 1)).finite_toSet.subset hs)
    obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp hn_sub
    exact ⟨w, hw2, hw1⟩
  obtain ⟨w_L, hwL_out, hwL_r⟩ := hwL_ex
  obtain ⟨w_R, hwR_out, hwR_r⟩ := hwR_ex
  obtain ⟨u_L_in, huLi, u_L_out, huLo, e_L, heL_g, heL_end, hDL⟩ :=
    reach_first_exit_dualBox hwL_r hl0_M hwL_out
  obtain ⟨u_R_in, huRi, u_R_out, huRo, e_R, heR_g, heR_end, hDR⟩ :=
    reach_first_exit_dualBox hwR_r hr0_M hwR_out
  obtain ⟨Arc₁, Arc₂, hdisj, hun, hA1_end, hA2_end⟩ :=
    bdryBonds_arc_decomp (by omega : 1 ≤ M) hvT_bd hvB_bd
  have hA1_sub : Arc₁ ⊆ bdryBonds M := by
    intro c hc; rw [← hun]; exact Finset.mem_union_left _ hc
  have hA2_sub : Arc₂ ⊆ bdryBonds M := by
    intro c hc; rw [← hun]; exact Finset.mem_union_right _ hc
  have hL_bd : dualCrossBond e_L ∈ bdryBonds M :=
    dualCrossBond_mem_bdryBonds hM2 huLi huLo heL_end
  have hR_bd : dualCrossBond e_R ∈ bdryBonds M :=
    dualCrossBond_mem_bdryBonds hM2 huRi huRo heR_end
  have hDL' : ReachOn g_d (fun z => z ∈ dualBox (M - 1)) (-(n : ℤ) - 1, y_L) u_L_in :=
    hDL.mono_allowed (fun _ hz => hz.2)
  have hDR' : ReachOn g_d (fun z => z ∈ dualBox (M - 1)) ((n : ℤ), y_R) u_R_in :=
    hDR.mono_allowed (fun _ hz => hz.2)
  by_cases hL1 : dualCrossBond e_L ∈ Arc₁ <;> by_cases hR1 : dualCrossBond e_R ∈ Arc₁
  · exact zhang_same_arc hn hMn2 ⟨hxT1, hxT2⟩ ⟨hxB1, hxB2⟩ ⟨hyL1, hyL2⟩ ⟨hyR1, hyR2⟩
      hWT_sub hWB_sub hA2_sub hWT_end hWB_end hA2_end
      (fun c hc => ⟨(hWT_ok c hc).1, (hWT_ok c hc).2.1.1, (hWT_ok c hc).2.2.1⟩)
      (fun c hc => ⟨(hWB_ok c hc).1, (hWB_ok c hc).2.1.1, (hWB_ok c hc).2.2.1⟩)
      hdual heL0_g heR0_g hDL hDR huLi huLo huRi huRo heL_g heL_end heR_g heR_end
      (Finset.disjoint_left.mp hdisj hL1) (Finset.disjoint_left.mp hdisj hR1)
  · have hR2 : dualCrossBond e_R ∈ Arc₂ := by
      rw [← hun] at hR_bd; exact (Finset.mem_union.mp hR_bd).resolve_left hR1
    exact zhang_opp_arc hM2 hl0_M hWT_sub hWTB_sub hWB_sub hA1_sub hA2_sub hdisj hun
      hWT_end hWTB_end hWB_end hA1_end hA2_end
      (fun c hc => (hWT_ok c hc).1) (fun c hc => (hWTB_ok c hc).1)
      (fun c hc => (hWB_ok c hc).1) hdual hDL' hWLR_conn hDR' huLo huRo
      heL_g heL_end heR_g heR_end (Finset.disjoint_left.mp hdisj hL1) hR1
  · have hL2 : dualCrossBond e_L ∈ Arc₂ := by
      rw [← hun] at hL_bd; exact (Finset.mem_union.mp hL_bd).resolve_left hL1
    exact zhang_opp_arc hM2 hl0_M hWT_sub hWTB_sub hWB_sub hA2_sub hA1_sub hdisj.symm
      (Finset.union_comm Arc₁ Arc₂ ▸ hun) hWT_end hWTB_end hWB_end hA2_end hA1_end
      (fun c hc => (hWT_ok c hc).1) (fun c hc => (hWTB_ok c hc).1)
      (fun c hc => (hWB_ok c hc).1) hdual hDL' hWLR_conn hDR' huLo huRo
      heL_g heL_end heR_g heR_end hL1 (Finset.disjoint_left.mp hdisj hR1)
  · exact zhang_same_arc hn hMn2 ⟨hxT1, hxT2⟩ ⟨hxB1, hxB2⟩ ⟨hyL1, hyL2⟩ ⟨hyR1, hyR2⟩
      hWT_sub hWB_sub hA1_sub hWT_end hWB_end hA1_end
      (fun c hc => ⟨(hWT_ok c hc).1, (hWT_ok c hc).2.1.1, (hWT_ok c hc).2.2.1⟩)
      (fun c hc => ⟨(hWB_ok c hc).1, (hWB_ok c hc).2.1.1, (hWB_ok c hc).2.2.1⟩)
      hdual heL0_g heR0_g hDL hDR huLi huLo huRi huRo heL_g heL_end heR_g heR_end hL1 hR1

lemma prob_infCluster_eq_zero {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ)
    (u : Coord) : μ {ω : Config | InfCluster (bondCfg ω) u} = 0 := by
  have hm := measurableSet_infCluster (0, 0)
  have hm_t : Measurable (transCfg u.1 u.2) := measurable_mapCfg _ _
  have hmap := congrArg (fun ν => ν {ω : Config | InfCluster (bondCfg ω) (0, 0)})
    (map_config_eq_self hμ (transSiteEquiv u.1 u.2) (Equiv.refl (Fin 3)) rfl)
  change (μ.map (transCfg u.1 u.2)) {ω : Config | InfCluster (bondCfg ω) (0, 0)} =
    μ {ω : Config | InfCluster (bondCfg ω) (0, 0)} at hmap
  rw [Measure.map_apply hm_t hm, prob_infOrigin_eq_zero hμ] at hmap
  have heq : transCfg u.1 u.2 ⁻¹' {ω : Config | InfCluster (bondCfg ω) (0, 0)} =
      {ω : Config | InfCluster (bondCfg ω) u} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change InfOn (bondCfg (transCfg u.1 u.2 ω)) (fun _ => True) (0, 0) ↔
      InfOn (bondCfg ω) (fun _ => True) u
    rw [infOn_transCfg u.1 u.2 ω (0, 0)]
    simp
  rwa [heq] at hmap

lemma ae_all_comp_finite {μ : Measure Config} (hμ : IsMirrorLaw (1 / 2) μ) :
    ∀ᵐ ω ∂μ, ∀ u : Coord, {w : Coord | Reach ω u w}.Finite := by
  rw [ae_iff]
  have hsub : {ω : Config | ¬ ∀ u : Coord, {w : Coord | Reach ω u w}.Finite} =
      ⋃ u : Coord, {ω : Config | InfCluster (bondCfg ω) u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, not_forall, InfCluster, InfOn,
      Set.not_finite]
    refine exists_congr fun u => ?_
    have heq : {w : Coord | Reach ω u w} =
        {w : Coord | ReachOn (bondCfg ω) (fun _ => True) u w} := by
      ext w; exact reach_iff_reachOn ω u w
    rw [heq]
  rw [hsub, measure_iUnion_null_iff]
  exact prob_infCluster_eq_zero hμ

theorem fully_occupied :
    Boundless.Problems.Curated.LorentzMirrorModel.FullyOccupied := by
  intro μ hμ
  filter_upwards [ae_nonzero hμ, ae_all_comp_finite hμ] with ω hnz hfin
  exact allTrajectoriesFinite_of_finite_comp ω hnz hfin

end ZhangContradiction

end ZhangSelfDuality

end LMMFullyOccupiedProof

theorem BR.solution : Boundless.Problems.Curated.LorentzMirrorModel.FullyOccupied :=
  LMMFullyOccupiedProof.fully_occupied
