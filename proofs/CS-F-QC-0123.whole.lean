import Boundless.Problems.Curated.Are2nTGatesNecessaryForAnInformationallyCom
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace TDopedICRefutation

open scoped BigOperators Matrix
open Boundless.Problems.Curated.TDopedInformationalCompletenessTCount

/-!
### Part 1: Symplectic Averaging over `F_2^{2t}`
-/

abbrev Vec (t : ℕ) := (Fin t → ZMod 2) × (Fin t → ZMod 2)

def symp {t : ℕ} (a b : Vec t) : ZMod 2 :=
  ∑ i : Fin t, (a.1 i * b.2 i + a.2 i * b.1 i)

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma symp_self {t : ℕ} (a : Vec t) : symp a a = 0 := by
  unfold symp
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm (a.2 i) (a.1 i)]
  exact zmod2_add_self _

lemma symp_comm {t : ℕ} (a b : Vec t) : symp a b = symp b a := by
  unfold symp
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma symp_add_left {t : ℕ} (a b c : Vec t) : symp (a + b) c = symp a c + symp b c := by
  unfold symp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma symp_add_right {t : ℕ} (a b c : Vec t) : symp a (b + c) = symp a b + symp a c := by
  rw [symp_comm, symp_add_left, symp_comm b, symp_comm c]

lemma symp_smul_left {t : ℕ} (r : ZMod 2) (a b : Vec t) : symp (r • a) b = r * symp a b := by
  unfold symp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

lemma symp_smul_right {t : ℕ} (r : ZMod 2) (a b : Vec t) : symp a (r • b) = r * symp a b := by
  rw [symp_comm, symp_smul_left, symp_comm]

lemma symp_zero_left {t : ℕ} (b : Vec t) : symp 0 b = 0 := by
  simp [symp]

lemma symp_zero_right {t : ℕ} (a : Vec t) : symp a 0 = 0 := by
  simp [symp]

lemma symp_nondeg_univ {t : ℕ} (x : Vec t) (h : ∀ y : Vec t, symp x y = 0) : x = 0 := by
  ext i
  · have h1 := h (0, Pi.single i 1)
    simp only [symp, Pi.zero_apply, mul_zero, add_zero] at h1
    have h2 : ∑ j : Fin t, x.1 j * Pi.single (M := fun _ => ZMod 2) i 1 j = x.1 i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h2] at h1
    exact h1
  · have h1 := h (Pi.single i 1, 0)
    simp only [symp, Pi.zero_apply, mul_zero, zero_add] at h1
    have h2 : ∑ j : Fin t, x.2 j * Pi.single (M := fun _ => ZMod 2) i 1 j = x.2 i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h2] at h1
    exact h1

def IsGood {t : ℕ} (v : Vec t) : Prop :=
  ∀ i : Fin t, v.2 i = 1 → v.1 i = 1

instance {t : ℕ} (v : Vec t) : Decidable (IsGood v) := by
  unfold IsGood
  infer_instance

lemma card_vec (t : ℕ) : Fintype.card (Vec t) = 4 ^ t := by
  simp only [Vec, Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : (2 : ℕ) ^ t * 2 ^ t = 4 ^ t := by
    rw [← mul_pow]; norm_num
  exact h4

lemma card_good (t : ℕ) : (Finset.univ.filter (IsGood (t := t))).card = 3 ^ t := by
  let S1 := {p : ZMod 2 × ZMod 2 // p.2 = 1 → p.1 = 1}
  have hS1 : Fintype.card S1 = 3 := by decide
  let e : {v : Vec t // IsGood v} ≃ (Fin t → S1) :=
    { toFun := fun v i => ⟨(v.1.1 i, v.1.2 i), v.2 i⟩
      invFun := fun f => ⟨(fun i => (f i).1.1, fun i => (f i).1.2), fun i => (f i).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simp [hS1]

lemma card_bad (t : ℕ) : (Finset.univ.filter (fun v : Vec t => ¬ IsGood v)).card = 4 ^ t - 3 ^ t := by
  have hsum : (Finset.univ.filter (IsGood (t := t))).card +
      (Finset.univ.filter (fun v : Vec t => ¬ IsGood v)).card = Fintype.card (Vec t) := by
    calc (Finset.univ.filter (IsGood (t := t))).card +
          (Finset.univ.filter (fun v : Vec t => ¬ IsGood v)).card
        = ∑ v : Vec t, ((if IsGood v then 1 else 0) + (if ¬ IsGood v then 1 else 0)) := by
          simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      _ = ∑ _v : Vec t, 1 := Finset.sum_congr rfl (fun v _ => by by_cases hv : IsGood v <;> simp [hv])
      _ = Fintype.card (Vec t) := by simp
  rw [card_good, card_vec] at hsum
  omega

def zSign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

lemma zSign_zero : zSign 0 = 1 := rfl
lemma zSign_one : zSign 1 = -1 := rfl

lemma zSign_add (a b : ZMod 2) : zSign (a + b) = zSign a * zSign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma two_mul_ite_eq_zero (a : ZMod 2) :
    (2 : ℤ) * (if a = 0 then 1 else 0) = 1 + zSign a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

lemma int_cauchy_schwarz {α : Type*} (S : Finset α) (f : α → ℤ) :
    (∑ u ∈ S, f u) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 =
      2 * ((S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2) - 2 * (∑ u ∈ S, f u) ^ 2 := by
    have h1 : ∀ u v : α, (f u - f v) ^ 2 = (f u) ^ 2 - 2 * (f u * f v) + (f v) ^ 2 := by
      intro u v; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcross : ∑ u ∈ S, ∑ v ∈ S, 2 * (f u * f v) = 2 * (∑ u ∈ S, f u) ^ 2 := by
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hfirst : ∑ u ∈ S, (S.card : ℤ) * (f u) ^ 2 = (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hcross, hfirst]
    ring
  linarith

def recBound (t : ℕ) : ℕ → ℕ
  | 0 => 4 ^ t - 3 ^ t
  | k + 1 =>
    let s := recBound t k
    (s * s + (2 ^ (t - k) - 2) * s) / (4 * (4 ^ (t - k) - 1))

lemma recBound_73_36 : recBound 73 36 = 0 := by rfl

section ClassicalSymp

open scoped Classical

lemma sum_zSign_symp {t : ℕ} (H : Submodule (ZMod 2) (Vec t))
    (hnd : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0) (x : H) :
    ∑ z : H, zSign (symp z.1 x.1) = if x = 0 then (Fintype.card H : ℤ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [symp_zero_right, zSign_zero]
  · have hne : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
    have hex : ∃ z0 ∈ H, symp z0 x.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (hnd x.1 x.2 (fun y hy => by rw [symp_comm]; exact hall y hy))
    rcases hex with ⟨z0, hz0H, hz0ne⟩
    have hz01 : symp z0 x.1 = 1 :=
      (zmod2_eq_zero_or_one (symp z0 x.1)).resolve_left hz0ne
    let z0' : H := ⟨z0, hz0H⟩
    have hshift : ∑ z : H, zSign (symp z.1 x.1) = ∑ z : H, zSign (symp (z + z0').1 x.1) := by
      exact (Equiv.sum_comp (Equiv.addRight z0') (fun z : H => zSign (symp z.1 x.1))).symm
    have hneg : ∑ z : H, zSign (symp (z + z0').1 x.1) = - ∑ z : H, zSign (symp z.1 x.1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z _
      change zSign (symp (z.1 + z0) x.1) = -zSign (symp z.1 x.1)
      rw [symp_add_left, zSign_add, hz01, zSign_one]
      ring
    linarith

lemma quad_symp_bound {t : ℕ} (H : Submodule (ZMod 2) (Vec t))
    (hnd : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0)
    (m : ℕ) (hcard : Fintype.card H = 4 ^ m) (S : Finset H) :
    ∑ u ∈ S, ∑ w ∈ S, zSign (symp u.1 w.1) ≤ (2 ^ m : ℤ) * (S.card : ℤ) := by
  let f : H → ℤ := fun z => ∑ w ∈ S, zSign (symp z.1 w.1)
  let Q : ℤ := ∑ u ∈ S, f u
  have hQ_sq : Q ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 :=
    int_cauchy_schwarz S f
  have hsum_le : ∑ u ∈ S, (f u) ^ 2 ≤ ∑ z : H, (f z) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro _ _ _; positivity
  have hparseval : ∑ z : H, (f z) ^ 2 = (Fintype.card H : ℤ) * (S.card : ℤ) := by
    calc ∑ z : H, (f z) ^ 2
        = ∑ z : H, ∑ w1 ∈ S, ∑ w2 ∈ S, zSign (symp z.1 (w1 + w2).1) := by
          apply Finset.sum_congr rfl
          intro z _
          simp only [f, pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w1 _
          apply Finset.sum_congr rfl
          intro w2 _
          rw [← zSign_add, ← symp_add_right, add_comm w2.1 w1.1]
          rfl
      _ = ∑ w1 ∈ S, ∑ w2 ∈ S, ∑ z : H, zSign (symp z.1 (w1 + w2).1) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w1 _
          rw [Finset.sum_comm]
      _ = ∑ w1 ∈ S, ∑ w2 ∈ S, (if w1 + w2 = 0 then (Fintype.card H : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro w1 _
          apply Finset.sum_congr rfl
          intro w2 _
          exact sum_zSign_symp H hnd (w1 + w2)
      _ = ∑ w1 ∈ S, (Fintype.card H : ℤ) := by
          apply Finset.sum_congr rfl
          intro w1 hw1
          have huniq : ∀ w2 : H, w1 + w2 = 0 ↔ w2 = w1 := by
            intro w2
            have h1 : w1 + w1 = 0 := by
              apply Subtype.ext
              ext i
              · exact zmod2_add_self (w1.1.1 i)
              · exact zmod2_add_self (w1.1.2 i)
            constructor
            · intro h
              have : w1 + w2 = w1 + w1 := by rw [h, h1]
              exact add_left_cancel this
            · intro h
              rw [h]; exact h1
          simp only [huniq]
          rw [Finset.sum_ite_eq' S w1]
          simp [hw1]
      _ = (Fintype.card H : ℤ) * (S.card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hQ_sq2 : Q ^ 2 ≤ ((2 ^ m : ℤ) * (S.card : ℤ)) ^ 2 := by
    have h4m : (Fintype.card H : ℤ) = (2 ^ m : ℤ) ^ 2 := by
      rw [hcard]; push_cast; rw [show (4 : ℤ) ^ m = ((2 : ℤ) ^ 2) ^ m by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
    have hS0 : (0 : ℤ) ≤ S.card := Nat.cast_nonneg _
    calc Q ^ 2
        ≤ (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 := hQ_sq
      _ ≤ (S.card : ℤ) * ∑ z : H, (f z) ^ 2 := mul_le_mul_of_nonneg_left hsum_le hS0
      _ = (S.card : ℤ) * ((Fintype.card H : ℤ) * (S.card : ℤ)) := by rw [hparseval]
      _ = ((2 ^ m : ℤ) * (S.card : ℤ)) ^ 2 := by rw [h4m]; ring
  have hnonneg : (0 : ℤ) ≤ (2 ^ m : ℤ) * (S.card : ℤ) := by positivity
  nlinarith

/-- Explicit symplectic orthogonal complement of a hyperbolic pair `(v, w)` inside `H`. -/
def sympSub {t : ℕ} (H : Submodule (ZMod 2) (Vec t)) (v w : Vec t) :
    Submodule (ZMod 2) (Vec t) where
  carrier := {u | u ∈ H ∧ symp u v = 0 ∧ symp u w = 0}
  add_mem' := by
    rintro a b ⟨haH, hav, haw⟩ ⟨hbH, hbv, hbw⟩
    exact ⟨H.add_mem haH hbH, by rw [symp_add_left, hav, hbv, add_zero],
           by rw [symp_add_left, haw, hbw, add_zero]⟩
  zero_mem' := ⟨H.zero_mem, symp_zero_left v, symp_zero_left w⟩
  smul_mem' := by
    rintro r a ⟨haH, hav, haw⟩
    exact ⟨H.smul_mem r haH, by rw [symp_smul_left, hav, mul_zero],
           by rw [symp_smul_left, haw, mul_zero]⟩

lemma sympSub_card_and_nondeg {t : ℕ} (H : Submodule (ZMod 2) (Vec t))
    (hnd : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0)
    (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card H = 4 ^ m)
    (v w : H) (hvw : symp v.1 w.1 = 1) :
    let H' := sympSub H v.1 w.1
    Fintype.card H' = 4 ^ (m - 1) ∧
    (∀ x ∈ H', (∀ y ∈ H', symp x y = 0) → x = 0) ∧
    (∀ u ∈ H, symp u v.1 = 0 → ∃ u' ∈ H', ∃ a : ZMod 2, u = u' + a • v.1) := by
  intro H'
  have hwv : symp w.1 v.1 = 1 := by rw [symp_comm]; exact hvw
  let toH' : H → H' := fun u =>
    ⟨u.1 + symp u.1 w.1 • v.1 + symp u.1 v.1 • w.1, by
      refine ⟨H.add_mem (H.add_mem u.2 (H.smul_mem _ v.2)) (H.smul_mem _ w.2), ?_, ?_⟩
      · rw [symp_add_left, symp_add_left, symp_smul_left, symp_smul_left,
            symp_self, hwv, mul_zero, add_zero, mul_one]
        exact zmod2_add_self _
      · rw [symp_add_left, symp_add_left, symp_smul_left, symp_smul_left,
            symp_self, hvw, mul_zero, add_zero, mul_one]
        exact zmod2_add_self _⟩
  let e : H ≃ H' × (ZMod 2 × ZMod 2) :=
    { toFun := fun u => (toH' u, (symp u.1 w.1, symp u.1 v.1))
      invFun := fun p => ⟨p.1.1 + p.2.1 • v.1 + p.2.2 • w.1,
        H.add_mem (H.add_mem p.1.2.1 (H.smul_mem _ v.2)) (H.smul_mem _ w.2)⟩
      left_inv := fun u => by
        apply Subtype.ext
        change u.1 + symp u.1 w.1 • v.1 + symp u.1 v.1 • w.1 +
          symp u.1 w.1 • v.1 + symp u.1 v.1 • w.1 = u.1
        ext i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · have h1 := zmod2_add_self (symp u.1 w.1 * v.1.1 i)
          have h2 := zmod2_add_self (symp u.1 v.1 * w.1.1 i)
          calc u.1.1 i + symp u.1 w.1 * v.1.1 i + symp u.1 v.1 * w.1.1 i +
              symp u.1 w.1 * v.1.1 i + symp u.1 v.1 * w.1.1 i
              = u.1.1 i + (symp u.1 w.1 * v.1.1 i + symp u.1 w.1 * v.1.1 i) +
                (symp u.1 v.1 * w.1.1 i + symp u.1 v.1 * w.1.1 i) := by ring
            _ = u.1.1 i := by rw [h1, h2, add_zero, add_zero]
        · have h1 := zmod2_add_self (symp u.1 w.1 * v.1.2 i)
          have h2 := zmod2_add_self (symp u.1 v.1 * w.1.2 i)
          calc u.1.2 i + symp u.1 w.1 * v.1.2 i + symp u.1 v.1 * w.1.2 i +
              symp u.1 w.1 * v.1.2 i + symp u.1 v.1 * w.1.2 i
              = u.1.2 i + (symp u.1 w.1 * v.1.2 i + symp u.1 w.1 * v.1.2 i) +
                (symp u.1 v.1 * w.1.2 i + symp u.1 v.1 * w.1.2 i) := by ring
            _ = u.1.2 i := by rw [h1, h2, add_zero, add_zero]
      right_inv := fun ⟨⟨u', hu'H, hu'v, hu'w⟩, a, b⟩ => by
        have hsw : symp (u' + a • v.1 + b • w.1) w.1 = a := by
          rw [symp_add_left, symp_add_left, symp_smul_left, symp_smul_left,
              hu'w, hvw, symp_self, mul_one, mul_zero, zero_add, add_zero]
        have hsv : symp (u' + a • v.1 + b • w.1) v.1 = b := by
          rw [symp_add_left, symp_add_left, symp_smul_left, symp_smul_left,
              hu'v, hwv, symp_self, mul_one, mul_zero, zero_add, zero_add]
        apply Prod.ext
        · apply Subtype.ext
          change u' + a • v.1 + b • w.1 +
            symp (u' + a • v.1 + b • w.1) w.1 • v.1 +
            symp (u' + a • v.1 + b • w.1) v.1 • w.1 = u'
          rw [hsw, hsv]
          ext i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · have h1 := zmod2_add_self (a * v.1.1 i)
            have h2 := zmod2_add_self (b * w.1.1 i)
            calc u'.1 i + a * v.1.1 i + b * w.1.1 i + a * v.1.1 i + b * w.1.1 i
                = u'.1 i + (a * v.1.1 i + a * v.1.1 i) + (b * w.1.1 i + b * w.1.1 i) := by ring
              _ = u'.1 i := by rw [h1, h2, add_zero, add_zero]
          · have h1 := zmod2_add_self (a * v.1.2 i)
            have h2 := zmod2_add_self (b * w.1.2 i)
            calc u'.2 i + a * v.1.2 i + b * w.1.2 i + a * v.1.2 i + b * w.1.2 i
                = u'.2 i + (a * v.1.2 i + a * v.1.2 i) + (b * w.1.2 i + b * w.1.2 i) := by ring
              _ = u'.2 i := by rw [h1, h2, add_zero, add_zero]
        · exact Prod.ext hsw hsv }
  refine ⟨?_, ?_, ?_⟩
  · have hc := Fintype.card_congr e
    rw [hcard, Fintype.card_prod, Fintype.card_prod, ZMod.card] at hc
    have h4 : 4 ^ m = 4 ^ (m - 1) * 4 := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    omega
  · intro x hxH' hxo
    apply hnd x hxH'.1
    intro y hyH
    have hy_eq : y = (toH' ⟨y, hyH⟩).1 + symp y w.1 • v.1 + symp y v.1 • w.1 := by
      have := e.left_inv ⟨y, hyH⟩
      exact (congrArg Subtype.val this).symm
    rw [hy_eq, symp_add_right, symp_add_right, symp_smul_right, symp_smul_right,
        hxo _ (toH' ⟨y, hyH⟩).2, hxH'.2.1, hxH'.2.2]
    simp
  · intro u huH huv
    refine ⟨(toH' ⟨u, huH⟩).1, (toH' ⟨u, huH⟩).2, symp u w.1, ?_⟩
    have hu_eq : u = (toH' ⟨u, huH⟩).1 + symp u w.1 • v.1 + symp u v.1 • w.1 := by
      have := e.left_inv ⟨u, huH⟩
      exact (congrArg Subtype.val this).symm
    rw [huv, zero_smul, add_zero] at hu_eq
    exact hu_eq

lemma symp_averaging_step {t : ℕ} (H : Submodule (ZMod 2) (Vec t))
    (hnd : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0)
    (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card H = 4 ^ m) (S : Finset H) :
    ∃ v : H, v ≠ 0 ∧ ∃ w : H, symp v.1 w.1 = 1 ∧
      let H' := sympSub H v.1 w.1
      let S' : Finset H' := Finset.univ.filter (fun u =>
        (⟨u.1, u.2.1⟩ : H) ∈ S ∧ (⟨u.1 + v.1, H.add_mem u.2.1 v.2⟩ : H) ∈ S)
      4 * (4 ^ m - 1) * S'.card ≤ S.card * S.card + (2 ^ m - 2) * S.card := by
  let T : H → Finset H := fun v => S.filter (fun u => u + v ∈ S ∧ symp u.1 v.1 = 0)
  have hsum_all : (2 : ℤ) * ∑ v : H, ((T v).card : ℤ) =
      (S.card : ℤ) ^ 2 + ∑ u ∈ S, ∑ w ∈ S, zSign (symp u.1 w.1) := by
    have h1 : ∑ v : H, ((T v).card : ℤ) =
        ∑ u ∈ S, ∑ w ∈ S, (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) := by
      calc ∑ v : H, ((T v).card : ℤ)
          = ∑ v : H, ∑ u ∈ S, (if u + v ∈ S ∧ symp u.1 v.1 = 0 then (1 : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.card_filter]; push_cast; rfl
        _ = ∑ u ∈ S, ∑ v : H, (if u + v ∈ S ∧ symp u.1 v.1 = 0 then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ u ∈ S, ∑ w : H, (if w ∈ S ∧ symp u.1 (u + w).1 = 0 then (1 : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro u _
            have hcomp := Equiv.sum_comp (Equiv.addLeft u) (fun w : H =>
              if w ∈ S ∧ symp u.1 (u + w).1 = 0 then (1 : ℤ) else 0)
            rw [← hcomp]
            apply Finset.sum_congr rfl
            intro v _
            have huv : u + (u + v) = v := by
              apply Subtype.ext
              ext i
              · change u.1.1 i + (u.1.1 i + v.1.1 i) = v.1.1 i
                rw [← add_assoc, zmod2_add_self, zero_add]
              · change u.1.2 i + (u.1.2 i + v.1.2 i) = v.1.2 i
                rw [← add_assoc, zmod2_add_self, zero_add]
            change (if u + v ∈ S ∧ symp u.1 v.1 = 0 then (1 : ℤ) else 0) =
              if u + v ∈ S ∧ symp u.1 (u + (u + v)).1 = 0 then 1 else 0
            rw [huv]
        _ = ∑ u ∈ S, ∑ w ∈ S, (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro u _
            have hfilt : Finset.univ.filter (fun w : H => w ∈ S) = S := by
              ext w; simp
            calc ∑ w : H, (if w ∈ S ∧ symp u.1 (u + w).1 = 0 then (1 : ℤ) else 0)
                = ∑ w : H, (if w ∈ S then (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) else 0) := by
                  apply Finset.sum_congr rfl
                  intro w _
                  have hsw : symp u.1 (u + w).1 = symp u.1 w.1 := by
                    change symp u.1 (u.1 + w.1) = symp u.1 w.1
                    rw [symp_add_right, symp_self, zero_add]
                  rw [hsw]
                  split_ifs <;> simp_all
              _ = ∑ w ∈ S, (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) := by
                  rw [← Finset.sum_filter, hfilt]
    rw [h1, Finset.mul_sum]
    have h2 : ∑ u ∈ S, (2 : ℤ) * ∑ w ∈ S, (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) =
        ∑ u ∈ S, ∑ w ∈ S, (1 + zSign (symp u.1 w.1)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      exact two_mul_ite_eq_zero _
    rw [h2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hT0 : (T 0).card = S.card := by
    have : T 0 = S := by
      ext u; simp [T, symp_zero_right]
    rw [this]
  have hsum_ne0 : (2 : ℤ) * ∑ v ∈ (Finset.univ.erase (0 : H)), ((T v).card : ℤ) ≤
      (S.card : ℤ) ^ 2 + ((2 ^ m : ℤ) - 2) * (S.card : ℤ) := by
    have hsplit : ∑ v : H, ((T v).card : ℤ) =
        ((T 0).card : ℤ) + ∑ v ∈ Finset.univ.erase (0 : H), ((T v).card : ℤ) :=
      (Finset.add_sum_erase Finset.univ (fun v : H => ((T v).card : ℤ)) (Finset.mem_univ 0)).symm
    have hQ := quad_symp_bound H hnd m hcard S
    linarith [hsum_all, hsplit, hT0, hQ]
  have hcard_ne0 : (Finset.univ.erase (0 : H)).card = 4 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have h4m_gt1 : 1 < 4 ^ m := by
    calc 1 < 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hne : (Finset.univ.erase (0 : H)).Nonempty := by
    rw [← Finset.card_pos, hcard_ne0]; omega
  obtain ⟨v, hv_mem, hv_min⟩ :=
    Finset.exists_min_image (Finset.univ.erase (0 : H)) (fun v : H => (T v).card) hne
  have hv_ne : v ≠ 0 := Finset.ne_of_mem_erase hv_mem
  have hv_bound : (2 : ℤ) * ((4 ^ m - 1 : ℕ) : ℤ) * ((T v).card : ℤ) ≤
      (S.card : ℤ) ^ 2 + ((2 ^ m : ℤ) - 2) * (S.card : ℤ) := by
    have hle : ((Finset.univ.erase (0 : H)).card : ℤ) * ((T v).card : ℤ) ≤
        ∑ x ∈ Finset.univ.erase (0 : H), ((T x).card : ℤ) := by
      calc ((Finset.univ.erase (0 : H)).card : ℤ) * ((T v).card : ℤ)
          = ∑ _x ∈ Finset.univ.erase (0 : H), ((T v).card : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Finset.univ.erase (0 : H), ((T x).card : ℤ) := by
            apply Finset.sum_le_sum
            intro x hx
            exact_mod_cast hv_min x hx
    rw [hcard_ne0] at hle
    linarith
  have hex_w : ∃ w : H, symp v.1 w.1 = 1 := by
    by_contra hall
    push Not at hall
    have hv0 : v.1 = 0 := hnd v.1 v.2 (fun y hy =>
      (zmod2_eq_zero_or_one (symp v.1 y)).resolve_right (hall ⟨y, hy⟩))
    exact hv_ne (Subtype.ext hv0)
  rcases hex_w with ⟨w, hvw⟩
  refine ⟨v, hv_ne, w, hvw, ?_⟩
  intro H' S'
  have hTv_card : (T v).card = 2 * S'.card := by
    let toTv : {p : H' // p ∈ S'} × ZMod 2 → {u : H // u ∈ T v} := fun ⟨⟨u', hu'S'⟩, a⟩ =>
      ⟨⟨u'.1 + a • v.1, H.add_mem u'.2.1 (H.smul_mem a v.2)⟩, by
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hu'S'
        simp only [T, Finset.mem_filter]
        refine ⟨?_, ?_, ?_⟩
        · rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simpa using hu'S'.1
          · simpa using hu'S'.2
        · rcases zmod2_eq_zero_or_one a with rfl | rfl
          · convert hu'S'.2 using 1
            apply Subtype.ext
            simp
          · have h2v : u'.1 + (1 : ZMod 2) • v.1 + v.1 = u'.1 := by
              ext i
              · change u'.1.1 i + (1 : ZMod 2) * v.1.1 i + v.1.1 i = u'.1.1 i
                rw [one_mul, add_assoc, zmod2_add_self, add_zero]
              · change u'.1.2 i + (1 : ZMod 2) * v.1.2 i + v.1.2 i = u'.1.2 i
                rw [one_mul, add_assoc, zmod2_add_self, add_zero]
            have hsubeq : (⟨u'.1 + (1 : ZMod 2) • v.1, H.add_mem u'.2.1 (H.smul_mem 1 v.2)⟩ : H) + v =
                ⟨u'.1, u'.2.1⟩ := Subtype.ext h2v
            rw [hsubeq]
            exact hu'S'.1
        · rw [symp_add_left, symp_smul_left, u'.2.2.1, symp_self, mul_zero, add_zero]⟩
    have hbij : Function.Bijective toTv := by
      have hsub := sympSub_card_and_nondeg H hnd m hm hcard v w hvw
      constructor
      · rintro ⟨⟨u1, hu1⟩, a1⟩ ⟨⟨u2, hu2⟩, a2⟩ heq
        have hval : u1.1 + a1 • v.1 = u2.1 + a2 • v.1 := congrArg (fun z => z.1.1) heq
        have ha : a1 = a2 := by
          have hw1 : symp (u1.1 + a1 • v.1) w.1 = a1 := by
            rw [symp_add_left, symp_smul_left, u1.2.2.2, hvw, zero_add, mul_one]
          have hw2 : symp (u2.1 + a2 • v.1) w.1 = a2 := by
            rw [symp_add_left, symp_smul_left, u2.2.2.2, hvw, zero_add, mul_one]
          rw [← hw1, hval, hw2]
        subst ha
        have hu : u1 = u2 := Subtype.ext (add_right_cancel hval)
        subst hu
        rfl
      · rintro ⟨u, huTv⟩
        simp only [T, Finset.mem_filter] at huTv
        obtain ⟨u', hu'H', a, hu_eq⟩ := hsub.2.2 u.1 u.2 huTv.2.2
        have hu'S' : (⟨u', hu'H'⟩ : H') ∈ S' := by
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simp only [zero_smul, add_zero] at hu_eq
            have h1 : (⟨u', hu'H'.1⟩ : H) = u := Subtype.ext hu_eq.symm
            have h2 : (⟨u' + v.1, H.add_mem hu'H'.1 v.2⟩ : H) = u + v := by
              apply Subtype.ext; change u' + v.1 = u.1 + v.1; rw [hu_eq]
            rw [h1, h2]; exact ⟨huTv.1, huTv.2.1⟩
          · simp only [one_smul] at hu_eq
            have h1 : (⟨u' + v.1, H.add_mem hu'H'.1 v.2⟩ : H) = u := Subtype.ext hu_eq.symm
            have h2v : u.1 + v.1 = u' := by
              rw [hu_eq]
              ext i
              · change u'.1 i + v.1.1 i + v.1.1 i = u'.1 i
                rw [add_assoc, zmod2_add_self, add_zero]
              · change u'.2 i + v.1.2 i + v.1.2 i = u'.2 i
                rw [add_assoc, zmod2_add_self, add_zero]
            have h2 : (⟨u', hu'H'.1⟩ : H) = u + v := Subtype.ext h2v.symm
            rw [h1, h2]; exact ⟨huTv.2.1, huTv.1⟩
        refine ⟨⟨⟨⟨u', hu'H'⟩, hu'S'⟩, a⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact hu_eq.symm
    have hc := Fintype.card_of_bijective hbij
    simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hc
    omega
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hbound_int : ((4 * (4 ^ m - 1) * S'.card : ℕ) : ℤ) ≤
      ((S.card * S.card + (2 ^ m - 2) * S.card : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h2m]
    have hTv_z : ((T v).card : ℤ) = 2 * (S'.card : ℤ) := by exact_mod_cast hTv_card
    nlinarith [hv_bound, hTv_z]
  exact_mod_cast hbound_int

lemma exists_covering_isotropic (t d : ℕ) (hd : d ≤ t) :
    ∃ (L H : Submodule (ZMod 2) (Vec t)),
      Module.finrank (ZMod 2) L = d ∧
      (∀ x ∈ L, ∀ y ∈ L, symp x y = 0) ∧
      Fintype.card H = 4 ^ (t - d) ∧
      (∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0) ∧
      (∀ x ∈ L, ∀ y ∈ H, symp x y = 0) ∧
      (∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → ∃ l ∈ L, ∃ h ∈ H, z = l + h) ∧
      (Finset.univ.filter (fun u : H => ∀ l ∈ L, ¬ IsGood (u.1 + l))).card ≤ recBound t d := by
  induction d with
  | zero =>
    refine ⟨⊥, ⊤, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [Submodule.mem_bot] at hx; subst hx; intro y _; exact symp_zero_left y
    · rw [Nat.sub_zero, Fintype.card_congr (Submodule.topEquiv (R := ZMod 2) (M := Vec t)).toEquiv,
          card_vec]
    · intro x _ h; exact symp_nondeg_univ x (fun y => h y Submodule.mem_top)
    · intro x hx; rw [Submodule.mem_bot] at hx; subst hx; intro y _; exact symp_zero_left y
    · intro z _; exact ⟨0, Submodule.zero_mem _, z, Submodule.mem_top, (zero_add z).symm⟩
    · have hcard_filt :
          (Finset.univ.filter (fun u : (⊤ : Submodule (ZMod 2) (Vec t)) =>
            ∀ l ∈ (⊥ : Submodule (ZMod 2) (Vec t)), ¬ IsGood (u.1 + l))).card =
          (Finset.univ.filter (fun v : Vec t => ¬ IsGood v)).card := by
        apply Finset.card_bij (fun (u : (⊤ : Submodule (ZMod 2) (Vec t))) _ => u.1)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have := hu 0 (Submodule.zero_mem _)
          simpa using this
        · intro u1 _ u2 _ h; exact Subtype.ext h
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨⟨v, Submodule.mem_top⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro l hl; rw [Submodule.mem_bot] at hl; subst hl; simpa using hv
      rw [hcard_filt, card_bad]
      rfl
  | succ k ih =>
    obtain ⟨L, H, hLrank, hLiso, hHcard, hHnd, hLH, hdecomp, hSbound⟩ := ih (Nat.le_of_succ_le hd)
    have hm : 1 ≤ t - k := by omega
    let S : Finset H := Finset.univ.filter (fun u : H => ∀ l ∈ L, ¬ IsGood (u.1 + l))
    obtain ⟨v, hv_ne, w, hvw, hstep⟩ := symp_averaging_step H hHnd (t - k) hm hHcard S
    let L' : Submodule (ZMod 2) (Vec t) := L ⊔ Submodule.span (ZMod 2) {v.1}
    let H' : Submodule (ZMod 2) (Vec t) := sympSub H v.1 w.1
    have hsub := sympSub_card_and_nondeg H hHnd (t - k) hm hHcard v w hvw
    have hv_not_L : v.1 ∉ L := by
      intro hvL
      have := hLH v.1 hvL w.1 w.2
      rw [hvw] at this
      exact one_ne_zero this
    have hL'_mem : ∀ x, x ∈ L' ↔ ∃ l ∈ L, ∃ a : ZMod 2, x = l + a • v.1 := by
      intro x
      simp only [L', Submodule.mem_sup, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨l, hl, _, ⟨a, rfl⟩, rfl⟩; exact ⟨l, hl, a, rfl⟩
      · rintro ⟨l, hl, a, rfl⟩; exact ⟨l, hl, a • v.1, ⟨a, rfl⟩, rfl⟩
    have hL'_rank : Module.finrank (ZMod 2) L' = k + 1 := by
      have hdisj : Disjoint L (Submodule.span (ZMod 2) {v.1}) := by
        rw [Submodule.disjoint_def]
        intro x hxL hxS
        rw [Submodule.mem_span_singleton] at hxS
        rcases hxS with ⟨a, rfl⟩
        rcases zmod2_eq_zero_or_one a with rfl | rfl
        · simp
        · rw [one_smul] at hxL; exact absurd hxL hv_not_L
      have hspan_rank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v.1}) = 1 :=
        finrank_span_singleton (fun h => hv_ne (Subtype.ext h))
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span (ZMod 2) {v.1})
      rw [hdisj.eq_bot, finrank_bot, add_zero, hLrank, hspan_rank] at hadd
      exact hadd
    refine ⟨L', H', hL'_rank, ?_, ?_, hsub.2.1, ?_, ?_, ?_⟩
    · intro x hx y hy
      rcases (hL'_mem x).mp hx with ⟨l1, hl1, a1, rfl⟩
      rcases (hL'_mem y).mp hy with ⟨l2, hl2, a2, rfl⟩
      rw [symp_add_left, symp_add_right, symp_add_right, symp_smul_left, symp_smul_left,
          symp_smul_right, symp_smul_right, hLiso l1 hl1 l2 hl2, hLH l1 hl1 v.1 v.2,
          symp_comm v.1 l2, hLH l2 hl2 v.1 v.2, symp_self]
      simp
    · rw [show t - (k + 1) = t - k - 1 by omega]
      exact hsub.1
    · intro x hx y hy
      rcases (hL'_mem x).mp hx with ⟨l, hl, a, rfl⟩
      rw [symp_add_left, symp_smul_left, hLH l hl y hy.1, symp_comm v.1 y, hy.2.1]
      simp
    · intro z hz
      have hzL : ∀ l ∈ L, symp z l = 0 := fun l hl => hz l (Submodule.mem_sup_left hl)
      obtain ⟨l, hl, h, hhH, rfl⟩ := hdecomp z hzL
      have hhv : symp h v.1 = 0 := by
        have hvL' : v.1 ∈ L' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have h0 := hz v.1 hvL'
        rw [symp_add_left, hLH l hl v.1 v.2, zero_add] at h0
        exact h0
      obtain ⟨h', hh'H', a, hh_eq⟩ := hsub.2.2 h hhH hhv
      refine ⟨l + a • v.1, (hL'_mem _).mpr ⟨l, hl, a, rfl⟩, h', hh'H', ?_⟩
      rw [hh_eq]
      abel
    · let S' : Finset H' := Finset.univ.filter (fun u : H' =>
        (⟨u.1, u.2.1⟩ : H) ∈ S ∧ (⟨u.1 + v.1, H.add_mem u.2.1 v.2⟩ : H) ∈ S)
      have hS'_eq : Finset.univ.filter (fun u : H' => ∀ l' ∈ L', ¬ IsGood (u.1 + l')) = S' := by
        ext u
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hall
          refine ⟨fun l hl => hall l (Submodule.mem_sup_left hl), fun l hl => ?_⟩
          have h1 : l + v.1 ∈ L' :=
            (hL'_mem _).mpr ⟨l, hl, 1, by rw [one_smul]⟩
          have heq : u.1 + v.1 + l = u.1 + (l + v.1) := by abel
          rw [heq]
          exact hall (l + v.1) h1
        · rintro ⟨h0, h1⟩ l' hl'
          rcases (hL'_mem l').mp hl' with ⟨l, hl, a, rfl⟩
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simpa using h0 l hl
          · have heq : u.1 + (l + (1 : ZMod 2) • v.1) = u.1 + v.1 + l := by
              rw [one_smul]; abel
            rw [heq]
            exact h1 l hl
      rw [hS'_eq]
      have hden_pos : 0 < 4 * (4 ^ (t - k) - 1) := by
        have h4 : 1 < 4 ^ (t - k) := by
          calc 1 < 4 ^ 1 := by norm_num
            _ ≤ 4 ^ (t - k) := Nat.pow_le_pow_right (by norm_num) hm
        omega
      have hdiv : S'.card ≤
          (S.card * S.card + (2 ^ (t - k) - 2) * S.card) / (4 * (4 ^ (t - k) - 1)) := by
        exact (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hstep)
      have hmono : (S.card * S.card + (2 ^ (t - k) - 2) * S.card) / (4 * (4 ^ (t - k) - 1)) ≤
          recBound t (k + 1) := by
        simp only [recBound]
        apply Nat.div_le_div_right
        exact Nat.add_le_add (Nat.mul_le_mul hSbound hSbound) (Nat.mul_le_mul_left _ hSbound)
      exact le_trans hdiv hmono

/-!
### Part 2: Single-Qubit S-Gate Full-Z-Rank Normal Form
-/

def sGateEquiv {t : ℕ} (j : Fin t) : Vec t ≃ₗ[ZMod 2] Vec t where
  toFun v := (v.1, Function.update v.2 j (v.2 j + v.1 j))
  invFun v := (v.1, Function.update v.2 j (v.2 j + v.1 j))
  map_add' a b := by
    ext i
    · rfl
    · by_cases hi : i = j
      · subst hi; simp; ring
      · simp [hi]
  map_smul' r a := by
    ext i
    · rfl
    · by_cases hi : i = j
      · subst hi; simp; ring
      · simp [hi]
  left_inv a := by
    ext i
    · rfl
    · by_cases hi : i = j
      · subst hi; simp [add_assoc, zmod2_add_self]
      · simp [hi]
  right_inv a := by
    ext i
    · rfl
    · by_cases hi : i = j
      · subst hi; simp [add_assoc, zmod2_add_self]
      · simp [hi]

lemma sGateEquiv_invol {t : ℕ} (j : Fin t) (a : Vec t) :
    sGateEquiv j (sGateEquiv j a) = a := (sGateEquiv j).left_inv a

lemma sGateEquiv_symp {t : ℕ} (j : Fin t) (a b : Vec t) :
    symp (sGateEquiv j a) (sGateEquiv j b) = symp a b := by
  unfold symp sGateEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst hi
    simp only [Function.update_self]
    have h2 : a.1 i * b.1 i + a.1 i * b.1 i = 0 := zmod2_add_self _
    calc a.1 i * (b.2 i + b.1 i) + (a.2 i + a.1 i) * b.1 i
        = a.1 i * b.2 i + a.2 i * b.1 i + (a.1 i * b.1 i + a.1 i * b.1 i) := by ring
      _ = a.1 i * b.2 i + a.2 i * b.1 i := by rw [h2, add_zero]
  · simp [hi]

lemma sGateEquiv_isGood {t : ℕ} (j : Fin t) (a : Vec t) :
    IsGood (sGateEquiv j a) ↔ IsGood a := by
  unfold IsGood sGateEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro h i hi
    have hi' := h i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self] at hi'
      rcases zmod2_eq_zero_or_one (a.1 i) with hx | hx
      · rw [hx, add_zero] at hi'
        rw [hx]
        exact hi' hi
      · exact hx
    · simp only [Function.update_of_ne hij] at hi'
      exact hi' hi
  · intro h i hi
    have hi' := h i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self] at hi
      rcases zmod2_eq_zero_or_one (a.1 i) with hx | hx
      · rw [hx, add_zero] at hi
        exact hi' hi
      · exact hx
    · simp only [Function.update_of_ne hij] at hi
      exact hi' hi

def piZ (t : ℕ) : Vec t →ₗ[ZMod 2] (Fin t → ZMod 2) := LinearMap.snd (ZMod 2) _ _

lemma exists_full_z_rank_covering {t d : ℕ}
    (L0 : Submodule (ZMod 2) (Vec t))
    (hrank0 : Module.finrank (ZMod 2) L0 = d)
    (hiso0 : ∀ x ∈ L0, ∀ y ∈ L0, symp x y = 0)
    (hcov0 : ∀ z : Vec t, (∀ x ∈ L0, symp z x = 0) → ∃ l ∈ L0, IsGood (z + l)) :
    ∃ L : Submodule (ZMod 2) (Vec t),
      Module.finrank (ZMod 2) L = d ∧
      (∀ x ∈ L, ∀ y ∈ L, symp x y = 0) ∧
      (∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → ∃ l ∈ L, IsGood (z + l)) ∧
      (∀ x ∈ L, x.2 = 0 → x = 0) := by
  suffices h : ∀ gap : ℕ, ∀ L : Submodule (ZMod 2) (Vec t),
      Module.finrank (ZMod 2) L = d →
      (∀ x ∈ L, ∀ y ∈ L, symp x y = 0) →
      (∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → ∃ l ∈ L, IsGood (z + l)) →
      d - Module.finrank (ZMod 2) (L.map (piZ t)) ≤ gap →
      ∃ L' : Submodule (ZMod 2) (Vec t),
        Module.finrank (ZMod 2) L' = d ∧
        (∀ x ∈ L', ∀ y ∈ L', symp x y = 0) ∧
        (∀ z : Vec t, (∀ x ∈ L', symp z x = 0) → ∃ l ∈ L', IsGood (z + l)) ∧
        (∀ x ∈ L', x.2 = 0 → x = 0) by
    exact h d L0 hrank0 hiso0 hcov0 (Nat.sub_le d _)
  intro gap
  induction gap with
  | zero =>
    intro L hrank hiso hcov hgap
    refine ⟨L, hrank, hiso, hcov, ?_⟩
    have hle : Module.finrank (ZMod 2) (L.map (piZ t)) ≤ d := by
      rw [← hrank]
      exact Submodule.finrank_map_le (piZ t) L
    have heq : Module.finrank (ZMod 2) (L.map (piZ t)) = Module.finrank (ZMod 2) L := by omega
    have hinj : LinearMap.ker ((piZ t).domRestrict L) = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ((piZ t).domRestrict L)
      have hrange : LinearMap.range ((piZ t).domRestrict L) = L.map (piZ t) := by
        ext y; simp [Submodule.mem_map]
      rw [hrange, heq] at hrn
      have hk0 : Module.finrank (ZMod 2) (LinearMap.ker ((piZ t).domRestrict L)) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hk0
    intro x hxL hx2
    have hmem : (⟨x, hxL⟩ : L) ∈ LinearMap.ker ((piZ t).domRestrict L) := by
      simp [LinearMap.mem_ker, piZ, hx2]
    rw [hinj, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  | succ g ih =>
    intro L hrank hiso hcov hgap
    by_cases hinj : ∀ x ∈ L, x.2 = 0 → x = 0
    · exact ⟨L, hrank, hiso, hcov, hinj⟩
    · push Not at hinj
      rcases hinj with ⟨x0, hx0L, hx0z, hx0ne⟩
      have hx01ne : x0.1 ≠ 0 := fun h1 => hx0ne (Prod.ext h1 hx0z)
      have hexj : ∃ j : Fin t, x0.1 j = 1 := by
        by_contra hall
        push Not at hall
        apply hx01ne
        ext j
        exact (zmod2_eq_zero_or_one (x0.1 j)).resolve_right (hall j)
      rcases hexj with ⟨j, hx0j⟩
      let L1 : Submodule (ZMod 2) (Vec t) := L.map (sGateEquiv j).toLinearMap
      have hL1_rank : Module.finrank (ZMod 2) L1 = d := by
        rw [← hrank]
        exact LinearEquiv.finrank_map_eq (sGateEquiv j) L
      have hL1_iso : ∀ x ∈ L1, ∀ y ∈ L1, symp x y = 0 := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact (sGateEquiv_symp j a b).trans (hiso a ha b hb)
      have hL1_cov : ∀ z : Vec t, (∀ x ∈ L1, symp z x = 0) → ∃ l ∈ L1, IsGood (z + l) := by
        intro z hz
        have hz' : ∀ a ∈ L, symp (sGateEquiv j z) a = 0 := by
          intro a ha
          have h1 := hz (sGateEquiv j a) ⟨a, ha, rfl⟩
          rw [← sGateEquiv_symp j (sGateEquiv j z) a, sGateEquiv_invol]
          exact h1
        obtain ⟨a, haL, hgood⟩ := hcov (sGateEquiv j z) hz'
        refine ⟨sGateEquiv j a, ⟨a, haL, rfl⟩, ?_⟩
        rw [← sGateEquiv_isGood j (z + sGateEquiv j a), map_add, sGateEquiv_invol]
        exact hgood
      have hsub : L.map (piZ t) ≤ L1.map (piZ t) := by
        rintro z ⟨a, haL, rfl⟩
        have h1 : sGateEquiv j a ∈ L1 := ⟨a, haL, rfl⟩
        have h2 : a.1 j • sGateEquiv j x0 ∈ L1 := L1.smul_mem (a.1 j) ⟨x0, hx0L, rfl⟩
        refine ⟨sGateEquiv j a + a.1 j • sGateEquiv j x0, L1.add_mem h1 h2, ?_⟩
        ext i
        change (Function.update a.2 j (a.2 j + a.1 j) i) +
          a.1 j * (Function.update x0.2 j (x0.2 j + x0.1 j) i) = a.2 i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, hx0z, Pi.zero_apply, zero_add, hx0j, mul_one]
          rw [add_assoc, zmod2_add_self, add_zero]
        · simp [hij, hx0z]
      have hej_in : Pi.single (M := fun _ => ZMod 2) j 1 ∈ L1.map (piZ t) := by
        refine ⟨sGateEquiv j x0, ⟨x0, hx0L, rfl⟩, ?_⟩
        ext i
        change Function.update x0.2 j (x0.2 j + x0.1 j) i = Pi.single (M := fun _ => ZMod 2) j 1 i
        by_cases hij : i = j
        · subst hij; simp [hx0z, hx0j]
        · simp [hij, hx0z]
      have hej_notin : Pi.single (M := fun _ => ZMod 2) j 1 ∉ L.map (piZ t) := by
        rintro ⟨a, haL, ha2⟩
        have h0 := hiso x0 hx0L a haL
        unfold symp at h0
        simp only [hx0z, Pi.zero_apply, zero_mul, add_zero] at h0
        change a.2 = Pi.single (M := fun _ => ZMod 2) j 1 at ha2
        rw [ha2] at h0
        have hsum : ∑ i : Fin t, x0.1 i * Pi.single (M := fun _ => ZMod 2) j 1 i = x0.1 j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hsum, hx0j] at h0
        exact one_ne_zero h0
      have hlt : L.map (piZ t) < L1.map (piZ t) :=
        lt_of_le_of_ne hsub (fun heq => hej_notin (heq ▸ hej_in))
      have hrank_lt : Module.finrank (ZMod 2) (L.map (piZ t)) <
          Module.finrank (ZMod 2) (L1.map (piZ t)) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      exact ih L1 hL1_rank hL1_iso hL1_cov (by omega)

/-!
### Part 3: Extraction of `(U, M)` and Proof of `F2_Cover` for `n = 37, t = 73`
-/

theorem exists_f2_cover_37_73 :
    ∃ (U : Matrix (Fin 37) (Fin 73) (ZMod 2)) (M : Matrix (Fin 73) (Fin 73) (ZMod 2)),
      M.IsSymm ∧
      ∀ qX qZ : Fin 37 → ZMod 2, ∃ e : Fin 73 → ZMod 2,
        U.mulVec e = qX ∧
        ∀ j : Fin 73, e j = 1 → (Uᵀ.mulVec qZ + M.mulVec e) j = 1 := by
  obtain ⟨L0, H0, hL0rank, hL0iso, _, _, _, hL0decomp, hS0⟩ :=
    exists_covering_isotropic 73 36 (by decide)
  rw [recBound_73_36, Nat.le_zero, Finset.card_eq_zero] at hS0
  have hL0cov : ∀ z : Vec 73, (∀ x ∈ L0, symp z x = 0) → ∃ l ∈ L0, IsGood (z + l) := by
    intro z hz
    obtain ⟨l0, hl0, h, hhH0, rfl⟩ := hL0decomp z hz
    have hnot : (⟨h, hhH0⟩ : H0) ∉ Finset.univ.filter (fun u : H0 => ∀ l ∈ L0, ¬ IsGood (u.1 + l)) := by
      rw [hS0]; exact Finset.notMem_empty _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
    rcases hnot with ⟨l1, hl1, hgood⟩
    refine ⟨l0 + l1, L0.add_mem hl0 hl1, ?_⟩
    have heq : l0 + h + (l0 + l1) = h + l1 := by
      ext i
      · change l0.1 i + h.1 i + (l0.1 i + l1.1 i) = h.1 i + l1.1 i
        calc l0.1 i + h.1 i + (l0.1 i + l1.1 i)
            = (l0.1 i + l0.1 i) + (h.1 i + l1.1 i) := by ring
          _ = h.1 i + l1.1 i := by rw [zmod2_add_self, zero_add]
      · change l0.2 i + h.2 i + (l0.2 i + l1.2 i) = h.2 i + l1.2 i
        calc l0.2 i + h.2 i + (l0.2 i + l1.2 i)
            = (l0.2 i + l0.2 i) + (h.2 i + l1.2 i) := by ring
          _ = h.2 i + l1.2 i := by rw [zmod2_add_self, zero_add]
    rw [heq]
    exact hgood
  obtain ⟨L, hLrank, hLiso, hLcov, hLinj⟩ :=
    exists_full_z_rank_covering L0 hL0rank hL0iso hL0cov
  let K : Submodule (ZMod 2) (Fin 73 → ZMod 2) := L.map (piZ 73)
  have hpiZ_inj : Function.Injective ((piZ 73).domRestrict L) := by
    intro a b hab
    have hdiff : (a - b).1.2 = 0 := by
      have : a.1.2 = b.1.2 := hab
      ext i; simp [this]
    have h0 := hLinj (a - b).1 (a - b).2 hdiff
    exact sub_eq_zero.mp (Subtype.ext h0)
  have hKrank : Module.finrank (ZMod 2) K = 36 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((piZ 73).domRestrict L)
    have hker0 : LinearMap.ker ((piZ 73).domRestrict L) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hpiZ_inj
    have hrange : LinearMap.range ((piZ 73).domRestrict L) = K := by
      ext y; simp [K, Submodule.mem_map]
    rw [hrange, hker0, finrank_bot, add_zero, hLrank] at hrn
    exact hrn
  let dotMap : (Fin 73 → ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun e => dotProduct y e.1
          map_add' := fun e1 e2 => dotProduct_add y e1.1 e2.1
          map_smul' := fun r e => by simp [dotProduct_smul] }
      map_add' := fun y1 y2 => by ext e; exact add_dotProduct y1 y2 e.1
      map_smul' := fun r y => by ext e; simp [smul_dotProduct] }
  let K_orth : Submodule (ZMod 2) (Fin 73 → ZMod 2) := LinearMap.ker dotMap
  have hdot_surj : Function.Surjective dotMap := by
    intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := K) φ
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    ext ⟨e, heK⟩
    change ∑ i : Fin 73, ψ (Pi.single i 1) * e i = φ ⟨e, heK⟩
    have he_exp : e = ∑ i : Fin 73, e i • Pi.single (M := fun _ => ZMod 2) i 1 := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hψe : ψ e = φ ⟨e, heK⟩ := LinearMap.congr_fun hψ ⟨e, heK⟩
    rw [← hψe]
    conv_rhs => rw [he_exp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hKorth_rank : Module.finrank (ZMod 2) K_orth = 37 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dotMap
    rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top] at hrn
    have hdual : Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) = 36 := by
      let bK := (Module.finBasis (ZMod 2) K).reindex (finCongr hKrank)
      have heq := LinearEquiv.finrank_eq (bK.constr (ZMod 2) (M' := ZMod 2))
      rw [← heq]; simp
    have hdom : Module.finrank (ZMod 2) (Fin 73 → ZMod 2) = 73 := by simp
    rw [hdual, hdom] at hrn
    change 36 + Module.finrank (ZMod 2) K_orth = 73 at hrn
    omega
  let bU : Module.Basis (Fin 37) (ZMod 2) K_orth :=
    (Module.finBasis (ZMod 2) K_orth).reindex (finCongr hKorth_rank)
  let U : Matrix (Fin 37) (Fin 73) (ZMod 2) := fun r j => (bU r).1 j
  have hU_surj : Function.Surjective U.mulVec := by
    intro q
    let φ : K_orth →ₗ[ZMod 2] ZMod 2 := bU.constr (ZMod 2) q
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := K_orth) φ
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    ext r
    change ∑ i : Fin 73, (bU r).1 i * ψ (Pi.single i 1) = q r
    have hbr_exp : (bU r).1 = ∑ i : Fin 73, (bU r).1 i • Pi.single (M := fun _ => ZMod 2) i 1 := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h1 : ψ (bU r).1 = q r := by
      have := LinearMap.congr_fun hψ (bU r)
      simpa [φ] using this
    rw [← h1]
    conv_rhs => rw [hbr_exp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
  have hK_le_ker : K ≤ LinearMap.ker U.mulVecLin := by
    intro e heK
    rw [LinearMap.mem_ker]
    ext r
    change dotProduct (bU r).1 e = 0
    exact LinearMap.congr_fun (bU r).2 ⟨e, heK⟩
  have hU_ker : ∀ e : Fin 73 → ZMod 2, U.mulVec e = 0 ↔ e ∈ K := by
    have hker_rank : Module.finrank (ZMod 2) (LinearMap.ker U.mulVecLin) = 36 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
      have hrg : LinearMap.range U.mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr hU_surj
      rw [hrg, finrank_top] at hrn
      have h1 : Module.finrank (ZMod 2) (Fin 37 → ZMod 2) = 37 := by simp
      have h2 : Module.finrank (ZMod 2) (Fin 73 → ZMod 2) = 73 := by simp
      omega
    have hker_eq : K = LinearMap.ker U.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hK_le_ker (by rw [hKrank, hker_rank])
    intro e
    rw [hker_eq]
    rfl
  let piZL : L ≃ₗ[ZMod 2] K :=
    LinearEquiv.ofBijective ((piZ 73).submoduleMap L)
      ⟨fun a b hab => hpiZ_inj (congrArg Subtype.val hab),
       fun ⟨y, x, hxL, hxy⟩ => ⟨⟨x, hxL⟩, Subtype.ext hxy⟩⟩
  let f : K →ₗ[ZMod 2] (Fin 73 → ZMod 2) :=
    (LinearMap.fst (ZMod 2) (Fin 73 → ZMod 2) (Fin 73 → ZMod 2)).comp
      (L.subtype.comp piZL.symm.toLinearMap)
  have hf_mem : ∀ e : K, (f e, e.1) ∈ L := by
    intro e
    have hval : (piZL.symm e).1.2 = e.1 := congrArg Subtype.val (piZL.apply_symm_apply e)
    have hpair : (f e, e.1) = (piZL.symm e).1 := by
      apply Prod.ext
      · rfl
      · exact hval.symm
    rw [hpair]
    exact (piZL.symm e).2
  have hf_symm : ∀ e1 e2 : K, dotProduct (f e1) e2.1 = dotProduct (f e2) e1.1 := by
    intro e1 e2
    have h0 := hLiso (f e1, e1.1) (hf_mem e1) (f e2, e2.1) (hf_mem e2)
    unfold symp at h0
    have hsum : dotProduct (f e1) e2.1 + dotProduct (f e2) e1.1 = 0 := by
      simp only [dotProduct]
      rw [← Finset.sum_add_distrib]
      convert h0 using 2 with i
      ring
    calc dotProduct (f e1) e2.1
        = dotProduct (f e1) e2.1 + (dotProduct (f e2) e1.1 + dotProduct (f e2) e1.1) := by
          rw [zmod2_add_self, add_zero]
      _ = (dotProduct (f e1) e2.1 + dotProduct (f e2) e1.1) + dotProduct (f e2) e1.1 := by ring
      _ = dotProduct (f e2) e1.1 := by rw [hsum, zero_add]
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  let pK : (Fin 73 → ZMod 2) →ₗ[ZMod 2] K := Submodule.projectionOnto K C hKC
  have hpK_mem : ∀ x ∈ K, (pK x).1 = x := fun x hx =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hKC ⟨x, hx⟩)
  let β : (Fin 73 → ZMod 2) → (Fin 73 → ZMod 2) → ZMod 2 :=
    fun x y => dotProduct (f (pK x)) y + dotProduct (f (pK y)) (x - (pK x).1)
  have hβ_symm : ∀ x y, β x y = β y x := by
    intro x y
    simp only [β]
    have h1 : dotProduct (f (pK x)) y =
        dotProduct (f (pK x)) (pK y).1 + dotProduct (f (pK x)) (y - (pK y).1) := by
      rw [← dotProduct_add]
      exact congrArg (dotProduct (f (pK x))) (add_sub_cancel (pK y).1 y).symm
    have h2 : dotProduct (f (pK y)) x =
        dotProduct (f (pK y)) (pK x).1 + dotProduct (f (pK y)) (x - (pK x).1) := by
      rw [← dotProduct_add]
      exact congrArg (dotProduct (f (pK y))) (add_sub_cancel (pK x).1 x).symm
    rw [h1, h2, hf_symm (pK x) (pK y)]
    ring
  have hβ_add_right : ∀ x y1 y2, β x (y1 + y2) = β x y1 + β x y2 := by
    intro x y1 y2
    simp only [β, map_add, dotProduct_add, add_dotProduct]
    ring
  have hβ_smul_right : ∀ x (r : ZMod 2) y, β x (r • y) = r * β x y := by
    intro x r y
    simp only [β, map_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hβ_K : ∀ e : K, ∀ y, β e.1 y = dotProduct (f e) y := by
    intro e y
    simp only [β]
    have hp : pK e.1 = e := Subtype.ext (hpK_mem e.1 e.2)
    rw [hp, sub_self, dotProduct_zero, add_zero]
  let M : Matrix (Fin 73) (Fin 73) (ZMod 2) := fun p q => β (Pi.single p 1) (Pi.single q 1)
  have hM_symm : M.IsSymm := by
    ext p q
    exact hβ_symm (Pi.single q 1) (Pi.single p 1)
  have hM_mulVec_K : ∀ e : K, M.mulVec e.1 = f e := by
    intro e
    ext p
    have he_exp : e.1 = ∑ q : Fin 73, e.1 q • Pi.single (M := fun _ => ZMod 2) q 1 := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hβ_sum : ∀ s : Finset (Fin 73), ∀ g : Fin 73 → (Fin 73 → ZMod 2),
        β (Pi.single p 1) (∑ q ∈ s, g q) = ∑ q ∈ s, β (Pi.single p 1) (g q) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, β, map_zero, dotProduct_zero, zero_dotProduct, add_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hβ_add_right, ih, Finset.sum_insert ha]
    calc (M.mulVec e.1) p
        = ∑ q : Fin 73, β (Pi.single p 1) (Pi.single q 1) * e.1 q := rfl
      _ = ∑ q : Fin 73, β (Pi.single p 1) (e.1 q • Pi.single q 1) := by
          apply Finset.sum_congr rfl
          intro q _; rw [hβ_smul_right, mul_comm]
      _ = β (Pi.single p 1) e.1 := by
          rw [← hβ_sum]
          exact congrArg (β (Pi.single p 1)) he_exp.symm
      _ = β e.1 (Pi.single p 1) := hβ_symm _ _
      _ = dotProduct (f e) (Pi.single p 1) := hβ_K e _
      _ = f e p := by
          simp only [dotProduct]
          rw [Finset.sum_eq_single p]
          · simp
          · intro j _ hjp; simp [Pi.single_eq_of_ne hjp]
          · intro hp; exact absurd (Finset.mem_univ p) hp
  refine ⟨U, M, hM_symm, ?_⟩
  intro qX qZ
  obtain ⟨e0, he0⟩ := hU_surj qX
  let u : Vec 73 := (Uᵀ.mulVec qZ + M.mulVec e0, e0)
  have hu_perp : ∀ x ∈ L, symp u x = 0 := by
    intro x hxL
    have hx2K : x.2 ∈ K := ⟨x, hxL, rfl⟩
    have hx_eq : x = (M.mulVec x.2, x.2) := by
      have hmem := hf_mem ⟨x.2, hx2K⟩
      have hdiff : (x - (f ⟨x.2, hx2K⟩, x.2)).2 = 0 := by simp
      have h0 := hLinj (x - (f ⟨x.2, hx2K⟩, x.2)) (L.sub_mem hxL hmem) hdiff
      have hx1 : x = (f ⟨x.2, hx2K⟩, x.2) := sub_eq_zero.mp h0
      rw [hM_mulVec_K ⟨x.2, hx2K⟩]
      exact hx1
    rw [hx_eq]
    unfold symp
    have hdot1 : dotProduct (Uᵀ.mulVec qZ) x.2 = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, (hU_ker x.2).mpr hx2K,
          zero_dotProduct]
    have hdot2 : dotProduct (M.mulVec e0) x.2 = dotProduct e0 (M.mulVec x.2) := by
      calc dotProduct (M.mulVec e0) x.2
          = dotProduct x.2 (M.mulVec e0) := dotProduct_comm _ _
        _ = dotProduct (x.2 ᵥ* M) e0 := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (Mᵀ.mulVec x.2) e0 := by rw [Matrix.mulVec_transpose]
        _ = dotProduct (M.mulVec x.2) e0 := by rw [hM_symm.eq]
        _ = dotProduct e0 (M.mulVec x.2) := dotProduct_comm _ _
    have hcalc : ∑ i : Fin 73, ((Uᵀ.mulVec qZ + M.mulVec e0) i * x.2 i + e0 i * (M.mulVec x.2) i) =
        dotProduct (Uᵀ.mulVec qZ) x.2 + (dotProduct (M.mulVec e0) x.2 + dotProduct e0 (M.mulVec x.2)) := by
      simp only [dotProduct, Pi.add_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hcalc, hdot1, hdot2, zmod2_add_self, add_zero]
  obtain ⟨l, hlL, hgood⟩ := hLcov u hu_perp
  have hl2K : l.2 ∈ K := ⟨l, hlL, rfl⟩
  have hl1 : l.1 = M.mulVec l.2 := by
    have hmem := hf_mem ⟨l.2, hl2K⟩
    have hdiff : (l - (f ⟨l.2, hl2K⟩, l.2)).2 = 0 := by simp
    have h0 := hLinj (l - (f ⟨l.2, hl2K⟩, l.2)) (L.sub_mem hlL hmem) hdiff
    have hl_eq : l = (f ⟨l.2, hl2K⟩, l.2) := sub_eq_zero.mp h0
    rw [hM_mulVec_K ⟨l.2, hl2K⟩]
    conv_lhs => rw [hl_eq]
  refine ⟨e0 + l.2, ?_, ?_⟩
  · rw [Matrix.mulVec_add, he0, (hU_ker l.2).mpr hl2K, add_zero]
  · intro j hj
    have hgoodj := hgood j
    simp only [u, Prod.fst_add, Prod.snd_add, hl1] at hgoodj
    have hlin : Uᵀ.mulVec qZ + M.mulVec (e0 + l.2) = Uᵀ.mulVec qZ + M.mulVec e0 + M.mulVec l.2 := by
      rw [Matrix.mulVec_add, add_assoc]
    rw [hlin]
    exact hgoodj hj

end ClassicalSymp


/-!
### Part 4: Explicit Clifford+T Circuit Construction and Exact Pauli Conjugation
-/

section QuantumCircuit

open scoped BigOperators Matrix
open Boundless.Problems.Curated.TDopedInformationalCompletenessTCount

def bXor {N : ℕ} (a b : Basis N) : Basis N := fun i => xor (a i) (b i)

def bSingle {N : ℕ} (i : Fin N) : Basis N := fun j => decide (j = i)

def bSign (b : Bool) : ℂ := if b then -1 else 1

lemma bSign_xor (a b : Bool) : bSign (xor a b) = bSign a * bSign b := by
  cases a <;> cases b <;> simp [bSign]

lemma bSign_mul_self (a : Bool) : bSign a * bSign a = 1 := by
  cases a <;> simp [bSign]

lemma star_bSign (a : Bool) : star (bSign a) = bSign a := by
  cases a <;> simp [bSign]

lemma bXor_comm {N : ℕ} (a b : Basis N) : bXor a b = bXor b a := by
  funext i; exact Bool.xor_comm (a i) (b i)

lemma bXor_assoc {N : ℕ} (a b c : Basis N) : bXor (bXor a b) c = bXor a (bXor b c) := by
  funext i; exact Bool.xor_assoc (a i) (b i) (c i)

lemma bXor_self {N : ℕ} (a : Basis N) : bXor a a = fun _ => false := by
  funext i; exact Bool.xor_self (a i)

lemma bXor_false_right {N : ℕ} (a : Basis N) : bXor a (fun _ => false) = a := by
  funext i; exact Bool.xor_false (a i)

lemma bXor_false_left {N : ℕ} (a : Basis N) : bXor (fun _ => false) a = a := by
  funext i; exact Bool.false_xor (a i)

def zChar {N : ℕ} (z b : Basis N) : ℂ :=
  ∏ i : Fin N, if z i then bSign (b i) else 1

lemma zChar_eq_and {N : ℕ} (z b : Basis N) :
    zChar z b = ∏ i : Fin N, if z i && b i then (-1 : ℂ) else 1 := by
  unfold zChar
  apply Finset.prod_congr rfl
  intro i _
  cases z i <;> cases b i <;> simp [bSign]

lemma zChar_comm {N : ℕ} (z b : Basis N) : zChar z b = zChar b z := by
  rw [zChar_eq_and, zChar_eq_and]
  apply Finset.prod_congr rfl
  intro i _
  rw [Bool.and_comm]

lemma zChar_bXor_right {N : ℕ} (z a b : Basis N) :
    zChar z (bXor a b) = zChar z a * zChar z b := by
  unfold zChar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases z i <;> simp [bXor, bSign_xor]

lemma zChar_bXor_left {N : ℕ} (z1 z2 b : Basis N) :
    zChar (bXor z1 z2) b = zChar z1 b * zChar z2 b := by
  rw [zChar_comm, zChar_bXor_right, zChar_comm b z1, zChar_comm b z2]

lemma zChar_false_right {N : ℕ} (z : Basis N) : zChar z (fun _ => false) = 1 := by
  simp [zChar, bSign]

lemma zChar_false_left {N : ℕ} (b : Basis N) : zChar (fun _ => false) b = 1 := by
  simp [zChar]

lemma zChar_mul_self {N : ℕ} (z b : Basis N) : zChar z b * zChar z b = 1 := by
  rw [← zChar_bXor_right, bXor_self, zChar_false_right]

lemma zChar_ne_zero {N : ℕ} (z b : Basis N) : zChar z b ≠ 0 := by
  intro h
  have h1 := zChar_mul_self z b
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

lemma star_zChar {N : ℕ} (z b : Basis N) : star (zChar z b) = zChar z b := by
  unfold zChar
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases z i <;> simp [star_bSign]

lemma zChar_single_left {N : ℕ} (q : Fin N) (b : Basis N) :
    zChar (bSingle q) b = bSign (b q) := by
  unfold zChar
  rw [Finset.prod_eq_single q]
  · simp [bSingle]
  · intro i _ hiq; simp [bSingle, hiq]
  · intro hq; exact absurd (Finset.mem_univ q) hq

lemma zChar_update_right {N : ℕ} (z b : Basis N) (q : Fin N) (v : Bool) :
    zChar z (Function.update b q v) =
      zChar z b * (if z q then bSign (xor (b q) v) else 1) := by
  have h1 : Function.update b q v = bXor b (fun i => if i = q then xor (b q) v else false) := by
    funext i
    by_cases hi : i = q
    · subst hi; simp [bXor]
    · simp [bXor, hi]
  rw [h1, zChar_bXor_right]
  congr 1
  unfold zChar
  rw [Finset.prod_eq_single q]
  · simp
  · intro i _ hiq; simp [hiq, bSign]
  · intro hq; exact absurd (Finset.mem_univ q) hq

lemma zChar_update_left {N : ℕ} (z b : Basis N) (q : Fin N) (v : Bool) :
    zChar (Function.update z q v) b =
      zChar z b * (if xor (z q) v then bSign (b q) else 1) := by
  rw [zChar_comm, zChar_update_right, zChar_comm b z]
  congr 1
  cases z q <;> cases v <;> cases b q <;> simp [bSign]

def zPow {N : ℕ} (z : Basis N) : Matrix (Basis N) (Basis N) ℂ :=
  Matrix.diagonal (zChar z)

def pauliXZ {N : ℕ} (x z : Basis N) : Matrix (Basis N) (Basis N) ℂ :=
  fun a b => if a = bXor b x then zChar z b else 0

lemma pauliXZ_zero_left {N : ℕ} (z : Basis N) : pauliXZ (fun _ => false) z = zPow z := by
  ext a b
  simp only [pauliXZ, zPow, Matrix.diagonal_apply, bXor_false_right]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

lemma pauliXZ_mul {N : ℕ} (x1 z1 x2 z2 : Basis N) :
    pauliXZ x1 z1 * pauliXZ x2 z2 =
      (zChar z1 x2) • pauliXZ (bXor x1 x2) (bXor z1 z2) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauliXZ]
  rw [Finset.sum_eq_single (bXor b x2)]
  · simp only [↓reduceIte]
    have hcond : (a = bXor (bXor b x2) x1) ↔ (a = bXor b (bXor x1 x2)) := by
      rw [bXor_assoc, bXor_comm x2 x1]
    by_cases h : a = bXor b (bXor x1 x2)
    · have h' : a = bXor (bXor b x2) x1 := hcond.mpr h
      rw [ite_eq_left_iff.mpr (fun hh => absurd h' hh),
          ite_eq_left_iff.mpr (fun hh => absurd h hh), zChar_bXor_right, zChar_bXor_left]
      ring
    · have h' : a ≠ bXor (bXor b x2) x1 := fun hh => h (hcond.mp hh)
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh h'), zero_mul,
          ite_eq_right_iff.mpr (fun hh => absurd hh h), mul_zero]
  · intro c _ hc
    simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliXZ_comm_rel {N : ℕ} (x1 z1 x2 z2 : Basis N) :
    pauliXZ x1 z1 * pauliXZ x2 z2 =
      (zChar z1 x2 * zChar z2 x1) • (pauliXZ x2 z2 * pauliXZ x1 z1) := by
  rw [pauliXZ_mul, pauliXZ_mul, smul_smul, bXor_comm x2 x1, bXor_comm z2 z1]
  congr 1
  rw [mul_assoc, zChar_mul_self, mul_one]

lemma zPow_conjTranspose {N : ℕ} (z : Basis N) : (zPow z)ᴴ = zPow z := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  simp only [zPow, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h; simp [star_zChar]
  · simp [h, Ne.symm h]

lemma zPow_mul_self {N : ℕ} (z : Basis N) : zPow z * zPow z = 1 := by
  ext a b
  simp only [zPow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
    zChar_mul_self]

lemma pauliXZ_span_top (n : ℕ) :
    Submodule.span ℂ (Set.range (fun p : Basis n × Basis n => pauliXZ p.1 p.2)) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hA : A = ∑ s : Basis n, ∑ s' : Basis n, A s s' • Matrix.single s s' (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro s' _ hs'; simp [hs']
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro s' _
      simp [hs]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hA]
  apply Submodule.sum_mem
  intro s _
  apply Submodule.sum_mem
  intro s' _
  apply Submodule.smul_mem
  have hunit : Matrix.single s s' (1 : ℂ) =
      ((2 : ℂ) ^ n)⁻¹ • ∑ z : Basis n, (zChar z s') • pauliXZ (bXor s s') z := by
    ext a b
    simp only [Matrix.single_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauliXZ]
    have hsum : ∑ z : Basis n, zChar z s' * (if a = bXor b (bXor s s') then zChar z b else 0) =
        if a = bXor b (bXor s s') then (if b = s' then (2 : ℂ) ^ n else 0) else 0 := by
      by_cases hab : a = bXor b (bXor s s')
      · simp only [hab, ↓reduceIte]
        have hchar : ∑ z : Basis n, zChar z s' * zChar z b =
            ∏ i : Fin n, ((1 : ℂ) + bSign (xor (s' i) (b i))) := by
          have h1 : ∀ z : Basis n, zChar z s' * zChar z b =
              ∏ i : Fin n, if z i then bSign (xor (s' i) (b i)) else 1 := by
            intro z; rw [← zChar_bXor_right]; rfl
          simp_rw [h1]
          have hps := Fintype.prod_sum
            (fun (i : Fin n) (u : Bool) => if u then bSign (xor (s' i) (b i)) else (1 : ℂ))
          rw [← hps]
          apply Finset.prod_congr rfl
          intro i _
          simp [add_comm]
        rw [hchar]
        by_cases hbs : b = s'
        · subst hbs
          simp only [↓reduceIte, Bool.xor_self, bSign, Bool.false_eq_true]
          have : ∏ _i : Fin n, ((1 : ℂ) + 1) = (2 : ℂ) ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
          exact this
        · simp only [hbs, ↓reduceIte]
          have hex : ∃ i : Fin n, s' i ≠ b i := by
            by_contra hall
            push Not at hall
            exact hbs (funext (fun i => (hall i).symm))
          rcases hex with ⟨i, hi⟩
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          have hxor : xor (s' i) (b i) = true := by
            cases hs' : s' i <;> cases hb' : b i <;>
            simp only [hs', hb'] at hi ⊢ <;> first | contradiction | rfl
          simp only [hxor, bSign, ↓reduceIte]; ring
      · simp [hab]
    rw [hsum]
    by_cases h1 : s = a ∧ s' = b
    · rcases h1 with ⟨rfl, rfl⟩
      have hab : s = bXor s' (bXor s s') := by
        funext i; unfold bXor; cases s i <;> cases s' i <;> rfl
      rw [ite_eq_left_iff.mpr (fun hh => absurd ⟨rfl, rfl⟩ hh),
          ite_eq_left_iff.mpr (fun hh => absurd hab hh),
          ite_eq_left_iff.mpr (fun hh => absurd rfl hh)]
      have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      exact (inv_mul_cancel₀ h2n).symm
    · rw [ite_eq_right_iff.mpr (fun hh => absurd hh h1)]
      by_cases hab : a = bXor b (bXor s s')
      · by_cases hbs : b = s'
        · subst hbs
          have has : s = a := by
            rw [hab]; funext i; unfold bXor; cases s i <;> cases b i <;> rfl
          exact absurd ⟨has, rfl⟩ h1
        · simp only [hab, hbs, ↓reduceIte, mul_zero]
      · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hab), mul_zero]
  rw [hunit]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro z _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(bXor s s', z), rfl⟩

/-!
#### Gate Matrix Lemmas (`circuitMatrix`, unitarity, conjugation)
-/

lemma circuitMatrix_nil {N : ℕ} : circuitMatrix ([] : List (Gate N)) = 1 := rfl

lemma circuitMatrix_cons {N : ℕ} (g : Gate N) (L : List (Gate N)) :
    circuitMatrix (g :: L) = circuitMatrix L * gateMatrix g := by
  unfold circuitMatrix
  simp only [List.foldl_cons, mul_one]
  suffices h : ∀ (L : List (Gate N)) (M : Matrix (Basis N) (Basis N) ℂ),
      L.foldl (fun A x => gateMatrix x * A) M = L.foldl (fun A x => gateMatrix x * A) 1 * M by
    exact h L (gateMatrix g)
  intro L
  induction L with
  | nil => intro M; simp
  | cons x xs ih =>
    intro M
    simp only [List.foldl_cons, mul_one]
    rw [ih (gateMatrix x * M), ih (gateMatrix x), Matrix.mul_assoc]

lemma circuitMatrix_append {N : ℕ} (L1 L2 : List (Gate N)) :
    circuitMatrix (L1 ++ L2) = circuitMatrix L2 * circuitMatrix L1 := by
  induction L1 with
  | nil => simp [circuitMatrix_nil]
  | cons g gs ih =>
    simp only [List.cons_append, circuitMatrix_cons, ih, Matrix.mul_assoc]

lemma circuitMatrix_singleton {N : ℕ} (g : Gate N) :
    circuitMatrix [g] = gateMatrix g := by
  simp [circuitMatrix_cons, circuitMatrix_nil]

lemma tCount_append {N : ℕ} (L1 L2 : List (Gate N)) :
    tCount (L1 ++ L2) = tCount L1 + tCount L2 := by
  simp [tCount, List.filter_append]

lemma wellFormed_append {N : ℕ} (L1 L2 : List (Gate N)) :
    WellFormed (L1 ++ L2) ↔ WellFormed L1 ∧ WellFormed L2 := by
  simp only [WellFormed, List.mem_append]
  constructor
  · intro h; exact ⟨fun c t h1 => h c t (Or.inl h1), fun c t h2 => h c t (Or.inr h2)⟩
  · rintro ⟨h1, h2⟩ c t (hm | hm)
    · exact h1 c t hm
    · exact h2 c t hm

lemma gateMatrix_H_conjTranspose {N : ℕ} (q : Fin N) :
    (gateMatrix (.H q))ᴴ = gateMatrix (.H q) := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  simp only [gateMatrix]
  have hiff : (∀ j, j ≠ q → b j = a j) ↔ (∀ j, j ≠ q → a j = b j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ q → a j = b j
  · have h' := hiff.mpr h
    rw [ite_eq_left_iff.mpr (fun hh => absurd h' hh), ite_eq_left_iff.mpr (fun hh => absurd h hh), star_mul']
    have h1 : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have h2 : star (if b q = true ∧ a q = true then (-1 : ℂ) else 1) =
        if a q = true ∧ b q = true then (-1 : ℂ) else 1 := by
      cases a q <;> cases b q <;> simp
    rw [h1, h2, mul_comm]
  · have h' : ¬ (∀ j, j ≠ q → b j = a j) := fun hh => h (hiff.mp hh)
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh h'),
        ite_eq_right_iff.mpr (fun hh => absurd hh h), star_zero]

lemma gateMatrix_H_mul_self {N : ℕ} (q : Fin N) :
    gateMatrix (.H q) * gateMatrix (.H q) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [gateMatrix]
  by_cases hother : ∀ j, j ≠ q → a j = b j
  · let c0 : Basis N := Function.update a q false
    let c1 : Basis N := Function.update a q true
    have hne : c0 ≠ c1 := by
      intro h; have := congrFun h q; simp [c0, c1] at this
    have hsupp : ∀ c : Basis N, c ∉ ({c0, c1} : Finset (Basis N)) →
        (if ∀ j, j ≠ q → a j = c j then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a q = true ∧ c q = true then -1 else 1) else 0) *
        (if ∀ j, j ≠ q → c j = b j then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if c q = true ∧ b q = true then -1 else 1) else 0) = 0 := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      have hfail : ¬ (∀ j, j ≠ q → a j = c j) := by
        intro hall
        cases hcq : c q
        · apply hc.1; funext j; by_cases hj : j = q
          · subst hj; simp [c0, hcq]
          · simp [c0, hj, (hall j hj).symm]
        · apply hc.2; funext j; by_cases hj : j = q
          · subst hj; simp [c1, hcq]
          · simp [c1, hj, (hall j hj).symm]
      simp [hfail]
    have hsub := Finset.sum_subset (Finset.subset_univ ({c0, c1} : Finset (Basis N)))
      (fun c _ hc => hsupp c hc)
    rw [← hsub, Finset.sum_pair hne]
    have hc0a : ∀ j, j ≠ q → a j = c0 j := fun j hj => by simp [c0, hj]
    have hc0b : ∀ j, j ≠ q → c0 j = b j := fun j hj => by simp [c0, hj, hother j hj]
    have hc1a : ∀ j, j ≠ q → a j = c1 j := fun j hj => by simp [c1, hj]
    have hc1b : ∀ j, j ≠ q → c1 j = b j := fun j hj => by simp [c1, hj, hother j hj]
    rw [ite_eq_left_iff.mpr (fun hh => absurd hc0a hh),
        ite_eq_left_iff.mpr (fun hh => absurd hc0b hh),
        ite_eq_left_iff.mpr (fun hh => absurd hc1a hh),
        ite_eq_left_iff.mpr (fun hh => absurd hc1b hh)]
    simp only [c0, c1, Function.update_self]
    have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      cases a q
      · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, mul_one]
        rw [hinv2]; norm_num
      · simp only [Bool.false_eq_true, true_and, and_false, false_and, ↓reduceIte, mul_one,
          mul_neg, neg_mul, neg_neg]
        rw [hinv2]; norm_num
    · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hab)]
      have haqbq : a q ≠ b q := by
        intro heq; apply hab; funext j; by_cases hj : j = q
        · subst hj; exact heq
        · exact hother j hj
      cases ha : a q <;> cases hb : b q <;> simp_all
  · have hne : a ≠ b := fun h => hother (fun j _ => congrFun h j)
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh hne)]
    apply Finset.sum_eq_zero
    intro c _
    by_cases h1 : ∀ j, j ≠ q → a j = c j
    · have h2 : ¬ (∀ j, j ≠ q → c j = b j) := fun hc => hother (fun j hj => (h1 j hj).trans (hc j hj))
      simp [h2]
    · simp [h1]

lemma gateMatrix_S_conjTranspose_mul {N : ℕ} (q : Fin N) :
    (gateMatrix (.S q))ᴴ * gateMatrix (.S q) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.conjTranspose_apply]
  simp only [gateMatrix]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; cases ha : a q <;> simp
    · simp [hab]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma gateMatrix_S_mul_conjTranspose {N : ℕ} (q : Fin N) :
    gateMatrix (.S q) * (gateMatrix (.S q))ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.conjTranspose_apply]
  simp only [gateMatrix]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; cases ha : a q <;> simp
    · simp [hab, Ne.symm hab]
  · intro c _ hc; simp [hc.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma gateMatrix_S_pow3_eq_conjTranspose {N : ℕ} (q : Fin N) :
    gateMatrix (.S q) * gateMatrix (.S q) * gateMatrix (.S q) = (gateMatrix (.S q))ᴴ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [Matrix.mul_apply]
  simp only [gateMatrix]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; cases ha : a q <;> simp
      · simp [hab, Ne.symm hab]
    · intro c _ hc; simp [hc.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro c _ hc
    have h0 : ∑ x : Basis N, (if a = x then if a q = true then Complex.I else 1 else 0) *
        (if x = c then if x q = true then Complex.I else 1 else 0) = 0 := by
      rw [Finset.sum_eq_single a]
      · simp [hc.symm]
      · intro d _ hd; simp [hd.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma cnotFun_invol {N : ℕ} (c t : Fin N) (hct : c ≠ t) (y : Basis N) :
    Function.update (Function.update y t (xor (y t) (y c))) t
      (xor (Function.update y t (xor (y t) (y c)) t)
           (Function.update y t (xor (y t) (y c)) c)) = y := by
  funext i
  by_cases hit : i = t
  · subst hit
    simp only [Function.update_self, Function.update_of_ne hct]
    cases y c <;> cases y i <;> rfl
  · simp [hit]

lemma gateMatrix_CNOT_conjTranspose {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (gateMatrix (.CNOT c t))ᴴ = gateMatrix (.CNOT c t) := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  simp only [gateMatrix]
  have hiff : (b = Function.update a t (xor (a t) (a c))) ↔
      (a = Function.update b t (xor (b t) (b c))) := by
    constructor
    · intro h; rw [h]; exact (cnotFun_invol c t hct a).symm
    · intro h; rw [h]; exact (cnotFun_invol c t hct b).symm
  by_cases h : a = Function.update b t (xor (b t) (b c))
  · rw [ite_eq_left_iff.mpr (fun hh => absurd (hiff.mpr h) hh),
        ite_eq_left_iff.mpr (fun hh => absurd h hh), star_one]
  · have h' : b ≠ Function.update a t (xor (a t) (a c)) := fun hh => h (hiff.mp hh)
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh h'),
        ite_eq_right_iff.mpr (fun hh => absurd hh h), star_zero]

lemma gateMatrix_CNOT_mul_self {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    gateMatrix (.CNOT c t) * gateMatrix (.CNOT c t) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [gateMatrix]
  rw [Finset.sum_eq_single (Function.update b t (xor (b t) (b c)))]
  · rw [cnotFun_invol c t hct b]; simp
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma gateMatrix_H_conj_pauliXZ {N : ℕ} (q : Fin N) (x z : Basis N) :
    (gateMatrix (.H q))ᴴ * pauliXZ x z * gateMatrix (.H q) =
      (if x q && z q then (-1 : ℂ) else 1) •
        pauliXZ (Function.update x q (z q)) (Function.update z q (x q)) := by
  rw [gateMatrix_H_conjTranspose]
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Matrix.mul_apply]
  simp only [gateMatrix, pauliXZ]
  let x' := Function.update x q (z q)
  by_cases hother : ∀ j, j ≠ q → a j = xor (b j) (x j)
  · let b0 : Basis N := Function.update b q false
    let b1 : Basis N := Function.update b q true
    have hbne : b0 ≠ b1 := by
      intro h; have := congrFun h q; simp [b0, b1] at this
    have hsupp2 : ∀ c2 : Basis N, c2 ∉ ({b0, b1} : Finset (Basis N)) →
        (∑ c1 : Basis N,
          (if ∀ j, j ≠ q → a j = c1 j then
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a q = true ∧ c1 q = true then -1 else 1) else 0) *
          (if c1 = bXor c2 x then zChar z c2 else 0)) *
        (if ∀ j, j ≠ q → c2 j = b j then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if c2 q = true ∧ b q = true then -1 else 1) else 0) = 0 := by
      intro c2 hc2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc2
      have hfail : ¬ (∀ j, j ≠ q → c2 j = b j) := by
        intro hall
        cases hc2q : c2 q
        · apply hc2.1; funext j; by_cases hj : j = q
          · subst hj; simp [b0, hc2q]
          · simp [b0, hj, hall j hj]
        · apply hc2.2; funext j; by_cases hj : j = q
          · subst hj; simp [b1, hc2q]
          · simp [b1, hj, hall j hj]
      simp [hfail]
    have hsub := Finset.sum_subset (Finset.subset_univ ({b0, b1} : Finset (Basis N)))
      (fun c _ hc => hsupp2 c hc)
    rw [← hsub, Finset.sum_pair hbne]
    have hinner : ∀ (u : Bool),
        let bu := Function.update b q u
        (∑ c1 : Basis N,
          (if ∀ j, j ≠ q → a j = c1 j then
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a q = true ∧ c1 q = true then -1 else 1) else 0) *
          (if c1 = bXor bu x then zChar z bu else 0)) *
        (if ∀ j, j ≠ q → bu j = b j then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if bu q = true ∧ b q = true then -1 else 1) else 0) =
        (2 : ℂ)⁻¹ * zChar z b * (if z q then bSign (xor (b q) u) else 1) *
          (if a q = true ∧ xor u (x q) = true then -1 else 1) *
          (if u = true ∧ b q = true then -1 else 1) := by
      intro u bu
      rw [Finset.sum_eq_single (bXor bu x)]
      · have h1 : ∀ j, j ≠ q → a j = (bXor bu x) j := fun j hj => by
          simp [bXor, bu, hj, hother j hj]
        have h2 : ∀ j, j ≠ q → bu j = b j := fun j hj => by simp [bu, hj]
        have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        rw [ite_eq_left_iff.mpr (fun hh => absurd h1 hh),
            ite_eq_left_iff.mpr (fun hh => absurd h2 hh)]
        simp only [bXor, bu, Function.update_self, zChar_update_right]
        calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a q = true ∧ xor u (x q) = true then -1 else 1)) *
              (zChar z b * (if z q then bSign (xor (b q) u) else 1)) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if u = true ∧ b q = true then -1 else 1))
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              zChar z b * (if z q then bSign (xor (b q) u) else 1) *
              (if a q = true ∧ xor u (x q) = true then -1 else 1) *
              (if u = true ∧ b q = true then -1 else 1) := by ring
          _ = _ := by rw [hinv2]
      · intro c1 _ hc1; simp [hc1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner false, hinner true]
    have hcond : (a = bXor b x') ↔ (a q = xor (b q) (z q)) := by
      constructor
      · intro h; simpa [bXor, x'] using congrFun h q
      · intro hq
        funext j
        by_cases hj : j = q
        · subst hj; simpa [bXor, x'] using hq
        · simp [bXor, x', hj, hother j hj]
    change _ = (if x q && z q then (-1 : ℂ) else 1) *
      (if a = bXor b x' then zChar (Function.update z q (x q)) b else 0)
    rw [zChar_update_left]
    by_cases haq : a q = xor (b q) (z q)
    · rw [ite_eq_left_iff.mpr (fun hh => absurd (hcond.mpr haq) hh), haq]
      cases x q <;> cases z q <;> cases b q <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, and_true, and_false,
          ↓reduceIte, bSign] <;> ring
    · rw [ite_eq_right_iff.mpr (fun hh => absurd (hcond.mp hh) haq), mul_zero]
      cases hxq : x q <;> cases hzq : z q <;> cases hbq : b q <;> cases haq' : a q <;>
        simp only [hzq, hbq, haq', Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, and_true, and_false, ↓reduceIte, bSign] at haq ⊢ <;>
        first | contradiction | ring
  · have hne : a ≠ bXor b x' := fun h => hother (fun j hj => by simpa [bXor, x', hj] using congrFun h j)
    change _ = (if x q && z q then (-1 : ℂ) else 1) *
      (if a = bXor b x' then zChar (Function.update z q (x q)) b else 0)
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh hne), mul_zero]
    apply Finset.sum_eq_zero
    intro c2 _
    by_cases hc2b : ∀ j, j ≠ q → c2 j = b j
    · suffices h0 : ∑ c1 : Basis N,
          (if ∀ j, j ≠ q → a j = c1 j then
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a q = true ∧ c1 q = true then -1 else 1) else 0) *
          (if c1 = bXor c2 x then zChar z c2 else 0) = 0 by
        rw [h0, zero_mul]
      rw [Finset.sum_eq_single (bXor c2 x)]
      · have hfail : ¬ (∀ j, j ≠ q → a j = (bXor c2 x) j) := by
          intro hall; apply hother; intro j hj; simpa [bXor, hc2b j hj] using hall j hj
        simp [hfail]
      · intro c1 _ hc1; simp [hc1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hc2b]

lemma gateMatrix_S_conj_pauliXZ {N : ℕ} (q : Fin N) (x z : Basis N) :
    (gateMatrix (.S q))ᴴ * pauliXZ x z * gateMatrix (.S q) =
      (if x q then -Complex.I else 1) •
        pauliXZ x (Function.update z q (xor (z q) (x q))) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [gateMatrix, pauliXZ]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      by_cases hab : a = bXor b x
      · rw [ite_eq_left_iff.mpr (fun hh => absurd hab hh),
            ite_eq_left_iff.mpr (fun hh => absurd hab hh), zChar_update_left]
        have haq : a q = xor (b q) (x q) := by simpa [bXor] using congrFun hab q
        rw [haq]
        cases x q <;> cases b q <;> cases z q <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, bSign, star_one, Complex.star_def,
            Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
      · simp [hab]
    · intro c1 _ hc1; simp [hc1]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro c2 _ hc2; simp [hc2]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma gateMatrix_CNOT_conj_zPow {N : ℕ} (c t : Fin N) (hct : c ≠ t) (z : Basis N) :
    (gateMatrix (.CNOT c t))ᴴ * zPow z * gateMatrix (.CNOT c t) =
      zPow (Function.update z c (xor (z c) (z t))) := by
  rw [gateMatrix_CNOT_conjTranspose c t hct]
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [gateMatrix, zPow, Matrix.diagonal_apply]
  let fb := Function.update b t (xor (b t) (b c))
  rw [Finset.sum_eq_single fb]
  · rw [Finset.sum_eq_single fb]
    · simp only [↓reduceIte]
      have hiff : a = Function.update fb t (xor (fb t) (fb c)) ↔ a = b := by
        simp only [fb, cnotFun_invol c t hct b]
      simp only [hiff]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, mul_one, one_mul, fb, zChar_update_right, zChar_update_left]
        cases hzc : z c <;> cases hzt : z t <;> cases hac : a c <;> cases hat : a t <;>
          simp [bSign]
      · simp [hab]
    · intro c1 _ hc1; simp [hc1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c2 _ hc2; simp [fb, hc2]
  · intro h; exact absurd (Finset.mem_univ _) h

/-!
#### T-Gate Decomposition and General Pauli-T Gadget
-/

noncomputable def tAlpha : ℂ := (1 + Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) / 2
noncomputable def tBeta : ℂ := (1 - Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) / 2

lemma tExp_val :
    Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  have h1 : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by ring
  rw [h1, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

lemma tAlpha_tBeta_identities :
    star tAlpha * tAlpha + star tBeta * tBeta = 1 ∧
    star tAlpha * tBeta + star tBeta * tAlpha = 0 ∧
    star tAlpha * tAlpha - star tBeta * tBeta = ((Real.sqrt 2 / 2 : ℝ) : ℂ) ∧
    star tBeta * tAlpha - star tAlpha * tBeta = Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  unfold tAlpha tBeta
  rw [tExp_val]
  let r : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  change star ((1 + (r + Complex.I * r)) / 2) * ((1 + (r + Complex.I * r)) / 2) +
      star ((1 - (r + Complex.I * r)) / 2) * ((1 - (r + Complex.I * r)) / 2) = 1 ∧
    star ((1 + (r + Complex.I * r)) / 2) * ((1 - (r + Complex.I * r)) / 2) +
      star ((1 - (r + Complex.I * r)) / 2) * ((1 + (r + Complex.I * r)) / 2) = 0 ∧
    star ((1 + (r + Complex.I * r)) / 2) * ((1 + (r + Complex.I * r)) / 2) -
      star ((1 - (r + Complex.I * r)) / 2) * ((1 - (r + Complex.I * r)) / 2) = r ∧
    star ((1 - (r + Complex.I * r)) / 2) * ((1 + (r + Complex.I * r)) / 2) -
      star ((1 + (r + Complex.I * r)) / 2) * ((1 - (r + Complex.I * r)) / 2) = Complex.I * r
  have hr_star : star r = r := Complex.conj_ofReal _
  have hr_sq : r ^ 2 = (1 / 2 : ℂ) := by
    change ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ)
    rw [← Complex.ofReal_pow]
    have hr : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hr]; norm_num
  have hstar_a : star ((1 + (r + Complex.I * r)) / 2) = (1 + (r - Complex.I * r)) / 2 := by
    simp only [star_div₀, star_add, star_one, star_mul', star_ofNat, hr_star, Complex.star_def,
      Complex.conj_I]
    ring
  have hstar_b : star ((1 - (r + Complex.I * r)) / 2) = (1 - (r - Complex.I * r)) / 2 := by
    simp only [star_div₀, star_sub, star_add, star_one, star_mul', star_ofNat, hr_star,
      Complex.star_def, Complex.conj_I]
    ring
  rw [hstar_a, hstar_b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring_nf; rw [Complex.I_sq]; ring_nf; rw [hr_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring_nf; rw [hr_sq]; ring
  · ring
  · ring

lemma gateMatrix_T_decomp {N : ℕ} (q : Fin N) :
    gateMatrix (.T q) = tAlpha • 1 + tBeta • zPow (bSingle q) := by
  ext a b
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      smul_eq_mul]
  simp only [gateMatrix, zPow, Matrix.diagonal_apply, zChar_single_left, tAlpha, tBeta]
  by_cases hab : a = b
  · subst hab
    cases a q <;> simp [bSign] <;> ring
  · simp [hab]

/-!
#### Building the Explicit Pauli-T Gadget `pauliTGadget x z tq`
-/

def localGates {N : ℕ} (x z : Basis N) (q : Fin N) : List (Gate N) :=
  if x q then (if z q then [.S q, .H q] else [.H q]) else []

def localGatesInv {N : ℕ} (x z : Basis N) (q : Fin N) : List (Gate N) :=
  if x q then (if z q then [.H q, .S q, .S q, .S q] else [.H q]) else []

lemma localGates_tCount {N : ℕ} (x z : Basis N) (q : Fin N) :
    tCount (localGates x z q) = 0 ∧ tCount (localGatesInv x z q) = 0 := by
  unfold localGates localGatesInv
  cases x q <;> cases z q <;> exact ⟨rfl, rfl⟩

lemma localGates_wellFormed {N : ℕ} (x z : Basis N) (q : Fin N) :
    WellFormed (localGates x z q) ∧ WellFormed (localGatesInv x z q) := by
  unfold localGates localGatesInv WellFormed
  cases x q <;> cases z q <;> simp

lemma localGates_inv_eq {N : ℕ} (x z : Basis N) (q : Fin N) :
    circuitMatrix (localGatesInv x z q) = (circuitMatrix (localGates x z q))ᴴ ∧
    (circuitMatrix (localGates x z q))ᴴ * circuitMatrix (localGates x z q) = 1 ∧
    circuitMatrix (localGates x z q) * (circuitMatrix (localGates x z q))ᴴ = 1 := by
  unfold localGates localGatesInv
  cases hxq : x q <;> cases hzq : z q
  · simp [circuitMatrix_nil]
  · simp [circuitMatrix_nil]
  · simp only [Bool.false_eq_true, ↓reduceIte, circuitMatrix_singleton,
      gateMatrix_H_conjTranspose, gateMatrix_H_mul_self, and_self]
  · simp only [↓reduceIte, circuitMatrix_cons, circuitMatrix_nil, one_mul,
      Matrix.conjTranspose_mul, gateMatrix_H_conjTranspose]
    refine ⟨?_, ?_, ?_⟩
    · rw [gateMatrix_S_pow3_eq_conjTranspose]
    · calc (gateMatrix (.S q))ᴴ * gateMatrix (.H q) * (gateMatrix (.H q) * gateMatrix (.S q))
          = (gateMatrix (.S q))ᴴ * (gateMatrix (.H q) * gateMatrix (.H q)) * gateMatrix (.S q) := by
            simp only [Matrix.mul_assoc]
        _ = (gateMatrix (.S q))ᴴ * gateMatrix (.S q) := by rw [gateMatrix_H_mul_self, Matrix.mul_one]
        _ = 1 := gateMatrix_S_conjTranspose_mul q
    · calc gateMatrix (.H q) * gateMatrix (.S q) * ((gateMatrix (.S q))ᴴ * gateMatrix (.H q))
          = gateMatrix (.H q) * (gateMatrix (.S q) * (gateMatrix (.S q))ᴴ) * gateMatrix (.H q) := by
            simp only [Matrix.mul_assoc]
        _ = gateMatrix (.H q) * gateMatrix (.H q) := by
            rw [gateMatrix_S_mul_conjTranspose, Matrix.mul_one]
        _ = 1 := gateMatrix_H_mul_self q

lemma localGates_conj_pauliXZ {N : ℕ} (x0 z0 : Basis N) (q : Fin N) (x z : Basis N)
    (hxq : x q = false) (hzq : z q = (x0 q || z0 q)) :
    ∃ c : ℂ, c ≠ 0 ∧
      (circuitMatrix (localGates x0 z0 q))ᴴ * pauliXZ x z * circuitMatrix (localGates x0 z0 q) =
        c • pauliXZ (Function.update x q (x0 q)) (Function.update z q (z0 q)) := by
  unfold localGates
  cases hx0 : x0 q <;> cases hz0 : z0 q
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, circuitMatrix_nil, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, one_smul]
    congr 1
    · funext i; by_cases hi : i = q <;> simp [hi, hxq]
    · funext i; by_cases hi : i = q <;> simp [hi, hzq, hx0, hz0]
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, circuitMatrix_nil, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, one_smul]
    congr 1
    · funext i; by_cases hi : i = q <;> simp [hi, hxq]
    · funext i; by_cases hi : i = q <;> simp [hi, hzq, hx0, hz0]
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, circuitMatrix_singleton]
    rw [gateMatrix_H_conj_pauliXZ q x z]
    simp [hxq, hzq, hx0, hz0]
  · refine ⟨-Complex.I, by simp, ?_⟩
    simp only [↓reduceIte, circuitMatrix_cons, circuitMatrix_nil, one_mul, Matrix.conjTranspose_mul]
    calc (gateMatrix (.S q))ᴴ * (gateMatrix (.H q))ᴴ * pauliXZ x z * (gateMatrix (.H q) * gateMatrix (.S q))
        = (gateMatrix (.S q))ᴴ * ((gateMatrix (.H q))ᴴ * pauliXZ x z * gateMatrix (.H q)) * gateMatrix (.S q) := by
          simp only [Matrix.mul_assoc]
      _ = (gateMatrix (.S q))ᴴ *
            pauliXZ (Function.update x q true) (Function.update z q false) * gateMatrix (.S q) := by
          rw [gateMatrix_H_conj_pauliXZ q x z]
          simp [hxq, hzq, hx0, hz0]
      _ = (-Complex.I) • pauliXZ (Function.update x q true) (Function.update z q true) := by
          rw [gateMatrix_S_conj_pauliXZ q]
          simp [Function.update_idem]

def allLocalGates {N : ℕ} (x z : Basis N) : List (Fin N) → List (Gate N)
  | [] => []
  | q :: qs => localGates x z q ++ allLocalGates x z qs

def allLocalGatesInv {N : ℕ} (x z : Basis N) : List (Fin N) → List (Gate N)
  | [] => []
  | q :: qs => allLocalGatesInv x z qs ++ localGatesInv x z q

lemma allLocalGates_props {N : ℕ} (x z : Basis N) (qs : List (Fin N)) :
    tCount (allLocalGates x z qs) = 0 ∧
    tCount (allLocalGatesInv x z qs) = 0 ∧
    WellFormed (allLocalGates x z qs) ∧
    WellFormed (allLocalGatesInv x z qs) ∧
    circuitMatrix (allLocalGatesInv x z qs) = (circuitMatrix (allLocalGates x z qs))ᴴ ∧
    (circuitMatrix (allLocalGates x z qs))ᴴ * circuitMatrix (allLocalGates x z qs) = 1 ∧
    circuitMatrix (allLocalGates x z qs) * (circuitMatrix (allLocalGates x z qs))ᴴ = 1 := by
  induction qs with
  | nil =>
    refine ⟨rfl, rfl, by simp [allLocalGates, WellFormed], by simp [allLocalGatesInv, WellFormed],
      ?_, ?_, ?_⟩ <;> simp [allLocalGates, allLocalGatesInv, circuitMatrix_nil]
  | cons q qs ih =>
    rcases ih with ⟨ht1, ht2, hw1, hw2, hinv, hu1, hu2⟩
    have hq_t := localGates_tCount x z q
    have hq_w := localGates_wellFormed x z q
    have hq_u := localGates_inv_eq x z q
    simp only [allLocalGates, allLocalGatesInv, tCount_append, wellFormed_append,
      circuitMatrix_append, Matrix.conjTranspose_mul]
    refine ⟨by omega, by omega, ⟨hq_w.1, hw1⟩, ⟨hw2, hq_w.2⟩, ?_, ?_, ?_⟩
    · rw [hq_u.1, hinv]
    · calc (circuitMatrix (localGates x z q))ᴴ * (circuitMatrix (allLocalGates x z qs))ᴴ *
            (circuitMatrix (allLocalGates x z qs) * circuitMatrix (localGates x z q))
          = (circuitMatrix (localGates x z q))ᴴ *
              ((circuitMatrix (allLocalGates x z qs))ᴴ * circuitMatrix (allLocalGates x z qs)) *
              circuitMatrix (localGates x z q) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hu1, Matrix.mul_one, hq_u.2.1]
    · calc circuitMatrix (allLocalGates x z qs) * circuitMatrix (localGates x z q) *
            ((circuitMatrix (localGates x z q))ᴴ * (circuitMatrix (allLocalGates x z qs))ᴴ)
          = circuitMatrix (allLocalGates x z qs) *
              (circuitMatrix (localGates x z q) * (circuitMatrix (localGates x z q))ᴴ) *
              (circuitMatrix (allLocalGates x z qs))ᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hq_u.2.2, Matrix.mul_one, hu2]

lemma allLocalGates_conj_zPow {N : ℕ} (x0 z0 : Basis N) (qs : List (Fin N)) (hnodup : qs.Nodup) :
    ∃ c : ℂ, c ≠ 0 ∧
      (circuitMatrix (allLocalGates x0 z0 qs))ᴴ *
        zPow (fun i => x0 i || z0 i) *
        circuitMatrix (allLocalGates x0 z0 qs) =
      c • pauliXZ (fun i => if i ∈ qs then x0 i else false)
                  (fun i => if i ∈ qs then z0 i else (x0 i || z0 i)) := by
  induction qs with
  | nil =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp [allLocalGates, circuitMatrix_nil, pauliXZ_zero_left]
  | cons q qs ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨c1, hc1, h1⟩ := ih hnodup.2
    let x1 : Basis N := fun i => if i ∈ qs then x0 i else false
    let z1 : Basis N := fun i => if i ∈ qs then z0 i else (x0 i || z0 i)
    have hxq : x1 q = false := by simp [x1, hnodup.1]
    have hzq : z1 q = (x0 q || z0 q) := by simp [z1, hnodup.1]
    obtain ⟨c2, hc2, h2⟩ := localGates_conj_pauliXZ x0 z0 q x1 z1 hxq hzq
    refine ⟨c1 * c2, mul_ne_zero hc1 hc2, ?_⟩
    simp only [allLocalGates, circuitMatrix_append, Matrix.conjTranspose_mul]
    calc (circuitMatrix (localGates x0 z0 q))ᴴ * (circuitMatrix (allLocalGates x0 z0 qs))ᴴ *
          zPow (fun i => x0 i || z0 i) *
          (circuitMatrix (allLocalGates x0 z0 qs) * circuitMatrix (localGates x0 z0 q))
        = (circuitMatrix (localGates x0 z0 q))ᴴ *
            ((circuitMatrix (allLocalGates x0 z0 qs))ᴴ * zPow (fun i => x0 i || z0 i) *
              circuitMatrix (allLocalGates x0 z0 qs)) *
            circuitMatrix (localGates x0 z0 q) := by simp only [Matrix.mul_assoc]
      _ = (circuitMatrix (localGates x0 z0 q))ᴴ * (c1 • pauliXZ x1 z1) *
            circuitMatrix (localGates x0 z0 q) := by rw [h1]
      _ = c1 • ((circuitMatrix (localGates x0 z0 q))ᴴ * pauliXZ x1 z1 *
            circuitMatrix (localGates x0 z0 q)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (c1 * c2) • pauliXZ (Function.update x1 q (x0 q)) (Function.update z1 q (z0 q)) := by
          rw [h2, smul_smul]
      _ = (c1 * c2) • pauliXZ (fun i => if i ∈ q :: qs then x0 i else false)
                              (fun i => if i ∈ q :: qs then z0 i else (x0 i || z0 i)) := by
          congr 2
          · funext i; by_cases hi : i = q <;> simp [x1, hi]
          · funext i; by_cases hi : i = q <;> simp [z1, hi]

def cnotFanIn {N : ℕ} (x z : Basis N) (tq : Fin N) (qs : List (Fin N)) : List (Gate N) :=
  (qs.filter (fun q => decide (q ≠ tq) && (x q || z q))).map (fun q => Gate.CNOT q tq)

lemma cnotFanIn_props {N : ℕ} (x z : Basis N) (tq : Fin N) (qs : List (Fin N)) :
    tCount (cnotFanIn x z tq qs) = 0 ∧
    tCount (cnotFanIn x z tq qs).reverse = 0 ∧
    WellFormed (cnotFanIn x z tq qs) ∧
    WellFormed (cnotFanIn x z tq qs).reverse ∧
    circuitMatrix (cnotFanIn x z tq qs).reverse = (circuitMatrix (cnotFanIn x z tq qs))ᴴ ∧
    (circuitMatrix (cnotFanIn x z tq qs))ᴴ * circuitMatrix (cnotFanIn x z tq qs) = 1 ∧
    circuitMatrix (cnotFanIn x z tq qs) * (circuitMatrix (cnotFanIn x z tq qs))ᴴ = 1 := by
  suffices h : ∀ L : List (Gate N),
      (∀ g ∈ L, ∃ c, c ≠ tq ∧ g = Gate.CNOT c tq) →
      tCount L = 0 ∧ tCount L.reverse = 0 ∧ WellFormed L ∧ WellFormed L.reverse ∧
      circuitMatrix L.reverse = (circuitMatrix L)ᴴ ∧
      (circuitMatrix L)ᴴ * circuitMatrix L = 1 ∧
      circuitMatrix L * (circuitMatrix L)ᴴ = 1 by
    apply h
    intro g hg
    simp only [cnotFanIn, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨q, ⟨_, hne, _⟩, rfl⟩
    exact ⟨q, hne, rfl⟩
  intro L hL
  induction L with
  | nil =>
    refine ⟨rfl, rfl, by simp [WellFormed], by simp [WellFormed], ?_, ?_, ?_⟩ <;>
      simp [circuitMatrix_nil]
  | cons g gs ih =>
    obtain ⟨c, hne, rfl⟩ := hL g (List.mem_cons_self ..)
    obtain ⟨ht1, ht2, hw1, hw2, hinv, hu1, hu2⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    have hct : tCount [Gate.CNOT c tq] = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [tCount, List.filter_cons]; exact ht1
    · rw [List.reverse_cons, tCount_append, ht2, hct]
    · intro a b hab
      rcases List.mem_cons.mp hab with h1 | h2
      · cases h1; exact hne
      · exact hw1 a b h2
    · rw [List.reverse_cons, wellFormed_append]
      exact ⟨hw2, fun a b hab => by
        simp only [List.mem_singleton] at hab; cases hab; exact hne⟩
    · rw [List.reverse_cons, circuitMatrix_append, circuitMatrix_singleton, circuitMatrix_cons,
          Matrix.conjTranspose_mul, hinv, gateMatrix_CNOT_conjTranspose c tq hne]
    · rw [circuitMatrix_cons, Matrix.conjTranspose_mul, gateMatrix_CNOT_conjTranspose c tq hne]
      calc gateMatrix (.CNOT c tq) * (circuitMatrix gs)ᴴ * (circuitMatrix gs * gateMatrix (.CNOT c tq))
          = gateMatrix (.CNOT c tq) * ((circuitMatrix gs)ᴴ * circuitMatrix gs) * gateMatrix (.CNOT c tq) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hu1, Matrix.mul_one, gateMatrix_CNOT_mul_self c tq hne]
    · rw [circuitMatrix_cons, Matrix.conjTranspose_mul, gateMatrix_CNOT_conjTranspose c tq hne]
      calc circuitMatrix gs * gateMatrix (.CNOT c tq) * (gateMatrix (.CNOT c tq) * (circuitMatrix gs)ᴴ)
          = circuitMatrix gs * (gateMatrix (.CNOT c tq) * gateMatrix (.CNOT c tq)) * (circuitMatrix gs)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [gateMatrix_CNOT_mul_self c tq hne, Matrix.mul_one, hu2]

lemma cnotFanIn_conj_zPow {N : ℕ} (x z : Basis N) (tq : Fin N)
    (qs : List (Fin N)) (hnodup : qs.Nodup) :
    (circuitMatrix (cnotFanIn x z tq qs))ᴴ * zPow (bSingle tq) *
      circuitMatrix (cnotFanIn x z tq qs) =
    zPow (fun i => if i = tq then true else (if i ∈ qs then (x i || z i) else false)) := by
  induction qs with
  | nil =>
    simp only [cnotFanIn, List.filter_nil, List.map_nil, circuitMatrix_nil,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    congr 1; funext i; by_cases hi : i = tq <;> simp [bSingle, hi]
  | cons q qs ih =>
    rw [List.nodup_cons] at hnodup
    have ih' := ih hnodup.2
    by_cases hcond : (decide (q ≠ tq) && (x q || z q)) = true
    · have hne : q ≠ tq := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
      have hact : x q || z q = true := by
        simp only [Bool.and_eq_true] at hcond; exact hcond.2
      have hcons : cnotFanIn x z tq (q :: qs) = Gate.CNOT q tq :: cnotFanIn x z tq qs := by
        simp only [cnotFanIn, List.filter_cons, hcond, ↓reduceIte, List.map_cons]
      rw [hcons, circuitMatrix_cons, Matrix.conjTranspose_mul]
      calc (gateMatrix (.CNOT q tq))ᴴ * (circuitMatrix (cnotFanIn x z tq qs))ᴴ * zPow (bSingle tq) *
            (circuitMatrix (cnotFanIn x z tq qs) * gateMatrix (.CNOT q tq))
          = (gateMatrix (.CNOT q tq))ᴴ *
              ((circuitMatrix (cnotFanIn x z tq qs))ᴴ * zPow (bSingle tq) *
                circuitMatrix (cnotFanIn x z tq qs)) *
              gateMatrix (.CNOT q tq) := by simp only [Matrix.mul_assoc]
        _ = (gateMatrix (.CNOT q tq))ᴴ *
              zPow (fun i => if i = tq then true else if i ∈ qs then x i || z i else false) *
              gateMatrix (.CNOT q tq) := by rw [ih']
        _ = zPow (Function.update
              (fun i => if i = tq then true else if i ∈ qs then x i || z i else false)
              q (xor (if q = tq then true else if q ∈ qs then x q || z q else false) true)) := by
            rw [gateMatrix_CNOT_conj_zPow q tq hne]
            simp
        _ = zPow (fun i => if i = tq then true else if i ∈ q :: qs then x i || z i else false) := by
            congr 1
            funext i
            by_cases hi : i = q
            · subst hi; simp [hne, hnodup.1]; exact Bool.or_eq_true_iff.mp hact
            · simp [hi]
    · have hcond' : (decide (q ≠ tq) && (x q || z q)) = false :=
        Bool.eq_false_iff.mpr hcond
      have hcons : cnotFanIn x z tq (q :: qs) = cnotFanIn x z tq qs := by
        simp only [cnotFanIn, List.filter_cons, hcond', Bool.false_eq_true, ↓reduceIte]
      rw [hcons, ih']
      congr 1
      funext i
      by_cases hi : i = tq
      · simp [hi]
      · by_cases hiq : i = q
        · subst hiq
          have hact : (x i || z i) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hcond'
            exact hcond'.resolve_left hi
          simp [hi, hnodup.1, hact]
        · simp [hi, hiq]

def pauliV {N : ℕ} (x z : Basis N) (tq : Fin N) : List (Gate N) :=
  allLocalGates x z (List.finRange N) ++ cnotFanIn x z tq (List.finRange N)

def pauliVInv {N : ℕ} (x z : Basis N) (tq : Fin N) : List (Gate N) :=
  (cnotFanIn x z tq (List.finRange N)).reverse ++ allLocalGatesInv x z (List.finRange N)

def pauliTGadget {N : ℕ} (x z : Basis N) (tq : Fin N) : List (Gate N) :=
  pauliV x z tq ++ [Gate.T tq] ++ pauliVInv x z tq

lemma pauliTGadget_props {N : ℕ} (x z : Basis N) (tq : Fin N) (htq : x tq || z tq = true) :
    WellFormed (pauliTGadget x z tq) ∧
    tCount (pauliTGadget x z tq) = 1 ∧
    ∃ c : ℂ, c ≠ 0 ∧
      let P := (circuitMatrix (pauliV x z tq))ᴴ * zPow (bSingle tq) * circuitMatrix (pauliV x z tq)
      P = c • pauliXZ x z ∧
      Pᴴ = P ∧
      P * P = 1 ∧
      circuitMatrix (pauliTGadget x z tq) = tAlpha • 1 + tBeta • P := by
  have hloc := allLocalGates_props x z (List.finRange N)
  have hcnot := cnotFanIn_props x z tq (List.finRange N)
  have hV_inv : circuitMatrix (pauliVInv x z tq) = (circuitMatrix (pauliV x z tq))ᴴ := by
    simp only [pauliV, pauliVInv, circuitMatrix_append, Matrix.conjTranspose_mul, hloc.2.2.2.2.1,
      hcnot.2.2.2.2.1]
  have hV_u1 : (circuitMatrix (pauliV x z tq))ᴴ * circuitMatrix (pauliV x z tq) = 1 := by
    simp only [pauliV, circuitMatrix_append, Matrix.conjTranspose_mul]
    calc (circuitMatrix (allLocalGates x z (List.finRange N)))ᴴ *
          (circuitMatrix (cnotFanIn x z tq (List.finRange N)))ᴴ *
          (circuitMatrix (cnotFanIn x z tq (List.finRange N)) *
            circuitMatrix (allLocalGates x z (List.finRange N)))
        = (circuitMatrix (allLocalGates x z (List.finRange N)))ᴴ *
            ((circuitMatrix (cnotFanIn x z tq (List.finRange N)))ᴴ *
              circuitMatrix (cnotFanIn x z tq (List.finRange N))) *
            circuitMatrix (allLocalGates x z (List.finRange N)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hcnot.2.2.2.2.2.1, Matrix.mul_one, hloc.2.2.2.2.2.1]
  have hV_u2 : circuitMatrix (pauliV x z tq) * (circuitMatrix (pauliV x z tq))ᴴ = 1 := by
    simp only [pauliV, circuitMatrix_append, Matrix.conjTranspose_mul]
    calc circuitMatrix (cnotFanIn x z tq (List.finRange N)) *
          circuitMatrix (allLocalGates x z (List.finRange N)) *
          ((circuitMatrix (allLocalGates x z (List.finRange N)))ᴴ *
            (circuitMatrix (cnotFanIn x z tq (List.finRange N)))ᴴ)
        = circuitMatrix (cnotFanIn x z tq (List.finRange N)) *
            (circuitMatrix (allLocalGates x z (List.finRange N)) *
              (circuitMatrix (allLocalGates x z (List.finRange N)))ᴴ) *
            (circuitMatrix (cnotFanIn x z tq (List.finRange N)))ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hloc.2.2.2.2.2.2, Matrix.mul_one, hcnot.2.2.2.2.2.2]
  refine ⟨?_, ?_, ?_⟩
  · simp only [pauliTGadget, pauliV, pauliVInv, wellFormed_append]
    exact ⟨⟨⟨hloc.2.2.1, hcnot.2.2.1⟩, by intro _ _ h; simp at h⟩, ⟨hcnot.2.2.2.1, hloc.2.2.2.1⟩⟩
  · simp only [pauliTGadget, pauliV, pauliVInv, tCount_append, hloc.1, hloc.2.1, hcnot.1, hcnot.2.1]
    rfl
  · obtain ⟨c, hc, hloc_conj⟩ := allLocalGates_conj_zPow x z (List.finRange N) (List.nodup_finRange N)
    have hcnot_conj := cnotFanIn_conj_zPow x z tq (List.finRange N) (List.nodup_finRange N)
    have hmask : (fun i : Fin N => if i = tq then true else if i ∈ List.finRange N then x i || z i else false) =
        (fun i : Fin N => x i || z i) := by
      funext i
      by_cases hi : i = tq
      · subst hi; simp only [↓reduceIte]; exact htq.symm
      · simp [hi, List.mem_finRange]
    rw [hmask] at hcnot_conj
    have hloc_eq : pauliXZ (fun i => if i ∈ List.finRange N then x i else false)
                           (fun i => if i ∈ List.finRange N then z i else (x i || z i)) = pauliXZ x z := by
      refine congrArg₂ pauliXZ ?_ ?_ <;> funext i <;> simp
    rw [hloc_eq] at hloc_conj
    refine ⟨c, hc, ?_, ?_, ?_, ?_⟩
    · simp only [pauliV, circuitMatrix_append, Matrix.conjTranspose_mul]
      calc (circuitMatrix (allLocalGates x z (List.finRange N)))ᴴ *
            (circuitMatrix (cnotFanIn x z tq (List.finRange N)))ᴴ * zPow (bSingle tq) *
            (circuitMatrix (cnotFanIn x z tq (List.finRange N)) *
              circuitMatrix (allLocalGates x z (List.finRange N)))
          = (circuitMatrix (allLocalGates x z (List.finRange N)))ᴴ *
              ((circuitMatrix (cnotFanIn x z tq (List.finRange N)))ᴴ * zPow (bSingle tq) *
                circuitMatrix (cnotFanIn x z tq (List.finRange N))) *
              circuitMatrix (allLocalGates x z (List.finRange N)) := by simp only [Matrix.mul_assoc]
        _ = c • pauliXZ x z := by rw [hcnot_conj, hloc_conj]
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, zPow_conjTranspose,
        Matrix.mul_assoc]
    · calc (circuitMatrix (pauliV x z tq))ᴴ * zPow (bSingle tq) * circuitMatrix (pauliV x z tq) *
            ((circuitMatrix (pauliV x z tq))ᴴ * zPow (bSingle tq) * circuitMatrix (pauliV x z tq))
          = (circuitMatrix (pauliV x z tq))ᴴ * zPow (bSingle tq) *
              (circuitMatrix (pauliV x z tq) * (circuitMatrix (pauliV x z tq))ᴴ) *
              zPow (bSingle tq) * circuitMatrix (pauliV x z tq) := by simp only [Matrix.mul_assoc]
        _ = (circuitMatrix (pauliV x z tq))ᴴ * (zPow (bSingle tq) * zPow (bSingle tq)) *
              circuitMatrix (pauliV x z tq) := by rw [hV_u2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [zPow_mul_self, Matrix.mul_one, hV_u1]
    · simp only [pauliTGadget, circuitMatrix_append, circuitMatrix_singleton, hV_inv,
        gateMatrix_T_decomp tq]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hV_u1, Matrix.mul_assoc]

lemma pauliTGadget_conj {N : ℕ} (G P A : Matrix (Basis N) (Basis N) ℂ)
    (hG : G = tAlpha • 1 + tBeta • P) (hPh : Pᴴ = P) (hP2 : P * P = 1) :
    (A * P = P * A → Gᴴ * A * G = A) ∧
    (A * P = -(P * A) →
      Gᴴ * A * G = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • A + (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • (P * A)) := by
  have hid := tAlpha_tBeta_identities
  have hGh : Gᴴ = star tAlpha • 1 + star tBeta • P := by
    rw [hG, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hPh]
  constructor
  · intro hcomm
    have hPAP : P * A * P = A := by rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
    rw [hGh, hG]
    calc (star tAlpha • 1 + star tBeta • P) * A * (tAlpha • 1 + tBeta • P)
        = (star tAlpha * tAlpha) • A + (star tAlpha * tBeta) • (A * P) +
          (star tBeta * tAlpha) • (P * A) + (star tBeta * tBeta) • (P * A * P) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
          rw [mul_comm tAlpha (star tAlpha), mul_comm tBeta (star tAlpha),
              mul_comm tAlpha (star tBeta), mul_comm tBeta (star tBeta)]
          abel
      _ = (star tAlpha * tAlpha + star tBeta * tBeta) • A +
          (star tAlpha * tBeta + star tBeta * tAlpha) • (P * A) := by
          rw [hcomm, hPAP, add_smul, add_smul]; abel
      _ = A := by rw [hid.1, hid.2.1, one_smul, zero_smul, add_zero]
  · intro hanti
    have hPAP : P * A * P = -A := by
      rw [Matrix.mul_assoc, hanti, Matrix.mul_neg, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
    rw [hGh, hG]
    calc (star tAlpha • 1 + star tBeta • P) * A * (tAlpha • 1 + tBeta • P)
        = (star tAlpha * tAlpha) • A + (star tAlpha * tBeta) • (A * P) +
          (star tBeta * tAlpha) • (P * A) + (star tBeta * tBeta) • (P * A * P) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
          rw [mul_comm tAlpha (star tAlpha), mul_comm tBeta (star tAlpha),
              mul_comm tAlpha (star tBeta), mul_comm tBeta (star tBeta)]
          abel
      _ = (star tAlpha * tAlpha - star tBeta * tBeta) • A +
          (star tBeta * tAlpha - star tAlpha * tBeta) • (P * A) := by
          rw [hanti, hPAP, smul_neg, smul_neg, sub_smul, sub_smul]; abel
      _ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • A + (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • (P * A) := by
          rw [hid.2.2.1, hid.2.2.2]

end QuantumCircuit


/-!
### Part 5: Main Circuit `mainCircuit U M`, Backward Induction, and `BR.solution`
-/

section MainConstruction

open scoped BigOperators Matrix
open Boundless.Problems.Curated.TDopedInformationalCompletenessTCount

def z2b (x : ZMod 2) : Bool := decide (x = 1)

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

lemma b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rfl

lemma z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> rfl

lemma z2b_add (x y : ZMod 2) : z2b (x + y) = xor (z2b x) (z2b y) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;> rfl

lemma z2b_mul (x y : ZMod 2) : z2b (x * y) = (z2b x && z2b y) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;> rfl

lemma bSign_z2b (x : ZMod 2) : bSign (z2b x) = if x = 0 then 1 else -1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [z2b, bSign]

lemma prod_bSign_z2b {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    ∏ i ∈ s, bSign (z2b (f i)) = bSign (z2b (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z2b, bSign]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, z2b_add, bSign_xor]

lemma sympSign_eq_bSign_sum {N : ℕ} (x1 z1 x2 z2 : Basis N) :
    zChar z1 x2 * zChar z2 x1 =
      bSign (z2b (∑ i : Fin N, (b2z (x1 i) * b2z (z2 i) + b2z (z1 i) * b2z (x2 i)))) := by
  rw [zChar_eq_and, zChar_eq_and, ← Finset.prod_mul_distrib, ← prod_bSign_z2b]
  apply Finset.prod_congr rfl
  intro i _
  cases x1 i <;> cases z1 i <;> cases x2 i <;> cases z2 i <;> simp [b2z, z2b, bSign]

def bWire (n t : ℕ) (r : Fin n) : Fin (n + 2 * t) := ⟨r.val, by omega⟩
def c1Wire (n t : ℕ) (j : Fin t) : Fin (n + 2 * t) := ⟨n + j.val, by omega⟩
def c2Wire (n t : ℕ) (j : Fin t) : Fin (n + 2 * t) := ⟨n + t + j.val, by omega⟩

lemma wire_disjoint_b_c1 {n t : ℕ} (r : Fin n) (j : Fin t) : bWire n t r ≠ c1Wire n t j := by
  intro h; have := congrArg Fin.val h; simp [bWire, c1Wire] at this; omega

lemma wire_disjoint_b_c2 {n t : ℕ} (r : Fin n) (j : Fin t) : bWire n t r ≠ c2Wire n t j := by
  intro h; have := congrArg Fin.val h; simp [bWire, c2Wire] at this; omega

lemma wire_disjoint_c1_c2 {n t : ℕ} (i j : Fin t) : c1Wire n t i ≠ c2Wire n t j := by
  intro h; have := congrArg Fin.val h; simp [c1Wire, c2Wire] at this; omega

def gadgetX {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2)) (k : Fin t) : Basis (n + 2 * t) :=
  fun q =>
    if h1 : q.val < n then z2b (U ⟨q.val, h1⟩ k)
    else if _h2 : q.val < n + t then decide (q.val - n = k.val)
    else decide (q.val - (n + t) = k.val)

def gadgetZ {n t : ℕ} (M : Matrix (Fin t) (Fin t) (ZMod 2)) (k : Fin t) : Basis (n + 2 * t) :=
  fun q =>
    if h1 : q.val < n then false
    else if _h2 : q.val < n + t then
      decide (q.val - n ≤ k.val) && z2b (M ⟨q.val - n, by omega⟩ k)
    else false

lemma gadgetX_b {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2)) (k : Fin t) (r : Fin n) :
    gadgetX U k (bWire n t r) = z2b (U r k) := by
  simp [gadgetX, bWire, r.isLt]

lemma gadgetX_c1 {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2)) (k j : Fin t) :
    gadgetX U k (c1Wire n t j) = decide (j = k) := by
  have h1 : ¬ (n + j.val < n) := by omega
  have h2 : n + j.val < n + t := by omega
  simp [gadgetX, c1Wire, h1, h2, Fin.ext_iff]

lemma gadgetX_c2 {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2)) (k j : Fin t) :
    gadgetX U k (c2Wire n t j) = decide (j = k) := by
  have h1 : ¬ (n + t + j.val < n) := by omega
  have h2 : ¬ (n + t + j.val < n + t) := by omega
  have h3 : n + t + j.val - (n + t) = j.val := by omega
  simp [gadgetX, c2Wire, h1, h2, h3, Fin.ext_iff]

lemma gadgetZ_b {n t : ℕ} (M : Matrix (Fin t) (Fin t) (ZMod 2)) (k : Fin t) (r : Fin n) :
    gadgetZ M k (bWire n t r) = false := by
  simp [gadgetZ, bWire, r.isLt]

lemma gadgetZ_c1 {n t : ℕ} (M : Matrix (Fin t) (Fin t) (ZMod 2)) (k j : Fin t) :
    gadgetZ M k (c1Wire n t j) = (decide (j.val ≤ k.val) && z2b (M j k)) := by
  have h1 : ¬ (n + j.val < n) := by omega
  have h2 : n + j.val < n + t := by omega
  simp [gadgetZ, c1Wire, h1, h2]

lemma gadgetZ_c2 {n t : ℕ} (M : Matrix (Fin t) (Fin t) (ZMod 2)) (k j : Fin t) :
    gadgetZ M k (c2Wire n t j) = false := by
  have h1 : ¬ (n + t + j.val < n) := by omega
  have h2 : ¬ (n + t + j.val < n + t) := by omega
  simp [gadgetZ, c2Wire, h1, h2]

def gadgetLayer {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (k : Fin t) : List (Gate (n + 2 * t)) :=
  pauliTGadget (gadgetX U k) (gadgetZ M k) (c2Wire n t k)

def suffixGadgets {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) : (r : ℕ) → r ≤ t → List (Gate (n + 2 * t))
  | 0, _ => []
  | r + 1, hr =>
    gadgetLayer U M ⟨t - (r + 1), by omega⟩ ++ suffixGadgets U M r (by omega)

def ancillaHLayers (n t : ℕ) : List (Gate (n + 2 * t)) :=
  (List.finRange (2 * t)).map (fun j => Gate.H ⟨n + j.val, by omega⟩)

def mainCircuit {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) : List (Gate (n + 2 * t)) :=
  suffixGadgets U M t (le_refl t) ++ ancillaHLayers n t

lemma suffixGadgets_wf_tCount {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (r : ℕ) (hr : r ≤ t) :
    WellFormed (suffixGadgets U M r hr) ∧ tCount (suffixGadgets U M r hr) = r := by
  induction r with
  | zero => exact ⟨by simp [suffixGadgets, WellFormed], rfl⟩
  | succ r ih =>
    have ih' := ih (by omega)
    let k : Fin t := ⟨t - (r + 1), by omega⟩
    have hact : gadgetX U k (c2Wire n t k) || gadgetZ M k (c2Wire n t k) = true := by
      simp [gadgetX_c2]
    have hg := pauliTGadget_props (gadgetX U k) (gadgetZ M k) (c2Wire n t k) hact
    simp only [suffixGadgets, gadgetLayer, wellFormed_append, tCount_append]
    exact ⟨⟨hg.1, ih'.1⟩, by rw [hg.2.1, ih'.2]; omega⟩

lemma ancillaHLayers_wf_tCount (n t : ℕ) :
    WellFormed (ancillaHLayers n t) ∧ tCount (ancillaHLayers n t) = 0 := by
  constructor
  · intro c tgt h
    simp only [ancillaHLayers, List.mem_map] at h
    rcases h with ⟨_, _, h2⟩
    cases h2
  · unfold tCount ancillaHLayers
    rw [List.filter_map]
    simp

lemma mainCircuit_wf_tCount {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) :
    WellFormed (mainCircuit U M) ∧ tCount (mainCircuit U M) = t := by
  have h1 := suffixGadgets_wf_tCount U M t (le_refl t)
  have h2 := ancillaHLayers_wf_tCount n t
  simp only [mainCircuit, wellFormed_append, tCount_append]
  exact ⟨⟨h1.1, h2.1⟩, by rw [h1.2, h2.2, add_zero]⟩

lemma hLayer_conj_zPow {N : ℕ} (qs : List (Fin N)) (hnodup : qs.Nodup) (z : Basis N) :
    (circuitMatrix (qs.map Gate.H))ᴴ * zPow z * circuitMatrix (qs.map Gate.H) =
      pauliXZ (fun i => if i ∈ qs then z i else false)
              (fun i => if i ∈ qs then false else z i) := by
  induction qs with
  | nil =>
    simp [circuitMatrix_nil, pauliXZ_zero_left]
  | cons q qs ih =>
    rw [List.nodup_cons] at hnodup
    have ih' := ih hnodup.2
    simp only [List.map_cons, circuitMatrix_cons, Matrix.conjTranspose_mul]
    calc (gateMatrix (.H q))ᴴ * (circuitMatrix (qs.map Gate.H))ᴴ * zPow z *
          (circuitMatrix (qs.map Gate.H) * gateMatrix (.H q))
        = (gateMatrix (.H q))ᴴ *
            ((circuitMatrix (qs.map Gate.H))ᴴ * zPow z * circuitMatrix (qs.map Gate.H)) *
            gateMatrix (.H q) := by simp only [Matrix.mul_assoc]
      _ = (gateMatrix (.H q))ᴴ *
            pauliXZ (fun i => if i ∈ qs then z i else false)
                    (fun i => if i ∈ qs then false else z i) *
            gateMatrix (.H q) := by rw [ih']
      _ = pauliXZ (fun i => if i ∈ q :: qs then z i else false)
                  (fun i => if i ∈ q :: qs then false else z i) := by
          rw [gateMatrix_H_conj_pauliXZ q]
          simp only [hnodup.1, ↓reduceIte, Bool.false_and, Bool.false_eq_true, one_smul]
          refine congrArg₂ pauliXZ ?_ ?_
          · funext i; by_cases hi : i = q <;> simp [hi]
          · funext i; by_cases hi : i = q <;> simp [hi]

/-- Projector onto `|0⟩` on wires `c2Wire n t j` for all `j ≥ k`. -/
def projGe (n t k : ℕ) : Matrix (Basis (n + 2 * t)) (Basis (n + 2 * t)) ℂ :=
  Matrix.diagonal (fun b => if ∀ j : Fin t, k ≤ j.val → b (c2Wire n t j) = false then 1 else 0)

lemma projGe_top (n t : ℕ) : projGe n t t = 1 := by
  ext a b
  simp only [projGe, Matrix.diagonal_apply, Matrix.one_apply]
  have hall : ∀ j : Fin t, t ≤ j.val → a (c2Wire n t j) = false := fun j hj => by omega
  by_cases hab : a = b <;> simp [hab]

lemma projGe_mul_self (n t k : ℕ) : projGe n t k * projGe n t k = projGe n t k := by
  ext a b
  simp only [projGe, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma projGe_mul_succ (n t k : ℕ) : projGe n t k * projGe n t (k + 1) = projGe n t k := by
  ext a b
  simp only [projGe, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases hk : ∀ j : Fin t, k ≤ j.val → a (c2Wire n t j) = false
    · have hk1 : ∀ j : Fin t, k + 1 ≤ j.val → a (c2Wire n t j) = false :=
        fun j hj => hk j (by omega)
      rw [ite_eq_left_iff.mpr (fun hh => absurd hk hh), ite_eq_left_iff.mpr (fun hh => absurd hk1 hh), mul_one]
    · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hk)]
      simp
  · simp [hab]

lemma projGe_succ_mul (n t k : ℕ) : projGe n t (k + 1) * projGe n t k = projGe n t k := by
  ext a b
  simp only [projGe, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases hk : ∀ j : Fin t, k ≤ j.val → a (c2Wire n t j) = false
    · have hk1 : ∀ j : Fin t, k + 1 ≤ j.val → a (c2Wire n t j) = false :=
        fun j hj => hk j (by omega)
      rw [ite_eq_left_iff.mpr (fun hh => absurd hk hh), ite_eq_left_iff.mpr (fun hh => absurd hk1 hh), mul_one]
    · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hk)]
      simp
  · simp [hab]

lemma projGe_comm_pauliXZ {n t k : ℕ} (x z : Basis (n + 2 * t))
    (hx : ∀ j : Fin t, k ≤ j.val → x (c2Wire n t j) = false) :
    projGe n t k * pauliXZ x z = pauliXZ x z * projGe n t k := by
  ext a b
  simp only [projGe, Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXZ]
  by_cases hab : a = bXor b x
  · subst hab
    simp only [↓reduceIte]
    have hiff : (∀ j : Fin t, k ≤ j.val → (bXor b x) (c2Wire n t j) = false) ↔
        (∀ j : Fin t, k ≤ j.val → b (c2Wire n t j) = false) := by
      constructor <;> intro h j hj
      · simpa [bXor, hx j hj] using h j hj
      · simp [bXor, hx j hj, h j hj]
    by_cases hb : ∀ j : Fin t, k ≤ j.val → b (c2Wire n t j) = false
    · rw [ite_eq_left_iff.mpr (fun hh => absurd (hiff.mpr hb) hh),
          ite_eq_left_iff.mpr (fun hh => absurd hb hh)]
      ring
    · have hb' : ¬ (∀ j : Fin t, k ≤ j.val → (bXor b x) (c2Wire n t j) = false) :=
        fun hh => hb (hiff.mp hh)
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh hb'),
          ite_eq_right_iff.mpr (fun hh => absurd hh hb)]
      ring
  · simp [hab]

lemma projGe_sandwich_kill {n t k : ℕ} (hk : k < t) (x z : Basis (n + 2 * t))
    (hx : x (c2Wire n t ⟨k, hk⟩) = true) :
    projGe n t k * pauliXZ x z * projGe n t k = 0 := by
  ext a b
  simp only [projGe, Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXZ, Matrix.zero_apply]
  by_cases ha : ∀ j : Fin t, k ≤ j.val → a (c2Wire n t j) = false
  · by_cases hb : ∀ j : Fin t, k ≤ j.val → b (c2Wire n t j) = false
    · have hne : a ≠ bXor b x := by
        intro heq
        have h1 := congrFun heq (c2Wire n t ⟨k, hk⟩)
        have ha0 := ha ⟨k, hk⟩ (le_refl k)
        have hb0 := hb ⟨k, hk⟩ (le_refl k)
        simp [bXor, ha0, hb0, hx] at h1
      simp [hne]
    · simp [hb]
  · simp [ha]

/-- Running Pauli `(curX, curZ)` at step `k` (`0 ≤ k ≤ t`) for target `(qZ, e)`. -/
def curX {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2)) (e : Fin t → ZMod 2) (k : ℕ) :
    Basis (n + 2 * t) :=
  fun q =>
    if h1 : q.val < n then
      z2b (∑ j : Fin t, if k ≤ j.val then U ⟨q.val, h1⟩ j * e j else 0)
    else if h2 : q.val < n + t then
      if q.val - n < k then z2b (e ⟨q.val - n, by omega⟩) else false
    else
      if q.val - (n + t) < k then z2b (e ⟨q.val - (n + t), by omega⟩) else false

def curZ {n t : ℕ} (M : Matrix (Fin t) (Fin t) (ZMod 2)) (qZ : Fin n → ZMod 2)
    (e : Fin t → ZMod 2) (k : ℕ) : Basis (n + 2 * t) :=
  fun q =>
    if h1 : q.val < n then z2b (qZ ⟨q.val, h1⟩)
    else if h2 : q.val < n + t then
      z2b (∑ p : Fin t, if k ≤ p.val ∧ q.val - n ≤ p.val then M ⟨q.val - n, by omega⟩ p * e p else 0)
    else false

lemma curX_top {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2)) (e : Fin t → ZMod 2) :
    curX U e t = fun q => if h1 : q.val < n then false
      else if h2 : q.val < n + t then z2b (e ⟨q.val - n, by omega⟩)
      else z2b (e ⟨q.val - (n + t), by omega⟩) := by
  funext q
  unfold curX
  by_cases h1 : q.val < n
  · simp only [h1, ↓reduceDIte]
    have h0 : ∑ j : Fin t, (if t ≤ j.val then U ⟨q.val, h1⟩ j * e j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [ite_eq_right_iff]; intro h; omega
    rw [h0]; rfl
  · by_cases h2 : q.val < n + t
    · have hlt : q.val - n < t := by omega
      simp [h1, h2, hlt]
    · have hlt : q.val - (n + t) < t := by omega
      simp [h1, h2, hlt]

lemma curZ_top {n t : ℕ} (M : Matrix (Fin t) (Fin t) (ZMod 2)) (qZ : Fin n → ZMod 2)
    (e : Fin t → ZMod 2) :
    curZ M qZ e t = fun q => if h1 : q.val < n then z2b (qZ ⟨q.val, h1⟩) else false := by
  funext q
  unfold curZ
  by_cases h1 : q.val < n
  · simp [h1]
  · by_cases h2 : q.val < n + t
    · simp only [h1, h2, ↓reduceDIte]
      have h0 : ∑ p : Fin t, (if t ≤ p.val ∧ q.val - n ≤ p.val then
          M ⟨q.val - n, by omega⟩ p * e p else 0) = 0 := by
        apply Finset.sum_eq_zero; intro p _; rw [ite_eq_right_iff]; intro h; omega
      rw [h0]; rfl
    · simp [h1, h2]

lemma curX_step {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2)) (e : Fin t → ZMod 2)
    (k : ℕ) (hk : k < t) :
    curX U e k = if e ⟨k, hk⟩ = 1 then bXor (gadgetX U ⟨k, hk⟩) (curX U e (k + 1))
                 else curX U e (k + 1) := by
  funext q
  rcases zmod2_eq_zero_or_one (e ⟨k, hk⟩) with he0 | he1
  · simp only [he0, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
    unfold curX
    by_cases h1 : q.val < n
    · simp only [h1, ↓reduceDIte]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjk : j.val = k
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hjeq; simp [he0]
      · have hiff : (k ≤ j.val) ↔ (k + 1 ≤ j.val) := by omega
        simp [hiff]
    · by_cases h2 : q.val < n + t
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hqk : q.val - n = k
        · have hidx : (⟨q.val - n, by omega⟩ : Fin t) = ⟨k, hk⟩ := Fin.ext hqk
          have hlt1 : q.val - n < k + 1 := by omega
          have hlt0 : ¬ (q.val - n < k) := by omega
          simp [hlt0, hlt1, hidx, he0, z2b]
        · have hiff : (q.val - n < k) ↔ (q.val - n < k + 1) := by omega
          simp [hiff]
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hqk : q.val - (n + t) = k
        · have hidx : (⟨q.val - (n + t), by omega⟩ : Fin t) = ⟨k, hk⟩ := Fin.ext hqk
          have hlt1 : q.val - (n + t) < k + 1 := by omega
          have hlt0 : ¬ (q.val - (n + t) < k) := by omega
          simp [hlt0, hlt1, hidx, he0, z2b]
        · have hiff : (q.val - (n + t) < k) ↔ (q.val - (n + t) < k + 1) := by omega
          simp [hiff]
  · simp only [he1, ↓reduceIte, bXor]
    unfold curX gadgetX
    by_cases h1 : q.val < n
    · simp only [h1, ↓reduceDIte]
      rw [← z2b_add]
      congr 1
      have hsplit : ∑ j : Fin t, (if k ≤ j.val then U ⟨q.val, h1⟩ j * e j else 0) =
          U ⟨q.val, h1⟩ ⟨k, hk⟩ +
          ∑ j : Fin t, (if k + 1 ≤ j.val then U ⟨q.val, h1⟩ j * e j else 0) := by
        have hk_term : ∀ j : Fin t,
            (if k ≤ j.val then U ⟨q.val, h1⟩ j * e j else 0) =
            (if j = ⟨k, hk⟩ then U ⟨q.val, h1⟩ ⟨k, hk⟩ else 0) +
            (if k + 1 ≤ j.val then U ⟨q.val, h1⟩ j * e j else 0) := by
          intro j
          by_cases hj : j = ⟨k, hk⟩
          · subst hj; simp [he1]
          · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            have hiff : (k ≤ j.val) ↔ (k + 1 ≤ j.val) := by omega
            simp [hj, hiff]
        simp_rw [hk_term, Finset.sum_add_distrib]
        congr 1
        simp
      exact hsplit
    · by_cases h2 : q.val < n + t
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hqk : q.val - n = k
        · have hidx : (⟨q.val - n, by omega⟩ : Fin t) = ⟨k, hk⟩ := Fin.ext hqk
          simp [hqk, he1, z2b]
        · have hiff : (q.val - n < k) ↔ (q.val - n < k + 1) := by omega
          simp [hqk, hiff]
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hqk : q.val - (n + t) = k
        · have hidx : (⟨q.val - (n + t), by omega⟩ : Fin t) = ⟨k, hk⟩ := Fin.ext hqk
          simp [hqk, he1, z2b]
        · have hiff : (q.val - (n + t) < k) ↔ (q.val - (n + t) < k + 1) := by omega
          simp [hqk, hiff]

lemma curZ_step {n t : ℕ} (M : Matrix (Fin t) (Fin t) (ZMod 2)) (qZ : Fin n → ZMod 2)
    (e : Fin t → ZMod 2) (k : ℕ) (hk : k < t) :
    curZ M qZ e k = if e ⟨k, hk⟩ = 1 then bXor (gadgetZ M ⟨k, hk⟩) (curZ M qZ e (k + 1))
                    else curZ M qZ e (k + 1) := by
  funext q
  rcases zmod2_eq_zero_or_one (e ⟨k, hk⟩) with he0 | he1
  · simp only [he0, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
    unfold curZ
    by_cases h1 : q.val < n
    · simp [h1]
    · by_cases h2 : q.val < n + t
      · simp only [h1, h2, ↓reduceDIte]
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        by_cases hpk : p.val = k
        · have hpeq : p = ⟨k, hk⟩ := Fin.ext hpk
          subst hpeq; simp [he0]
        · have hiff : (k ≤ p.val ∧ q.val - n ≤ p.val) ↔ (k + 1 ≤ p.val ∧ q.val - n ≤ p.val) := by
            omega
          simp only [hiff]
      · simp [h1, h2]
  · simp only [he1, ↓reduceIte, bXor]
    unfold curZ gadgetZ
    by_cases h1 : q.val < n
    · simp [h1]
    · by_cases h2 : q.val < n + t
      · simp only [h1, h2, ↓reduceDIte]
        have hcond_eq : (decide (q.val - n ≤ k) && z2b (M ⟨q.val - n, by omega⟩ ⟨k, hk⟩)) =
            z2b (if q.val - n ≤ k then M ⟨q.val - n, by omega⟩ ⟨k, hk⟩ else 0) := by
          by_cases hle : q.val - n ≤ k <;> simp [hle, z2b]
        rw [hcond_eq, ← z2b_add]
        congr 1
        have hsplit : ∀ p : Fin t,
            (if k ≤ p.val ∧ q.val - n ≤ p.val then M ⟨q.val - n, by omega⟩ p * e p else 0) =
            (if p = ⟨k, hk⟩ then (if q.val - n ≤ k then M ⟨q.val - n, by omega⟩ ⟨k, hk⟩ else 0) else 0) +
            (if k + 1 ≤ p.val ∧ q.val - n ≤ p.val then M ⟨q.val - n, by omega⟩ p * e p else 0) := by
          intro p
          by_cases hp : p = ⟨k, hk⟩
          · subst hp; simp [he1]
          · have hne : p.val ≠ k := fun h => hp (Fin.ext h)
            have hiff : (k ≤ p.val ∧ q.val - n ≤ p.val) ↔ (k + 1 ≤ p.val ∧ q.val - n ≤ p.val) := by
              omega
            simp only [hp, hiff, ↓reduceIte, zero_add]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        simp
      · simp [h1, h2]

/-- The exact symplectic inner product between `cur(k+1)` and `gadget k` equals `(Uᵀ qZ + M e) k`. -/
lemma symp_cur_gadget {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (hMsymm : M.IsSymm)
    (qZ : Fin n → ZMod 2) (e : Fin t → ZMod 2) (k : ℕ) (hk : k < t) :
    ∑ q : Fin (n + 2 * t),
      (b2z (curX U e (k + 1) q) * b2z (gadgetZ M ⟨k, hk⟩ q) +
       b2z (curZ M qZ e (k + 1) q) * b2z (gadgetX U ⟨k, hk⟩ q)) =
    (Uᵀ.mulVec qZ + M.mulVec e) ⟨k, hk⟩ := by
  let fk : Fin t := ⟨k, hk⟩
  -- Split sum over Fin (n + 2 * t) into B, C1, C2!
  have hsplit : ∀ g : Fin (n + 2 * t) → ZMod 2,
      ∑ q : Fin (n + 2 * t), g q =
      (∑ r : Fin n, g (bWire n t r)) +
      (∑ j : Fin t, g (c1Wire n t j)) +
      (∑ j : Fin t, g (c2Wire n t j)) := by
    intro g
    let e3 : (Fin n ⊕ Fin t ⊕ Fin t) ≃ Fin (n + 2 * t) :=
      { toFun := fun s => match s with
          | Sum.inl r => bWire n t r
          | Sum.inr (Sum.inl j) => c1Wire n t j
          | Sum.inr (Sum.inr j) => c2Wire n t j
        invFun := fun q =>
          if h1 : q.val < n then Sum.inl ⟨q.val, h1⟩
          else if h2 : q.val < n + t then Sum.inr (Sum.inl ⟨q.val - n, by omega⟩)
          else Sum.inr (Sum.inr ⟨q.val - (n + t), by omega⟩)
        left_inv := fun s => by
          rcases s with r | (j | j)
          · simp [bWire, r.isLt]
          · have h1 : ¬ (n + j.val < n) := by omega
            have h2 : n + j.val < n + t := by omega
            simp [c1Wire, h1, h2]
          · have h1 : ¬ (n + t + j.val < n) := by omega
            have h2 : ¬ (n + t + j.val < n + t) := by omega
            have h3 : n + t + j.val - (n + t) = j.val := by omega
            simp [c2Wire, h1, h2, h3]
        right_inv := fun q => by
          by_cases h1 : q.val < n
          · simp [h1, bWire]
          · by_cases h2 : q.val < n + t
            · simp only [h1, h2, ↓reduceDIte, c1Wire]; ext; simp only []; omega
            · simp only [h1, h2, ↓reduceDIte, c2Wire]; ext; simp only []; omega }
    rw [← Equiv.sum_comp e3 g, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
    rfl
  rw [hsplit]
  -- Evaluate B sum
  have hB : ∑ r : Fin n,
      (b2z (curX U e (k + 1) (bWire n t r)) * b2z (gadgetZ M fk (bWire n t r)) +
       b2z (curZ M qZ e (k + 1) (bWire n t r)) * b2z (gadgetX U fk (bWire n t r))) =
      (Uᵀ.mulVec qZ) fk := by
    simp only [gadgetZ_b, gadgetX_b, b2z, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro r _
    have hcz : curZ M qZ e (k + 1) (bWire n t r) = z2b (qZ r) := by
      simp [curZ, bWire, r.isLt]
    rw [hcz]
    change b2z (z2b (qZ r)) * b2z (z2b (U r fk)) = U r fk * qZ r
    rw [b2z_z2b, b2z_z2b, mul_comm]
  -- Evaluate C2 sum (= 0)
  have hC2 : ∑ j : Fin t,
      (b2z (curX U e (k + 1) (c2Wire n t j)) * b2z (gadgetZ M fk (c2Wire n t j)) +
       b2z (curZ M qZ e (k + 1) (c2Wire n t j)) * b2z (gadgetX U fk (c2Wire n t j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hcz : curZ M qZ e (k + 1) (c2Wire n t j) = false := by
      have h1 : ¬ (n + t + j.val < n) := by omega
      have h2 : ¬ (n + t + j.val < n + t) := by omega
      simp [curZ, c2Wire, h1, h2]
    rw [gadgetZ_c2, hcz]
    simp [b2z]
  -- Evaluate C1 sum (= (M.mulVec e) fk)
  have hC1 : ∑ j : Fin t,
      (b2z (curX U e (k + 1) (c1Wire n t j)) * b2z (gadgetZ M fk (c1Wire n t j)) +
       b2z (curZ M qZ e (k + 1) (c1Wire n t j)) * b2z (gadgetX U fk (c1Wire n t j))) =
      (M.mulVec e) fk := by
    rw [Finset.sum_add_distrib]
    have hterm1 : ∑ j : Fin t,
        b2z (curX U e (k + 1) (c1Wire n t j)) * b2z (gadgetZ M fk (c1Wire n t j)) =
        ∑ j : Fin t, if j.val ≤ k then M fk j * e j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      have h1 : ¬ (n + j.val < n) := by omega
      have h2 : n + j.val < n + t := by omega
      have hcx : curX U e (k + 1) (c1Wire n t j) =
          if j.val ≤ k then z2b (e j) else false := by
        simp [curX, c1Wire, h1, h2]
      rw [hcx, gadgetZ_c1]
      by_cases hle : j.val ≤ k
      · have hd : decide (j.val ≤ fk.val) = true := by simp [fk, hle]
        simp only [hle, ↓reduceIte, hd, Bool.true_and, b2z_z2b]
        have hsym : M j fk = M fk j := congrFun (congrFun hMsymm.eq fk) j
        rw [hsym, mul_comm]
      · simp [hle, b2z]
    have hterm2 : ∑ j : Fin t,
        b2z (curZ M qZ e (k + 1) (c1Wire n t j)) * b2z (gadgetX U fk (c1Wire n t j)) =
        ∑ p : Fin t, if k + 1 ≤ p.val then M fk p * e p else 0 := by
      rw [Finset.sum_eq_single fk]
      · have h1 : ¬ (n + k < n) := by omega
        have h2 : n + k < n + t := by omega
        have h3 : (⟨n + k - n, by omega⟩ : Fin t) = fk := Fin.ext (by simp [fk])
        have hcz : curZ M qZ e (k + 1) (c1Wire n t fk) =
            z2b (∑ p : Fin t, if k + 1 ≤ p.val then M fk p * e p else 0) := by
          simp only [curZ, c1Wire, fk, h1, h2, ↓reduceDIte]
          congr 1
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : k + 1 ≤ p.val
          · have hp2 : n + k - n ≤ p.val := by omega
            simp only [hp, hp2, and_self, ↓reduceIte, h3]; rfl
          · simp only [hp, false_and, ↓reduceIte]
        have hgx : gadgetX U fk (c1Wire n t fk) = true := by rw [gadgetX_c1]; simp
        rw [hcz, hgx, b2z_z2b]
        simp [b2z]
      · intro j _ hjk
        rw [gadgetX_c1]
        simp [hjk, b2z]
      · intro h; exact absurd (Finset.mem_univ fk) h
    rw [hterm1, hterm2, ← Finset.sum_add_distrib]
    change ∑ j : Fin t, ((if j.val ≤ k then M fk j * e j else 0) +
        (if k + 1 ≤ j.val then M fk j * e j else 0)) = ∑ j : Fin t, M fk j * e j
    apply Finset.sum_congr rfl
    intro j _
    by_cases hle : j.val ≤ k
    · have hgt : ¬ (k + 1 ≤ j.val) := by omega
      simp [hle, hgt]
    · have hge : k + 1 ≤ j.val := by omega
      simp [hle, hge]
  rw [hB, hC1, hC2, add_zero]
  rfl

lemma backward_induction {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (hMsymm : M.IsSymm)
    (qZ : Fin n → ZMod 2) (e : Fin t → ZMod 2)
    (he_valid : ∀ j : Fin t, e j = 1 → (Uᵀ.mulVec qZ + M.mulVec e) j = 1) :
    ∀ (r : ℕ) (hr : r ≤ t),
      ∃ lam : ℂ, lam ≠ 0 ∧
        projGe n t (t - r) *
          (circuitMatrix (suffixGadgets U M r hr))ᴴ *
          pauliXZ (curX U e t) (curZ M qZ e t) *
          circuitMatrix (suffixGadgets U M r hr) *
          projGe n t (t - r) =
        lam • (pauliXZ (curX U e (t - r)) (curZ M qZ e (t - r)) * projGe n t (t - r)) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, one_ne_zero, ?_⟩
    simp [suffixGadgets, circuitMatrix_nil, projGe_top]
  | succ r ih =>
    intro hr
    have hr' : r ≤ t := by omega
    obtain ⟨lam1, hlam1, ih1⟩ := ih hr'
    let k : ℕ := t - (r + 1)
    have hk : k < t := by omega
    have hk1 : t - r = k + 1 := by omega
    rw [hk1] at ih1
    let fk : Fin t := ⟨k, hk⟩
    let G := circuitMatrix (gadgetLayer U M fk)
    have hact : gadgetX U fk (c2Wire n t fk) || gadgetZ M fk (c2Wire n t fk) = true := by
      simp [gadgetX_c2]
    obtain ⟨_, _, c, hc, hPeq, hPh, hP2, hGeq⟩ :=
      pauliTGadget_props (gadgetX U fk) (gadgetZ M fk) (c2Wire n t fk) hact
    let P := (circuitMatrix (pauliV (gadgetX U fk) (gadgetZ M fk) (c2Wire n t fk)))ᴴ *
        zPow (bSingle (c2Wire n t fk)) *
        circuitMatrix (pauliV (gadgetX U fk) (gadgetZ M fk) (c2Wire n t fk))
    change P = c • pauliXZ (gadgetX U fk) (gadgetZ M fk) at hPeq
    change Pᴴ = P at hPh
    change P * P = 1 at hP2
    change G = tAlpha • 1 + tBeta • P at hGeq
    -- G commutes with projGe (k + 1) because gadgetX fk vanishes on c2Wire j for j ≥ k + 1
    have hP_comm_proj : projGe n t (k + 1) * P = P * projGe n t (k + 1) := by
      rw [hPeq, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      apply projGe_comm_pauliXZ
      intro j hj
      rw [gadgetX_c2]
      have hne : j ≠ fk := fun h => by have := congrArg Fin.val h; simp [fk] at this; omega
      simp [hne]
    have hG_comm_proj : projGe n t (k + 1) * G = G * projGe n t (k + 1) := by
      rw [hGeq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hP_comm_proj]
    have hGh_comm_proj : projGe n t (k + 1) * Gᴴ = Gᴴ * projGe n t (k + 1) := by
      have h1 := congrArg Matrix.conjTranspose hG_comm_proj
      have hprojH : (projGe n t (k + 1))ᴴ = projGe n t (k + 1) := by
        ext a b
        rw [Matrix.conjTranspose_apply]
        simp only [projGe, Matrix.diagonal_apply]
        by_cases h : a = b
        · subst h; by_cases _hp : ∀ j : Fin t, k + 1 ≤ j.val → a (c2Wire n t j) = false <;> simp
        · simp [h, Ne.symm h]
      simp only [Matrix.conjTranspose_mul, hprojH] at h1
      exact h1.symm
    -- Reduce LHS to lam1 • (projGe k * Gᴴ * pauliXZ (curX (k+1)) (curZ (k+1)) * G * projGe k)
    have hreduce :
        projGe n t k *
          (circuitMatrix (suffixGadgets U M (r + 1) hr))ᴴ *
          pauliXZ (curX U e t) (curZ M qZ e t) *
          circuitMatrix (suffixGadgets U M (r + 1) hr) *
          projGe n t k =
        lam1 • (projGe n t k * Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G * projGe n t k) := by
      have hcirc : circuitMatrix (suffixGadgets U M (r + 1) hr) =
          circuitMatrix (suffixGadgets U M r hr') * G := by
        simp only [suffixGadgets, circuitMatrix_append]; rfl
      rw [hcirc, Matrix.conjTranspose_mul]
      calc projGe n t k * (Gᴴ * (circuitMatrix (suffixGadgets U M r hr'))ᴴ) *
            pauliXZ (curX U e t) (curZ M qZ e t) *
            (circuitMatrix (suffixGadgets U M r hr') * G) * projGe n t k
          = projGe n t k * projGe n t (k + 1) * Gᴴ *
            (circuitMatrix (suffixGadgets U M r hr'))ᴴ * pauliXZ (curX U e t) (curZ M qZ e t) *
            circuitMatrix (suffixGadgets U M r hr') * G * (projGe n t (k + 1) * projGe n t k) := by
              rw [projGe_mul_succ, projGe_succ_mul]; simp only [Matrix.mul_assoc]
        _ = projGe n t k * Gᴴ *
            (projGe n t (k + 1) * (circuitMatrix (suffixGadgets U M r hr'))ᴴ *
              pauliXZ (curX U e t) (curZ M qZ e t) *
              circuitMatrix (suffixGadgets U M r hr') * projGe n t (k + 1)) *
            G * projGe n t k := by
              calc projGe n t k * projGe n t (k + 1) * Gᴴ *
                    (circuitMatrix (suffixGadgets U M r hr'))ᴴ * pauliXZ (curX U e t) (curZ M qZ e t) *
                    circuitMatrix (suffixGadgets U M r hr') * G * (projGe n t (k + 1) * projGe n t k)
                  = projGe n t k * (projGe n t (k + 1) * Gᴴ) *
                    (circuitMatrix (suffixGadgets U M r hr'))ᴴ * pauliXZ (curX U e t) (curZ M qZ e t) *
                    circuitMatrix (suffixGadgets U M r hr') * (G * projGe n t (k + 1)) * projGe n t k := by
                      simp only [Matrix.mul_assoc]
                _ = projGe n t k * (Gᴴ * projGe n t (k + 1)) *
                    (circuitMatrix (suffixGadgets U M r hr'))ᴴ * pauliXZ (curX U e t) (curZ M qZ e t) *
                    circuitMatrix (suffixGadgets U M r hr') * (projGe n t (k + 1) * G) * projGe n t k := by
                      rw [hGh_comm_proj, ← hG_comm_proj]
                _ = projGe n t k * Gᴴ *
                    (projGe n t (k + 1) * (circuitMatrix (suffixGadgets U M r hr'))ᴴ *
                      pauliXZ (curX U e t) (curZ M qZ e t) *
                      circuitMatrix (suffixGadgets U M r hr') * projGe n t (k + 1)) *
                    G * projGe n t k := by simp only [Matrix.mul_assoc]
        _ = projGe n t k * Gᴴ *
            (lam1 • (pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * projGe n t (k + 1))) *
            G * projGe n t k := by rw [ih1]
        _ = lam1 • (projGe n t k * Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) *
            (projGe n t (k + 1) * G * projGe n t k)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = lam1 • (projGe n t k * Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) *
            G * projGe n t k) := by
              rw [hG_comm_proj, Matrix.mul_assoc G (projGe n t (k + 1)) (projGe n t k),
                  projGe_succ_mul]
              simp only [Matrix.mul_assoc]
    change ∃ lam : ℂ, lam ≠ 0 ∧
      projGe n t k * (circuitMatrix (suffixGadgets U M (r + 1) hr))ᴴ *
        pauliXZ (curX U e t) (curZ M qZ e t) *
        circuitMatrix (suffixGadgets U M (r + 1) hr) * projGe n t k =
      lam • (pauliXZ (curX U e k) (curZ M qZ e k) * projGe n t k)
    rw [hreduce]
    have hconj := pauliTGadget_conj G P (pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) hGeq hPh hP2
    have hsymp_val := symp_cur_gadget U M hMsymm qZ e k hk
    have hcomm_sign :
        pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * P =
          (bSign (z2b ((Uᵀ.mulVec qZ + M.mulVec e) fk))) •
            (P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) := by
      rw [hPeq, Matrix.mul_smul, Matrix.smul_mul, pauliXZ_comm_rel, sympSign_eq_bSign_sum,
          hsymp_val]
      exact smul_comm c _ _
    have hcurX_c2_ge : ∀ j : Fin t, k ≤ j.val → curX U e k (c2Wire n t j) = false := by
      intro j hj
      have h1 : ¬ (n + t + j.val < n) := by omega
      have h2 : ¬ (n + t + j.val < n + t) := by omega
      have h3 : ¬ (j.val < k) := by omega
      simp [curX, c2Wire, h1, h2, h3]
    have hcurX_comm_proj : projGe n t k * pauliXZ (curX U e k) (curZ M qZ e k) * projGe n t k =
        pauliXZ (curX U e k) (curZ M qZ e k) * projGe n t k := by
      rw [projGe_comm_pauliXZ (curX U e k) (curZ M qZ e k) hcurX_c2_ge,
          Matrix.mul_assoc, projGe_mul_self]
    have hsqrt_ne : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
      intro h
      have hr0 : Real.sqrt 2 / 2 = 0 := Complex.ofReal_eq_zero.mp h
      have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
      linarith
    rcases zmod2_eq_zero_or_one (e fk) with he0 | he1
    · -- Case e fk = 0: cur k = cur (k+1), which has false on c2Wire k; P * cur (k+1) has true on c2Wire k (killed!)
      have hcx_eq : curX U e k = curX U e (k + 1) := by
        rw [curX_step U e k hk]; simp [fk, he0]
      have hcz_eq : curZ M qZ e k = curZ M qZ e (k + 1) := by
        rw [curZ_step M qZ e k hk]; simp [fk, he0]
      rcases zmod2_eq_zero_or_one ((Uᵀ.mulVec qZ + M.mulVec e) fk) with hs0 | hs1
      · -- Commutes: scalar × 1
        have hcomm : pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * P =
            P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) := by
          rw [hcomm_sign, hs0]; simp [z2b, bSign]
        refine ⟨lam1, hlam1, ?_⟩
        calc lam1 • (projGe n t k * Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G * projGe n t k)
            = lam1 • (projGe n t k * (Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G) * projGe n t k) := by
              simp only [Matrix.mul_assoc]
          _ = lam1 • (projGe n t k * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * projGe n t k) := by
              rw [hconj.1 hcomm]
          _ = lam1 • (pauliXZ (curX U e k) (curZ M qZ e k) * projGe n t k) := by
              rw [← hcx_eq, ← hcz_eq, hcurX_comm_proj]
      · -- Anticommutes: second term dies under projGe k!
        have hanti : pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * P =
            -(P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) := by
          rw [hcomm_sign, hs1]; simp [z2b, bSign]
        have hkill : projGe n t k * (P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) *
            projGe n t k = 0 := by
          rw [hPeq, Matrix.smul_mul, pauliXZ_mul, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
          have htrue : bXor (gadgetX U fk) (curX U e (k + 1)) (c2Wire n t fk) = true := by
            rw [← hcx_eq]
            simp [bXor, gadgetX_c2, hcurX_c2_ge fk (le_refl k)]
          rw [projGe_sandwich_kill hk _ _ htrue, smul_zero]
        refine ⟨lam1 * ((Real.sqrt 2 / 2 : ℝ) : ℂ), mul_ne_zero hlam1 hsqrt_ne, ?_⟩
        have hstep_conj : Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G =
            ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) +
            (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
              (P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) := hconj.2 hanti
        calc lam1 • (projGe n t k * Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G * projGe n t k)
            = lam1 • (projGe n t k * (Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G) * projGe n t k) := by
              simp only [Matrix.mul_assoc]
          _ = lam1 • (((Real.sqrt 2 / 2 : ℝ) : ℂ) •
                (projGe n t k * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * projGe n t k) +
              (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
                (projGe n t k * (P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) * projGe n t k)) := by
              rw [hstep_conj]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = (lam1 * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
                (pauliXZ (curX U e k) (curZ M qZ e k) * projGe n t k) := by
              rw [hkill, smul_zero, add_zero, ← hcx_eq, ← hcz_eq, hcurX_comm_proj, smul_smul]
    · -- Case e fk = 1: by he_valid, (Uᵀ qZ + M e) fk = 1 -> anticommutes! First term dies, second survives!
      have hs1 : (Uᵀ.mulVec qZ + M.mulVec e) fk = 1 := he_valid fk he1
      have hanti : pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * P =
          -(P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) := by
        rw [hcomm_sign, hs1]; simp [z2b, bSign]
      have hcx_eq : curX U e k = bXor (gadgetX U fk) (curX U e (k + 1)) := by
        rw [curX_step U e k hk]; simp [fk, he1]
      have hcz_eq : curZ M qZ e k = bXor (gadgetZ M fk) (curZ M qZ e (k + 1)) := by
        rw [curZ_step M qZ e k hk]; simp [fk, he1]
      have htrue1 : curX U e (k + 1) (c2Wire n t fk) = true := by
        have h1 : ¬ (n + t + k < n) := by omega
        have h2 : ¬ (n + t + k < n + t) := by omega
        simp [curX, c2Wire, fk, h1, h2, he1, z2b]
      have hkill1 : projGe n t k * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * projGe n t k = 0 :=
        projGe_sandwich_kill hk _ _ htrue1
      have hPmul : P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) =
          (c * zChar (gadgetZ M fk) (curX U e (k + 1))) • pauliXZ (curX U e k) (curZ M qZ e k) := by
        rw [hPeq, Matrix.smul_mul, pauliXZ_mul, smul_smul, ← hcx_eq, ← hcz_eq]
      let lam2 : ℂ := lam1 * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (c * zChar (gadgetZ M fk) (curX U e (k + 1))))
      have hlam2 : lam2 ≠ 0 := by
        apply mul_ne_zero hlam1
        apply mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsqrt_ne)
        exact mul_ne_zero hc (zChar_ne_zero _ _)
      refine ⟨lam2, hlam2, ?_⟩
      have hstep_conj : Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G =
          ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) +
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
            (P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) := hconj.2 hanti
      calc lam1 • (projGe n t k * Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G * projGe n t k)
          = lam1 • (projGe n t k * (Gᴴ * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * G) * projGe n t k) := by
            simp only [Matrix.mul_assoc]
        _ = lam1 • (((Real.sqrt 2 / 2 : ℝ) : ℂ) •
              (projGe n t k * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1)) * projGe n t k) +
            (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
              (projGe n t k * (P * pauliXZ (curX U e (k + 1)) (curZ M qZ e (k + 1))) * projGe n t k)) := by
            rw [hstep_conj]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = lam2 • (pauliXZ (curX U e k) (curZ M qZ e k) * projGe n t k) := by
            rw [hkill1, smul_zero, zero_add, hPmul, Matrix.mul_smul, Matrix.smul_mul,
                hcurX_comm_proj, smul_smul, smul_smul]
            congr 1
            simp only [lam2]
            ring

/-- Every valid `(qZ, e)` puts `pauliXZ (U e) qZ` in the complex span of the POVM elements. -/
lemma pauliXZ_mem_povm_span {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (hMsymm : M.IsSymm)
    (qZ : Fin n → ZMod 2) (e : Fin t → ZMod 2)
    (he_valid : ∀ j : Fin t, e j = 1 → (Uᵀ.mulVec qZ + M.mulVec e) j = 1) :
    pauliXZ (fun r => z2b (U.mulVec e r)) (fun r => z2b (qZ r)) ∈
      Submodule.span ℂ (Set.range (povmElement n (2 * t) (mainCircuit U M))) := by
  let L := mainCircuit U M
  let w : Basis (n + 2 * t) := fun q =>
    if h1 : q.val < n then z2b (qZ ⟨q.val, h1⟩)
    else if h2 : q.val < n + t then z2b (e ⟨q.val - n, by omega⟩)
    else z2b (e ⟨q.val - (n + t), by omega⟩)
  let ket : Basis n → Basis (n + 2 * t) := fun s k =>
    if h : k.val < n then s ⟨k.val, h⟩ else false
  -- First, ∑ b, zChar w b • povmElement n (2*t) L b is in the span
  have hsum_mem : (∑ b : Basis (n + 2 * t), zChar w b • povmElement n (2 * t) L b) ∈
      Submodule.span ℂ (Set.range (povmElement n (2 * t) L)) := by
    apply Submodule.sum_mem
    intro b _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  -- Second, evaluate entry (s, s') of that sum = ((circuitMatrix L)ᴴ * zPow w * circuitMatrix L) (ket s) (ket s')
  have hsum_entry : ∀ s s' : Basis n,
      (∑ b : Basis (n + 2 * t), zChar w b • povmElement n (2 * t) L b) s s' =
      (projGe n t 0 * (circuitMatrix L)ᴴ * zPow w * circuitMatrix L * projGe n t 0) (ket s) (ket s') := by
    intro s s'
    have hproj_ket : ∀ x : Basis n, ∀ j : Fin t, 0 ≤ j.val → ket x (c2Wire n t j) = false := by
      intro x j _
      have h1 : ¬ (n + t + j.val < n) := by omega
      simp [ket, c2Wire, h1]
    have hproj_lhs : (projGe n t 0 * (circuitMatrix L)ᴴ * zPow w * circuitMatrix L * projGe n t 0)
        (ket s) (ket s') = ((circuitMatrix L)ᴴ * zPow w * circuitMatrix L) (ket s) (ket s') := by
      rw [Matrix.mul_assoc (projGe n t 0), Matrix.mul_assoc (projGe n t 0),
          Matrix.mul_assoc (projGe n t 0), projGe, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp [hproj_ket]
    rw [hproj_lhs]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, povmElement]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [zPow, Matrix.diagonal_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]; ring
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ b) h
  -- Third, evaluate (circuitMatrix (ancillaHLayers n t))ᴴ * zPow w * circuitMatrix (ancillaHLayers n t)
  let ancWires : List (Fin (n + 2 * t)) :=
    (List.finRange (2 * t)).map (fun j => ⟨n + j.val, by omega⟩)
  have hanc_nodup : ancWires.Nodup := by
    apply List.Nodup.map _ (List.nodup_finRange (2 * t))
    intro a b hab
    exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
  have hanc_map : ancillaHLayers n t = ancWires.map Gate.H := by
    simp [ancillaHLayers, ancWires, List.map_map]
  have hanc_mem : ∀ q : Fin (n + 2 * t), q ∈ ancWires ↔ ¬ (q.val < n) := by
    intro q
    simp only [ancWires, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, rfl⟩; simp
    · intro hge
      refine ⟨⟨q.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
  have hH_conj :
      (circuitMatrix (ancillaHLayers n t))ᴴ * zPow w * circuitMatrix (ancillaHLayers n t) =
      pauliXZ (curX U e t) (curZ M qZ e t) := by
    rw [hanc_map, hLayer_conj_zPow ancWires hanc_nodup w, curX_top, curZ_top]
    congr 1
    · funext q; by_cases h1 : q.val < n
      · simp [h1, hanc_mem]
      · have hm : q ∈ ancWires := (hanc_mem q).mpr h1
        simp [h1, hm, w]
    · funext q; by_cases h1 : q.val < n
      · have hm : q ∉ ancWires := fun hm => ((hanc_mem q).mp hm) h1
        simp [h1, hm, w]
      · have hm : q ∈ ancWires := (hanc_mem q).mpr h1
        simp [h1, hm]
  -- Fourth, combine with backward_induction at r = t!
  obtain ⟨lam, hlam, hback⟩ := backward_induction U M hMsymm qZ e he_valid t (le_refl t)
  rw [Nat.sub_self] at hback
  have hfull :
      projGe n t 0 * (circuitMatrix L)ᴴ * zPow w * circuitMatrix L * projGe n t 0 =
      lam • (pauliXZ (curX U e 0) (curZ M qZ e 0) * projGe n t 0) := by
    simp only [L, mainCircuit, circuitMatrix_append, Matrix.conjTranspose_mul]
    calc projGe n t 0 * ((circuitMatrix (suffixGadgets U M t (le_refl t)))ᴴ *
            (circuitMatrix (ancillaHLayers n t))ᴴ) * zPow w *
            (circuitMatrix (ancillaHLayers n t) * circuitMatrix (suffixGadgets U M t (le_refl t))) *
            projGe n t 0
        = projGe n t 0 * (circuitMatrix (suffixGadgets U M t (le_refl t)))ᴴ *
            ((circuitMatrix (ancillaHLayers n t))ᴴ * zPow w * circuitMatrix (ancillaHLayers n t)) *
            circuitMatrix (suffixGadgets U M t (le_refl t)) * projGe n t 0 := by
              simp only [Matrix.mul_assoc]
      _ = projGe n t 0 * (circuitMatrix (suffixGadgets U M t (le_refl t)))ᴴ *
            pauliXZ (curX U e t) (curZ M qZ e t) *
            circuitMatrix (suffixGadgets U M t (le_refl t)) * projGe n t 0 := by rw [hH_conj]
      _ = lam • (pauliXZ (curX U e 0) (curZ M qZ e 0) * projGe n t 0) := hback
  -- Fifth, show ∑ b, zChar w b • povmElement b = lam • pauliXZ (U e) qZ!
  have hmat_eq :
      (∑ b : Basis (n + 2 * t), zChar w b • povmElement n (2 * t) L b) =
      lam • pauliXZ (fun r => z2b (U.mulVec e r)) (fun r => z2b (qZ r)) := by
    ext s s'
    rw [hsum_entry s s', hfull]
    have hproj_ket : ∀ j : Fin t, 0 ≤ j.val → ket s' (c2Wire n t j) = false := by
      intro j _
      simp only [ket, c2Wire]
      split_ifs with h1
      · omega
      · rfl
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [projGe, Matrix.mul_diagonal]
    rw [ite_eq_left_iff.mpr (fun hh => absurd hproj_ket hh), mul_one]
    simp only [pauliXZ]
    have hiff : (ket s = bXor (ket s') (curX U e 0)) ↔
        (s = bXor s' (fun r => z2b (U.mulVec e r))) := by
      constructor
      · intro h
        funext r
        have hr := congrFun h (bWire n t r)
        have hcx : curX U e 0 (bWire n t r) = z2b (U.mulVec e r) := by
          simp only [curX, bWire, r.isLt, ↓reduceDIte, Nat.zero_le, ↓reduceIte]
          rfl
        simp only [ket, bXor, hcx] at hr
        simpa [bWire, r.isLt, bXor] using hr
      · intro h
        funext q
        by_cases h1 : q.val < n
        · have hr := congrFun h ⟨q.val, h1⟩
          have hcx : curX U e 0 q = z2b (U.mulVec e ⟨q.val, h1⟩) := by
            simp only [curX, h1, ↓reduceDIte, Nat.zero_le, ↓reduceIte]
            rfl
          simpa [ket, h1, bXor, hcx] using hr
        · by_cases h2 : q.val < n + t
          · simp [ket, h1, bXor, curX, h2]
          · simp [ket, h1, bXor, curX, h2]
    have hchar : zChar (curZ M qZ e 0) (ket s') = zChar (fun r => z2b (qZ r)) s' := by
      unfold zChar
      -- Split product over Fin (n + 2 * t) into < n and ≥ n
      let e2 : (Fin n ⊕ Fin (2 * t)) ≃ Fin (n + 2 * t) := finSumFinEquiv
      rw [← Equiv.prod_comp e2, Fintype.prod_sum_type]
      have hleft : ∏ r : Fin n,
          (if curZ M qZ e 0 (e2 (Sum.inl r)) then bSign (ket s' (e2 (Sum.inl r))) else 1) =
          ∏ r : Fin n, (if z2b (qZ r) then bSign (s' r) else 1) := by
        apply Finset.prod_congr rfl
        intro r _
        have hlt : (e2 (Sum.inl r)).val < n := by simp [e2, finSumFinEquiv_apply_left]
        have hval : (⟨(e2 (Sum.inl r)).val, hlt⟩ : Fin n) = r := by
          ext; simp [e2, finSumFinEquiv_apply_left]
        simp [curZ, ket, hlt, hval]
      have hright : ∏ j : Fin (2 * t),
          (if curZ M qZ e 0 (e2 (Sum.inr j)) then bSign (ket s' (e2 (Sum.inr j))) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro j _
        have hge : ¬ ((e2 (Sum.inr j)).val < n) := by simp [e2, finSumFinEquiv_apply_right]
        simp [ket, hge, bSign]
      rw [hleft, hright, mul_one]
    by_cases hs : s = bXor s' (fun r => z2b (U.mulVec e r))
    · rw [ite_eq_left_iff.mpr (fun hh => absurd (hiff.mpr hs) hh),
          ite_eq_left_iff.mpr (fun hh => absurd hs hh), hchar]
    · rw [ite_eq_right_iff.mpr (fun hh => absurd (hiff.mp hh) hs),
          ite_eq_right_iff.mpr (fun hh => absurd hh hs)]
  rw [hmat_eq] at hsum_mem
  have h1 := Submodule.smul_mem _ lam⁻¹ hsum_mem
  rwa [smul_smul, inv_mul_cancel₀ hlam, one_smul] at h1

theorem refutation : ¬ Goal := by
  intro hGoal
  obtain ⟨U, M, hMsymm, hcov⟩ := exists_f2_cover_37_73
  have hwf_t := mainCircuit_wf_tCount U M
  have hIC : IsInformationallyComplete 37 (2 * 73) (mainCircuit U M) := by
    unfold IsInformationallyComplete
    rw [eq_top_iff, ← pauliXZ_span_top 37, Submodule.span_le]
    rintro _ ⟨⟨qXb, qZb⟩, rfl⟩
    let qX : Fin 37 → ZMod 2 := fun r => b2z (qXb r)
    let qZ : Fin 37 → ZMod 2 := fun r => b2z (qZb r)
    obtain ⟨e, hUe, he_valid⟩ := hcov qX qZ
    have hmem := pauliXZ_mem_povm_span U M hMsymm qZ e he_valid
    have hqx_eq : (fun r => z2b (U.mulVec e r)) = qXb := by
      funext r; rw [hUe]; exact z2b_b2z (qXb r)
    have hqz_eq : (fun r => z2b (qZ r)) = qZb := by
      funext r; exact z2b_b2z (qZb r)
    rw [hqx_eq, hqz_eq] at hmem
    exact hmem
  exact hGoal 37 (by decide) (2 * 73) (mainCircuit U M) hwf_t.1 (by rw [hwf_t.2]; decide) hIC

end MainConstruction

end TDopedICRefutation

theorem BR.solution :
    ¬ (Boundless.Problems.Curated.TDopedInformationalCompletenessTCount.Goal) :=
  TDopedICRefutation.refutation

theorem BR.disproof :
    ¬ (Boundless.Problems.Curated.TDopedInformationalCompletenessTCount.Goal) :=
  TDopedICRefutation.refutation
