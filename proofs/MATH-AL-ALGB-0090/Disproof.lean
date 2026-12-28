import Boundless.Problems.Curated.ThomasMultirankConjecture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi

namespace ThomasMultirankCE

open Boundless.Problems.Curated.ThomasMultirankConjecture

/-- The star poset `o < a, b, c`. -/
inductive Pt : Type
  | o | a | b | c
  deriving DecidableEq

instance : Fintype Pt where
  elems := {Pt.o, Pt.a, Pt.b, Pt.c}
  complete x := by cases x <;> simp

instance : PartialOrder Pt where
  le x y := x = y ∨ x = Pt.o
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl
    · exact hyz
    · exact Or.inr rfl
  le_antisymm x y hxy hyx := by
    rcases hxy with h | h
    · exact h
    · rcases hyx with h' | h'
      · exact h'.symm
      · exact h.trans h'.symm

theorem le_def {x y : Pt} : x ≤ y ↔ x = y ∨ x = Pt.o := Iff.rfl

instance (x y : Pt) : Decidable (x ≤ y) := decidable_of_iff _ le_def.symm

theorem o_le (t : Pt) : Pt.o ≤ t := Or.inr rfl

def cd : Pt → ℕ
  | .o => 4
  | _ => 3

def fa (i : Fin 4) : Fin 3 := if i.1 = 0 then 0 else if i.1 = 1 then 0 else if i.1 = 2 then 1 else 2
def fb (i : Fin 4) : Fin 3 := if i.1 = 0 then 0 else if i.1 = 1 then 1 else if i.1 = 2 then 0 else 2
def fc1 (i : Fin 4) : Fin 3 := if i.1 = 0 then 0 else if i.1 = 1 then 1 else if i.1 = 2 then 1 else 2
def fc2 (i : Fin 4) : Fin 3 := if i.1 = 0 then 0 else if i.1 = 1 then 1 else if i.1 = 2 then 2 else 0

def mp (g : Fin 4 → Fin 3) : ∀ {x y : Pt}, x ≤ y → Fin (cd x) → Fin (cd y)
  | .o, .a, _ => fa
  | .o, .b, _ => fb
  | .o, .c, _ => g
  | .o, .o, _ => id
  | .a, .a, _ => id
  | .b, .b, _ => id
  | .c, .c, _ => id
  | _, y, _ => fun _ => ⟨0, by cases y <;> decide⟩

def mkB (g : Fin 4 → Fin 3) : PersistenceSet Pt where
  card := cd
  map := fun h => mp g h
  map_id := by intro x i; cases x <;> rfl
  map_comp := by
    intro x y z hxy hyz i
    cases x <;> cases y <;> cases z <;>
      first | rfl | exact absurd hxy (by decide) | exact absurd hyz (by decide)

/-! ## Generic linear algebra facts -/

theorem linMap_zero {P : Type} [PartialOrder P] (B : PersistenceSet P) {x y : P} (h : x ≤ y) :
    linMap B h 0 = 0 := by
  funext j; simp [linMap]

theorem linMap_refl {P : Type} [PartialOrder P] (B : PersistenceSet P) {x : P} (h : x ≤ x)
    (v : Fin (B.card x) → ℝ) : linMap B h v = v := by
  funext j
  have hm : ∀ i, B.map h i = i := B.map_id x
  unfold linMap
  simp only [hm]
  rw [Finset.sum_filter, Finset.sum_ite_eq']
  simp

theorem linMap_sum {P : Type} [PartialOrder P] (B : PersistenceSet P) {x y : P} (h : x ≤ y)
    {k : ℕ} (c : Fin k → ℝ) (u : Fin k → Fin (B.card x) → ℝ) :
    linMap B h (∑ r, c r • u r) = ∑ r, c r • linMap B h (u r) := by
  funext j
  simp only [linMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem sliceOp_sum {P : Type} [PartialOrder P] (B : PersistenceSet P) (S₁ S₂ : Finset P)
    {k : ℕ} (c : Fin k → ℝ) (us : Fin k → ((x : S₁) → Fin (B.card x.1) → ℝ)) (y : S₂)
    (j : Fin (B.card y.1)) :
    sliceOp B S₁ S₂ (∑ r, c r • us r) y j = ∑ r, c r * sliceOp B S₁ S₂ (us r) y j := by
  simp only [sliceOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with h
  · rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [linMap_sum, Finset.sum_apply]
    simp
  · simp

/-! ## Transfer of ranks along kernel comparisons -/

def RS {P : Type} [PartialOrder P] (B : PersistenceSet P) (S₁ S₂ : Finset P) : Set ℕ :=
  { k : ℕ | ∃ us : Fin k → ((x : S₁) → Fin (B.card x.1) → ℝ),
    ∀ c : Fin k → ℝ,
      (∀ (y : S₂) (j : Fin (B.card y.1)), ∑ r : Fin k, c r * sliceOp B S₁ S₂ (us r) y j = 0) →
      ∀ r, c r = 0 }

theorem mr_def {P : Type} [PartialOrder P] (B : PersistenceSet P) (S₁ S₂ : Finset P) :
    multirank B S₁ S₂ = sSup (RS B S₁ S₂) := rfl

abbrev Dom {P : Type} [PartialOrder P] (B : PersistenceSet P) (S₁ : Finset P) :=
  (x : S₁) → Fin (B.card x.1) → ℝ

theorem transfer {P : Type} [PartialOrder P] (B B' : PersistenceSet P) (S₁ S₂ : Finset P)
    (Q : Dom B S₁ →ₗ[ℝ] Dom B' S₁)
    (hQ : ∀ v : Dom B S₁,
      (∀ y j, sliceOp B' S₁ S₂ (Q v) y j = 0) → ∀ y j, sliceOp B S₁ S₂ v y j = 0)
    (k : ℕ) (hk : k ∈ RS B S₁ S₂) : k ∈ RS B' S₁ S₂ := by
  obtain ⟨us, hus⟩ := hk
  refine ⟨fun r => Q (us r), fun c hc => hus c ?_⟩
  intro y j
  rw [← sliceOp_sum]
  refine hQ (∑ r, c r • us r) ?_ y j
  intro y' j'
  rw [map_sum]
  simp only [map_smul]
  rw [sliceOp_sum]
  exact hc y' j'

theorem sliceOp_zero {P : Type} [PartialOrder P] (B : PersistenceSet P) (S₁ S₂ : Finset P)
    (y : S₂) (j : Fin (B.card y.1)) : sliceOp B S₁ S₂ 0 y j = 0 := by
  have h := sliceOp_sum B S₁ S₂ (k := 0) (fun _ => 0) (fun _ => 0) y j
  simpa using h

/-! ## Shape of the slice operators on the star poset -/

theorem diag_inj (B : PersistenceSet Pt) (S : Finset Pt) (v : (x : S) → Fin (B.card x.1) → ℝ)
    (hv : ∀ y j, sliceOp B S S v y j = 0) : v = 0 := by
  have hO : ∀ (ho : Pt.o ∈ S), v ⟨Pt.o, ho⟩ = 0 := by
    intro ho
    funext j
    have h1 := hv ⟨Pt.o, ho⟩ j
    unfold sliceOp at h1
    rw [Fintype.sum_eq_single ⟨Pt.o, ho⟩] at h1
    · rw [dite_eq_left_of_eq_true (eq_true le_rfl), linMap_refl] at h1
      exact h1
    · intro x hx
      have hn : ¬ (x.1 ≤ (⟨Pt.o, ho⟩ : S).1) := by
        rintro (h | h)
        · exact hx (Subtype.ext h)
        · exact hx (Subtype.ext h)
      rw [dite_eq_right_of_eq_false (eq_false hn)]
  funext y j
  have h1 := hv y j
  unfold sliceOp at h1
  rw [Fintype.sum_eq_single y] at h1
  · rw [dite_eq_left_of_eq_true (eq_true le_rfl), linMap_refl] at h1
    exact h1
  · intro x hx
    by_cases h : x.1 ≤ y.1
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      rcases h with h | h
      · exact absurd (Subtype.ext h) hx
      · obtain ⟨xv, hx2⟩ := x
        simp only at h
        subst h
        rw [hO hx2, linMap_zero]
        rfl
    · rw [dite_eq_right_of_eq_false (eq_false h)]

theorem zero_of_not_o (B : PersistenceSet Pt) (S₁ S₂ : Finset Pt) (hd : Disjoint S₁ S₂)
    (ho : Pt.o ∉ S₁) (v : (x : S₁) → Fin (B.card x.1) → ℝ) (y : S₂) (j : Fin (B.card y.1)) :
    sliceOp B S₁ S₂ v y j = 0 := by
  unfold sliceOp
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hn : ¬ (x.1 ≤ y.1) := by
    rintro (h | h)
    · exact Finset.disjoint_left.mp hd x.2 (by rw [h]; exact y.2)
    · exact ho (by rw [← h]; exact x.2)
  rw [dite_eq_right_of_eq_false (eq_false hn)]

theorem slice_single (B : PersistenceSet Pt) (S₁ S₂ : Finset Pt) (hd : Disjoint S₁ S₂)
    (ho : Pt.o ∈ S₁) (v : (x : S₁) → Fin (B.card x.1) → ℝ) (y : S₂) (j : Fin (B.card y.1)) :
    sliceOp B S₁ S₂ v y j = linMap B (o_le y.1) (v ⟨Pt.o, ho⟩) j := by
  unfold sliceOp
  rw [Fintype.sum_eq_single ⟨Pt.o, ho⟩]
  · rw [dite_eq_left_of_eq_true (eq_true (o_le y.1))]
  · intro x hx
    have hn : ¬ (x.1 ≤ y.1) := by
      rintro (h | h)
      · exact Finset.disjoint_left.mp hd x.2 (by rw [h]; exact y.2)
      · exact hx (Subtype.ext h)
    rw [dite_eq_right_of_eq_false (eq_false hn)]

/-! ## Explicit kernels at `o` -/

theorem fin4_cases (p : Fin 4 → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ i, p i := by
  intro i
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact absurd hi (by omega)

theorem fin3_cases (p : Fin 3 → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := by
  intro i
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact absurd hi (by omega)

theorem lin_eval {P : Type} [PartialOrder P] (B : PersistenceSet P) {x y : P} (h : x ≤ y)
    (v : Fin (B.card x) → ℝ) (j : Fin (B.card y)) :
    linMap B h v j = ∑ i, if B.map h i = j then v i else 0 := by
  unfold linMap
  rw [Finset.sum_filter]

theorem eval_a (g : Fin 4 → Fin 3) (w : Fin 4 → ℝ) (j : Fin 3) :
    linMap (mkB g) (o_le Pt.a) w j = ∑ i : Fin 4, if fa i = j then w i else 0 :=
  lin_eval (mkB g) (o_le Pt.a) w j

theorem eval_b (g : Fin 4 → Fin 3) (w : Fin 4 → ℝ) (j : Fin 3) :
    linMap (mkB g) (o_le Pt.b) w j = ∑ i : Fin 4, if fb i = j then w i else 0 :=
  lin_eval (mkB g) (o_le Pt.b) w j

theorem eval_c (g : Fin 4 → Fin 3) (w : Fin 4 → ℝ) (j : Fin 3) :
    linMap (mkB g) (o_le Pt.c) w j = ∑ i : Fin 4, if g i = j then w i else 0 :=
  lin_eval (mkB g) (o_le Pt.c) w j

theorem Za (g : Fin 4 → Fin 3) (w : Fin 4 → ℝ) (hz : linMap (mkB g) (o_le Pt.a) w = 0) :
    w 0 + w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 := by
  have h0 : (∑ i : Fin 4, if fa i = 0 then w i else 0) = 0 :=
    (eval_a g w 0).symm.trans (congrFun hz (0 : Fin 3))
  have h1 : (∑ i : Fin 4, if fa i = 1 then w i else 0) = 0 :=
    (eval_a g w 1).symm.trans (congrFun hz (1 : Fin 3))
  have h2 : (∑ i : Fin 4, if fa i = 2 then w i else 0) = 0 :=
    (eval_a g w 2).symm.trans (congrFun hz (2 : Fin 3))
  simp [Fin.sum_univ_four, fa] at h0 h1 h2
  exact ⟨by grind, by grind, by grind⟩

theorem Zb (g : Fin 4 → Fin 3) (w : Fin 4 → ℝ) (hz : linMap (mkB g) (o_le Pt.b) w = 0) :
    w 0 + w 2 = 0 ∧ w 1 = 0 ∧ w 3 = 0 := by
  have h0 : (∑ i : Fin 4, if fb i = 0 then w i else 0) = 0 :=
    (eval_b g w 0).symm.trans (congrFun hz (0 : Fin 3))
  have h1 : (∑ i : Fin 4, if fb i = 1 then w i else 0) = 0 :=
    (eval_b g w 1).symm.trans (congrFun hz (1 : Fin 3))
  have h2 : (∑ i : Fin 4, if fb i = 2 then w i else 0) = 0 :=
    (eval_b g w 2).symm.trans (congrFun hz (2 : Fin 3))
  simp [Fin.sum_univ_four, fb] at h0 h1 h2
  exact ⟨by grind, by grind, by grind⟩

theorem Zc1 (w : Fin 4 → ℝ) (hz : linMap (mkB fc1) (o_le Pt.c) w = 0) :
    w 0 = 0 ∧ w 1 + w 2 = 0 ∧ w 3 = 0 := by
  have h0 : (∑ i : Fin 4, if fc1 i = 0 then w i else 0) = 0 :=
    (eval_c fc1 w 0).symm.trans (congrFun hz (0 : Fin 3))
  have h1 : (∑ i : Fin 4, if fc1 i = 1 then w i else 0) = 0 :=
    (eval_c fc1 w 1).symm.trans (congrFun hz (1 : Fin 3))
  have h2 : (∑ i : Fin 4, if fc1 i = 2 then w i else 0) = 0 :=
    (eval_c fc1 w 2).symm.trans (congrFun hz (2 : Fin 3))
  simp [Fin.sum_univ_four, fc1] at h0 h1 h2
  exact ⟨by grind, by grind, by grind⟩

theorem Zc2 (w : Fin 4 → ℝ) (hz : linMap (mkB fc2) (o_le Pt.c) w = 0) :
    w 0 + w 3 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  have h0 : (∑ i : Fin 4, if fc2 i = 0 then w i else 0) = 0 :=
    (eval_c fc2 w 0).symm.trans (congrFun hz (0 : Fin 3))
  have h1 : (∑ i : Fin 4, if fc2 i = 1 then w i else 0) = 0 :=
    (eval_c fc2 w 1).symm.trans (congrFun hz (1 : Fin 3))
  have h2 : (∑ i : Fin 4, if fc2 i = 2 then w i else 0) = 0 :=
    (eval_c fc2 w 2).symm.trans (congrFun hz (2 : Fin 3))
  simp [Fin.sum_univ_four, fc2] at h0 h1 h2
  exact ⟨by grind, by grind, by grind⟩

theorem Za' (g : Fin 4 → Fin 3) (w : Fin 4 → ℝ) (h01 : w 0 + w 1 = 0) (h2 : w 2 = 0) (h3 : w 3 = 0) :
    linMap (mkB g) (o_le Pt.a) w = 0 := by
  funext j
  refine (eval_a g w j).trans ?_
  revert j
  show ∀ j : Fin 3, (∑ i : Fin 4, if fa i = j then w i else 0) = 0
  apply fin3_cases <;> simp [Fin.sum_univ_four, fa] <;> grind

theorem Zb' (g : Fin 4 → Fin 3) (w : Fin 4 → ℝ) (h02 : w 0 + w 2 = 0) (h1 : w 1 = 0) (h3 : w 3 = 0) :
    linMap (mkB g) (o_le Pt.b) w = 0 := by
  funext j
  refine (eval_b g w j).trans ?_
  revert j
  show ∀ j : Fin 3, (∑ i : Fin 4, if fb i = j then w i else 0) = 0
  apply fin3_cases <;> simp [Fin.sum_univ_four, fb] <;> grind

theorem Zc1' (w : Fin 4 → ℝ) (h0 : w 0 = 0) (h12 : w 1 + w 2 = 0) (h3 : w 3 = 0) :
    linMap (mkB fc1) (o_le Pt.c) w = 0 := by
  funext j
  refine (eval_c fc1 w j).trans ?_
  revert j
  show ∀ j : Fin 3, (∑ i : Fin 4, if fc1 i = j then w i else 0) = 0
  apply fin3_cases <;> simp [Fin.sum_univ_four, fc1] <;> grind

theorem Zc2' (w : Fin 4 → ℝ) (h03 : w 0 + w 3 = 0) (h1 : w 1 = 0) (h2 : w 2 = 0) :
    linMap (mkB fc2) (o_le Pt.c) w = 0 := by
  funext j
  refine (eval_c fc2 w j).trans ?_
  revert j
  show ∀ j : Fin 3, (∑ i : Fin 4, if fc2 i = j then w i else 0) = 0
  apply fin3_cases <;> simp [Fin.sum_univ_four, fc2] <;> grind

/-! ## Comparison maps -/

def sw (i : Fin 4) : Fin 4 := if i.1 = 0 then 1 else if i.1 = 1 then 0 else if i.1 = 2 then 3 else 2

def πs : ∀ x : Pt, Fin (cd x) → Fin (cd x)
  | .o => sw
  | _ => id

def permP (g g' : Fin 4 → Fin 3) (S₁ : Finset Pt) (π : ∀ x : Pt, Fin (cd x) → Fin (cd x)) :
    Dom (mkB g) S₁ →ₗ[ℝ] Dom (mkB g') S₁ where
  toFun v x i := v x (π x.1 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem key (g g' : Fin 4 → Fin 3) (hg : (g = fc1 ∧ g' = fc2) ∨ (g = fc2 ∧ g' = fc1))
    (S₁ S₂ : Finset Pt) (h : S₁ = S₂ ∨ Disjoint S₁ S₂) :
    ∃ Q : Dom (mkB g) S₁ →ₗ[ℝ] Dom (mkB g') S₁, ∀ v,
      (∀ y j, sliceOp (mkB g') S₁ S₂ (Q v) y j = 0) → ∀ y j, sliceOp (mkB g) S₁ S₂ v y j = 0 := by
  rcases h with rfl | hd
  · refine ⟨permP g g' S₁ (fun _ => id), fun v hv => ?_⟩
    have h0 : permP g g' S₁ (fun _ => id) v = 0 := diag_inj _ _ _ hv
    have h1 : v = 0 := by
      funext x i
      exact congrFun (congrFun h0 x) i
    subst h1
    intro y j
    exact sliceOp_zero _ _ _ y j
  by_cases ho : Pt.o ∈ S₁
  swap
  · exact ⟨permP g g' S₁ (fun _ => id), fun v _ y j => zero_of_not_o _ _ _ hd ho v y j⟩
  have ho2 : Pt.o ∉ S₂ := Finset.disjoint_left.mp hd ho
  have red : ∀ (B : PersistenceSet Pt) (u : Dom B S₁),
      (∀ y j, sliceOp B S₁ S₂ u y j = 0) ↔
        ∀ t (ht : t ∈ S₂), linMap B (o_le t) (u ⟨Pt.o, ho⟩) = 0 := by
    intro B u
    constructor
    · intro hu t ht
      funext j
      exact (slice_single B S₁ S₂ hd ho u ⟨t, ht⟩ j).symm.trans (hu ⟨t, ht⟩ j)
    · intro hu y j
      rw [slice_single B S₁ S₂ hd ho u y j, hu y.1 y.2]
      rfl
  by_cases hc : Pt.c ∈ S₂
  · by_cases hab : Pt.a ∈ S₂ ∨ Pt.b ∈ S₂
    · refine ⟨permP g g' S₁ (fun _ => id), fun v hv => ?_⟩
      have hv' := (red _ _).mp hv
      apply (red _ _).mpr
      obtain ⟨w, hw⟩ : ∃ w : Fin 4 → ℝ, w = v ⟨Pt.o, ho⟩ := ⟨_, rfl⟩
      have hzc : linMap (mkB g') (o_le Pt.c) w = 0 := by rw [hw]; exact hv' Pt.c hc
      have hall : ∀ i, w i = 0 := by
        rcases hab with ha | hb
        · have hza : linMap (mkB g') (o_le Pt.a) w = 0 := by rw [hw]; exact hv' Pt.a ha
          have A := Za g' w hza
          rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have C := Zc2 w hzc
            apply fin4_cases <;> grind
          · have C := Zc1 w hzc
            apply fin4_cases <;> grind
        · have hzb : linMap (mkB g') (o_le Pt.b) w = 0 := by rw [hw]; exact hv' Pt.b hb
          have A := Zb g' w hzb
          rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have C := Zc2 w hzc
            apply fin4_cases <;> grind
          · have C := Zc1 w hzc
            apply fin4_cases <;> grind
      have hv0 : v ⟨Pt.o, ho⟩ = 0 := by
        rw [← hw]
        funext i
        exact hall i
      intro t _
      rw [hv0, linMap_zero]
    · refine ⟨permP g g' S₁ πs, fun v hv => ?_⟩
      have hv' := (red _ _).mp hv
      apply (red _ _).mpr
      obtain ⟨w, hw⟩ : ∃ w : Fin 4 → ℝ, w = v ⟨Pt.o, ho⟩ := ⟨_, rfl⟩
      have hzc : linMap (mkB g') (o_le Pt.c) (fun i => w (sw i)) = 0 := by
        rw [hw]; exact hv' Pt.c hc
      have s0 : sw 0 = 1 := by decide
      have s1 : sw 1 = 0 := by decide
      have s2 : sw 2 = 3 := by decide
      have s3 : sw 3 = 2 := by decide
      intro t ht
      cases t with
      | o => exact absurd ht ho2
      | a => exact absurd ht (fun h => hab (Or.inl h))
      | b => exact absurd ht (fun h => hab (Or.inr h))
      | c =>
        rw [← hw]
        rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have C := Zc2 _ hzc
          simp only [s0, s1, s2, s3] at C
          exact Zc1' w C.2.1 (by grind) C.2.2
        · have C := Zc1 _ hzc
          simp only [s0, s1, s2, s3] at C
          exact Zc2' w (by grind) C.1 C.2.2
  · refine ⟨permP g g' S₁ (fun _ => id), fun v hv => ?_⟩
    have hv' := (red _ _).mp hv
    apply (red _ _).mpr
    intro t ht
    cases t with
    | o => exact absurd ht ho2
    | a => exact hv' Pt.a ht
    | b => exact hv' Pt.b ht
    | c => exact absurd ht hc

theorem mr_eq (S₁ S₂ : Finset Pt) (h : S₁ = S₂ ∨ Disjoint S₁ S₂) :
    multirank (mkB fc1) S₁ S₂ = multirank (mkB fc2) S₁ S₂ := by
  rw [mr_def, mr_def]
  congr 1
  ext k
  constructor
  · obtain ⟨Q, hQ⟩ := key fc1 fc2 (Or.inl ⟨rfl, rfl⟩) S₁ S₂ h
    exact transfer _ _ S₁ S₂ Q hQ k
  · obtain ⟨Q, hQ⟩ := key fc2 fc1 (Or.inr ⟨rfl, rfl⟩) S₁ S₂ h
    exact transfer _ _ S₁ S₂ Q hQ k

/-! ## The linearisations are not isomorphic -/

def v1 (i : Fin 4) : ℝ := if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
def v2 (i : Fin 4) : ℝ := if i.1 = 0 then 1 else if i.1 = 2 then -1 else 0
def v3 (i : Fin 4) : ℝ := if i.1 = 1 then 1 else if i.1 = 2 then -1 else 0

theorem not_iso : ¬ LinearizationsIsomorphic (mkB fc1) (mkB fc2) := by
  rintro ⟨φ, hφ⟩
  have k1 : linMap (mkB fc1) (o_le Pt.a) v1 = 0 := Za' fc1 v1 (by simp [v1]) (by simp [v1]) (by simp [v1])
  have k2 : linMap (mkB fc1) (o_le Pt.b) v2 = 0 := Zb' fc1 v2 (by simp [v2]) (by simp [v2]) (by simp [v2])
  have k3 : linMap (mkB fc1) (o_le Pt.c) v3 = 0 := Zc1' v3 (by simp [v3]) (by simp [v3]) (by simp [v3])
  have e1 := hφ (o_le Pt.a) v1
  have e2 := hφ (o_le Pt.b) v2
  have e3 := hφ (o_le Pt.c) v3
  rw [k1, map_zero] at e1
  rw [k2, map_zero] at e2
  rw [k3, map_zero] at e3
  obtain ⟨W1, hW1⟩ : ∃ W : Fin 4 → ℝ, W = φ Pt.o v1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W : Fin 4 → ℝ, W = φ Pt.o v2 := ⟨_, rfl⟩
  obtain ⟨W3, hW3⟩ : ∃ W : Fin 4 → ℝ, W = φ Pt.o v3 := ⟨_, rfl⟩
  have A := Za fc2 W1 (by rw [hW1]; exact e1.symm)
  have Bb := Zb fc2 W2 (by rw [hW2]; exact e2.symm)
  have C := Zc2 W3 (by rw [hW3]; exact e3.symm)
  have hv : v3 = v2 - v1 := by
    funext i
    revert i
    apply fin4_cases <;> simp [v1, v2, v3]
  have hsub : φ Pt.o v3 = φ Pt.o v2 - φ Pt.o v1 :=
    (congrArg (φ Pt.o) hv).trans ((φ Pt.o).map_sub v2 v1)
  have hW : W3 = W2 - W1 := by
    rw [hW1, hW2, hW3]
    exact hsub
  have c3 := congrFun hW 3
  rw [Pi.sub_apply] at c3
  have hall : ∀ i, W3 i = 0 := by
    apply fin4_cases <;> grind
  have h0 : φ Pt.o v3 = 0 := by
    rw [← hW3]
    funext i
    exact hall i
  have h1 := (LinearEquiv.map_eq_zero_iff (φ Pt.o)).mp h0
  have h2 : v3 1 = 0 := congrFun h1 (1 : Fin 4)
  simp [v3] at h2

end ThomasMultirankCE

theorem BR.solution : ¬ Boundless.Problems.Curated.ThomasMultirankConjecture.Goal := by
  intro hG
  exact ThomasMultirankCE.not_iso
    (hG ThomasMultirankCE.Pt _ _ (fun S₁ S₂ h => ThomasMultirankCE.mr_eq S₁ S₂ h))
