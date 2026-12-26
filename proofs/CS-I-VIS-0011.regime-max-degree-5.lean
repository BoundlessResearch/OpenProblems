/-
Proof of `Boundless.Problems.Curated.OrthogonalThreeDTwoBends.DegreeAtMostFive` (CS-I-VIS-0011,
regime `max-degree-5`): every simple graph of maximum degree at most five has a three-dimensional
orthogonal point-drawing with at most two bends per edge.

The theorem is due to D. R. Wood, "Optimal three-dimensional orthogonal graph drawing in the
general position model", Theoret. Comput. Sci. 299 (2003), 151-178. The file works in the general
position model of that paper (no two vertices share a coordinate) and follows the plan of its
DIAGONAL LAYOUT & MOVEMENT algorithm: a balanced vertex ordering obtained from a potential
function, the movement of each vertex with four or five successors or predecessors past some of
them in one of the three orderings, a port assignment, and the removal of crossings by exchanging
ports. The steps themselves are proved in other ways than in the paper.

* Component 1: a general position layout with a port assignment satisfying (C0), (C1) and (C2)
  gives a drawing with the two-bend routes of the paper.
* Component 2 removes crossings (Lemma 1 of the paper) by choosing, among the port assignments
  with (C0) and (C1), one whose first segments have the largest total length.
* Component 3 takes a vertex ordering that minimises a potential among all orderings. The paper
  applies its rules M1 to M4 to an ordering until none of them applies.
* Components 4 and 5 place the moved vertices. `zero_flip_reachability` plays the role of
  Lemma 8 of the paper: the movements of two opposite vertices do not cross.
* Component 6 assigns the ports with Hall's marriage theorem. The paper colours an auxiliary
  graph with three colours (its Lemma 9, by Brooks' theorem).

The open case `Goal` (maximum degree six; Problem 46 of The Open Problems Project, which probably
goes back to P. Eades, A. Symvonis and S. Whitesides, "Three-dimensional orthogonal graph drawing
algorithms", Discrete Appl. Math. 103 (2000), 55-87) and the regime `DegreeSixPresent` are not
proved here.
-/
import Boundless.Problems.Curated.OrthogonalThreeDTwoBends
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Ortho3D

open Boundless.Problems.Curated.OrthogonalThreeDTwoBends

/-! ## Component 1: General-Position 2-Bend Sufficiency -/

def InGenPos {n : ℕ} (p : Fin n → Pt) : Prop :=
  ∀ j : Fin 3, Function.Injective (fun v => p v j)

def OppSide (a b c : ℝ) : Prop :=
  (b < a ∧ a < c) ∨ (c < a ∧ a < b)

def StrictlyBetween (x a b : ℝ) : Prop :=
  (a < x ∧ x < b) ∨ (b < x ∧ x < a)

def ValidC0 {n : ℕ} (G : SimpleGraph (Fin n)) (α : Fin n → Fin n → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → α u v ≠ α v u

def ValidC1 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt)
    (α : Fin n → Fin n → Fin 3) : Prop :=
  ∀ u v t, G.Adj u v → G.Adj u t → v ≠ t → α u v = α u t →
    OppSide (p u (α u v)) (p v (α u v)) (p t (α u v))

def ValidC2 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt)
    (α : Fin n → Fin n → Fin 3) : Prop :=
  ∀ u v t, G.Adj u v → G.Adj u t → v ≠ t → α v u = α t u → α u v ≠ α u t →
    ¬ (StrictlyBetween (p v (α u v)) (p u (α u v)) (p t (α u v)) ∧
       StrictlyBetween (p t (α u t)) (p u (α u t)) (p v (α u t)))

def routeOf {n : ℕ} (p : Fin n → Pt) (α : Fin n → Fin n → Fin 3)
    (u v : Fin n) : Fin 4 → Pt
  | 0 => p u
  | 1 => Function.update (p u) (α u v) (p v (α u v))
  | 2 => Function.update (p v) (α v u) (p u (α v u))
  | 3 => p v

private lemma thirdAxis_exists (a c : Fin 3) (h : a ≠ c) :
    ∃ b : Fin 3, b ≠ a ∧ b ≠ c ∧ ∀ k : Fin 3, k = a ∨ k = b ∨ k = c := by
  fin_cases a <;> fin_cases c
  · exact absurd rfl h
  · exact ⟨2, by decide, by decide, fun k => by fin_cases k <;> simp⟩
  · exact ⟨1, by decide, by decide, fun k => by fin_cases k <;> simp⟩
  · exact ⟨2, by decide, by decide, fun k => by fin_cases k <;> simp⟩
  · exact absurd rfl h
  · exact ⟨0, by decide, by decide, fun k => by fin_cases k <;> simp⟩
  · exact ⟨1, by decide, by decide, fun k => by fin_cases k <;> simp⟩
  · exact ⟨0, by decide, by decide, fun k => by fin_cases k <;> simp⟩
  · exact absurd rfl h

private lemma fin3_inter_compl {a a' : Fin 3} (h : a ≠ a') :
    ∃ k : Fin 3, k ≠ a ∧ k ≠ a' := by
  obtain ⟨k, h1, h2, _⟩ := thirdAxis_exists a a' h
  exact ⟨k, h1, h2⟩

private lemma mem_segment_axis {x y z : Pt} {j : Fin 3}
    (hpar : ∀ k, k ≠ j → x k = y k) (hz : z ∈ segment ℝ x y) :
    (∀ k, k ≠ j → z k = x k) ∧ min (x j) (y j) ≤ z j ∧ z j ≤ max (x j) (y j) := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hpar k hk, ← add_mul, hst, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (x j) (y j)) hs
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (x j) (y j)) ht
    have h3 : (s + t) * min (x j) (y j) = min (x j) (y j) := by rw [hst, one_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (x j) (y j)) hs
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (x j) (y j)) ht
    have h3 : (s + t) * max (x j) (y j) = max (x j) (y j) := by rw [hst, one_mul]
    linarith

private lemma routeOf_axis_0 {n : ℕ} (p : Fin n → Pt) (α : Fin n → Fin n → Fin 3)
    (u v : Fin n) :
    ∀ k, k ≠ α u v → routeOf p α u v 0 k = routeOf p α u v 1 k := by
  intro k hk
  simp [routeOf, Function.update, hk]

private lemma routeOf_axis_2 {n : ℕ} (p : Fin n → Pt) (α : Fin n → Fin n → Fin 3)
    (u v : Fin n) :
    ∀ k, k ≠ α v u → routeOf p α u v 2 k = routeOf p α u v 3 k := by
  intro k hk
  simp [routeOf, Function.update, hk]

private lemma routeOf_axis_1 {n : ℕ} (p : Fin n → Pt) (α : Fin n → Fin n → Fin 3)
    {u v : Fin n} (hne : α u v ≠ α v u) {b : Fin 3} (hba : b ≠ α u v) (hbc : b ≠ α v u) :
    ∀ k, k ≠ b → routeOf p α u v 1 k = routeOf p α u v 2 k := by
  intro k hk
  obtain ⟨b', hb'a, hb'c, hcov⟩ := thirdAxis_exists (α u v) (α v u) hne
  have hbb' : b = b' := by
    rcases hcov b with rfl | rfl | rfl
    · exact absurd rfl hba
    · rfl
    · exact absurd rfl hbc
  rcases hcov k with rfl | rfl | rfl
  · simp [routeOf, Function.update, hne]
  · exact absurd hbb'.symm hk
  · simp [routeOf, Function.update, hne.symm]

private lemma seg1_props {n : ℕ} (p : Fin n → Pt) (α : Fin n → Fin n → Fin 3)
    (u v : Fin n) {z : Pt} (hz : z ∈ segment ℝ (routeOf p α u v 0) (routeOf p α u v 1)) :
    (∀ k, k ≠ α u v → z k = p u k) ∧
    min (p u (α u v)) (p v (α u v)) ≤ z (α u v) ∧
    z (α u v) ≤ max (p u (α u v)) (p v (α u v)) := by
  have h := mem_segment_axis (routeOf_axis_0 p α u v) hz
  simpa [routeOf] using h

private lemma seg3_eq_seg1_swap {n : ℕ} (p : Fin n → Pt) (α : Fin n → Fin n → Fin 3)
    (u v : Fin n) :
    segment ℝ (routeOf p α u v 2) (routeOf p α u v 3) =
    segment ℝ (routeOf p α v u 0) (routeOf p α v u 1) := by
  rw [segment_symm]
  rfl

private lemma seg2_eq_seg2_swap {n : ℕ} (p : Fin n → Pt) (α : Fin n → Fin n → Fin 3)
    {u v : Fin n} :
    segment ℝ (routeOf p α u v 1) (routeOf p α u v 2) =
    segment ℝ (routeOf p α v u 1) (routeOf p α v u 2) := by
  rw [segment_symm]
  rfl

private lemma seg2_props {n : ℕ} (p : Fin n → Pt) (α : Fin n → Fin n → Fin 3)
    {u v : Fin n} (hne : α u v ≠ α v u) {b : Fin 3} (hba : b ≠ α u v) (hbc : b ≠ α v u)
    {z : Pt} (hz : z ∈ segment ℝ (routeOf p α u v 1) (routeOf p α u v 2)) :
    z (α u v) = p v (α u v) ∧ z (α v u) = p u (α v u) ∧
    min (p u b) (p v b) ≤ z b ∧ z b ≤ max (p u b) (p v b) := by
  have h := mem_segment_axis (routeOf_axis_1 p α hne hba hbc) hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.1 (α u v) hba.symm
    simpa [routeOf] using this
  · have := h.1 (α v u) hbc.symm
    simpa [routeOf, Function.update, hne.symm] using this
  · have h1 : routeOf p α u v 1 b = p u b := by simp [routeOf, Function.update, hba]
    have h2 : routeOf p α u v 2 b = p v b := by simp [routeOf, Function.update, hbc]
    rw [h1, h2] at h
    exact h.2.1
  · have h1 : routeOf p α u v 1 b = p u b := by simp [routeOf, Function.update, hba]
    have h2 : routeOf p α u v 2 b = p v b := by simp [routeOf, Function.update, hbc]
    rw [h1, h2] at h
    exact h.2.2

private lemma inter_seg1_seg1 {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt}
    {α : Fin n → Fin n → Fin 3} (hgp : InGenPos p) (hc1 : ValidC1 G p α)
    {u v u' v' : Fin n} (huv : G.Adj u v) (hu'v' : G.Adj u' v')
    (hne_e : ¬ ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')))
    {z : Pt}
    (hz1 : z ∈ segment ℝ (routeOf p α u v 0) (routeOf p α u v 1))
    (hz2 : z ∈ segment ℝ (routeOf p α u' v' 0) (routeOf p α u' v' 1)) :
    u = u' ∧ z = p u := by
  have h1 := seg1_props p α u v hz1
  have h2 := seg1_props p α u' v' hz2
  by_cases ha : α u v = α u' v'
  · have hne1 : α u v ≠ α u v + 1 := by
      generalize α u v = a; fin_cases a <;> decide
    obtain ⟨k, hka, _⟩ := thirdAxis_exists (α u v) (α u v + 1) hne1
    have hka' : k ≠ α u' v' := ha ▸ hka
    have hu : u = u' := hgp k ((h1.1 k hka).symm.trans (h2.1 k hka'))
    subst hu
    have hvv' : v ≠ v' := fun h => hne_e (Or.inl ⟨rfl, h⟩)
    have hopp := hc1 u v v' huv hu'v' hvv' ha
    have hza : z (α u v) = p u (α u v) := by
      have h1lo := h1.2.1; have h1hi := h1.2.2
      have h2lo := h2.2.1; have h2hi := h2.2.2
      rw [← ha] at h2lo h2hi
      rcases hopp with ⟨hva, hv'a⟩ | ⟨hv'a, hva⟩
      · rw [max_eq_left hva.le] at h1hi
        rw [min_eq_left hv'a.le] at h2lo
        linarith
      · rw [min_eq_left hva.le] at h1lo
        rw [max_eq_left hv'a.le] at h2hi
        linarith
    refine ⟨rfl, funext fun j => ?_⟩
    by_cases hj : j = α u v
    · exact hj ▸ hza
    · exact h1.1 j hj
  · obtain ⟨k, hka, hka'⟩ := fin3_inter_compl ha
    have hu : u = u' := hgp k ((h1.1 k hka).symm.trans (h2.1 k hka'))
    subst hu
    refine ⟨rfl, funext fun j => ?_⟩
    by_cases hj : j = α u v
    · rw [hj]; exact h2.1 (α u v) ha
    · exact h1.1 j hj

private lemma inter_seg1_seg2_false {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt}
    {α : Fin n → Fin n → Fin 3} (hgp : InGenPos p) (hc0 : ValidC0 G α) (hc1 : ValidC1 G p α)
    {u v u' v' : Fin n} (huv : G.Adj u v) (hu'v' : G.Adj u' v')
    (hne_e : ¬ ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')))
    {z : Pt}
    (hz1 : z ∈ segment ℝ (routeOf p α u v 0) (routeOf p α u v 1))
    (hz2 : z ∈ segment ℝ (routeOf p α u' v' 1) (routeOf p α u' v' 2)) :
    False := by
  have h1 := seg1_props p α u v hz1
  have hne' := hc0 u' v' hu'v'
  obtain ⟨b', hb'a, hb'c, hcov'⟩ := thirdAxis_exists (α u' v') (α v' u') hne'
  have h2 := seg2_props p α hne' hb'a hb'c hz2
  rcases hcov' (α u v) with ha | hb | hc
  · have hc'ne : α v' u' ≠ α u v := ha ▸ hne'.symm
    have hu : u = u' := hgp (α v' u') ((h1.1 (α v' u') hc'ne).symm.trans h2.2.1)
    subst hu
    have hvv' : v ≠ v' := fun h => hne_e (Or.inl ⟨rfl, h⟩)
    have hopp := hc1 u v v' huv hu'v' hvv' ha
    have hza : z (α u v) = p v' (α u v) := ha ▸ h2.1
    have hlo := h1.2.1; have hhi := h1.2.2
    rw [hza] at hlo hhi
    rcases hopp with ⟨hva, hv'a⟩ | ⟨hv'a, hva⟩
    · rw [max_eq_left hva.le] at hhi; linarith
    · rw [min_eq_left hva.le] at hlo; linarith
  · have ha'ne : α u' v' ≠ α u v := hb ▸ hb'a.symm
    have hc'ne : α v' u' ≠ α u v := hb ▸ hb'c.symm
    have h1eq : u = v' := hgp (α u' v') ((h1.1 (α u' v') ha'ne).symm.trans h2.1)
    have h2eq : u = u' := hgp (α v' u') ((h1.1 (α v' u') hc'ne).symm.trans h2.2.1)
    exact hu'v'.ne (h2eq.symm.trans h1eq)
  · have ha'ne : α u' v' ≠ α u v := hc ▸ hne'
    have hu : u = v' := hgp (α u' v') ((h1.1 (α u' v') ha'ne).symm.trans h2.1)
    subst hu
    have hvu' : v ≠ u' := fun h => hne_e (Or.inr ⟨rfl, h⟩)
    have hopp := hc1 u v u' huv hu'v'.symm hvu' hc
    have hza : z (α u v) = p u' (α u v) := hc ▸ h2.2.1
    have hlo := h1.2.1; have hhi := h1.2.2
    rw [hza] at hlo hhi
    rcases hopp with ⟨hva, hu'a⟩ | ⟨hu'a, hva⟩
    · rw [max_eq_left hva.le] at hhi; linarith
    · rw [min_eq_left hva.le] at hlo; linarith

private lemma inter_seg2_seg2_core {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt}
    {α : Fin n → Fin n → Fin 3} (hgp : InGenPos p) (hc0 : ValidC0 G α) (hc2 : ValidC2 G p α)
    {u v u' v' : Fin n} (huv : G.Adj u v) (hu'v' : G.Adj u' v')
    (hne_e : ¬ ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')))
    (hceq : α v u = α v' u') (hane : α u v ≠ α u' v')
    {z : Pt}
    (hz1 : z ∈ segment ℝ (routeOf p α u v 1) (routeOf p α u v 2))
    (hz2 : z ∈ segment ℝ (routeOf p α u' v' 1) (routeOf p α u' v' 2)) :
    False := by
  have hne := hc0 u v huv
  have hne' := hc0 u' v' hu'v'
  have h2 := seg2_props p α hne hane.symm (hceq ▸ hne') hz1
  have h2' := seg2_props p α hne' hane (hceq.symm ▸ hne) hz2
  have hu : u = u' := hgp (α v u) (h2.2.1.symm.trans (hceq ▸ h2'.2.1))
  subst hu
  have hvv' : v ≠ v' := fun h => hne_e (Or.inl ⟨rfl, h⟩)
  have hne_vu : v ≠ u := huv.ne.symm
  have hne_v'u : v' ≠ u := hu'v'.ne.symm
  have hbet1 : StrictlyBetween (p v (α u v)) (p u (α u v)) (p v' (α u v)) := by
    have hlo := h2'.2.2.1; have hhi := h2'.2.2.2
    rw [h2.1] at hlo hhi
    have h1 : p v (α u v) ≠ p u (α u v) := fun h => hne_vu (hgp _ h)
    have h2n : p v (α u v) ≠ p v' (α u v) := fun h => hvv' (hgp _ h)
    have hne_uv' : p u (α u v) ≠ p v' (α u v) := fun h => hne_v'u (hgp (α u v) h.symm)
    rcases lt_or_gt_of_ne hne_uv' with hlt | hgt
    · rw [min_eq_left hlt.le] at hlo; rw [max_eq_right hlt.le] at hhi
      exact Or.inl ⟨lt_of_le_of_ne hlo h1.symm, lt_of_le_of_ne hhi h2n⟩
    · rw [min_eq_right hgt.le] at hlo; rw [max_eq_left hgt.le] at hhi
      exact Or.inr ⟨lt_of_le_of_ne hlo h2n.symm, lt_of_le_of_ne hhi h1⟩
  have hbet2 : StrictlyBetween (p v' (α u v')) (p u (α u v')) (p v (α u v')) := by
    have hlo := h2.2.2.1; have hhi := h2.2.2.2
    rw [h2'.1] at hlo hhi
    have h1 : p v' (α u v') ≠ p u (α u v') := fun h => hne_v'u (hgp _ h)
    have h2n : p v' (α u v') ≠ p v (α u v') := fun h => hvv'.symm (hgp _ h)
    have hne_uv : p u (α u v') ≠ p v (α u v') := fun h => hne_vu (hgp (α u v') h.symm)
    rcases lt_or_gt_of_ne hne_uv with hlt | hgt
    · rw [min_eq_left hlt.le] at hlo; rw [max_eq_right hlt.le] at hhi
      exact Or.inl ⟨lt_of_le_of_ne hlo h1.symm, lt_of_le_of_ne hhi h2n⟩
    · rw [min_eq_right hgt.le] at hlo; rw [max_eq_left hgt.le] at hhi
      exact Or.inr ⟨lt_of_le_of_ne hlo h2n.symm, lt_of_le_of_ne hhi h1⟩
  exact hc2 u v v' huv hu'v' hvv' hceq hane ⟨hbet1, hbet2⟩

private lemma inter_seg2_seg2_false {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt}
    {α : Fin n → Fin n → Fin 3} (hgp : InGenPos p) (hc0 : ValidC0 G α) (hc2 : ValidC2 G p α)
    {u v u' v' : Fin n} (huv : G.Adj u v) (hu'v' : G.Adj u' v')
    (hne_e : ¬ ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')))
    {z : Pt}
    (hz1 : z ∈ segment ℝ (routeOf p α u v 1) (routeOf p α u v 2))
    (hz2 : z ∈ segment ℝ (routeOf p α u' v' 1) (routeOf p α u' v' 2)) :
    False := by
  have hne := hc0 u v huv
  have hne' := hc0 u' v' hu'v'
  obtain ⟨b, hba, hbc, _⟩ := thirdAxis_exists (α u v) (α v u) hne
  obtain ⟨b', hb'a, hb'c, _⟩ := thirdAxis_exists (α u' v') (α v' u') hne'
  have h1 := seg2_props p α hne hba hbc hz1
  have h2 := seg2_props p α hne' hb'a hb'c hz2
  by_cases hbb : b = b'
  · subst hbb
    have hcases : (α u v = α u' v' ∧ α v u = α v' u') ∨
                  (α u v = α v' u' ∧ α v u = α u' v') := by
      have h1v := (α u v).isLt; have h2v := (α v u).isLt
      have h3v := (α u' v').isLt; have h4v := (α v' u').isLt
      have hbv := b.isLt
      have e1 : (α u v).val ≠ (α v u).val := fun h => hne (Fin.ext h)
      have e2 : (α u' v').val ≠ (α v' u').val := fun h => hne' (Fin.ext h)
      have e3 : b.val ≠ (α u v).val := fun h => hba (Fin.ext h)
      have e4 : b.val ≠ (α v u).val := fun h => hbc (Fin.ext h)
      have e5 : b.val ≠ (α u' v').val := fun h => hb'a (Fin.ext h)
      have e6 : b.val ≠ (α v' u').val := fun h => hb'c (Fin.ext h)
      have : ((α u v).val = (α u' v').val ∧ (α v u).val = (α v' u').val) ∨
             ((α u v).val = (α v' u').val ∧ (α v u).val = (α u' v').val) := by omega
      rcases this with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨Fin.ext h1', Fin.ext h2'⟩
      · exact Or.inr ⟨Fin.ext h1', Fin.ext h2'⟩
    rcases hcases with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · have hv : v = v' := hgp (α u v) (h1.1.symm.trans (ha ▸ h2.1))
      have hu : u = u' := hgp (α v u) (h1.2.1.symm.trans (hc ▸ h2.2.1))
      exact hne_e (Or.inl ⟨hu, hv⟩)
    · have hv : v = u' := hgp (α u v) (h1.1.symm.trans (ha ▸ h2.2.1))
      have hu : u = v' := hgp (α v u) (h1.2.1.symm.trans (hc ▸ h2.1))
      exact hne_e (Or.inr ⟨hu, hv⟩)
  · have hcases : (α v u = α v' u' ∧ α u v ≠ α u' v') ∨
                  (α u v = α u' v' ∧ α v u ≠ α v' u') ∨
                  (α u v = α v' u' ∧ α v u ≠ α u' v') ∨
                  (α v u = α u' v' ∧ α u v ≠ α v' u') := by
      have h1v := (α u v).isLt; have h2v := (α v u).isLt
      have h3v := (α u' v').isLt; have h4v := (α v' u').isLt
      have hbv := b.isLt; have hb'v := b'.isLt
      have e0 : b.val ≠ b'.val := fun h => hbb (Fin.ext h)
      have e1 : (α u v).val ≠ (α v u).val := fun h => hne (Fin.ext h)
      have e2 : (α u' v').val ≠ (α v' u').val := fun h => hne' (Fin.ext h)
      have e3 : b.val ≠ (α u v).val := fun h => hba (Fin.ext h)
      have e4 : b.val ≠ (α v u).val := fun h => hbc (Fin.ext h)
      have e5 : b'.val ≠ (α u' v').val := fun h => hb'a (Fin.ext h)
      have e6 : b'.val ≠ (α v' u').val := fun h => hb'c (Fin.ext h)
      have : ((α v u).val = (α v' u').val ∧ (α u v).val ≠ (α u' v').val) ∨
             ((α u v).val = (α u' v').val ∧ (α v u).val ≠ (α v' u').val) ∨
             ((α u v).val = (α v' u').val ∧ (α v u).val ≠ (α u' v').val) ∨
             ((α v u).val = (α u' v').val ∧ (α u v).val ≠ (α v' u').val) := by omega
      rcases this with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨Fin.ext h1', fun h => h2' (congrArg Fin.val h)⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h1', fun h => h2' (congrArg Fin.val h)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext h1', fun h => h2' (congrArg Fin.val h)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Fin.ext h1', fun h => h2' (congrArg Fin.val h)⟩))
    rcases hcases with ⟨hc, ha⟩ | ⟨ha, hc⟩ | ⟨h12, h21⟩ | ⟨h12, h21⟩
    · exact inter_seg2_seg2_core hgp hc0 hc2 huv hu'v' hne_e hc ha hz1 hz2
    · rw [seg2_eq_seg2_swap p α] at hz1
      rw [seg2_eq_seg2_swap p α] at hz2
      have hne_s : ¬ ((v = v' ∧ u = u') ∨ (v = u' ∧ u = v')) := by tauto
      exact inter_seg2_seg2_core hgp hc0 hc2 huv.symm hu'v'.symm hne_s ha hc hz1 hz2
    · rw [seg2_eq_seg2_swap p α] at hz1
      have hne_s : ¬ ((v = u' ∧ u = v') ∨ (v = v' ∧ u = u')) := by tauto
      exact inter_seg2_seg2_core hgp hc0 hc2 huv.symm hu'v' hne_s h12 h21 hz1 hz2
    · rw [seg2_eq_seg2_swap p α] at hz2
      have hne_s : ¬ ((u = v' ∧ v = u') ∨ (u = u' ∧ v = v')) := by tauto
      exact inter_seg2_seg2_core hgp hc0 hc2 huv hu'v'.symm hne_s h12 h21 hz1 hz2

theorem generalPosition_sufficient {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt}
    {α : Fin n → Fin n → Fin 3} (hgp : InGenPos p) (hc0 : ValidC0 G α)
    (hc1 : ValidC1 G p α) (hc2 : ValidC2 G p α) :
    IsTwoBendDrawing G p (routeOf p α) := by
  refine ⟨fun u v huv => hgp 0 (congrFun huv 0), ?_, ?_, ?_⟩
  · intro u v huv _
    refine ⟨rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact ⟨α u v, routeOf_axis_0 p α u v⟩
    · obtain ⟨b, hba, hbc, _⟩ := thirdAxis_exists (α u v) (α v u) (hc0 u v huv)
      exact ⟨b, routeOf_axis_1 p α (hc0 u v huv) hba hbc⟩
    · exact ⟨α v u, routeOf_axis_2 p α u v⟩
  · intro u v w huv _ hwu hwv hmem
    have hne := hc0 u v huv
    obtain ⟨b, hba, hbc, _⟩ := thirdAxis_exists (α u v) (α v u) hne
    rcases hmem with (h1 | h2) | h3
    · exact hwu (hgp b ((seg1_props p α u v h1).1 b hba))
    · exact hwv (hgp (α u v) (seg2_props p α hne hba hbc h2).1)
    · rw [seg3_eq_seg1_swap] at h3
      exact hwv (hgp b ((seg1_props p α v u h3).1 b hbc))
  · intro u v w x huv hlt1 hwx hlt2 hne_pair z ⟨hz1, hz2⟩
    have hne_e : ¬ ((u = w ∧ v = x) ∨ (u = x ∧ v = w)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne_pair rfl
      · exact lt_asymm hlt1 hlt2
    have hne_s1 : ¬ ((v = w ∧ u = x) ∨ (v = x ∧ u = w)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne_e (Or.inr ⟨rfl, rfl⟩)
      · exact hne_e (Or.inl ⟨rfl, rfl⟩)
    have hne_s2 : ¬ ((u = x ∧ v = w) ∨ (u = w ∧ v = x)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne_e (Or.inr ⟨rfl, rfl⟩)
      · exact hne_e (Or.inl ⟨rfl, rfl⟩)
    have hne_s3 : ¬ ((v = x ∧ u = w) ∨ (v = w ∧ u = x)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne_e (Or.inl ⟨rfl, rfl⟩)
      · exact hne_e (Or.inr ⟨rfl, rfl⟩)
    have hne_s4 : ¬ ((w = u ∧ x = v) ∨ (w = v ∧ x = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne_e (Or.inl ⟨rfl, rfl⟩)
      · exact hne_e (Or.inr ⟨rfl, rfl⟩)
    have hne_s5 : ¬ ((x = u ∧ w = v) ∨ (x = v ∧ w = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne_e (Or.inr ⟨rfl, rfl⟩)
      · exact hne_e (Or.inl ⟨rfl, rfl⟩)
    rcases hz1 with (h1a | h1b) | h1c <;> rcases hz2 with (h2a | h2b) | h2c
    · obtain ⟨rfl, rfl⟩ := inter_seg1_seg1 hgp hc1 huv hwx hne_e h1a h2a
      exact ⟨u, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact False.elim (inter_seg1_seg2_false hgp hc0 hc1 huv hwx hne_e h1a h2b)
    · rw [seg3_eq_seg1_swap] at h2c
      obtain ⟨rfl, rfl⟩ := inter_seg1_seg1 hgp hc1 huv hwx.symm hne_s2 h1a h2c
      exact ⟨u, Or.inl rfl, Or.inr rfl, rfl⟩
    · exact False.elim (inter_seg1_seg2_false hgp hc0 hc1 hwx huv hne_s4 h2a h1b)
    · exact False.elim (inter_seg2_seg2_false hgp hc0 hc2 huv hwx hne_e h1b h2b)
    · rw [seg3_eq_seg1_swap] at h2c
      exact False.elim (inter_seg1_seg2_false hgp hc0 hc1 hwx.symm huv hne_s5 h2c h1b)
    · rw [seg3_eq_seg1_swap] at h1c
      obtain ⟨rfl, rfl⟩ := inter_seg1_seg1 hgp hc1 huv.symm hwx hne_s1 h1c h2a
      exact ⟨v, Or.inr rfl, Or.inl rfl, rfl⟩
    · rw [seg3_eq_seg1_swap] at h1c
      exact False.elim (inter_seg1_seg2_false hgp hc0 hc1 huv.symm hwx hne_s1 h1c h2b)
    · rw [seg3_eq_seg1_swap] at h1c h2c
      obtain ⟨rfl, rfl⟩ := inter_seg1_seg1 hgp hc1 huv.symm hwx.symm hne_s3 h1c h2c
      exact ⟨v, Or.inr rfl, Or.inr rfl, rfl⟩

/-! ## Component 2: Port-Unwrapping (`(C2)`-Elimination Theorem) -/

open Classical in
noncomputable def phiLen {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt)
    (α : Fin n → Fin n → Fin 3) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then |p v (α u v) - p u (α u v)| else 0

private lemma strictlyBetween_same_side_and_lt {x a b : ℝ} (h : StrictlyBetween x a b) :
    ((a < x ∧ a < b) ∨ (x < a ∧ b < a)) ∧ |x - a| < |b - a| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨Or.inl ⟨h1, h1.trans h2⟩, ?_⟩
    rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr (h1.trans h2))]
    linarith
  · refine ⟨Or.inr ⟨h2, h1.trans h2⟩, ?_⟩
    rw [abs_of_neg (sub_neg.mpr h2), abs_of_neg (sub_neg.mpr (h1.trans h2))]
    linarith

private lemma oppSide_congr_sameSide {a b b' c : ℝ}
    (hs : (a < b ∧ a < b') ∨ (b < a ∧ b' < a)) (ho : OppSide a b c) : OppSide a b' c := by
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ho with ⟨o1, o2⟩ | ⟨o1, o2⟩
  · linarith
  · exact Or.inr ⟨o1, h2⟩
  · exact Or.inl ⟨h2, o2⟩
  · linarith

private lemma oppSide_symm {a b c : ℝ} (h : OppSide a b c) : OppSide a c b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

theorem eliminate_C2 {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt}
    (h0 : ∃ α, ValidC0 G α ∧ ValidC1 G p α) :
    ∃ α, ValidC0 G α ∧ ValidC1 G p α ∧ ValidC2 G p α := by
  classical
  let S : Finset (Fin n → Fin n → Fin 3) :=
    Finset.univ.filter (fun α => ValidC0 G α ∧ ValidC1 G p α)
  have hS : S.Nonempty := by
    obtain ⟨α0, hα0⟩ := h0
    exact ⟨α0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0⟩⟩
  obtain ⟨α, hαS, hmax⟩ := Finset.exists_max_image S (phiLen G p) hS
  obtain ⟨hc0, hc1⟩ := (Finset.mem_filter.mp hαS).2
  refine ⟨α, hc0, hc1, ?_⟩
  intro u v t huv hut hvt hγ hab ⟨hb1, hb2⟩
  let a := α u v
  let b := α u t
  let α' : Fin n → Fin n → Fin 3 :=
    fun x y => if x = u ∧ y = v then b else if x = u ∧ y = t then a else α x y
  have hα'_uv : α' u v = b := by simp [α']
  have hα'_ut : α' u t = a := by simp [α', hvt.symm]
  have hα'_ne : ∀ x y, ¬(x = u ∧ y = v) → ¬(x = u ∧ y = t) → α' x y = α x y := by
    intro x y h1 h2; simp [α', h1, h2]
  have hvu_ne : v ≠ u := huv.ne.symm
  have htu_ne : t ≠ u := hut.ne.symm
  have hα'_vu : α' v u = α v u := hα'_ne v u (fun h => hvu_ne h.1) (fun h => hvu_ne h.1)
  have hα'_tu : α' t u = α t u := hα'_ne t u (fun h => htu_ne h.1) (fun h => htu_ne h.1)
  have hc0' : ValidC0 G α' := by
    intro x y hxy
    by_cases hxu : x = u
    · rw [hxu] at hxy ⊢
      by_cases hyv : y = v
      · rw [hyv, hα'_uv, hα'_vu, hγ]; exact (hc0 t u hut.symm).symm
      · by_cases hyt : y = t
        · rw [hyt, hα'_ut, hα'_tu, ← hγ]; exact (hc0 v u huv.symm).symm
        · rw [hα'_ne u y (fun h => hyv h.2) (fun h => hyt h.2),
              hα'_ne y u (fun h => hxy.ne.symm h.1) (fun h => hxy.ne.symm h.1)]
          exact hc0 u y hxy
    · by_cases hyu : y = u
      · rw [hyu] at hxy ⊢
        by_cases hxv : x = v
        · rw [hxv, hα'_vu, hα'_uv, hγ]; exact hc0 t u hut.symm
        · by_cases hxt : x = t
          · rw [hxt, hα'_tu, hα'_ut, ← hγ]; exact hc0 v u huv.symm
          · rw [hα'_ne x u (fun h => hxu h.1) (fun h => hxu h.1),
                hα'_ne u x (fun h => hxv h.2) (fun h => hxt h.2)]
            exact hc0 x u hxy
      · rw [hα'_ne x y (fun h => hxu h.1) (fun h => hxu h.1),
            hα'_ne y x (fun h => hyu h.1) (fun h => hyu h.1)]
        exact hc0 x y hxy
  obtain ⟨hs1, hlt1⟩ := strictlyBetween_same_side_and_lt hb1
  obtain ⟨hs2, hlt2⟩ := strictlyBetween_same_side_and_lt hb2
  have hc1' : ValidC1 G p α' := by
    intro x y z hxy hxz hyz heq
    by_cases hxu : x = u
    · rw [hxu] at hxy hxz heq ⊢
      by_cases hy1 : y = v
      · rw [hy1] at hxy hyz heq ⊢
        have hzt : z ≠ t := by
          intro hzt; rw [hzt, hα'_uv, hα'_ut] at heq; exact hab heq.symm
        rw [hα'_uv] at heq ⊢
        rw [hα'_ne u z (fun h => hyz h.2.symm) (fun h => hzt h.2)] at heq
        exact oppSide_congr_sameSide hs2 (hc1 u t z hut hxz hzt.symm heq)
      · by_cases hy2 : y = t
        · rw [hy2] at hxy hyz heq ⊢
          have hzv : z ≠ v := by
            intro hzv; rw [hzv, hα'_ut, hα'_uv] at heq; exact hab heq
          rw [hα'_ut] at heq ⊢
          rw [hα'_ne u z (fun h => hzv h.2) (fun h => hyz h.2.symm)] at heq
          exact oppSide_congr_sameSide hs1 (hc1 u v z huv hxz hzv.symm heq)
        · by_cases hz1 : z = v
          · rw [hz1] at hxz hyz heq ⊢
            rw [hα'_ne u y (fun h => hy1 h.2) (fun h => hy2 h.2)] at heq ⊢
            rw [hα'_uv] at heq
            rw [heq]
            exact oppSide_symm (oppSide_congr_sameSide hs2
              (hc1 u t y hut hxy (fun h => hy2 h.symm) heq.symm))
          · by_cases hz2 : z = t
            · rw [hz2] at hxz hyz heq ⊢
              rw [hα'_ne u y (fun h => hy1 h.2) (fun h => hy2 h.2)] at heq ⊢
              rw [hα'_ut] at heq
              rw [heq]
              exact oppSide_symm (oppSide_congr_sameSide hs1
                (hc1 u v y huv hxy (fun h => hy1 h.symm) heq.symm))
            · rw [hα'_ne u y (fun h => hy1 h.2) (fun h => hy2 h.2)] at heq ⊢
              rw [hα'_ne u z (fun h => hz1 h.2) (fun h => hz2 h.2)] at heq
              exact hc1 u y z hxy hxz hyz heq
    · rw [hα'_ne x y (fun h => hxu h.1) (fun h => hxu h.1)] at heq ⊢
      rw [hα'_ne x z (fun h => hxu h.1) (fun h => hxu h.1)] at heq
      exact hc1 x y z hxy hxz hyz heq
  have hα'S : α' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0', hc1'⟩
  have hle := hmax α' hα'S
  have hdiff : phiLen G p α' - phiLen G p α =
      (|p v b - p u b| - |p t b - p u b|) + (|p t a - p u a| - |p v a - p u a|) := by
    simp only [phiLen, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_add v t hvt]
      · simp only [huv, hut, ↓reduceIte, hα'_uv, hα'_ut]
        ring
      · intro w _ ⟨hwv, hwt⟩
        rw [hα'_ne u w (fun h => hwv h.2) (fun h => hwt h.2), sub_self]
      · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro ht; exact absurd (Finset.mem_univ t) ht
    · intro x _ hxu
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hα'_ne x y (fun h => hxu h.1) (fun h => hxu h.1), sub_self]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  linarith

/-! ## Component 3: Lexicographic Potential Minimization -/

section ClassicalPart

open Classical

def degCost (d : ℕ) : ℕ :=
  if d = 4 then 3 else if d = 5 then 7 else 0

noncomputable def adjFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (G.Adj v)

noncomputable def fwdSet {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj v w ∧ π v < π w)

noncomputable def bwdSet {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj v w ∧ π w < π v)

noncomputable def vCost {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (v : Fin n) : ℕ :=
  degCost (fwdSet G π v).card + degCost (bwdSet G π v).card

noncomputable def phiLex {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) : ℕ :=
  ∑ v : Fin n, vCost G π v

def IsMinLex {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) : Prop :=
  Function.Injective π ∧ ∀ π' : Fin n → Fin n, Function.Injective π' → phiLex G π ≤ phiLex G π'

lemma adjFinset_card_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (adjFinset G v).card = (G.neighborSet v).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext w
  simp [adjFinset, SimpleGraph.mem_neighborSet]

lemma exists_minLex {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ π, IsMinLex G π := by
  let S : Finset (Fin n → Fin n) := Finset.univ.filter Function.Injective
  have hS : S.Nonempty := ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.injective_id⟩⟩
  obtain ⟨π, hπS, hmin⟩ := Finset.exists_min_image S (phiLex G) hS
  refine ⟨π, (Finset.mem_filter.mp hπS).2, fun π' hπ' => ?_⟩
  exact hmin π' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ'⟩)

lemma fwd_add_bwd_eq_deg {n : ℕ} (G : SimpleGraph (Fin n)) {π : Fin n → Fin n}
    (hinj : Function.Injective π) (v : Fin n) :
    (fwdSet G π v).card + (bwdSet G π v).card = (adjFinset G v).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext w
    simp only [Finset.mem_union, fwdSet, bwdSet, adjFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : π v ≠ π w := fun heq => h.ne (hinj heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [fwdSet, bwdSet, Finset.mem_filter] at hw1 hw2
    exact lt_asymm hw1.2.2 hw2.2.2

noncomputable def rankOfKey {n : ℕ} (key : Fin n → ℕ) (v : Fin n) : Fin n :=
  ⟨(Finset.univ.filter (fun w => key w < key v)).card, by
    have hlt : (Finset.univ.filter (fun w => key w < key v)) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hv : v ∈ Finset.univ.filter (fun w => key w < key v) := by
        rw [heq]; exact Finset.mem_univ v
      exact lt_irrefl _ (Finset.mem_filter.mp hv).2
    simpa using Finset.card_lt_card hlt⟩

lemma rankOfKey_lt_iff {n : ℕ} (key : Fin n → ℕ) (u v : Fin n) :
    rankOfKey key u < rankOfKey key v ↔ key u < key v := by
  change (Finset.univ.filter (fun w => key w < key u)).card <
         (Finset.univ.filter (fun w => key w < key v)).card ↔ key u < key v
  constructor
  · intro hlt
    by_contra hge
    have hle : key v ≤ key u := Nat.le_of_not_lt hge
    have hsub : Finset.univ.filter (fun w => key w < key v) ⊆
                Finset.univ.filter (fun w => key w < key u) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega
    exact Nat.not_lt_of_ge (Finset.card_le_card hsub) hlt
  · intro hlt
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
             fun hu => lt_irrefl _ (Finset.mem_filter.mp hu).2⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega

lemma rankOfKey_inj {n : ℕ} {key : Fin n → ℕ} (hinj : Function.Injective key) :
    Function.Injective (rankOfKey key) := by
  intro u v huv
  by_contra hne
  have hkne : key u ≠ key v := fun h => hne (hinj h)
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · exact lt_irrefl _ (huv ▸ (rankOfKey_lt_iff key u v).mpr hlt)
  · exact lt_irrefl _ (huv ▸ (rankOfKey_lt_iff key v u).mpr hgt)

lemma phiLex_le_of_key {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hmin : IsMinLex G π) {key : Fin n → ℕ} (hinj : Function.Injective key) :
    phiLex G π ≤ phiLex G (rankOfKey key) :=
  hmin.2 (rankOfKey key) (rankOfKey_inj hinj)

def revOrder {n : ℕ} (π : Fin n → Fin n) (v : Fin n) : Fin n :=
  ⟨n - 1 - (π v).val, by have := (π v).isLt; omega⟩

lemma revOrder_lt_iff {n : ℕ} (π : Fin n → Fin n) (u v : Fin n) :
    revOrder π u < revOrder π v ↔ π v < π u := by
  have hu := (π u).isLt; have hv := (π v).isLt
  simp only [revOrder, Fin.lt_def]
  omega

lemma revOrder_inj {n : ℕ} {π : Fin n → Fin n} (hinj : Function.Injective π) :
    Function.Injective (revOrder π) := by
  intro u v huv
  apply hinj
  have hu := (π u).isLt; have hv := (π v).isLt
  have hval : n - 1 - (π u).val = n - 1 - (π v).val := congrArg Fin.val huv
  exact Fin.ext (by omega)

lemma revOrder_fwd {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (v : Fin n) :
    fwdSet G (revOrder π) v = bwdSet G π v := by
  classical
  ext w; simp [fwdSet, bwdSet, revOrder_lt_iff]

lemma revOrder_bwd {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (v : Fin n) :
    bwdSet G (revOrder π) v = fwdSet G π v := by
  classical
  ext w; simp [fwdSet, bwdSet, revOrder_lt_iff]

lemma phiLex_revOrder {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) :
    phiLex G (revOrder π) = phiLex G π := by
  classical
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [vCost, revOrder_fwd, revOrder_bwd, add_comm]

lemma isMinLex_revOrder {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hmin : IsMinLex G π) : IsMinLex G (revOrder π) := by
  refine ⟨revOrder_inj hmin.1, fun π' hπ' => ?_⟩
  rw [phiLex_revOrder]
  exact hmin.2 π' hπ'

lemma revOrder_invol {n : ℕ} (π : Fin n → Fin n) : revOrder (revOrder π) = π := by
  funext v
  have hv := (π v).isLt
  exact Fin.ext (by simp [revOrder]; omega)

private lemma moveRight_phiLex_ineq {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hmin : IsMinLex G π) (u t : Fin n) (hut : π u < π t) :
    let R := Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π t)
    vCost G π u + ∑ w ∈ R, vCost G π w ≤
      (degCost ((fwdSet G π u).card - R.card) + degCost ((bwdSet G π u).card + R.card)) +
      ∑ w ∈ R, (degCost ((fwdSet G π w).card + 1) + degCost ((bwdSet G π w).card - 1)) := by
  classical
  intro R
  let key : Fin n → ℕ := fun w => if w = u then 2 * (π t).val + 1 else 2 * (π w).val
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    simp only [key] at hxy
    by_cases hx : x = u <;> by_cases hy : y = u
    · exact hx.trans hy.symm
    · simp only [hx, hy, ↓reduceIte] at hxy; omega
    · simp only [hx, hy, ↓reduceIte] at hxy; omega
    · simp only [hx, hy, ↓reduceIte] at hxy
      exact hmin.1 (Fin.ext (by omega))
  let π' := rankOfKey key
  have hle : phiLex G π ≤ phiLex G π' := phiLex_le_of_key hmin hkey_inj
  have hlt_u_left : ∀ w, w ≠ u → (π' u < π' w ↔ π t < π w) := by
    intro w hw
    rw [rankOfKey_lt_iff key]
    simp only [key, ↓reduceIte, hw, Fin.lt_def]
    omega
  have hlt_u_right : ∀ w, w ≠ u → (π' w < π' u ↔ π w ≤ π t) := by
    intro w hw
    rw [rankOfKey_lt_iff key]
    simp only [key, ↓reduceIte, hw, Fin.le_def]
    omega
  have hlt_other : ∀ x y, x ≠ u → y ≠ u → (π' x < π' y ↔ π x < π y) := by
    intro x y hx hy
    rw [rankOfKey_lt_iff key]
    simp only [key, hx, hy, ↓reduceIte, Fin.lt_def]
    omega
  have hu_not_R : u ∉ R := by simp [R]
  have hR_sub_fwd : R ⊆ fwdSet G π u := by
    intro w hw; simp only [R, fwdSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, hw.2.1⟩
  have hfwd_u : fwdSet G π' u = fwdSet G π u \ R := by
    ext w
    simp only [fwdSet, R, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h1, h2⟩
      have hwu : w ≠ u := h1.ne.symm
      rw [hlt_u_left w hwu] at h2
      exact ⟨⟨h1, hut.trans h2⟩, fun ⟨_, _, hle⟩ => not_le_of_gt h2 hle⟩
    · intro ⟨⟨h1, h2⟩, hnr⟩
      have hwu : w ≠ u := h1.ne.symm
      refine ⟨h1, (hlt_u_left w hwu).mpr ?_⟩
      by_contra hle; exact hnr ⟨h1, h2, not_lt.mp hle⟩
  have hbwd_u : bwdSet G π' u = bwdSet G π u ∪ R := by
    ext w
    simp only [bwdSet, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h1, h2⟩
      have hwu : w ≠ u := h1.ne.symm
      rw [hlt_u_right w hwu] at h2
      have hne : π w ≠ π u := fun heq => hwu (hmin.1 heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨h1, hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _, h3⟩)
      · exact ⟨h1, (hlt_u_right w h1.ne.symm).mpr (h2.trans hut).le⟩
      · exact ⟨h1, (hlt_u_right w h1.ne.symm).mpr h3⟩
  have hbwd_R_disj : Disjoint (bwdSet G π u) R := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [bwdSet, R, Finset.mem_filter] at hw1 hw2
    exact lt_asymm hw1.2.2 hw2.2.2.1
  have hvCost_u : vCost G π' u =
      degCost ((fwdSet G π u).card - R.card) + degCost ((bwdSet G π u).card + R.card) := by
    simp only [vCost, hfwd_u, hbwd_u, Finset.card_sdiff_of_subset hR_sub_fwd,
      Finset.card_union_of_disjoint hbwd_R_disj]
  have hvCost_R : ∀ w ∈ R,
      vCost G π' w = degCost ((fwdSet G π w).card + 1) + degCost ((bwdSet G π w).card - 1) := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    have hwu : w ≠ u := hw'.1.ne.symm
    have hu_not_fwd : u ∉ fwdSet G π w := by
      simp only [fwdSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => lt_asymm hw'.2.1 h.2
    have hu_in_bwd : u ∈ bwdSet G π w := by
      simp only [bwdSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hw'.1.symm, hw'.2.1⟩
    have hfw : fwdSet G π' w = insert u (fwdSet G π w) := by
      ext x
      simp only [fwdSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxu : x = u
      · subst hxu
        simp only [true_or, iff_true]
        exact ⟨hw'.1.symm, (hlt_u_right w hwu).mpr hw'.2.2⟩
      · simp only [hxu, false_or, hlt_other w x hwu hxu]
    have hbw : bwdSet G π' w = (bwdSet G π w).erase u := by
      ext x
      simp only [bwdSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxu : x = u
      · subst hxu
        simp only [ne_eq, not_true_eq_false, false_and, iff_false]
        intro ⟨_, hlt⟩
        exact not_le_of_gt ((hlt_u_left w hwu).mp hlt) hw'.2.2
      · simp only [ne_eq, hxu, not_false_eq_true, true_and, hlt_other x w hxu hwu]
    simp only [vCost, hfw, hbw, Finset.card_insert_of_notMem hu_not_fwd,
      Finset.card_erase_of_mem hu_in_bwd]
  have hvCost_out : ∀ x, x ≠ u → x ∉ R → vCost G π' x = vCost G π x := by
    intro x hxu hxR
    have hfw : fwdSet G π' x = fwdSet G π x := by
      ext y
      simp only [fwdSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hyu : y = u
      · rw [hyu, hlt_u_right x hxu]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_contra hge
          have hne : π u ≠ π x := fun h => hxu (hmin.1 h.symm)
          have hlt : π u < π x := lt_of_le_of_ne (not_lt.mp hge) hne
          exact hxR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm, hlt, h2⟩)
        · intro ⟨h1, h2⟩
          exact ⟨h1, (h2.trans hut).le⟩
      · exact and_congr_right fun _ => hlt_other x y hxu hyu
    have hbw : bwdSet G π' x = bwdSet G π x := by
      ext y
      simp only [bwdSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hyu : y = u
      · rw [hyu, hlt_u_left x hxu]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨h1, hut.trans h2⟩
        · intro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_contra hle
          exact hxR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm, h2, not_lt.mp hle⟩)
      · exact and_congr_right fun _ => hlt_other y x hyu hxu
    simp only [vCost, hfw, hbw]
  let S := insert u R
  have hsplit : ∀ f : Fin n → ℕ, ∑ x : Fin n, f x = f u + ∑ w ∈ R, f w + ∑ x ∈ Sᶜ, f x := by
    intro f
    rw [← Finset.sum_add_sum_compl S f]
    congr 1
    exact Finset.sum_insert hu_not_R
  have hsum_eq : ∑ x ∈ Sᶜ, vCost G π' x = ∑ x ∈ Sᶜ, vCost G π x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_compl, S, Finset.mem_insert, not_or] at hx
    exact hvCost_out x hx.1 hx.2
  have h1 := hsplit (vCost G π)
  have h2 := hsplit (vCost G π')
  have hR_sum : ∑ w ∈ R, vCost G π' w =
      ∑ w ∈ R, (degCost ((fwdSet G π w).card + 1) + degCost ((bwdSet G π w).card - 1)) :=
    Finset.sum_congr rfl hvCost_R
  simp only [phiLex] at hle
  omega

private lemma exists_kth_min_fwd {n : ℕ} (G : SimpleGraph (Fin n)) {π : Fin n → Fin n}
    (hinj : Function.Injective π) (u : Fin n) :
    (1 ≤ (fwdSet G π u).card →
      ∃ a1 ∈ fwdSet G π u,
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a1) = {a1}) ∧
    (2 ≤ (fwdSet G π u).card →
      ∃ a1 ∈ fwdSet G π u, ∃ a2 ∈ fwdSet G π u, π a1 < π a2 ∧
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a1) = {a1} ∧
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a2) = {a1, a2}) ∧
    (3 ≤ (fwdSet G π u).card →
      ∃ a1 ∈ fwdSet G π u, ∃ a2 ∈ fwdSet G π u, ∃ a3 ∈ fwdSet G π u,
        π a1 < π a2 ∧ π a2 < π a3 ∧
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a1) = {a1} ∧
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a2) = {a1, a2} ∧
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a3) = {a1, a2, a3}) := by
  classical
  have h1 : 1 ≤ (fwdSet G π u).card →
      ∃ a1 ∈ fwdSet G π u,
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a1) = {a1} := by
    intro hne
    obtain ⟨a1, ha1, hmin1⟩ := Finset.exists_min_image (fwdSet G π u) π
      (Finset.card_pos.mp (by omega))
    refine ⟨a1, ha1, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2, h3⟩
      have hle := hmin1 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      exact hinj (le_antisymm h3 hle)
    · rintro rfl
      have := (Finset.mem_filter.mp ha1).2
      exact ⟨this.1, this.2, le_rfl⟩
  have h2 : 2 ≤ (fwdSet G π u).card →
      ∃ a1 ∈ fwdSet G π u, ∃ a2 ∈ fwdSet G π u, π a1 < π a2 ∧
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a1) = {a1} ∧
        Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a2) = {a1, a2} := by
    intro hc2
    obtain ⟨a1, ha1, hR1⟩ := h1 (by omega)
    have hne2 : ((fwdSet G π u).erase a1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha1]; omega
    obtain ⟨a2, ha2e, hmin2⟩ := Finset.exists_min_image ((fwdSet G π u).erase a1) π hne2
    have ha2_ne : a2 ≠ a1 := (Finset.mem_erase.mp ha2e).1
    have ha2 : a2 ∈ fwdSet G π u := (Finset.mem_erase.mp ha2e).2
    have hlt12 : π a1 < π a2 := by
      by_contra hge
      have ha2R1 : a2 ∈ Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a1) := by
        have := (Finset.mem_filter.mp ha2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.1, this.2, not_lt.mp hge⟩
      rw [hR1, Finset.mem_singleton] at ha2R1
      exact ha2_ne ha2R1
    refine ⟨a1, ha1, a2, ha2, hlt12, hR1, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro ⟨h1', h2', h3'⟩
      by_cases hw1 : w = a1
      · exact Or.inl hw1
      · right
        have hwe : w ∈ (fwdSet G π u).erase a1 :=
          Finset.mem_erase.mpr ⟨hw1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩⟩
        exact hinj (le_antisymm h3' (hmin2 w hwe))
    · rintro (rfl | rfl)
      · have := (Finset.mem_filter.mp ha1).2; exact ⟨this.1, this.2, hlt12.le⟩
      · have := (Finset.mem_filter.mp ha2).2; exact ⟨this.1, this.2, le_rfl⟩
  refine ⟨h1, h2, ?_⟩
  intro hc3
  obtain ⟨a1, ha1, a2, ha2, hlt12, hR1, hR2⟩ := h2 (by omega)
  have hne3 : (((fwdSet G π u).erase a1).erase a2).Nonempty := by
    have ha2e : a2 ∈ (fwdSet G π u).erase a1 :=
      Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hlt12), ha2⟩
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha2e, Finset.card_erase_of_mem ha1]; omega
  obtain ⟨a3, ha3e, hmin3⟩ := Finset.exists_min_image (((fwdSet G π u).erase a1).erase a2) π hne3
  have ha3_ne2 : a3 ≠ a2 := (Finset.mem_erase.mp ha3e).1
  have ha3_ne1 : a3 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha3e).2).1
  have ha3 : a3 ∈ fwdSet G π u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha3e).2).2
  have hlt23 : π a2 < π a3 := by
    by_contra hge
    have ha3R2 : a3 ∈ Finset.univ.filter (fun w => G.Adj u w ∧ π u < π w ∧ π w ≤ π a2) := by
      have := (Finset.mem_filter.mp ha3).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.1, this.2, not_lt.mp hge⟩
    rw [hR2, Finset.mem_insert, Finset.mem_singleton] at ha3R2
    rcases ha3R2 with h | h
    · exact ha3_ne1 h
    · exact ha3_ne2 h
  refine ⟨a1, ha1, a2, ha2, a3, ha3, hlt12, hlt23, hR1, hR2, ?_⟩
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨h1', h2', h3'⟩
    by_cases hw1 : w = a1
    · exact Or.inl hw1
    · by_cases hw2 : w = a2
      · exact Or.inr (Or.inl hw2)
      · right; right
        have hwe : w ∈ ((fwdSet G π u).erase a1).erase a2 :=
          Finset.mem_erase.mpr ⟨hw2, Finset.mem_erase.mpr
            ⟨hw1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩⟩⟩
        exact hinj (le_antisymm h3' (hmin3 w hwe))
  · rintro (rfl | rfl | rfl)
    · have := (Finset.mem_filter.mp ha1).2; exact ⟨this.1, this.2, (hlt12.trans hlt23).le⟩
    · have := (Finset.mem_filter.mp ha2).2; exact ⟨this.1, this.2, hlt23.le⟩
    · have := (Finset.mem_filter.mp ha3).2; exact ⟨this.1, this.2, le_rfl⟩

/-- First forward neighbor `a1(u)` when `fwdSet G π u` is nonempty. -/
noncomputable def firstFwd {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (u : Fin n) (hne : (fwdSet G π u).Nonempty) : Fin n :=
  (Finset.exists_min_image (fwdSet G π u) π hne).choose

lemma firstFwd_mem {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    {u : Fin n} (hne : (fwdSet G π u).Nonempty) :
    firstFwd G π u hne ∈ fwdSet G π u :=
  (Finset.exists_min_image (fwdSet G π u) π hne).choose_spec.1

lemma firstFwd_min {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    {u : Fin n} (hne : (fwdSet G π u).Nonempty) {w : Fin n} (hw : w ∈ fwdSet G π u) :
    π (firstFwd G π u hne) ≤ π w :=
  (Finset.exists_min_image (fwdSet G π u) π hne).choose_spec.2 w hw

private lemma degCost_flip_table {f b : ℕ} (hdeg : f + b ≤ 5) (hb : 1 ≤ b) :
    (degCost (f + 1) + degCost (b - 1) ≤ degCost f + degCost b + 4) ∧
    (degCost f + degCost b + 4 ≤ degCost (f + 1) + degCost (b - 1) → f = 4 ∧ b = 1) ∧
    (degCost f + degCost b + 3 ≤ degCost (f + 1) + degCost (b - 1) → 3 ≤ f) ∧
    (4 ≤ b → degCost (f + 1) + degCost (b - 1) + 3 ≤ degCost f + degCost b) := by
  rcases f with _ | _ | _ | _ | _ | _ | f <;>
    rcases b with _ | _ | _ | _ | _ | _ | b <;>
    simp_all [degCost] <;> omega

private lemma degCost_eval :
    degCost 0 = 0 ∧ degCost 1 = 0 ∧ degCost 2 = 0 ∧ degCost 3 = 0 ∧
    degCost 4 = 3 ∧ degCost 5 = 7 := by
  decide

private lemma degCost_zero_of_le3 {d : ℕ} (h : d ≤ 3) : degCost d = 0 := by
  simp only [degCost]; split_ifs <;> omega

/-- Lemma P1: properties of `u ∈ F5` under a min-`Φ_lex` ordering. -/
lemma lemma_P1 {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u : Fin n} (hu5 : (fwdSet G π u).card = 5) :
    ∃ a1 ∈ fwdSet G π u, ∃ a2 ∈ fwdSet G π u, ∃ a3 ∈ fwdSet G π u,
      π a1 < π a2 ∧ π a2 < π a3 ∧
      (∀ w ∈ fwdSet G π u, π a1 ≤ π w) ∧
      (∀ w ∈ fwdSet G π u, w ≠ a1 → π a2 ≤ π w) ∧
      ((fwdSet G π a1).card = 4 ∧ (bwdSet G π a1).card = 1) ∧
      (3 ≤ (fwdSet G π a2).card) ∧
      ((bwdSet G π a3).card ≤ 3) ∧
      ((fwdSet G π u).filter (fun w => 4 ≤ (bwdSet G π w).card)).card ≤ 2 := by
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, hlt12, hlt23, hR1, hR2, hR3⟩ :=
    (exists_kth_min_fwd G hmin.1 u).2.2 (by omega)
  have hbu : (bwdSet G π u).card = 0 := by
    have := fwd_add_bwd_eq_deg G hmin.1 u; have := hdeg u; omega
  have ha1_props := (Finset.mem_filter.mp ha1).2
  have ha2_props := (Finset.mem_filter.mp ha2).2
  have ha3_props := (Finset.mem_filter.mp ha3).2
  have hu_in_b1 : 1 ≤ (bwdSet G π a1).card := Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1_props.1.symm, ha1_props.2⟩⟩
  have hu_in_b2 : 1 ≤ (bwdSet G π a2).card := Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2_props.1.symm, ha2_props.2⟩⟩
  have hu_in_b3 : 1 ≤ (bwdSet G π a3).card := Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3_props.1.symm, ha3_props.2⟩⟩
  have h12ne : a1 ≠ a2 := fun h => lt_irrefl _ (h ▸ hlt12)
  have h13ne : a1 ≠ a3 := fun h => lt_irrefl _ (h ▸ hlt12.trans hlt23)
  have h23ne : a2 ≠ a3 := fun h => lt_irrefl _ (h ▸ hlt23)
  have hde := degCost_eval
  -- Move u right after a1
  have hineq1 := moveRight_phiLex_ineq hmin u a1 ha1_props.2
  dsimp only at hineq1
  rw [hR1] at hineq1
  simp only [Finset.card_singleton, Finset.sum_singleton, vCost, hu5, hbu,
    Nat.reduceSub, Nat.reduceAdd, hde] at hineq1
  have hsum1 : (fwdSet G π a1).card + (bwdSet G π a1).card ≤ 5 := by
    rw [fwd_add_bwd_eq_deg G hmin.1 a1]; exact hdeg a1
  have ht1 := degCost_flip_table hsum1 hu_in_b1
  have ha1_deg : (fwdSet G π a1).card = 4 ∧ (bwdSet G π a1).card = 1 :=
    ht1.2.1 (by omega)
  -- Move u right after a2
  have hineq2 := moveRight_phiLex_ineq hmin u a2 ha2_props.2
  dsimp only at hineq2
  rw [hR2] at hineq2
  simp only [Finset.card_pair h12ne, Finset.sum_pair h12ne, vCost, hu5, hbu,
    ha1_deg.1, ha1_deg.2, Nat.reduceSub, Nat.reduceAdd, hde] at hineq2
  have hsum2 : (fwdSet G π a2).card + (bwdSet G π a2).card ≤ 5 := by
    rw [fwd_add_bwd_eq_deg G hmin.1 a2]; exact hdeg a2
  have ht2 := degCost_flip_table hsum2 hu_in_b2
  have ha2_deg : 3 ≤ (fwdSet G π a2).card := ht2.2.2.1 (by omega)
  -- Move u right after a3
  have hineq3 := moveRight_phiLex_ineq hmin u a3 ha3_props.2
  dsimp only at hineq3
  rw [hR3] at hineq3
  have hR3_card : ({a1, a2, a3} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12ne, h13ne]), Finset.card_pair h23ne]
  have hR3_sum : ∀ f : Fin n → ℕ, ∑ w ∈ ({a1, a2, a3} : Finset (Fin n)), f w =
      f a1 + (f a2 + f a3) := by
    intro f
    rw [Finset.sum_insert (by simp [h12ne, h13ne]), Finset.sum_pair h23ne]
  rw [hR3_card, hR3_sum, hR3_sum] at hineq3
  simp only [vCost, hu5, hbu, ha1_deg.1, ha1_deg.2, Nat.reduceSub, Nat.reduceAdd, hde] at hineq3
  have hsum3 : (fwdSet G π a3).card + (bwdSet G π a3).card ≤ 5 := by
    rw [fwd_add_bwd_eq_deg G hmin.1 a3]; exact hdeg a3
  have ht3 := degCost_flip_table hsum3 hu_in_b3
  have ha3_deg : (bwdSet G π a3).card ≤ 3 := by
    by_contra hgt; have := ht3.2.2.2 (by omega); have := ht2.1; omega
  have hmin1 : ∀ w ∈ fwdSet G π u, π a1 ≤ π w := by
    intro w hw; by_contra hgt
    have hw' := (Finset.mem_filter.mp hw).2
    have hmem : w ∈ Finset.univ.filter (fun x => G.Adj u x ∧ π u < π x ∧ π x ≤ π a1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1, hw'.2, (not_le.mp hgt).le⟩
    rw [hR1, Finset.mem_singleton] at hmem
    exact hgt (hmem ▸ le_rfl)
  have hmin2 : ∀ w ∈ fwdSet G π u, w ≠ a1 → π a2 ≤ π w := by
    intro w hw hwa1; by_contra hgt
    have hw' := (Finset.mem_filter.mp hw).2
    have hmem : w ∈ Finset.univ.filter (fun x => G.Adj u x ∧ π u < π x ∧ π x ≤ π a2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1, hw'.2, (not_le.mp hgt).le⟩
    rw [hR2, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hwa1 rfl
    · exact hgt le_rfl
  have hB_le : ((fwdSet G π u).filter (fun w => 4 ≤ (bwdSet G π w).card)).card ≤ 2 := by
    have hsub : (fwdSet G π u).filter (fun w => 4 ≤ (bwdSet G π w).card) ⊆
        (fwdSet G π u) \ {a1, a2, a3} := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at hw ⊢
      refine ⟨hw.1, ?_⟩
      rintro (rfl | rfl | rfl) <;> omega
    have hsub3 : ({a1, a2, a3} : Finset (Fin n)) ⊆ fwdSet G π u := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub3, hu5, hR3_card] at hc
    exact hc
  exact ⟨a1, ha1, a2, ha2, a3, ha3, hlt12, hlt23, hmin1, hmin2, ha1_deg, ha2_deg, ha3_deg, hB_le⟩

/-- Lemma P2: properties of `u ∈ F4` under a min-`Φ_lex` ordering. -/
lemma lemma_P2 {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u : Fin n} (hu4 : (fwdSet G π u).card = 4) :
    ∃ a1 ∈ fwdSet G π u, ∃ a2 ∈ fwdSet G π u,
      π a1 < π a2 ∧
      (3 ≤ (fwdSet G π a1).card) ∧
      ((bwdSet G π a2).card ≤ 3) ∧
      ((fwdSet G π u).filter (fun w => 4 ≤ (bwdSet G π w).card)).card ≤ 2 := by
  obtain ⟨a1, ha1, a2, ha2, hlt12, hR1, hR2⟩ := (exists_kth_min_fwd G hmin.1 u).2.1 (by omega)
  have hbu : (bwdSet G π u).card ≤ 1 := by
    have := fwd_add_bwd_eq_deg G hmin.1 u; have := hdeg u; omega
  have ha1_props := (Finset.mem_filter.mp ha1).2
  have ha2_props := (Finset.mem_filter.mp ha2).2
  have hu_in_b1 : 1 ≤ (bwdSet G π a1).card := Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1_props.1.symm, ha1_props.2⟩⟩
  have hu_in_b2 : 1 ≤ (bwdSet G π a2).card := Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2_props.1.symm, ha2_props.2⟩⟩
  have h12ne : a1 ≠ a2 := fun h => lt_irrefl _ (h ▸ hlt12)
  have hde := degCost_eval
  have hbu_c : degCost (bwdSet G π u).card = 0 := degCost_zero_of_le3 (by omega)
  have hbu1_c : degCost ((bwdSet G π u).card + 1) = 0 := degCost_zero_of_le3 (by omega)
  have hbu2_c : degCost ((bwdSet G π u).card + 2) = 0 := degCost_zero_of_le3 (by omega)
  have hineq1 := moveRight_phiLex_ineq hmin u a1 ha1_props.2
  dsimp only at hineq1
  rw [hR1] at hineq1
  simp only [Finset.card_singleton, Finset.sum_singleton, vCost, hu4, hbu_c, hbu1_c,
    Nat.reduceSub, hde] at hineq1
  have hsum1 : (fwdSet G π a1).card + (bwdSet G π a1).card ≤ 5 := by
    rw [fwd_add_bwd_eq_deg G hmin.1 a1]; exact hdeg a1
  have ht1 := degCost_flip_table hsum1 hu_in_b1
  have ha1_deg : 3 ≤ (fwdSet G π a1).card := ht1.2.2.1 (by omega)
  have hineq2 := moveRight_phiLex_ineq hmin u a2 ha2_props.2
  dsimp only at hineq2
  rw [hR2] at hineq2
  simp only [Finset.card_pair h12ne, Finset.sum_pair h12ne, vCost, hu4, hbu_c, hbu2_c,
    Nat.reduceSub, hde] at hineq2
  have hsum2 : (fwdSet G π a2).card + (bwdSet G π a2).card ≤ 5 := by
    rw [fwd_add_bwd_eq_deg G hmin.1 a2]; exact hdeg a2
  have ht2 := degCost_flip_table hsum2 hu_in_b2
  have ha2_deg : (bwdSet G π a2).card ≤ 3 := by
    by_contra hgt; have := ht2.2.2.2 (by omega); have := ht1.1; omega
  have hB_le : ((fwdSet G π u).filter (fun w => 4 ≤ (bwdSet G π w).card)).card ≤ 2 := by
    have hsub : (fwdSet G π u).filter (fun w => 4 ≤ (bwdSet G π w).card) ⊆
        (fwdSet G π u) \ {a1, a2} := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at hw ⊢
      refine ⟨hw.1, ?_⟩
      rintro (rfl | rfl) <;> omega
    have hsub2 : ({a1, a2} : Finset (Fin n)) ⊆ fwdSet G π u := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub2, hu4, Finset.card_pair h12ne] at hc
    exact hc
  exact ⟨a1, ha1, a2, ha2, hlt12, ha1_deg, ha2_deg, hB_le⟩

/-- Lemma P3 (forward): every `m ∈ M` has at most 2 forward neighbors in `B`. -/
lemma lemma_P3_fwd {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {m : Fin n} (hmf : (fwdSet G π m).card ≤ 3) :
    ((fwdSet G π m).filter (fun w => 4 ≤ (bwdSet G π w).card)).card ≤ 2 := by
  by_cases hm3 : (fwdSet G π m).card = 3
  · obtain ⟨a1, ha1, hR1⟩ := (exists_kth_min_fwd G hmin.1 m).1 (by omega)
    have hbm : (bwdSet G π m).card ≤ 2 := by
      have := fwd_add_bwd_eq_deg G hmin.1 m; have := hdeg m; omega
    have ha1_props := (Finset.mem_filter.mp ha1).2
    have hm_in_b1 : 1 ≤ (bwdSet G π a1).card := Finset.card_pos.mpr
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1_props.1.symm, ha1_props.2⟩⟩
    have hde := degCost_eval
    have hbm_c : degCost (bwdSet G π m).card = 0 := degCost_zero_of_le3 (by omega)
    have hbm1_c : degCost ((bwdSet G π m).card + 1) = 0 := degCost_zero_of_le3 (by omega)
    have hineq := moveRight_phiLex_ineq hmin m a1 ha1_props.2
    dsimp only at hineq
    rw [hR1] at hineq
    simp only [Finset.card_singleton, Finset.sum_singleton, vCost, hm3, hbm_c, hbm1_c,
      Nat.reduceSub, hde] at hineq
    have hsum1 : (fwdSet G π a1).card + (bwdSet G π a1).card ≤ 5 := by
      rw [fwd_add_bwd_eq_deg G hmin.1 a1]; exact hdeg a1
    have ht1 := degCost_flip_table hsum1 hm_in_b1
    have ha1_notB : (bwdSet G π a1).card ≤ 3 := by
      by_contra hgt; have := ht1.2.2.2 (by omega); omega
    have hsub : (fwdSet G π m).filter (fun w => 4 ≤ (bwdSet G π w).card) ⊆
        (fwdSet G π m).erase a1 := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
      exact ⟨fun heq => by subst heq; omega, hw.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha1, hm3] at hc
    exact hc
  · calc ((fwdSet G π m).filter (fun w => 4 ≤ (bwdSet G π w).card)).card
        ≤ (fwdSet G π m).card := Finset.card_filter_le _ _
      _ ≤ 2 := by omega

/-- Lemma P3 (backward): every `m ∈ M` has at most 2 backward neighbors in `F`. -/
lemma lemma_P3_bwd {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {m : Fin n} (hmb : (bwdSet G π m).card ≤ 3) :
    ((bwdSet G π m).filter (fun w => 4 ≤ (fwdSet G π w).card)).card ≤ 2 := by
  have h := lemma_P3_fwd hdeg (isMinLex_revOrder hmin) (m := m) (by rw [revOrder_fwd]; exact hmb)
  simpa only [revOrder_fwd, revOrder_bwd] using h

/-! ## Component 4: Zero-Flip Reachability Lemma -/

def isF {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (v : Fin n) : Prop :=
  4 ≤ (fwdSet G π v).card

def isB {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (v : Fin n) : Prop :=
  4 ≤ (bwdSet G π v).card

def isM {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (v : Fin n) : Prop :=
  (fwdSet G π v).card ≤ 3 ∧ (bwdSet G π v).card ≤ 3

lemma isF_not_isB {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hinj : Function.Injective π) {v : Fin n} :
    isF G π v → ¬ isB G π v := by
  intro hf hb
  have := fwd_add_bwd_eq_deg G hinj v; have := hdeg v
  simp only [isF, isB] at hf hb; omega

/-- Helper: is `w` the forbidden edge `u → a1(u)` for `u ∈ F5`? -/
def isForbEdgeF {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (u p w : Fin n) : Prop :=
  p = u ∧ (fwdSet G π u).card = 5 ∧ (∀ x ∈ fwdSet G π u, π w ≤ π x)

def stepF {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (u p q : Fin n) : Prop :=
  isF G π p ∧ isF G π q ∧ G.Adj p q ∧ π p < π q ∧ ¬ isForbEdgeF G π u p q

noncomputable def reachF {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun p => Relation.ReflTransGen (stepF G π u) u p)

noncomputable def exitsMF {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => isM G π w ∧ ∃ p ∈ reachF G π u,
    G.Adj p w ∧ π p < π w ∧ ¬ isForbEdgeF G π u p w)

lemma reachF_mem_isF {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    {u p : Fin n} (hu : isF G π u) (hp : p ∈ reachF G π u) : isF G π p := by
  have hrt := (Finset.mem_filter.mp hp).2
  clear hp
  induction hrt with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.1

lemma reachF_pi_ge {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    {u p : Fin n} (hp : p ∈ reachF G π u) : π u ≤ π p := by
  have hrt := (Finset.mem_filter.mp hp).2
  clear hp
  induction hrt with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.2.2.2.1.le

lemma exitsMF_nonempty {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u : Fin n} (hu : isF G π u) : (exitsMF G π u).Nonempty := by
  have hru : u ∈ reachF G π u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (reachF G π u) π ⟨u, hru⟩
  have hpf : isF G π p := reachF_mem_isF hu hp
  have hp_deg : (fwdSet G π p).card = 4 ∨ (fwdSet G π p).card = 5 := by
    have := fwd_add_bwd_eq_deg G hmin.1 p; have := hdeg p; simp only [isF] at hpf; omega
  have hex_w : ∃ w ∈ fwdSet G π p, ¬ isB G π w ∧ ¬ isForbEdgeF G π u p w := by
    rcases hp_deg with hp4 | hp5
    · obtain ⟨a1, ha1, _, _, _, ha1_f, _, _⟩ := lemma_P2 hdeg hmin hp4
      refine ⟨a1, ha1, ?_, ?_⟩
      · intro hb; have := fwd_add_bwd_eq_deg G hmin.1 a1; have := hdeg a1
        simp only [isB] at hb; omega
      · rintro ⟨rfl, h5, _⟩; omega
    · obtain ⟨a1, ha1, a2, ha2, _, _, hlt12, _, _, _, _, ha2_f, _, _⟩ := lemma_P1 hdeg hmin hp5
      refine ⟨a2, ha2, ?_, ?_⟩
      · intro hb; have := fwd_add_bwd_eq_deg G hmin.1 a2; have := hdeg a2
        simp only [isB] at hb; omega
      · rintro ⟨rfl, _, hmin_a2⟩
        exact not_le_of_gt hlt12 (hmin_a2 a1 ha1)
  obtain ⟨w, hw, hw_notB, hw_notForb⟩ := hex_w
  have hw' := (Finset.mem_filter.mp hw).2
  have hw_notF : ¬ isF G π w := by
    intro hwf
    have hstep : stepF G π u p w := ⟨hpf, hwf, hw'.1, hw'.2, hw_notForb⟩
    have hwr : w ∈ reachF G π u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.tail hstep⟩
    exact not_le_of_gt hw'.2 (hmax w hwr)
  have hwM : isM G π w := by
    simp only [isF, isB, isM] at hw_notF hw_notB ⊢; omega
  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwM, p, hp, hw'.1, hw'.2, hw_notForb⟩⟩

noncomputable def mF {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (u : Fin n) : ℕ :=
  if h : (exitsMF G π u).Nonempty then
    (π (Finset.exists_min_image (exitsMF G π u) π h).choose).val
  else 0

lemma mF_spec {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u : Fin n} (hu : isF G π u) :
    (∃ w ∈ exitsMF G π u, (π w).val = mF G π u) ∧
    (∀ w ∈ exitsMF G π u, mF G π u ≤ (π w).val) ∧
    (π u).val < mF G π u := by
  have hne := exitsMF_nonempty hdeg hmin hu
  have hm_eq : mF G π u = (π (Finset.exists_min_image (exitsMF G π u) π hne).choose).val := by
    simp [mF, hne]
  have hspec := (Finset.exists_min_image (exitsMF G π u) π hne).choose_spec
  refine ⟨⟨_, hspec.1, hm_eq.symm⟩, fun w hw => ?_, ?_⟩
  · rw [hm_eq]; exact hspec.2 w hw
  · rw [hm_eq]
    obtain ⟨_, p, hp, _, hpw, _⟩ := (Finset.mem_filter.mp hspec.1).2
    exact lt_of_le_of_lt (reachF_pi_ge hp) hpw

/-- Mirror `mB` defined directly via `revOrder π`. -/
noncomputable def mB {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (v : Fin n) : ℕ :=
  n - 1 - mF G (revOrder π) v

lemma mB_spec {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {v : Fin n} (hv : isB G π v) :
    (∃ w ∈ exitsMF G (revOrder π) v, (π w).val = mB G π v) ∧
    (∀ w ∈ exitsMF G (revOrder π) v, (π w).val ≤ mB G π v) ∧
    mB G π v < (π v).val := by
  have hv' : isF G (revOrder π) v := by simp only [isF, revOrder_fwd]; exact hv
  obtain ⟨⟨w, hw, heq⟩, hmin', hlt⟩ := mF_spec hdeg (isMinLex_revOrder hmin) hv'
  have hwlt := (π w).isLt; have hvlt := (π v).isLt
  have hrev_w : (revOrder π w).val = n - 1 - (π w).val := rfl
  have hrev_v : (revOrder π v).val = n - 1 - (π v).val := rfl
  refine ⟨⟨w, hw, ?_⟩, fun x hx => ?_, ?_⟩
  · simp only [mB, ← heq, hrev_w]; omega
  · have hxle := hmin' x hx
    have hxlt := (π x).isLt
    have hrev_x : (revOrder π x).val = n - 1 - (π x).val := rfl
    simp only [mB] at *; omega
  · simp only [mB]; omega

/-- Block-move permutation `L0 | D | A | R0` around integer cut `C` (`≤ C` vs `> C`). -/
private lemma blockMove_cost_le {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hmin : IsMinLex G π) (C : ℕ) (A D : Finset (Fin n))
    (hA_le : ∀ x ∈ A, (π x).val ≤ C) (hD_gt : ∀ x ∈ D, C < (π x).val) :
    let key : Fin n → ℕ := fun x =>
      (if x ∈ D then 1 else if x ∈ A then 2 else if (π x).val ≤ C then 0 else 3) * n + (π x).val
    Function.Injective key ∧
    (∀ x y, let π' := rankOfKey key;
      (π x < π y ∧ π' y < π' x) ↔
        ((x ∈ A ∧ y ∈ D) ∨
         (x ∈ A ∧ y ∉ A ∧ (π y).val ≤ C ∧ π x < π y) ∨
         (y ∈ D ∧ x ∉ D ∧ C < (π x).val ∧ π x < π y))) := by
  intro key
  let blk : Fin n → ℕ := fun x =>
    if x ∈ D then 1 else if x ∈ A then 2 else if (π x).val ≤ C then 0 else 3
  have hblk_inj : Function.Injective key := by
    intro x y hxy
    have hx := (π x).isLt; have hy := (π y).isLt
    have hmod : (π x).val = (π y).val := by
      have := congrArg (· % n) hxy
      simp only [key, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact this
    exact hmin.1 (Fin.ext hmod)
  have hkey_lt : ∀ x y, key y < key x ↔
      blk y < blk x ∨ (blk y = blk x ∧ (π y).val < (π x).val) := by
    intro x y
    have hx := (π x).isLt; have hy := (π y).isLt
    change blk y * n + (π y).val < blk x * n + (π x).val ↔ _
    constructor
    · intro h
      by_cases hlt : blk y < blk x
      · exact Or.inl hlt
      · by_cases heq : blk y = blk x
        · exact Or.inr ⟨heq, by rw [heq] at h; omega⟩
        · have hgt : blk x + 1 ≤ blk y := by omega
          have hmul : (blk x + 1) * n ≤ blk y * n := Nat.mul_le_mul_right n hgt
          rw [Nat.add_mul, one_mul] at hmul
          omega
    · rintro (hlt | ⟨heq, hlt⟩)
      · have hmul : (blk y + 1) * n ≤ blk x * n := Nat.mul_le_mul_right n hlt
        rw [Nat.add_mul, one_mul] at hmul
        omega
      · rw [heq]; omega
  refine ⟨hblk_inj, fun x y => ?_⟩
  dsimp only
  rw [rankOfKey_lt_iff key, hkey_lt]
  have hrev_blk : (π x < π y ∧ (blk y < blk x ∨ blk y = blk x ∧ (π y).val < (π x).val)) ↔
      (π x < π y ∧ blk y < blk x) := by
    simp only [Fin.lt_def]; constructor
    · rintro ⟨h1, h2 | ⟨_, h3⟩⟩; exact ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
  rw [hrev_blk]
  have hAD : ∀ z, z ∈ A → z ∉ D := fun z hzA hzD => by
    have := hA_le z hzA; have := hD_gt z hzD; omega
  have hblk_val : ∀ z, (z ∈ D → blk z = 1) ∧ (z ∈ A → blk z = 2) ∧
      (z ∉ A → (π z).val ≤ C → blk z = 0) ∧ (z ∉ D → C < (π z).val → blk z = 3) := by
    intro z; refine ⟨fun h => by simp [blk, h], fun h => by simp [blk, h, hAD z h],
      fun h1 h2 => by
        have hd : z ∉ D := fun hd => by have := hD_gt z hd; omega
        simp [blk, hd, h1, h2],
      fun h1 h2 => by
        have ha : z ∉ A := fun ha => by have := hA_le z ha; omega
        simp [blk, h1, ha, Nat.not_le_of_gt h2]⟩
  constructor
  · rintro ⟨hlt, hblt⟩
    by_cases hxA : x ∈ A
    · have hbx := (hblk_val x).2.1 hxA
      by_cases hyD : y ∈ D
      · exact Or.inl ⟨hxA, hyD⟩
      · by_cases hyA : y ∈ A
        · have hby := (hblk_val y).2.1 hyA; omega
        · by_cases hyC : (π y).val ≤ C
          · exact Or.inr (Or.inl ⟨hxA, hyA, hyC, hlt⟩)
          · have hby := (hblk_val y).2.2.2 hyD (Nat.lt_of_not_ge hyC); omega
    · by_cases hxD : x ∈ D
      · have hbx := (hblk_val x).1 hxD
        have hxgt := hD_gt x hxD
        have hygt : C < (π y).val := lt_trans hxgt hlt
        by_cases hyD : y ∈ D
        · have hby := (hblk_val y).1 hyD; omega
        · have hby := (hblk_val y).2.2.2 hyD hygt; omega
      · by_cases hxC : (π x).val ≤ C
        · have hbx := (hblk_val x).2.2.1 hxA hxC; omega
        · have hxgt : C < (π x).val := Nat.lt_of_not_ge hxC
          have hbx := (hblk_val x).2.2.2 hxD hxgt
          by_cases hyD : y ∈ D
          · exact Or.inr (Or.inr ⟨hyD, hxD, hxgt, hlt⟩)
          · have hygt : C < (π y).val := lt_trans hxgt hlt
            have hby := (hblk_val y).2.2.2 hyD hygt; omega
  · rintro (⟨hxA, hyD⟩ | ⟨hxA, hyA, hyC, hlt⟩ | ⟨hyD, hxD, hxgt, hlt⟩)
    · have h1 := hA_le x hxA; have h2 := hD_gt y hyD
      have hbx := (hblk_val x).2.1 hxA; have hby := (hblk_val y).1 hyD
      exact ⟨Fin.lt_def.mpr (by omega), by omega⟩
    · have hbx := (hblk_val x).2.1 hxA; have hby := (hblk_val y).2.2.1 hyA hyC
      exact ⟨hlt, by omega⟩
    · have hbx := (hblk_val x).2.2.2 hxD hxgt; have hby := (hblk_val y).1 hyD
      exact ⟨hlt, by omega⟩

noncomputable def revOutSet {n : ℕ} (G : SimpleGraph (Fin n)) (π π' : Fin n → Fin n)
    (x : Fin n) : Finset (Fin n) :=
  (fwdSet G π x).filter (fun y => π' y < π' x)

noncomputable def revInSet {n : ℕ} (G : SimpleGraph (Fin n)) (π π' : Fin n → Fin n)
    (x : Fin n) : Finset (Fin n) :=
  (bwdSet G π x).filter (fun y => π' x < π' y)

/-- General block-move degree count lemma. -/
private lemma card_fwd_bwd_after_rev {n : ℕ} (G : SimpleGraph (Fin n)) {π π' : Fin n → Fin n}
    (hinj : Function.Injective π) (hinj' : Function.Injective π') (x : Fin n) :
    (fwdSet G π' x).card =
      (fwdSet G π x).card - (revOutSet G π π' x).card + (revInSet G π π' x).card ∧
    (bwdSet G π' x).card =
      (bwdSet G π x).card - (revInSet G π π' x).card + (revOutSet G π π' x).card := by
  have h1 : fwdSet G π' x = (fwdSet G π x \ revOutSet G π π' x) ∪ revInSet G π π' x := by
    ext y
    simp only [fwdSet, bwdSet, revOutSet, revInSet, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hadj, hlt'⟩
      have hne : π x ≠ π y := fun h => hadj.ne (hinj h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hadj, hlt⟩, fun ⟨_, hbad⟩ => lt_asymm hlt' hbad⟩
      · exact Or.inr ⟨⟨hadj, hgt⟩, hlt'⟩
    · rintro (⟨⟨hadj, _⟩, hnr⟩ | ⟨⟨hadj, _⟩, hlt'⟩)
      · refine ⟨hadj, ?_⟩
        have hne' : π' x ≠ π' y := fun h => hadj.ne (hinj' h)
        rcases lt_or_gt_of_ne hne' with hlt' | hgt'
        · exact hlt'
        · exact False.elim (hnr ⟨⟨hadj, by assumption⟩, hgt'⟩)
      · exact ⟨hadj, hlt'⟩
  have h2 : bwdSet G π' x = (bwdSet G π x \ revInSet G π π' x) ∪ revOutSet G π π' x := by
    ext y
    simp only [fwdSet, bwdSet, revOutSet, revInSet, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hadj, hlt'⟩
      have hne : π x ≠ π y := fun h => hadj.ne (hinj h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨hadj, hlt⟩, hlt'⟩
      · exact Or.inl ⟨⟨hadj, hgt⟩, fun ⟨_, hbad⟩ => lt_asymm hlt' hbad⟩
    · rintro (⟨⟨hadj, _⟩, hnr⟩ | ⟨⟨hadj, _⟩, hlt'⟩)
      · refine ⟨hadj, ?_⟩
        have hne' : π' x ≠ π' y := fun h => hadj.ne (hinj' h)
        rcases lt_or_gt_of_ne hne' with hlt' | hgt'
        · exact False.elim (hnr ⟨⟨hadj, by assumption⟩, hlt'⟩)
        · exact hgt'
      · exact ⟨hadj, hlt'⟩
  have hd1 : Disjoint (fwdSet G π x \ revOutSet G π π' x) (revInSet G π π' x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_sdiff, fwdSet, bwdSet, revInSet, Finset.mem_filter] at hy1 hy2
    exact lt_asymm hy1.1.2.2 hy2.1.2.2
  have hd2 : Disjoint (bwdSet G π x \ revInSet G π π' x) (revOutSet G π π' x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_sdiff, fwdSet, bwdSet, revOutSet, Finset.mem_filter] at hy1 hy2
    exact lt_asymm hy1.1.2.2 hy2.1.2.2
  have hsub1 : revOutSet G π π' x ⊆ fwdSet G π x := Finset.filter_subset _ _
  have hsub2 : revInSet G π π' x ⊆ bwdSet G π x := Finset.filter_subset _ _
  rw [h1, h2, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_sdiff_of_subset hsub1, Finset.card_sdiff_of_subset hsub2]
  exact ⟨rfl, rfl⟩

/-- Arithmetic table for B-vertex cost change under block move. -/
private lemma vCost_B_table {df db kfb kb1 : ℕ}
    (hdeg : df + db ≤ 5) (hb : 4 ≤ db) (hfb : kfb ≤ 2) (hb1 : kb1 ≤ 1)
    (hb4 : db = 4 → kb1 = 0) :
    ((degCost (df + (kfb + kb1)) + degCost (db - (kfb + kb1)) : ℤ) -
      (degCost df + degCost db : ℤ) + 4 * (kb1 : ℤ)) ≤ (if 1 ≤ kfb then -3 else 0) := by
  have hdb : db = 4 ∨ db = 5 := by omega
  rcases hdb with rfl | rfl
  · have hkb1 : kb1 = 0 := hb4 rfl; subst hkb1
    have hdf : df = 0 ∨ df = 1 := by omega
    have hk : kfb = 0 ∨ kfb = 1 ∨ kfb = 2 := by omega
    rcases hdf with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> norm_num [degCost]
  · rcases (show df = 0 by omega) with rfl
    have hk : kfb = 0 ∨ kfb = 1 ∨ kfb = 2 := by omega
    have hb1' : kb1 = 0 ∨ kb1 = 1 := by omega
    rcases hk with rfl | rfl | rfl <;> rcases hb1' with rfl | rfl <;> norm_num [degCost]

/-- Arithmetic table for F-vertex cost change under block move. -/
private lemma vCost_F_table {df db kfb km ka1 : ℕ}
    (hdeg : df + db ≤ 5) (hf : 4 ≤ df) (hfb : kfb ≤ 2) (hm : km ≤ 1) (ha1 : ka1 ≤ 1)
    (hf4 : df = 4 → ka1 = 0) :
    let val : ℤ := (degCost (df - (kfb + km + ka1)) + degCost (db + (kfb + km + ka1)) : ℤ) -
      (degCost df + degCost db : ℤ) + 4 * (ka1 : ℤ)
    val ≤ 0 ∧ (km = 0 → 1 ≤ kfb → val ≤ -3) ∧ (1 ≤ km → val ≤ -3 ∨ kfb = 2) := by
  have hdf : df = 4 ∨ df = 5 := by omega
  rcases hdf with rfl | rfl
  · have hka1 : ka1 = 0 := hf4 rfl; subst hka1
    have hdb : db = 0 ∨ db = 1 := by omega
    have hk : kfb = 0 ∨ kfb = 1 ∨ kfb = 2 := by omega
    have hm' : km = 0 ∨ km = 1 := by omega
    rcases hdb with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
      rcases hm' with rfl | rfl <;> norm_num [degCost]
  · rcases (show db = 0 by omega) with rfl
    have hk : kfb = 0 ∨ kfb = 1 ∨ kfb = 2 := by omega
    have hm' : km = 0 ∨ km = 1 := by omega
    have ha1' : ka1 = 0 ∨ ka1 = 1 := by omega
    rcases hk with rfl | rfl | rfl <;> rcases hm' with rfl | rfl <;>
      rcases ha1' with rfl | rfl <;> norm_num [degCost]

/-- Arithmetic table for M-vertex cost change under block move. -/
private lemma vCost_M_table {df db km : ℕ}
    (hf : df ≤ 2) (hb : db ≤ 3) (hkm : km ≤ 2) (hle : km ≤ db) :
    ((degCost (df + km) + degCost (db - km) : ℤ) - (degCost df + degCost db : ℤ)) ≤
      (if 2 ≤ km then 3 else 0) := by
  have h1 : df = 0 ∨ df = 1 ∨ df = 2 := by omega
  have h2 : db = 0 ∨ db = 1 ∨ db = 2 ∨ db = 3 := by omega
  have h3 : km = 0 ∨ km = 1 ∨ km = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> norm_num [degCost]

/-- Core block-move contradiction covering BOTH Case 4.1 (`mB < mF`, no M-vertex at cut)
    and Case 4.2a (`mF = mB = π m` with `d⁺ m ≤ 2`, cut at `C = π m`). -/
private lemma zero_flip_block_contradiction {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u v : Fin n} (hu : isF G π u) (hv : isB G π v) (huv : G.Adj u v) (huv_lt : π u < π v)
    (C : ℕ) (huC : (π u).val ≤ C) (hvC : C < (π v).val)
    (hC_B : mB G π v ≤ C)
    (hC_F : (C < mF G π u) ∨
      (∃ m : Fin n, isM G π m ∧ (π m).val = C ∧ C = mF G π u ∧ (fwdSet G π m).card ≤ 2)) :
    False := by
  classical
  let A := (reachF G π u).filter (fun p => (π p).val ≤ C)
  let D := (reachF G (revOrder π) v).filter (fun q => C < (π q).val)
  have hA_le : ∀ x ∈ A, (π x).val ≤ C := fun x hx => (Finset.mem_filter.mp hx).2
  have hD_gt : ∀ x ∈ D, C < (π x).val := fun x hx => (Finset.mem_filter.mp hx).2
  obtain ⟨hkey_inj, hrev_iff⟩ := blockMove_cost_le hmin C A D hA_le hD_gt
  let key : Fin n → ℕ := fun x =>
    (if x ∈ D then 1 else if x ∈ A then 2 else if (π x).val ≤ C then 0 else 3) * n + (π x).val
  let π' := rankOfKey key
  have hπ'_inj : Function.Injective π' := rankOfKey_inj hkey_inj
  have hle_phi : phiLex G π ≤ phiLex G π' := phiLex_le_of_key hmin hkey_inj
  -- Helper: classify every reversed edge (x → y in π, y → x in π')
  have hrev_class : ∀ x y, G.Adj x y → π x < π y → π' y < π' x →
      (isF G π x ∧ isB G π y) ∨
      (isForbEdgeF G π u x y ∧ x = u ∧ isF G π y ∧ (fwdSet G π y).card = 4 ∧
        (bwdSet G π y).card = 1 ∧ (π y).val ≤ C ∧ y ∉ A) ∨
      (isForbEdgeF G (revOrder π) v y x ∧ y = v ∧ isB G π x ∧ (bwdSet G π x).card = 4 ∧
        (fwdSet G π x).card = 1 ∧ C < (π x).val ∧ x ∉ D) ∨
      (isF G π x ∧ x ∈ A ∧ isM G π y ∧ (π y).val = C ∧ C = mF G π u ∧
        (fwdSet G π y).card ≤ 2) := by
    intro x y hxy hlt hrev
    have hcase := (hrev_iff x y).mp ⟨hlt, hrev⟩
    rcases hcase with ⟨hxA, hyD⟩ | ⟨hxA, hy_notA, hyC, _⟩ | ⟨hyD, hx_notD, hxC, _⟩
    · left
      have hxF : isF G π x := reachF_mem_isF hu (Finset.mem_filter.mp hxA).1
      have hv' : isF G (revOrder π) v := by simp only [isF, revOrder_fwd]; exact hv
      have hyB : isB G π y := by
        have := reachF_mem_isF hv' (Finset.mem_filter.mp hyD).1
        simp only [isF, revOrder_fwd] at this; exact this
      exact ⟨hxF, hyB⟩
    · have hxr := (Finset.mem_filter.mp hxA).1
      have hxF : isF G π x := reachF_mem_isF hu hxr
      by_cases hyB : isB G π y
      · exact Or.inl ⟨hxF, hyB⟩
      · by_cases hyF : isF G π y
        · -- Must be forbidden edge u -> a1(u)
          have hforb : isForbEdgeF G π u x y := by
            by_contra hnf
            have hstep : stepF G π u x y := ⟨hxF, hyF, hxy, hlt, hnf⟩
            have hyr : y ∈ reachF G π u :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxr).2.tail hstep⟩
            exact hy_notA (Finset.mem_filter.mpr ⟨hyr, hyC⟩)
          have hu5 : (fwdSet G π u).card = 5 := hforb.2.1
          obtain ⟨a1, ha1, _, _, _, _, _, _, hmin1, _, ha1_deg, _, _, _⟩ := lemma_P1 hdeg hmin hu5
          have hy_in_fwd : y ∈ fwdSet G π u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hforb.1 ▸ hxy, hforb.1 ▸ hlt⟩
          have hya1 : y = a1 := hmin.1 (le_antisymm (hforb.2.2 a1 ha1) (hmin1 y hy_in_fwd))
          subst hya1
          exact Or.inr (Or.inl ⟨hforb, hforb.1, hyF, ha1_deg.1, ha1_deg.2, hyC, hy_notA⟩)
        · -- y ∈ M
          have hyM : isM G π y := by simp only [isF, isB, isM] at hyF hyB ⊢; omega
          have hnf : ¬ isForbEdgeF G π u x y := by
            rintro ⟨hxu, hu5, hmin_y⟩
            rw [hxu] at hxy hlt
            obtain ⟨a1, ha1, _, _, _, _, _, _, hmin1, _, ha1_deg, _, _, _⟩ := lemma_P1 hdeg hmin hu5
            have hy_in_fwd : y ∈ fwdSet G π u :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hlt⟩
            have hya1 : y = a1 := hmin.1 (le_antisymm (hmin_y a1 ha1) (hmin1 y hy_in_fwd))
            subst hya1; simp only [isM] at hyM; omega
          have hy_ex : y ∈ exitsMF G π u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyM, x, hxr, hxy, hlt, hnf⟩
          have hmF_le : mF G π u ≤ (π y).val := (mF_spec hdeg hmin hu).2.1 y hy_ex
          rcases hC_F with hClt | ⟨m, _, hmC, hCmF, hmf2⟩
          · omega
          · have hym : y = m := hmin.1 (Fin.ext (by omega))
            subst hym
            exact Or.inr (Or.inr (Or.inr ⟨hxF, hxA, hyM, hmC, hCmF, hmf2⟩))
    · have hyr := (Finset.mem_filter.mp hyD).1
      have hv' : isF G (revOrder π) v := by simp only [isF, revOrder_fwd]; exact hv
      have hyB' : isF G (revOrder π) y := reachF_mem_isF hv' hyr
      have hyB : isB G π y := by simp only [isF, revOrder_fwd] at hyB'; exact hyB'
      by_cases hxF : isF G π x
      · exact Or.inl ⟨hxF, hyB⟩
      · by_cases hxB : isB G π x
        · have hxB' : isF G (revOrder π) x := by simp only [isF, revOrder_fwd]; exact hxB
          have hforb : isForbEdgeF G (revOrder π) v y x := by
            by_contra hnf
            have hlt_rev : revOrder π y < revOrder π x := (revOrder_lt_iff π y x).mpr hlt
            have hstep : stepF G (revOrder π) v y x := ⟨hyB', hxB', hxy.symm, hlt_rev, hnf⟩
            have hxr' : x ∈ reachF G (revOrder π) v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyr).2.tail hstep⟩
            exact hx_notD (Finset.mem_filter.mpr ⟨hxr', hxC⟩)
          have hv5 : (fwdSet G (revOrder π) v).card = 5 := hforb.2.1
          obtain ⟨b1, hb1, _, _, _, _, _, _, hmin1, _, hb1_deg, _, _, _⟩ :=
            lemma_P1 hdeg (isMinLex_revOrder hmin) hv5
          have hlt_rev : revOrder π v < revOrder π x :=
            (revOrder_lt_iff π v x).mpr (hforb.1 ▸ hlt)
          have hx_in_fwd : x ∈ fwdSet G (revOrder π) v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hforb.1 ▸ hxy.symm, hlt_rev⟩
          have hxb1 : x = b1 :=
            revOrder_inj hmin.1 (le_antisymm (hforb.2.2 b1 hb1) (hmin1 x hx_in_fwd))
          subst hxb1
          rw [revOrder_fwd, revOrder_bwd] at hb1_deg
          exact Or.inr (Or.inr (Or.inl ⟨hforb, hforb.1, hxB, hb1_deg.1, hb1_deg.2, hxC, hx_notD⟩))
        · -- x ∈ M: impossible since π x > C ≥ mB(v)
          have hxM : isM G π x := by simp only [isF, isB, isM] at hxF hxB ⊢; omega
          have hxM' : isM G (revOrder π) x := by
            simp only [isM, revOrder_fwd, revOrder_bwd] at hxM ⊢; exact ⟨hxM.2, hxM.1⟩
          have hlt_rev : revOrder π y < revOrder π x := (revOrder_lt_iff π y x).mpr hlt
          have hnf : ¬ isForbEdgeF G (revOrder π) v y x := by
            rintro ⟨hyv, hv5, hmin_x⟩
            rw [hyv] at hxy hlt_rev
            obtain ⟨b1, hb1, _, _, _, _, _, _, hmin1, _, hb1_deg, _, _, _⟩ :=
              lemma_P1 hdeg (isMinLex_revOrder hmin) hv5
            have hx_in_fwd : x ∈ fwdSet G (revOrder π) v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, hlt_rev⟩
            have hxb1 : x = b1 :=
              revOrder_inj hmin.1 (le_antisymm (hmin_x b1 hb1) (hmin1 x hx_in_fwd))
            subst hxb1; simp only [isM] at hxM'; omega
          have hx_ex : x ∈ exitsMF G (revOrder π) v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxM', y, hyr, hxy.symm, hlt_rev, hnf⟩
          have hle_mB : (π x).val ≤ mB G π v := (mB_spec hdeg hmin hv).2.1 x hx_ex
          omega
  -- Helper: u ∈ A and v ∈ D, so u → v reverses!
  have huA : u ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩, huC⟩
  have hvD : v ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩, hvC⟩
  have huv_rev : π' v < π' u := ((hrev_iff u v).mpr (Or.inl ⟨huA, hvD⟩)).2
  -- Define signed vertex cost change `dc x : ℤ`
  let dc : Fin n → ℤ := fun x => (vCost G π' x : ℤ) - (vCost G π x : ℤ)
  have hsum_nonneg : 0 ≤ ∑ x : Fin n, dc x := by
    simp only [dc, Finset.sum_sub_distrib, ← Nat.cast_sum]
    change (0 : ℤ) ≤ (phiLex G π' : ℤ) - (phiLex G π : ℤ)
    omega
  -- Define per-vertex reversed edge sets
  let revOut : Fin n → Finset (Fin n) := revOutSet G π π'
  let revIn : Fin n → Finset (Fin n) := revInSet G π π'
  -- Helper: forbidden edge endpoint a1 (if u ∈ F5 and u → a1 reverses) and b1 (if v ∈ B5)
  let revFB_out : Fin n → Finset (Fin n) := fun x => (revOut x).filter (fun y => isB G π y)
  let revFB_in : Fin n → Finset (Fin n) := fun y => (revIn y).filter (fun x => isF G π x)
  -- Key: no vertex in B has revOut ≠ ∅ except possibly b1(v) (1 edge b1 → v)!
  -- And no vertex in F has revIn ≠ ∅ except possibly a1(u) (1 edge u → a1)!
  -- And any M vertex has revOut = ∅, and revIn ≠ ∅ ONLY for the unique m with π m = C!
  have hFB_out_le2 : ∀ p, isF G π p → (revFB_out p).card ≤ 2 := by
    intro p hpF
    have hsub : revFB_out p ⊆ (fwdSet G π p).filter (fun w => 4 ≤ (bwdSet G π w).card) := by
      intro w hw
      have h1 := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
    have hdegp := fwd_add_bwd_eq_deg G hmin.1 p; have hdp := hdeg p
    simp only [isF] at hpF
    have hp45 : (fwdSet G π p).card = 4 ∨ (fwdSet G π p).card = 5 := by omega
    rcases hp45 with hp4 | hp5
    · obtain ⟨_, _, _, _, _, _, _, hle2⟩ := lemma_P2 hdeg hmin hp4
      exact (Finset.card_le_card hsub).trans hle2
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hle2⟩ := lemma_P1 hdeg hmin hp5
      exact (Finset.card_le_card hsub).trans hle2
  have hFB_in_le2 : ∀ q, isB G π q → (revFB_in q).card ≤ 2 := by
    intro q hqB
    have hsub : revFB_in q ⊆ (bwdSet G π q).filter (fun w => 4 ≤ (fwdSet G π w).card) := by
      intro w hw
      have h1 := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
    have hdegq := fwd_add_bwd_eq_deg G hmin.1 q; have hdq := hdeg q
    simp only [isB] at hqB
    have hq45 : (bwdSet G π q).card = 4 ∨ (bwdSet G π q).card = 5 := by omega
    rcases hq45 with hq4 | hq5
    · obtain ⟨_, _, _, _, _, _, _, hle2⟩ := lemma_P2 hdeg (isMinLex_revOrder hmin)
        (by rw [revOrder_fwd]; exact hq4)
      simp only [revOrder_fwd, revOrder_bwd] at hle2
      exact (Finset.card_le_card hsub).trans hle2
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hle2⟩ := lemma_P1 hdeg (isMinLex_revOrder hmin)
        (by rw [revOrder_fwd]; exact hq5)
      simp only [revOrder_fwd, revOrder_bwd] at hle2
      exact (Finset.card_le_card hsub).trans hle2
  -- Charge every vertex `x` by an amortized credit function `cred : Fin n → ℤ`:
  -- Every F-vertex `p` gets `cred p := dc p`, transferring `+4` from `a1(u)` to `u` if u→a1 rev;
  -- Every B-vertex `q` gets `cred q := dc q`, transferring `+4` from `b1(v)` to `v` if b1→v rev;
  -- Actually even simpler: bound `dc` directly by summing over `F`, `B`, `M`!
  -- Check that `a1_rev` (if any) has unique revIn = {u} and revOut = ∅, so `dc a1 = 4`,
  -- and `b1_rev` (if any) has unique revOut = {v} and revIn = ∅, so `dc b1 = 4`.
  let isA1Rev : Fin n → Prop := fun y => y ∈ revOut u ∧ isForbEdgeF G π u u y
  let isB1Rev : Fin n → Prop := fun x => x ∈ revIn v ∧ isForbEdgeF G (revOrder π) v v x
  -- Transfer potential `tr x : ℤ` with `∑ x, tr x = 0`:
  -- subtracts 4 from y if isA1Rev y and adds 4 to u; same for isB1Rev x and v!
  let trA : Fin n → ℤ := fun x =>
    (if x = u then 4 * ((Finset.univ.filter isA1Rev).card : ℤ) else 0) -
    (if isA1Rev x then 4 else 0)
  let trB : Fin n → ℤ := fun x =>
    (if x = v then 4 * ((Finset.univ.filter isB1Rev).card : ℤ) else 0) -
    (if isB1Rev x then 4 else 0)
  have hsum_trA : ∑ x : Fin n, trA x = 0 := by
    simp only [trA, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have : ∑ x : Fin n, (if isA1Rev x then (4 : ℤ) else 0) =
        4 * ((Finset.univ.filter isA1Rev).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    omega
  have hsum_trB : ∑ x : Fin n, trB x = 0 := by
    simp only [trB, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have : ∑ x : Fin n, (if isB1Rev x then (4 : ℤ) else 0) =
        4 * ((Finset.univ.filter isB1Rev).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    omega
  have hA1_card_le1 : (Finset.univ.filter isA1Rev).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y1 hy1 y2 hy2
    have h1 := (Finset.mem_filter.mp hy1).2
    have h2 := (Finset.mem_filter.mp hy2).2
    have hy1f : y1 ∈ fwdSet G π u := (Finset.mem_filter.mp h1.1).1
    have hy2f : y2 ∈ fwdSet G π u := (Finset.mem_filter.mp h2.1).1
    exact hmin.1 (le_antisymm (h1.2.2.2 y2 hy2f) (h2.2.2.2 y1 hy1f))
  have hB1_card_le1 : (Finset.univ.filter isB1Rev).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x1 hx1 x2 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    have hx1f : x1 ∈ fwdSet G (revOrder π) v := by
      rw [revOrder_fwd]; exact (Finset.mem_filter.mp h1.1).1
    have hx2f : x2 ∈ fwdSet G (revOrder π) v := by
      rw [revOrder_fwd]; exact (Finset.mem_filter.mp h2.1).1
    exact revOrder_inj hmin.1 (le_antisymm (h1.2.2.2 x2 hx2f) (h2.2.2.2 x1 hx1f))
  -- Define adjusted vertex contribution `adj_dc x := dc x + trA x + trB x`
  -- Since ∑ trA = ∑ trB = 0, we have `0 ≤ ∑ x, adj_dc x`!
  let adj_dc : Fin n → ℤ := fun x => dc x + trA x + trB x
  have hsum_adj : 0 ≤ ∑ x : Fin n, adj_dc x := by
    simp only [adj_dc, Finset.sum_add_distrib, hsum_trA, hsum_trB, add_zero]
    exact hsum_nonneg
  -- Bound `adj_dc` on M-vertices, B-vertices, and F-vertices!
  -- Step A: For every `x ∈ B`:
  --   * if `isB1Rev x`: `revIn x = ∅`, `revOut x = {v}`, so `dc x = 4, trB x = -4, adj_dc x = 0`!
  --   * else `revOut x = ∅`, and `revIn x` consists of `revFB_in x` plus (if `x = v`) `isB1Rev`!
  --     So `adj_dc x ≤ if 1 ≤ (revFB_in x).card then -3 else 0`!
  have hB_bound : ∀ q, isB G π q →
      adj_dc q ≤ (if 1 ≤ (revFB_in q).card then -3 else 0) := by
    intro q hqB
    have hq_notF : ¬ isF G π q := fun hf => isF_not_isB hdeg hmin.1 hf hqB
    have hq_ne_u : q ≠ u := fun h => hq_notF (h ▸ hu)
    have hq_notA1 : ¬ isA1Rev q := by
      rintro ⟨hmem, hforb⟩
      have h1 := (Finset.mem_filter.mp hmem).1
      have h2 := (Finset.mem_filter.mp h1).2
      have h3 := (Finset.mem_filter.mp hmem).2
      rcases hrev_class u q h2.1 h2.2 h3 with
        ⟨_, _⟩ | ⟨_, _, hqF, _, _, _, _⟩ | ⟨_, _, huB, _, _, _, _⟩ | ⟨_, _, hqM, _, _, _⟩
      · have hu5 := hforb.2.1
        obtain ⟨a1, ha1, _, _, _, _, _, _, hmin1, _, ha1_deg, _, _, _⟩ := lemma_P1 hdeg hmin hu5
        have hqa1 : q = a1 := hmin.1 (le_antisymm (hforb.2.2 a1 ha1) (hmin1 q h1))
        subst hqa1; simp only [isB] at hqB; omega
      · exact hq_notF hqF
      · exact isF_not_isB hdeg hmin.1 hu huB
      · simp only [isB, isM] at hqB hqM; omega
    have htrA_q : trA q = 0 := by simp [trA, hq_ne_u, hq_notA1]
    have hcd := card_fwd_bwd_after_rev G hmin.1 hπ'_inj q
    by_cases hqB1 : isB1Rev q
    · -- q is b1(v): revOut q = {v}, revIn q = ∅, revFB_in q = ∅
      have hqv_mem := (Finset.mem_filter.mp hqB1.1).1
      have hqv_props := (Finset.mem_filter.mp hqv_mem).2
      have hqv_rev := (Finset.mem_filter.mp hqB1.1).2
      have hq_ne_v : q ≠ v := hqv_props.1.ne.symm
      have hq_deg : (bwdSet G π q).card = 4 ∧ (fwdSet G π q).card = 1 := by
        rcases hrev_class q v hqv_props.1.symm hqv_props.2 hqv_rev with
          ⟨hqF, _⟩ | ⟨_, hqu, _, _, _, _, _⟩ | ⟨_, _, _, h4, h1, _, _⟩ | ⟨hqF, _, _, _, _, _⟩
        · exact False.elim (hq_notF hqF)
        · exact False.elim (hq_ne_u hqu)
        · exact ⟨h4, h1⟩
        · exact False.elim (hq_notF hqF)
      have hrevIn_empty : revIn q = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx1).2
        have hx3 := (Finset.mem_filter.mp hx).2
        -- Check x → q reversed: q ∉ D (since b1 ∈ R0), and q ∈ B!
        have hq_notD : q ∉ D := by
          rcases hrev_class q v hqv_props.1.symm hqv_props.2 hqv_rev with
            ⟨hqF, _⟩ | ⟨_, hqu, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hnd⟩ | ⟨hqF, _, _, _, _, _⟩
          · exact False.elim (hq_notF hqF)
          · exact False.elim (hq_ne_u hqu)
          · exact hnd
          · exact False.elim (hq_notF hqF)
        have hq_gtC : C < (π q).val := by
          rcases hrev_class q v hqv_props.1.symm hqv_props.2 hqv_rev with
            ⟨hqF, _⟩ | ⟨_, hqu, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hgt, _⟩ | ⟨hqF, _, _, _, _, _⟩
          · exact False.elim (hq_notF hqF)
          · exact False.elim (hq_ne_u hqu)
          · exact hgt
          · exact False.elim (hq_notF hqF)
        have hq_notA : q ∉ A := fun h => by have := hA_le q h; omega
        have hcase := (hrev_iff x q).mp ⟨hx2.2, hx3⟩
        rcases hcase with ⟨_, hqD⟩ | ⟨_, _, hqle, _⟩ | ⟨hqD, _, _, _⟩
        · exact hq_notD hqD
        · omega
        · exact hq_notD hqD
      have hrevOut_eq : revOut q = {v} := by
        have hv_in : v ∈ revOut q :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hqv_props.1.symm, hqv_props.2⟩, hqv_rev⟩
        have hsub : revOut q ⊆ fwdSet G π q := Finset.filter_subset _ _
        have hc_le : (revOut q).card ≤ 1 := (Finset.card_le_card hsub).trans hq_deg.2.le
        have hc_ge : 1 ≤ (revOut q).card := Finset.card_pos.mpr ⟨v, hv_in⟩
        have heq1 : (revOut q).card = 1 := by omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp heq1
        rw [hy] at hv_in ⊢
        rw [Finset.mem_singleton] at hv_in
        rw [hv_in]
      have hfb0 : (revFB_in q).card = 0 := by
        simp [revFB_in, hrevIn_empty]
      have hdc_q : dc q = 4 := by
        simp only [dc, vCost, hcd.1, hcd.2]
        change ((degCost ((fwdSet G π q).card - (revOut q).card + (revIn q).card) +
            degCost ((bwdSet G π q).card - (revIn q).card + (revOut q).card) : ℕ) : ℤ) -
            ((degCost (fwdSet G π q).card + degCost (bwdSet G π q).card : ℕ) : ℤ) = 4
        rw [hrevIn_empty, hrevOut_eq, Finset.card_empty, Finset.card_singleton,
            hq_deg.1, hq_deg.2]
        norm_num [degCost]
      have htrB_q : trB q = -4 := by simp [trB, hq_ne_v, hqB1]
      simp only [adj_dc, hdc_q, htrA_q, htrB_q, hfb0]
      omega
    · -- q is NOT b1(v): revOut q = ∅!
      have hrevOut_empty : revOut q = ∅ := by
        ext y; simp only [Finset.notMem_empty, iff_false]
        intro hy
        have hy1 := (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy1).2
        have hy3 := (Finset.mem_filter.mp hy).2
        rcases hrev_class q y hy2.1 hy2.2 hy3 with
          ⟨hqF, _⟩ | ⟨_, hqu, _, _, _, _, _⟩ | ⟨hforb, rfl, _, _, _, _, _⟩ | ⟨hqF, _, _, _, _, _⟩
        · exact hq_notF hqF
        · exact hq_ne_u hqu
        · exact hqB1 ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2.1.symm, hy2.2⟩, hy3⟩, hforb⟩
        · exact hq_notF hqF
      -- Classify revIn q: every x ∈ revIn q is either in revFB_in q OR (q = v ∧ isB1Rev x)
      have hrevIn_sub :
          revIn q ⊆ revFB_in q ∪ (if q = v then Finset.univ.filter isB1Rev else ∅) := by
        intro x hx
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx1).2
        have hx3 := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_union, revFB_in, Finset.mem_filter]
        rcases hrev_class x q hx2.1.symm hx2.2 hx3 with
          ⟨hxF, _⟩ | ⟨_, _, hqF, _, _, _, _⟩ | ⟨hforb, rfl, _, _, _, _, _⟩ | ⟨_, _, hqM, _, _, _⟩
        · exact Or.inl ⟨hx, hxF⟩
        · exact False.elim (hq_notF hqF)
        · right; simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hx, hforb⟩
        · simp only [isB, isM] at hqB hqM; omega
      have hrevIn_sup :
          revFB_in q ∪ (if q = v then Finset.univ.filter isB1Rev else ∅) ⊆ revIn q := by
        intro x hx
        simp only [Finset.mem_union] at hx
        rcases hx with hx1 | hx2
        · exact (Finset.mem_filter.mp hx1).1
        · split_ifs at hx2 with hqv
          · subst hqv; exact (Finset.mem_filter.mp hx2).2.1
          · simp at hx2
      have hrevIn_eq : revIn q = revFB_in q ∪ (if q = v then Finset.univ.filter isB1Rev else ∅) :=
        Finset.Subset.antisymm hrevIn_sub hrevIn_sup
      have hdisj : Disjoint (revFB_in q) (if q = v then Finset.univ.filter isB1Rev else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hxF : isF G π x := (Finset.mem_filter.mp hx1).2
        split_ifs at hx2 with hqv
        · subst hqv
          have hxB1 := (Finset.mem_filter.mp hx2).2
          have hx1' := (Finset.mem_filter.mp hxB1.1).1
          have hx2' := (Finset.mem_filter.mp hx1').2
          have hx3' := (Finset.mem_filter.mp hxB1.1).2
          have hv5 := hxB1.2.2.1
          obtain ⟨b1, hb1, _, _, _, _, _, _, hmin1, _, hb1_deg, _, _, _⟩ :=
            lemma_P1 hdeg (isMinLex_revOrder hmin) hv5
          have hxb1 : x = b1 := revOrder_inj hmin.1
            (le_antisymm (hxB1.2.2.2 b1 hb1) (hmin1 x (by rw [revOrder_fwd]; exact hx1')))
          subst hxb1
          rw [revOrder_fwd] at hb1_deg
          exact isF_not_isB hdeg hmin.1 hxF (by simp only [isB]; omega)
        · simp at hx2
      have hcard_in : (revIn q).card = (revFB_in q).card +
          (if q = v then (Finset.univ.filter isB1Rev).card else 0) := by
        rw [hrevIn_eq, Finset.card_union_of_disjoint hdisj]
        split_ifs <;> simp
      have hfb_le2 := hFB_in_le2 q hqB
      have hdeg_q := fwd_add_bwd_eq_deg G hmin.1 q; have hd_q := hdeg q
      have hsub_bwd : revIn q ⊆ bwdSet G π q := Finset.filter_subset _ _
      have hin_le_bwd : (revIn q).card ≤ (bwdSet G π q).card := Finset.card_le_card hsub_bwd
      have htrB_q : trB q = if q = v then 4 * ((Finset.univ.filter isB1Rev).card : ℤ) else 0 := by
        simp [trB, hqB1]
      have hB1_zero_if_b4 : (bwdSet G π q).card = 4 → q = v →
          (Finset.univ.filter isB1Rev).card = 0 := by
        intro hq4 hqv; subst hqv
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hxB1
        have := hxB1.2.2.1; rw [revOrder_fwd] at this; omega
      simp only [adj_dc, dc, vCost, hcd.1, hcd.2, htrA_q, htrB_q]
      change ((degCost ((fwdSet G π q).card - (revOut q).card + (revIn q).card) +
          degCost ((bwdSet G π q).card - (revIn q).card + (revOut q).card) : ℕ) : ℤ) -
          ((degCost (fwdSet G π q).card + degCost (bwdSet G π q).card : ℕ) : ℤ) + 0 +
          (if q = v then 4 * ((Finset.univ.filter isB1Rev).card : ℤ) else 0) ≤ _
      rw [hrevOut_empty, Finset.card_empty, Nat.sub_zero, add_zero, hcard_in, Nat.cast_add,
          Nat.cast_add, add_zero]
      have hdeg_sum : (fwdSet G π q).card + (bwdSet G π q).card ≤ 5 := by omega
      by_cases hqv : q = v
      · simp only [hqv, ↓reduceIte]
        have hb4 : (bwdSet G π v).card = 4 → (Finset.univ.filter isB1Rev).card = 0 :=
          fun h => hB1_zero_if_b4 (hqv ▸ h) hqv
        exact vCost_B_table (hqv ▸ hdeg_sum) (hqv ▸ hqB) (hqv ▸ hfb_le2) hB1_card_le1 hb4
      · simp only [hqv, ↓reduceIte, add_zero]
        have h := vCost_B_table hdeg_sum hqB hfb_le2 (Nat.zero_le 1) (fun _ => rfl)
        simpa using h
  -- Step B: For every `p ∈ F`:
  --   * if `isA1Rev p`: `dc p = 4`, `trA p = -4`, `adj_dc p = 0`.
  --   * else: `revIn p = ∅`, and `revOut p` has `revFB_out p`, possibly `m` (≤ 1, if C = mF),
  --     and possibly `a1` (at most 1, only if `p = u` and `u ∈ F5`).
  --   In ALL cases `adj_dc p ≤ 0`, AND:
  --     if `p ∈ revIn m` (so `r_m = 1`), then `adj_dc p ≤ -3 ∨ (revFB_out p).card = 2`!
  --     if `hC_F` is Case 4.1 (no `m` edge), then `adj_dc u ≤ -3`!
  let revM_set : Finset (Fin n) :=
    Finset.univ.filter (fun p => ∃ m ∈ revOut p, isM G π m)
  have hF_bound : ∀ p, isF G π p →
      adj_dc p ≤ 0 ∧
      (p ∉ revM_set → p = u → adj_dc p ≤ -3) ∧
      (p ∈ revM_set → adj_dc p ≤ -3 ∨ (revFB_out p).card = 2) := by
    intro p hpF
    have hp_notB : ¬ isB G π p := isF_not_isB hdeg hmin.1 hpF
    have hp_ne_v : p ≠ v := fun h => hp_notB (h ▸ hv)
    have hp_notB1 : ¬ isB1Rev p := by
      rintro ⟨hmem, hforb⟩
      have h1 := (Finset.mem_filter.mp hmem).1
      have hv5 := hforb.2.1
      obtain ⟨b1, hb1, _, _, _, _, _, _, hmin1, _, hb1_deg, _, _, _⟩ :=
        lemma_P1 hdeg (isMinLex_revOrder hmin) hv5
      have hpb1 : p = b1 := revOrder_inj hmin.1
        (le_antisymm (hforb.2.2 b1 hb1) (hmin1 p (by rw [revOrder_fwd]; exact h1)))
      subst hpb1; rw [revOrder_fwd] at hb1_deg
      exact hp_notB (by simp only [isB]; omega)
    have htrB_p : trB p = 0 := by simp [trB, hp_ne_v, hp_notB1]
    have hcd := card_fwd_bwd_after_rev G hmin.1 hπ'_inj p
    by_cases hpA1 : isA1Rev p
    · -- p is a1(u): revIn p = {u}, revOut p = ∅
      have hup_mem := (Finset.mem_filter.mp hpA1.1).1
      have hup_props := (Finset.mem_filter.mp hup_mem).2
      have hup_rev := (Finset.mem_filter.mp hpA1.1).2
      have hp_ne_u : p ≠ u := hup_props.1.ne.symm
      have hp_deg : (fwdSet G π p).card = 4 ∧ (bwdSet G π p).card = 1 ∧
          (π p).val ≤ C ∧ p ∉ A := by
        rcases hrev_class u p hup_props.1 hup_props.2 hup_rev with
          ⟨_, hpB⟩ | ⟨_, _, _, h4, h1, hle, hna⟩ | ⟨_, hpv, _, _, _, _, _⟩ | ⟨_, _, hpM, _, _, _⟩
        · exact False.elim (hp_notB hpB)
        · exact ⟨h4, h1, hle, hna⟩
        · exact False.elim (hp_ne_v hpv)
        · simp only [isF, isM] at hpF hpM; omega
      have hrevOut_empty : revOut p = ∅ := by
        ext y; simp only [Finset.notMem_empty, iff_false]
        intro hy
        have hy1 := (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy1).2
        have hy3 := (Finset.mem_filter.mp hy).2
        have hcase := (hrev_iff p y).mp ⟨hy2.2, hy3⟩
        rcases hcase with ⟨hpA, _⟩ | ⟨hpA, _, _, _⟩ | ⟨_, _, hgt, _⟩
        · exact hp_deg.2.2.2 hpA
        · exact hp_deg.2.2.2 hpA
        · omega
      have hrevIn_eq : revIn p = {u} := by
        have hu_in : u ∈ revIn p :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hup_props.1.symm, hup_props.2⟩, hup_rev⟩
        have hsub : revIn p ⊆ bwdSet G π p := Finset.filter_subset _ _
        have hc1 : (revIn p).card = 1 := by
          have := Finset.card_le_card hsub; have := Finset.card_pos.mpr ⟨u, hu_in⟩; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
        rw [hx] at hu_in ⊢; rw [Finset.mem_singleton] at hu_in; rw [hu_in]
      have hp_not_revM : p ∉ revM_set := by
        simp [revM_set, hrevOut_empty]
      have hdc_p : dc p = 4 := by
        simp only [dc, vCost, hcd.1, hcd.2]
        change ((degCost ((fwdSet G π p).card - (revOut p).card + (revIn p).card) +
            degCost ((bwdSet G π p).card - (revIn p).card + (revOut p).card) : ℕ) : ℤ) -
            ((degCost (fwdSet G π p).card + degCost (bwdSet G π p).card : ℕ) : ℤ) = 4
        rw [hrevOut_empty, hrevIn_eq, Finset.card_empty, Finset.card_singleton,
            hp_deg.1, hp_deg.2.1]
        norm_num [degCost]
      have htrA_p : trA p = -4 := by simp [trA, hp_ne_u, hpA1]
      refine ⟨?_, fun _ hpu => absurd hpu hp_ne_u, fun h => absurd h hp_not_revM⟩
      simp only [adj_dc, hdc_p, htrA_p, htrB_p]; omega
    · -- p is NOT a1(u): revIn p = ∅!
      have hrevIn_empty : revIn p = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx1).2
        have hx3 := (Finset.mem_filter.mp hx).2
        rcases hrev_class x p hx2.1.symm hx2.2 hx3 with
          ⟨_, hpB⟩ | ⟨hforb, rfl, _, _, _, _, _⟩ | ⟨_, hpv, _, _, _, _, _⟩ | ⟨_, _, hpM, _, _, _⟩
        · exact hp_notB hpB
        · exact hpA1 ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2.1.symm, hx2.2⟩, hx3⟩, hforb⟩
        · exact hp_ne_v hpv
        · simp only [isF, isM] at hpF hpM; omega
      let revM_at_p := (revOut p).filter (fun y => isM G π y)
      let revA1_at_p := if p = u then Finset.univ.filter isA1Rev else ∅
      have hrevOut_eq : revOut p = (revFB_out p ∪ revM_at_p) ∪ revA1_at_p := by
        ext y
        simp only [Finset.mem_union, revFB_out, revM_at_p, revA1_at_p, Finset.mem_filter]
        constructor
        · intro hy
          have hy1 := (Finset.mem_filter.mp hy).1
          have hy2 := (Finset.mem_filter.mp hy1).2
          have hy3 := (Finset.mem_filter.mp hy).2
          rcases hrev_class p y hy2.1 hy2.2 hy3 with
            ⟨_, hyB⟩ | ⟨hforb, rfl, _, _, _, _, _⟩ | ⟨_, _, hpB, _, _, _, _⟩ | ⟨_, _, hyM, _, _, _⟩
          · exact Or.inl (Or.inl ⟨hy, hyB⟩)
          · right; simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hy, hforb⟩
          · exact False.elim (hp_notB hpB)
          · exact Or.inl (Or.inr ⟨hy, hyM⟩)
        · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | hy)
          · exact hy
          · exact hy
          · split_ifs at hy with hpu
            · subst hpu; exact (Finset.mem_filter.mp hy).2.1
            · simp at hy
      have hd_BM : Disjoint (revFB_out p) revM_at_p := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have h1 := (Finset.mem_filter.mp hy1).2
        have h2 := (Finset.mem_filter.mp hy2).2
        simp only [isB, isM] at h1 h2; omega
      have hd_BMA : Disjoint (revFB_out p ∪ revM_at_p) revA1_at_p := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        simp only [revA1_at_p] at hy2
        split_ifs at hy2 with hpu
        · subst hpu
          have hyA1 := (Finset.mem_filter.mp hy2).2
          have hy1' := (Finset.mem_filter.mp hyA1.1).1
          have hu5 := hyA1.2.2.1
          obtain ⟨a1, ha1, _, _, _, _, _, _, hmin1, _, ha1_deg, _, _, _⟩ := lemma_P1 hdeg hmin hu5
          have hya1 : y = a1 := hmin.1 (le_antisymm (hyA1.2.2.2 a1 ha1) (hmin1 y hy1'))
          subst hya1
          rcases Finset.mem_union.mp hy1 with h1 | h2
          · have hB : isB G π y := (Finset.mem_filter.mp h1).2
            simp only [isB] at hB; omega
          · have hM : isM G π y := (Finset.mem_filter.mp h2).2
            simp only [isM] at hM; omega
        · simp at hy2
      have hrevM_le1 : revM_at_p.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro y1 hy1 y2 hy2
        have h1m := (Finset.mem_filter.mp hy1).1
        have h2m := (Finset.mem_filter.mp hy2).1
        have h1_p := (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).2
        have h2_p := (Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1).2
        have h1_r := (Finset.mem_filter.mp h1m).2
        have h2_r := (Finset.mem_filter.mp h2m).2
        have hy1M := (Finset.mem_filter.mp hy1).2
        have hy2M := (Finset.mem_filter.mp hy2).2
        have hc1 : (π y1).val = C := by
          rcases hrev_class p y1 h1_p.1 h1_p.2 h1_r with
            ⟨_, hB⟩ | ⟨_, _, hF, _, _, _, _⟩ | ⟨_, _, hpB, _, _, _, _⟩ | ⟨_, _, _, heq, _, _⟩
          · simp only [isB, isM] at hB hy1M; omega
          · simp only [isF, isM] at hF hy1M; omega
          · exact False.elim (hp_notB hpB)
          · exact heq
        have hc2 : (π y2).val = C := by
          rcases hrev_class p y2 h2_p.1 h2_p.2 h2_r with
            ⟨_, hB⟩ | ⟨_, _, hF, _, _, _, _⟩ | ⟨_, _, hpB, _, _, _, _⟩ | ⟨_, _, _, heq, _, _⟩
          · simp only [isB, isM] at hB hy2M; omega
          · simp only [isF, isM] at hF hy2M; omega
          · exact False.elim (hp_notB hpB)
          · exact heq
        exact hmin.1 (Fin.ext (hc1.trans hc2.symm))
      have hcard_out : (revOut p).card = (revFB_out p).card + revM_at_p.card +
          (if p = u then (Finset.univ.filter isA1Rev).card else 0) := by
        rw [hrevOut_eq, Finset.card_union_of_disjoint hd_BMA, Finset.card_union_of_disjoint hd_BM]
        congr 1; simp only [revA1_at_p]; split_ifs <;> simp
      have hfb_le2 := hFB_out_le2 p hpF
      have hdeg_p := fwd_add_bwd_eq_deg G hmin.1 p; have hd_p := hdeg p
      have hout_le : (revOut p).card ≤ (fwdSet G π p).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have htrA_p : trA p = if p = u then 4 * ((Finset.univ.filter isA1Rev).card : ℤ) else 0 := by
        simp [trA, hpA1]
      have hA1_zero_if_f4 : (fwdSet G π p).card = 4 → p = u →
          (Finset.univ.filter isA1Rev).card = 0 := by
        intro hp4 hpu; subst hpu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hyA1; have := hyA1.2.2.1; omega
      have hu_fb_ge1 : p = u → 1 ≤ (revFB_out p).card := by
        intro hpu; subst hpu
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, huv_lt⟩, huv_rev⟩, hv⟩⟩
      have hrevM_iff : p ∈ revM_set ↔ 1 ≤ revM_at_p.card := by
        rw [show (1 ≤ revM_at_p.card) ↔ revM_at_p.Nonempty from Finset.card_pos]
        simp [revM_set, revM_at_p, Finset.Nonempty]
      simp only [adj_dc, dc, vCost, hcd.1, hcd.2, htrA_p, htrB_p, hrevM_iff]
      have hdeg_sum : (fwdSet G π p).card + (bwdSet G π p).card ≤ 5 := by omega
      have hval_eq :
          ((degCost ((fwdSet G π p).card - (revOutSet G π π' p).card + (revInSet G π π' p).card) +
            degCost ((bwdSet G π p).card - (revInSet G π π' p).card +
              (revOutSet G π π' p).card) : ℕ) : ℤ) -
            ((degCost (fwdSet G π p).card + degCost (bwdSet G π p).card : ℕ) : ℤ) +
            (if p = u then 4 * ((Finset.univ.filter isA1Rev).card : ℤ) else 0) + 0 =
          ((degCost ((fwdSet G π p).card - ((revFB_out p).card + revM_at_p.card +
              if p = u then (Finset.univ.filter isA1Rev).card else 0)) +
            degCost ((bwdSet G π p).card + ((revFB_out p).card + revM_at_p.card +
              if p = u then (Finset.univ.filter isA1Rev).card else 0)) : ℤ) -
            (degCost (fwdSet G π p).card + degCost (bwdSet G π p).card : ℤ) +
            4 * ((if p = u then (Finset.univ.filter isA1Rev).card else 0 : ℕ) : ℤ)) := by
        rw [show revOutSet G π π' p = revOut p from rfl,
            show revInSet G π π' p = revIn p from rfl,
            hrevIn_empty, Finset.card_empty, Nat.sub_zero, add_zero, hcard_out,
            Nat.cast_add, Nat.cast_add, add_zero]
        split_ifs <;> simp
      rw [hval_eq]
      have hka1_le : (if p = u then (Finset.univ.filter isA1Rev).card else 0) ≤ 1 := by
        split_ifs; exact hA1_card_le1; exact Nat.zero_le 1
      have hf4_eq : (fwdSet G π p).card = 4 →
          (if p = u then (Finset.univ.filter isA1Rev).card else 0) = 0 := by
        intro hp4; split_ifs with hpu; exact hA1_zero_if_f4 hp4 hpu; rfl
      have htab := vCost_F_table hdeg_sum hpF hfb_le2 hrevM_le1 hka1_le hf4_eq
      refine ⟨htab.1, fun h0 hpu => htab.2.1 (by omega) (hu_fb_ge1 hpu), htab.2.2⟩
  -- Step C: M-vertices!
  -- Every `m ∈ M` has `revOut m = ∅`, `trA m = 0`, `trB m = 0`,
  -- and `revIn m = ∅` unless `(π m).val = C ∧ C = mF G π u ∧ d⁺ m ≤ 2`!
  have hM_bound : ∀ m, isM G π m →
      adj_dc m ≤ if (π m).val = C ∧ C = mF G π u then
        (if 2 ≤ (revIn m).card then 3 else 0) else 0 := by
    intro m hmM
    have hm_notF : ¬ isF G π m := by simp only [isF, isM] at hmM ⊢; omega
    have hm_notB : ¬ isB G π m := by simp only [isB, isM] at hmM ⊢; omega
    have hm_ne_u : m ≠ u := fun h => hm_notF (h ▸ hu)
    have hm_ne_v : m ≠ v := fun h => hm_notB (h ▸ hv)
    have hm_notA1 : ¬ isA1Rev m := by
      rintro ⟨hmem, hforb⟩
      have h1 := (Finset.mem_filter.mp hmem).1
      obtain ⟨a1, ha1, _, _, _, _, _, _, hmin1, _, ha1_deg, _, _, _⟩ :=
        lemma_P1 hdeg hmin hforb.2.1
      have hma1 : m = a1 := hmin.1 (le_antisymm (hforb.2.2 a1 ha1) (hmin1 m h1))
      subst hma1; simp only [isM] at hmM; omega
    have hm_notB1 : ¬ isB1Rev m := by
      rintro ⟨hmem, hforb⟩
      have h1 := (Finset.mem_filter.mp hmem).1
      obtain ⟨b1, hb1, _, _, _, _, _, _, hmin1, _, hb1_deg, _, _, _⟩ :=
        lemma_P1 hdeg (isMinLex_revOrder hmin) hforb.2.1
      have hmb1 : m = b1 := revOrder_inj hmin.1
        (le_antisymm (hforb.2.2 b1 hb1) (hmin1 m (by rw [revOrder_fwd]; exact h1)))
      subst hmb1; rw [revOrder_fwd] at hb1_deg; simp only [isM] at hmM; omega
    have htrA_m : trA m = 0 := by simp [trA, hm_ne_u, hm_notA1]
    have htrB_m : trB m = 0 := by simp [trB, hm_ne_v, hm_notB1]
    have hcd := card_fwd_bwd_after_rev G hmin.1 hπ'_inj m
    have hrevOut_empty : revOut m = ∅ := by
      ext y; simp only [Finset.notMem_empty, iff_false]
      intro hy
      have hy1 := (Finset.mem_filter.mp hy).1
      have hy2 := (Finset.mem_filter.mp hy1).2
      have hy3 := (Finset.mem_filter.mp hy).2
      rcases hrev_class m y hy2.1 hy2.2 hy3 with
        ⟨hF, _⟩ | ⟨_, hmu, _, _, _, _, _⟩ | ⟨_, _, hB, _, _, _, _⟩ | ⟨hF, _, _, _, _, _⟩
      · exact hm_notF hF
      · exact hm_ne_u hmu
      · exact hm_notB hB
      · exact hm_notF hF
    have hrevIn_F : ∀ x ∈ revIn m, isF G π x ∧ (π m).val = C ∧ C = mF G π u ∧
        (fwdSet G π m).card ≤ 2 := by
      intro x hx
      have hx1 := (Finset.mem_filter.mp hx).1
      have hx2 := (Finset.mem_filter.mp hx1).2
      have hx3 := (Finset.mem_filter.mp hx).2
      rcases hrev_class x m hx2.1.symm hx2.2 hx3 with
        ⟨_, hB⟩ | ⟨_, _, hF, _, _, _, _⟩ | ⟨_, hmv, _, _, _, _, _⟩ | ⟨hxF, _, _, hmC, hCmF, hmf2⟩
      · exact False.elim (hm_notB hB)
      · exact False.elim (hm_notF hF)
      · exact False.elim (hm_ne_v hmv)
      · exact ⟨hxF, hmC, hCmF, hmf2⟩
    have hrevIn_le2 : (revIn m).card ≤ 2 := by
      have hsub : revIn m ⊆ (bwdSet G π m).filter (fun w => 4 ≤ (fwdSet G π w).card) := by
        intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (hrevIn_F x hx).1⟩
      exact (Finset.card_le_card hsub).trans (lemma_P3_bwd hdeg hmin hmM.2)
    have hsub_bwd : (revIn m).card ≤ (bwdSet G π m).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simp only [adj_dc, dc, vCost, hcd.1, hcd.2, htrA_m, htrB_m]
    change ((degCost ((fwdSet G π m).card - (revOut m).card + (revIn m).card) +
        degCost ((bwdSet G π m).card - (revIn m).card + (revOut m).card) : ℕ) : ℤ) -
        ((degCost (fwdSet G π m).card + degCost (bwdSet G π m).card : ℕ) : ℤ) + 0 + 0 ≤ _
    rw [hrevOut_empty, Finset.card_empty, Nat.sub_zero, add_zero, add_zero, add_zero,
        Nat.cast_add, Nat.cast_add]
    by_cases hcond : (π m).val = C ∧ C = mF G π u
    · simp only [hcond]
      by_cases hne : (revIn m).Nonempty
      · obtain ⟨x, hx⟩ := hne
        exact vCost_M_table (hrevIn_F x hx).2.2.2 hmM.2 hrevIn_le2 hsub_bwd
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, Finset.card_empty, Nat.sub_zero, add_zero, sub_self]
        split_ifs <;> omega
    · simp only [hcond]
      have hempty : revIn m = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; exact hcond ⟨(hrevIn_F x hx).2.1, (hrevIn_F x hx).2.2.1⟩
      simp [hempty]
  -- Step D: Final sum contradiction!
  -- Partition Finset.univ into F_set, B_set, M_set
  let F_set := Finset.univ.filter (isF G π)
  let B_set := Finset.univ.filter (isB G π)
  let M_set := Finset.univ.filter (isM G π)
  have hpart : ∑ x : Fin n, adj_dc x =
      (∑ p ∈ F_set, adj_dc p) + (∑ q ∈ B_set, adj_dc q) + (∑ m ∈ M_set, adj_dc m) := by
    have hdisj_FB : Disjoint F_set B_set := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact isF_not_isB hdeg hmin.1 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hdisj_FBM : Disjoint (F_set ∪ B_set) M_set := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, F_set, B_set, M_set, Finset.mem_filter, isF, isB, isM] at hx1 hx2
      rcases hx1 with h | h <;> omega
    have hunion : (F_set ∪ B_set) ∪ M_set = Finset.univ := by
      ext x; simp only [Finset.mem_union, F_set, B_set, M_set, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true, isF, isB, isM]
      omega
    rw [← hunion, Finset.sum_union hdisj_FBM, Finset.sum_union hdisj_FB]
  -- Bound B_set sum by -3 * tB where tB = |{q ∈ B_set | 1 ≤ (revFB_in q).card}|
  let B_act := B_set.filter (fun q => 1 ≤ (revFB_in q).card)
  have hB_sum : ∑ q ∈ B_set, adj_dc q ≤ -3 * (B_act.card : ℤ) := by
    have hle1 : ∑ q ∈ B_set, adj_dc q ≤
        ∑ q ∈ B_set, (if 1 ≤ (revFB_in q).card then (-3 : ℤ) else 0) :=
      Finset.sum_le_sum fun q hq => hB_bound q (Finset.mem_filter.mp hq).2
    have heq2 : ∑ q ∈ B_set, (if 1 ≤ (revFB_in q).card then (-3 : ℤ) else 0) =
        -3 * (B_act.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    omega
  have hv_in_Bact : v ∈ B_act := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, huv_lt⟩, huv_rev⟩, hu⟩⟩
  have htB_ge1 : 1 ≤ B_act.card := Finset.card_pos.mpr ⟨v, hv_in_Bact⟩
  -- Double counting FB edges: ∑_{p ∈ F_set} (revFB_out p).card ≤ 2 * B_act.card
  have hFB_double : ∑ p ∈ F_set, (revFB_out p).card ≤ 2 * B_act.card := by
    have hsum_eq : ∑ p ∈ F_set, (revFB_out p).card = ∑ q ∈ B_set, (revFB_in q).card := by
      simp only [Finset.card_eq_sum_ones]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨p, q⟩ hmem
        simp only [Finset.mem_sigma, F_set, B_set, revFB_out, revFB_in, revOut, revIn,
          revOutSet, revInSet, fwdSet, bwdSet, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem ⊢
        exact ⟨hmem.2.2, ⟨⟨hmem.2.1.1.1.symm, hmem.2.1.1.2⟩, hmem.2.1.2⟩, hmem.1⟩
      · intro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ h; cases h; rfl
      · intro ⟨q, p⟩ hmem
        refine ⟨⟨p, q⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, F_set, B_set, revFB_out, revFB_in, revOut, revIn,
          revOutSet, revInSet, fwdSet, bwdSet, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem ⊢
        exact ⟨hmem.2.2, ⟨⟨hmem.2.1.1.1.symm, hmem.2.1.1.2⟩, hmem.2.1.2⟩, hmem.1⟩
      · intro _ _; rfl
    rw [hsum_eq]
    have hsplitB : ∑ q ∈ B_set, (revFB_in q).card = ∑ q ∈ B_act, (revFB_in q).card := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hna => ?_
      simp only [B_act, Finset.mem_filter, not_and] at hna
      have := hna hq; omega
    rw [hsplitB]
    calc ∑ q ∈ B_act, (revFB_in q).card
        ≤ ∑ _q ∈ B_act, 2 := Finset.sum_le_sum fun q hq =>
          hFB_in_le2 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      _ = 2 * B_act.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Now finish Case 4.1 vs Case 4.2a!
  rcases hC_F with hClt | ⟨m, hmM, hmC, hCmF, _⟩
  · -- Case 4.1: C < mF, so M_sum ≤ 0, F_sum ≤ 0, B_sum ≤ -3!
    have hM_sum : ∑ x ∈ M_set, adj_dc x ≤ 0 := by
      calc ∑ x ∈ M_set, adj_dc x
          ≤ ∑ _x ∈ M_set, (0 : ℤ) := Finset.sum_le_sum fun x hx => by
            have h := hM_bound x (Finset.mem_filter.mp hx).2
            have hne : ¬((π x).val = C ∧ C = mF G π u) := fun h' => by omega
            simpa [hne] using h
        _ = 0 := by simp
    have hF_sum : ∑ p ∈ F_set, adj_dc p ≤ 0 := by
      calc ∑ p ∈ F_set, adj_dc p
          ≤ ∑ _p ∈ F_set, (0 : ℤ) := Finset.sum_le_sum fun p hp =>
            (hF_bound p (Finset.mem_filter.mp hp).2).1
        _ = 0 := by simp
    omega
  · -- Case 4.2a: unique m ∈ M_set with (π m).val = C = mF
    have hm_in_M : m ∈ M_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmM⟩
    have hM_sum : ∑ x ∈ M_set, adj_dc x ≤ if 2 ≤ (revIn m).card then 3 else 0 := by
      calc ∑ x ∈ M_set, adj_dc x
          ≤ ∑ x ∈ M_set, (if (π x).val = C ∧ C = mF G π u then
              (if 2 ≤ (revIn x).card then (3 : ℤ) else 0) else 0) :=
            Finset.sum_le_sum fun x hx => hM_bound x (Finset.mem_filter.mp hx).2
        _ = if 2 ≤ (revIn m).card then 3 else 0 := by
            rw [Finset.sum_eq_single m]
            · simp [hmC, hCmF]
            · intro x _ hxm
              have hne : (π x).val ≠ C := fun h => hxm (hmin.1 (Fin.ext (h.trans hmC.symm)))
              simp [hne]
            · intro h; exact absurd hm_in_M h
    by_cases hkm2 : 2 ≤ (revIn m).card
    · -- k_m = 2: pick 2 distinct p1, p2 ∈ revIn m (both in F_set and revM_set!)
      simp only [hkm2, ↓reduceIte] at hM_sum
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < (revIn m).card)
      have hp_in_F_M : ∀ p ∈ revIn m, p ∈ F_set ∧ p ∈ revM_set := by
        intro p hp
        have hp1' := (Finset.mem_filter.mp hp).1
        have hp2' := (Finset.mem_filter.mp hp1').2
        have hp3' := (Finset.mem_filter.mp hp).2
        have hpF : isF G π p := by
          rcases hrev_class p m hp2'.1.symm hp2'.2 hp3' with
            ⟨_, hB⟩ | ⟨_, _, hF, _, _, _, _⟩ | ⟨_, rfl, _, _, _, _, _⟩ | ⟨hF, _, _, _, _, _⟩
          · simp only [isB, isM] at hB hmM; omega
          · simp only [isF, isM] at hF hmM; omega
          · simp only [isB, isM] at hv hmM; omega
          · exact hF
        have hm_out : m ∈ revOut p := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2'.1.symm, hp2'.2⟩, hp3'⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpF⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm_out, hmM⟩⟩
      obtain ⟨hp1F, hp1M⟩ := hp_in_F_M p1 hp1
      obtain ⟨hp2F, hp2M⟩ := hp_in_F_M p2 hp2
      have hb1 := (hF_bound p1 (Finset.mem_filter.mp hp1F).2).2.2 hp1M
      have hb2 := (hF_bound p2 (Finset.mem_filter.mp hp2F).2).2.2 hp2M
      rcases hb1 with h1le | h1fb
      · -- adj_dc p1 ≤ -3, so F_sum ≤ -3, B_sum ≤ -3, M_sum ≤ 3 -> sum ≤ -3!
        have hF_sum : ∑ p ∈ F_set, adj_dc p ≤ -3 := by
          rw [← Finset.add_sum_erase _ _ hp1F]
          have hrest : ∑ p ∈ F_set.erase p1, adj_dc p ≤ 0 := by
            calc ∑ p ∈ F_set.erase p1, adj_dc p
                ≤ ∑ _p ∈ F_set.erase p1, (0 : ℤ) := Finset.sum_le_sum fun p hp =>
                  (hF_bound p (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2).1
              _ = 0 := by simp
          omega
        omega
      · rcases hb2 with h2le | h2fb
        · have hF_sum : ∑ p ∈ F_set, adj_dc p ≤ -3 := by
            rw [← Finset.add_sum_erase _ _ hp2F]
            have hrest : ∑ p ∈ F_set.erase p2, adj_dc p ≤ 0 := by
              calc ∑ p ∈ F_set.erase p2, adj_dc p
                  ≤ ∑ _p ∈ F_set.erase p2, (0 : ℤ) := Finset.sum_le_sum fun p hp =>
                    (hF_bound p (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2).1
                _ = 0 := by simp
            omega
          omega
        · -- BOTH p1, p2 have (revFB_out p_i).card = 2 -> ∑ revFB_out ≥ 4 -> tB ≥ 2!
          have hge4 : 4 ≤ ∑ p ∈ F_set, (revFB_out p).card := by
            have hsub : ({p1, p2} : Finset (Fin n)) ⊆ F_set := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hle' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => (revFB_out p).card)
              hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair hp12, h1fb, h2fb] at hle'
            exact hle'
          have hF_sum : ∑ p ∈ F_set, adj_dc p ≤ 0 := by
            calc ∑ p ∈ F_set, adj_dc p
                ≤ ∑ _p ∈ F_set, (0 : ℤ) := Finset.sum_le_sum fun p hp =>
                  (hF_bound p (Finset.mem_filter.mp hp).2).1
              _ = 0 := by simp
          omega
    · -- k_m ≤ 1: M_sum ≤ 0, F_sum ≤ 0, B_sum ≤ -3!
      simp only [hkm2, ↓reduceIte] at hM_sum
      have hF_sum : ∑ p ∈ F_set, adj_dc p ≤ 0 := by
        calc ∑ p ∈ F_set, adj_dc p
            ≤ ∑ _p ∈ F_set, (0 : ℤ) := Finset.sum_le_sum fun p hp =>
              (hF_bound p (Finset.mem_filter.mp hp).2).1
          _ = 0 := by simp
      omega

/-- Theorem 4 (Zero-Flip Reachability): every edge `u → v ∈ F × B` satisfies `mF u < mB v`. -/
theorem zero_flip_reachability {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u v : Fin n} (hu : isF G π u) (hv : isB G π v) (huv : G.Adj u v) (huv_lt : π u < π v) :
    mF G π u < mB G π v := by
  by_contra hge
  have hle : mB G π v ≤ mF G π u := Nat.le_of_not_lt hge
  have hu_lt_mF : (π u).val < mF G π u := (mF_spec hdeg hmin hu).2.2
  have hmB_lt_v : mB G π v < (π v).val := (mB_spec hdeg hmin hv).2.2
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- Case 4.1: mB v < mF u
    let C := max (π u).val (mB G π v)
    have huC : (π u).val ≤ C := le_max_left _ _
    have hCB : mB G π v ≤ C := le_max_right _ _
    have hvC : C < (π v).val := max_lt huv_lt hmB_lt_v
    have hCF : C < mF G π u := max_lt hu_lt_mF hlt
    exact zero_flip_block_contradiction hdeg hmin hu hv huv huv_lt C huC hvC hCB (Or.inl hCF)
  · -- Case 4.2: mB v = mF u = π m
    obtain ⟨m, hm_ex, hm_eq⟩ := (mF_spec hdeg hmin hu).1
    have hmM : isM G π m := (Finset.mem_filter.mp hm_ex).2.1
    have hdm := fwd_add_bwd_eq_deg G hmin.1 m; have hd5 := hdeg m
    by_cases hmf2 : (fwdSet G π m).card ≤ 2
    · exact zero_flip_block_contradiction hdeg hmin hu hv huv huv_lt (π m).val
        (by omega) (by omega) (by omega) (Or.inr ⟨m, hmM, rfl, hm_eq, hmf2⟩)
    · -- Mirror: d⁻(m) ≤ 2, apply to revOrder π with u ↔ v!
      have hmb2 : (bwdSet G π m).card ≤ 2 := by omega
      have hv' : isF G (revOrder π) v := by simp only [isF, revOrder_fwd]; exact hv
      have hu' : isB G (revOrder π) u := by simp only [isB, revOrder_bwd]; exact hu
      have hvu_lt' : revOrder π v < revOrder π u := (revOrder_lt_iff π v u).mpr huv_lt
      have hmM' : isM G (revOrder π) m := by
        simp only [isM, revOrder_fwd, revOrder_bwd]; exact ⟨hmM.2, hmM.1⟩
      have hmf2' : (fwdSet G (revOrder π) m).card ≤ 2 := by rw [revOrder_fwd]; exact hmb2
      have hmlt := (π m).isLt; have hult := (π u).isLt; have hvlt := (π v).isLt
      have hmF_rev : mF G (revOrder π) v = (revOrder π m).val := by
        have : mB G π v = n - 1 - mF G (revOrder π) v := rfl
        have : (revOrder π m).val = n - 1 - (π m).val := rfl
        have hlt_rev := (mF_spec hdeg (isMinLex_revOrder hmin) hv').2.2
        have : (revOrder π v).val = n - 1 - (π v).val := rfl
        have hmF_le_n : mF G (revOrder π) v < n := by
          obtain ⟨w, _, hw⟩ := (mF_spec hdeg (isMinLex_revOrder hmin) hv').1
          rw [← hw]; exact (revOrder π w).isLt
        omega
      have hmB_rev : mB G (revOrder π) u = (revOrder π m).val := by
        simp only [mB, revOrder_invol]
        have : (revOrder π m).val = n - 1 - (π m).val := rfl
        omega
      have hC_v : (revOrder π v).val ≤ (revOrder π m).val := by
        have : (revOrder π v).val = n - 1 - (π v).val := rfl
        have : (revOrder π m).val = n - 1 - (π m).val := rfl
        omega
      have hC_u : (revOrder π m).val < (revOrder π u).val := by
        have : (revOrder π u).val = n - 1 - (π u).val := rfl
        have : (revOrder π m).val = n - 1 - (π m).val := rfl
        omega
      exact zero_flip_block_contradiction hdeg (isMinLex_revOrder hmin) hv' hu' huv.symm hvu_lt'
        (revOrder π m).val hC_v hC_u (le_of_eq hmB_rev) (Or.inr ⟨m, hmM', rfl, hmF_rev.symm, hmf2'⟩)

/-! ## Component 6: Deranged Bipartite Port-Assignment Theorem -/

abbrev BV (n : ℕ) := Fin n ⊕ Fin n

def IsBip {n : ℕ} (H : SimpleGraph (BV n)) : Prop :=
  ∀ x y, H.Adj x y → x.isLeft ≠ y.isLeft

noncomputable def bNbrs {n : ℕ} (H : SimpleGraph (BV n)) (x : BV n) : Finset (BV n) :=
  Finset.univ.filter (H.Adj x)

noncomputable def bdeg {n : ℕ} (H : SimpleGraph (BV n)) (x : BV n) : ℕ :=
  (bNbrs H x).card

noncomputable def edgeSum {n : ℕ} (H : SimpleGraph (BV n)) : ℕ :=
  ∑ x : BV n, bdeg H x

def ValidDeranged {n : ℕ} (H : SimpleGraph (BV n))
    (req forbid : BV n → Fin 3) (col : BV n → BV n → Fin 3) : Prop :=
  (∀ x y, H.Adj x y → col x y ≠ col y x) ∧
  (∀ x y z, H.Adj x y → H.Adj x z → y ≠ z → col x y ≠ col x z) ∧
  (∀ x, bdeg H x = 2 → ∃ y, H.Adj x y ∧ col x y = req x) ∧
  (∀ x, bdeg H x = 1 → ∀ y, H.Adj x y → col x y ≠ forbid x)

private lemma fin3_ne_add_one (c : Fin 3) : c ≠ c + 1 := by
  fin_cases c <;> decide

private lemma fin3_exists_ne_two (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

private lemma fin3_exists_ne_one (a : Fin 3) : ∃ c : Fin 3, c ≠ a :=
  ⟨a + 1, (fin3_ne_add_one a).symm⟩

private def delEdges {n : ℕ} (H : SimpleGraph (BV n))
    (del : BV n → BV n → Prop) (hsym : ∀ x y, del x y → del y x) : SimpleGraph (BV n) where
  Adj x y := H.Adj x y ∧ ¬ del x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 (hsym _ _ hd)⟩⟩
  loopless := ⟨fun _ h => H.ne_of_adj h.1 rfl⟩

private lemma delEdges_isBip {n : ℕ} {H : SimpleGraph (BV n)} (hbip : IsBip H)
    (del : BV n → BV n → Prop) (hsym : ∀ x y, del x y → del y x) :
    IsBip (delEdges H del hsym) :=
  fun x y h => hbip x y h.1

private lemma delEdges_bdeg_le {n : ℕ} (H : SimpleGraph (BV n))
    (del : BV n → BV n → Prop) (hsym : ∀ x y, del x y → del y x) (x : BV n) :
    bdeg (delEdges H del hsym) x ≤ bdeg H x := by
  refine Finset.card_le_card fun y hy => ?_
  have h1 := (Finset.mem_filter.mp hy).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩

private lemma delEdges_edgeSum_lt {n : ℕ} {H : SimpleGraph (BV n)}
    (del : BV n → BV n → Prop) (hsym : ∀ x y, del x y → del y x)
    {x0 y0 : BV n} (hadj : H.Adj x0 y0) (hdel : del x0 y0) :
    edgeSum (delEdges H del hsym) < edgeSum H := by
  refine Finset.sum_lt_sum (fun x _ => delEdges_bdeg_le H del hsym x) ?_
  refine ⟨x0, Finset.mem_univ _, Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, fun hy => ?_⟩
    exact (Finset.mem_filter.mp hy).2.2 hdel
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩

/-- Extract a perfect matching from a `d`-regular (`d ≥ 1`) left-to-right bipartite relation
    between `A_act` and `B_act` using Mathlib's Hall's Marriage Theorem. -/
private lemma hall_regular_matching {n : ℕ} (A_act B_act : Finset (Fin n))
    (E : Fin n → Fin n → Prop) (d : ℕ) (hd : 1 ≤ d)
    (hAB : ∀ u v, E u v → u ∈ A_act ∧ v ∈ B_act)
    (hdegA : ∀ u ∈ A_act, (B_act.filter (fun v => E u v)).card = d)
    (hdegB : ∀ v ∈ B_act, (A_act.filter (fun u => E u v)).card = d) :
    ∃ f : Fin n → Fin n,
      (∀ u ∈ A_act, E u (f u)) ∧
      (∀ u1 ∈ A_act, ∀ u2 ∈ A_act, f u1 = f u2 → u1 = u2) ∧
      (∀ v ∈ B_act, ∃ u ∈ A_act, f u = v) := by
  let t : {u : Fin n // u ∈ A_act} → Finset (Fin n) :=
    fun u => B_act.filter (fun v => E u.1 v)
  have hHall : ∀ s : Finset {u : Fin n // u ∈ A_act}, s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : d * s.card = ∑ u ∈ s, (t u).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun u _ => (hdegA u.1 u.2).symm
    have h2 : ∑ u ∈ s, (t u).card ≤ ∑ v ∈ s.biUnion t, (A_act.filter (fun u => E u v)).card := by
      simp only [Finset.card_eq_sum_ones]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      let g : (Σ _ : {u : Fin n // u ∈ A_act}, Fin n) → (Σ _ : Fin n, Fin n) :=
        fun p => ⟨p.2, p.1.1⟩
      have hmaps : ∀ p ∈ s.sigma t,
          g p ∈ (s.biUnion t).sigma (fun v => A_act.filter (fun u => E u v)) := by
        intro ⟨⟨u, hu⟩, v⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_biUnion, Finset.mem_filter, t, g] at hp ⊢
        exact ⟨⟨⟨u, hu⟩, hp.1, hp.2⟩, hu, hp.2.2⟩
      have hinj_g : ∀ p1 ∈ s.sigma t, ∀ p2 ∈ s.sigma t, g p1 = g p2 → p1 = p2 := by
        intro ⟨⟨u1, hu1⟩, v1⟩ _ ⟨⟨u2, hu2⟩, v2⟩ _ heq
        simp only [g, Sigma.mk.inj_iff] at heq
        rcases heq with ⟨rfl, h2⟩
        have hu12 : u1 = u2 := eq_of_heq h2
        subst hu12; rfl
      calc ∑ _p ∈ s.sigma t, 1
          = ∑ p ∈ (s.sigma t).image g, 1 := by
            rw [Finset.sum_image (fun p1 hp1 p2 hp2 h => hinj_g p1 hp1 p2 hp2 h)]
        _ ≤ ∑ _q ∈ (s.biUnion t).sigma (fun v => A_act.filter (fun u => E u v)), 1 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact hmaps p hp
    have h3 : ∑ v ∈ s.biUnion t, (A_act.filter (fun u => E u v)).card = d * (s.biUnion t).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp hv
      exact hdegB v (Finset.mem_filter.mp hvu).1
    have hmul : d * s.card ≤ d * (s.biUnion t).card := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  obtain ⟨f_sub, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let f : Fin n → Fin n := fun u => if h : u ∈ A_act then f_sub ⟨u, h⟩ else u
  have hf_E : ∀ u ∈ A_act, E u (f u) := by
    intro u hu
    simp only [f, hu, ↓reduceDIte]
    exact (Finset.mem_filter.mp (hf_mem ⟨u, hu⟩)).2
  have hf_injA : ∀ u1 ∈ A_act, ∀ u2 ∈ A_act, f u1 = f u2 → u1 = u2 := by
    intro u1 hu1 u2 hu2 heq
    simp only [f, hu1, hu2, ↓reduceDIte] at heq
    exact congrArg Subtype.val (hf_inj heq)
  -- Surjectivity onto B_act: |A_act| = |B_act| by double counting!
  have hcard_eq : A_act.card = B_act.card := by
    have hA : d * A_act.card = ∑ u ∈ A_act, (B_act.filter (fun v => E u v)).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun u hu => (hdegA u hu).symm
    have hB : d * B_act.card = ∑ v ∈ B_act, (A_act.filter (fun u => E u v)).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun v hv => (hdegB v hv).symm
    have hsum_eq : ∑ u ∈ A_act, (B_act.filter (fun v => E u v)).card =
        ∑ v ∈ B_act, (A_act.filter (fun u => E u v)).card := by
      simp only [Finset.card_eq_sum_ones]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2⟩
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; cases h; rfl
      · intro ⟨v, u⟩ hp
        refine ⟨⟨u, v⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2⟩
      · intro _ _; rfl
    have : d * A_act.card = d * B_act.card := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have himg_sub : A_act.image f ⊆ B_act := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact (hAB u (f u) (hf_E u hu)).2
  have himg_card : (A_act.image f).card = B_act.card := by
    rw [Finset.card_image_of_injOn (fun u1 hu1 u2 hu2 h => hf_injA u1 hu1 u2 hu2 h), hcard_eq]
  have himg_eq : A_act.image f = B_act := Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
  refine ⟨f, hf_E, hf_injA, fun v hv => ?_⟩
  rw [← himg_eq, Finset.mem_image] at hv
  exact hv

/-- Case 2 of Component 6: every active vertex has degree 3 (3-regular bipartite graph). -/
private lemma deranged_case_3reg {n : ℕ} {H : SimpleGraph (BV n)}
    (hbip : IsBip H) (hreg : ∀ x, bdeg H x = 0 ∨ bdeg H x = 3)
    (req forbid : BV n → Fin 3) :
    ∃ col, ValidDeranged H req forbid col := by
  let A_act := Finset.univ.filter (fun u : Fin n => bdeg H (.inl u) = 3)
  let B_act := Finset.univ.filter (fun v : Fin n => bdeg H (.inr v) = 3)
  let E3 : Fin n → Fin n → Prop := fun u v => H.Adj (.inl u) (.inr v)
  have hE3_AB : ∀ u v, E3 u v → u ∈ A_act ∧ v ∈ B_act := by
    intro u v huv
    have hu : 1 ≤ bdeg H (.inl u) :=
      Finset.card_pos.mpr ⟨.inr v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    have hv : 1 ≤ bdeg H (.inr v) :=
      Finset.card_pos.mpr ⟨.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩⟩
    have hu3 : bdeg H (.inl u) = 3 := by rcases hreg (.inl u) with h | h <;> omega
    have hv3 : bdeg H (.inr v) = 3 := by rcases hreg (.inr v) with h | h <;> omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3⟩⟩
  have hdegA3 : ∀ u ∈ A_act, (B_act.filter (fun v => E3 u v)).card = 3 := by
    intro u hu
    have hu3 : bdeg H (.inl u) = 3 := (Finset.mem_filter.mp hu).2
    rw [← hu3]; simp only [bdeg, bNbrs]
    refine Finset.card_bij (fun v _ => Sum.inr v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv.2
    · intro v1 _ v2 _ h; exact Sum.inr.inj h
    · intro x hx
      have hadj : H.Adj (.inl u) x := (Finset.mem_filter.mp hx).2
      have hlr := hbip (.inl u) x hadj
      rcases x with u' | v
      · simp at hlr
      · exact ⟨v, Finset.mem_filter.mpr ⟨(hE3_AB u v hadj).2, hadj⟩, rfl⟩
  have hdegB3 : ∀ v ∈ B_act, (A_act.filter (fun u => E3 u v)).card = 3 := by
    intro v hv
    have hv3 : bdeg H (.inr v) = 3 := (Finset.mem_filter.mp hv).2
    rw [← hv3]; simp only [bdeg, bNbrs]
    refine Finset.card_bij (fun u _ => Sum.inl u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2.symm
    · intro u1 _ u2 _ h; exact Sum.inl.inj h
    · intro x hx
      have hadj : H.Adj (.inr v) x := (Finset.mem_filter.mp hx).2
      have hlr := hbip (.inr v) x hadj
      rcases x with u | v'
      · exact ⟨u, Finset.mem_filter.mpr ⟨(hE3_AB u v hadj.symm).1, hadj.symm⟩, rfl⟩
      · simp at hlr
  -- Extract matching M0 (color 0)
  obtain ⟨f0, hf0_E, hf0_inj, hf0_surj⟩ :=
    hall_regular_matching A_act B_act E3 3 (by omega) hE3_AB hdegA3 hdegB3
  -- Extract matching M1 (color 1) from E2 := E3 \ M0
  let E2 : Fin n → Fin n → Prop := fun u v => E3 u v ∧ f0 u ≠ v
  have hE2_AB : ∀ u v, E2 u v → u ∈ A_act ∧ v ∈ B_act := fun u v h => hE3_AB u v h.1
  have hdegA2 : ∀ u ∈ A_act, (B_act.filter (fun v => E2 u v)).card = 2 := by
    intro u hu
    have heq : B_act.filter (fun v => E2 u v) = (B_act.filter (fun v => E3 u v)).erase (f0 u) := by
      ext v; simp only [E2, Finset.mem_erase, Finset.mem_filter]; tauto
    have hmem : f0 u ∈ B_act.filter (fun v => E3 u v) :=
      Finset.mem_filter.mpr ⟨(hE3_AB u (f0 u) (hf0_E u hu)).2, hf0_E u hu⟩
    rw [heq, Finset.card_erase_of_mem hmem, hdegA3 u hu]
  have hdegB2 : ∀ v ∈ B_act, (A_act.filter (fun u => E2 u v)).card = 2 := by
    intro v hv
    obtain ⟨u0, hu0, hfu0⟩ := hf0_surj v hv
    have heq : A_act.filter (fun u => E2 u v) = (A_act.filter (fun u => E3 u v)).erase u0 := by
      ext u; simp only [E2, Finset.mem_erase, Finset.mem_filter]
      constructor
      · intro ⟨huA, hE, hne⟩
        exact ⟨fun heq => hne (heq ▸ hfu0), huA, hE⟩
      · intro ⟨hne, huA, hE⟩
        exact ⟨huA, hE, fun hf => hne (hf0_inj u huA u0 hu0 (hf.trans hfu0.symm))⟩
    have hmem : u0 ∈ A_act.filter (fun u => E3 u v) :=
      Finset.mem_filter.mpr ⟨hu0, hfu0 ▸ hf0_E u0 hu0⟩
    rw [heq, Finset.card_erase_of_mem hmem, hdegB3 v hv]
  obtain ⟨f1, hf1_E, hf1_inj, hf1_surj⟩ :=
    hall_regular_matching A_act B_act E2 2 (by omega) hE2_AB (by convert hdegA2) (by convert hdegB2)
  -- Remaining edges E1 := E2 \ M1 form a 1-regular graph (color 2)!
  let E1 : Fin n → Fin n → Prop := fun u v => E2 u v ∧ f1 u ≠ v
  have hdegA1 : ∀ u ∈ A_act, (B_act.filter (fun v => E1 u v)).card = 1 := by
    intro u hu
    have heq : B_act.filter (fun v => E1 u v) = (B_act.filter (fun v => E2 u v)).erase (f1 u) := by
      ext v; simp only [E1, Finset.mem_erase, Finset.mem_filter]; tauto
    have hmem : f1 u ∈ B_act.filter (fun v => E2 u v) :=
      Finset.mem_filter.mpr ⟨(hE2_AB u (f1 u) (hf1_E u hu)).2, hf1_E u hu⟩
    rw [heq, Finset.card_erase_of_mem hmem, hdegA2 u hu]
  have hdegB1 : ∀ v ∈ B_act, (A_act.filter (fun u => E1 u v)).card = 1 := by
    intro v hv
    obtain ⟨u1, hu1, hfu1⟩ := hf1_surj v hv
    have heq : A_act.filter (fun u => E1 u v) = (A_act.filter (fun u => E2 u v)).erase u1 := by
      ext u; simp only [E1, Finset.mem_erase, Finset.mem_filter]
      constructor
      · intro ⟨huA, hE, hne⟩
        exact ⟨fun heq => hne (heq ▸ hfu1), huA, hE⟩
      · intro ⟨hne, huA, hE⟩
        exact ⟨huA, hE, fun hf => hne (hf1_inj u huA u1 hu1 (hf.trans hfu1.symm))⟩
    have hmem : u1 ∈ A_act.filter (fun u => E2 u v) :=
      Finset.mem_filter.mpr ⟨hu1, hfu1 ▸ hf1_E u1 hu1⟩
    rw [heq, Finset.card_erase_of_mem hmem, hdegB2 v hv]
  -- Define proper 3-edge-coloring k(u, v) and deranged col!
  let k : Fin n → Fin n → Fin 3 := fun u v =>
    if f0 u = v then 0 else if f1 u = v then 1 else 2
  have hk_val : ∀ u' w',
      (f0 u' = w' → k u' w' = 0) ∧
      (f0 u' ≠ w' → f1 u' = w' → k u' w' = 1) ∧
      (f0 u' ≠ w' → f1 u' ≠ w' → k u' w' = 2) := fun u' w' =>
    ⟨fun h => by simp [k, h], fun h1 h2 => by simp [k, h1, h2], fun h1 h2 => by simp [k, h1, h2]⟩
  let col : BV n → BV n → Fin 3 := fun x y =>
    match x, y with
    | .inl u, .inr v => k u v
    | .inr v, .inl u => k u v + 1
    | _, _ => 0
  refine ⟨col, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hlr := hbip x y hxy
    rcases x with u | v <;> rcases y with u' | v'
    · simp at hlr
    · exact fin3_ne_add_one (k u v')
    · exact (fin3_ne_add_one (k u' v)).symm
    · simp at hlr
  · intro x y z hxy hxz hyz heq
    have hlr1 := hbip x y hxy; have hlr2 := hbip x z hxz
    rcases x with u | v
    · rcases y with u1 | v1
      · simp at hlr1
      · rcases z with u2 | v2
        · simp at hlr2
        · have hv12 : v1 ≠ v2 := fun h => hyz (congrArg Sum.inr h)
          have huA : u ∈ A_act := (hE3_AB u v1 hxy).1
          have hv1B : v1 ∈ B_act := (hE3_AB u v1 hxy).2
          have hv2B : v2 ∈ B_act := (hE3_AB u v2 hxz).2
          change k u v1 = k u v2 at heq
          by_cases h01 : f0 u = v1 <;> by_cases h02 : f0 u = v2
          · exact hv12 (h01.symm.trans h02)
          · by_cases h12 : f1 u = v2
            · rw [(hk_val u v1).1 h01, (hk_val u v2).2.1 h02 h12] at heq
              exact absurd heq (by decide)
            · rw [(hk_val u v1).1 h01, (hk_val u v2).2.2 h02 h12] at heq
              exact absurd heq (by decide)
          · by_cases h11 : f1 u = v1
            · rw [(hk_val u v1).2.1 h01 h11, (hk_val u v2).1 h02] at heq
              exact absurd heq (by decide)
            · rw [(hk_val u v1).2.2 h01 h11, (hk_val u v2).1 h02] at heq
              exact absurd heq (by decide)
          · by_cases h11 : f1 u = v1 <;> by_cases h12 : f1 u = v2
            · exact hv12 (h11.symm.trans h12)
            · rw [(hk_val u v1).2.1 h01 h11, (hk_val u v2).2.2 h02 h12] at heq
              exact absurd heq (by decide)
            · rw [(hk_val u v1).2.2 h01 h11, (hk_val u v2).2.1 h02 h12] at heq
              exact absurd heq (by decide)
            · have hm1 : v1 ∈ B_act.filter (fun v => E1 u v) :=
                Finset.mem_filter.mpr ⟨hv1B, ⟨hxy, h01⟩, h11⟩
              have hm2 : v2 ∈ B_act.filter (fun v => E1 u v) :=
                Finset.mem_filter.mpr ⟨hv2B, ⟨hxz, h02⟩, h12⟩
              exact hv12 (Finset.card_le_one.mp (hdegA1 u huA).le v1 hm1 v2 hm2)
    · rcases y with u1 | v1
      · rcases z with u2 | v2
        · have hu12 : u1 ≠ u2 := fun h => hyz (congrArg Sum.inl h)
          have hvB : v ∈ B_act := (hE3_AB u1 v hxy.symm).2
          have hu1A : u1 ∈ A_act := (hE3_AB u1 v hxy.symm).1
          have hu2A : u2 ∈ A_act := (hE3_AB u2 v hxz.symm).1
          have heq' : k u1 v = k u2 v := add_right_cancel heq
          by_cases h01 : f0 u1 = v <;> by_cases h02 : f0 u2 = v
          · exact hu12 (hf0_inj u1 hu1A u2 hu2A (h01.trans h02.symm))
          · by_cases h12 : f1 u2 = v
            · rw [(hk_val u1 v).1 h01, (hk_val u2 v).2.1 h02 h12] at heq'
              exact absurd heq' (by decide)
            · rw [(hk_val u1 v).1 h01, (hk_val u2 v).2.2 h02 h12] at heq'
              exact absurd heq' (by decide)
          · by_cases h11 : f1 u1 = v
            · rw [(hk_val u1 v).2.1 h01 h11, (hk_val u2 v).1 h02] at heq'
              exact absurd heq' (by decide)
            · rw [(hk_val u1 v).2.2 h01 h11, (hk_val u2 v).1 h02] at heq'
              exact absurd heq' (by decide)
          · by_cases h11 : f1 u1 = v <;> by_cases h12 : f1 u2 = v
            · exact hu12 (hf1_inj u1 hu1A u2 hu2A (h11.trans h12.symm))
            · rw [(hk_val u1 v).2.1 h01 h11, (hk_val u2 v).2.2 h02 h12] at heq'
              exact absurd heq' (by decide)
            · rw [(hk_val u1 v).2.2 h01 h11, (hk_val u2 v).2.1 h02 h12] at heq'
              exact absurd heq' (by decide)
            · have hm1 : u1 ∈ A_act.filter (fun u => E1 u v) :=
                Finset.mem_filter.mpr ⟨hu1A, ⟨hxy.symm, h01⟩, h11⟩
              have hm2 : u2 ∈ A_act.filter (fun u => E1 u v) :=
                Finset.mem_filter.mpr ⟨hu2A, ⟨hxz.symm, h02⟩, h12⟩
              exact hu12 (Finset.card_le_one.mp (hdegB1 v hvB).le u1 hm1 u2 hm2)
        · simp at hlr2
      · simp at hlr1
  · intro x hx2; rcases hreg x with h | h <;> omega
  · intro x hx1; rcases hreg x with h | h <;> omega

/-- Helper: extract the two distinct neighbors of a degree-2 vertex. -/
private lemma bdeg_two_nbrs {n : ℕ} {H : SimpleGraph (BV n)} {x : BV n} (h2 : bdeg H x = 2) :
    ∃ y1 y2, y1 ≠ y2 ∧ bNbrs H x = {y1, y2} := by
  obtain ⟨y1, y2, hne, heq⟩ := Finset.card_eq_two.mp h2
  exact ⟨y1, y2, hne, heq⟩

/-- Helper: extract the unique neighbor of a degree-1 vertex. -/
private lemma bdeg_one_nbr {n : ℕ} {H : SimpleGraph (BV n)} {x : BV n} (h1 : bdeg H x = 1) :
    ∃ y, bNbrs H x = {y} :=
  Finset.card_eq_one.mp h1

/-- Helper: `ValidDeranged` on `H'` extends across a deleted cycle `w : Fin L → BV n` (`L ≥ 3`)
    when each `w i` is isolated in `H'` (deg 2 in `H`) and satisfies `req (w i) ∈ {c0, c1}`. -/
private lemma extend_deleted_cycle {n : ℕ} {H : SimpleGraph (BV n)}
    (req forbid : BV n → Fin 3) {L : ℕ} [NeZero L] (hL : 3 ≤ L) (w : Fin L → BV n)
    (hw_inj : Function.Injective w)
    (hw_adj : ∀ i : Fin L, H.Adj (w i) (w (i + 1)))
    (hw_deg : ∀ i : Fin L, bdeg H (w i) = 2)
    (c0 c1 : Fin 3) (hc01 : c0 ≠ c1)
    (hreq : ∀ i : Fin L, req (w i) = c0 ∨ req (w i) = c1)
    {col' : BV n → BV n → Fin 3}
    (del : BV n → BV n → Prop)
    (hdel_def : ∀ x y, del x y ↔ ∃ i : Fin L, (x = w i ∧ y = w (i + 1)) ∨ (y = w i ∧ x = w (i + 1)))
    (hsym : ∀ x y, del x y → del y x)
    (hcol' : ValidDeranged (delEdges H del hsym) req forbid col') :
    ∃ col, ValidDeranged H req forbid col := by
  let H' := delEdges H del hsym
  have h1val : (1 : Fin L).val = 1 := by
    change 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
  have hw_step_ne : ∀ i : Fin L, w (i - 1) ≠ w (i + 1) := by
    intro i heq
    have hval := congrArg Fin.val (hw_inj heq)
    have hi := i.isLt
    have h1 : (i - 1).val = (L - 1 + i.val) % L := by
      rw [Fin.val_sub, h1val]
    have h2 : (i + 1).val = (i.val + 1) % L := by
      rw [Fin.val_add, h1val]
    rw [h1, h2] at hval
    by_cases hi0 : i.val = 0
    · rw [hi0, add_zero, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have hmod1 : (L - 1 + i.val) % L = i.val - 1 := by
        have : L - 1 + i.val = (i.val - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1] at hval
      by_cases hil : i.val + 1 = L
      · rw [hil, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hw_nbrs : ∀ i : Fin L, bNbrs H (w i) = {w (i - 1), w (i + 1)} := by
    intro i
    have hsub : ({w (i - 1), w (i + 1)} : Finset (BV n)) ⊆ bNbrs H (w i) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · have := hw_adj (i - 1); rw [sub_add_cancel] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj i⟩
    have hc : ({w (i - 1), w (i + 1)} : Finset (BV n)).card = (bNbrs H (w i)).card := by
      rw [Finset.card_pair (hw_step_ne i)]; exact (hw_deg i).symm
    exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
  have hnot_in_w_bdeg : ∀ x, (∀ i : Fin L, x ≠ w i) → bdeg H' x = bdeg H x := by
    intro x hx
    simp only [bdeg]; congr 1; ext y
    simp only [bNbrs, H', delEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.1
    · intro hxy; refine ⟨hxy, fun hd => ?_⟩
      obtain ⟨i, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := (hdel_def x y).mp hd
      · exact hx i rfl
      · exact hx (i + 1) rfl
  -- Define col: on deleted edge (w i, w (i+1)), put c0 at w i and c1 at w (i+1); else col'!
  let col : BV n → BV n → Fin 3 := fun x y =>
    if ∃ i : Fin L, x = w i ∧ y = w (i + 1) then c0
    else if ∃ i : Fin L, y = w i ∧ x = w (i + 1) then c1
    else col' x y
  have hcol_fwd : ∀ i : Fin L, col (w i) (w (i + 1)) = c0 := by
    intro i
    have hex : ∃ j : Fin L, w i = w j ∧ w (i + 1) = w (j + 1) := ⟨i, rfl, rfl⟩
    simp only [col, hex, ↓reduceIte]
  have hcol_bwd : ∀ i : Fin L, col (w (i + 1)) (w i) = c1 := by
    intro i
    have hno : ¬ ∃ j : Fin L, w (i + 1) = w j ∧ w i = w (j + 1) := by
      rintro ⟨j, h1, h2⟩
      have hj : j = i + 1 := (hw_inj h1).symm
      subst hj
      have hsub : w (i + 1 - 1) = w (i + 1 + 1) := by rw [add_sub_cancel_right]; exact h2
      exact hw_step_ne (i + 1) hsub
    have hex : ∃ j : Fin L, w i = w j ∧ w (i + 1) = w (j + 1) := ⟨i, rfl, rfl⟩
    simp only [col, hno, hex, ↓reduceIte]
  have hcol_out : ∀ x y, ¬ del x y → col x y = col' x y := by
    intro x y hnd
    have h1 : ¬ ∃ i : Fin L, x = w i ∧ y = w (i + 1) := fun ⟨i, h⟩ =>
      hnd ((hdel_def x y).mpr ⟨i, Or.inl h⟩)
    have h2 : ¬ ∃ i : Fin L, y = w i ∧ x = w (i + 1) := fun ⟨i, h⟩ =>
      hnd ((hdel_def x y).mpr ⟨i, Or.inr h⟩)
    simp [col, h1, h2]
  refine ⟨col, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hd : del x y
    · obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdel_def x y).mp hd
      · rw [hcol_fwd i, hcol_bwd i]; exact hc01
      · rw [hcol_bwd i, hcol_fwd i]; exact hc01.symm
    · rw [hcol_out x y hd, hcol_out y x (fun h => hd (hsym _ _ h))]
      exact hcol'.1 x y ⟨hxy, hd⟩
  · intro x y z hxy hxz hyz
    by_cases hx : ∃ i : Fin L, x = w i
    · obtain ⟨i, rfl⟩ := hx
      have hy_mem : y ∈ ({w (i - 1), w (i + 1)} : Finset (BV n)) := by
        rw [← hw_nbrs i]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have hz_mem : z ∈ ({w (i - 1), w (i + 1)} : Finset (BV n)) := by
        rw [← hw_nbrs i]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem hz_mem
      rcases hy_mem with rfl | rfl <;> rcases hz_mem with rfl | rfl
      · exact absurd rfl hyz
      · have hb : col (w i) (w (i - 1)) = c1 := by
          have := hcol_bwd (i - 1); rwa [sub_add_cancel] at this
        rw [hb, hcol_fwd i]; exact hc01.symm
      · have hb : col (w i) (w (i - 1)) = c1 := by
          have := hcol_bwd (i - 1); rwa [sub_add_cancel] at this
        rw [hcol_fwd i, hb]; exact hc01
      · exact absurd rfl hyz
    · push Not at hx
      have hnd1 : ¬ del x y := fun hd => by
        obtain ⟨i, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := (hdel_def x y).mp hd
        · exact hx i rfl
        · exact hx (i + 1) rfl
      have hnd2 : ¬ del x z := fun hd => by
        obtain ⟨i, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := (hdel_def x z).mp hd
        · exact hx i rfl
        · exact hx (i + 1) rfl
      rw [hcol_out x y hnd1, hcol_out x z hnd2]
      exact hcol'.2.1 x y z ⟨hxy, hnd1⟩ ⟨hxz, hnd2⟩ hyz
  · intro x hx2
    by_cases hx : ∃ i : Fin L, x = w i
    · obtain ⟨i, rfl⟩ := hx
      rcases hreq i with hr | hr
      · exact ⟨w (i + 1), hw_adj i, by rw [hcol_fwd i, hr]⟩
      · have ha : H.Adj (w i) (w (i - 1)) := by
          have := hw_adj (i - 1); rw [sub_add_cancel] at this; exact this.symm
        have hb : col (w i) (w (i - 1)) = c1 := by
          have := hcol_bwd (i - 1); rwa [sub_add_cancel] at this
        exact ⟨w (i - 1), ha, by rw [hb, hr]⟩
    · push Not at hx
      have hx2' : bdeg H' x = 2 := by rw [hnot_in_w_bdeg x hx]; exact hx2
      obtain ⟨y, hy', hcy⟩ := hcol'.2.2.1 x hx2'
      exact ⟨y, hy'.1, by rw [hcol_out x y hy'.2]; exact hcy⟩
  · intro x hx1 y hxy
    have hx : ∀ i : Fin L, x ≠ w i := fun i heq => by rw [heq, hw_deg i] at hx1; omega
    have hnd : ¬ del x y := fun hd => by
      obtain ⟨i, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := (hdel_def x y).mp hd
      · exact hx i rfl
      · exact hx (i + 1) rfl
    rw [hcol_out x y hnd]
    exact hcol'.2.2.2 x (by rw [hnot_in_w_bdeg x hx]; exact hx1) y ⟨hxy, hnd⟩

/-- Case 1 helper of Component 6: extending `ValidDeranged` across a single deleted edge `(v, u)`
    where `bdeg H v = 1`. -/
private lemma deranged_case_deg1 {n : ℕ} {H : SimpleGraph (BV n)}
    (hdeg3 : ∀ x, bdeg H x ≤ 3) (req forbid : BV n → Fin 3)
    {v u : BV n} (hv1 : bdeg H v = 1) (hvnbr : bNbrs H v = {u}) (hvu : H.Adj v u)
    (del : BV n → BV n → Prop)
    (hdel_def : ∀ x y, del x y ↔ (x = v ∧ y = u) ∨ (x = u ∧ y = v))
    (hsym : ∀ x y, del x y → del y x)
    {col' : BV n → BV n → Fin 3}
    (hcol' : ValidDeranged (delEdges H del hsym) req forbid col') :
    ∃ col, ValidDeranged H req forbid col := by
  let H' := delEdges H del hsym
  have hu_nbrs' : bNbrs H' u = (bNbrs H u).erase v := by
    ext y
    simp only [bNbrs, H', delEdges, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro ⟨huy, hnd⟩
      exact ⟨fun hyv => hnd ((hdel_def u y).mpr (Or.inr ⟨rfl, hyv⟩)), huy⟩
    · intro ⟨hyv, huy⟩
      refine ⟨huy, fun hd => ?_⟩
      rcases (hdel_def u y).mp hd with ⟨huv, _⟩ | ⟨_, h2⟩
      · exact hvu.ne huv.symm
      · exact hyv h2
  have hv_in_u : v ∈ bNbrs H u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.symm⟩
  have hdu' : bdeg H' u = bdeg H u - 1 := by
    simp only [bdeg, hu_nbrs', Finset.card_erase_of_mem hv_in_u]
  have hdx' : ∀ x, x ≠ v → x ≠ u → bNbrs H' x = bNbrs H x := by
    intro x hxv hxu; ext y
    simp only [bNbrs, H', delEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => h.1, fun hxy => ⟨hxy, fun hd => ?_⟩⟩
    rcases (hdel_def x y).mp hd with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxv h1
    · exact hxu h1
  have hdu_ge1 : 1 ≤ bdeg H u := Finset.card_pos.mpr ⟨v, hv_in_u⟩
  have hdu_le3 : bdeg H u ≤ 3 := hdeg3 u
  have hex_cu : ∃ cu : Fin 3,
      (∀ w, H'.Adj u w → cu ≠ col' u w) ∧
      (bdeg H u = 2 → (∃ w, H'.Adj u w ∧ col' u w = req u) ∨ cu = req u) ∧
      (bdeg H u = 1 → cu ≠ forbid u) := by
    have hdu_cases : bdeg H u = 1 ∨ bdeg H u = 2 ∨ bdeg H u = 3 := by omega
    rcases hdu_cases with hdu1 | hdu2 | hdu3
    · obtain ⟨cu, hcu⟩ := fin3_exists_ne_one (forbid u)
      refine ⟨cu, fun w hw => ?_, fun h => by omega, fun _ => hcu⟩
      have hw0 : bdeg H' u = 0 := by omega
      have hw_mem : w ∈ bNbrs H' u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [Finset.card_eq_zero.mp hw0] at hw_mem; exact absurd hw_mem (Finset.notMem_empty _)
    · have hdu1' : bdeg H' u = 1 := by omega
      obtain ⟨w0, hw0⟩ := bdeg_one_nbr hdu1'
      have hw0_adj : H'.Adj u w0 :=
        (Finset.mem_filter.mp (hw0 ▸ Finset.mem_singleton_self w0)).2
      by_cases hcw : col' u w0 = req u
      · obtain ⟨cu, hcu⟩ := fin3_exists_ne_one (col' u w0)
        refine ⟨cu, fun w hw => ?_, fun _ => Or.inl ⟨w0, hw0_adj, hcw⟩, fun h => by omega⟩
        have hww0 : w = w0 := Finset.mem_singleton.mp
          (hw0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        exact hww0 ▸ hcu
      · refine ⟨req u, fun w hw => ?_, fun _ => Or.inr rfl, fun h => by omega⟩
        have hww0 : w = w0 := Finset.mem_singleton.mp
          (hw0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        exact hww0 ▸ Ne.symm hcw
    · have hdu2' : bdeg H' u = 2 := by omega
      obtain ⟨w1, w2, _, hw12⟩ := bdeg_two_nbrs hdu2'
      obtain ⟨cu, hc1, hc2⟩ := fin3_exists_ne_two (col' u w1) (col' u w2)
      refine ⟨cu, fun w hw => ?_, fun h => by omega, fun h => by omega⟩
      have hmem : w ∈ ({w1, w2} : Finset (BV n)) := by
        rw [← hw12]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> assumption
  obtain ⟨cu, hcu_inj, hcu_req, hcu_forb⟩ := hex_cu
  obtain ⟨cv, hcv_ne, hcv_forb⟩ := fin3_exists_ne_two cu (forbid v)
  let col : BV n → BV n → Fin 3 := fun x y =>
    if x = u ∧ y = v then cu else if x = v ∧ y = u then cv else col' x y
  have hcol_uv : col u v = cu := by simp [col]
  have hcol_vu : col v u = cv := by simp [col, hvu.ne]
  have hcol_other : ∀ x y, ¬ del x y → col x y = col' x y := by
    intro x y hnd
    have h1 : ¬(x = u ∧ y = v) := fun h => hnd ((hdel_def x y).mpr (Or.inr h))
    have h2 : ¬(x = v ∧ y = u) := fun h => hnd ((hdel_def x y).mpr (Or.inl h))
    simp [col, h1, h2]
  refine ⟨col, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hd : del x y
    · rcases (hdel_def x y).mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcol_vu, hcol_uv]; exact hcv_ne
      · rw [hcol_uv, hcol_vu]; exact hcv_ne.symm
    · rw [hcol_other x y hd, hcol_other y x (fun h => hd (hsym _ _ h))]
      exact hcol'.1 x y ⟨hxy, hd⟩
  · intro x y z hxy hxz hyz
    by_cases hxv : x = v
    · subst x
      have hyu : y = u := Finset.mem_singleton.mp
        (hvnbr ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
      have hzu : z = u := Finset.mem_singleton.mp
        (hvnbr ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩)
      exact absurd (hyu.trans hzu.symm) hyz
    · by_cases hxu : x = u
      · subst x
        by_cases hyv : y = v
        · subst y
          have hzv : z ≠ v := hyz.symm
          have hndz : ¬ del u z := fun hd => by
            rcases (hdel_def u z).mp hd with ⟨h, _⟩ | ⟨_, h⟩
            · exact hvu.ne h.symm
            · exact hzv h
          rw [hcol_uv, hcol_other u z hndz]; exact hcu_inj z ⟨hxz, hndz⟩
        · by_cases hzv : z = v
          · subst z
            have hndy : ¬ del u y := fun hd => by
              rcases (hdel_def u y).mp hd with ⟨h, _⟩ | ⟨_, h⟩
              · exact hvu.ne h.symm
              · exact hyv h
            rw [hcol_uv, hcol_other u y hndy]; exact (hcu_inj y ⟨hxy, hndy⟩).symm
          · have hndy : ¬ del u y := fun hd => by
              rcases (hdel_def u y).mp hd with ⟨h, _⟩ | ⟨_, h⟩
              · exact hvu.ne h.symm
              · exact hyv h
            have hndz : ¬ del u z := fun hd => by
              rcases (hdel_def u z).mp hd with ⟨h, _⟩ | ⟨_, h⟩
              · exact hvu.ne h.symm
              · exact hzv h
            rw [hcol_other u y hndy, hcol_other u z hndz]
            exact hcol'.2.1 u y z ⟨hxy, hndy⟩ ⟨hxz, hndz⟩ hyz
      · have hndy : ¬ del x y := fun hd => by
          rcases (hdel_def x y).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hxv h; exact hxu h]
        have hndz : ¬ del x z := fun hd => by
          rcases (hdel_def x z).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hxv h; exact hxu h]
        rw [hcol_other x y hndy, hcol_other x z hndz]
        exact hcol'.2.1 x y z ⟨hxy, hndy⟩ ⟨hxz, hndz⟩ hyz
  · intro x hx2
    by_cases hxv : x = v
    · rw [hxv, hv1] at hx2; omega
    · by_cases hxu : x = u
      · subst x
        rcases hcu_req hx2 with ⟨w, hw', hcw⟩ | hcu_r
        · exact ⟨w, hw'.1, by rw [hcol_other u w hw'.2]; exact hcw⟩
        · exact ⟨v, hvu.symm, by rw [hcol_uv, hcu_r]⟩
      · have hx2' : bdeg H' x = 2 := by simp only [bdeg, hdx' x hxv hxu]; exact hx2
        obtain ⟨y, hy', hcy⟩ := hcol'.2.2.1 x hx2'
        exact ⟨y, hy'.1, by rw [hcol_other x y hy'.2]; exact hcy⟩
  · intro x hx1 y hxy
    by_cases hxv : x = v
    · subst x
      have hyu : y = u := Finset.mem_singleton.mp
        (hvnbr ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
      rw [hyu, hcol_vu]; exact hcv_forb
    · by_cases hxu : x = u
      · subst x
        have hyv : y = v := by
          have h1u : bNbrs H u = {v} := by
            have hc : ({v} : Finset (BV n)).card = (bNbrs H u).card := by
              rw [Finset.card_singleton]; exact hx1.symm
            exact (Finset.eq_of_subset_of_card_le
              (Finset.singleton_subset_iff.mpr hv_in_u) hc.ge).symm
          exact Finset.mem_singleton.mp
            (h1u ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
        rw [hyv, hcol_uv]; exact hcu_forb hx1
      · have hnd : ¬ del x y := fun hd => by
          rcases (hdel_def x y).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hxv h; exact hxu h]
        rw [hcol_other x y hnd]
        exact hcol'.2.2.2 x
          (by show (bNbrs H' x).card = 1; rw [hdx' x hxv hxu]; exact hx1) y ⟨hxy, hnd⟩

/-- Subcase 3(ii)-a (`z1 = z2`, `bdeg H z1 = 3`) helper of Component 6. -/
private lemma deranged_subcase_eq_deg3 {n : ℕ} {H : SimpleGraph (BV n)}
    (req forbid : BV n → Fin 3) (h1 : ∀ x, bdeg H x ≠ 1) (c0 : Fin 3)
    {k : ℕ} (hk2 : 2 ≤ k) {p : List (BV n)} (hplen : p.length = k)
    (v : Fin k → BV n) (hv_eq : ∀ i : Fin k, v i = p[i.val]'(hplen.symm ▸ i.isLt))
    (hv_inj : Function.Injective v) (hv_mem : ∀ i : Fin k, v i ∈ p)
    (hv_inS : ∀ i : Fin k, bdeg H (v i) = 2 ∧ req (v i) = c0)
    (hv_adj : ∀ i : ℕ, (hi : i + 1 < k) → H.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
    (hint_nbrs : ∀ i : Fin k, 0 < i.val → (hik : i.val + 1 < k) →
      bNbrs H (v i) = {v ⟨i.val - 1, by omega⟩, v ⟨i.val + 1, hik⟩})
    {z1 : BV n} (hz1_notp : z1 ∉ p)
    (hz1_adj : H.Adj z1 (v ⟨0, by omega⟩)) (hz2_adj : H.Adj (v ⟨k - 1, by omega⟩) z1)
    (hz3_d : bdeg H z1 = 3)
    (hnb0 : bNbrs H (v ⟨0, by omega⟩) = {z1, v ⟨1, by omega⟩})
    (hnbL : bNbrs H (v ⟨k - 1, by omega⟩) = {v ⟨k - 2, by omega⟩, z1})
    (del : BV n → BV n → Prop)
    (hdel_def : ∀ x y, del x y ↔
      (x = z1 ∧ y = v ⟨0, by omega⟩) ∨ (y = z1 ∧ x = v ⟨0, by omega⟩) ∨
      (x = v ⟨k - 1, by omega⟩ ∧ y = z1) ∨ (y = v ⟨k - 1, by omega⟩ ∧ x = z1) ∨
      (∃ i : ℕ, ∃ hi : i + 1 < k,
        (x = v ⟨i, by omega⟩ ∧ y = v ⟨i + 1, hi⟩) ∨
        (y = v ⟨i, by omega⟩ ∧ x = v ⟨i + 1, hi⟩)))
    (hsym : ∀ x y, del x y → del y x)
    (hout_del : ∀ x y, x ∉ p → x ≠ z1 → ¬ del x y)
    (hout_nbrs : ∀ x, x ∉ p → x ≠ z1 → bNbrs (delEdges H del hsym) x = bNbrs H x)
    {col' : BV n → BV n → Fin 3}
    (hcol' : ValidDeranged (delEdges H del hsym) req forbid col') :
    ∃ col, ValidDeranged H req forbid col := by
  let H' := delEdges H del hsym
  have hv0L_ne : v ⟨0, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
  have hz_nbrs' :
      bNbrs H' z1 = ((bNbrs H z1).erase (v ⟨0, by omega⟩)).erase (v ⟨k - 1, by omega⟩) := by
    ext y
    simp only [bNbrs, H', delEdges, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro ⟨hzy, hnd⟩
      refine ⟨fun h => hnd ((hdel_def z1 y).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))),
              fun h => hnd ((hdel_def z1 y).mpr (Or.inl ⟨rfl, h⟩)), hzy⟩
    · intro ⟨hyL, hy0, hzy⟩
      refine ⟨hzy, fun hd => ?_⟩
      rcases (hdel_def z1 y).mp hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨i, hi, ⟨h, _⟩ | ⟨_, h⟩⟩
      · exact hy0 h
      · exact hz1_notp (h ▸ hv_mem _)
      · exact hz1_notp (h ▸ hv_mem _)
      · exact hyL h
      · exact hz1_notp (h ▸ hv_mem _)
      · exact hz1_notp (h ▸ hv_mem _)
  have hv0_in_z : v ⟨0, by omega⟩ ∈ bNbrs H z1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_adj⟩
  have hvL_in_z : v ⟨k - 1, by omega⟩ ∈ (bNbrs H z1).erase (v ⟨0, by omega⟩) :=
    Finset.mem_erase.mpr ⟨hv0L_ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_adj.symm⟩⟩
  have hz_deg1' : bdeg H' z1 = 1 := by
    have hcard : (bNbrs H z1).card = 3 := hz3_d
    simp only [bdeg, hz_nbrs', Finset.card_erase_of_mem hvL_in_z,
      Finset.card_erase_of_mem hv0_in_z, hcard]
  obtain ⟨w_ext, hw_ext⟩ := bdeg_one_nbr hz_deg1'
  let a := col' z1 w_ext
  have hex_bd : ∃ b d : Fin 3, b ≠ a ∧ d ≠ a ∧ b ≠ d ∧ (a ≠ c0 → b = c0) := by
    by_cases ha : a = c0
    · obtain ⟨b, hb⟩ := fin3_exists_ne_one a
      obtain ⟨d, hd1, hd2⟩ := fin3_exists_ne_two a b
      exact ⟨b, d, hb, hd1, hd2.symm, fun h => absurd ha h⟩
    · obtain ⟨d, hd1, hd2⟩ := fin3_exists_ne_two a c0
      exact ⟨c0, d, Ne.symm ha, hd1, hd2.symm, fun _ => rfl⟩
  obtain ⟨b, d, hba, hda, hbd, hbc0⟩ := hex_bd
  let hd_c : Fin 3 := if a = c0 then c0 else d
  have hne_bh : b ≠ hd_c := by
    by_cases ha : a = c0
    · simp only [hd_c, ha, ↓reduceIte]; exact ha ▸ hba
    · simp only [hd_c, ha, ↓reduceIte]; exact hbd
  have hhas_c0 : b = c0 ∨ hd_c = c0 := by
    by_cases ha : a = c0
    · right; simp [hd_c, ha]
    · left; exact hbc0 ha
  let col : BV n → BV n → Fin 3 := fun x y =>
    if x = z1 ∧ y = v ⟨0, by omega⟩ then b
    else if x = v ⟨0, by omega⟩ ∧ y = z1 then hd_c
    else if x = v ⟨k - 1, by omega⟩ ∧ y = z1 then b
    else if x = z1 ∧ y = v ⟨k - 1, by omega⟩ then d
    else if ∃ i : ℕ, ∃ hi : i + 1 < k, x = v ⟨i, by omega⟩ ∧ y = v ⟨i + 1, hi⟩ then b
    else if ∃ i : ℕ, ∃ hi : i + 1 < k, y = v ⟨i, by omega⟩ ∧ x = v ⟨i + 1, hi⟩ then hd_c
    else col' x y
  have hc_zv0 : col z1 (v ⟨0, by omega⟩) = b := by simp [col]
  have hc_v0z : col (v ⟨0, by omega⟩) z1 = hd_c := by
    have hne : v ⟨0, by omega⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    simp [col, hne]
  have hc_vLz : col (v ⟨k - 1, by omega⟩) z1 = b := by
    have hne1 : v ⟨k - 1, by omega⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    simp [col, hne1, hv0L_ne.symm]
  have hc_zvL : col z1 (v ⟨k - 1, by omega⟩) = d := by
    have hne1 : z1 ≠ v ⟨k - 1, by omega⟩ := fun h => hz1_notp (h.symm ▸ hv_mem _)
    have hne2 : z1 ≠ v ⟨0, by omega⟩ := fun h => hz1_notp (h.symm ▸ hv_mem _)
    simp [col, hne1, hne2, hv0L_ne.symm]
  have hc_fwd : ∀ i (hi : i + 1 < k), col (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) = b := by
    intro i hi
    have h1' : v ⟨i, by omega⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    have h2' : v ⟨i + 1, hi⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    have hex : ∃ j : ℕ, ∃ hj : j + 1 < k,
        v ⟨i, by omega⟩ = v ⟨j, by omega⟩ ∧ v ⟨i + 1, hi⟩ = v ⟨j + 1, hj⟩ := ⟨i, hi, rfl, rfl⟩
    simp only [col, h1', h2', hex, false_and, and_false, ↓reduceIte]
  have hc_bwd : ∀ i (hi : i + 1 < k), col (v ⟨i + 1, hi⟩) (v ⟨i, by omega⟩) = hd_c := by
    intro i hi
    have h1' : v ⟨i + 1, hi⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    have h2' : v ⟨i, by omega⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    have hno : ¬ ∃ j, ∃ hj : j + 1 < k,
        v ⟨i + 1, hi⟩ = v ⟨j, by omega⟩ ∧ v ⟨i, by omega⟩ = v ⟨j + 1, hj⟩ := by
      rintro ⟨j, hj, e1, e2⟩
      have h1v := congrArg Fin.val (hv_inj e1); have h2v := congrArg Fin.val (hv_inj e2)
      dsimp only at h1v h2v; omega
    have hex : ∃ j : ℕ, ∃ hj : j + 1 < k,
        v ⟨i, by omega⟩ = v ⟨j, by omega⟩ ∧ v ⟨i + 1, hi⟩ = v ⟨j + 1, hj⟩ := ⟨i, hi, rfl, rfl⟩
    simp only [col, h1', h2', hno, hex, false_and, and_false, ↓reduceIte]
  have hc_out : ∀ x y, ¬ del x y → col x y = col' x y := by
    intro x y hnd
    have h1' : ¬(x = z1 ∧ y = v ⟨0, by omega⟩) := fun h => hnd ((hdel_def x y).mpr (Or.inl h))
    have h2' : ¬(x = v ⟨0, by omega⟩ ∧ y = z1) :=
      fun h => hnd ((hdel_def x y).mpr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
    have h3' : ¬(x = v ⟨k - 1, by omega⟩ ∧ y = z1) :=
      fun h => hnd ((hdel_def x y).mpr (Or.inr (Or.inr (Or.inl h))))
    have h4' : ¬(x = z1 ∧ y = v ⟨k - 1, by omega⟩) :=
      fun h => hnd ((hdel_def x y).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))))
    have h5' : ¬ ∃ i, ∃ hi : i + 1 < k, x = v ⟨i, by omega⟩ ∧ y = v ⟨i + 1, hi⟩ :=
      fun ⟨i, hi, h⟩ =>
        hnd ((hdel_def x y).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inl h⟩)))))
    have h6' : ¬ ∃ i, ∃ hi : i + 1 < k, y = v ⟨i, by omega⟩ ∧ x = v ⟨i + 1, hi⟩ :=
      fun ⟨i, hi, h⟩ =>
        hnd ((hdel_def x y).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inr h⟩)))))
    simp [col, h1', h2', h3', h4', h5', h6']
  refine ⟨col, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hd : del x y
    · rcases (hdel_def x y).mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hc_zv0, hc_v0z]; exact hne_bh
      · rw [hc_v0z, hc_zv0]; exact hne_bh.symm
      · rw [hc_vLz, hc_zvL]; exact hbd
      · rw [hc_zvL, hc_vLz]; exact hbd.symm
      · rw [hc_fwd i hi, hc_bwd i hi]; exact hne_bh
      · rw [hc_bwd i hi, hc_fwd i hi]; exact hne_bh.symm
    · rw [hc_out x y hd, hc_out y x (fun h => hd (hsym _ _ h))]
      exact hcol'.1 x y ⟨hxy, hd⟩
  · intro x y z hxy hxz hyz
    by_cases hxp : x ∈ p
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxp
      have hjk : j < k := hplen ▸ hj
      let i : Fin k := ⟨j, hjk⟩
      have hvi : p[j]'hj = v i := (hv_eq i).symm
      rw [hvi] at hxy hxz ⊢
      by_cases hi0 : j = 0
      · have heq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
        rw [heq] at hxy hxz ⊢
        have hy : y ∈ ({z1, v ⟨1, by omega⟩} : Finset (BV n)) := by
          rw [← hnb0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        have hz : z ∈ ({z1, v ⟨1, by omega⟩} : Finset (BV n)) := by
          rw [← hnb0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        · exact absurd rfl hyz
        · rw [hc_v0z, hc_fwd 0 (by omega)]; exact hne_bh.symm
        · rw [hc_fwd 0 (by omega), hc_v0z]; exact hne_bh
        · exact absurd rfl hyz
      · by_cases hiL : j + 1 < k
        · have hnb := hint_nbrs i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
          have hy : y ∈ ({v ⟨j - 1, by omega⟩, v ⟨j + 1, hiL⟩} : Finset (BV n)) := by
            rw [← hnb]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          have hz : z ∈ ({v ⟨j - 1, by omega⟩, v ⟨j + 1, hiL⟩} : Finset (BV n)) := by
            rw [← hnb]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
          have hi_eq : i = ⟨j - 1 + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
          have hb_eq : col (v i) (v ⟨j - 1, by omega⟩) = hd_c := by
            rw [hi_eq]; exact hc_bwd (j - 1) (by omega)
          rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
          · exact absurd rfl hyz
          · rw [hb_eq, hc_fwd j hiL]; exact hne_bh.symm
          · rw [hc_fwd j hiL, hb_eq]; exact hne_bh
          · exact absurd rfl hyz
        · have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
          rw [heq] at hxy hxz ⊢
          have hy : y ∈ ({v ⟨k - 2, by omega⟩, z1} : Finset (BV n)) := by
            rw [← hnbL]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          have hz : z ∈ ({v ⟨k - 2, by omega⟩, z1} : Finset (BV n)) := by
            rw [← hnbL]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
          have hi_eq : (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 2 + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hb_eq : col (v ⟨k - 1, by omega⟩) (v ⟨k - 2, by omega⟩) = hd_c := by
            rw [hi_eq]; exact hc_bwd (k - 2) (by omega)
          rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
          · exact absurd rfl hyz
          · rw [hb_eq, hc_vLz]; exact hne_bh.symm
          · rw [hc_vLz, hb_eq]; exact hne_bh
          · exact absurd rfl hyz
    · by_cases hxz1 : x = z1
      · subst x
        have hcls : ∀ w, H.Adj z1 w →
            (w = v ⟨0, by omega⟩ ∧ col z1 w = b) ∨
            (w = v ⟨k - 1, by omega⟩ ∧ col z1 w = d) ∨
            (w = w_ext ∧ col z1 w = a) := by
          intro w hzw
          by_cases hw0 : w = v ⟨0, by omega⟩
          · exact Or.inl ⟨hw0, hw0 ▸ hc_zv0⟩
          · by_cases hwL : w = v ⟨k - 1, by omega⟩
            · exact Or.inr (Or.inl ⟨hwL, hwL ▸ hc_zvL⟩)
            · have hwm : w ∈ bNbrs H' z1 := by
                rw [hz_nbrs', Finset.mem_erase, Finset.mem_erase]
                exact ⟨hwL, hw0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩⟩
              have hnd : ¬ del z1 w := (Finset.mem_filter.mp hwm).2.2
              rw [hw_ext, Finset.mem_singleton] at hwm
              exact Or.inr (Or.inr ⟨hwm, by rw [hc_out z1 w hnd, hwm]⟩)
        rcases hcls y hxy with ⟨rfl, hyc⟩ | ⟨rfl, hyc⟩ | ⟨rfl, hyc⟩ <;>
          rcases hcls z hxz with ⟨rfl, hzc⟩ | ⟨rfl, hzc⟩ | ⟨rfl, hzc⟩
        · exact absurd rfl hyz
        · rw [hyc, hzc]; exact hbd
        · rw [hyc, hzc]; exact hba
        · rw [hyc, hzc]; exact hbd.symm
        · exact absurd rfl hyz
        · rw [hyc, hzc]; exact hda
        · rw [hyc, hzc]; exact hba.symm
        · rw [hyc, hzc]; exact hda.symm
        · exact absurd rfl hyz
      · have hndy := hout_del x y hxp hxz1
        have hndz := hout_del x z hxp hxz1
        rw [hc_out x y hndy, hc_out x z hndz]
        exact hcol'.2.1 x y z ⟨hxy, hndy⟩ ⟨hxz, hndz⟩ hyz
  · intro x hx2
    by_cases hxp : x ∈ p
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxp
      have hjk : j < k := hplen ▸ hj
      let i : Fin k := ⟨j, hjk⟩
      rw [(hv_eq i).symm, (hv_inS i).2]
      by_cases hi0 : j = 0
      · have heq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
        rw [heq]
        rcases hhas_c0 with hb0 | hh0
        · exact ⟨v ⟨1, by omega⟩, hv_adj 0 (by omega), by rw [hc_fwd 0 (by omega), hb0]⟩
        · exact ⟨z1, hz1_adj.symm, by rw [hc_v0z, hh0]⟩
      · by_cases hiL : j + 1 < k
        · rcases hhas_c0 with hb0 | hh0
          · exact ⟨v ⟨j + 1, hiL⟩, hv_adj j hiL, by rw [hc_fwd j hiL, hb0]⟩
          · have hi_eq : i = ⟨j - 1 + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
            have ha := (hv_adj (j - 1) (by omega)).symm
            rw [← hi_eq] at ha
            exact ⟨v ⟨j - 1, by omega⟩, ha, by rw [hi_eq, hc_bwd (j - 1) (by omega), hh0]⟩
        · have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
          rw [heq]
          rcases hhas_c0 with hb0 | hh0
          · exact ⟨z1, hz2_adj, by rw [hc_vLz, hb0]⟩
          · have hi_eq : (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 2 + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have ha := (hv_adj (k - 2) (by omega)).symm
            rw [← hi_eq] at ha
            exact ⟨v ⟨k - 2, by omega⟩, ha, by rw [hi_eq, hc_bwd (k - 2) (by omega), hh0]⟩
    · have hxz1 : x ≠ z1 := fun h => by rw [h, hz3_d] at hx2; omega
      have hx2' : bdeg H' x = 2 := by
        show (bNbrs (delEdges H del hsym) x).card = 2
        rw [hout_nbrs x hxp hxz1]; exact hx2
      obtain ⟨y, hy', hcy⟩ := hcol'.2.2.1 x hx2'
      exact ⟨y, hy'.1, by rw [hc_out x y hy'.2]; exact hcy⟩
  · intro x hx1; exact absurd hx1 (h1 x)

/-- Subcase 3(ii)-b (`z1 ≠ z2`) helper of Component 6. -/
private lemma deranged_subcase_ne {n : ℕ} {H : SimpleGraph (BV n)}
    (req forbid : BV n → Fin 3) (h1 : ∀ x, bdeg H x ≠ 1) (c0 : Fin 3)
    {k : ℕ} (hk_ge1 : 1 ≤ k) {p : List (BV n)} (hplen : p.length = k)
    (v : Fin k → BV n) (hv_eq : ∀ i : Fin k, v i = p[i.val]'(hplen.symm ▸ i.isLt))
    (hv_inj : Function.Injective v) (hv_mem : ∀ i : Fin k, v i ∈ p)
    (hv_inS : ∀ i : Fin k, bdeg H (v i) = 2 ∧ req (v i) = c0)
    (hv_adj : ∀ i : ℕ, (hi : i + 1 < k) → H.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
    (hint_nbrs : ∀ i : Fin k, 0 < i.val → (hik : i.val + 1 < k) →
      bNbrs H (v i) = {v ⟨i.val - 1, by omega⟩, v ⟨i.val + 1, hik⟩})
    {z1 z2 : BV n} (hz12 : z1 ≠ z2) (hz1_notp : z1 ∉ p) (hz2_notp : z2 ∉ p)
    (hz1_adj : H.Adj z1 (v ⟨0, by omega⟩)) (hz2_adj : H.Adj (v ⟨k - 1, by omega⟩) z2)
    (hz1_deg : bdeg H z1 = 2 ∨ bdeg H z1 = 3) (hz2_deg : bdeg H z2 = 2 ∨ bdeg H z2 = 3)
    (hz1_notS : ¬ (bdeg H z1 = 2 ∧ req z1 = c0))
    (hk1_nbrs : k = 1 → bNbrs H (v ⟨0, by omega⟩) = {z1, z2})
    (hk2_nbrs : (hk2 : 2 ≤ k) → bNbrs H (v ⟨0, by omega⟩) = {z1, v ⟨1, by omega⟩} ∧
      bNbrs H (v ⟨k - 1, by omega⟩) = {v ⟨k - 2, by omega⟩, z2})
    (del : BV n → BV n → Prop)
    (hdel_def : ∀ x y, del x y ↔
      (x = z1 ∧ y = v ⟨0, by omega⟩) ∨ (y = z1 ∧ x = v ⟨0, by omega⟩) ∨
      (x = v ⟨k - 1, by omega⟩ ∧ y = z2) ∨ (y = v ⟨k - 1, by omega⟩ ∧ x = z2) ∨
      (∃ i : ℕ, ∃ hi : i + 1 < k,
        (x = v ⟨i, by omega⟩ ∧ y = v ⟨i + 1, hi⟩) ∨
        (y = v ⟨i, by omega⟩ ∧ x = v ⟨i + 1, hi⟩)))
    (hsym : ∀ x y, del x y → del y x)
    (hout_del : ∀ x y, x ∉ p → x ≠ z1 → x ≠ z2 → ¬ del x y)
    (hout_nbrs : ∀ x, x ∉ p → x ≠ z1 → x ≠ z2 → bNbrs (delEdges H del hsym) x = bNbrs H x)
    (d1 : Fin 3) (hd1_c0 : d1 ≠ c0) (hd1_f : d1 ≠ req z1)
    (req' forbid' : BV n → Fin 3)
    (hreq' : ∀ x, req' x = if x = z1 then c0 else req x)
    (hforbid' : ∀ x, forbid' x = if x = z1 then d1 else forbid x)
    {col' : BV n → BV n → Fin 3}
    (hcol' : ValidDeranged (delEdges H del hsym) req' forbid' col') :
    ∃ col, ValidDeranged H req forbid col := by
  let H' := delEdges H del hsym
  have hz1_nbrs' : bNbrs H' z1 = (bNbrs H z1).erase (v ⟨0, by omega⟩) := by
    ext y
    simp only [bNbrs, H', delEdges, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro ⟨hzy, hnd⟩; exact ⟨fun h => hnd ((hdel_def z1 y).mpr (Or.inl ⟨rfl, h⟩)), hzy⟩
    · intro ⟨hy0, hzy⟩
      refine ⟨hzy, fun hd => ?_⟩
      rcases (hdel_def z1 y).mp hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ |
          ⟨i, hi, ⟨h, _⟩ | ⟨_, h⟩⟩
      · exact hy0 h
      · exact hz1_notp (h ▸ hv_mem _)
      · exact hz1_notp (h ▸ hv_mem _)
      · exact hz12 h
      · exact hz1_notp (h ▸ hv_mem _)
      · exact hz1_notp (h ▸ hv_mem _)
  have hz2_nbrs' : bNbrs H' z2 = (bNbrs H z2).erase (v ⟨k - 1, by omega⟩) := by
    ext y
    simp only [bNbrs, H', delEdges, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro ⟨hzy, hnd⟩
      exact ⟨fun h => hnd ((hdel_def z2 y).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))), hzy⟩
    · intro ⟨hyL, hzy⟩
      refine ⟨hzy, fun hd => ?_⟩
      rcases (hdel_def z2 y).mp hd with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨i, hi, ⟨h, _⟩ | ⟨_, h⟩⟩
      · exact hz12 h.symm
      · exact hz2_notp (h ▸ hv_mem _)
      · exact hz2_notp (h ▸ hv_mem _)
      · exact hyL h
      · exact hz2_notp (h ▸ hv_mem _)
      · exact hz2_notp (h ▸ hv_mem _)
  have hv0_in_z1 : v ⟨0, by omega⟩ ∈ bNbrs H z1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_adj⟩
  have hvL_in_z2 : v ⟨k - 1, by omega⟩ ∈ bNbrs H z2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_adj.symm⟩
  have hdz1' : bdeg H' z1 = bdeg H z1 - 1 := by
    simp only [bdeg, hz1_nbrs', Finset.card_erase_of_mem hv0_in_z1]
  have hdz2' : bdeg H' z2 = bdeg H z2 - 1 := by
    simp only [bdeg, hz2_nbrs', Finset.card_erase_of_mem hvL_in_z2]
  have hex_a1 : ∃ a1 : Fin 3, a1 ≠ c0 ∧
      (∀ w, H'.Adj z1 w → a1 ≠ col' z1 w) ∧
      (bdeg H z1 = 2 → (∃ w, H'.Adj z1 w ∧ col' z1 w = req z1) ∨ a1 = req z1) := by
    rcases hz1_deg with hz1_2 | hz1_3
    · have hf1_ne : req z1 ≠ c0 := fun h => hz1_notS ⟨hz1_2, h⟩
      have hd1' : bdeg H' z1 = 1 := by omega
      obtain ⟨w1, hw1⟩ := bdeg_one_nbr hd1'
      have hw1_adj : H'.Adj z1 w1 :=
        (Finset.mem_filter.mp (hw1 ▸ Finset.mem_singleton_self w1)).2
      have hne_d1 : col' z1 w1 ≠ d1 := by
        have := hcol'.2.2.2 z1 hd1' w1 hw1_adj
        rw [hforbid' z1] at this; simpa using this
      by_cases hx1 : col' z1 w1 = c0
      · refine ⟨req z1, hf1_ne, fun w hw => ?_, fun _ => Or.inr rfl⟩
        have hww1 : w = w1 := Finset.mem_singleton.mp
          (hw1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        rw [hww1, hx1]; exact hf1_ne
      · have hcol_eq_req : col' z1 w1 = req z1 := by
          apply Fin.ext
          have h1v : (col' z1 w1).val ≠ d1.val := fun h => hne_d1 (Fin.ext h)
          have h2v : (col' z1 w1).val ≠ c0.val := fun h => hx1 (Fin.ext h)
          have h3v : (req z1).val ≠ c0.val := fun h => hf1_ne (Fin.ext h)
          have h4v : d1.val ≠ c0.val := fun h => hd1_c0 (Fin.ext h)
          have h5v : d1.val ≠ (req z1).val := fun h => hd1_f (Fin.ext h)
          have := (col' z1 w1).isLt; have := (req z1).isLt; have := d1.isLt; have := c0.isLt
          omega
        refine ⟨d1, hd1_c0, fun w hw => ?_, fun _ => Or.inl ⟨w1, hw1_adj, hcol_eq_req⟩⟩
        have hww1 : w = w1 := Finset.mem_singleton.mp
          (hw1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        rw [hww1]; exact hne_d1.symm
    · have hd2' : bdeg H' z1 = 2 := by omega
      obtain ⟨w1, w2, _, hw12⟩ := bdeg_two_nbrs hd2'
      obtain ⟨wc, hwc_adj, hwc_col⟩ := hcol'.2.2.1 z1 hd2'
      have hwc_c0 : col' z1 wc = c0 := by rw [hreq' z1] at hwc_col; simpa using hwc_col
      obtain ⟨a1, ha1_1, ha1_2⟩ := fin3_exists_ne_two (col' z1 w1) (col' z1 w2)
      have ha1_all : ∀ w, H'.Adj z1 w → a1 ≠ col' z1 w := by
        intro w hw
        have hmem : w ∈ ({w1, w2} : Finset (BV n)) := by
          rw [← hw12]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> assumption
      exact ⟨a1, hwc_c0 ▸ ha1_all wc hwc_adj, ha1_all, fun h => by omega⟩
  have hex_a2 : ∃ a2 : Fin 3,
      (∀ w, H'.Adj z2 w → a2 ≠ col' z2 w) ∧
      (bdeg H z2 = 2 → (∃ w, H'.Adj z2 w ∧ col' z2 w = req z2) ∨ a2 = req z2) := by
    rcases hz2_deg with hz2_2 | hz2_3
    · have hd1' : bdeg H' z2 = 1 := by rw [hdz2', hz2_2]
      obtain ⟨w2, hw2⟩ := bdeg_one_nbr hd1'
      have hw2_adj : H'.Adj z2 w2 :=
        (Finset.mem_filter.mp (hw2 ▸ Finset.mem_singleton_self w2)).2
      by_cases hcw : col' z2 w2 = req z2
      · obtain ⟨a2, ha2⟩ := fin3_exists_ne_one (col' z2 w2)
        refine ⟨a2, fun w hw => ?_, fun _ => Or.inl ⟨w2, hw2_adj, hcw⟩⟩
        have hww2 : w = w2 := Finset.mem_singleton.mp
          (hw2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        exact hww2 ▸ ha2
      · refine ⟨req z2, fun w hw => ?_, fun _ => Or.inr rfl⟩
        have hww2 : w = w2 := Finset.mem_singleton.mp
          (hw2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        exact hww2 ▸ Ne.symm hcw
    · have hd2' : bdeg H' z2 = 2 := by rw [hdz2', hz2_3]
      obtain ⟨w1, w2, _, hw12⟩ := bdeg_two_nbrs hd2'
      obtain ⟨a2, ha2_1, ha2_2⟩ := fin3_exists_ne_two (col' z2 w1) (col' z2 w2)
      refine ⟨a2, fun w hw => ?_, fun h => by omega⟩
      have hmem : w ∈ ({w1, w2} : Finset (BV n)) := by
        rw [← hw12]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> assumption
  obtain ⟨a1, ha1_ne0, ha1_inj, ha1_req⟩ := hex_a1
  obtain ⟨a2, ha2_inj, ha2_req⟩ := hex_a2
  let b : Fin 3 := c0 + 1
  have hb_ne0 : b ≠ c0 := (fin3_ne_add_one c0).symm
  obtain ⟨cstar, hcs_ne0, hcs_nea2⟩ := fin3_exists_ne_two c0 a2
  let col : BV n → BV n → Fin 3 := fun x y =>
    if x = z1 ∧ y = v ⟨0, by omega⟩ then a1
    else if x = v ⟨0, by omega⟩ ∧ y = z1 then c0
    else if x = v ⟨k - 1, by omega⟩ ∧ y = z2 then cstar
    else if x = z2 ∧ y = v ⟨k - 1, by omega⟩ then a2
    else if ∃ i : ℕ, ∃ hi : i + 1 < k, x = v ⟨i, by omega⟩ ∧ y = v ⟨i + 1, hi⟩ then b
    else if ∃ i : ℕ, ∃ hi : i + 1 < k, y = v ⟨i, by omega⟩ ∧ x = v ⟨i + 1, hi⟩ then c0
    else col' x y
  have hc_z1v0 : col z1 (v ⟨0, by omega⟩) = a1 := by simp [col]
  have hc_v0z1 : col (v ⟨0, by omega⟩) z1 = c0 := by
    have hne : v ⟨0, by omega⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    simp [col, hne]
  have hc_vLz2 : col (v ⟨k - 1, by omega⟩) z2 = cstar := by
    have hne1 : v ⟨k - 1, by omega⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    simp [col, hne1, hz12.symm]
  have hc_z2vL : col z2 (v ⟨k - 1, by omega⟩) = a2 := by
    have hne1 : z2 ≠ v ⟨k - 1, by omega⟩ := fun h => hz2_notp (h.symm ▸ hv_mem _)
    have hne2 : z2 ≠ v ⟨0, by omega⟩ := fun h => hz2_notp (h.symm ▸ hv_mem _)
    simp [col, hz12.symm, hne1, hne2]
  have hc_fwd : ∀ i (hi : i + 1 < k), col (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) = b := by
    intro i hi
    have h1' : v ⟨i, by omega⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    have h2' : v ⟨i + 1, hi⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    have h3' : v ⟨i, by omega⟩ ≠ z2 := fun h => hz2_notp (h ▸ hv_mem _)
    have h4' : v ⟨i + 1, hi⟩ ≠ z2 := fun h => hz2_notp (h ▸ hv_mem _)
    have hex : ∃ j : ℕ, ∃ hj : j + 1 < k,
        v ⟨i, by omega⟩ = v ⟨j, by omega⟩ ∧ v ⟨i + 1, hi⟩ = v ⟨j + 1, hj⟩ := ⟨i, hi, rfl, rfl⟩
    simp only [col, h1', h2', h3', h4', hex, false_and, and_false, ↓reduceIte]
  have hc_bwd : ∀ i (hi : i + 1 < k), col (v ⟨i + 1, hi⟩) (v ⟨i, by omega⟩) = c0 := by
    intro i hi
    have h1' : v ⟨i + 1, hi⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    have h2' : v ⟨i, by omega⟩ ≠ z1 := fun h => hz1_notp (h ▸ hv_mem _)
    have h3' : v ⟨i + 1, hi⟩ ≠ z2 := fun h => hz2_notp (h ▸ hv_mem _)
    have h4' : v ⟨i, by omega⟩ ≠ z2 := fun h => hz2_notp (h ▸ hv_mem _)
    have hno : ¬ ∃ j, ∃ hj : j + 1 < k,
        v ⟨i + 1, hi⟩ = v ⟨j, by omega⟩ ∧ v ⟨i, by omega⟩ = v ⟨j + 1, hj⟩ := by
      rintro ⟨j, hj, e1, e2⟩
      have h1v := congrArg Fin.val (hv_inj e1); have h2v := congrArg Fin.val (hv_inj e2)
      dsimp only at h1v h2v; omega
    have hex : ∃ j : ℕ, ∃ hj : j + 1 < k,
        v ⟨i, by omega⟩ = v ⟨j, by omega⟩ ∧ v ⟨i + 1, hi⟩ = v ⟨j + 1, hj⟩ := ⟨i, hi, rfl, rfl⟩
    simp only [col, h1', h2', h3', h4', hno, hex, false_and, and_false, ↓reduceIte]
  have hc_out : ∀ x y, ¬ del x y → col x y = col' x y := by
    intro x y hnd
    have h1' : ¬(x = z1 ∧ y = v ⟨0, by omega⟩) := fun h => hnd ((hdel_def x y).mpr (Or.inl h))
    have h2' : ¬(x = v ⟨0, by omega⟩ ∧ y = z1) :=
      fun h => hnd ((hdel_def x y).mpr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
    have h3' : ¬(x = v ⟨k - 1, by omega⟩ ∧ y = z2) :=
      fun h => hnd ((hdel_def x y).mpr (Or.inr (Or.inr (Or.inl h))))
    have h4' : ¬(x = z2 ∧ y = v ⟨k - 1, by omega⟩) :=
      fun h => hnd ((hdel_def x y).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))))
    have h5' : ¬ ∃ i, ∃ hi : i + 1 < k, x = v ⟨i, by omega⟩ ∧ y = v ⟨i + 1, hi⟩ :=
      fun ⟨i, hi, h⟩ =>
        hnd ((hdel_def x y).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inl h⟩)))))
    have h6' : ¬ ∃ i, ∃ hi : i + 1 < k, y = v ⟨i, by omega⟩ ∧ x = v ⟨i + 1, hi⟩ :=
      fun ⟨i, hi, h⟩ =>
        hnd ((hdel_def x y).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inr h⟩)))))
    simp [col, h1', h2', h3', h4', h5', h6']
  refine ⟨col, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hd : del x y
    · rcases (hdel_def x y).mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hc_z1v0, hc_v0z1]; exact ha1_ne0
      · rw [hc_v0z1, hc_z1v0]; exact ha1_ne0.symm
      · rw [hc_vLz2, hc_z2vL]; exact hcs_nea2
      · rw [hc_z2vL, hc_vLz2]; exact hcs_nea2.symm
      · rw [hc_fwd i hi, hc_bwd i hi]; exact hb_ne0
      · rw [hc_bwd i hi, hc_fwd i hi]; exact hb_ne0.symm
    · rw [hc_out x y hd, hc_out y x (fun h => hd (hsym _ _ h))]
      exact hcol'.1 x y ⟨hxy, hd⟩
  · intro x y z hxy hxz hyz
    by_cases hxp : x ∈ p
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxp
      have hjk : j < k := hplen ▸ hj
      let i : Fin k := ⟨j, hjk⟩
      rw [(hv_eq i).symm] at hxy hxz ⊢
      by_cases hk1 : k = 1
      · have heq0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
        have heqL : (⟨0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq0] at hxy hxz ⊢
        have hy : y ∈ ({z1, z2} : Finset (BV n)) := by
          rw [← hk1_nbrs hk1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        have hz : z ∈ ({z1, z2} : Finset (BV n)) := by
          rw [← hk1_nbrs hk1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        · exact absurd rfl hyz
        · rw [hc_v0z1, heqL, hc_vLz2]; exact hcs_ne0.symm
        · rw [heqL, hc_vLz2, ← heqL, hc_v0z1]; exact hcs_ne0
        · exact absurd rfl hyz
      · have hk2 : 2 ≤ k := by omega
        by_cases hi0 : j = 0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
          rw [heq] at hxy hxz ⊢
          have hy : y ∈ ({z1, v ⟨1, by omega⟩} : Finset (BV n)) := by
            rw [← (hk2_nbrs hk2).1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          have hz : z ∈ ({z1, v ⟨1, by omega⟩} : Finset (BV n)) := by
            rw [← (hk2_nbrs hk2).1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
          rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
          · exact absurd rfl hyz
          · rw [hc_v0z1, hc_fwd 0 (by omega)]; exact hb_ne0.symm
          · rw [hc_fwd 0 (by omega), hc_v0z1]; exact hb_ne0
          · exact absurd rfl hyz
        · by_cases hiL : j + 1 < k
          · have hnb := hint_nbrs i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
            have hy : y ∈ ({v ⟨j - 1, by omega⟩, v ⟨j + 1, hiL⟩} : Finset (BV n)) := by
              rw [← hnb]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
            have hz : z ∈ ({v ⟨j - 1, by omega⟩, v ⟨j + 1, hiL⟩} : Finset (BV n)) := by
              rw [← hnb]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
            have hi_eq : i = ⟨j - 1 + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
            have hb_eq : col (v i) (v ⟨j - 1, by omega⟩) = c0 := by
              rw [hi_eq]; exact hc_bwd (j - 1) (by omega)
            rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
            · exact absurd rfl hyz
            · rw [hb_eq, hc_fwd j hiL]; exact hb_ne0.symm
            · rw [hc_fwd j hiL, hb_eq]; exact hb_ne0
            · exact absurd rfl hyz
          · have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
            rw [heq] at hxy hxz ⊢
            have hy : y ∈ ({v ⟨k - 2, by omega⟩, z2} : Finset (BV n)) := by
              rw [← (hk2_nbrs hk2).2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
            have hz : z ∈ ({v ⟨k - 2, by omega⟩, z2} : Finset (BV n)) := by
              rw [← (hk2_nbrs hk2).2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
            have hi_eq : (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 2 + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hb_eq : col (v ⟨k - 1, by omega⟩) (v ⟨k - 2, by omega⟩) = c0 := by
              rw [hi_eq]; exact hc_bwd (k - 2) (by omega)
            rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
            · exact absurd rfl hyz
            · rw [hb_eq, hc_vLz2]; exact hcs_ne0.symm
            · rw [hc_vLz2, hb_eq]; exact hcs_ne0
            · exact absurd rfl hyz
    · by_cases hxz1 : x = z1
      · subst x
        have hnd_of_ne : ∀ w, w ≠ v ⟨0, by omega⟩ → H.Adj z1 w → ¬ del z1 w := by
          intro w hw hzw
          have hwm : w ∈ bNbrs H' z1 := by
            rw [hz1_nbrs', Finset.mem_erase]
            exact ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩⟩
          exact (Finset.mem_filter.mp hwm).2.2
        by_cases hy0 : y = v ⟨0, by omega⟩
        · subst y
          have hndz := hnd_of_ne z hyz.symm hxz
          rw [hc_z1v0, hc_out z1 z hndz]; exact ha1_inj z ⟨hxz, hndz⟩
        · by_cases hz0 : z = v ⟨0, by omega⟩
          · subst z
            have hndy := hnd_of_ne y hy0 hxy
            rw [hc_z1v0, hc_out z1 y hndy]; exact (ha1_inj y ⟨hxy, hndy⟩).symm
          · have hndy := hnd_of_ne y hy0 hxy; have hndz := hnd_of_ne z hz0 hxz
            rw [hc_out z1 y hndy, hc_out z1 z hndz]
            exact hcol'.2.1 z1 y z ⟨hxy, hndy⟩ ⟨hxz, hndz⟩ hyz
      · by_cases hxz2 : x = z2
        · subst x
          have hnd_of_ne : ∀ w, w ≠ v ⟨k - 1, by omega⟩ → H.Adj z2 w → ¬ del z2 w := by
            intro w hw hzw
            have hwm : w ∈ bNbrs H' z2 := by
              rw [hz2_nbrs', Finset.mem_erase]
              exact ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩⟩
            exact (Finset.mem_filter.mp hwm).2.2
          by_cases hyL : y = v ⟨k - 1, by omega⟩
          · subst y
            have hndz := hnd_of_ne z hyz.symm hxz
            rw [hc_z2vL, hc_out z2 z hndz]; exact ha2_inj z ⟨hxz, hndz⟩
          · by_cases hzL : z = v ⟨k - 1, by omega⟩
            · subst z
              have hndy := hnd_of_ne y hyL hxy
              rw [hc_z2vL, hc_out z2 y hndy]; exact (ha2_inj y ⟨hxy, hndy⟩).symm
            · have hndy := hnd_of_ne y hyL hxy; have hndz := hnd_of_ne z hzL hxz
              rw [hc_out z2 y hndy, hc_out z2 z hndz]
              exact hcol'.2.1 z2 y z ⟨hxy, hndy⟩ ⟨hxz, hndz⟩ hyz
        · have hndy := hout_del x y hxp hxz1 hxz2
          have hndz := hout_del x z hxp hxz1 hxz2
          rw [hc_out x y hndy, hc_out x z hndz]
          exact hcol'.2.1 x y z ⟨hxy, hndy⟩ ⟨hxz, hndz⟩ hyz
  · intro x hx2
    by_cases hxp : x ∈ p
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxp
      have hjk : j < k := hplen ▸ hj
      let i : Fin k := ⟨j, hjk⟩
      rw [(hv_eq i).symm, (hv_inS i).2]
      by_cases hi0 : j = 0
      · have heq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
        rw [heq]; exact ⟨z1, hz1_adj.symm, hc_v0z1⟩
      · have hi_eq : i = ⟨j - 1 + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
        have ha := (hv_adj (j - 1) (by omega)).symm
        rw [← hi_eq] at ha
        exact ⟨v ⟨j - 1, by omega⟩, ha, by rw [hi_eq]; exact hc_bwd (j - 1) (by omega)⟩
    · by_cases hxz1 : x = z1
      · subst x
        rcases ha1_req hx2 with ⟨w, hw', hcw⟩ | ha1_r
        · exact ⟨w, hw'.1, by rw [hc_out z1 w hw'.2]; exact hcw⟩
        · exact ⟨v ⟨0, by omega⟩, hz1_adj, by rw [hc_z1v0, ha1_r]⟩
      · by_cases hxz2 : x = z2
        · subst x
          rcases ha2_req hx2 with ⟨w, hw', hcw⟩ | ha2_r
          · exact ⟨w, hw'.1, by rw [hc_out z2 w hw'.2]; exact hcw⟩
          · exact ⟨v ⟨k - 1, by omega⟩, hz2_adj.symm, by rw [hc_z2vL, ha2_r]⟩
        · have hx2' : bdeg H' x = 2 := by
            show (bNbrs (delEdges H del hsym) x).card = 2
            rw [hout_nbrs x hxp hxz1 hxz2]; exact hx2
          obtain ⟨y, hy', hcy⟩ := hcol'.2.2.1 x hx2'
          have hreq_eq : req' x = req x := by rw [hreq' x]; simp [hxz1]
          exact ⟨y, hy'.1, by rw [hc_out x y hy'.2, hcy, hreq_eq]⟩
  · intro x hx1; exact absurd hx1 (h1 x)

/-- Subcase 3(ii)-a (`z1 = z2`, `bdeg H z1 = 2`) helper of Component 6. -/
private lemma deranged_subcase_eq_deg2 {n : ℕ} {H : SimpleGraph (BV n)}
    (req forbid : BV n → Fin 3) (c0 : Fin 3)
    {k : ℕ} (hk2 : 2 ≤ k) {p : List (BV n)}
    (v : Fin k → BV n) (hv_inj : Function.Injective v) (hv_mem : ∀ i : Fin k, v i ∈ p)
    (hv_inS : ∀ i : Fin k, bdeg H (v i) = 2 ∧ req (v i) = c0)
    (hv_adj : ∀ i : ℕ, (hi : i + 1 < k) → H.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
    {z1 : BV n} (hz1_notp : z1 ∉ p)
    (hz1_adj : H.Adj z1 (v ⟨0, by omega⟩)) (hz2_adj : H.Adj (v ⟨k - 1, by omega⟩) z1)
    (hz2_d : bdeg H z1 = 2) (hreq_ne : req z1 ≠ c0)
    (del : BV n → BV n → Prop)
    (hdel_def : ∀ x y, del x y ↔
      (x = z1 ∧ y = v ⟨0, by omega⟩) ∨ (y = z1 ∧ x = v ⟨0, by omega⟩) ∨
      (x = v ⟨k - 1, by omega⟩ ∧ y = z1) ∨ (y = v ⟨k - 1, by omega⟩ ∧ x = z1) ∨
      (∃ i : ℕ, ∃ hi : i + 1 < k,
        (x = v ⟨i, by omega⟩ ∧ y = v ⟨i + 1, hi⟩) ∨
        (y = v ⟨i, by omega⟩ ∧ x = v ⟨i + 1, hi⟩)))
    (hsym : ∀ x y, del x y → del y x)
    {col' : BV n → BV n → Fin 3}
    (hcol' : ValidDeranged (delEdges H del hsym) req forbid col') :
    ∃ col, ValidDeranged H req forbid col := by
  have h1k1 : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
  let w : Fin (k + 1) → BV n := fun i =>
    if hi : i.val = 0 then z1 else v ⟨i.val - 1, by omega⟩
  have hw_inj : Function.Injective w := by
    intro i j hij
    simp only [w] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (hi.trans hj.symm)
    · exact False.elim (hz1_notp (hij ▸ hv_mem _))
    · exact False.elim (hz1_notp (hij.symm ▸ hv_mem _))
    · have := congrArg Fin.val (hv_inj hij); dsimp only at this; exact Fin.ext (by omega)
  have hw_adj : ∀ i : Fin (k + 1), H.Adj (w i) (w (i + 1)) := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi1 : (i + 1).val = 1 := by
        rw [Fin.val_add, hi0, h1k1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
      simp only [w, hi0, ↓reduceDIte, show (i + 1).val ≠ 0 by omega]
      have : (⟨(i + 1).val - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [this]; exact hz1_adj
    · by_cases hiL : i.val = k
      · have hi1 : (i + 1).val = 0 := by rw [Fin.val_add, hiL, h1k1, Nat.mod_self]
        simp only [w, hi0, ↓reduceDIte, hi1]
        have : (⟨i.val - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [this]; exact hz2_adj
      · have hi1 : (i + 1).val = i.val + 1 := by
          rw [Fin.val_add, h1k1, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
        simp only [w, hi0, ↓reduceDIte, show (i + 1).val ≠ 0 by omega]
        have ha := hv_adj (i.val - 1) (by have := i.isLt; omega)
        have h2eq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = ⟨(i + 1).val - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [← h2eq]; exact ha
  have hw_deg : ∀ i : Fin (k + 1), bdeg H (w i) = 2 := by
    intro i; simp only [w]; split_ifs; exact hz2_d; exact (hv_inS _).1
  have hdel_eq : ∀ x y, del x y ↔
      ∃ i : Fin (k + 1), (x = w i ∧ y = w (i + 1)) ∨ (y = w i ∧ x = w (i + 1)) := by
    intro x y; constructor
    · intro hd
      rcases (hdel_def x y).mp hd with h1' | h2' | h3' | h4' | ⟨i, hi, h5 | h6⟩
      · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
        have h01 : ((⟨0, by omega⟩ : Fin (k + 1)) + 1).val = 1 := by
          rw [Fin.val_add, h1k1]; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
        simp only [w, ↓reduceDIte, show ((⟨0, by omega⟩ : Fin (k + 1)) + 1).val ≠ 0 by omega]
        have : (⟨((⟨0, by omega⟩ : Fin (k + 1)) + 1).val - 1, by omega⟩ : Fin k) =
            ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact h1'
      · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
        have h01 : ((⟨0, by omega⟩ : Fin (k + 1)) + 1).val = 1 := by
          rw [Fin.val_add, h1k1]; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
        simp only [w, ↓reduceDIte, show ((⟨0, by omega⟩ : Fin (k + 1)) + 1).val ≠ 0 by omega]
        have : (⟨((⟨0, by omega⟩ : Fin (k + 1)) + 1).val - 1, by omega⟩ : Fin k) =
            ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact h2'
      · refine ⟨⟨k, by omega⟩, Or.inl ?_⟩
        have hk0 : ((⟨k, by omega⟩ : Fin (k + 1)) + 1).val = 0 := by
          rw [Fin.val_add, h1k1]; simp
        simp only [w, show k ≠ 0 by omega, ↓reduceDIte, hk0]; exact h3'
      · refine ⟨⟨k, by omega⟩, Or.inr ?_⟩
        have hk0 : ((⟨k, by omega⟩ : Fin (k + 1)) + 1).val = 0 := by
          rw [Fin.val_add, h1k1]; simp
        simp only [w, show k ≠ 0 by omega, ↓reduceDIte, hk0]; exact h4'
      · refine ⟨⟨i + 1, by omega⟩, Or.inl ?_⟩
        have hi1 : ((⟨i + 1, by omega⟩ : Fin (k + 1)) + 1).val = i + 2 := by
          rw [Fin.val_add, h1k1, Nat.mod_eq_of_lt (by dsimp only; omega)]
        simp only [w, show i + 1 ≠ 0 by omega, ↓reduceDIte,
          show ((⟨i + 1, by omega⟩ : Fin (k + 1)) + 1).val ≠ 0 by omega]
        have h1e : (⟨i + 1 - 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2e : (⟨((⟨i + 1, by omega⟩ : Fin (k + 1)) + 1).val - 1, by omega⟩ : Fin k) =
            ⟨i + 1, hi⟩ := Fin.ext (by dsimp only; omega)
        rw [h1e, h2e]; exact h5
      · refine ⟨⟨i + 1, by omega⟩, Or.inr ?_⟩
        have hi1 : ((⟨i + 1, by omega⟩ : Fin (k + 1)) + 1).val = i + 2 := by
          rw [Fin.val_add, h1k1, Nat.mod_eq_of_lt (by dsimp only; omega)]
        simp only [w, show i + 1 ≠ 0 by omega, ↓reduceDIte,
          show ((⟨i + 1, by omega⟩ : Fin (k + 1)) + 1).val ≠ 0 by omega]
        have h1e : (⟨i + 1 - 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2e : (⟨((⟨i + 1, by omega⟩ : Fin (k + 1)) + 1).val - 1, by omega⟩ : Fin k) =
            ⟨i + 1, hi⟩ := Fin.ext (by dsimp only; omega)
        rw [h1e, h2e]; exact h6
    · rintro ⟨i, h⟩
      rw [hdel_def x y]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by
          rw [Fin.val_add, hi0, h1k1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
        simp only [w, hi0, ↓reduceDIte, show (i + 1).val ≠ 0 by omega] at h
        have : (⟨(i + 1).val - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [this] at h
        rcases h with h1' | h2'
        · exact Or.inl h1'
        · exact Or.inr (Or.inl h2')
      · by_cases hiL : i.val = k
        · have hi1 : (i + 1).val = 0 := by rw [Fin.val_add, hiL, h1k1, Nat.mod_self]
          simp only [w, hi0, ↓reduceDIte, hi1] at h
          have : (⟨i.val - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [this] at h
          rcases h with h3' | h4'
          · exact Or.inr (Or.inr (Or.inl h3'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4')))
        · have hi1 : (i + 1).val = i.val + 1 := by
            rw [Fin.val_add, h1k1, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          simp only [w, hi0, ↓reduceDIte, show (i + 1).val ≠ 0 by omega] at h
          have h2e : (⟨(i + 1).val - 1, by omega⟩ : Fin k) = ⟨i.val - 1 + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h2e] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i.val - 1, by have := i.isLt; omega, h⟩)))
  exact extend_deleted_cycle req forbid (by omega : 3 ≤ k + 1) w hw_inj hw_adj hw_deg
    c0 (req z1) hreq_ne.symm
    (fun i => by simp only [w]; split_ifs; exact Or.inr rfl; exact Or.inl (hv_inS _).2)
    del hdel_eq hsym hcol'

/-- Theorem 6 (Component 6, Deranged Bipartite Port-Assignment Theorem):
    Every finite simple bipartite graph `H` with `Δ(H) ≤ 3` admits a deranged edge-endpoint
    3-coloring respecting degree-2 required colors `req` and degree-1 forbidden colors `forbid`. -/
theorem deranged_bipartite {n : ℕ} (H : SimpleGraph (BV n))
    (hbip : IsBip H) (hdeg3 : ∀ x, bdeg H x ≤ 3)
    (req forbid : BV n → Fin 3) :
    ∃ col, ValidDeranged H req forbid col := by
  suffices hmain : ∀ m : ℕ, ∀ H : SimpleGraph (BV n),
      edgeSum H = m → IsBip H → (∀ x, bdeg H x ≤ 3) →
      ∀ req forbid : BV n → Fin 3, ∃ col, ValidDeranged H req forbid col from
    hmain (edgeSum H) H rfl hbip hdeg3 req forbid
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm hbip hdeg3 req forbid
    by_cases h1 : ∃ v : BV n, bdeg H v = 1
    · obtain ⟨v, hv1⟩ := h1
      obtain ⟨u, hvnbr⟩ := bdeg_one_nbr hv1
      have hvu : H.Adj v u :=
        (Finset.mem_filter.mp (hvnbr ▸ Finset.mem_singleton_self u)).2
      let del : BV n → BV n → Prop := fun x y => (x = v ∧ y = u) ∨ (x = u ∧ y = v)
      have hsym : ∀ x y, del x y → del y x := fun x y h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩]
      let H' := delEdges H del hsym
      have hlt : edgeSum H' < m := hm ▸ delEdges_edgeSum_lt del hsym hvu (Or.inl ⟨rfl, rfl⟩)
      have hdeg3' : ∀ x, bdeg H' x ≤ 3 :=
        fun x => (delEdges_bdeg_le H del hsym x).trans (hdeg3 x)
      obtain ⟨col', hcol'⟩ :=
        ih (edgeSum H') hlt H' rfl (delEdges_isBip hbip del hsym) hdeg3' req forbid
      exact deranged_case_deg1 hdeg3 req forbid hv1 hvnbr hvu del (fun _ _ => Iff.rfl) hsym hcol'
    push Not at h1
    by_cases h2 : ∃ r : BV n, bdeg H r = 2
    · obtain ⟨r, hr2⟩ := h2
      let c0 : Fin 3 := req r
      let inS : BV n → Prop := fun w => bdeg H w = 2 ∧ req w = c0
      let isSPath : List (BV n) → Prop := fun p =>
        p ≠ [] ∧ p.Nodup ∧ (∀ w ∈ p, inS w) ∧ p.IsChain H.Adj
      have hex1 : ∃ p : List (BV n), p.length = 1 ∧ isSPath p :=
        ⟨[r], rfl, List.cons_ne_nil _ _, List.nodup_singleton r,
         fun w hw => by rw [List.mem_singleton.mp hw]; exact ⟨hr2, rfl⟩,
         List.isChain_singleton r⟩
      let N := Fintype.card (BV n)
      have hN_ge1 : 1 ≤ N := by
        have : 0 < Fintype.card (BV n) := Fintype.card_pos_iff.mpr ⟨r⟩
        omega
      let k0 := Nat.findGreatest (fun len => ∃ p : List (BV n), p.length = len ∧ isSPath p) N
      have hk_ge1 : 1 ≤ k0 := Nat.le_findGreatest hN_ge1 hex1
      have hk_spec : ∃ p : List (BV n), p.length = k0 ∧ isSPath p :=
        Nat.findGreatest_spec (P := fun len => ∃ p : List (BV n), p.length = len ∧ isSPath p)
          (m := 1) hN_ge1 hex1
      have hk_max : ∀ p : List (BV n), isSPath p → p.length ≤ k0 := by
        intro p hp
        have hlen_le : p.length ≤ N := by
          have := List.Nodup.length_le_card hp.2.1; simpa [N] using this
        exact Nat.le_findGreatest hlen_le ⟨p, rfl, hp⟩
      -- Abstract k0 as a plain Nat variable `k` so `omega` handles all arithmetic cleanly!
      generalize k0 = k at hk_ge1 hk_spec hk_max
      obtain ⟨p, hplen, hp_ne, hp_nodup, hp_inS, hp_chain⟩ := hk_spec
      let v : Fin k → BV n := fun i => p[i.val]'(hplen.symm ▸ i.isLt)
      have hv_eq : ∀ i : Fin k, v i = p[i.val]'(hplen.symm ▸ i.isLt) := fun _ => rfl
      have hv_inj : Function.Injective v := fun i j hij =>
        Fin.ext ((List.Nodup.getElem_inj_iff hp_nodup).mp hij)
      have hv_mem : ∀ i : Fin k, v i ∈ p := fun i => List.getElem_mem (hplen.symm ▸ i.isLt)
      have hv_inS : ∀ i : Fin k, inS (v i) := fun i => hp_inS (v i) (hv_mem i)
      have hv_adj : ∀ i : ℕ, (hi : i + 1 < k) → H.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) :=
        fun i hi => List.isChain_iff_getElem.mp hp_chain i (hplen.symm ▸ hi)
      have hno_ext_left : ∀ w, w ∉ p → inS w → ¬ H.Adj w (v ⟨0, by omega⟩) := by
        intro w hwp hwS hadj
        have hpath' : isSPath (w :: p) := by
          refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hwp, hp_nodup⟩, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxp
            · exact hwS
            · exact hp_inS x hxp
          · cases p with
            | nil => exact absurd rfl hp_ne
            | cons a tl => exact List.IsChain.cons_cons hadj hp_chain
        have := hk_max (w :: p) hpath'
        simp only [List.length_cons, hplen] at this; omega
      have hno_ext_right : ∀ w, w ∉ p → inS w → ¬ H.Adj (v ⟨k - 1, by omega⟩) w := by
        intro w hwp hwS hadj
        have hpath' : isSPath (p ++ [w]) := by
          refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hp_nodup, List.nodup_singleton w, fun a ha b hb heq => ?_⟩
            rw [List.mem_singleton.mp hb] at heq; exact hwp (heq ▸ ha)
          · intro x hx
            rcases List.mem_append.mp hx with hxp | hxw
            · exact hp_inS x hxp
            · rw [List.mem_singleton.mp hxw]; exact hwS
          · rw [List.isChain_append]
            refine ⟨hp_chain, List.isChain_singleton w, fun x hx y hy => ?_⟩
            rw [List.getLast?_eq_some_getLast hp_ne, Option.mem_some_iff] at hx
            rw [List.head?_cons, Option.mem_some_iff] at hy
            subst hy
            have hlast : p.getLast hp_ne = v ⟨k - 1, by omega⟩ := by
              rw [List.getLast_eq_getElem]; congr 1; dsimp only; omega
            rw [← hx, hlast]; exact hadj
        have := hk_max (p ++ [w]) hpath'
        simp only [List.length_append, List.length_singleton, hplen] at this; omega
      have hint_nbrs : ∀ i : Fin k, 0 < i.val → (hik : i.val + 1 < k) →
          bNbrs H (v i) = {v ⟨i.val - 1, by omega⟩, v ⟨i.val + 1, hik⟩} := by
        intro i hi0 hik
        have hne_lr : v ⟨i.val - 1, by omega⟩ ≠ v ⟨i.val + 1, hik⟩ := fun h => by
          have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
        have hsub : ({v ⟨i.val - 1, by omega⟩, v ⟨i.val + 1, hik⟩} : Finset (BV n)) ⊆
            bNbrs H (v i) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · have ha := hv_adj (i.val - 1) (by omega)
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i :=
              Fin.ext (by dsimp only; omega)
            rw [heq] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_adj i.val hik⟩
        have hc : ({v ⟨i.val - 1, by omega⟩, v ⟨i.val + 1, hik⟩} : Finset (BV n)).card =
            (bNbrs H (v i)).card := by
          rw [Finset.card_pair hne_lr]; exact (hv_inS i).1.symm
        exact (Finset.eq_of_subset_of_card_le hsub hc.ge).symm
      by_cases hcyc : 3 ≤ k ∧ H.Adj (v ⟨k - 1, by omega⟩) (v ⟨0, by omega⟩)
      · have hL : 3 ≤ k := hcyc.1
        have : NeZero k := ⟨by omega⟩
        have h1k : (1 : Fin k).val = 1 := by
          change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
        have hw_adj : ∀ i : Fin k, H.Adj (v i) (v (i + 1)) := by
          intro i
          by_cases hil : i.val + 1 < k
          · have heq : i + 1 = ⟨i.val + 1, hil⟩ := by
              apply Fin.ext; rw [Fin.val_add, h1k, Nat.mod_eq_of_lt hil]
            rw [heq]; exact hv_adj i.val hil
          · have hi_eq : i = ⟨k - 1, by omega⟩ :=
              Fin.ext (by dsimp only; have := i.isLt; omega)
            have hi1_eq : i + 1 = ⟨0, by omega⟩ := by
              apply Fin.ext
              rw [Fin.val_add, h1k, show i.val = k - 1 by have := i.isLt; omega]
              simp [show k - 1 + 1 = k by omega]
            have hv1 : v i = v ⟨k - 1, by omega⟩ := congrArg v hi_eq
            have hv2 : v (i + 1) = v ⟨0, by omega⟩ := congrArg v hi1_eq
            rw [hv1, hv2]; exact hcyc.2
        let del : BV n → BV n → Prop := fun x y =>
          ∃ i : Fin k, (x = v i ∧ y = v (i + 1)) ∨ (y = v i ∧ x = v (i + 1))
        have hsym : ∀ x y, del x y → del y x := fun x y ⟨i, h⟩ => ⟨i, h.symm⟩
        let H' := delEdges H del hsym
        have hlt : edgeSum H' < m := hm ▸ delEdges_edgeSum_lt del hsym
          (hw_adj ⟨0, by omega⟩) ⟨⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
        have hdeg3' : ∀ x, bdeg H' x ≤ 3 :=
          fun x => (delEdges_bdeg_le H del hsym x).trans (hdeg3 x)
        obtain ⟨col', hcol'⟩ :=
          ih (edgeSum H') hlt H' rfl (delEdges_isBip hbip del hsym) hdeg3' req forbid
        exact extend_deleted_cycle req forbid hL v hv_inj hw_adj (fun i => (hv_inS i).1)
          c0 (c0 + 1) (fin3_ne_add_one c0) (fun i => Or.inl (hv_inS i).2)
          del (fun _ _ => Iff.rfl) hsym hcol'
      · have hex_ends : ∃ z1 z2 : BV n, z1 ∉ p ∧ z2 ∉ p ∧
            H.Adj z1 (v ⟨0, by omega⟩) ∧ H.Adj (v ⟨k - 1, by omega⟩) z2 ∧
            (k = 1 → z1 ≠ z2) ∧
            ((hk2 : 2 ≤ k) → bNbrs H (v ⟨0, by omega⟩) = {z1, v ⟨1, by omega⟩} ∧
                     bNbrs H (v ⟨k - 1, by omega⟩) = {v ⟨k - 2, by omega⟩, z2}) ∧
            (k = 1 → bNbrs H (v ⟨0, by omega⟩) = {z1, z2}) := by
          by_cases hk1 : k = 1
          · obtain ⟨y1, y2, hne, hnb⟩ := bdeg_two_nbrs (hv_inS ⟨0, by omega⟩).1
            have hy1_adj : H.Adj (v ⟨0, by omega⟩) y1 :=
              (Finset.mem_filter.mp (hnb ▸ Finset.mem_insert_self y1 {y2})).2
            have hy2_adj : H.Adj (v ⟨0, by omega⟩) y2 :=
              (Finset.mem_filter.mp
                (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y2))).2
            have hnotp : ∀ y, H.Adj (v ⟨0, by omega⟩) y → y ∉ p := by
              intro y hadj hyp
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyp
              have hj0 : j = 0 := by omega
              subst hj0; exact hadj.ne rfl
            have h0last : (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            refine ⟨y1, y2, hnotp y1 hy1_adj, hnotp y2 hy2_adj, hy1_adj.symm,
              h0last.symm ▸ hy2_adj, fun _ => hne, fun h => by omega, fun _ => hnb⟩
          · have hk2 : 2 ≤ k := by omega
            obtain ⟨a, b, hab, hnb0⟩ := bdeg_two_nbrs (hv_inS ⟨0, by omega⟩).1
            have hv1_in : v ⟨1, by omega⟩ ∈ ({a, b} : Finset (BV n)) := by
              rw [← hnb0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_adj 0 (by omega)⟩
            have hz1_ex : ∃ z1, z1 ≠ v ⟨1, by omega⟩ ∧
                bNbrs H (v ⟨0, by omega⟩) = {z1, v ⟨1, by omega⟩} := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_in
              rcases hv1_in with h1' | h2'
              · exact ⟨b, h1' ▸ hab.symm, by rw [hnb0, ← h1', Finset.pair_comm]⟩
              · exact ⟨a, h2' ▸ hab, by rw [hnb0, ← h2']⟩
            obtain ⟨z1, hz1_ne1, hnb0'⟩ := hz1_ex
            obtain ⟨a', b', hab', hnbL⟩ := bdeg_two_nbrs (hv_inS ⟨k - 1, by omega⟩).1
            have hvL2_in : v ⟨k - 2, by omega⟩ ∈ ({a', b'} : Finset (BV n)) := by
              rw [← hnbL]
              have ha := hv_adj (k - 2) (by omega)
              have heq : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [heq] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm⟩
            have hz2_ex : ∃ z2, z2 ≠ v ⟨k - 2, by omega⟩ ∧
                bNbrs H (v ⟨k - 1, by omega⟩) = {v ⟨k - 2, by omega⟩, z2} := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvL2_in
              rcases hvL2_in with h1' | h2'
              · exact ⟨b', fun h => hab' (h1'.symm.trans h.symm), by rw [hnbL, ← h1']⟩
              · exact ⟨a', fun h => hab' (h.trans h2'), by rw [hnbL, ← h2', Finset.pair_comm]⟩
            obtain ⟨z2, hz2_neL2, hnbL'⟩ := hz2_ex
            have hz1_adj : H.Adj z1 (v ⟨0, by omega⟩) :=
              ((Finset.mem_filter.mp (hnb0' ▸ Finset.mem_insert_self z1 _)).2).symm
            have hz2_adj : H.Adj (v ⟨k - 1, by omega⟩) z2 :=
              (Finset.mem_filter.mp
                (hnbL' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2))).2
            have hz1_notp : z1 ∉ p := by
              intro hmem
              obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
              have hjk : j < k := hplen ▸ hj
              have hz1_eq : z1 = v ⟨j, hjk⟩ := heq.symm
              by_cases hj0 : j = 0
              · subst hj0; exact hz1_adj.ne hz1_eq
              · by_cases hj1 : j = 1
                · subst hj1; exact hz1_ne1 hz1_eq
                · by_cases hjL : j + 1 < k
                  · have hv0_in : v ⟨0, by omega⟩ ∈ bNbrs H (v ⟨j, hjk⟩) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_eq ▸ hz1_adj⟩
                    rw [hint_nbrs ⟨j, hjk⟩ (by dsimp only; omega) (by dsimp only; omega),
                      Finset.mem_insert, Finset.mem_singleton] at hv0_in
                    rcases hv0_in with h1' | h2'
                    · have := congrArg Fin.val (hv_inj h1'); dsimp only at this; omega
                    · have := congrArg Fin.val (hv_inj h2'); dsimp only at this; omega
                  · have hj_eq : (⟨j, hjk⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    rw [hj_eq] at hz1_eq
                    exact hcyc ⟨by omega, hz1_eq ▸ hz1_adj⟩
            have hz2_notp : z2 ∉ p := by
              intro hmem
              obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
              have hjk : j < k := hplen ▸ hj
              have hz2_eq : z2 = v ⟨j, hjk⟩ := heq.symm
              by_cases hjL : j = k - 1
              · have : (⟨j, hjk⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [this] at hz2_eq; exact hz2_adj.ne hz2_eq.symm
              · by_cases hjL2 : j = k - 2
                · have : (⟨j, hjk⟩ : Fin k) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [this] at hz2_eq; exact hz2_neL2 hz2_eq
                · by_cases hj0 : 0 < j
                  · have hvL_in : v ⟨k - 1, by omega⟩ ∈ bNbrs H (v ⟨j, hjk⟩) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz2_eq ▸ hz2_adj).symm⟩
                    rw [hint_nbrs ⟨j, hjk⟩ (by dsimp only; omega) (by dsimp only; omega),
                      Finset.mem_insert, Finset.mem_singleton] at hvL_in
                    rcases hvL_in with h1' | h2'
                    · have := congrArg Fin.val (hv_inj h1'); dsimp only at this; omega
                    · have := congrArg Fin.val (hv_inj h2'); dsimp only at this; omega
                  · have hj_eq : (⟨j, hjk⟩ : Fin k) = ⟨0, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    rw [hj_eq] at hz2_eq
                    exact hcyc ⟨by omega, hz2_eq ▸ hz2_adj⟩
            refine ⟨z1, z2, hz1_notp, hz2_notp, hz1_adj, hz2_adj, fun h => by omega,
              fun _ => ⟨hnb0', hnbL'⟩, fun h => by omega⟩
        obtain ⟨z1, z2, hz1_notp, hz2_notp, hz1_adj, hz2_adj,
          hk1_ne, hk2_nbrs, hk1_nbrs⟩ := hex_ends
        have hz1_notS : ¬ inS z1 := fun hs => hno_ext_left z1 hz1_notp hs hz1_adj
        have hz1_deg : bdeg H z1 = 2 ∨ bdeg H z1 = 3 := by
          have hge : 1 ≤ bdeg H z1 := Finset.card_pos.mpr
            ⟨v ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_adj⟩⟩
          have hne1 := h1 z1; have hle3 := hdeg3 z1; omega
        have hz2_deg : bdeg H z2 = 2 ∨ bdeg H z2 = 3 := by
          have hge : 1 ≤ bdeg H z2 := Finset.card_pos.mpr
            ⟨v ⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_adj.symm⟩⟩
          have hne1 := h1 z2; have hle3 := hdeg3 z2; omega
        let del : BV n → BV n → Prop := fun x y =>
          (x = z1 ∧ y = v ⟨0, by omega⟩) ∨ (y = z1 ∧ x = v ⟨0, by omega⟩) ∨
          (x = v ⟨k - 1, by omega⟩ ∧ y = z2) ∨ (y = v ⟨k - 1, by omega⟩ ∧ x = z2) ∨
          (∃ i : ℕ, ∃ hi : i + 1 < k,
            (x = v ⟨i, by omega⟩ ∧ y = v ⟨i + 1, hi⟩) ∨
            (y = v ⟨i, by omega⟩ ∧ x = v ⟨i + 1, hi⟩))
        have hsym : ∀ x y, del x y → del y x := by
          intro x y h
          rcases h with h1' | h2' | h3' | h4' | ⟨i, hi, h5 | h6⟩
          · exact Or.inr (Or.inl h1')
          · exact Or.inl h2'
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
          · exact Or.inr (Or.inr (Or.inl h4'))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inr h5⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inl h6⟩)))
        let H' := delEdges H del hsym
        have hlt : edgeSum H' < m := hm ▸ delEdges_edgeSum_lt del hsym hz1_adj (Or.inl ⟨rfl, rfl⟩)
        have hdeg3' : ∀ x, bdeg H' x ≤ 3 :=
          fun x => (delEdges_bdeg_le H del hsym x).trans (hdeg3 x)
        have hout_del : ∀ x y, x ∉ p → x ≠ z1 → x ≠ z2 → ¬ del x y := by
          intro x y hxp hxz1 hxz2 hd
          rcases hd with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ |
              ⟨i, hi, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
          · exact hxz1 rfl
          · exact hxp (hv_mem _)
          · exact hxp (hv_mem _)
          · exact hxz2 rfl
          · exact hxp (hv_mem _)
          · exact hxp (hv_mem _)
        have hout_nbrs : ∀ x, x ∉ p → x ≠ z1 → x ≠ z2 → bNbrs H' x = bNbrs H x := by
          intro x hxp hxz1 hxz2; ext y
          simp only [bNbrs, H', delEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.1, fun h => ⟨h, hout_del x y hxp hxz1 hxz2⟩⟩
        by_cases hz12 : z1 = z2
        · subst z2
          have hk2 : 2 ≤ k := by by_contra hlt2; exact hk1_ne (by omega) rfl
          obtain ⟨col', hcol'⟩ :=
            ih (edgeSum H') hlt H' rfl (delEdges_isBip hbip del hsym) hdeg3' req forbid
          rcases hz1_deg with hz2_d | hz3_d
          · exact deranged_subcase_eq_deg2 req forbid c0 hk2 v hv_inj hv_mem hv_inS hv_adj
              hz1_notp hz1_adj hz2_adj hz2_d (fun h => hz1_notS ⟨hz2_d, h⟩)
              del (fun _ _ => Iff.rfl) hsym hcol'
          · exact deranged_subcase_eq_deg3 req forbid h1 c0 hk2 hplen v hv_eq hv_inj hv_mem
              hv_inS hv_adj hint_nbrs hz1_notp hz1_adj hz2_adj hz3_d
              (hk2_nbrs hk2).1 (hk2_nbrs hk2).2 del (fun _ _ => Iff.rfl) hsym
              (fun x y h1' h2' => hout_del x y h1' h2' h2')
              (fun x h1' h2' => hout_nbrs x h1' h2' h2') hcol'
        · obtain ⟨d1, hd1_c0, hd1_f⟩ := fin3_exists_ne_two c0 (req z1)
          let req' : BV n → Fin 3 := fun x => if x = z1 then c0 else req x
          let forbid' : BV n → Fin 3 := fun x => if x = z1 then d1 else forbid x
          obtain ⟨col', hcol'⟩ :=
            ih (edgeSum H') hlt H' rfl (delEdges_isBip hbip del hsym) hdeg3' req' forbid'
          exact deranged_subcase_ne req forbid h1 c0 hk_ge1 hplen v hv_eq hv_inj hv_mem
            hv_inS hv_adj hint_nbrs hz12 hz1_notp hz2_notp hz1_adj hz2_adj hz1_deg hz2_deg
            hz1_notS hk1_nbrs hk2_nbrs del (fun _ _ => Iff.rfl) hsym hout_del hout_nbrs
            d1 hd1_c0 hd1_f req' forbid' (fun _ => rfl) (fun _ => rfl) hcol'
    · push Not at h2
      have hreg : ∀ x, bdeg H x = 0 ∨ bdeg H x = 3 := by
        intro x; have := hdeg3 x; have := h1 x; have := h2 x; omega
      exact deranged_case_3reg hbip hreg req forbid

/-! ## Component 5: 3-Axis Symmetric Coordinate Placement -/

noncomputable def pickJustAbove (t : ℝ) (S : Finset ℝ) (U : ℝ) : ℝ :=
  let above : Finset ℝ := S.filter (fun x => t < x) ∪ {U}
  (t + above.min' (by simp [above])) / 2

private lemma pickJustAbove_spec {t U : ℝ} (S : Finset ℝ) (htU : t < U) :
    t < pickJustAbove t S U ∧
    pickJustAbove t S U < U ∧
    pickJustAbove t S U ∉ S ∧
    ∀ x ∈ S, t < x → pickJustAbove t S U < x := by
  let above : Finset ℝ := S.filter (fun x => t < x) ∪ {U}
  have hne : above.Nonempty := by simp [above]
  let m := above.min' hne
  have hm_gt : t < m := by
    refine (Finset.lt_min'_iff above hne).mpr fun y hy => ?_
    simp only [above, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hy
    rcases hy with ⟨_, hty⟩ | rfl
    · exact hty
    · exact htU
  have hm_le_U : m ≤ U := Finset.min'_le above U (by simp [above])
  have hlt_m : pickJustAbove t S U < m := by
    change (t + m) / 2 < m; linarith
  have hgt_t : t < pickJustAbove t S U := by
    change t < (t + m) / 2; linarith
  refine ⟨hgt_t, lt_of_lt_of_le hlt_m hm_le_U, ?_, ?_⟩
  · intro hmem
    by_cases htx : t < pickJustAbove t S U
    · have hle : m ≤ pickJustAbove t S U := Finset.min'_le above _ (by
        simp [above, hmem, htx])
      linarith
    · exact htx hgt_t
  · intro x hxS htx
    have hle : m ≤ x := Finset.min'_le above x (by simp [above, hxS, htx])
    linarith

private lemma int_ne_open_quarter_above (a k : ℤ) {x : ℝ}
    (h1 : (k : ℝ) < x) (h2 : x < (k : ℝ) + 1 / 4) : (a : ℝ) ≠ x := by
  intro heq
  rw [← heq] at h1 h2
  have hka : k < a := Int.cast_lt.mp h1
  have hka1 : k + 1 ≤ a := by omega
  have hka1R : ((k + 1 : ℤ) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr hka1
  push_cast at hka1R
  linarith

private lemma int_ne_open_quarter_below (a k : ℤ) {x : ℝ}
    (h1 : (k : ℝ) - 1 / 4 < x) (h2 : x < (k : ℝ)) : (a : ℝ) ≠ x := by
  intro heq
  rw [← heq] at h1 h2
  have hak : a < k := Int.cast_lt.mp h2
  have hak1 : a + 1 ≤ k := by omega
  have hak1R : ((a + 1 : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hak1
  push_cast at hak1R
  linarith

private lemma open_quarter_above_ne_below (k1 k2 : ℤ) {x y : ℝ}
    (h1 : (k1 : ℝ) < x) (h2 : x < (k1 : ℝ) + 1 / 4)
    (h3 : (k2 : ℝ) - 1 / 4 < y) (h4 : y < (k2 : ℝ)) : x ≠ y := by
  intro heq
  subst heq
  have hk12 : (k1 : ℝ) < (k2 : ℝ) := lt_trans h1 h4
  have hk12Z : k1 < k2 := Int.cast_lt.mp hk12
  have hle : k1 + 1 ≤ k2 := by omega
  have hleR : ((k1 + 1 : ℤ) : ℝ) ≤ (k2 : ℝ) := Int.cast_le.mpr hle
  push_cast at hleR
  linarith

private lemma nat_le_of_lt_add_quarter {a b : ℕ} (h : (a : ℝ) < (b : ℝ) + 1 / 4) : a ≤ b := by
  by_contra hgt
  have h1 : b + 1 ≤ a := by omega
  have h2 : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h1
  push_cast at h2
  linarith

def isF5 {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (u : Fin n) : Prop :=
  (fwdSet G π u).card = 5

def isF4 {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (u : Fin n) : Prop :=
  (fwdSet G π u).card = 4

def isF4_paired {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (v : Fin n) : Prop :=
  ∃ u, isF5 G π u ∧ v ∈ fwdSet G π u ∧ ∀ w ∈ fwdSet G π u, π v ≤ π w

def isF4_free {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (v : Fin n) : Prop :=
  isF4 G π v ∧ ¬ isF4_paired G π v

private lemma isF_iff_F4_or_F5 {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hinj : Function.Injective π) {u : Fin n} :
    isF G π u ↔ isF4 G π u ∨ isF5 G π u := by
  have := fwd_add_bwd_eq_deg G hinj u; have := hdeg u
  simp only [isF, isF4, isF5]; omega

private lemma isF5_bwd_zero {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hinj : Function.Injective π)
    {u : Fin n} (hu5 : isF5 G π u) : (bwdSet G π u).card = 0 := by
  have := fwd_add_bwd_eq_deg G hinj u; have := hdeg u
  simp only [isF5] at hu5; omega

private lemma isF4_bwd_le_one {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hinj : Function.Injective π)
    {u : Fin n} (hu4 : isF4 G π u) : (bwdSet G π u).card ≤ 1 := by
  have := fwd_add_bwd_eq_deg G hinj u; have := hdeg u
  simp only [isF4] at hu4; omega

private lemma isF4_paired_spec {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u v : Fin n} (hu5 : isF5 G π u) (hv : v ∈ fwdSet G π u)
    (hvmin : ∀ w ∈ fwdSet G π u, π v ≤ π w) :
    isF4 G π v ∧ (bwdSet G π v).card = 1 ∧ bwdSet G π v = {u} := by
  obtain ⟨a1, ha1, _, _, _, _, _, _, hmin1, _, ha1_deg, _, _, _⟩ := lemma_P1 hdeg hmin hu5
  have hva1 : v = a1 := hmin.1 (le_antisymm (hvmin a1 ha1) (hmin1 v hv))
  subst hva1
  have hu_in : u ∈ bwdSet G π v := by
    have h1 := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1.symm, h1.2⟩
  have hsub : ({u} : Finset (Fin n)) ⊆ bwdSet G π v := Finset.singleton_subset_iff.mpr hu_in
  have hc : ({u} : Finset (Fin n)).card = (bwdSet G π v).card := by
    rw [Finset.card_singleton]; exact ha1_deg.2.symm
  exact ⟨ha1_deg.1, ha1_deg.2, (Finset.eq_of_subset_of_card_le hsub hc.ge).symm⟩

private lemma fwd_F_is_F4_free {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u v : Fin n} (hadj : G.Adj u v) (hlt : π u < π v) (hvF : isF G π v)
    (hnotForb : ¬ isForbEdgeF G π u u v) :
    isF4_free G π v := by
  have hu_bwd : u ∈ bwdSet G π v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hlt⟩
  have hb_pos : 1 ≤ (bwdSet G π v).card := Finset.card_pos.mpr ⟨u, hu_bwd⟩
  have hv4 : isF4 G π v := by
    rcases (isF_iff_F4_or_F5 hdeg hmin.1).mp hvF with h4 | h5
    · exact h4
    · have := isF5_bwd_zero hdeg hmin.1 h5; omega
  refine ⟨hv4, fun ⟨u0, hu05, hv_fwd, hvmin⟩ => ?_⟩
  have hb_eq := (isF4_paired_spec hdeg hmin hu05 hv_fwd hvmin).2.2
  rw [hb_eq, Finset.mem_singleton] at hu_bwd
  subst hu_bwd
  exact hnotForb ⟨rfl, hu05, hvmin⟩

private lemma mF_witness_step {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {u : Fin n} (hu : isF G π u) :
    ∃ w ∈ fwdSet G π u, ¬ isB G π w ∧ ¬ isForbEdgeF G π u u w ∧
      ((isM G π w ∧ (π w).val = mF G π u) ∨
       (isF4_free G π w ∧ mF G π w ≤ mF G π u)) := by
  obtain ⟨mstar, hm_ex, hm_eq⟩ := (mF_spec hdeg hmin hu).1
  obtain ⟨hmM, p, hp, hpm_adj, hpm_lt, hpm_nf⟩ := (Finset.mem_filter.mp hm_ex).2
  have hrt : Relation.ReflTransGen (stepF G π u) u p := (Finset.mem_filter.mp hp).2
  rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨x1, hstep1, hrt1⟩
  · refine ⟨mstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm_adj, hpm_lt⟩, ?_, hpm_nf,
      Or.inl ⟨hmM, hm_eq⟩⟩
    intro hb; simp only [isM, isB] at hmM hb; omega
  · have hx1_free : isF4_free G π x1 :=
      fwd_F_is_F4_free hdeg hmin hstep1.2.2.1 hstep1.2.2.2.1 hstep1.2.1 hstep1.2.2.2.2
    have hnf_x1 : ∀ a b, ¬ isForbEdgeF G π x1 a b := by
      rintro a b ⟨_, h5, _⟩; have := hx1_free.1; simp only [isF4] at this; omega
    have hrt_x1 : Relation.ReflTransGen (stepF G π x1) x1 p := by
      clear hstep1 hrt hp hpm_adj hpm_lt hpm_nf
      induction hrt1 with
      | refl => exact .refl
      | tail _ hst ih => exact ih.tail ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hnf_x1 _ _⟩
    have hm_ex1 : mstar ∈ exitsMF G π x1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmM, p,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt_x1⟩, hpm_adj, hpm_lt, hnf_x1 _ _⟩
    have hmF_le : mF G π x1 ≤ mF G π u := by
      rw [← hm_eq]; exact (mF_spec hdeg hmin hstep1.2.1).2.1 mstar hm_ex1
    refine ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep1.2.2.1, hstep1.2.2.2.1⟩,
      isF_not_isB hdeg hmin.1 hstep1.2.1, hstep1.2.2.2.2, Or.inr ⟨hx1_free, hmF_le⟩⟩

private lemma not_isB_iff_F_or_M {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    {v : Fin n} (hnotB : ¬ isB G π v) : isF G π v ∨ isM G π v := by
  simp only [isB, isF, isM] at hnotB ⊢; omega

/-- Helper: in any set `C` of vertices where non-M vertices may move and M vertices stay at `π`,
    all M-vertices minimizing `coord · c` over `C` equal the unique `π`-minimum `m*` of `C ∩ M`. -/
private lemma min_coord_M_unique {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hinj : Function.Injective π) {coord : Fin n → Pt}
    (hM_unmoved : ∀ m, isM G π m → ∀ c, coord m c = ((π m).val : ℝ))
    {C : Finset (Fin n)} {w mstar : Fin n} {c : Fin 3}
    (hw_M : isM G π w) (hw_min : ∀ x ∈ C, coord w c ≤ coord x c)
    (hm_mem : mstar ∈ C) (hm_M : isM G π mstar)
    (hm_min : ∀ x ∈ C, isM G π x → π mstar ≤ π x) (hw_mem : w ∈ C) :
    w = mstar := by
  have h1 : (π mstar).val ≤ (π w).val := hm_min w hw_mem hw_M
  have h2 : coord w c ≤ coord mstar c := hw_min mstar hm_mem
  rw [hM_unmoved w hw_M c, hM_unmoved mstar hm_M c] at h2
  have h2' : (π w).val ≤ (π mstar).val := Nat.cast_le.mp h2
  exact hinj (Fin.ext (le_antisymm h2' h1))

/-- Stage 5a state: all `u ∈ F4_free` with `(π u).val ≥ n - t` have been placed. -/
private structure Stage5aState {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (t : ℕ) where
  coord : Fin n → Pt
  pulled : Fin n → Fin n → Prop
  tailAx : Fin n → Fin n → Fin 3
  cFree : Fin n → Fin 3
  genPos : InGenPos coord
  unmoved : ∀ x, ¬ (isF4_free G π x ∧ n - t ≤ (π x).val) → ∀ c, coord x c = ((π x).val : ℝ)
  unmoved_other : ∀ u, isF4_free G π u ∧ n - t ≤ (π u).val →
    ∀ c, c ≠ cFree u → coord u c = ((π u).val : ℝ)
  bounds : ∀ u, isF4_free G π u ∧ n - t ≤ (π u).val → ∀ c,
    ((π u).val : ℝ) ≤ coord u c ∧ coord u c < (mF G π u : ℝ) + 1 / 4
  slot : ∀ u, isF4_free G π u ∧ n - t ≤ (π u).val →
    ∃ k : ℕ, (k : ℝ) < coord u (cFree u) ∧ coord u (cFree u) < (k : ℝ) + 1 / 4
  zeroFlip : ∀ u v, isF4_free G π u ∧ n - t ≤ (π u).val →
    G.Adj u v → π u < π v → ¬ isB G π v → ¬ pulled u v → ∀ c, coord u c < coord v c
  pulled_spec : ∀ u v, pulled u v →
    (isF4_free G π u ∧ n - t ≤ (π u).val) ∧ G.Adj u v ∧ π u < π v ∧ ¬ isB G π v ∧
    tailAx u v = cFree u ∧ coord v (cFree u) < coord u (cFree u)
  pulled_card : ∀ u, isF4_free G π u ∧ n - t ≤ (π u).val →
    (Finset.univ.filter (fun v => pulled u v)).card = 1
  pulled_M_inj : ∀ u1 u2 m, pulled u1 m → pulled u2 m → u1 ≠ u2 → isM G π m →
    tailAx u1 m ≠ tailAx u2 m

private lemma stage5a_exists {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π) :
    ∀ t ≤ n, Nonempty (Stage5aState G π t) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨{
      coord := fun v _ => ((π v).val : ℝ)
      pulled := fun _ _ => False
      tailAx := fun _ _ => 0
      cFree := fun _ => 0
      genPos := fun _ u v h => hmin.1 (Fin.ext (Nat.cast_inj.mp h))
      unmoved := fun _ _ _ => rfl
      unmoved_other := fun u hu => by have := (π u).isLt; omega
      bounds := fun u hu => by have := (π u).isLt; omega
      slot := fun u hu => by have := (π u).isLt; omega
      zeroFlip := fun u _ hu => by have := (π u).isLt; omega
      pulled_spec := fun _ _ h => False.elim h
      pulled_card := fun u hu => by have := (π u).isLt; omega
      pulled_M_inj := fun _ _ _ h => False.elim h
    }⟩
  | succ t ih =>
    obtain ⟨st⟩ := ih (by omega)
    have hbij : Function.Bijective π := Finite.injective_iff_bijective.mp hmin.1
    obtain ⟨u0, hu0_pi⟩ := hbij.2 ⟨n - 1 - t, by omega⟩
    have hu0_val : (π u0).val = n - 1 - t := congrArg Fin.val hu0_pi
    have hiff_pl : ∀ x, (isF4_free G π x ∧ n - (t + 1) ≤ (π x).val) ↔
        (isF4_free G π x ∧ n - t ≤ (π x).val) ∨ (x = u0 ∧ isF4_free G π u0) := by
      intro x; constructor
      · rintro ⟨hf, hge⟩
        by_cases hge' : n - t ≤ (π x).val
        · exact Or.inl ⟨hf, hge'⟩
        · have hx_eq : x = u0 := hmin.1 (Fin.ext (by omega))
          exact Or.inr ⟨hx_eq, hx_eq ▸ hf⟩
      · rintro (⟨hf, hge⟩ | ⟨rfl, hf⟩)
        · exact ⟨hf, by omega⟩
        · exact ⟨hf, by omega⟩
    by_cases hu0_free : isF4_free G π u0
    · -- Place u0 ∈ F4_free!
      have hu0_not_old : ¬ (isF4_free G π u0 ∧ n - t ≤ (π u0).val) := by omega
      have hM_unm : ∀ m, isM G π m → ∀ c, st.coord m c = ((π m).val : ℝ) := by
        intro m hm c; refine st.unmoved m ?_ c
        rintro ⟨⟨hf4, _⟩, _⟩; simp only [isF4, isM] at hf4 hm; omega
      let Cu : Finset (Fin n) := (fwdSet G π u0).filter (fun w => ¬ isB G π w)
      have hCu_ne : Cu.Nonempty := by
        obtain ⟨a1, ha1, _, _, _, ha1_f, _, _⟩ := lemma_P2 hdeg hmin hu0_free.1
        refine ⟨a1, Finset.mem_filter.mpr ⟨ha1, fun hb => ?_⟩⟩
        have := fwd_add_bwd_eq_deg G hmin.1 a1; have := hdeg a1
        simp only [isB] at hb; omega
      let wc : Fin 3 → Fin n := fun c =>
        (Finset.exists_min_image Cu (fun w => st.coord w c) hCu_ne).choose
      have hwc_mem : ∀ c, wc c ∈ Cu := fun c =>
        (Finset.exists_min_image Cu (fun w => st.coord w c) hCu_ne).choose_spec.1
      have hwc_min : ∀ c, ∀ w ∈ Cu, st.coord (wc c) c ≤ st.coord w c := fun c =>
        (Finset.exists_min_image Cu (fun w => st.coord w c) hCu_ne).choose_spec.2
      -- Pick axis c0 avoiding any existing pulled axis into wc c0 (if wc c0 ∈ M)
      have hex_c0 : ∃ c0 : Fin 3,
          isM G π (wc c0) → ∀ x, st.pulled x (wc c0) → st.tailAx x (wc c0) ≠ c0 := by
        let Mu := Cu.filter (fun w => isM G π w)
        by_cases hMu : Mu.Nonempty
        · obtain ⟨mstar, hm_mem, hm_min⟩ := Finset.exists_min_image Mu π hMu
          have hm_Cu : mstar ∈ Cu := (Finset.mem_filter.mp hm_mem).1
          have hm_M : isM G π mstar := (Finset.mem_filter.mp hm_mem).2
          have hwc_eq_m : ∀ c, isM G π (wc c) → wc c = mstar := fun c hM =>
            min_coord_M_unique hmin.1 hM_unm hM (hwc_min c) hm_Cu hm_M
              (fun x hx hxM => hm_min x (Finset.mem_filter.mpr ⟨hx, hxM⟩)) (hwc_mem c)
          let prev := Finset.univ.filter (fun x => st.pulled x mstar)
          have hprev_le1 : prev.card ≤ 1 := by
            have hm_fwd := (Finset.mem_filter.mp (Finset.mem_filter.mp hm_Cu).1).2
            have hu0_in : u0 ∈ (bwdSet G π mstar).filter (fun x => 4 ≤ (fwdSet G π x).card) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hm_fwd.1.symm, hm_fwd.2⟩, ?_⟩
              have := hu0_free.1; simp only [isF4] at this; omega
            have hu0_not_prev : u0 ∉ prev := fun hp =>
              hu0_not_old (st.pulled_spec u0 mstar (Finset.mem_filter.mp hp).2).1
            have hsub : insert u0 prev ⊆
                (bwdSet G π mstar).filter (fun x => 4 ≤ (fwdSet G π x).card) := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxp
              · exact hu0_in
              · have hsp := st.pulled_spec x mstar (Finset.mem_filter.mp hxp).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hsp.2.1.symm, hsp.2.2.1⟩, ?_⟩
                have := hsp.1.1.1; simp only [isF4] at this; omega
            have hle2 := lemma_P3_bwd hdeg hmin hm_M.2
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hu0_not_prev] at hc; omega
          by_cases hpe : prev.Nonempty
          · obtain ⟨x0, hx0⟩ := hpe
            obtain ⟨c0, hc0⟩ := fin3_exists_ne_one (st.tailAx x0 mstar)
            refine ⟨c0, fun hM x hx => ?_⟩
            rw [hwc_eq_m c0 hM] at hx ⊢
            have hx_eq : x = x0 := Finset.card_le_one.mp hprev_le1 x
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) x0 hx0
            exact hx_eq ▸ hc0.symm
          · rw [Finset.not_nonempty_iff_eq_empty] at hpe
            refine ⟨0, fun hM x hx => ?_⟩
            rw [hwc_eq_m 0 hM] at hx
            have : x ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            rw [hpe] at this; exact absurd this (Finset.notMem_empty _)
        · refine ⟨0, fun hM => False.elim (hMu ⟨wc 0, Finset.mem_filter.mpr ⟨hwc_mem 0, hM⟩⟩)⟩
      obtain ⟨c0, hc0_ok⟩ := hex_c0
      let w0 := wc c0
      have hw0_Cu : w0 ∈ Cu := hwc_mem c0
      have hw0_fwd := (Finset.mem_filter.mp (Finset.mem_filter.mp hw0_Cu).1).2
      have hw0_notB : ¬ isB G π w0 := (Finset.mem_filter.mp hw0_Cu).2
      -- Every w ∈ Cu is either in M or already placed in st!
      have hCu_ready : ∀ w ∈ Cu, isM G π w ∨ (isF4_free G π w ∧ n - t ≤ (π w).val) := by
        intro w hw
        have hwf := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        have hwnB := (Finset.mem_filter.mp hw).2
        rcases not_isB_iff_F_or_M hwnB with hwF | hwM
        · right
          have hnf : ¬ isForbEdgeF G π u0 u0 w := by
            rintro ⟨_, h5, _⟩; have := hu0_free.1; simp only [isF4] at this; omega
          exact ⟨fwd_F_is_F4_free hdeg hmin hwf.1 hwf.2 hwF hnf,
            by have : (π u0).val < (π w).val := hwf.2; omega⟩
        · exact Or.inl hwM
      have hCu_ge_pi : ∀ w ∈ Cu, ((π w).val : ℝ) ≤ st.coord w c0 := by
        intro w hw
        rcases hCu_ready w hw with hM | hpl
        · rw [hM_unm w hM c0]
        · exact (st.bounds w hpl c0).1
      -- Slot k0 for w0 on axis c0: k0 ≤ coord w0 c0 < k0 + 1/4
      have hex_k0 : ∃ k0 : ℕ, (k0 : ℝ) ≤ st.coord w0 c0 ∧ st.coord w0 c0 < (k0 : ℝ) + 1 / 4 := by
        rcases hCu_ready w0 hw0_Cu with hM | hpl
        · exact ⟨(π w0).val, by rw [hM_unm w0 hM c0], by rw [hM_unm w0 hM c0]; linarith⟩
        · by_cases hc : c0 = st.cFree w0
          · obtain ⟨k0, hk1, hk2⟩ := st.slot w0 hpl
            exact ⟨k0, hc ▸ hk1.le, hc ▸ hk2⟩
          · rw [st.unmoved_other w0 hpl c0 hc]
            exact ⟨(π w0).val, le_rfl, by linarith⟩
      obtain ⟨k0, hk0_le, hk0_lt⟩ := hex_k0
      -- Upper bound: st.coord w0 c0 < mF G π u0 + 1/4, so k0 ≤ mF G π u0!
      have hw0_lt_mF : st.coord w0 c0 < (mF G π u0 : ℝ) + 1 / 4 := by
        have hu0F : isF G π u0 := by
          simp only [isF]; have := hu0_free.1; simp only [isF4] at this; omega
        obtain ⟨wstar, hwstar_fwd, hwstar_nB, _, hwstar_case⟩ := mF_witness_step hdeg hmin hu0F
        have hwstar_Cu : wstar ∈ Cu := Finset.mem_filter.mpr ⟨hwstar_fwd, hwstar_nB⟩
        have hle := hwc_min c0 wstar hwstar_Cu
        rcases hwstar_case with ⟨hM, heq⟩ | ⟨hfree, hmle⟩
        · rw [hM_unm wstar hM c0, heq] at hle; linarith
        · have hlt_w := (Finset.mem_filter.mp hwstar_fwd).2.2
          have hpl : isF4_free G π wstar ∧ n - t ≤ (π wstar).val := ⟨hfree, by
            have : (π u0).val < (π wstar).val := hlt_w; omega⟩
          have hb := (st.bounds wstar hpl c0).2
          have hmleR : (mF G π wstar : ℝ) ≤ (mF G π u0 : ℝ) := Nat.cast_le.mpr hmle
          linarith
      have hk0_le_mF : k0 ≤ mF G π u0 := nat_le_of_lt_add_quarter (lt_of_le_of_lt hk0_le hw0_lt_mF)
      let S0 : Finset ℝ := Finset.univ.image (fun x => st.coord x c0)
      let yNew : ℝ := pickJustAbove (st.coord w0 c0) S0 ((k0 : ℝ) + 1 / 4)
      have hyNew := pickJustAbove_spec S0 hk0_lt
      let coord' : Fin n → Pt := fun x c => if x = u0 ∧ c = c0 then yNew else st.coord x c
      let pulled' : Fin n → Fin n → Prop := fun x y => st.pulled x y ∨ (x = u0 ∧ y = w0)
      let tailAx' : Fin n → Fin n → Fin 3 :=
        fun x y => if x = u0 ∧ y = w0 then c0 else st.tailAx x y
      let cFree' : Fin n → Fin 3 := fun x => if x = u0 then c0 else st.cFree x
      have hcoord'_ne : ∀ x c, ¬ (x = u0 ∧ c = c0) → coord' x c = st.coord x c := fun x c h => by
        simp [coord', h]
      have hcoord'_u0c0 : coord' u0 c0 = yNew := by simp [coord']
      have htail'_ne : ∀ x y, x ≠ u0 → tailAx' x y = st.tailAx x y := fun x y h => by
        simp [tailAx', h]
      have htail'_u0 : tailAx' u0 w0 = c0 := by simp [tailAx']
      have hcFree'_ne : ∀ x, x ≠ u0 → cFree' x = st.cFree x := fun x h => by simp [cFree', h]
      have hcFree'_u0 : cFree' u0 = c0 := by simp [cFree']
      have hu0_ne_w0 : u0 ≠ w0 := hw0_fwd.1.ne
      refine ⟨{
        coord := coord'
        pulled := pulled'
        tailAx := tailAx'
        cFree := cFree'
        genPos := by
          intro c x y hxy
          dsimp only at hxy
          by_cases hcc0 : c = c0
          · subst c
            by_cases hxu : x = u0 <;> by_cases hyu : y = u0
            · exact hxu.trans hyu.symm
            · subst x
              rw [hcoord'_u0c0, hcoord'_ne y c0 (by simp [hyu])] at hxy
              have hmem : yNew ∈ S0 := by
                rw [hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
              exact False.elim (hyNew.2.2.1 hmem)
            · subst y
              rw [hcoord'_ne x c0 (by simp [hxu]), hcoord'_u0c0] at hxy
              have hmem : yNew ∈ S0 := by
                rw [← hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
              exact False.elim (hyNew.2.2.1 hmem)
            · rw [hcoord'_ne x c0 (by simp [hxu]), hcoord'_ne y c0 (by simp [hyu])] at hxy
              exact st.genPos c0 hxy
          · rw [hcoord'_ne x c (by simp [hcc0]), hcoord'_ne y c (by simp [hcc0])] at hxy
            exact st.genPos c hxy
        unmoved := by
          intro x hx c
          have hx_old : ¬ (isF4_free G π x ∧ n - t ≤ (π x).val) :=
            fun h => hx ((hiff_pl x).mpr (Or.inl h))
          have hxu : x ≠ u0 := fun h => hx ((hiff_pl x).mpr (Or.inr ⟨h, hu0_free⟩))
          rw [hcoord'_ne x c (by simp [hxu])]; exact st.unmoved x hx_old c
        unmoved_other := by
          intro u hu c hc
          rcases (hiff_pl u).mp hu with hold | ⟨hu_eq, _⟩
          · have hu_ne : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
            rw [hcFree'_ne u hu_ne] at hc
            rw [hcoord'_ne u c (by simp [hu_ne])]; exact st.unmoved_other u hold c hc
          · subst u
            rw [hcFree'_u0] at hc
            rw [hcoord'_ne u0 c (by simp [hc])]; exact st.unmoved u0 hu0_not_old c
        bounds := by
          intro u hu c
          rcases (hiff_pl u).mp hu with hold | ⟨hu_eq, _⟩
          · have hu_ne : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
            rw [hcoord'_ne u c (by simp [hu_ne])]; exact st.bounds u hold c
          · subst u
            by_cases hcc0 : c = c0
            · subst c; rw [hcoord'_u0c0]
              have hpi_lt : ((π u0).val : ℝ) < ((π w0).val : ℝ) := Nat.cast_lt.mpr hw0_fwd.2
              have hge_w := hCu_ge_pi w0 hw0_Cu
              have hk0R : (k0 : ℝ) ≤ (mF G π u0 : ℝ) := Nat.cast_le.mpr hk0_le_mF
              exact ⟨by linarith [hyNew.1], by linarith [hyNew.2.1]⟩
            · rw [hcoord'_ne u0 c (by simp [hcc0]), st.unmoved u0 hu0_not_old c]
              have hu0F : isF G π u0 := by
                simp only [isF]; have := hu0_free.1; simp only [isF4] at this; omega
              have hlt := (mF_spec hdeg hmin hu0F).2.2
              have hltR : ((π u0).val : ℝ) < (mF G π u0 : ℝ) := Nat.cast_lt.mpr hlt
              exact ⟨le_rfl, by linarith⟩
        slot := by
          intro u hu
          rcases (hiff_pl u).mp hu with hold | ⟨hu_eq, _⟩
          · have hu_ne : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
            rw [hcFree'_ne u hu_ne, hcoord'_ne u (st.cFree u) (by simp [hu_ne])]
            exact st.slot u hold
          · subst u
            rw [hcFree'_u0, hcoord'_u0c0]
            exact ⟨k0, lt_of_le_of_lt hk0_le hyNew.1, hyNew.2.1⟩
        zeroFlip := by
          intro u v hu hadj hlt hvnB hnp c
          rcases (hiff_pl u).mp hu with hold | ⟨hu_eq, _⟩
          · have hu_ne : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
            have hv_ne : v ≠ u0 := fun h => by
              have : (π u).val < (π v).val := hlt; rw [h, hu0_val] at this; omega
            rw [hcoord'_ne u c (by simp [hu_ne]), hcoord'_ne v c (by simp [hv_ne])]
            exact st.zeroFlip u v hold hadj hlt hvnB (fun hp => hnp (Or.inl hp)) c
          · subst u
            have hv_Cu : v ∈ Cu :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩, hvnB⟩
            have hv_ne_u0 : v ≠ u0 := hadj.ne.symm
            have hv_ne_w0 : v ≠ w0 := fun h => hnp (Or.inr ⟨rfl, h⟩)
            rw [hcoord'_ne v c (fun h => hv_ne_u0 h.1)]
            by_cases hcc0 : c = c0
            · subst c; rw [hcoord'_u0c0]
              have hle := hwc_min c0 v hv_Cu
              have hne : st.coord w0 c0 ≠ st.coord v c0 := fun h => hv_ne_w0 (st.genPos c0 h).symm
              exact hyNew.2.2.2 (st.coord v c0) (Finset.mem_image_of_mem _ (Finset.mem_univ v))
                (lt_of_le_of_ne hle hne)
            · rw [hcoord'_ne u0 c (by simp [hcc0]), st.unmoved u0 hu0_not_old c]
              have hltR : ((π u0).val : ℝ) < ((π v).val : ℝ) := Nat.cast_lt.mpr hlt
              have hv_ge : ((π v).val : ℝ) ≤ st.coord v c := by
                rcases hCu_ready v hv_Cu with hM | hpl
                · rw [hM_unm v hM c]
                · exact (st.bounds v hpl c).1
              linarith
        pulled_spec := by
          intro u v hp
          rcases hp with hold | ⟨hu_eq, hv_eq⟩
          · have hsp := st.pulled_spec u v hold
            have hu_ne : u ≠ u0 := fun h => hu0_not_old (h ▸ hsp.1)
            have hv_ne : v ≠ u0 := fun h => by
              have : (π u).val < (π v).val := hsp.2.2.1; rw [h, hu0_val] at this; omega
            refine ⟨(hiff_pl u).mpr (Or.inl hsp.1), hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, ?_, ?_⟩
            · rw [htail'_ne u v hu_ne, hcFree'_ne u hu_ne]; exact hsp.2.2.2.2.1
            · rw [hcFree'_ne u hu_ne, hcoord'_ne v _ (by simp [hv_ne]),
                hcoord'_ne u _ (by simp [hu_ne])]
              exact hsp.2.2.2.2.2
          · subst u; subst v
            refine ⟨(hiff_pl u0).mpr (Or.inr ⟨rfl, hu0_free⟩), hw0_fwd.1, hw0_fwd.2, hw0_notB,
              by rw [htail'_u0, hcFree'_u0], ?_⟩
            rw [hcFree'_u0, hcoord'_u0c0, hcoord'_ne w0 c0 (fun h => hu0_ne_w0 h.1.symm)]
            exact hyNew.1
        pulled_card := by
          intro u hu
          rcases (hiff_pl u).mp hu with hold | ⟨hu_eq, _⟩
          · have hu_ne : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
            convert st.pulled_card u hold using 1
            congr 1; ext v; simp [pulled', hu_ne]
          · subst u
            rw [Finset.card_eq_one]
            refine ⟨w0, ?_⟩
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.elim
              (fun ho => False.elim (hu0_not_old (st.pulled_spec u0 v ho).1))
              (fun h => h.2), fun h => Or.inr ⟨rfl, h⟩⟩
        pulled_M_inj := by
          intro u1 u2 m hp1 hp2 hne hmM
          rcases hp1 with ho1 | ⟨hu1_eq, hm_eq⟩ <;> rcases hp2 with ho2 | ⟨hu2_eq, hm_eq2⟩
          · have h1 : u1 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_spec u1 m ho1).1)
            have h2 : u2 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_spec u2 m ho2).1)
            rw [htail'_ne u1 m h1, htail'_ne u2 m h2]
            exact st.pulled_M_inj u1 u2 m ho1 ho2 hne hmM
          · subst u2; subst m
            have h1 : u1 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_spec u1 w0 ho1).1)
            rw [htail'_ne u1 w0 h1, htail'_u0]
            exact hc0_ok hmM u1 ho1
          · subst u1; subst m
            have h2 : u2 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_spec u2 w0 ho2).1)
            rw [htail'_u0, htail'_ne u2 w0 h2]
            exact (hc0_ok hmM u2 ho2).symm
          · exact absurd (hu1_eq.trans hu2_eq.symm) hne
      }⟩
    · -- u0 is NOT F4_free: exact same state!
      have hsame : ∀ x, (isF4_free G π x ∧ n - (t + 1) ≤ (π x).val) ↔
          (isF4_free G π x ∧ n - t ≤ (π x).val) := by
        intro x; rw [hiff_pl x]; simp [hu0_free]
      exact ⟨{
        coord := st.coord
        pulled := st.pulled
        tailAx := st.tailAx
        cFree := st.cFree
        genPos := st.genPos
        unmoved := fun x hx => st.unmoved x (fun h => hx ((hsame x).mpr h))
        unmoved_other := fun u hu => st.unmoved_other u ((hsame u).mp hu)
        bounds := fun u hu => st.bounds u ((hsame u).mp hu)
        slot := fun u hu => st.slot u ((hsame u).mp hu)
        zeroFlip := fun u v hu => st.zeroFlip u v ((hsame u).mp hu)
        pulled_spec := fun u v hp =>
          let s := st.pulled_spec u v hp; ⟨(hsame u).mpr s.1, s.2⟩
        pulled_card := fun u hu => st.pulled_card u ((hsame u).mp hu)
        pulled_M_inj := st.pulled_M_inj
      }⟩

def isPlaced5b {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n)
    (t : ℕ) (x : Fin n) : Prop :=
  isF4_free G π x ∨
  (isF5 G π x ∧ (π x).val < t) ∨
  (∃ u, isF5 G π u ∧ (π u).val < t ∧ x ∈ fwdSet G π u ∧ ∀ w ∈ fwdSet G π u, π x ≤ π w)

private lemma isPlaced5b_isF {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {t : ℕ} {x : Fin n} (hx : isPlaced5b G π t x) : isF G π x := by
  rcases hx with hf | ⟨h5, _⟩ | ⟨u, hu5, _, hxf, hxmin⟩
  · simp only [isF]; have := hf.1; simp only [isF4] at this; omega
  · simp only [isF]; simp only [isF5] at h5; omega
  · have h4 := (isF4_paired_spec hdeg hmin hu5 hxf hxmin).1
    simp only [isF]; simp only [isF4] at h4; omega

private lemma fin3_triple_ne (c0 : Fin 3) :
    c0 ≠ c0 + 1 ∧ c0 ≠ c0 + 2 ∧ c0 + 1 ≠ c0 + 2 := by
  fin_cases c0 <;> decide

private lemma fin3_eq_one_of_three (c0 c : Fin 3) :
    c = c0 ∨ c = c0 + 1 ∨ c = c0 + 2 := by
  fin_cases c0 <;> fin_cases c <;> decide

/-- Stage 5b state: all `F4_free` vertices and all `F5` pairs `(a1(u), u)` with `(π u).val < t`
    have been placed. -/
private structure Stage5bState {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) (t : ℕ) where
  coord : Fin n → Pt
  pulled : Fin n → Fin n → Prop
  tailAx : Fin n → Fin n → Fin 3
  cFree : Fin n → Fin 3
  genPos : InGenPos coord
  unmoved : ∀ x, ¬ isPlaced5b G π t x → ∀ c, coord x c = ((π x).val : ℝ)
  unmoved_free_other : ∀ u, isF4_free G π u → ∀ c, c ≠ cFree u → coord u c = ((π u).val : ℝ)
  bounds : ∀ u, isPlaced5b G π t u → ∀ c,
    ((π u).val : ℝ) ≤ coord u c ∧ coord u c < (mF G π u : ℝ) + 1 / 4
  slot : ∀ u, isPlaced5b G π t u → ∀ c,
    coord u c = ((π u).val : ℝ) ∨
    ∃ k : ℕ, (k : ℝ) < coord u c ∧ coord u c < (k : ℝ) + 1 / 4
  zeroFlip : ∀ u v, isPlaced5b G π t u → G.Adj u v → π u < π v → ¬ isB G π v → ¬ pulled u v →
    ∀ c, coord u c < coord v c
  pulled_basic : ∀ u v, pulled u v →
    isPlaced5b G π t u ∧ G.Adj u v ∧ π u < π v ∧ ¬ isB G π v
  pulled_card : ∀ u, isPlaced5b G π t u →
    (Finset.univ.filter (fun v => pulled u v)).card = (fwdSet G π u).card - 3
  pulled_tail_neg : ∀ u v, pulled u v → coord v (tailAx u v) < coord u (tailAx u v)
  pulled_tail_inj : ∀ u v1 v2, pulled u v1 → pulled u v2 → v1 ≠ v2 → tailAx u v1 ≠ tailAx u v2
  pulled_free_tail : ∀ u v, isF4_free G π u → pulled u v → tailAx u v = cFree u
  pulled_head_F : ∀ u v, pulled u v → isF G π v →
    ∃ ch : Fin 3, ch ≠ tailAx u v ∧ (∀ w, pulled v w → ch ≠ tailAx v w) ∧ coord u ch < coord v ch
  pulled_head_M : ∀ u v, pulled u v → isM G π v →
    ∀ c, c ≠ tailAx u v → coord u c < coord v c
  pulled_M_distinct_or_3b : ∀ u1 u2 m, pulled u1 m → pulled u2 m → u1 ≠ u2 → isM G π m →
    tailAx u1 m ≠ tailAx u2 m ∨ (bwdSet G π m).card = 2
  pulled_a1 : ∀ u v, isF5 G π u → (π u).val < t →
    v ∈ fwdSet G π u → (∀ w ∈ fwdSet G π u, π v ≤ π w) → pulled u v

private lemma stage5b_step {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    {t : ℕ} (ht : t < n) (st : Stage5bState G π t) :
    Nonempty (Stage5bState G π (t + 1)) := by
  have hbij : Function.Bijective π := Finite.injective_iff_bijective.mp hmin.1
  obtain ⟨u0, hu0_pi⟩ := hbij.2 ⟨t, ht⟩
  have hu0_val : (π u0).val = t := congrArg Fin.val hu0_pi
  by_cases hu0_5 : isF5 G π u0
  · -- Place the F5 source pair (a1, u0)!
    obtain ⟨a1, ha1_fwd, a2, ha2_fwd, _, _, hlt12, _, ha1_min, ha2_min, ha1_deg, ha2_d3, _, _⟩ :=
      lemma_P1 hdeg hmin hu0_5
    have ha1_props := (Finset.mem_filter.mp ha1_fwd).2
    have ha2_props := (Finset.mem_filter.mp ha2_fwd).2
    have ha1_spec := isF4_paired_spec hdeg hmin hu0_5 ha1_fwd ha1_min
    have ha1_paired : isF4_paired G π a1 := ⟨u0, hu0_5, ha1_fwd, ha1_min⟩
    have hu0_ne_a1 : u0 ≠ a1 := ha1_props.1.ne
    have hu0_not_old : ¬ isPlaced5b G π t u0 := by
      rintro (hf | ⟨_, hlt⟩ | ⟨u', hu'5, _, hu0f, hu0m⟩)
      · have := hf.1; simp only [isF4, isF5] at this hu0_5; omega
      · omega
      · have := (isF4_paired_spec hdeg hmin hu'5 hu0f hu0m).1
        simp only [isF4, isF5] at this hu0_5; omega
    have ha1_not_old : ¬ isPlaced5b G π t a1 := by
      rintro (hf | ⟨h5, _⟩ | ⟨u', hu'5, hlt', ha1f', ha1m'⟩)
      · exact hf.2 ha1_paired
      · have := ha1_deg.1; simp only [isF5] at h5; omega
      · have hbu' := (isF4_paired_spec hdeg hmin hu'5 ha1f' ha1m').2.2
        have hu0_in : u0 ∈ bwdSet G π a1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1_props.1.symm, ha1_props.2⟩
        rw [hbu', Finset.mem_singleton] at hu0_in
        subst hu0_in; omega
    have hiff_pl : ∀ x, isPlaced5b G π (t + 1) x ↔ isPlaced5b G π t x ∨ x = u0 ∨ x = a1 := by
      intro x; constructor
      · rintro (hf | ⟨h5, hlt⟩ | ⟨u', hu'5, hlt', hxf, hxm⟩)
        · exact Or.inl (Or.inl hf)
        · by_cases hlt' : (π x).val < t
          · exact Or.inl (Or.inr (Or.inl ⟨h5, hlt'⟩))
          · exact Or.inr (Or.inl (hmin.1 (Fin.ext (by omega))))
        · by_cases hlt' : (π u').val < t
          · exact Or.inl (Or.inr (Or.inr ⟨u', hu'5, hlt', hxf, hxm⟩))
          · have hu'_eq : u' = u0 := hmin.1 (Fin.ext (by omega))
            subst hu'_eq
            have hxa1 : x = a1 := hmin.1 (le_antisymm (hxm a1 ha1_fwd) (ha1_min x hxf))
            exact Or.inr (Or.inr hxa1)
      · rintro (hold | rfl | rfl)
        · rcases hold with hf | ⟨h5, hlt⟩ | ⟨u', hu'5, hlt', hxf, hxm⟩
          · exact Or.inl hf
          · exact Or.inr (Or.inl ⟨h5, by omega⟩)
          · exact Or.inr (Or.inr ⟨u', hu'5, by omega, hxf, hxm⟩)
        · exact Or.inr (Or.inl ⟨hu0_5, by omega⟩)
        · exact Or.inr (Or.inr ⟨u0, hu0_5, by omega, ha1_fwd, ha1_min⟩)
    -- No old placed vertex has a forward edge to u0 or a1!
    have hno_in_u0 : ∀ x, ¬ (G.Adj x u0 ∧ π x < π u0) := by
      intro x ⟨hadj, hlt⟩
      have hm : x ∈ bwdSet G π u0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hlt⟩
      have h0 := isF5_bwd_zero hdeg hmin.1 hu0_5
      rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty _ hm
    have hno_in_a1 : ∀ x, x ≠ u0 → ¬ (G.Adj x a1 ∧ π x < π a1) := by
      intro x hxu ⟨hadj, hlt⟩
      have hm : x ∈ bwdSet G π a1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hlt⟩
      rw [ha1_spec.2.2, Finset.mem_singleton] at hm; exact hxu hm
    have hM_unm : ∀ m, isM G π m → ∀ c, st.coord m c = ((π m).val : ℝ) := by
      intro m hm c; refine st.unmoved m (fun hpl => ?_) c
      have hF := isPlaced5b_isF hdeg hmin hpl; simp only [isF, isM] at hF hm; omega
    -- Candidate target sets C1 (for a1) and C2 (for u0, excluding a1)
    let C1 : Finset (Fin n) := (fwdSet G π a1).filter (fun w => ¬ isB G π w)
    let C2 : Finset (Fin n) := ((fwdSet G π u0).erase a1).filter (fun w => ¬ isB G π w)
    have hC1_ne : C1.Nonempty := by
      obtain ⟨y1, hy1, _, _, _, hy1_f, _, _⟩ := lemma_P2 hdeg hmin ha1_deg.1
      refine ⟨y1, Finset.mem_filter.mpr ⟨hy1, fun hb => ?_⟩⟩
      have := fwd_add_bwd_eq_deg G hmin.1 y1; have := hdeg y1; simp only [isB] at hb; omega
    have ha2_notB : ¬ isB G π a2 := by
      intro hb
      have := fwd_add_bwd_eq_deg G hmin.1 a2; have := hdeg a2; simp only [isB] at hb; omega
    have ha2_ne_a1 : a2 ≠ a1 := fun h => lt_irrefl _ (h ▸ hlt12)
    have ha2_C2 : a2 ∈ C2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha2_ne_a1, ha2_fwd⟩, ha2_notB⟩
    have hC2_ne : C2.Nonempty := ⟨a2, ha2_C2⟩
    -- Every w ∈ C1 ∪ C2 lies in M ∪ F4_free (hence is NOT u0 or a1, and already finalized!)
    have hC1_ready : ∀ w ∈ C1, isM G π w ∨ isF4_free G π w := by
      intro w hw
      have hwf := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      rcases not_isB_iff_F_or_M (Finset.mem_filter.mp hw).2 with hwF | hwM
      · right
        have hnf : ¬ isForbEdgeF G π a1 a1 w := by
          rintro ⟨_, h5, _⟩; have := ha1_deg.1; omega
        exact fwd_F_is_F4_free hdeg hmin hwf.1 hwf.2 hwF hnf
      · exact Or.inl hwM
    have hC2_ready : ∀ w ∈ C2, isM G π w ∨ isF4_free G π w := by
      intro w hw
      have hw_er := Finset.mem_erase.mp (Finset.mem_filter.mp hw).1
      have hwf := (Finset.mem_filter.mp hw_er.2).2
      rcases not_isB_iff_F_or_M (Finset.mem_filter.mp hw).2 with hwF | hwM
      · right
        have hnf : ¬ isForbEdgeF G π u0 u0 w := by
          rintro ⟨_, _, hminw⟩
          exact hw_er.1 (hmin.1 (le_antisymm (hminw a1 ha1_fwd) (ha1_min w hw_er.2)))
        exact fwd_F_is_F4_free hdeg hmin hwf.1 hwf.2 hwF hnf
      · exact Or.inl hwM
    have hready_ne : ∀ w, (isM G π w ∨ isF4_free G π w) → w ≠ u0 ∧ w ≠ a1 := by
      intro w hw
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h; rcases hw with hM | hF
        · simp only [isM, isF5] at hM hu0_5; omega
        · have := hF.1; simp only [isF4, isF5] at this hu0_5; omega
      · subst h; rcases hw with hM | hF
        · simp only [isM] at hM; have := ha1_deg.1; omega
        · exact hF.2 ha1_paired
    have hready_ge_pi : ∀ w, (isM G π w ∨ isF4_free G π w) →
        ∀ c, ((π w).val : ℝ) ≤ st.coord w c := by
      intro w hw c
      rcases hw with hM | hF
      · rw [hM_unm w hM c]
      · exact (st.bounds w (Or.inl hF) c).1
    have hready_slot : ∀ w, (isM G π w ∨ isF4_free G π w) →
        ∀ c, ∃ k : ℕ, (k : ℝ) ≤ st.coord w c ∧ st.coord w c < (k : ℝ) + 1 / 4 := by
      intro w hw c
      rcases hw with hM | hF
      · exact ⟨(π w).val, by rw [hM_unm w hM c], by rw [hM_unm w hM c]; linarith⟩
      · rcases st.slot w (Or.inl hF) c with heq | ⟨k, h1, h2⟩
        · exact ⟨(π w).val, heq.ge, by rw [heq]; linarith⟩
        · exact ⟨k, h1.le, h2⟩
    let w1_fn : Fin 3 → Fin n := fun c =>
      (Finset.exists_min_image C1 (fun w => st.coord w c) hC1_ne).choose
    have hw1_mem : ∀ c, w1_fn c ∈ C1 := fun c =>
      (Finset.exists_min_image C1 (fun w => st.coord w c) hC1_ne).choose_spec.1
    have hw1_min : ∀ c, ∀ w ∈ C1, st.coord (w1_fn c) c ≤ st.coord w c := fun c =>
      (Finset.exists_min_image C1 (fun w => st.coord w c) hC1_ne).choose_spec.2
    let w2_fn : Fin 3 → Fin n := fun c =>
      (Finset.exists_min_image C2 (fun w => st.coord w c) hC2_ne).choose
    have hw2_mem : ∀ c, w2_fn c ∈ C2 := fun c =>
      (Finset.exists_min_image C2 (fun w => st.coord w c) hC2_ne).choose_spec.1
    have hw2_min : ∀ c, ∀ w ∈ C2, st.coord (w2_fn c) c ≤ st.coord w c := fun c =>
      (Finset.exists_min_image C2 (fun w => st.coord w c) hC2_ne).choose_spec.2
    -- Unified Subcase 3a / 3b axis selection!
    have hex_c0 : ∃ c0 : Fin 3,
        (isM G π (w1_fn c0) → ∀ x, st.pulled x (w1_fn c0) → st.tailAx x (w1_fn c0) ≠ c0) ∧
        (isM G π (w2_fn c0) → ∀ x, st.pulled x (w2_fn c0) → st.tailAx x (w2_fn c0) ≠ c0) ∧
        (w1_fn c0 = w2_fn c0 → isM G π (w1_fn c0) → (bwdSet G π (w1_fn c0)).card = 2) := by
      by_cases h3a : ∃ c0 : Fin 3,
          (isM G π (w1_fn c0) → ∀ x, st.pulled x (w1_fn c0) → st.tailAx x (w1_fn c0) ≠ c0) ∧
          (isM G π (w2_fn c0) → ∀ x, st.pulled x (w2_fn c0) → st.tailAx x (w2_fn c0) ≠ c0) ∧
          ¬ (w1_fn c0 = w2_fn c0 ∧ isM G π (w1_fn c0))
      · obtain ⟨c0, h1, h2, h3⟩ := h3a
        exact ⟨c0, h1, h2, fun heq hM => False.elim (h3 ⟨heq, hM⟩)⟩
      · -- Subcase 3b: prove w1_fn c = w2_fn c = m = a2 ∈ M for all c, with bwd(m).card = 2!
        push Not at h3a
        let M1 := C1.filter (fun w => isM G π w)
        let M2 := C2.filter (fun w => isM G π w)
        -- Helper: for any m ∈ M1, prev(m) has size ≤ 1 (since a1 ∈ bwd(m) ∩ F is unplaced!)
        have hprev_le1_M1 : ∀ m ∈ M1, (Finset.univ.filter (fun x => st.pulled x m)).card ≤ 1 := by
          intro m hm
          have hmC1 := (Finset.mem_filter.mp hm).1
          have hmM := (Finset.mem_filter.mp hm).2
          have hmfwd := (Finset.mem_filter.mp (Finset.mem_filter.mp hmC1).1).2
          have ha1_in : a1 ∈ (bwdSet G π m).filter (fun x => 4 ≤ (fwdSet G π x).card) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hmfwd.1.symm, hmfwd.2⟩, ?_⟩
            have := ha1_deg.1; omega
          have ha1_np : a1 ∉ Finset.univ.filter (fun x => st.pulled x m) := fun h =>
            ha1_not_old (st.pulled_basic a1 m (Finset.mem_filter.mp h).2).1
          have hsub : insert a1 (Finset.univ.filter (fun x => st.pulled x m)) ⊆
              (bwdSet G π m).filter (fun x => 4 ≤ (fwdSet G π x).card) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxp
            · exact ha1_in
            · have hb := st.pulled_basic x m (Finset.mem_filter.mp hxp).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hb.2.1.symm, hb.2.2.1⟩, isPlaced5b_isF hdeg hmin hb.1⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem ha1_np] at hc
          have := lemma_P3_bwd hdeg hmin hmM.2; omega
        have hprev_le1_M2 : ∀ m ∈ M2, (Finset.univ.filter (fun x => st.pulled x m)).card ≤ 1 := by
          intro m hm
          have hmC2 := (Finset.mem_filter.mp hm).1
          have hmM := (Finset.mem_filter.mp hm).2
          have hmfwd :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hmC2).1).2).2
          have hu0_in : u0 ∈ (bwdSet G π m).filter (fun x => 4 ≤ (fwdSet G π x).card) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hmfwd.1.symm, hmfwd.2⟩, ?_⟩
            simp only [isF5] at hu0_5; omega
          have hu0_np : u0 ∉ Finset.univ.filter (fun x => st.pulled x m) := fun h =>
            hu0_not_old (st.pulled_basic u0 m (Finset.mem_filter.mp h).2).1
          have hsub : insert u0 (Finset.univ.filter (fun x => st.pulled x m)) ⊆
              (bwdSet G π m).filter (fun x => 4 ≤ (fwdSet G π x).card) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxp
            · exact hu0_in
            · have hb := st.pulled_basic x m (Finset.mem_filter.mp hxp).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hb.2.1.symm, hb.2.2.1⟩, isPlaced5b_isF hdeg hmin hb.1⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hu0_np] at hc
          have := lemma_P3_bwd hdeg hmin hmM.2; omega
        -- Extract forbidden axis f1 (from M1's min) and f2 (from M2's min)
        have hex_f1 : ∃ f1 : Fin 3, ∀ c, c ≠ f1 → isM G π (w1_fn c) →
            ∀ x, st.pulled x (w1_fn c) → st.tailAx x (w1_fn c) ≠ c := by
          by_cases hM1 : M1.Nonempty
          · obtain ⟨m1, hm1_mem, hm1_min⟩ := Finset.exists_min_image M1 π hM1
            have hm1_C1 := (Finset.mem_filter.mp hm1_mem).1
            have hm1_M := (Finset.mem_filter.mp hm1_mem).2
            have heq_m1 : ∀ c, isM G π (w1_fn c) → w1_fn c = m1 := fun c hM =>
              min_coord_M_unique hmin.1 hM_unm hM (hw1_min c) hm1_C1 hm1_M
                (fun x hx hxM => hm1_min x (Finset.mem_filter.mpr ⟨hx, hxM⟩)) (hw1_mem c)
            let prev1 := Finset.univ.filter (fun x => st.pulled x m1)
            by_cases hp1 : prev1.Nonempty
            · obtain ⟨x1, hx1⟩ := hp1
              refine ⟨st.tailAx x1 m1, fun c hc hM x hx => ?_⟩
              rw [heq_m1 c hM] at hx ⊢
              have hx_eq : x = x1 := Finset.card_le_one.mp (hprev_le1_M1 m1 hm1_mem) x
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) x1 hx1
              exact hx_eq ▸ hc.symm
            · rw [Finset.not_nonempty_iff_eq_empty] at hp1
              refine ⟨0, fun c _ hM x hx => ?_⟩
              rw [heq_m1 c hM] at hx
              have : x ∈ prev1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
              rw [hp1] at this; exact absurd this (Finset.notMem_empty _)
          · exact ⟨0, fun c _ hM =>
              False.elim (hM1 ⟨w1_fn c, Finset.mem_filter.mpr ⟨hw1_mem c, hM⟩⟩)⟩
        have hex_f2 : ∃ f2 : Fin 3, ∀ c, c ≠ f2 → isM G π (w2_fn c) →
            ∀ x, st.pulled x (w2_fn c) → st.tailAx x (w2_fn c) ≠ c := by
          by_cases hM2 : M2.Nonempty
          · obtain ⟨m2, hm2_mem, hm2_min⟩ := Finset.exists_min_image M2 π hM2
            have hm2_C2 := (Finset.mem_filter.mp hm2_mem).1
            have hm2_M := (Finset.mem_filter.mp hm2_mem).2
            have heq_m2 : ∀ c, isM G π (w2_fn c) → w2_fn c = m2 := fun c hM =>
              min_coord_M_unique hmin.1 hM_unm hM (hw2_min c) hm2_C2 hm2_M
                (fun x hx hxM => hm2_min x (Finset.mem_filter.mpr ⟨hx, hxM⟩)) (hw2_mem c)
            let prev2 := Finset.univ.filter (fun x => st.pulled x m2)
            by_cases hp2 : prev2.Nonempty
            · obtain ⟨x2, hx2⟩ := hp2
              refine ⟨st.tailAx x2 m2, fun c hc hM x hx => ?_⟩
              rw [heq_m2 c hM] at hx ⊢
              have hx_eq : x = x2 := Finset.card_le_one.mp (hprev_le1_M2 m2 hm2_mem) x
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) x2 hx2
              exact hx_eq ▸ hc.symm
            · rw [Finset.not_nonempty_iff_eq_empty] at hp2
              refine ⟨0, fun c _ hM x hx => ?_⟩
              rw [heq_m2 c hM] at hx
              have : x ∈ prev2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
              rw [hp2] at this; exact absurd this (Finset.notMem_empty _)
          · exact ⟨0, fun c _ hM =>
              False.elim (hM2 ⟨w2_fn c, Finset.mem_filter.mpr ⟨hw2_mem c, hM⟩⟩)⟩
        obtain ⟨f1, hf1⟩ := hex_f1
        obtain ⟨f2, hf2⟩ := hex_f2
        obtain ⟨cstar, hcs1, hcs2⟩ := fin3_exists_ne_two f1 f2
        have h3b_cs : w1_fn cstar = w2_fn cstar ∧ isM G π (w1_fn cstar) :=
          h3a cstar (hf1 cstar hcs1) (hf2 cstar hcs2)
        let m := w1_fn cstar
        have hm_M : isM G π m := h3b_cs.2
        have hm_C1 : m ∈ C1 := hw1_mem cstar
        have hm_C2 : m ∈ C2 := by show w1_fn cstar ∈ C2; rw [h3b_cs.1]; exact hw2_mem cstar
        -- Since u0 ≠ a1 are BOTH in bwd(m) ∩ F (size ≤ 2 by P3), NO old vertex pulled into m!
        have hm_bwd_F_sub : ({u0, a1} : Finset (Fin n)) ⊆
            (bwdSet G π m).filter (fun x => 4 ≤ (fwdSet G π x).card) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · have hf :=
              (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hm_C2).1).2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hf.1.symm, hf.2⟩, by simp only [isF5] at hu0_5; omega⟩
          · have hf := (Finset.mem_filter.mp (Finset.mem_filter.mp hm_C1).1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hf.1.symm, hf.2⟩, by have := ha1_deg.1; omega⟩
        have hm_bwd_F_eq :
            (bwdSet G π m).filter (fun x => 4 ≤ (fwdSet G π x).card) = {u0, a1} := by
          have hle2 := lemma_P3_bwd hdeg hmin hm_M.2
          have hcard2 : ({u0, a1} : Finset (Fin n)).card = 2 := Finset.card_pair hu0_ne_a1
          exact (Finset.eq_of_subset_of_card_le hm_bwd_F_sub (by omega)).symm
        have hm_no_prev : ∀ x, ¬ st.pulled x m := by
          intro x hx
          have hb := st.pulled_basic x m hx
          have hmem : x ∈ (bwdSet G π m).filter (fun y => 4 ≤ (fwdSet G π y).card) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hb.2.1.symm, hb.2.2.1⟩, isPlaced5b_isF hdeg hmin hb.1⟩
          rw [hm_bwd_F_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hu0_not_old hb.1
          · exact ha1_not_old hb.1
        -- Moreover m is the π-min of BOTH C1 ∩ M and C2 ∩ M!
        have hm_min_M1 : ∀ x ∈ C1, isM G π x → π m ≤ π x := by
          intro x hx hxM
          have hle := hw1_min cstar x hx
          rw [hM_unm m hm_M cstar, hM_unm x hxM cstar] at hle
          exact Nat.cast_le.mp hle
        have hm_min_M2 : ∀ x ∈ C2, isM G π x → π m ≤ π x := by
          intro x hx hxM
          have hle := hw2_min cstar x hx
          rw [← h3b_cs.1, hM_unm m hm_M cstar, hM_unm x hxM cstar] at hle
          exact Nat.cast_le.mp hle
        -- Therefore for EVERY c : Fin 3, w1_fn c = m ∧ w2_fn c = m!
        have hall_eq_m : ∀ c : Fin 3, w1_fn c = m ∧ w2_fn c = m := by
          intro c
          have h1 : isM G π (w1_fn c) → ∀ x, st.pulled x (w1_fn c) → st.tailAx x (w1_fn c) ≠ c := by
            intro hM x hx
            have heq := min_coord_M_unique hmin.1 hM_unm hM (hw1_min c) hm_C1 hm_M hm_min_M1
              (hw1_mem c)
            exact False.elim (hm_no_prev x (heq ▸ hx))
          have h2 : isM G π (w2_fn c) → ∀ x, st.pulled x (w2_fn c) → st.tailAx x (w2_fn c) ≠ c := by
            intro hM x hx
            have heq := min_coord_M_unique hmin.1 hM_unm hM (hw2_min c) hm_C2 hm_M hm_min_M2
              (hw2_mem c)
            exact False.elim (hm_no_prev x (heq ▸ hx))
          have h3 := h3a c h1 h2
          have heq1 := min_coord_M_unique hmin.1 hM_unm h3.2 (hw1_min c) hm_C1 hm_M hm_min_M1
            (hw1_mem c)
          exact ⟨heq1, h3.1.symm.trans heq1⟩
        -- Structural Miracle: m = a2, hence 3 ≤ d⁺(m), hence d⁻(m) = 2!
        have hm_eq_a2 : m = a2 := by
          have hm_fwd : m ∈ fwdSet G π u0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hm_C2).1).2
          have hm_nea1 : m ≠ a1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hm_C2).1).1
          have hle_pi : π a2 ≤ π m := ha2_min m hm_fwd hm_nea1
          by_contra hne
          have hlt_pi : (π a2).val < (π m).val :=
            lt_of_le_of_ne hle_pi (fun h => hne (hmin.1 (Fin.ext h)).symm)
          -- a2 ∈ C2 ⊆ M ∪ F4_free, so a2 has an unmoved axis c'!
          have hex_unm : ∃ c' : Fin 3, st.coord a2 c' = ((π a2).val : ℝ) := by
            rcases hC2_ready a2 ha2_C2 with hM | hfree
            · exact ⟨0, hM_unm a2 hM 0⟩
            · exact ⟨st.cFree a2 + 1,
                st.unmoved_free_other a2 hfree _ (fin3_ne_add_one (st.cFree a2)).symm⟩
          obtain ⟨c', hc'⟩ := hex_unm
          have hmin_c' := hw2_min c' a2 ha2_C2
          rw [(hall_eq_m c').2, hM_unm m hm_M c', hc'] at hmin_c'
          have hle' : (π m).val ≤ (π a2).val := Nat.cast_le.mp hmin_c'
          omega
        have hm_bwd2 : (bwdSet G π m).card = 2 := by
          have hd3 : 3 ≤ (fwdSet G π m).card := hm_eq_a2 ▸ ha2_d3
          have hsum := fwd_add_bwd_eq_deg G hmin.1 m
          have hd5 := hdeg m
          have hge2 : 2 ≤ (bwdSet G π m).card := by
            have hsub : ({u0, a1} : Finset (Fin n)) ⊆ bwdSet G π m :=
              hm_bwd_F_sub.trans (Finset.filter_subset _ _)
            have := Finset.card_le_card hsub; rwa [Finset.card_pair hu0_ne_a1] at this
          omega
        refine ⟨0, ?_, ?_, ?_⟩
        · intro _ x hx; rw [(hall_eq_m 0).1] at hx; exact False.elim (hm_no_prev x hx)
        · intro _ x hx; rw [(hall_eq_m 0).2] at hx; exact False.elim (hm_no_prev x hx)
        · intro _ _; rw [(hall_eq_m 0).1]; exact hm_bwd2
    -- Now perform the unified 3-move placement using c0, c1 := c0 + 1, c2 := c0 + 2!
    obtain ⟨c0, hc0_1, hc0_2, hc0_3b⟩ := hex_c0
    let c1 : Fin 3 := c0 + 1
    let c2 : Fin 3 := c0 + 2
    have hctri := fin3_triple_ne c0
    have hc01 : c0 ≠ c1 := hctri.1
    have hc02 : c0 ≠ c2 := hctri.2.1
    have hc12 : c1 ≠ c2 := hctri.2.2
    let w1 := w1_fn c0
    let w2 := w2_fn c0
    have hw1_C1 : w1 ∈ C1 := hw1_mem c0
    have hw2_C2 : w2 ∈ C2 := hw2_mem c0
    have hw1_fwd := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1_C1).1).2
    have hw1_notB : ¬ isB G π w1 := (Finset.mem_filter.mp hw1_C1).2
    have hw2_er := Finset.mem_erase.mp (Finset.mem_filter.mp hw2_C2).1
    have hw2_ne_a1 : w2 ≠ a1 := hw2_er.1
    have hw2_fwd := (Finset.mem_filter.mp hw2_er.2).2
    have hw2_notB : ¬ isB G π w2 := (Finset.mem_filter.mp hw2_C2).2
    have hw1_ne := hready_ne w1 (hC1_ready w1 hw1_C1)
    have hw2_ne := hready_ne w2 (hC2_ready w2 hw2_C2)
    obtain ⟨k1, hk1_le, hk1_lt⟩ := hready_slot w1 (hC1_ready w1 hw1_C1) c0
    obtain ⟨k2, hk2_le, hk2_lt⟩ := hready_slot w2 (hC2_ready w2 hw2_C2) c0
    -- Upper bounds k1 ≤ mF a1, k2 ≤ mF u0, and (π a1).val < mF u0!
    have ha1_F : isF G π a1 := by simp only [isF]; have := ha1_deg.1; omega
    have hu0_F : isF G π u0 := by simp only [isF]; simp only [isF5] at hu0_5; omega
    have hw1_lt_mF : st.coord w1 c0 < (mF G π a1 : ℝ) + 1 / 4 := by
      obtain ⟨ws, hws_fwd, hws_nB, _, hws_case⟩ := mF_witness_step hdeg hmin ha1_F
      have hle := hw1_min c0 ws (Finset.mem_filter.mpr ⟨hws_fwd, hws_nB⟩)
      rcases hws_case with ⟨hM, heq⟩ | ⟨hfree, hmle⟩
      · rw [hM_unm ws hM c0, heq] at hle; linarith
      · have hb := (st.bounds ws (Or.inl hfree) c0).2
        have hmleR : (mF G π ws : ℝ) ≤ (mF G π a1 : ℝ) := Nat.cast_le.mpr hmle
        linarith
    have hw2_lt_mF : st.coord w2 c0 < (mF G π u0 : ℝ) + 1 / 4 := by
      obtain ⟨ws, hws_fwd, hws_nB, hws_nf, hws_case⟩ := mF_witness_step hdeg hmin hu0_F
      have hws_nea1 : ws ≠ a1 := fun h => hws_nf ⟨rfl, hu0_5, h ▸ ha1_min⟩
      have hle := hw2_min c0 ws
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hws_nea1, hws_fwd⟩, hws_nB⟩)
      rcases hws_case with ⟨hM, heq⟩ | ⟨hfree, hmle⟩
      · rw [hM_unm ws hM c0, heq] at hle; linarith
      · have hb := (st.bounds ws (Or.inl hfree) c0).2
        have hmleR : (mF G π ws : ℝ) ≤ (mF G π u0 : ℝ) := Nat.cast_le.mpr hmle
        linarith
    have hk1_le_mF : k1 ≤ mF G π a1 := nat_le_of_lt_add_quarter (lt_of_le_of_lt hk1_le hw1_lt_mF)
    have hk2_le_mF : k2 ≤ mF G π u0 := nat_le_of_lt_add_quarter (lt_of_le_of_lt hk2_le hw2_lt_mF)
    have ha1_lt_mFu0 : (π a1).val < mF G π u0 := by
      obtain ⟨ws, hws_fwd, _, hws_nf, hws_case⟩ := mF_witness_step hdeg hmin hu0_F
      have hws_nea1 : ws ≠ a1 := fun h => hws_nf ⟨rfl, hu0_5, h ▸ ha1_min⟩
      have hlt_a1ws : (π a1).val < (π ws).val :=
        lt_of_le_of_ne (ha1_min ws hws_fwd) (fun h => hws_nea1 (hmin.1 (Fin.ext h)).symm)
      rcases hws_case with ⟨_, heq⟩ | ⟨hfree, hmle⟩
      · omega
      · have hFws : isF G π ws := by
          simp only [isF]; have := hfree.1; simp only [isF4] at this; omega
        have := (mF_spec hdeg hmin hFws).2.2; omega
    -- Compute the 3 new coordinates: ya1 (a1 on c0), yu1 (u0 on c1), yu0 (u0 on c0)
    let Sc0 : Finset ℝ := Finset.univ.image (fun x => st.coord x c0)
    let Sc1 : Finset ℝ := Finset.univ.image (fun x => st.coord x c1)
    let ya1 : ℝ := pickJustAbove (st.coord w1 c0) Sc0 ((k1 : ℝ) + 1 / 4)
    have hya1 := pickJustAbove_spec Sc0 hk1_lt
    let yu1 : ℝ := pickJustAbove ((π a1).val : ℝ) Sc1 (((π a1).val : ℝ) + 1 / 4)
    have hyu1 := pickJustAbove_spec Sc1 (by linarith : ((π a1).val : ℝ) < ((π a1).val : ℝ) + 1 / 4)
    let Sc0' : Finset ℝ := insert ya1 Sc0
    let yu0 : ℝ := pickJustAbove (st.coord w2 c0) Sc0' ((k2 : ℝ) + 1 / 4)
    have hyu0 := pickJustAbove_spec Sc0' hk2_lt
    have hyu0_ne_ya1 : yu0 ≠ ya1 := fun h =>
      hyu0.2.2.1 (show yu0 ∈ Sc0' by rw [h]; exact Finset.mem_insert_self ya1 Sc0)
    have hyu0_not_Sc0 : yu0 ∉ Sc0 := fun h => hyu0.2.2.1 (Finset.mem_insert_of_mem h)
    -- Updated maps
    let coord' : Fin n → Pt := fun x c =>
      if x = a1 ∧ c = c0 then ya1
      else if x = u0 ∧ c = c1 then yu1
      else if x = u0 ∧ c = c0 then yu0
      else st.coord x c
    let pulled' : Fin n → Fin n → Prop := fun x y =>
      st.pulled x y ∨ (x = a1 ∧ y = w1) ∨ (x = u0 ∧ y = a1) ∨ (x = u0 ∧ y = w2)
    let tailAx' : Fin n → Fin n → Fin 3 := fun x y =>
      if x = a1 ∧ y = w1 then c0
      else if x = u0 ∧ y = a1 then c1
      else if x = u0 ∧ y = w2 then c0
      else st.tailAx x y
    -- Evaluation lemmas for coord' and tailAx'
    have hca1_0 : coord' a1 c0 = ya1 := by simp [coord']
    have hcu0_1 : coord' u0 c1 = yu1 := by simp [coord', hu0_ne_a1]
    have hcu0_0 : coord' u0 c0 = yu0 := by simp [coord', hu0_ne_a1, hc01]
    have hc_other : ∀ x c, ¬ (x = a1 ∧ c = c0) → ¬ (x = u0 ∧ c = c1) → ¬ (x = u0 ∧ c = c0) →
        coord' x c = st.coord x c := fun x c h1 h2 h3 => by simp [coord', h1, h2, h3]
    have hc_not_pair : ∀ x c, x ≠ u0 → x ≠ a1 → coord' x c = st.coord x c :=
      fun x c h1 h2 => hc_other x c (fun h => h2 h.1) (fun h => h1 h.1) (fun h => h1 h.1)
    have hc_c1_ne : ∀ x, x ≠ u0 → coord' x c1 = st.coord x c1 := fun x hx =>
      hc_other x c1 (fun h => hc01 h.2.symm) (fun h => hx h.1) (fun h => hc01 h.2.symm)
    have hc_c2 : ∀ x, coord' x c2 = st.coord x c2 := fun x =>
      hc_other x c2 (fun h => hc02 h.2.symm) (fun h => hc12 h.2.symm) (fun h => hc02 h.2.symm)
    have hta1 : tailAx' a1 w1 = c0 := by simp [tailAx']
    have htu0_a1 : tailAx' u0 a1 = c1 := by simp [tailAx', hu0_ne_a1]
    have htu0_w2 : tailAx' u0 w2 = c0 := by simp [tailAx', hu0_ne_a1, hw2_ne_a1]
    have ht_old : ∀ x y, x ≠ u0 → x ≠ a1 → tailAx' x y = st.tailAx x y :=
      fun x y h1 h2 => by simp [tailAx', h1, h2]
    refine ⟨{
      coord := coord'
      pulled := pulled'
      tailAx := tailAx'
      cFree := st.cFree
      genPos := by
        intro c x y hxy; dsimp only at hxy
        rcases fin3_eq_one_of_three c0 c with hc_eq | hc_eq | hc_eq
        · subst c
          by_cases hxa : x = a1
          · subst x
            by_cases hya : y = a1
            · exact hya.symm
            · by_cases hyu : y = u0
              · subst y; rw [hca1_0, hcu0_0] at hxy; exact absurd hxy.symm hyu0_ne_ya1
              · rw [hca1_0, hc_not_pair y c0 hyu hya] at hxy
                have hmem : ya1 ∈ Sc0 := by
                  rw [hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
                exact False.elim (hya1.2.2.1 hmem)
          · by_cases hxu : x = u0
            · subst x
              by_cases hya : y = a1
              · subst y; rw [hcu0_0, hca1_0] at hxy; exact absurd hxy hyu0_ne_ya1
              · by_cases hyu : y = u0
                · exact hyu.symm
                · rw [hcu0_0, hc_not_pair y c0 hyu hya] at hxy
                  have hmem : yu0 ∈ Sc0 := by
                    rw [hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
                  exact False.elim (hyu0_not_Sc0 hmem)
            · by_cases hya : y = a1
              · subst y; rw [hc_not_pair x c0 hxu hxa, hca1_0] at hxy
                have hmem : ya1 ∈ Sc0 := by
                  rw [← hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
                exact False.elim (hya1.2.2.1 hmem)
              · by_cases hyu : y = u0
                · subst y; rw [hc_not_pair x c0 hxu hxa, hcu0_0] at hxy
                  have hmem : yu0 ∈ Sc0 := by
                    rw [← hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
                  exact False.elim (hyu0_not_Sc0 hmem)
                · rw [hc_not_pair x c0 hxu hxa, hc_not_pair y c0 hyu hya] at hxy
                  exact st.genPos c0 hxy
        · subst c
          by_cases hxu : x = u0 <;> by_cases hyu : y = u0
          · exact hxu.trans hyu.symm
          · subst x
            rw [hcu0_1, hc_c1_ne y hyu] at hxy
            have hmem : yu1 ∈ Sc1 := by
              rw [hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
            exact False.elim (hyu1.2.2.1 hmem)
          · subst y
            rw [hc_c1_ne x hxu, hcu0_1] at hxy
            have hmem : yu1 ∈ Sc1 := by
              rw [← hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
            exact False.elim (hyu1.2.2.1 hmem)
          · rw [hc_c1_ne x hxu, hc_c1_ne y hyu] at hxy
            exact st.genPos c1 hxy
        · subst c
          rw [hc_c2 x, hc_c2 y] at hxy
          exact st.genPos c2 hxy
      unmoved := by
        intro x hx c
        have hx_old : ¬ isPlaced5b G π t x := fun h => hx ((hiff_pl x).mpr (Or.inl h))
        have hxu : x ≠ u0 := fun h => hx ((hiff_pl x).mpr (Or.inr (Or.inl h)))
        have hxa : x ≠ a1 := fun h => hx ((hiff_pl x).mpr (Or.inr (Or.inr h)))
        rw [hc_not_pair x c hxu hxa]; exact st.unmoved x hx_old c
      unmoved_free_other := by
        intro u hu c hc
        have hne := hready_ne u (Or.inr hu)
        rw [hc_not_pair u c hne.1 hne.2]; exact st.unmoved_free_other u hu c hc
      bounds := by
        intro u hu c
        rcases (hiff_pl u).mp hu with hold | hu_eq | hu_eq
        · have h1 : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
          have h2 : u ≠ a1 := fun h => ha1_not_old (h ▸ hold)
          rw [hc_not_pair u c h1 h2]; exact st.bounds u hold c
        · subst u
          rcases fin3_eq_one_of_three c0 c with hc_eq | hc_eq | hc_eq
          · subst c; rw [hcu0_0]
            have hpi_lt : ((π u0).val : ℝ) < ((π w2).val : ℝ) := Nat.cast_lt.mpr hw2_fwd.2
            have hge_w2 := hready_ge_pi w2 (hC2_ready w2 hw2_C2) c0
            have hk2R : (k2 : ℝ) ≤ (mF G π u0 : ℝ) := Nat.cast_le.mpr hk2_le_mF
            exact ⟨by linarith [hyu0.1], by linarith [hyu0.2.1]⟩
          · subst c; rw [hcu0_1]
            have hpi_lt : ((π u0).val : ℝ) < ((π a1).val : ℝ) := Nat.cast_lt.mpr ha1_props.2
            have ha1R : ((π a1).val : ℝ) < (mF G π u0 : ℝ) := Nat.cast_lt.mpr ha1_lt_mFu0
            exact ⟨by linarith [hyu1.1], by linarith [hyu1.2.1]⟩
          · subst c
            rw [hc_c2 u0,
                st.unmoved u0 hu0_not_old c2]
            have hltR : ((π u0).val : ℝ) < (mF G π u0 : ℝ) :=
              Nat.cast_lt.mpr (mF_spec hdeg hmin hu0_F).2.2
            exact ⟨le_rfl, by linarith⟩
        · subst u
          rcases fin3_eq_one_of_three c0 c with hc_eq | hc_eq | hc_eq
          · subst c; rw [hca1_0]
            have hpi_lt : ((π a1).val : ℝ) < ((π w1).val : ℝ) := Nat.cast_lt.mpr hw1_fwd.2
            have hge_w1 := hready_ge_pi w1 (hC1_ready w1 hw1_C1) c0
            have hk1R : (k1 : ℝ) ≤ (mF G π a1 : ℝ) := Nat.cast_le.mpr hk1_le_mF
            exact ⟨by linarith [hya1.1], by linarith [hya1.2.1]⟩
          · subst c
            rw [hc_c1_ne a1 hu0_ne_a1.symm,
                st.unmoved a1 ha1_not_old c1]
            have hltR : ((π a1).val : ℝ) < (mF G π a1 : ℝ) :=
              Nat.cast_lt.mpr (mF_spec hdeg hmin ha1_F).2.2
            exact ⟨le_rfl, by linarith⟩
          · subst c
            rw [hc_c2 a1,
                st.unmoved a1 ha1_not_old c2]
            have hltR : ((π a1).val : ℝ) < (mF G π a1 : ℝ) :=
              Nat.cast_lt.mpr (mF_spec hdeg hmin ha1_F).2.2
            exact ⟨le_rfl, by linarith⟩
      slot := by
        intro u hu c
        rcases (hiff_pl u).mp hu with hold | hu_eq | hu_eq
        · have h1 : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
          have h2 : u ≠ a1 := fun h => ha1_not_old (h ▸ hold)
          rw [hc_not_pair u c h1 h2]; exact st.slot u hold c
        · subst u
          rcases fin3_eq_one_of_three c0 c with hc_eq | hc_eq | hc_eq
          · subst c; right; rw [hcu0_0]; exact ⟨k2, lt_of_le_of_lt hk2_le hyu0.1, hyu0.2.1⟩
          · subst c; right; rw [hcu0_1]; exact ⟨(π a1).val, hyu1.1, hyu1.2.1⟩
          · subst c; left
            rw [hc_c2 u0]
            exact st.unmoved u0 hu0_not_old c2
        · subst u
          rcases fin3_eq_one_of_three c0 c with hc_eq | hc_eq | hc_eq
          · subst c; right; rw [hca1_0]; exact ⟨k1, lt_of_le_of_lt hk1_le hya1.1, hya1.2.1⟩
          · subst c; left
            rw [hc_c1_ne a1 hu0_ne_a1.symm]
            exact st.unmoved a1 ha1_not_old c1
          · subst c; left
            rw [hc_c2 a1]
            exact st.unmoved a1 ha1_not_old c2
      zeroFlip := by
        intro u v hu hadj hlt hvnB hnp c
        rcases (hiff_pl u).mp hu with hold | hu_eq | hu_eq
        · have hu1 : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
          have hu2 : u ≠ a1 := fun h => ha1_not_old (h ▸ hold)
          have hv1 : v ≠ u0 := fun h => hno_in_u0 u ⟨h ▸ hadj, h ▸ hlt⟩
          have hv2 : v ≠ a1 := fun h => hno_in_a1 u hu1 ⟨h ▸ hadj, h ▸ hlt⟩
          rw [hc_not_pair u c hu1 hu2, hc_not_pair v c hv1 hv2]
          exact st.zeroFlip u v hold hadj hlt hvnB (fun hp => hnp (Or.inl hp)) c
        · subst u
          have hv_nea1 : v ≠ a1 := fun h => hnp (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
          have hv_new2 : v ≠ w2 := fun h => hnp (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))
          have hv_C2 : v ∈ C2 := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr
              ⟨hv_nea1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩⟩, hvnB⟩
          have hv_r := hC2_ready v hv_C2
          have hv_ne := hready_ne v hv_r
          rw [hc_not_pair v c hv_ne.1 hv_ne.2]
          rcases fin3_eq_one_of_three c0 c with hc_eq | hc_eq | hc_eq
          · subst c; rw [hcu0_0]
            have hle := hw2_min c0 v hv_C2
            have hne : st.coord w2 c0 ≠ st.coord v c0 := fun h => hv_new2 (st.genPos c0 h).symm
            exact hyu0.2.2.2 (st.coord v c0)
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
              (lt_of_le_of_ne hle hne)
          · subst c; rw [hcu0_1]
            have hpi_lt : (π a1).val < (π v).val :=
              lt_of_le_of_ne (ha1_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩))
                (fun h => hv_nea1 (hmin.1 (Fin.ext h)).symm)
            have h1 : ((π a1).val + 1 : ℕ) ≤ (π v).val := by omega
            have h1R : (((π a1).val + 1 : ℕ) : ℝ) ≤ ((π v).val : ℝ) := Nat.cast_le.mpr h1
            push_cast at h1R
            have hv_ge := hready_ge_pi v hv_r c1
            linarith [hyu1.2.1]
          · subst c
            rw [hc_c2 u0,
                st.unmoved u0 hu0_not_old c2]
            have hltR : ((π u0).val : ℝ) < ((π v).val : ℝ) := Nat.cast_lt.mpr hlt
            linarith [hready_ge_pi v hv_r c2]
        · subst u
          have hv_new1 : v ≠ w1 := fun h => hnp (Or.inr (Or.inl ⟨rfl, h⟩))
          have hv_C1 : v ∈ C1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩, hvnB⟩
          have hv_r := hC1_ready v hv_C1
          have hv_ne := hready_ne v hv_r
          rw [hc_not_pair v c hv_ne.1 hv_ne.2]
          rcases fin3_eq_one_of_three c0 c with hc_eq | hc_eq | hc_eq
          · subst c; rw [hca1_0]
            have hle := hw1_min c0 v hv_C1
            have hne : st.coord w1 c0 ≠ st.coord v c0 := fun h => hv_new1 (st.genPos c0 h).symm
            exact hya1.2.2.2 (st.coord v c0) (Finset.mem_image_of_mem _ (Finset.mem_univ v))
              (lt_of_le_of_ne hle hne)
          · subst c
            rw [hc_c1_ne a1 hu0_ne_a1.symm,
                st.unmoved a1 ha1_not_old c1]
            have hltR : ((π a1).val : ℝ) < ((π v).val : ℝ) := Nat.cast_lt.mpr hlt
            linarith [hready_ge_pi v hv_r c1]
          · subst c
            rw [hc_c2 a1,
                st.unmoved a1 ha1_not_old c2]
            have hltR : ((π a1).val : ℝ) < ((π v).val : ℝ) := Nat.cast_lt.mpr hlt
            linarith [hready_ge_pi v hv_r c2]
      pulled_basic := by
        intro u v hp
        rcases hp with hold | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · have hb := st.pulled_basic u v hold
          exact ⟨(hiff_pl u).mpr (Or.inl hb.1), hb.2⟩
        · subst u; subst v
          exact ⟨(hiff_pl a1).mpr (Or.inr (Or.inr rfl)), hw1_fwd.1, hw1_fwd.2, hw1_notB⟩
        · subst u; subst v
          exact ⟨(hiff_pl u0).mpr (Or.inr (Or.inl rfl)), ha1_props.1, ha1_props.2,
            isF_not_isB hdeg hmin.1 ha1_F⟩
        · subst u; subst v
          exact ⟨(hiff_pl u0).mpr (Or.inr (Or.inl rfl)), hw2_fwd.1, hw2_fwd.2, hw2_notB⟩
      pulled_card := by
        intro u hu
        rcases (hiff_pl u).mp hu with hold | hu_eq | hu_eq
        · have hu1 : u ≠ u0 := fun h => hu0_not_old (h ▸ hold)
          have hu2 : u ≠ a1 := fun h => ha1_not_old (h ▸ hold)
          convert st.pulled_card u hold using 1
          congr 1; ext v; simp [pulled', hu1, hu2]
        · subst u
          have heq : (Finset.univ.filter (fun v => pulled' u0 v)) = {a1, w2} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (ho | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
              · exact False.elim (hu0_not_old (st.pulled_basic u0 v ho).1)
              · exact absurd h1 hu0_ne_a1
              · exact Or.inl h2
              · exact Or.inr h2
            · rintro (rfl | rfl)
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          have hcard : (Finset.univ.filter (fun v => pulled' u0 v)).card = 2 := by
            rw [heq, Finset.card_pair hw2_ne_a1.symm]
          rw [show (fwdSet G π u0).card - 3 = 2 by simp only [isF5] at hu0_5; omega]
          convert hcard
        · subst u
          have heq : (Finset.univ.filter (fun v => pulled' a1 v)) = {w1} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro (ho | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact False.elim (ha1_not_old (st.pulled_basic a1 v ho).1)
              · exact h2
              · exact absurd h1.symm hu0_ne_a1
              · exact absurd h1.symm hu0_ne_a1
            · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
          have hcard : (Finset.univ.filter (fun v => pulled' a1 v)).card = 1 := by
            rw [heq, Finset.card_singleton]
          rw [ha1_deg.1]
          convert hcard
      pulled_tail_neg := by
        intro u v hp
        rcases hp with hold | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · have hb := st.pulled_basic u v hold
          have hu1 : u ≠ u0 := fun h => hu0_not_old (h ▸ hb.1)
          have hu2 : u ≠ a1 := fun h => ha1_not_old (h ▸ hb.1)
          have hv1 : v ≠ u0 := fun h => hno_in_u0 u ⟨h ▸ hb.2.1, h ▸ hb.2.2.1⟩
          have hv2 : v ≠ a1 := fun h => hno_in_a1 u hu1 ⟨h ▸ hb.2.1, h ▸ hb.2.2.1⟩
          rw [ht_old u v hu1 hu2, hc_not_pair v _ hv1 hv2, hc_not_pair u _ hu1 hu2]
          exact st.pulled_tail_neg u v hold
        · subst u; subst v
          rw [hta1, hca1_0, hc_not_pair w1 c0 hw1_ne.1 hw1_ne.2]; exact hya1.1
        · subst u; subst v
          rw [htu0_a1, hcu0_1,
            hc_c1_ne a1 hu0_ne_a1.symm,
            st.unmoved a1 ha1_not_old c1]
          exact hyu1.1
        · subst u; subst v
          rw [htu0_w2, hcu0_0, hc_not_pair w2 c0 hw2_ne.1 hw2_ne.2]; exact hyu0.1
      pulled_tail_inj := by
        intro u v1 v2 hp1 hp2 hne
        rcases hp1 with ho1 | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
          rcases hp2 with ho2 | ⟨h2, h2v⟩ | ⟨h2, h2v⟩ | ⟨h2, h2v⟩
        · have hu1 : u ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_basic u v1 ho1).1)
          have hu2 : u ≠ a1 := fun h => ha1_not_old (h ▸ (st.pulled_basic u v1 ho1).1)
          rw [ht_old u v1 hu1 hu2, ht_old u v2 hu1 hu2]
          exact st.pulled_tail_inj u v1 v2 ho1 ho2 hne
        · exact False.elim (ha1_not_old (h2 ▸ (st.pulled_basic u v1 ho1).1))
        · exact False.elim (hu0_not_old (h2 ▸ (st.pulled_basic u v1 ho1).1))
        · exact False.elim (hu0_not_old (h2 ▸ (st.pulled_basic u v1 ho1).1))
        · exact False.elim (ha1_not_old (h1 ▸ (st.pulled_basic u v2 ho2).1))
        · exact absurd h2v.symm hne
        · exact absurd (h1.symm.trans h2) hu0_ne_a1.symm
        · exact absurd (h1.symm.trans h2) hu0_ne_a1.symm
        · exact False.elim (hu0_not_old (h1 ▸ (st.pulled_basic u v2 ho2).1))
        · exact absurd (h1.symm.trans h2) hu0_ne_a1
        · exact absurd h2v.symm hne
        · subst u; subst h2v; rw [htu0_a1, htu0_w2]; exact hc01.symm
        · exact False.elim (hu0_not_old (h1 ▸ (st.pulled_basic u v2 ho2).1))
        · exact absurd (h1.symm.trans h2) hu0_ne_a1
        · subst u; subst h2v; rw [htu0_w2, htu0_a1]; exact hc01
        · exact absurd h2v.symm hne
      pulled_free_tail := by
        intro u v hfree hp
        have hne := hready_ne u (Or.inr hfree)
        rcases hp with ho | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [ht_old u v hne.1 hne.2]; exact st.pulled_free_tail u v hfree ho
        · exact absurd h1 hne.2
        · exact absurd h1 hne.1
        · exact absurd h1 hne.1
      pulled_head_F := by
        intro u v hp hvF
        rcases hp with hold | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · have hb := st.pulled_basic u v hold
          have hu1 : u ≠ u0 := fun h => hu0_not_old (h ▸ hb.1)
          have hu2 : u ≠ a1 := fun h => ha1_not_old (h ▸ hb.1)
          have hv1 : v ≠ u0 := fun h => hno_in_u0 u ⟨h ▸ hb.2.1, h ▸ hb.2.2.1⟩
          have hv2 : v ≠ a1 := fun h => hno_in_a1 u hu1 ⟨h ▸ hb.2.1, h ▸ hb.2.2.1⟩
          obtain ⟨ch, hch1, hch2, hch3⟩ := st.pulled_head_F u v hold hvF
          refine ⟨ch, by rw [ht_old u v hu1 hu2]; exact hch1, fun w hpw => ?_, ?_⟩
          · rcases hpw with hwo | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [ht_old v w hv1 hv2]; exact hch2 w hwo
            · exact absurd h1 hv2
            · exact absurd h1 hv1
            · exact absurd h1 hv1
          · rw [hc_not_pair u ch hu1 hu2, hc_not_pair v ch hv1 hv2]; exact hch3
        · subst u; subst v
          have hw1_free : isF4_free G π w1 := by
            rcases hC1_ready w1 hw1_C1 with hM | hf
            · simp only [isF, isM] at hvF hM; omega
            · exact hf
          obtain ⟨ch, hch1, hch2⟩ := fin3_exists_ne_two c0 (st.cFree w1)
          refine ⟨ch, by rw [hta1]; exact hch1, fun w hpw => ?_, ?_⟩
          · rcases hpw with hwo | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [ht_old w1 w hw1_ne.1 hw1_ne.2, st.pulled_free_tail w1 w hw1_free hwo]; exact hch2
            · exact absurd h1 hw1_ne.2
            · exact absurd h1 hw1_ne.1
            · exact absurd h1 hw1_ne.1
          · rw [hc_not_pair w1 ch hw1_ne.1 hw1_ne.2,
              hc_other a1 ch (fun h => hch1 h.2) (fun h => hu0_ne_a1 h.1.symm) (fun h => hch1 h.2),
              st.unmoved a1 ha1_not_old ch]
            have hltR : ((π a1).val : ℝ) < ((π w1).val : ℝ) := Nat.cast_lt.mpr hw1_fwd.2
            linarith [hready_ge_pi w1 (Or.inr hw1_free) ch]
        · subst u; subst v
          refine ⟨c2, by rw [htu0_a1]; exact hc12.symm, fun w hpw => ?_, ?_⟩
          · rcases hpw with hwo | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact False.elim (ha1_not_old (st.pulled_basic a1 w hwo).1)
            · rw [hta1]; exact hc02.symm
            · exact absurd h1.symm hu0_ne_a1
            · exact absurd h1.symm hu0_ne_a1
          · rw [hc_c2 u0,
                hc_c2 a1,
                st.unmoved u0 hu0_not_old c2, st.unmoved a1 ha1_not_old c2]
            exact Nat.cast_lt.mpr ha1_props.2
        · subst u; subst v
          have hw2_free : isF4_free G π w2 := by
            rcases hC2_ready w2 hw2_C2 with hM | hf
            · simp only [isF, isM] at hvF hM; omega
            · exact hf
          obtain ⟨ch, hch1, hch2⟩ := fin3_exists_ne_two c0 (st.cFree w2)
          refine ⟨ch, by rw [htu0_w2]; exact hch1, fun w hpw => ?_, ?_⟩
          · rcases hpw with hwo | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [ht_old w2 w hw2_ne.1 hw2_ne.2, st.pulled_free_tail w2 w hw2_free hwo]; exact hch2
            · exact absurd h1 hw2_ne.2
            · exact absurd h1 hw2_ne.1
            · exact absurd h1 hw2_ne.1
          · rw [hc_not_pair w2 ch hw2_ne.1 hw2_ne.2]
            rcases fin3_eq_one_of_three c0 ch with hch_eq | hch_eq | hch_eq
            · exact absurd hch_eq hch1
            · subst ch; rw [hcu0_1]
              have hpi_lt : (π a1).val < (π w2).val :=
                lt_of_le_of_ne (ha1_min w2 hw2_er.2) (fun h => hw2_ne_a1 (hmin.1 (Fin.ext h)).symm)
              have h1 : ((π a1).val + 1 : ℕ) ≤ (π w2).val := by omega
              have h1R : (((π a1).val + 1 : ℕ) : ℝ) ≤ ((π w2).val : ℝ) := Nat.cast_le.mpr h1
              push_cast at h1R
              linarith [hyu1.2.1, hready_ge_pi w2 (Or.inr hw2_free) c1]
            · subst ch
              rw [hc_c2 u0,
                  st.unmoved u0 hu0_not_old c2]
              have hltR : ((π u0).val : ℝ) < ((π w2).val : ℝ) := Nat.cast_lt.mpr hw2_fwd.2
              linarith [hready_ge_pi w2 (Or.inr hw2_free) c2]
      pulled_head_M := by
        intro u v hp hvM c hc
        rcases hp with hold | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · have hb := st.pulled_basic u v hold
          have hu1 : u ≠ u0 := fun h => hu0_not_old (h ▸ hb.1)
          have hu2 : u ≠ a1 := fun h => ha1_not_old (h ▸ hb.1)
          have hv_ne := hready_ne v (Or.inl hvM)
          rw [ht_old u v hu1 hu2] at hc
          rw [hc_not_pair u c hu1 hu2, hc_not_pair v c hv_ne.1 hv_ne.2]
          exact st.pulled_head_M u v hold hvM c hc
        · subst u; subst v
          rw [hta1] at hc
          rw [hc_not_pair w1 c hw1_ne.1 hw1_ne.2,
              hc_other a1 c (fun h => hc h.2) (fun h => hu0_ne_a1 h.1.symm) (fun h => hc h.2),
              st.unmoved a1 ha1_not_old c, hM_unm w1 hvM c]
          exact Nat.cast_lt.mpr hw1_fwd.2
        · subst u; subst v
          simp only [isF, isM] at ha1_F hvM; omega
        · subst u; subst v
          rw [htu0_w2] at hc
          rw [hc_not_pair w2 c hw2_ne.1 hw2_ne.2, hM_unm w2 hvM c]
          rcases fin3_eq_one_of_three c0 c with hc_eq | hc_eq | hc_eq
          · exact absurd hc_eq hc
          · subst c; rw [hcu0_1]
            have hpi_lt : (π a1).val < (π w2).val :=
              lt_of_le_of_ne (ha1_min w2 hw2_er.2) (fun h => hw2_ne_a1 (hmin.1 (Fin.ext h)).symm)
            have h1 : ((π a1).val + 1 : ℕ) ≤ (π w2).val := by omega
            have h1R : (((π a1).val + 1 : ℕ) : ℝ) ≤ ((π w2).val : ℝ) := Nat.cast_le.mpr h1
            push_cast at h1R
            linarith [hyu1.2.1]
          · subst c
            rw [hc_c2 u0,
                st.unmoved u0 hu0_not_old c2]
            exact Nat.cast_lt.mpr hw2_fwd.2
      pulled_M_distinct_or_3b := by
        intro u1 u2 m hp1 hp2 hne hmM
        have hm_nea1 : m ≠ a1 := (hready_ne m (Or.inl hmM)).2
        rcases hp1 with ho1 | ⟨hu1, hm1⟩ | ⟨_, hm1⟩ | ⟨hu1, hm1⟩ <;>
          rcases hp2 with ho2 | ⟨hu2, hm2⟩ | ⟨_, hm2⟩ | ⟨hu2, hm2⟩
        · have h11 : u1 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_basic u1 m ho1).1)
          have h12 : u1 ≠ a1 := fun h => ha1_not_old (h ▸ (st.pulled_basic u1 m ho1).1)
          have h21 : u2 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_basic u2 m ho2).1)
          have h22 : u2 ≠ a1 := fun h => ha1_not_old (h ▸ (st.pulled_basic u2 m ho2).1)
          rw [ht_old u1 m h11 h12, ht_old u2 m h21 h22]
          exact st.pulled_M_distinct_or_3b u1 u2 m ho1 ho2 hne hmM
        · subst u2; subst m
          have h11 : u1 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_basic u1 w1 ho1).1)
          have h12 : u1 ≠ a1 := fun h => ha1_not_old (h ▸ (st.pulled_basic u1 w1 ho1).1)
          rw [ht_old u1 w1 h11 h12, hta1]; exact Or.inl (hc0_1 hmM u1 ho1)
        · exact absurd hm2 hm_nea1
        · subst u2; subst m
          have h11 : u1 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_basic u1 w2 ho1).1)
          have h12 : u1 ≠ a1 := fun h => ha1_not_old (h ▸ (st.pulled_basic u1 w2 ho1).1)
          rw [ht_old u1 w2 h11 h12, htu0_w2]; exact Or.inl (hc0_2 hmM u1 ho1)
        · subst u1; subst m
          have h21 : u2 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_basic u2 w1 ho2).1)
          have h22 : u2 ≠ a1 := fun h => ha1_not_old (h ▸ (st.pulled_basic u2 w1 ho2).1)
          rw [hta1, ht_old u2 w1 h21 h22]; exact Or.inl (hc0_1 hmM u2 ho2).symm
        · exact absurd (hu1.trans hu2.symm) hne
        · exact absurd hm2 hm_nea1
        · subst u1; subst u2; subst m
          exact Or.inr (hc0_3b hm2 hmM)
        · exact absurd hm1 hm_nea1
        · exact absurd hm1 hm_nea1
        · exact absurd hm1 hm_nea1
        · exact absurd hm1 hm_nea1
        · subst u1; subst m
          have h21 : u2 ≠ u0 := fun h => hu0_not_old (h ▸ (st.pulled_basic u2 w2 ho2).1)
          have h22 : u2 ≠ a1 := fun h => ha1_not_old (h ▸ (st.pulled_basic u2 w2 ho2).1)
          rw [htu0_w2, ht_old u2 w2 h21 h22]; exact Or.inl (hc0_2 hmM u2 ho2).symm
        · subst u1; subst u2; subst m
          have hM1 : isM G π w1 := by rw [hm2.symm]; exact hmM
          have hcard := hc0_3b hm2.symm hM1
          rw [← hm2.symm]; exact Or.inr hcard
        · exact absurd hm2 hm_nea1
        · exact absurd (hu1.trans hu2.symm) hne
      pulled_a1 := by
        intro u v hu5 hlt hv hminv
        by_cases hlt' : (π u).val < t
        · exact Or.inl (st.pulled_a1 u v hu5 hlt' hv hminv)
        · have hueq : u = u0 := hmin.1 (Fin.ext (by omega))
          subst u
          have hveq : v = a1 := hmin.1 (le_antisymm (hminv a1 ha1_fwd) (ha1_min v hv))
          exact Or.inr (Or.inr (Or.inl ⟨rfl, hveq⟩))
    }⟩
  · -- u0 is NOT F5: exact same state!
    have hsame : ∀ x, isPlaced5b G π (t + 1) x ↔ isPlaced5b G π t x := by
      intro x; constructor
      · rintro (hf | ⟨h5, hlt⟩ | ⟨u', hu'5, hlt', hxf, hxm⟩)
        · exact Or.inl hf
        · by_cases hlt' : (π x).val < t
          · exact Or.inr (Or.inl ⟨h5, hlt'⟩)
          · have : x = u0 := hmin.1 (Fin.ext (by omega)); exact absurd (this ▸ h5) hu0_5
        · by_cases hlt' : (π u').val < t
          · exact Or.inr (Or.inr ⟨u', hu'5, hlt', hxf, hxm⟩)
          · have : u' = u0 := hmin.1 (Fin.ext (by omega)); exact absurd (this ▸ hu'5) hu0_5
      · rintro (hf | ⟨h5, hlt⟩ | ⟨u', hu'5, hlt', hxf, hxm⟩)
        · exact Or.inl hf
        · exact Or.inr (Or.inl ⟨h5, by omega⟩)
        · exact Or.inr (Or.inr ⟨u', hu'5, by omega, hxf, hxm⟩)
    exact ⟨{
      coord := st.coord
      pulled := st.pulled
      tailAx := st.tailAx
      cFree := st.cFree
      genPos := st.genPos
      unmoved := fun x hx => st.unmoved x (fun h => hx ((hsame x).mpr h))
      unmoved_free_other := st.unmoved_free_other
      bounds := fun u hu => st.bounds u ((hsame u).mp hu)
      slot := fun u hu => st.slot u ((hsame u).mp hu)
      zeroFlip := fun u v hu => st.zeroFlip u v ((hsame u).mp hu)
      pulled_basic := fun u v hp =>
        let hb := st.pulled_basic u v hp; ⟨(hsame u).mpr hb.1, hb.2⟩
      pulled_card := fun u hu => st.pulled_card u ((hsame u).mp hu)
      pulled_tail_neg := st.pulled_tail_neg
      pulled_tail_inj := st.pulled_tail_inj
      pulled_free_tail := st.pulled_free_tail
      pulled_head_F := st.pulled_head_F
      pulled_head_M := st.pulled_head_M
      pulled_M_distinct_or_3b := st.pulled_M_distinct_or_3b
      pulled_a1 := fun u v hu5 hlt hv hminv => by
        by_cases hlt' : (π u).val < t
        · exact st.pulled_a1 u v hu5 hlt' hv hminv
        · have hueq : u = u0 := hmin.1 (Fin.ext (by omega))
          exact absurd (hueq ▸ hu5) hu0_5
    }⟩

/-- Complete F-side placement output exported for symmetric merge (on `π` and `revOrder π`). -/
private structure FPlacement {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → Fin n) where
  coord : Fin n → Pt
  pulled : Fin n → Fin n → Prop
  tailAx : Fin n → Fin n → Fin 3
  cFree : Fin n → Fin 3
  genPos : InGenPos coord
  unmoved_notF : ∀ v, ¬ isF G π v → ∀ c, coord v c = ((π v).val : ℝ)
  bounds_F : ∀ u, isF G π u → ∀ c,
    ((π u).val : ℝ) ≤ coord u c ∧ coord u c < (mF G π u : ℝ) + 1 / 4
  slot_F : ∀ u, isF G π u → ∀ c,
    coord u c = ((π u).val : ℝ) ∨
    ∃ k : ℕ, (k : ℝ) < coord u c ∧ coord u c < (k : ℝ) + 1 / 4
  zeroFlip_FM : ∀ u v, G.Adj u v → π u < π v → isF G π u → ¬ isB G π v → ¬ pulled u v →
    ∀ c, coord u c < coord v c
  pulled_basic : ∀ u v, pulled u v → G.Adj u v ∧ π u < π v ∧ isF G π u ∧ ¬ isB G π v
  pulled_out_card : ∀ u, isF G π u →
    (Finset.univ.filter (fun v => pulled u v)).card = (fwdSet G π u).card - 3
  pulled_tail_neg : ∀ u v, pulled u v → coord v (tailAx u v) < coord u (tailAx u v)
  pulled_tail_inj : ∀ u v1 v2, pulled u v1 → pulled u v2 → v1 ≠ v2 → tailAx u v1 ≠ tailAx u v2
  pulled_head_F : ∀ u v, pulled u v → isF G π v →
    ∃ ch : Fin 3, ch ≠ tailAx u v ∧ (∀ w, pulled v w → ch ≠ tailAx v w) ∧ coord u ch < coord v ch
  pulled_head_M : ∀ u v, pulled u v → isM G π v →
    ∀ c, c ≠ tailAx u v → coord u c < coord v c
  pulled_M_distinct_or_3b : ∀ u1 u2 m, pulled u1 m → pulled u2 m → u1 ≠ u2 → isM G π m →
    tailAx u1 m ≠ tailAx u2 m ∨ (bwdSet G π m).card = 2
  unpulled_bwd_F : ∀ u v, G.Adj u v → π u < π v → ¬ pulled u v → isF G π v →
    ∀ w, pulled v w → tailAx v w = cFree v

private lemma placeF_exists {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π) :
    Nonempty (FPlacement G π) := by
  obtain ⟨st5a⟩ := stage5a_exists hdeg hmin n le_rfl
  have hiff0 : ∀ x, isPlaced5b G π 0 x ↔ (isF4_free G π x ∧ n - n ≤ (π x).val) := by
    intro x; simp only [isPlaced5b, Nat.not_lt_zero, and_false, false_and, exists_false, or_false,
      Nat.sub_self, Nat.zero_le, and_true]
  let st0 : Stage5bState G π 0 := {
    coord := st5a.coord
    pulled := st5a.pulled
    tailAx := st5a.tailAx
    cFree := st5a.cFree
    genPos := st5a.genPos
    unmoved := fun x hx => st5a.unmoved x (fun h => hx ((hiff0 x).mpr h))
    unmoved_free_other := fun u hu => st5a.unmoved_other u ⟨hu, by omega⟩
    bounds := fun u hu => st5a.bounds u ((hiff0 u).mp hu)
    slot := fun u hu c => by
      have hpl := (hiff0 u).mp hu
      by_cases hc : c = st5a.cFree u
      · right; exact hc ▸ st5a.slot u hpl
      · left; exact st5a.unmoved_other u hpl c hc
    zeroFlip := fun u v hu => st5a.zeroFlip u v ((hiff0 u).mp hu)
    pulled_basic := fun u v hp =>
      let s := st5a.pulled_spec u v hp
      ⟨(hiff0 u).mpr s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩
    pulled_card := fun u hu => by
      have hpl := (hiff0 u).mp hu
      have h4 := hpl.1.1; simp only [isF4] at h4
      rw [st5a.pulled_card u hpl, h4]
    pulled_tail_neg := fun u v hp => by
      have s := st5a.pulled_spec u v hp; rw [s.2.2.2.2.1]; exact s.2.2.2.2.2
    pulled_tail_inj := fun u v1 v2 hp1 hp2 hne => by
      have hpl := (st5a.pulled_spec u v1 hp1).1
      have h1 := st5a.pulled_card u hpl
      have hm1 : v1 ∈ Finset.univ.filter (fun v => st5a.pulled u v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
      have hm2 : v2 ∈ Finset.univ.filter (fun v => st5a.pulled u v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩
      exact absurd (Finset.card_le_one.mp h1.le v1 hm1 v2 hm2) hne
    pulled_free_tail := fun u v _ hp => (st5a.pulled_spec u v hp).2.2.2.2.1
    pulled_head_F := fun u v hp hvF => by
      have s := st5a.pulled_spec u v hp
      have hnf : ¬ isForbEdgeF G π u u v := by
        rintro ⟨_, h5, _⟩; have := s.1.1.1; simp only [isF4] at this; omega
      have hv_free := fwd_F_is_F4_free hdeg hmin s.2.1 s.2.2.1 hvF hnf
      obtain ⟨ch, hch1, hch2⟩ := fin3_exists_ne_two (st5a.cFree u) (st5a.cFree v)
      refine ⟨ch, by rw [s.2.2.2.2.1]; exact hch1, fun w hpw => by
        rw [(st5a.pulled_spec v w hpw).2.2.2.2.1]; exact hch2, ?_⟩
      rw [st5a.unmoved_other u s.1 ch hch1]
      have hltR : ((π u).val : ℝ) < ((π v).val : ℝ) := Nat.cast_lt.mpr s.2.2.1
      linarith [(st5a.bounds v ⟨hv_free, by omega⟩ ch).1]
    pulled_head_M := fun u v hp hvM c hc => by
      have s := st5a.pulled_spec u v hp
      rw [s.2.2.2.2.1] at hc
      rw [st5a.unmoved_other u s.1 c hc,
        st5a.unmoved v (fun h => by have := h.1.1; simp only [isF4, isM] at this hvM; omega) c]
      exact Nat.cast_lt.mpr s.2.2.1
    pulled_M_distinct_or_3b := fun u1 u2 m hp1 hp2 hne hmM =>
      Or.inl (st5a.pulled_M_inj u1 u2 m hp1 hp2 hne hmM)
    pulled_a1 := fun _ _ _ hlt => by omega
  }
  have hstep_all : ∀ t ≤ n, Nonempty (Stage5bState G π t) := by
    intro t ht
    induction t with
    | zero => exact ⟨st0⟩
    | succ t ih =>
      obtain ⟨st⟩ := ih (by omega)
      exact stage5b_step hdeg hmin (by omega) st
  obtain ⟨st⟩ := hstep_all n le_rfl
  have hiff_n : ∀ x, isPlaced5b G π n x ↔ isF G π x := by
    intro x; constructor
    · exact isPlaced5b_isF hdeg hmin
    · intro hxF
      rcases (isF_iff_F4_or_F5 hdeg hmin.1).mp hxF with h4 | h5
      · by_cases hp : isF4_paired G π x
        · obtain ⟨u, hu5, hxf, hxm⟩ := hp
          exact Or.inr (Or.inr ⟨u, hu5, (π u).isLt, hxf, hxm⟩)
        · exact Or.inl ⟨h4, hp⟩
      · exact Or.inr (Or.inl ⟨h5, (π x).isLt⟩)
  exact ⟨{
    coord := st.coord
    pulled := st.pulled
    tailAx := st.tailAx
    cFree := st.cFree
    genPos := st.genPos
    unmoved_notF := fun v hv => st.unmoved v (fun h => hv ((hiff_n v).mp h))
    bounds_F := fun u hu => st.bounds u ((hiff_n u).mpr hu)
    slot_F := fun u hu => st.slot u ((hiff_n u).mpr hu)
    zeroFlip_FM := fun u v hadj hlt huF => st.zeroFlip u v ((hiff_n u).mpr huF) hadj hlt
    pulled_basic := fun u v hp =>
      let hb := st.pulled_basic u v hp; ⟨hb.2.1, hb.2.2.1, (hiff_n u).mp hb.1, hb.2.2.2⟩
    pulled_out_card := fun u hu => st.pulled_card u ((hiff_n u).mpr hu)
    pulled_tail_neg := st.pulled_tail_neg
    pulled_tail_inj := st.pulled_tail_inj
    pulled_head_F := st.pulled_head_F
    pulled_head_M := st.pulled_head_M
    pulled_M_distinct_or_3b := st.pulled_M_distinct_or_3b
    unpulled_bwd_F := fun u v hadj hlt hnp hvF w hpw => by
      have hv_free : isF4_free G π v := by
        have hnf : ¬ isForbEdgeF G π u u v := by
          rintro ⟨_, hu5, hminv⟩
          have hv_fwd : v ∈ fwdSet G π u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩
          exact hnp (st.pulled_a1 u v hu5 (π u).isLt hv_fwd hminv)
        exact fwd_F_is_F4_free hdeg hmin hadj hlt hvF hnf
      exact st.pulled_free_tail v w hv_free hpw
  }⟩

/-- Helper: given an `FPlacement` and main incoming edge colors `colIn` satisfying the deg-2
    required-color and deg-1 forbidden-color conditions, construct head axes for all pulled
    edges that are deranged, geometrically negative at their head, and mutually disjoint from
    each other, outgoing pulled edges, and incoming main edges. -/
private lemma exists_pulled_headAx {n : ℕ} {G : SimpleGraph (Fin n)} {π : Fin n → Fin n}
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) (hmin : IsMinLex G π)
    (pF : FPlacement G π) (isMain : Fin n → Fin n → Prop)
    (hmain_sub : ∀ u v, isMain u v → G.Adj u v ∧ π u < π v ∧ ¬ pF.pulled u v)
    (colIn : Fin n → Fin n → Fin 3)
    (hreq_in : ∀ v, (Finset.univ.filter (fun u => isMain u v)).card = 2 →
      ∀ u0, (Finset.univ.filter (fun u => pF.pulled u v)) = {u0} →
      ∃ m0, isMain m0 v ∧ colIn v m0 = pF.tailAx u0 v)
    (hforb_in : ∀ v, (Finset.univ.filter (fun u => isMain u v)).card = 1 →
      ∀ m0, isMain m0 v → colIn v m0 ≠ pF.cFree v) :
    ∃ headAx : Fin n → Fin n → Fin 3,
      (∀ u v, pF.pulled u v → headAx u v ≠ pF.tailAx u v) ∧
      (∀ u v, pF.pulled u v → pF.coord u (headAx u v) < pF.coord v (headAx u v)) ∧
      (∀ u1 u2 v, pF.pulled u1 v → pF.pulled u2 v → u1 ≠ u2 → headAx u1 v ≠ headAx u2 v) ∧
      (∀ u v w, pF.pulled u v → pF.pulled v w → headAx u v ≠ pF.tailAx v w) ∧
      (∀ u v u', pF.pulled u v → isMain u' v → headAx u v ≠ colIn v u') ∧
      (∀ v w u', pF.pulled v w → isMain u' v → pF.tailAx v w ≠ colIn v u') := by
  have hex_v : ∀ v : Fin n, ∃ f : Fin n → Fin 3,
      (∀ u, pF.pulled u v → f u ≠ pF.tailAx u v) ∧
      (∀ u, pF.pulled u v → pF.coord u (f u) < pF.coord v (f u)) ∧
      (∀ u1 u2, pF.pulled u1 v → pF.pulled u2 v → u1 ≠ u2 → f u1 ≠ f u2) ∧
      (∀ u w, pF.pulled u v → pF.pulled v w → f u ≠ pF.tailAx v w) ∧
      (∀ u u', pF.pulled u v → isMain u' v → f u ≠ colIn v u') := by
    intro v
    by_cases hvB : isB G π v
    · refine ⟨fun _ => 0, fun u h => False.elim ((pF.pulled_basic u v h).2.2.2 hvB),
        fun u h => False.elim ((pF.pulled_basic u v h).2.2.2 hvB),
        fun u1 _ h => False.elim ((pF.pulled_basic u1 v h).2.2.2 hvB),
        fun u _ h => False.elim ((pF.pulled_basic u v h).2.2.2 hvB),
        fun u _ h => False.elim ((pF.pulled_basic u v h).2.2.2 hvB)⟩
    · rcases not_isB_iff_F_or_M hvB with hvF | hvM
      · -- v ∈ F: bwdSet v has card ≤ 1!
        have hble1 : (bwdSet G π v).card ≤ 1 := by
          have := fwd_add_bwd_eq_deg G hmin.1 v; have := hdeg v; simp only [isF] at hvF; omega
        by_cases hp : ∃ u0, pF.pulled u0 v
        · obtain ⟨u0, hu0⟩ := hp
          have hb0 := pF.pulled_basic u0 v hu0
          have hu0_bwd : u0 ∈ bwdSet G π v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0.1.symm, hb0.2.1⟩
          have hu_uniq : ∀ u, G.Adj u v → π u < π v → u = u0 := by
            intro u hadj hlt
            have hum : u ∈ bwdSet G π v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hlt⟩
            exact Finset.card_le_one.mp hble1 u hum u0 hu0_bwd
          obtain ⟨ch, hch1, hch2, hch3⟩ := pF.pulled_head_F u0 v hu0 hvF
          refine ⟨fun _ => ch, ?_, ?_, ?_, ?_, ?_⟩
          · intro u hu
            have hb := pF.pulled_basic u v hu
            rw [hu_uniq u hb.1 hb.2.1]; exact hch1
          · intro u hu
            have hb := pF.pulled_basic u v hu
            rw [hu_uniq u hb.1 hb.2.1]; exact hch3
          · intro u1 u2 h1 h2 hne
            have hb1 := pF.pulled_basic u1 v h1; have hb2 := pF.pulled_basic u2 v h2
            exact absurd ((hu_uniq u1 hb1.1 hb1.2.1).trans (hu_uniq u2 hb2.1 hb2.2.1).symm) hne
          · intro _ w _ hpw; exact hch2 w hpw
          · intro _ u' _ hm
            have hms := hmain_sub u' v hm
            exact False.elim (hms.2.2 ((hu_uniq u' hms.1 hms.2.1).symm ▸ hu0))
        · push Not at hp
          exact ⟨fun _ => 0, fun u h => False.elim (hp u h), fun u h => False.elim (hp u h),
            fun u1 _ h => False.elim (hp u1 h), fun u _ h => False.elim (hp u h),
            fun u _ h => False.elim (hp u h)⟩
      · -- v ∈ M: zero outgoing pulled edges; Pv.card ≤ 2 and Pv.card + Mv.card ≤ bwd(v).card ≤ 3!
        have hno_out : ∀ w, ¬ pF.pulled v w := fun w h => by
          have := (pF.pulled_basic v w h).2.2.1; simp only [isF, isM] at this hvM; omega
        let Pv := Finset.univ.filter (fun u => pF.pulled u v)
        let Mv := Finset.univ.filter (fun u => isMain u v)
        have hPv_sub : Pv ⊆ (bwdSet G π v).filter (fun u => 4 ≤ (fwdSet G π u).card) := by
          intro u hu
          have hb := pF.pulled_basic u v (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hb.1.symm, hb.2.1⟩, hb.2.2.1⟩
        have hPv_le2 : Pv.card ≤ 2 :=
          (Finset.card_le_card hPv_sub).trans (lemma_P3_bwd hdeg hmin hvM.2)
        have hdisj : Disjoint Pv Mv := Finset.disjoint_left.mpr fun u hp hm =>
          (hmain_sub u v (Finset.mem_filter.mp hm).2).2.2 (Finset.mem_filter.mp hp).2
        have hunion_sub : Pv ∪ Mv ⊆ bwdSet G π v := by
          intro u hu
          rcases Finset.mem_union.mp hu with hp | hm
          · have hb := pF.pulled_basic u v (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1.symm, hb.2.1⟩
          · have hb := hmain_sub u v (Finset.mem_filter.mp hm).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1.symm, hb.2.1⟩
        have hsum_le : Pv.card + Mv.card ≤ (bwdSet G π v).card := by
          rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hunion_sub
        have hbv_le3 : (bwdSet G π v).card ≤ 3 := hvM.2
        have hPv_cases : Pv.card = 0 ∨ Pv.card = 1 ∨ Pv.card = 2 := by omega
        rcases hPv_cases with hp0 | hp1 | hp2
        · have hnone : ∀ u, ¬ pF.pulled u v := fun u h => by
            have hm : u ∈ Pv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [Finset.card_eq_zero.mp hp0] at hm; exact Finset.notMem_empty _ hm
          exact ⟨fun _ => 0, fun u h => False.elim (hnone u h), fun u h => False.elim (hnone u h),
            fun u1 _ h => False.elim (hnone u1 h), fun _ w _ hw => False.elim (hno_out w hw),
            fun u _ h => False.elim (hnone u h)⟩
        · -- Pv = {u0}, Mv.card ≤ 2
          obtain ⟨u0, hPv_eq⟩ := Finset.card_eq_one.mp hp1
          have hu_eq : ∀ u, pF.pulled u v → u = u0 := fun u h =>
            Finset.mem_singleton.mp (hPv_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hex_ch : ∃ ch : Fin 3,
              ch ≠ pF.tailAx u0 v ∧ ∀ m0, isMain m0 v → ch ≠ colIn v m0 := by
            have hMv_cases : Mv.card = 0 ∨ Mv.card = 1 ∨ Mv.card = 2 := by omega
            rcases hMv_cases with hm0 | hm1 | hm2
            · obtain ⟨ch, hch⟩ := fin3_exists_ne_one (pF.tailAx u0 v)
              refine ⟨ch, hch, fun m0 hm => ?_⟩
              have hmem : m0 ∈ Mv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
              rw [Finset.card_eq_zero.mp hm0] at hmem; exact absurd hmem (Finset.notMem_empty _)
            · obtain ⟨m1, hMv_eq⟩ := Finset.card_eq_one.mp hm1
              obtain ⟨ch, hch1, hch2⟩ := fin3_exists_ne_two (pF.tailAx u0 v) (colIn v m1)
              refine ⟨ch, hch1, fun m0 hm => ?_⟩
              have heq : m0 = m1 := Finset.mem_singleton.mp
                (hMv_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
              exact heq ▸ hch2
            · obtain ⟨m1, m2, _, hMv_eq⟩ := Finset.card_eq_two.mp hm2
              obtain ⟨m0, hm0_main, hm0_col⟩ := hreq_in v hm2 u0 hPv_eq
              obtain ⟨ch, hch1, hch2⟩ := fin3_exists_ne_two (colIn v m1) (colIn v m2)
              have hall : ∀ m', isMain m' v → ch ≠ colIn v m' := by
                intro m' hm'
                have hmem : m' ∈ ({m1, m2} : Finset (Fin n)) :=
                  hMv_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl <;> assumption
              exact ⟨ch, hm0_col ▸ hall m0 hm0_main, hall⟩
          obtain ⟨ch, hch_ne, hch_main⟩ := hex_ch
          refine ⟨fun _ => ch, ?_, ?_, ?_, fun _ w _ hw => False.elim (hno_out w hw),
            fun _ u' _ hm => hch_main u' hm⟩
          · intro u hu; rw [hu_eq u hu]; exact hch_ne
          · intro u hu; exact pF.pulled_head_M u v hu hvM ch (by rw [hu_eq u hu]; exact hch_ne)
          · intro u1 u2 h1 h2 hne
            exact absurd ((hu_eq u1 h1).trans (hu_eq u2 h2).symm) hne
        · -- Pv = {u1, u2} with u1 ≠ u2, Mv.card ≤ 1!
          obtain ⟨u1, u2, hu12, hPv_eq⟩ := Finset.card_eq_two.mp hp2
          have hu1_m : u1 ∈ Pv := hPv_eq ▸ Finset.mem_insert_self u1 {u2}
          have hu2_m : u2 ∈ Pv := hPv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2)
          have hu1_p : pF.pulled u1 v := (Finset.mem_filter.mp hu1_m).2
          have hu2_p : pF.pulled u2 v := (Finset.mem_filter.mp hu2_m).2
          have hu_in : ∀ u, pF.pulled u v → u = u1 ∨ u = u2 := fun u h => by
            have hmem : u ∈ ({u1, u2} : Finset (Fin n)) :=
              hPv_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            simpa using hmem
          have hex_c12 : ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
              c1 ≠ pF.tailAx u1 v ∧ c2 ≠ pF.tailAx u2 v ∧
              (∀ m0, isMain m0 v → c1 ≠ colIn v m0 ∧ c2 ≠ colIn v m0) := by
            rcases pF.pulled_M_distinct_or_3b u1 u2 v hu1_p hu2_p hu12 hvM with htd | hb2
            · -- Distinct tail axes! Pick r covering the ≤ 1 main edge!
              have hex_r : ∃ r : Fin 3, ∀ m0, isMain m0 v → colIn v m0 = r := by
                by_cases hme : Mv.Nonempty
                · obtain ⟨m1, hm1⟩ := hme
                  refine ⟨colIn v m1, fun m0 hm0 => ?_⟩
                  have hle1 : Mv.card ≤ 1 := by omega
                  have heq : m0 = m1 := Finset.card_le_one.mp hle1 m0
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩) m1 hm1
                  rw [heq]
                · rw [Finset.not_nonempty_iff_eq_empty] at hme
                  refine ⟨0, fun m0 hm0 => ?_⟩
                  have : m0 ∈ Mv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩
                  rw [hme] at this; exact absurd this (Finset.notMem_empty _)
              obtain ⟨r, hr⟩ := hex_r
              let a := r + 1; let b := r + 2
              have htri := fin3_triple_ne r
              by_cases hok : a ≠ pF.tailAx u1 v ∧ b ≠ pF.tailAx u2 v
              · exact ⟨a, b, htri.2.2, hok.1, hok.2,
                  fun m0 hm0 => ⟨(hr m0 hm0) ▸ htri.1.symm, (hr m0 hm0) ▸ htri.2.1.symm⟩⟩
              · have hok' : b ≠ pF.tailAx u1 v ∧ a ≠ pF.tailAx u2 v := by
                  by_cases ha1 : a = pF.tailAx u1 v
                  · exact ⟨ha1 ▸ htri.2.2.symm, ha1.symm ▸ htd⟩
                  · have hb2' : b = pF.tailAx u2 v := by
                      by_contra hne; exact hok ⟨ha1, hne⟩
                    exact ⟨hb2' ▸ htd.symm, hb2' ▸ htri.2.2⟩
                exact ⟨b, a, htri.2.2.symm, hok'.1, hok'.2,
                  fun m0 hm0 => ⟨(hr m0 hm0) ▸ htri.2.1.symm, (hr m0 hm0) ▸ htri.1.symm⟩⟩
            · -- Subcase 3b: bwd(v).card = 2, so Mv = ∅!
              have hMv0 : Mv.card = 0 := by omega
              have hno_m : ∀ m0, ¬ isMain m0 v := fun m0 hm0 => by
                have : m0 ∈ Mv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩
                rw [Finset.card_eq_zero.mp hMv0] at this; exact Finset.notMem_empty _ this
              by_cases hteq : pF.tailAx u1 v = pF.tailAx u2 v
              · have htri := fin3_triple_ne (pF.tailAx u1 v)
                exact ⟨pF.tailAx u1 v + 1, pF.tailAx u1 v + 2, htri.2.2, htri.1.symm,
                  hteq ▸ htri.2.1.symm, fun m0 hm0 => False.elim (hno_m m0 hm0)⟩
              · exact ⟨pF.tailAx u2 v, pF.tailAx u1 v, Ne.symm hteq, Ne.symm hteq, hteq,
                  fun m0 hm0 => False.elim (hno_m m0 hm0)⟩
          obtain ⟨c1, c2, hc12, hc1_ne, hc2_ne, hc_main⟩ := hex_c12
          let f : Fin n → Fin 3 := fun u => if u = u1 then c1 else c2
          have hf1 : f u1 = c1 := by simp [f]
          have hf2 : f u2 = c2 := by simp [f, hu12.symm]
          refine ⟨f, ?_, ?_, ?_, fun _ w _ hw => False.elim (hno_out w hw), ?_⟩
          · intro u hu
            rcases hu_in u hu with rfl | rfl
            · rw [hf1]; exact hc1_ne
            · rw [hf2]; exact hc2_ne
          · intro u hu
            rcases hu_in u hu with rfl | rfl
            · rw [hf1]; exact pF.pulled_head_M u v hu hvM c1 hc1_ne
            · rw [hf2]; exact pF.pulled_head_M u v hu hvM c2 hc2_ne
          · intro x1 x2 hx1 hx2 hne
            rcases hu_in x1 hx1 with rfl | rfl <;> rcases hu_in x2 hx2 with rfl | rfl
            · exact absurd rfl hne
            · rw [hf1, hf2]; exact hc12
            · rw [hf2, hf1]; exact hc12.symm
            · exact absurd rfl hne
          · intro u m0 hu hm0
            rcases hu_in u hu with rfl | rfl
            · rw [hf1]; exact (hc_main m0 hm0).1
            · rw [hf2]; exact (hc_main m0 hm0).2
  -- Combine per-vertex functions via Classical.choose, plus prove property (6)!
  refine ⟨fun u v => (hex_v v).choose u,
    fun u v h => (hex_v v).choose_spec.1 u h,
    fun u v h => (hex_v v).choose_spec.2.1 u h,
    fun u1 u2 v h1 h2 hne => (hex_v v).choose_spec.2.2.1 u1 u2 h1 h2 hne,
    fun u v w h1 h2 => (hex_v v).choose_spec.2.2.2.1 u w h1 h2,
    fun u v u' h1 h2 => (hex_v v).choose_spec.2.2.2.2 u u' h1 h2, ?_⟩
  intro v w u' hpw hmu'
  have hvF : isF G π v := (pF.pulled_basic v w hpw).2.2.1
  have hms := hmain_sub u' v hmu'
  have htail := pF.unpulled_bwd_F u' v hms.1 hms.2.1 hms.2.2 hvF w hpw
  have hble1 : (bwdSet G π v).card ≤ 1 := by
    have := fwd_add_bwd_eq_deg G hmin.1 v; have := hdeg v; simp only [isF] at hvF; omega
  have hMv_sub : Finset.univ.filter (fun u => isMain u v) ⊆ bwdSet G π v := by
    intro u hu
    have hs := hmain_sub u v (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1.symm, hs.2.1⟩
  have hMv_ge1 : 1 ≤ (Finset.univ.filter (fun u => isMain u v)).card :=
    Finset.card_pos.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu'⟩⟩
  have hMv_le1 : (Finset.univ.filter (fun u => isMain u v)).card ≤ 1 :=
    (Finset.card_le_card hMv_sub).trans hble1
  rw [htail]
  exact (hforb_in v (by omega) u' hmu').symm

/-- Symmetric merge of `pF` (on `π`) and `pB` (on `revOrder π`), producing general-position
    coordinates `p` and an exit-axis assignment `α0` satisfying `(C0)` and `(C1)`. -/
private lemma exists_genPos_C0_C1 {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (adjFinset G v).card ≤ 5) :
    ∃ p : Fin n → Pt, ∃ α : Fin n → Fin n → Fin 3,
      InGenPos p ∧ ValidC0 G α ∧ ValidC1 G p α := by
  obtain ⟨π, hmin⟩ := exists_minLex G
  have hmin_rev : IsMinLex G (revOrder π) := isMinLex_revOrder hmin
  obtain ⟨pF⟩ := placeF_exists hdeg hmin
  obtain ⟨pB⟩ := placeF_exists hdeg hmin_rev
  -- Basic equivalence lemmas between π and revOrder π
  have hB_iff : ∀ v, isF G (revOrder π) v ↔ isB G π v := fun v => by
    simp only [isF, isB, revOrder_fwd]
  have hF_iff : ∀ v, isB G (revOrder π) v ↔ isF G π v := fun v => by
    simp only [isB, isF, revOrder_bwd]
  have hM_iff : ∀ v, isM G (revOrder π) v ↔ isM G π v := fun v => by
    simp only [isM, revOrder_fwd, revOrder_bwd, and_comm]
  have hrev_cast : ∀ v : Fin n,
      ((n - 1 : ℕ) : ℝ) - ((revOrder π v).val : ℝ) = ((π v).val : ℝ) := by
    intro v
    have hvlt := (π v).isLt
    have hval : (revOrder π v).val = n - 1 - (π v).val := rfl
    rw [hval, Nat.cast_sub (by omega : (π v).val ≤ n - 1)]
    ring
  -- Merged coordinates p
  let p : Fin n → Pt := fun v c =>
    if isF G π v then pF.coord v c
    else if isB G π v then ((n - 1 : ℕ) : ℝ) - pB.coord v c
    else ((π v).val : ℝ)
  have hp_F : ∀ v, isF G π v → ∀ c, p v c = pF.coord v c := fun v hv c => by simp [p, hv]
  have hp_B : ∀ v, isB G π v → ∀ c, p v c = ((n - 1 : ℕ) : ℝ) - pB.coord v c := fun v hv c => by
    have hnf : ¬ isF G π v := fun hf => isF_not_isB hdeg hmin.1 hf hv
    simp [p, hnf, hv]
  have hp_M : ∀ v, isM G π v → ∀ c, p v c = ((π v).val : ℝ) := fun v hv c => by
    have hnf : ¬ isF G π v := by simp only [isF, isM] at hv ⊢; omega
    have hnb : ¬ isB G π v := by simp only [isB, isM] at hv ⊢; omega
    simp [p, hnf, hnb]
  have hp_notB : ∀ v, ¬ isB G π v → ∀ c, p v c = pF.coord v c := fun v hnb c => by
    rcases not_isB_iff_F_or_M hnb with hvF | hvM
    · exact hp_F v hvF c
    · rw [hp_M v hvM c, pF.unmoved_notF v (by simp only [isF, isM] at hvM ⊢; omega) c]
  have hp_notF : ∀ v, ¬ isF G π v → ∀ c, p v c = ((n - 1 : ℕ) : ℝ) - pB.coord v c := by
    intro v hnf c
    by_cases hvB : isB G π v
    · exact hp_B v hvB c
    · have hvM : isM G π v := (not_isB_iff_F_or_M hvB).resolve_left hnf
      rw [hp_M v hvM c, pB.unmoved_notF v (by rw [hB_iff]; exact hvB) c, hrev_cast v]
  -- Classify every coordinate p v c into Z, open (k, k+1/4), or open (k-1/4, k)!
  have hp_slot : ∀ v c, p v c = ((π v).val : ℝ) ∨
      (isF G π v ∧ ∃ k : ℤ, (k : ℝ) < p v c ∧ p v c < (k : ℝ) + 1 / 4) ∨
      (isB G π v ∧ ∃ k : ℤ, (k : ℝ) - 1 / 4 < p v c ∧ p v c < (k : ℝ)) := by
    intro v c
    by_cases hvF : isF G π v
    · rw [hp_F v hvF c]
      rcases pF.slot_F v hvF c with heq | ⟨k, h1, h2⟩
      · exact Or.inl heq
      · exact Or.inr (Or.inl ⟨hvF, (k : ℤ), by simpa using h1, by simpa using h2⟩)
    · by_cases hvB : isB G π v
      · rw [hp_B v hvB c]
        rcases pB.slot_F v ((hB_iff v).mpr hvB) c with heq | ⟨k, h1, h2⟩
        · left; rw [heq, hrev_cast v]
        · right; right
          refine ⟨hvB, ((n - 1 : ℕ) : ℤ) - (k : ℤ), ?_, ?_⟩
          · push_cast; linarith
          · push_cast; linarith
      · left; exact hp_M v ((not_isB_iff_F_or_M hvB).resolve_left hvF) c
  -- Proof of InGenPos p!
  have hgp : InGenPos p := by
    intro c u v huv; dsimp only at huv
    by_cases huF : isF G π u <;> by_cases hvF : isF G π v
    · rw [hp_F u huF c, hp_F v hvF c] at huv; exact pF.genPos c huv
    · by_cases hvB : isB G π v
      · -- u ∈ F, v ∈ B: compare slots!
        rcases hp_slot u c with huZ | ⟨_, k1, hu1, hu2⟩ | ⟨huB, _⟩
        · rcases hp_slot v c with hvZ | ⟨hvF', _⟩ | ⟨_, k2, hv1, hv2⟩
          · rw [huZ, hvZ] at huv; exact hmin.1 (Fin.ext (Nat.cast_inj.mp huv))
          · exact False.elim (hvF hvF')
          · rw [huZ] at huv
            exact False.elim
              (int_ne_open_quarter_below ((π u).val : ℤ) k2 hv1 hv2 (by simpa using huv))
        · rcases hp_slot v c with hvZ | ⟨hvF', _⟩ | ⟨_, k2, hv1, hv2⟩
          · rw [hvZ] at huv
            exact False.elim
              (int_ne_open_quarter_above ((π v).val : ℤ) k1 hu1 hu2 (by simpa using huv.symm))
          · exact False.elim (hvF hvF')
          · exact False.elim (open_quarter_above_ne_below k1 k2 hu1 hu2 hv1 hv2 huv)
        · exact False.elim (isF_not_isB hdeg hmin.1 huF huB)
      · rw [hp_notB u (isF_not_isB hdeg hmin.1 huF) c, hp_notB v hvB c] at huv
        exact pF.genPos c huv
    · by_cases huB : isB G π u
      · rcases hp_slot u c with huZ | ⟨huF', _⟩ | ⟨_, k2, hu1, hu2⟩
        · rcases hp_slot v c with hvZ | ⟨_, k1, hv1, hv2⟩ | ⟨hvB, _⟩
          · rw [huZ, hvZ] at huv; exact hmin.1 (Fin.ext (Nat.cast_inj.mp huv))
          · rw [huZ] at huv
            exact False.elim
              (int_ne_open_quarter_above ((π u).val : ℤ) k1 hv1 hv2 (by simpa using huv))
          · exact False.elim (isF_not_isB hdeg hmin.1 hvF hvB)
        · exact False.elim (huF huF')
        · rcases hp_slot v c with hvZ | ⟨_, k1, hv1, hv2⟩ | ⟨hvB, _⟩
          · rw [hvZ] at huv
            exact False.elim
              (int_ne_open_quarter_below ((π v).val : ℤ) k2 hu1 hu2 (by simpa using huv.symm))
          · exact False.elim (open_quarter_above_ne_below k1 k2 hv1 hv2 hu1 hu2 huv.symm)
          · exact False.elim (isF_not_isB hdeg hmin.1 hvF hvB)
      · rw [hp_notB u huB c, hp_notB v (isF_not_isB hdeg hmin.1 hvF) c] at huv
        exact pF.genPos c huv
    · rw [hp_notF u huF c, hp_notF v hvF c] at huv
      exact pB.genPos c (by linarith)
  -- Proof of Zero-Flip on E_main!
  let isMain : Fin n → Fin n → Prop := fun u v =>
    G.Adj u v ∧ π u < π v ∧ ¬ pF.pulled u v ∧ ¬ pB.pulled v u
  have hZF : ∀ u v, isMain u v → ∀ c, p u c < p v c := by
    intro u v ⟨hadj, hlt, hnpF, hnpB⟩ c
    by_cases huF : isF G π u <;> by_cases hvB : isB G π v
    · -- F × B: Theorem 4 (Zero-Flip Reachability)!
      have hm_lt : mF G π u < mB G π v := zero_flip_reachability hdeg hmin huF hvB hadj hlt
      have hu_ub : p u c < (mF G π u : ℝ) + 1 / 4 := by
        rw [hp_F u huF c]; exact (pF.bounds_F u huF c).2
      have hv_lb : (mB G π v : ℝ) - 1 / 4 < p v c := by
        rw [hp_B v hvB c]
        have hbr := (pB.bounds_F v ((hB_iff v).mpr hvB) c).2
        have hmF_rev_le : mF G (revOrder π) v ≤ n - 1 := by
          obtain ⟨w, _, hw⟩ := (mF_spec hdeg hmin_rev ((hB_iff v).mpr hvB)).1
          have := (revOrder π w).isLt; omega
        have hmB_cast : (mB G π v : ℝ) = ((n - 1 : ℕ) : ℝ) - (mF G (revOrder π) v : ℝ) := by
          simp only [mB, Nat.cast_sub hmF_rev_le]
        linarith
      have h1 : mF G π u + 1 ≤ mB G π v := by omega
      have h1R : ((mF G π u + 1 : ℕ) : ℝ) ≤ (mB G π v : ℝ) := Nat.cast_le.mpr h1
      push_cast at h1R
      linarith
    · rw [hp_notB u (isF_not_isB hdeg hmin.1 huF) c, hp_notB v hvB c]
      exact pF.zeroFlip_FM u v hadj hlt huF hvB hnpF c
    · rw [hp_notF u huF c, hp_notF v (fun hvF => isF_not_isB hdeg hmin.1 hvF hvB) c]
      have hlt_rev : revOrder π v < revOrder π u := (revOrder_lt_iff π v u).mpr hlt
      have h := pB.zeroFlip_FM v u hadj.symm hlt_rev ((hB_iff v).mpr hvB)
        (by rw [hF_iff]; exact huF) hnpB c
      linarith
    · have hu_le : p u c ≤ ((π u).val : ℝ) := by
        by_cases huB : isB G π u
        · rw [hp_B u huB c]
          have hge := (pB.bounds_F u ((hB_iff u).mpr huB) c).1
          linarith [hrev_cast u]
        · rw [hp_M u ((not_isB_iff_F_or_M huB).resolve_left huF) c]
      have hv_ge : ((π v).val : ℝ) ≤ p v c := by
        by_cases hvF : isF G π v
        · rw [hp_F v hvF c]; exact (pF.bounds_F v hvF c).1
        · rw [hp_M v ((not_isB_iff_F_or_M hvB).resolve_left hvF) c]
      have hltR : ((π u).val : ℝ) < ((π v).val : ℝ) := Nat.cast_lt.mpr hlt
      linarith
  -- Build bipartite graph H on E_main and invoke Theorem 6 (deranged_bipartite)!
  let H : SimpleGraph (BV n) := {
    Adj := fun x y => match x, y with
      | .inl u, .inr v => isMain u v
      | .inr v, .inl u => isMain u v
      | _, _ => False
    symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
    loopless := ⟨fun x h => by cases x <;> exact h⟩
  }
  have hbip : IsBip H := fun x y h => by
    cases x <;> cases y <;> simp_all [H]
  -- Helper: bNbrs H (.inl u) has card ≤ 3, and bNbrs H (.inr v) has card ≤ 3!
  have hcard_inl :
      ∀ u : Fin n, bdeg H (.inl u) = (Finset.univ.filter (fun v => isMain u v)).card := by
    intro u; simp only [bdeg, bNbrs]
    refine Finset.card_bij (fun x _ => match x with | .inr v => v | .inl v => v) ?_ ?_ ?_
    · intro x hx
      have hxy := (Finset.mem_filter.mp hx).2
      cases x with
      | inl _ => exact False.elim hxy
      | inr v => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    · intro x1 hx1 x2 hx2 heq
      have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
      rcases x1 with u1 | v1 <;> rcases x2 with u2 | v2
      · exact False.elim h1
      · exact False.elim h1
      · exact False.elim h2
      · exact congrArg Sum.inr heq
    · intro v hv
      exact ⟨.inr v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have hcard_inr :
      ∀ v : Fin n, bdeg H (.inr v) = (Finset.univ.filter (fun u => isMain u v)).card := by
    intro v; simp only [bdeg, bNbrs]
    refine Finset.card_bij (fun x _ => match x with | .inl u => u | .inr u => u) ?_ ?_ ?_
    · intro x hx
      have hxy := (Finset.mem_filter.mp hx).2
      cases x with
      | inl u => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      | inr _ => exact False.elim hxy
    · intro x1 hx1 x2 hx2 heq
      have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
      rcases x1 with u1 | v1 <;> rcases x2 with u2 | v2
      · exact congrArg Sum.inl heq
      · exact False.elim h2
      · exact False.elim h1
      · exact False.elim h1
    · intro u hu
      exact ⟨.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
  have hdeg3 : ∀ x, bdeg H x ≤ 3 := by
    intro x
    rcases x with u | v
    · rw [hcard_inl u]
      have hsub : Finset.univ.filter (fun v => isMain u v) ⊆
          (fwdSet G π u).filter (fun v => ¬ pF.pulled u v) := by
        intro v hv
        have hm := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, hm.2.1⟩, hm.2.2.1⟩
      by_cases huF : isF G π u
      · have hp_sub : Finset.univ.filter (fun v => pF.pulled u v) ⊆ fwdSet G π u := by
          intro v hv; have hb := pF.pulled_basic u v (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1, hb.2.1⟩
        have hdisj : Disjoint (Finset.univ.filter (fun v => pF.pulled u v))
            ((fwdSet G π u).filter (fun v => ¬ pF.pulled u v)) :=
          Finset.disjoint_left.mpr fun v h1 h2 =>
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : Finset.univ.filter (fun v => pF.pulled u v) ∪
            (fwdSet G π u).filter (fun v => ¬ pF.pulled u v) = fwdSet G π u := by
          ext v; simp only [fwdSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (hp | ⟨hf, _⟩)
            · have hb := pF.pulled_basic u v hp; exact ⟨hb.1, hb.2.1⟩
            · exact hf
          · intro hf; by_cases hp : pF.pulled u v
            · exact Or.inl hp
            · exact Or.inr ⟨hf, hp⟩
        have hsum := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, pF.pulled_out_card u huF] at hsum
        have hle := Finset.card_le_card hsub
        simp only [isF] at huF; omega
      · have hle := (Finset.card_le_card hsub).trans (Finset.card_filter_le _ _)
        simp only [isF] at huF; omega
    · rw [hcard_inr v]
      have hsub : Finset.univ.filter (fun u => isMain u v) ⊆
          (bwdSet G π v).filter (fun u => ¬ pB.pulled v u) := by
        intro u hu
        have hm := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1.symm, hm.2.1⟩, hm.2.2.2⟩
      by_cases hvB : isB G π v
      · have hvF' : isF G (revOrder π) v := (hB_iff v).mpr hvB
        have hp_sub : Finset.univ.filter (fun u => pB.pulled v u) ⊆ bwdSet G π v := by
          intro u hu; have hb := pB.pulled_basic v u (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1, (revOrder_lt_iff π v u).mp hb.2.1⟩
        have hdisj : Disjoint (Finset.univ.filter (fun u => pB.pulled v u))
            ((bwdSet G π v).filter (fun u => ¬ pB.pulled v u)) :=
          Finset.disjoint_left.mpr fun u h1 h2 =>
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : Finset.univ.filter (fun u => pB.pulled v u) ∪
            (bwdSet G π v).filter (fun u => ¬ pB.pulled v u) = bwdSet G π v := by
          ext u; simp only [bwdSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (hp | ⟨hb, _⟩)
            · have h := pB.pulled_basic v u hp; exact ⟨h.1, (revOrder_lt_iff π v u).mp h.2.1⟩
            · exact hb
          · intro hb; by_cases hp : pB.pulled v u
            · exact Or.inl hp
            · exact Or.inr ⟨hb, hp⟩
        have hsum := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, pB.pulled_out_card v hvF', revOrder_fwd] at hsum
        have hle := Finset.card_le_card hsub
        simp only [isB] at hvB; omega
      · have hle := (Finset.card_le_card hsub).trans (Finset.card_filter_le _ _)
        simp only [isB] at hvB; omega
  -- Set req and forbid on BV n
  let req : BV n → Fin 3 := fun x => match x with
    | .inr v => if h : ∃ u, pF.pulled u v then pF.tailAx h.choose v else 0
    | .inl u => if h : ∃ v, pB.pulled v u then pB.tailAx h.choose u else 0
  let forbid : BV n → Fin 3 := fun x => match x with
    | .inr v => pF.cFree v
    | .inl u => pB.cFree u
  obtain ⟨col, hcol⟩ := deranged_bipartite H hbip hdeg3 req forbid
  -- Construct head axes for pulled F-edges and pulled B-edges using exists_pulled_headAx!
  obtain ⟨headAxF, hF_c0, hF_neg, hF_inj, hF_disj_out, hF_disj_main, hF_out_main⟩ :=
    exists_pulled_headAx hdeg hmin pF isMain (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun v u => col (.inr v) (.inl u))
      (fun v hcard2 u0 hPv_eq => by
        have hdeg2 : bdeg H (.inr v) = 2 := by rw [hcard_inr v]; convert hcard2
        obtain ⟨x, hx_adj, hx_col⟩ := hcol.2.2.1 (.inr v) hdeg2
        rcases x with m0 | m0
        · have hu0_m : u0 ∈ Finset.univ.filter (fun u => pF.pulled u v) :=
            hPv_eq ▸ Finset.mem_singleton_self u0
          have hu0_p : pF.pulled u0 v := (Finset.mem_filter.mp hu0_m).2
          have hex : ∃ u, pF.pulled u v := ⟨u0, hu0_p⟩
          have hch_eq : hex.choose = u0 := Finset.mem_singleton.mp
            (hPv_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩)
          have hreq_v : req (.inr v) = pF.tailAx u0 v := by
            simp only [req, hex, ↓reduceDIte, hch_eq]
          exact ⟨m0, hx_adj, hreq_v ▸ hx_col⟩
        · exact False.elim hx_adj)
      (fun v hcard1 m0 hm0 => by
        have hdeg1 : bdeg H (.inr v) = 1 := by rw [hcard_inr v]; convert hcard1
        exact hcol.2.2.2 (.inr v) hdeg1 (.inl m0) hm0)
  let isMainRev : Fin n → Fin n → Prop := fun v u => isMain u v
  obtain ⟨headAxB, hB_c0, hB_neg, hB_inj, hB_disj_out, hB_disj_main, hB_out_main⟩ :=
    exists_pulled_headAx hdeg hmin_rev pB isMainRev
      (fun v u h => ⟨h.1.symm, (revOrder_lt_iff π v u).mpr h.2.1, h.2.2.2⟩)
      (fun u v => col (.inl u) (.inr v))
      (fun u hcard2 v0 hPv_eq => by
        have hdeg2 : bdeg H (.inl u) = 2 := by rw [hcard_inl u]; convert hcard2
        obtain ⟨x, hx_adj, hx_col⟩ := hcol.2.2.1 (.inl u) hdeg2
        rcases x with m0 | m0
        · exact False.elim hx_adj
        · have hv0_m : v0 ∈ Finset.univ.filter (fun v => pB.pulled v u) :=
            hPv_eq ▸ Finset.mem_singleton_self v0
          have hv0_p : pB.pulled v0 u := (Finset.mem_filter.mp hv0_m).2
          have hex : ∃ v, pB.pulled v u := ⟨v0, hv0_p⟩
          have hch_eq : hex.choose = v0 := Finset.mem_singleton.mp
            (hPv_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩)
          have hreq_u : req (.inl u) = pB.tailAx v0 u := by
            simp only [req, hex, ↓reduceDIte, hch_eq]
          exact ⟨m0, hx_adj, hreq_u ▸ hx_col⟩)
      (fun u hcard1 m0 hm0 => by
        have hdeg1 : bdeg H (.inl u) = 1 := by rw [hcard_inl u]; convert hcard1
        exact hcol.2.2.2 (.inl u) hdeg1 (.inr m0) hm0)
  -- Final exit-axis assignment α0!
  let α0 : Fin n → Fin n → Fin 3 := fun x y =>
    if π x < π y then
      if pF.pulled x y then pF.tailAx x y
      else if pB.pulled y x then headAxB y x
      else col (.inl x) (.inr y)
    else
      if pF.pulled y x then headAxF y x
      else if pB.pulled x y then pB.tailAx x y
      else col (.inr x) (.inl y)
  -- Classify every incident edge (x, y) into NEGATIVE (p y a < p x a) or POSITIVE (p x a < p y a)!
  have hneg_pos : ∀ x y, G.Adj x y →
      ((p y (α0 x y) < p x (α0 x y)) ∧
       ((pF.pulled x y ∧ α0 x y = pF.tailAx x y) ∨
        (pF.pulled y x ∧ α0 x y = headAxF y x) ∨
        (isMain y x ∧ α0 x y = col (.inr x) (.inl y)))) ∨
      ((p x (α0 x y) < p y (α0 x y)) ∧
       ((pB.pulled x y ∧ α0 x y = pB.tailAx x y) ∨
        (pB.pulled y x ∧ α0 x y = headAxB y x) ∨
        (isMain x y ∧ α0 x y = col (.inl x) (.inr y)))) := by
    intro x y hadj
    have hne_pi : π x ≠ π y := fun h => hadj.ne (hmin.1 h)
    rcases lt_or_gt_of_ne hne_pi with hlt | hgt
    · by_cases hpF : pF.pulled x y
      · left
        have ha : α0 x y = pF.tailAx x y := by simp [α0, hlt, hpF]
        have hb := pF.pulled_basic x y hpF
        refine ⟨?_, Or.inl ⟨hpF, ha⟩⟩
        rw [ha, hp_notB y hb.2.2.2 _, hp_notB x (isF_not_isB hdeg hmin.1 hb.2.2.1) _]
        exact pF.pulled_tail_neg x y hpF
      · by_cases hpB : pB.pulled y x
        · right
          have ha : α0 x y = headAxB y x := by simp [α0, hlt, hpF, hpB]
          have hb := pB.pulled_basic y x hpB
          have hxnF : ¬ isF G π x := by rw [← hF_iff]; exact hb.2.2.2
          have hynF : ¬ isF G π y := fun hyF =>
            isF_not_isB hdeg hmin.1 hyF ((hB_iff y).mp hb.2.2.1)
          refine ⟨?_, Or.inr (Or.inl ⟨hpB, ha⟩)⟩
          rw [ha, hp_notF x hxnF _, hp_notF y hynF _]
          linarith [hB_neg y x hpB]
        · right
          have ha : α0 x y = col (.inl x) (.inr y) := by simp [α0, hlt, hpF, hpB]
          have hm : isMain x y := ⟨hadj, hlt, hpF, hpB⟩
          exact ⟨ha ▸ hZF x y hm _, Or.inr (Or.inr ⟨hm, ha⟩)⟩
    · have hnotlt : ¬ (π x < π y) := not_lt_of_gt hgt
      by_cases hpF : pF.pulled y x
      · left
        have ha : α0 x y = headAxF y x := by simp [α0, hnotlt, hpF]
        have hb := pF.pulled_basic y x hpF
        refine ⟨?_, Or.inr (Or.inl ⟨hpF, ha⟩)⟩
        rw [ha, hp_notB y (isF_not_isB hdeg hmin.1 hb.2.2.1) _, hp_notB x hb.2.2.2 _]
        exact hF_neg y x hpF
      · by_cases hpB : pB.pulled x y
        · right
          have ha : α0 x y = pB.tailAx x y := by simp [α0, hnotlt, hpF, hpB]
          have hb := pB.pulled_basic x y hpB
          have hynF : ¬ isF G π y := by rw [← hF_iff]; exact hb.2.2.2
          have hxnF : ¬ isF G π x := fun hxF =>
            isF_not_isB hdeg hmin.1 hxF ((hB_iff x).mp hb.2.2.1)
          refine ⟨?_, Or.inl ⟨hpB, ha⟩⟩
          rw [ha, hp_notF x hxnF _, hp_notF y hynF _]
          linarith [pB.pulled_tail_neg x y hpB]
        · left
          have ha : α0 x y = col (.inr x) (.inl y) := by simp [α0, hnotlt, hpF, hpB]
          have hm : isMain y x := ⟨hadj.symm, hgt, hpF, hpB⟩
          exact ⟨ha ▸ hZF y x hm _, Or.inr (Or.inr ⟨hm, ha⟩)⟩
  -- ValidC0 G α0
  have hC0 : ValidC0 G α0 := by
    intro u v hadj
    have hne_pi : π u ≠ π v := fun h => hadj.ne (hmin.1 h)
    rcases lt_or_gt_of_ne hne_pi with hlt | hgt
    · have hnotlt : ¬ (π v < π u) := not_lt_of_gt hlt
      by_cases hpF : pF.pulled u v
      · simp only [α0, hlt, hnotlt, hpF, ↓reduceIte]; exact (hF_c0 u v hpF).symm
      · by_cases hpB : pB.pulled v u
        · simp only [α0, hlt, hnotlt, hpF, hpB, ↓reduceIte]; exact hB_c0 v u hpB
        · simp only [α0, hlt, hnotlt, hpF, hpB, ↓reduceIte]
          exact hcol.1 (.inl u) (.inr v) ⟨hadj, hlt, hpF, hpB⟩
    · have hnotlt : ¬ (π u < π v) := not_lt_of_gt hgt
      by_cases hpF : pF.pulled v u
      · simp only [α0, hgt, hnotlt, hpF, ↓reduceIte]; exact hF_c0 v u hpF
      · by_cases hpB : pB.pulled u v
        · simp only [α0, hgt, hnotlt, hpF, hpB, ↓reduceIte]; exact (hB_c0 u v hpB).symm
        · simp only [α0, hgt, hnotlt, hpF, hpB, ↓reduceIte]
          exact hcol.1 (.inr u) (.inl v) ⟨hadj.symm, hgt, hpF, hpB⟩
  -- ValidC1 G p α0
  have hC1 : ValidC1 G p α0 := by
    intro x y z hxy hxz hyz haeq
    rcases hneg_pos x y hxy with ⟨hy_neg, hy_cls⟩ | ⟨hy_pos, hy_cls⟩ <;>
      rcases hneg_pos x z hxz with ⟨hz_neg, hz_cls⟩ | ⟨hz_pos, hz_cls⟩
    · -- Both negative at x -> impossible since all negative ports at x are pairwise distinct!
      exfalso
      rcases hy_cls with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
        rcases hz_cls with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
      · exact pF.pulled_tail_inj x y z hy1 hz1 hyz (hy2.symm.trans (haeq.trans hz2))
      · exact hF_disj_out z x y hz1 hy1 (hz2.symm.trans (haeq.symm.trans hy2))
      · exact hF_out_main x y z hy1 hz1 (hy2.symm.trans (haeq.trans hz2))
      · exact hF_disj_out y x z hy1 hz1 (hy2.symm.trans (haeq.trans hz2))
      · exact hF_inj y z x hy1 hz1 hyz (hy2.symm.trans (haeq.trans hz2))
      · exact hF_disj_main y x z hy1 hz1 (hy2.symm.trans (haeq.trans hz2))
      · exact hF_out_main x z y hz1 hy1 (hz2.symm.trans (haeq.symm.trans hy2))
      · exact hF_disj_main z x y hz1 hy1 (hz2.symm.trans (haeq.symm.trans hy2))
      · exact hcol.2.1 (.inr x) (.inl y) (.inl z) hy1 hz1 (fun h => hyz (Sum.inl.inj h))
          (hy2.symm.trans (haeq.trans hz2))
    · exact Or.inl ⟨hy_neg, haeq ▸ hz_pos⟩
    · exact Or.inr ⟨haeq ▸ hz_neg, hy_pos⟩
    · -- Both positive at x -> impossible since all positive ports at x are pairwise distinct!
      exfalso
      rcases hy_cls with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
        rcases hz_cls with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
      · exact pB.pulled_tail_inj x y z hy1 hz1 hyz (hy2.symm.trans (haeq.trans hz2))
      · exact hB_disj_out z x y hz1 hy1 (hz2.symm.trans (haeq.symm.trans hy2))
      · exact hB_out_main x y z hy1 hz1 (hy2.symm.trans (haeq.trans hz2))
      · exact hB_disj_out y x z hy1 hz1 (hy2.symm.trans (haeq.trans hz2))
      · exact hB_inj y z x hy1 hz1 hyz (hy2.symm.trans (haeq.trans hz2))
      · exact hB_disj_main y x z hy1 hz1 (hy2.symm.trans (haeq.trans hz2))
      · exact hB_out_main x z y hz1 hy1 (hz2.symm.trans (haeq.symm.trans hy2))
      · exact hB_disj_main z x y hz1 hy1 (hz2.symm.trans (haeq.symm.trans hy2))
      · exact hcol.2.1 (.inl x) (.inr y) (.inr z) hy1 hz1 (fun h => hyz (Sum.inr.inj h))
          (hy2.symm.trans (haeq.trans hz2))
  exact ⟨p, α0, hgp, hC0, hC1⟩

end ClassicalPart

end Ortho3D

/-- Complete proof of Wood's Theorem (`DegreeAtMostFive`): every finite simple graph with
    maximum degree at most 5 admits a 3D orthogonal 2-bend point-drawing. -/
theorem BR.solution : Boundless.Problems.Curated.OrthogonalThreeDTwoBends.DegreeAtMostFive := by
  intro n G hdeg_ncard
  have hdeg : ∀ v, (Ortho3D.adjFinset G v).card ≤ 5 := fun v => by
    rw [Ortho3D.adjFinset_card_eq_ncard]; exact hdeg_ncard v
  obtain ⟨p, α0, hgp, hC0, hC1⟩ := Ortho3D.exists_genPos_C0_C1 G hdeg
  obtain ⟨α, hC0', hC1', hC2'⟩ := Ortho3D.eliminate_C2 ⟨α0, hC0, hC1⟩
  exact ⟨p, Ortho3D.routeOf p α, Ortho3D.generalPosition_sufficient hgp hC0' hC1' hC2'⟩
