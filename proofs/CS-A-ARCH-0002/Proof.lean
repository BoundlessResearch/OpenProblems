import Boundless.Problems.Curated.CoilInTheBoxDensity
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.ModEq

/-!
Proof that coils in the hypercube miss a constant fraction of the cube:
every coil of length `L` in `Q_n` (n >= 8 * 19344) satisfies
`(4 * 19344 + 2) * L <= (4 * 19344 + 1) * 2^(n-1)`.

Mathematics: K. M. Byrnes, E. T. Harley, F. Spinu, A Constant-Density Gap for Snakes and Coils in
the Hypercube, arXiv:2612.22880 (2026), restated for coils with cruder constants.
Outline: choose a direction `e` with few coil edges, let `T` be the complement vertices whose
`e`-neighbour is also outside the coil (`|T| <= 2^n - 2L + 2L/n`); every window of 8 consecutive
coil vertices yields a short return arm starting in `T` (window lemma); two applications of an
integer-LP covering lemma make transition types almost unique at every vertex, which bounds the
number of arms per vertex of `T`; hence `L <= 19344 |T|`.
-/

namespace CoilP

variable {n : ℕ}

/-- flip coordinate `a` -/
def fl (x : Finset (Fin n)) (a : Fin n) : Finset (Fin n) := symmDiff x {a}

theorem mem_fl (x : Finset (Fin n)) (a z : Fin n) : z ∈ fl x a ↔ (z ∈ x ↔ ¬ z = a) := by
  unfold fl; rw [Finset.mem_symmDiff, Finset.mem_singleton]; tauto

@[simp] theorem fl_fl (x : Finset (Fin n)) (a : Fin n) : fl (fl x a) a = x := by
  ext z; rw [mem_fl, mem_fl]; tauto

theorem fl_comm (x : Finset (Fin n)) (a b : Fin n) : fl (fl x a) b = fl (fl x b) a := by
  ext z; rw [mem_fl, mem_fl, mem_fl, mem_fl]; tauto

theorem fl_inj {x : Finset (Fin n)} {a b : Fin n} (h : fl x a = fl x b) : a = b := by
  have h1 : a ∈ fl x a ↔ a ∈ fl x b := by rw [h]
  rw [mem_fl, mem_fl] at h1
  by_contra hab; tauto

theorem fl_ne (x : Finset (Fin n)) (a : Fin n) : fl x a ≠ x := by
  intro h
  have h1 : a ∈ fl x a ↔ a ∈ x := by rw [h]
  rw [mem_fl] at h1; tauto

theorem fl_eq_iff {x y : Finset (Fin n)} {a : Fin n} : fl x a = y ↔ x = fl y a := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem fl_inj_left {x y : Finset (Fin n)} {a : Fin n} (h : fl x a = fl y a) : x = y := by
  have := congrArg (fun t => fl t a) h; simpa using this

/-- hypercube adjacency (same as the target's `Adj`) -/
def HAdj (a b : Finset (Fin n)) : Prop := (a \ b ∪ b \ a).card = 1

theorem hadj_iff (x y : Finset (Fin n)) : HAdj x y ↔ ∃ a, y = fl x a := by
  unfold HAdj
  have hs : x \ y ∪ y \ x = symmDiff x y := rfl
  rw [hs, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    unfold fl; rw [← ha]; simp [symmDiff_symmDiff_cancel_left]
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    unfold fl; simp [symmDiff_symmDiff_cancel_left]

theorem fl_injective (x : Finset (Fin n)) : Function.Injective (fl x) := fun _ _ h => fl_inj h

end CoilP

namespace CoilP

variable {n : ℕ}

def Valid (j r : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ 8 ∧ 1 ≤ r ∧ r ≤ 7 ∧ ((j ≤ r ∧ r ≤ j + 3) ∨ (r + 1 ≤ j ∧ j ≤ r + 4))

section W

variable (S T : Finset (Finset (Fin n))) (c : ℕ → Finset (Fin n)) (w : ℕ → Fin n)

theorem star_use
    (hstar : ∀ y d1 d2 d3, y ∉ S → fl y d1 ∉ S → fl y d2 ∉ S → fl y d3 ∉ S → d1 ≠ d2 → d1 ≠ d3 →
      d2 ≠ d3 → y ∈ T ∨ fl y d1 ∈ T ∨ fl y d2 ∈ T ∨ fl y d3 ∈ T)
    (y l1 l2 l3 : Finset (Fin n)) (d1 d2 d3 : Fin n)
    (e1 : l1 = fl y d1) (e2 : l2 = fl y d2) (e3 : l3 = fl y d3)
    (hy : y ∉ S) (h1 : l1 ∉ S) (h2 : l2 ∉ S) (h3 : l3 ∉ S)
    (n12 : d1 ≠ d2) (n13 : d1 ≠ d3) (n23 : d2 ≠ d3) :
    y ∈ T ∨ l1 ∈ T ∨ l2 ∈ T ∨ l3 ∈ T := by
  subst e1 e2 e3; exact hstar y d1 d2 d3 hy h1 h2 h3 n12 n13 n23

variable (hstep : ∀ p, c (p+1) = fl (c p) (w p))
  (hN : ∀ p d, fl (c (p+1)) d ∈ S ↔ (d = w p ∨ d = w (p+1)))
  (hT1 : ∀ p, w p ≠ w (p+1)) (hT2 : ∀ p, w p ≠ w (p+2))
  (hstar : ∀ y d1 d2 d3, y ∉ S → fl y d1 ∉ S → fl y d2 ∉ S → fl y d3 ∉ S → d1 ≠ d2 → d1 ≠ d3 →
      d2 ≠ d3 → y ∈ T ∨ fl y d1 ∈ T ∨ fl y d2 ∈ T ∨ fl y d3 ∈ T)

include hN in
theorem notS (p r : ℕ) (h1 : w r ≠ w p) (h2 : w r ≠ w (p+1)) : fl (c (p+1)) (w r) ∉ S := by
  rw [hN]; tauto

include hstep hN hT1 hT2 hstar in
/-- R-star at offset k -/
theorem rstar (k : ℕ) (hDk : w k ≠ w (k+3)) (hDk1 : w (k+1) ≠ w (k+4)) (hq : w (k+1) ≠ w (k+5)) :
    fl (c (k+4)) (w (k+1)) ∈ T ∨ fl (c (k+3)) (w (k+1)) ∈ T ∨ fl (c (k+1)) (w (k+3)) ∈ T ∨
      fl (c (k+5)) (w (k+1)) ∈ T := by
  have c2 : c (k+2) = fl (c (k+1)) (w (k+1)) := hstep (k+1)
  have c3 : c (k+3) = fl (c (k+2)) (w (k+2)) := hstep (k+2)
  have c4 : c (k+4) = fl (c (k+3)) (w (k+3)) := hstep (k+3)
  have c5 : c (k+5) = fl (c (k+4)) (w (k+4)) := hstep (k+4)
  apply star_use S T hstar _ _ _ _ (w (k+3)) (w (k+2)) (w (k+4))
  · rw [c4]; simp only [fl, symmDiff_left_comm, symmDiff_comm, symmDiff_self, bot_symmDiff]
  · rw [c4, c3, c2]; simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  · rw [c5]; simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm]
  · exact notS S c w hN (k+3) (k+1) (hT2 _) hDk1
  · exact notS S c w hN (k+2) (k+1) (hT1 _) (hT2 _)
  · exact notS S c w hN k (k+3) (fun h => hDk h.symm) (fun h => hT2 (k+1) h.symm)
  · exact notS S c w hN (k+4) (k+1) hDk1 hq
  · exact fun h => hT1 (k+2) h.symm
  · exact hT1 (k+3)
  · exact hT2 (k+2)

include hstep hN hT1 hT2 hstar in
/-- L-star at offset m -/
theorem lstar (m : ℕ) (hD1 : w (m+1) ≠ w (m+4)) (hD2 : w (m+2) ≠ w (m+5)) (hq : w m ≠ w (m+4)) :
    fl (c (m+2)) (w (m+4)) ∈ T ∨ fl (c (m+3)) (w (m+4)) ∈ T ∨ fl (c (m+5)) (w (m+2)) ∈ T ∨
      fl (c (m+1)) (w (m+4)) ∈ T := by
  have c2 : c (m+2) = fl (c (m+1)) (w (m+1)) := hstep (m+1)
  have c3 : c (m+3) = fl (c (m+2)) (w (m+2)) := hstep (m+2)
  have c4 : c (m+4) = fl (c (m+3)) (w (m+3)) := hstep (m+3)
  have c5 : c (m+5) = fl (c (m+4)) (w (m+4)) := hstep (m+4)
  apply star_use S T hstar _ _ _ _ (w (m+2)) (w (m+3)) (w (m+1))
  · rw [c3]; simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm]
  · rw [c5, c4, c3]; simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  · rw [c2]; simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  · exact notS S c w hN (m+1) (m+4) (fun h => hD1 h.symm) (fun h => hT2 (m+2) h.symm)
  · exact notS S c w hN (m+2) (m+4) (fun h => hT2 (m+2) h.symm) (fun h => hT1 (m+3) h.symm)
  · exact notS S c w hN (m+4) (m+2) (hT2 _) hD2
  · exact notS S c w hN m (m+4) (fun h => hq h.symm) (fun h => hD1 h.symm)
  · exact hT1 (m+2)
  · exact fun h => hT1 (m+1) h.symm
  · exact fun h => hT2 (m+1) h.symm

include hstep hN hT1 hT2 hstar in
/-- star A at offset p -/
theorem astar (p : ℕ) (hNe : c (p+8) ≠ c p) (e0 : w p = w (p+3)) (e2 : w (p+2) = w (p+5))
    (e4 : w (p+4) = w (p+7)) (hD1 : w (p+1) ≠ w (p+4)) (hD3 : w (p+3) ≠ w (p+6)) :
    fl (c (p+2)) (w (p+4)) ∈ T ∨ fl (c (p+1)) (w (p+4)) ∈ T ∨ fl (c (p+3)) (w (p+4)) ∈ T ∨
      fl (c (p+7)) (w (p+3)) ∈ T := by
  have c1 : c (p+1) = fl (c p) (w p) := hstep p
  have c2 : c (p+2) = fl (c (p+1)) (w (p+1)) := hstep (p+1)
  have c3 : c (p+3) = fl (c (p+2)) (w (p+2)) := hstep (p+2)
  have c4 : c (p+4) = fl (c (p+3)) (w (p+3)) := hstep (p+3)
  have c5 : c (p+5) = fl (c (p+4)) (w (p+4)) := hstep (p+4)
  have c6 : c (p+6) = fl (c (p+5)) (w (p+5)) := hstep (p+5)
  have c7 : c (p+7) = fl (c (p+6)) (w (p+6)) := hstep (p+6)
  have c8 : c (p+8) = fl (c (p+7)) (w (p+7)) := hstep (p+7)
  apply star_use S T hstar _ _ _ _ (w (p+1)) (w (p+2)) (w (p+6))
  · rw [c2]; simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  · rw [c3]; simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm]
  · rw [c7, c6, c5, c4, c3, ← e2]; simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  · exact notS S c w hN (p+1) (p+4) (fun h => hD1 h.symm) (hT2 _).symm
  · exact notS S c w hN p (p+4) (by rw [e0]; exact (hT1 _).symm) (fun h => hD1 h.symm)
  · exact notS S c w hN (p+2) (p+4) (hT2 _).symm (hT1 _).symm
  · exact notS S c w hN (p+6) (p+3) hD3 (by rw [← e4]; exact hT1 _)
  · exact hT1 _
  · intro h
    apply hNe
    have e6 : w (p+1) = w (p+6) := h
    rw [c8, c7, c6, c5, c4, c3, c2, c1, ← e0, ← e2, ← e4, ← e6]
    simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left, symmDiff_self, symmDiff_bot]
  · rw [e2]; exact hT1 _

include hstep hN hT1 hT2 hstar in
theorem window (hNe : ∀ p, c (p+8) ≠ c p) (hD2 : ∀ p, w p = w (p+3) → w (p+1) ≠ w (p+4)) :
    ∃ j r, Valid j r ∧ fl (c j) (w r) ∈ T := by
  have R : ∀ k, k ≤ 3 → w k ≠ w (k+3) → w (k+1) ≠ w (k+4) →
      (∃ j r, Valid j r ∧ fl (c j) (w r) ∈ T) ∨ w (k+1) = w (k+5) := by
    intro k hk h1 h2
    by_cases hq : w (k+1) = w (k+5)
    · exact Or.inr hq
    · left
      rcases rstar S T c w hstep hN hT1 hT2 hstar k h1 h2 hq with h | h | h | h
      · exact ⟨k+4, k+1, by unfold Valid; omega, h⟩
      · exact ⟨k+3, k+1, by unfold Valid; omega, h⟩
      · exact ⟨k+1, k+3, by unfold Valid; omega, h⟩
      · exact ⟨k+5, k+1, by unfold Valid; omega, h⟩
  have L : ∀ m, m ≤ 3 → w (m+1) ≠ w (m+4) → w (m+2) ≠ w (m+5) →
      (∃ j r, Valid j r ∧ fl (c j) (w r) ∈ T) ∨ w m = w (m+4) := by
    intro m hm h1 h2
    by_cases hq : w m = w (m+4)
    · exact Or.inr hq
    · left
      rcases lstar S T c w hstep hN hT1 hT2 hstar m h1 h2 hq with h | h | h | h
      · exact ⟨m+2, m+4, by unfold Valid; omega, h⟩
      · exact ⟨m+3, m+4, by unfold Valid; omega, h⟩
      · exact ⟨m+5, m+2, by unfold Valid; omega, h⟩
      · exact ⟨m+1, m+4, by unfold Valid; omega, h⟩
  -- consequences of the equalities produced by R and L
  have Z01 : w 0 ≠ w 3 → w 1 ≠ w 4 → ∃ j r, Valid j r ∧ fl (c j) (w r) ∈ T := by
    intro h0 h1
    rcases R 0 (by omega) h0 h1 with g | e1
    · exact g
    have h2 : w 2 ≠ w 5 := by rw [← e1]; exact hT1 1 |>.symm
    rcases R 1 (by omega) h1 h2 with g | e2
    · exact g
    have h3 : w 3 ≠ w 6 := by rw [← e2]; exact hT1 2 |>.symm
    rcases R 2 (by omega) h2 h3 with g | e3
    · exact g
    have h4 : w 4 ≠ w 7 := by rw [← e3]; exact hT1 3 |>.symm
    rcases R 3 (by omega) h3 h4 with g | e4
    · exact g
    exfalso
    apply hNe 1
    have c2 : c 2 = fl (c 1) (w 1) := hstep 1
    have c3 : c 3 = fl (c 2) (w 2) := hstep 2
    have c4 : c 4 = fl (c 3) (w 3) := hstep 3
    have c5 : c 5 = fl (c 4) (w 4) := hstep 4
    have c6 : c 6 = fl (c 5) (w 5) := hstep 5
    have c7 : c 7 = fl (c 6) (w 6) := hstep 6
    have c8 : c 8 = fl (c 7) (w 7) := hstep 7
    have c9 : c 9 = fl (c 8) (w 8) := hstep 8
    show c 9 = c 1
    rw [c9, c8, c7, c6, c5, c4, c3, c2, ← e1, ← e2, ← e3, ← e4]
    simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left, symmDiff_self, bot_symmDiff]
  have Z12 : w 1 ≠ w 4 → w 2 ≠ w 5 → ∃ j r, Valid j r ∧ fl (c j) (w r) ∈ T := by
    intro h1 h2
    rcases L 0 (by omega) h1 h2 with g | e
    · exact g
    exact Z01 (by rw [e]; exact hT1 3 |>.symm) h1
  have Z23 : w 2 ≠ w 5 → w 3 ≠ w 6 → ∃ j r, Valid j r ∧ fl (c j) (w r) ∈ T := by
    intro h1 h2
    rcases L 1 (by omega) h1 h2 with g | e
    · exact g
    exact Z12 (by rw [e]; exact hT1 4 |>.symm) h1
  have Z34 : w 3 ≠ w 6 → w 4 ≠ w 7 → ∃ j r, Valid j r ∧ fl (c j) (w r) ∈ T := by
    intro h1 h2
    rcases L 2 (by omega) h1 h2 with g | e
    · exact g
    exact Z23 (by rw [e]; exact hT1 5 |>.symm) h1
  have Z45 : w 4 ≠ w 7 → w 5 ≠ w 8 → ∃ j r, Valid j r ∧ fl (c j) (w r) ∈ T := by
    intro h1 h2
    rcases L 3 (by omega) h1 h2 with g | e
    · exact g
    exact Z34 (by rw [e]; exact hT1 6 |>.symm) h1
  by_cases d0 : w 0 = w 3
  · have d1 : w 1 ≠ w 4 := hD2 0 d0
    by_cases d2 : w 2 = w 5
    · have d3 : w 3 ≠ w 6 := hD2 2 d2
      by_cases d4 : w 4 = w 7
      · rcases astar S T c w hstep hN hT1 hT2 hstar 0 (hNe 0) d0 d2 d4 d1 d3 with h | h | h | h
        · exact ⟨2, 4, by unfold Valid; omega, h⟩
        · exact ⟨1, 4, by unfold Valid; omega, h⟩
        · exact ⟨3, 4, by unfold Valid; omega, h⟩
        · exact ⟨7, 3, by unfold Valid; omega, h⟩
      · exact Z34 d3 d4
    · exact Z12 d1 d2
  · by_cases d1 : w 1 = w 4
    · have d2 : w 2 ≠ w 5 := hD2 1 d1
      by_cases d3 : w 3 = w 6
      · have d4 : w 4 ≠ w 7 := hD2 3 d3
        by_cases d5 : w 5 = w 8
        · rcases astar S T c w hstep hN hT1 hT2 hstar 1 (hNe 1) d1 d3 d5 d2 d4 with h | h | h | h
          · exact ⟨3, 5, by unfold Valid; omega, h⟩
          · exact ⟨2, 5, by unfold Valid; omega, h⟩
          · exact ⟨4, 5, by unfold Valid; omega, h⟩
          · exact ⟨8, 4, by unfold Valid; omega, h⟩
        · exact Z45 d4 d5
      · exact Z23 d2 d3
    · exact Z01 d0 d1

end W

end CoilP

namespace CoilP

open Finset

variable {n : ℕ}

theorem sum_two {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ) (a b : α)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (heq : ∀ z ∈ s, z ≠ a → z ≠ b → f z = g z) :
    ∑ z ∈ s, f z + g a + g b = ∑ z ∈ s, g z + f a + f b := by
  have hb' : b ∈ s.erase a := mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := add_sum_erase s f ha
  have h2 := add_sum_erase (s.erase a) f hb'
  have h3 := add_sum_erase s g ha
  have h4 := add_sum_erase (s.erase a) g hb'
  have h5 : ∑ z ∈ (s.erase a).erase b, f z = ∑ z ∈ (s.erase a).erase b, g z := by
    apply sum_congr rfl
    intro z hz
    rw [mem_erase, mem_erase] at hz
    exact heq z hz.2.2 hz.2.1 hz.1
  omega

theorem sum_one {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ) (a : α)
    (ha : a ∈ s) (heq : ∀ z ∈ s, z ≠ a → f z = g z) :
    ∑ z ∈ s, f z + g a = ∑ z ∈ s, g z + f a := by
  have h1 := add_sum_erase s f ha
  have h3 := add_sum_erase s g ha
  have h5 : ∑ z ∈ s.erase a, f z = ∑ z ∈ s.erase a, g z := by
    apply sum_congr rfl
    intro z hz
    rw [mem_erase] at hz
    exact heq z hz.2 hz.1
  omega

section LP

variable (K R B : Finset (Finset (Fin n)))

def Feas (p : Finset (Fin n) → Finset (Fin n) → ℕ) : Prop :=
  (∀ A x, p A x ≠ 0 → x ∈ K ∧ ∃ c, x = fl A c) ∧
  (∀ A ∈ R ∪ B, ∑ x ∈ K, p A x = n) ∧
  (∀ x ∈ K, ∑ A ∈ R, p A x = ∑ A ∈ B, p A x)

def cost (p : Finset (Fin n) → Finset (Fin n) → ℕ) : ℕ := ∑ A ∈ R ∪ B, ∑ x ∈ K, (p A x) ^ 2

/-- move one unit from `x` to `y` -/
def mv (g : Finset (Fin n) → ℕ) (x y z : Finset (Fin n)) : ℕ :=
  if z = x then g z - 1 else if z = y then g z + 1 else g z

theorem mv_sum (g : Finset (Fin n) → ℕ) (φ : ℕ → ℕ) (x y : Finset (Fin n)) (hx : x ∈ K) (hy : y ∈ K)
    (hxy : x ≠ y) :
    ∑ z ∈ K, φ (mv g x y z) + φ (g x) + φ (g y) = ∑ z ∈ K, φ (g z) + φ (g x - 1) + φ (g y + 1) := by
  have := sum_two K (fun z => φ (mv g x y z)) (fun z => φ (g z)) x y hx hy hxy (by
    intro z _ h1 h2; simp [mv, h1, h2])
  simp only [mv, ite_eq_right hxy.symm] at this
  exact this

theorem move_le (p : Finset (Fin n) → Finset (Fin n) → ℕ) (hp : Feas K R B p)
    (hmin : ∀ p', Feas K R B p' → cost K R B p ≤ cost K R B p') (hdisj : Disjoint R B)
    (A : Finset (Fin n)) (hA : A ∈ R) (B' : Finset (Fin n)) (hB : B' ∈ B)
    (x y : Finset (Fin n)) (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (hr : 1 ≤ p A x) (hs : 1 ≤ p B' x) (hyA : ∃ c, y = fl A c) (hyB : ∃ c, y = fl B' c) :
    p A x + p B' x ≤ p A y + p B' y + 2 := by
  have hAB : A ≠ B' := by
    rintro rfl; exact Finset.disjoint_left.1 hdisj hA hB
  have hBR : B' ∉ R := fun h => Finset.disjoint_left.1 hdisj h hB
  have hAB' : A ∉ B := fun h => Finset.disjoint_left.1 hdisj hA h
  let p' : Finset (Fin n) → Finset (Fin n) → ℕ :=
    fun C z => if C = A ∨ C = B' then mv (p C) x y z else p C z
  have hpA : ∀ z, p' A z = mv (p A) x y z := fun z => by simp [p']
  have hpB : ∀ z, p' B' z = mv (p B') x y z := fun z => by simp [p']
  have hpo : ∀ C z, C ≠ A → C ≠ B' → p' C z = p C z := fun C z h1 h2 => by simp [p', h1, h2]
  -- row sums of moved rows
  have rowsum : ∀ C, 1 ≤ p C x → ∑ z ∈ K, mv (p C) x y z = ∑ z ∈ K, p C z := by
    intro C hC
    have := mv_sum K (p C) id x y hx hy hxy
    simp only [id] at this
    omega
  have rowsq : ∀ C, 1 ≤ p C x →
      ∑ z ∈ K, (mv (p C) x y z) ^ 2 + 2 * p C x = ∑ z ∈ K, (p C z) ^ 2 + 2 * p C y + 2 := by
    intro C hC
    have := mv_sum K (p C) (fun t => t ^ 2) x y hx hy hxy
    obtain ⟨u, hu⟩ : ∃ u, p C x = u + 1 := ⟨p C x - 1, by omega⟩
    rw [hu] at this ⊢
    have e1 : u + 1 - 1 = u := by omega
    rw [e1] at this
    have e2 : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
    have e3 : (p C y + 1) ^ 2 = (p C y) ^ 2 + 2 * p C y + 1 := by ring
    rw [e2, e3] at this
    omega
  have hfeas : Feas K R B p' := by
    refine ⟨?_, ?_, ?_⟩
    · intro C z hz
      by_cases hC : C = A ∨ C = B'
      · have hz' : mv (p C) x y z ≠ 0 := by simpa [p', hC] using hz
        unfold mv at hz'
        by_cases h1 : z = x
        · rw [ite_eq_left h1] at hz'
          exact hp.1 C z (by omega)
        · rw [ite_eq_right h1] at hz'
          by_cases h2 : z = y
          · subst h2
            refine ⟨hy, ?_⟩
            rcases hC with rfl | rfl
            · exact hyA
            · exact hyB
          · rw [ite_eq_right h2] at hz'
            exact hp.1 C z hz'
      · have : p' C z = p C z := by simp [p', hC]
        rw [this] at hz
        exact hp.1 C z hz
    · intro C hC
      by_cases h1 : C = A
      · subst h1; simp only [hpA]; rw [rowsum _ hr]; exact hp.2.1 _ hC
      · by_cases h2 : C = B'
        · subst h2; simp only [hpB]; rw [rowsum _ hs]; exact hp.2.1 _ hC
        · rw [show ∑ z ∈ K, p' C z = ∑ z ∈ K, p C z from sum_congr rfl (fun z _ => hpo C z h1 h2)]
          exact hp.2.1 _ hC
    · intro z hz
      have hR := sum_one R (fun C => p' C z) (fun C => p C z) A hA (by
        intro C hC h1; exact hpo C z h1 (fun h => hBR (h ▸ hC)))
      have hBs := sum_one B (fun C => p' C z) (fun C => p C z) B' hB (by
        intro C hC h1; exact hpo C z (fun h => hAB' (h ▸ hC)) h1)
      have hbal := hp.2.2 z hz
      simp only [hpA, hpB] at hR hBs
      unfold mv at hR hBs
      by_cases h1 : z = x
      · subst h1; rw [ite_eq_left rfl] at hR hBs; omega
      · by_cases h2 : z = y
        · subst h2; rw [ite_eq_right h1, ite_eq_left rfl] at hR hBs; omega
        · rw [ite_eq_right h1, ite_eq_right h2] at hR hBs; omega
  have hc := hmin p' hfeas
  have hA' : A ∈ R ∪ B := mem_union_left _ hA
  have hB'' : B' ∈ R ∪ B := mem_union_right _ hB
  have hcost := sum_two (R ∪ B) (fun C => ∑ z ∈ K, (p' C z) ^ 2) (fun C => ∑ z ∈ K, (p C z) ^ 2)
    A B' hA' hB'' hAB (by
      intro C _ h1 h2
      exact sum_congr rfl (fun z _ => by rw [hpo C z h1 h2]))
  simp only [hpA, hpB] at hcost
  have r1 := rowsq A hr
  have r2 := rowsq B' hs
  unfold cost at hc
  omega

theorem reidx (p : Finset (Fin n) → Finset (Fin n) → ℕ) (hp1 : ∀ A x, p A x ≠ 0 → x ∈ K ∧ ∃ c, x = fl A c)
    (Rs : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    ∑ A ∈ Rs, p A x = ∑ a ∈ univ.filter (fun a => fl x a ∈ Rs), p (fl x a) x := by
  rw [← sum_image (f := fun A => p A x) (fl_injective x).injOn]
  symm
  apply sum_subset
  · intro A hA
    rw [mem_image] at hA
    obtain ⟨a, ha, rfl⟩ := hA
    exact (mem_filter.1 ha).2
  · intro A hA hA'
    by_contra h
    obtain ⟨_, c, hc⟩ := hp1 A x h
    apply hA'
    rw [mem_image]
    have e : fl x c = A := fl_eq_iff.mpr hc
    exact ⟨c, mem_filter.2 ⟨mem_univ _, by rw [e]; exact hA⟩, e⟩

theorem row_le (p : Finset (Fin n) → Finset (Fin n) → ℕ) (hp : Feas K R B p) (A : Finset (Fin n))
    (hA : A ∈ R ∪ B) (z : Finset (Fin n)) (hz : z ∈ K) : p A z ≤ n := by
  calc p A z ≤ ∑ z ∈ K, p A z := single_le_sum (f := fun z => p A z) (fun _ _ => Nat.zero_le _) hz
    _ = n := hp.2.1 A hA

theorem nbr_sum_le (p : Finset (Fin n) → Finset (Fin n) → ℕ) (hp : Feas K R B p) (A : Finset (Fin n))
    (hA : A ∈ R ∪ B) (Ba : Finset (Fin n)) : ∑ b ∈ Ba, p A (fl A b) ≤ n := by
  calc ∑ b ∈ Ba, p A (fl A b) ≤ ∑ b ∈ univ, p A (fl A b) := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ z ∈ univ.image (fl A), p A z := (sum_image (f := fun z => p A z) (fl_injective A).injOn).symm
    _ ≤ ∑ z ∈ K, p A z := by
      apply sum_le_sum_of_ne_zero
      intro z _ hz
      exact (hp.1 A z hz).1
    _ = n := hp.2.1 A hA

theorem site_bound (F : Finset (Fin n) → Finset (Fin n)) (d : ℕ) (hF : ∀ A, (F A).card ≤ d)
    (hsq : ∀ x ∈ K, ∀ a b, fl x a ∈ R → fl x b ∈ B → b ∉ F (fl x a) → a ∉ F (fl x b) →
      fl (fl x a) b ∈ K)
    (p : Finset (Fin n) → Finset (Fin n) → ℕ) (hp : Feas K R B p)
    (hmin : ∀ p', Feas K R B p' → cost K R B p ≤ cost K R B p') (hdisj : Disjoint R B)
    (x : Finset (Fin n)) (hx : x ∈ K) : ∑ A ∈ R, p A x ≤ 2 * n * (d + 2) := by
  set Ra := univ.filter (fun a => fl x a ∈ R) with hRa
  set Ba := univ.filter (fun b => fl x b ∈ B) with hBa
  have eR := reidx K p hp.1 R x
  have eB := reidx K p hp.1 B x
  have bal := hp.2.2 x hx
  rw [← hRa] at eR
  rw [← hBa] at eB
  set LR := ∑ A ∈ R, p A x
  -- pointwise inequality
  have pw : ∀ a ∈ Ra, ∀ b ∈ Ba, p (fl x a) x * p (fl x b) x ≤
      (if b ∈ F (fl x a) then n * p (fl x a) x else 0) +
      (if a ∈ F (fl x b) then n * p (fl x b) x else 0) +
      (p (fl x a) x * (p (fl x a) (fl (fl x a) b) + 1) +
       p (fl x b) x * (p (fl x b) (fl (fl x b) a) + 1)) := by
    intro a ha b hb
    have hA : fl x a ∈ R := (mem_filter.1 ha).2
    have hB : fl x b ∈ B := (mem_filter.1 hb).2
    have hrn : p (fl x a) x ≤ n := row_le K R B p hp _ (mem_union_left _ hA) x hx
    have hsn : p (fl x b) x ≤ n := row_le K R B p hp _ (mem_union_right _ hB) x hx
    by_cases h1 : b ∈ F (fl x a)
    · rw [ite_eq_left h1]
      have : p (fl x a) x * p (fl x b) x ≤ n * p (fl x a) x := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hsn
      omega
    by_cases h2 : a ∈ F (fl x b)
    · rw [ite_eq_left h2]
      have : p (fl x a) x * p (fl x b) x ≤ n * p (fl x b) x := Nat.mul_le_mul_right _ hrn
      omega
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hr : p (fl x a) x = 0
    · rw [hr]; simp
    by_cases hs : p (fl x b) x = 0
    · rw [hs]; simp
    have hyK := hsq x hx a b hA hB h1 h2
    have hab : a ≠ b := by
      rintro rfl
      exact Finset.disjoint_left.1 hdisj hA hB
    have hxy : x ≠ fl (fl x a) b := by
      intro h
      apply hab
      have : fl x a = fl x b := by
        have := congrArg (fun t => fl t b) h
        simpa using this.symm
      exact fl_inj this
    have hmv := move_le K R B p hp hmin hdisj (fl x a) hA (fl x b) hB x _ hx hyK hxy
      (by omega) (by omega) ⟨b, rfl⟩ ⟨a, fl_comm x a b⟩
    rw [fl_comm x b a]
    set r := p (fl x a) x
    set s := p (fl x b) x
    set u := p (fl x a) (fl (fl x a) b)
    set v := p (fl x b) (fl (fl x a) b)
    rcases le_or_gt s (u + 1) with h | h
    · have : r * s ≤ r * (u + 1) := Nat.mul_le_mul_left _ h
      omega
    · have h' : r ≤ v + 1 := by omega
      have : r * s ≤ s * (v + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h'
      omega
  have hprod : LR * LR ≤ 2 * LR * (n * (d + 2)) := by
    have e1 : LR * LR = ∑ a ∈ Ra, ∑ b ∈ Ba, p (fl x a) x * p (fl x b) x := by
      have : LR * LR = (∑ a ∈ Ra, p (fl x a) x) * (∑ b ∈ Ba, p (fl x b) x) := by
        rw [← eR, ← eB, ← bal]
      rw [this]
      exact sum_mul_sum _ _ _ _
    rw [e1]
    refine le_trans (sum_le_sum fun a ha => sum_le_sum fun b hb => pw a ha b hb) ?_
    simp only [sum_add_distrib]
    -- four sums
    have s1 : ∑ a ∈ Ra, ∑ b ∈ Ba, (if b ∈ F (fl x a) then n * p (fl x a) x else 0) ≤
        ∑ a ∈ Ra, d * (n * p (fl x a) x) := by
      apply sum_le_sum; intro a _
      rw [← sum_filter]
      calc ∑ b ∈ Ba.filter (fun b => b ∈ F (fl x a)), n * p (fl x a) x
          ≤ ∑ b ∈ F (fl x a), n * p (fl x a) x := sum_le_sum_of_subset (fun b hb => (mem_filter.1 hb).2)
        _ = (F (fl x a)).card * (n * p (fl x a) x) := by rw [sum_const, smul_eq_mul]
        _ ≤ d * (n * p (fl x a) x) := Nat.mul_le_mul_right _ (hF _)
    have s2 : ∑ a ∈ Ra, ∑ b ∈ Ba, (if a ∈ F (fl x b) then n * p (fl x b) x else 0) ≤
        ∑ b ∈ Ba, d * (n * p (fl x b) x) := by
      rw [sum_comm]
      apply sum_le_sum; intro b _
      rw [← sum_filter]
      calc ∑ a ∈ Ra.filter (fun a => a ∈ F (fl x b)), n * p (fl x b) x
          ≤ ∑ a ∈ F (fl x b), n * p (fl x b) x := sum_le_sum_of_subset (fun a ha => (mem_filter.1 ha).2)
        _ = (F (fl x b)).card * (n * p (fl x b) x) := by rw [sum_const, smul_eq_mul]
        _ ≤ d * (n * p (fl x b) x) := Nat.mul_le_mul_right _ (hF _)
    have hcardB : Ba.card ≤ n := by
      calc Ba.card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
        _ = n := by simp
    have hcardR : Ra.card ≤ n := by
      calc Ra.card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
        _ = n := by simp
    have s3 : ∑ a ∈ Ra, ∑ b ∈ Ba, p (fl x a) x * (p (fl x a) (fl (fl x a) b) + 1) ≤
        ∑ a ∈ Ra, p (fl x a) x * (2 * n) := by
      apply sum_le_sum; intro a ha
      rw [← mul_sum]
      apply Nat.mul_le_mul_left
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      have := nbr_sum_le K R B p hp (fl x a) (mem_union_left _ (mem_filter.1 ha).2) Ba
      omega
    have s4 : ∑ a ∈ Ra, ∑ b ∈ Ba, p (fl x b) x * (p (fl x b) (fl (fl x b) a) + 1) ≤
        ∑ b ∈ Ba, p (fl x b) x * (2 * n) := by
      rw [sum_comm]
      apply sum_le_sum; intro b hb
      rw [← mul_sum]
      apply Nat.mul_le_mul_left
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      have := nbr_sum_le K R B p hp (fl x b) (mem_union_right _ (mem_filter.1 hb).2) Ra
      omega
    have t1 : ∑ a ∈ Ra, d * (n * p (fl x a) x) = d * n * LR := by
      rw [eR, mul_sum]; apply sum_congr rfl; intro a _; ring
    have t2 : ∑ b ∈ Ba, d * (n * p (fl x b) x) = d * n * LR := by
      rw [show LR = ∑ A ∈ B, p A x from bal, eB, mul_sum]; apply sum_congr rfl; intro a _; ring
    have t3 : ∑ a ∈ Ra, p (fl x a) x * (2 * n) = 2 * n * LR := by
      rw [eR, mul_sum]; apply sum_congr rfl; intro a _; ring
    have t4 : ∑ b ∈ Ba, p (fl x b) x * (2 * n) = 2 * n * LR := by
      rw [show LR = ∑ A ∈ B, p A x from bal, eB, mul_sum]; apply sum_congr rfl; intro a _; ring
    have : 2 * LR * (n * (d + 2)) = d * n * LR + d * n * LR + (2 * n * LR + 2 * n * LR) := by ring
    rw [this]
    have := add_le_add (add_le_add s1 s2) (add_le_add s3 s4)
    rw [t1, t2, t3, t4] at this
    exact this
  rcases Nat.eq_zero_or_pos LR with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have : LR ≤ 2 * (n * (d + 2)) := by
      have h2 : LR * LR ≤ LR * (2 * (n * (d + 2))) := by
        calc LR * LR ≤ 2 * LR * (n * (d + 2)) := hprod
          _ = LR * (2 * (n * (d + 2))) := by ring
      exact Nat.le_of_mul_le_mul_left h2 hpos
    calc LR ≤ 2 * (n * (d + 2)) := this
      _ = 2 * n * (d + 2) := by ring

theorem lp_bound (F : Finset (Fin n) → Finset (Fin n)) (d : ℕ) (hF : ∀ A, (F A).card ≤ d)
    (hsq : ∀ x ∈ K, ∀ a b, fl x a ∈ R → fl x b ∈ B → b ∉ F (fl x a) → a ∉ F (fl x b) →
      fl (fl x a) b ∈ K)
    (hdisj : Disjoint R B) (hn : 0 < n) (hfeas : ∃ p, Feas K R B p) :
    R.card ≤ 2 * (d + 2) * K.card := by
  classical
  have hex : ∃ k, ∃ p, Feas K R B p ∧ cost K R B p = k := by
    obtain ⟨p, hp⟩ := hfeas; exact ⟨_, p, hp, rfl⟩
  obtain ⟨p, hp, hpc⟩ := Nat.find_spec hex
  have hmin : ∀ p', Feas K R B p' → cost K R B p ≤ cost K R B p' := by
    intro p' hp'
    rw [hpc]
    exact Nat.find_min' hex ⟨p', hp', rfl⟩
  have h1 : n * R.card = ∑ x ∈ K, ∑ A ∈ R, p A x := by
    rw [sum_comm]
    rw [show n * R.card = ∑ A ∈ R, n by rw [sum_const, smul_eq_mul, mul_comm]]
    exact sum_congr rfl (fun A hA => (hp.2.1 A (mem_union_left _ hA)).symm)
  have h2 : ∑ x ∈ K, ∑ A ∈ R, p A x ≤ ∑ x ∈ K, 2 * n * (d + 2) :=
    sum_le_sum (fun x hx => site_bound K R B F d hF hsq p hp hmin hdisj x hx)
  rw [sum_const, smul_eq_mul] at h2
  have h3 : n * R.card ≤ n * (2 * (d + 2) * K.card) := by
    calc n * R.card ≤ K.card * (2 * n * (d + 2)) := h1 ▸ h2
      _ = n * (2 * (d + 2) * K.card) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hn

end LP

end CoilP

namespace CoilP

open Finset

variable {n : ℕ}

/-- fibre counting helper -/
theorem fiber_sum {α β : Type*} [DecidableEq α] [DecidableEq β] (M : Finset α) (g : α → β)
    (h : α → Prop) [DecidablePred h] :
    ∑ A ∈ M.image g, (M.filter (fun t => g t = A ∧ h t)).card = (M.filter h).card := by
  rw [card_eq_sum_card_fiberwise (f := g) (s := M.filter h) (t := M.image g)]
  · apply sum_congr rfl
    intro A _
    congr 1
    ext t; simp only [mem_filter]; tauto
  · intro t ht
    exact mem_image_of_mem g (mem_filter.1 ht).1

section Init

variable (K : Finset (Finset (Fin n)))
  (M : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)))

def p0 (A x : Finset (Fin n)) : ℕ :=
  n * (M.filter (fun t => (t.1 = A ∨ t.2.1 = A) ∧ t.2.2 = x)).card

theorem init_feas
    (hm1 : ∀ t ∈ M, t.2.2 ∈ K ∧ (∃ c, t.2.2 = fl t.1 c) ∧ (∃ c, t.2.2 = fl t.2.1 c))
    (hinj1 : ∀ t ∈ M, ∀ t' ∈ M, t.1 = t'.1 → t = t')
    (hinj2 : ∀ t ∈ M, ∀ t' ∈ M, t.2.1 = t'.2.1 → t = t')
    (hdisj : ∀ t ∈ M, ∀ t' ∈ M, t.1 ≠ t'.2.1) :
    Feas K (M.image (·.1)) (M.image (·.2.1)) (p0 M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A x hA
    unfold p0 at hA
    have hpos : (M.filter (fun t => (t.1 = A ∨ t.2.1 = A) ∧ t.2.2 = x)).Nonempty := by
      rw [← card_pos]; apply Nat.pos_of_ne_zero; intro h; rw [h] at hA; simp at hA
    obtain ⟨t, ht⟩ := hpos
    rw [mem_filter] at ht
    obtain ⟨htM, hA', rfl⟩ := ht
    obtain ⟨hK, ⟨c1, h1⟩, ⟨c2, h2⟩⟩ := hm1 t htM
    refine ⟨hK, ?_⟩
    rcases hA' with rfl | rfl
    · exact ⟨c1, h1⟩
    · exact ⟨c2, h2⟩
  · intro A hA
    have hone : (M.filter (fun t => t.1 = A ∨ t.2.1 = A)).card = 1 := by
      rw [card_eq_one]
      rcases mem_union.1 hA with h | h
      · obtain ⟨t0, ht0, rfl⟩ := mem_image.1 h
        refine ⟨t0, ?_⟩
        ext t; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨htM, h1 | h1⟩
          · exact hinj1 t htM t0 ht0 h1
          · exact absurd h1.symm (hdisj t0 ht0 t htM)
        · rintro rfl; exact ⟨ht0, Or.inl rfl⟩
      · obtain ⟨t0, ht0, rfl⟩ := mem_image.1 h
        refine ⟨t0, ?_⟩
        ext t; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨htM, h1 | h1⟩
          · exact absurd h1 (hdisj t htM t0 ht0)
          · exact hinj2 t htM t0 ht0 h1
        · rintro rfl; exact ⟨ht0, Or.inr rfl⟩
    unfold p0
    rw [← mul_sum]
    have := card_eq_sum_card_fiberwise (f := fun t => t.2.2)
      (s := M.filter (fun t => t.1 = A ∨ t.2.1 = A)) (t := K) (by
        intro t ht
        exact (hm1 t (mem_filter.1 (mem_coe.1 ht)).1).1)
    have hsum : ∑ x ∈ K, (M.filter (fun t => (t.1 = A ∨ t.2.1 = A) ∧ t.2.2 = x)).card = 1 := by
      rw [hone] at this
      rw [this]
      apply sum_congr rfl
      intro x _
      congr 1
      ext t; simp only [mem_filter]; tauto
    rw [hsum, mul_one]
  · intro x _
    unfold p0
    rw [← mul_sum, ← mul_sum]
    congr 1
    have e1 : ∑ A ∈ M.image (·.1), (M.filter (fun t => (t.1 = A ∨ t.2.1 = A) ∧ t.2.2 = x)).card
        = ∑ A ∈ M.image (·.1), (M.filter (fun t => t.1 = A ∧ t.2.2 = x)).card := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨t0, ht0, rfl⟩ := mem_image.1 hA
      congr 1
      apply filter_congr
      intro t ht
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd h1.symm (hdisj t0 ht0 t ht)
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
    have e2 : ∑ A ∈ M.image (·.2.1), (M.filter (fun t => (t.1 = A ∨ t.2.1 = A) ∧ t.2.2 = x)).card
        = ∑ A ∈ M.image (·.2.1), (M.filter (fun t => t.2.1 = A ∧ t.2.2 = x)).card := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨t0, ht0, rfl⟩ := mem_image.1 hA
      congr 1
      apply filter_congr
      intro t ht
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 (hdisj t ht t0 ht0)
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    rw [e1, e2, fiber_sum M (·.1) (fun t => t.2.2 = x), fiber_sum M (·.2.1) (fun t => t.2.2 = x)]

end Init

/-- the parity colouring splits every pair of distinct types in half -/
theorem parity_half (τ1 τ2 : Finset (Fin n)) (h : τ1 ≠ τ2) :
    2 * (univ.filter (fun Rs : Finset (Fin n) => (τ1 ∩ Rs).card % 2 ≠ (τ2 ∩ Rs).card % 2)).card
      = 2 ^ n := by
  have key : ∀ (τ Rs : Finset (Fin n)) (δ : Fin n),
      (τ ∩ fl Rs δ).card % 2 = if δ ∈ τ then ((τ ∩ Rs).card + 1) % 2 else (τ ∩ Rs).card % 2 := by
    intro τ Rs δ
    by_cases hδ : δ ∈ τ
    · rw [ite_eq_left hδ]
      by_cases hR : δ ∈ Rs
      · have e : τ ∩ fl Rs δ = (τ ∩ Rs).erase δ := by
          ext z; simp only [mem_inter, mem_fl, mem_erase]
          by_cases hz : z = δ
          · subst hz; simp [hδ, hR]
          · simp [hz]
        have hm : δ ∈ τ ∩ Rs := mem_inter.2 ⟨hδ, hR⟩
        have hc := card_erase_of_mem hm
        have hp := card_pos.2 ⟨δ, hm⟩
        rw [e, hc]; omega
      · have e : τ ∩ fl Rs δ = insert δ (τ ∩ Rs) := by
          ext z; simp only [mem_inter, mem_fl, mem_insert]
          by_cases hz : z = δ
          · subst hz; simp [hδ, hR]
          · simp [hz]
        have hm : δ ∉ τ ∩ Rs := fun h' => hR (mem_inter.1 h').2
        rw [e, card_insert_of_notMem hm]
    · rw [ite_eq_right hδ]
      have e : τ ∩ fl Rs δ = τ ∩ Rs := by
        ext z; simp only [mem_inter, mem_fl]
        by_cases hz : z = δ
        · subst hz; simp [hδ]
        · simp [hz]
      rw [e]
  obtain ⟨δ, hδ⟩ : ∃ δ, (δ ∈ τ1 ∧ δ ∉ τ2) ∨ (δ ∈ τ2 ∧ δ ∉ τ1) := by
    by_contra hc
    push Not at hc
    apply h; ext z
    have := hc z
    tauto
  set P : Finset (Fin n) → Prop := fun Rs => (τ1 ∩ Rs).card % 2 ≠ (τ2 ∩ Rs).card % 2 with hP
  have flip : ∀ Rs, P (fl Rs δ) ↔ ¬ P Rs := by
    intro Rs
    simp only [hP, key]
    rcases hδ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_right h2]; constructor <;> intro h' <;> omega
    · rw [ite_eq_right h2, ite_eq_left h1]; constructor <;> intro h' <;> omega
  have himg : (univ.filter (fun Rs => ¬ P Rs)) = (univ.filter P).image (fun Rs => fl Rs δ) := by
    ext Rs
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hR
      exact ⟨fl Rs δ, (flip Rs).2 hR, fl_fl Rs δ⟩
    · rintro ⟨Rs', hR', rfl⟩
      rw [flip, not_not]; exact hR'
  have hc1 : (univ.filter (fun Rs => ¬ P Rs)).card = (univ.filter P).card := by
    rw [himg]
    exact card_image_of_injective _ (fun a b hab => fl_inj_left hab)
  have hc2 := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n)))) P
  rw [hc1, card_univ, Fintype.card_finset, Fintype.card_fin] at hc2
  show 2 * (univ.filter P).card = 2 ^ n
  omega

/-- majority lemma -/
theorem majority {ι β : Type*} [DecidableEq ι] [DecidableEq β] (Dx : Finset ι) (ty : ι → β)
    (G : ι → Finset ι) (d : ℕ) (hG : ∀ a, (G a).card ≤ d)
    (h : ∀ a ∈ Dx, ∀ b ∈ Dx, ty a ≠ ty b → b ∈ G a ∨ a ∈ G b) (hne : Dx.Nonempty) :
    ∃ a0 ∈ Dx, (Dx.filter (fun b => ty b ≠ ty a0)).card ≤ 2 * d := by
  obtain ⟨a0, ha0, hmax⟩ := exists_max_image Dx (fun a => (Dx.filter (fun b => ty b = ty a)).card) hne
  refine ⟨a0, ha0, ?_⟩
  set m := Dx.card
  have hsplit : ∀ a, (Dx.filter (fun b => ty b = ty a)).card + (Dx.filter (fun b => ty b ≠ ty a)).card
      = m := fun a => card_filter_add_card_filter_not _
  have hlow : ∀ a ∈ Dx, (Dx.filter (fun b => ty b ≠ ty a0)).card ≤
      (Dx.filter (fun b => ty b ≠ ty a)).card := by
    intro a ha
    have h0 : (Dx.filter (fun b => ty b = ty a)).card ≤ (Dx.filter (fun b => ty b = ty a0)).card :=
      hmax a ha
    have h1 := hsplit a
    have h2 := hsplit a0
    omega
  have hup : ∀ a ∈ Dx, (Dx.filter (fun b => ty b ≠ ty a)).card ≤
      (Dx.filter (fun b => b ∈ G a)).card + (Dx.filter (fun b => a ∈ G b)).card := by
    intro a ha
    calc (Dx.filter (fun b => ty b ≠ ty a)).card
        ≤ (Dx.filter (fun b => b ∈ G a) ∪ Dx.filter (fun b => a ∈ G b)).card := by
          apply card_le_card
          intro b hb
          rw [mem_filter] at hb
          rw [mem_union, mem_filter, mem_filter]
          rcases h a ha b hb.1 (fun e => hb.2 e.symm) with h1 | h1
          · exact Or.inl ⟨hb.1, h1⟩
          · exact Or.inr ⟨hb.1, h1⟩
      _ ≤ _ := card_union_le _ _
  have hA : ∀ a, (Dx.filter (fun b => b ∈ G a)).card ≤ d := fun a =>
    le_trans (card_le_card (fun b hb => (mem_filter.1 hb).2)) (hG a)
  have hsumB : ∑ a ∈ Dx, (Dx.filter (fun b => a ∈ G b)).card =
      ∑ b ∈ Dx, (Dx.filter (fun a => a ∈ G b)).card := by
    simp only [card_filter]
    exact sum_comm
  have total : m * (Dx.filter (fun b => ty b ≠ ty a0)).card ≤ m * (2 * d) := by
    calc m * (Dx.filter (fun b => ty b ≠ ty a0)).card
        = ∑ a ∈ Dx, (Dx.filter (fun b => ty b ≠ ty a0)).card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ Dx, ((Dx.filter (fun b => b ∈ G a)).card + (Dx.filter (fun b => a ∈ G b)).card) :=
          sum_le_sum (fun a ha => le_trans (hlow a ha) (hup a ha))
      _ = ∑ a ∈ Dx, (Dx.filter (fun b => b ∈ G a)).card +
            ∑ b ∈ Dx, (Dx.filter (fun a => a ∈ G b)).card := by rw [sum_add_distrib, hsumB]
      _ ≤ ∑ a ∈ Dx, d + ∑ b ∈ Dx, d := add_le_add (sum_le_sum fun a _ => hA a)
            (sum_le_sum fun a _ => hA a)
      _ = m * (2 * d) := by rw [sum_const, smul_eq_mul]; ring
  exact Nat.le_of_mul_le_mul_left total (card_pos.2 hne)

end CoilP

namespace CoilP

open Finset

variable {n : ℕ}

section Match

variable (K U : Finset (Finset (Fin n))) (typ : Finset (Fin n) → Finset (Fin n))

def Conf (A B : Finset (Fin n)) : Prop :=
  A ∈ U ∧ B ∈ U ∧ typ A ≠ typ B ∧ ∃ x ∈ K, ∃ a b, A = fl x a ∧ B = fl x b

def IsMatch (M : Finset (Finset (Fin n) × Finset (Fin n))) : Prop :=
  (∀ q ∈ M, Conf K U typ q.1 q.2) ∧
  (∀ q ∈ M, ∀ q' ∈ M, q ≠ q' → q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.1 ∧ q.2 ≠ q'.2)

theorem exists_good_colouring (M : Finset (Finset (Fin n) × Finset (Fin n)))
    (hM : ∀ q ∈ M, typ q.1 ≠ typ q.2) :
    ∃ Rs : Finset (Fin n), M.card ≤
      2 * (M.filter (fun q => (typ q.1 ∩ Rs).card % 2 ≠ (typ q.2 ∩ Rs).card % 2)).card := by
  by_contra hc
  push Not at hc
  have h1 : ∑ Rs : Finset (Fin n),
      2 * (M.filter (fun q => (typ q.1 ∩ Rs).card % 2 ≠ (typ q.2 ∩ Rs).card % 2)).card
      = M.card * 2 ^ n := by
    rw [← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    rw [show M.card * 2 ^ n = ∑ q ∈ M, 2 ^ n by rw [sum_const, smul_eq_mul]]
    apply sum_congr rfl
    intro q hq
    rw [← parity_half (typ q.1) (typ q.2) (hM q hq), card_filter]
  have h2 : ∑ Rs : Finset (Fin n),
      2 * (M.filter (fun q => (typ q.1 ∩ Rs).card % 2 ≠ (typ q.2 ∩ Rs).card % 2)).card
      < ∑ Rs : Finset (Fin n), M.card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun Rs _ => hc Rs)
  rw [h1, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul] at h2
  rw [mul_comm] at h2
  exact lt_irrefl _ h2

theorem matching_bound (F : Finset (Fin n) → Finset (Fin n)) (d : ℕ) (hF : ∀ A, (F A).card ≤ d)
    (hn : 0 < n)
    (hsq : ∀ x ∈ K, ∀ a b, fl x a ∈ U → fl x b ∈ U → typ (fl x a) ≠ typ (fl x b) →
      b ∉ F (fl x a) → a ∉ F (fl x b) → fl (fl x a) b ∈ K)
    (M : Finset (Finset (Fin n) × Finset (Fin n))) (hM : IsMatch K U typ M) :
    M.card ≤ 4 * (d + 2) * K.card := by
  classical
  obtain ⟨Rs, hRs⟩ := exists_good_colouring typ M (fun q hq => (hM.1 q hq).2.2.1)
  set par : Finset (Fin n) → ℕ := fun A => (typ A ∩ Rs).card % 2 with hpar
  set Mb := M.filter (fun q => (typ q.1 ∩ Rs).card % 2 ≠ (typ q.2 ∩ Rs).card % 2) with hMb
  have hpar01 : ∀ A, par A = 0 ∨ par A = 1 := fun A => by simp only [hpar]; omega
  have hbich : ∀ q ∈ Mb, par q.1 ≠ par q.2 := fun q hq => (mem_filter.1 hq).2
  have hMbM : ∀ q ∈ Mb, q ∈ M := fun q hq => (mem_filter.1 hq).1
  let site : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) := fun q =>
    if h : ∃ x ∈ K, ∃ a b, q.1 = fl x a ∧ q.2 = fl x b then h.choose else ∅
  have hsite : ∀ q ∈ M, site q ∈ K ∧ (∃ c, site q = fl q.1 c) ∧ (∃ c, site q = fl q.2 c) := by
    intro q hq
    have hex := (hM.1 q hq).2.2.2
    have e : site q = hex.choose := by simp only [site]; rw [dite_eq_left hex]
    obtain ⟨hK, a, b, ha, hb⟩ := hex.choose_spec
    rw [e]
    exact ⟨hK, ⟨a, fl_eq_iff.mp ha.symm⟩, ⟨b, fl_eq_iff.mp hb.symm⟩⟩
  let red : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) := fun q => if par q.1 = 1 then q.1 else q.2
  let blue : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) := fun q => if par q.1 = 1 then q.2 else q.1
  have hred : ∀ q ∈ Mb, par (red q) = 1 ∧ par (blue q) = 0 ∧ (red q = q.1 ∨ red q = q.2) ∧
      (blue q = q.1 ∨ blue q = q.2) := by
    intro q hq
    have h1 := hbich q hq
    have h2 := hpar01 q.1
    have h3 := hpar01 q.2
    by_cases h : par q.1 = 1
    · have er : red q = q.1 := ite_eq_left h
      have eb : blue q = q.2 := ite_eq_left h
      rw [er, eb]; exact ⟨h, by omega, Or.inl rfl, Or.inr rfl⟩
    · have er : red q = q.2 := ite_eq_right h
      have eb : blue q = q.1 := ite_eq_right h
      rw [er, eb]; exact ⟨by omega, by omega, Or.inr rfl, Or.inl rfl⟩
  have hsep : ∀ q ∈ Mb, ∀ q' ∈ Mb, ∀ A A', (A = q.1 ∨ A = q.2) → (A' = q'.1 ∨ A' = q'.2) → A = A' →
      q = q' := by
    intro q hq q' hq' A A' hA hA' e
    by_contra hne
    obtain ⟨n1, n2, n3, n4⟩ := hM.2 q (hMbM q hq) q' (hMbM q' hq') hne
    subst e
    rcases hA with rfl | rfl <;> rcases hA' with h | h
    · exact n1 h
    · exact n2 h
    · exact n3 h
    · exact n4 h
  let tr : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) × Finset (Fin n) × Finset (Fin n) :=
    fun q => (red q, blue q, site q)
  set M3 := Mb.image tr with hM3
  have hmem3 : ∀ t ∈ M3, ∃ q ∈ Mb, t = tr q := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.1 ht
    exact ⟨q, hq, rfl⟩
  have hinjtr : Set.InjOn tr Mb := by
    intro q hq q' hq' e
    have e1 : red q = red q' := congrArg Prod.fst e
    exact hsep q hq q' hq' _ _ (hred q hq).2.2.1 (hred q' hq').2.2.1 e1
  have hcard3 : M3.card = Mb.card := card_image_of_injOn hinjtr
  have hinj1 : ∀ t ∈ M3, ∀ t' ∈ M3, t.1 = t'.1 → t = t' := by
    intro t ht t' ht' e
    obtain ⟨q, hq, rfl⟩ := hmem3 t ht
    obtain ⟨q', hq', rfl⟩ := hmem3 t' ht'
    rw [hsep q hq q' hq' _ _ (hred q hq).2.2.1 (hred q' hq').2.2.1 e]
  have hinj2 : ∀ t ∈ M3, ∀ t' ∈ M3, t.2.1 = t'.2.1 → t = t' := by
    intro t ht t' ht' e
    obtain ⟨q, hq, rfl⟩ := hmem3 t ht
    obtain ⟨q', hq', rfl⟩ := hmem3 t' ht'
    rw [hsep q hq q' hq' _ _ (hred q hq).2.2.2 (hred q' hq').2.2.2 e]
  have hdisj3 : ∀ t ∈ M3, ∀ t' ∈ M3, t.1 ≠ t'.2.1 := by
    intro t ht t' ht' e
    obtain ⟨q, hq, rfl⟩ := hmem3 t ht
    obtain ⟨q', hq', rfl⟩ := hmem3 t' ht'
    have h1 := (hred q hq).1
    have h2 := (hred q' hq').2.1
    have : par (red q) = par (blue q') := congrArg par e
    omega
  have hm1 : ∀ t ∈ M3, t.2.2 ∈ K ∧ (∃ c, t.2.2 = fl t.1 c) ∧ (∃ c, t.2.2 = fl t.2.1 c) := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := hmem3 t ht
    obtain ⟨hK, h1, h2⟩ := hsite q (hMbM q hq)
    refine ⟨hK, ?_, ?_⟩
    · rcases (hred q hq).2.2.1 with e | e
      · show ∃ c, site q = fl (red q) c
        rw [e]; exact h1
      · show ∃ c, site q = fl (red q) c
        rw [e]; exact h2
    · rcases (hred q hq).2.2.2 with e | e
      · show ∃ c, site q = fl (blue q) c
        rw [e]; exact h1
      · show ∃ c, site q = fl (blue q) c
        rw [e]; exact h2
  have hfeas := init_feas K M3 hm1 hinj1 hinj2 hdisj3
  have hdisjRB : Disjoint (M3.image (·.1)) (M3.image (·.2.1)) := by
    rw [disjoint_left]
    intro A hA hB
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hA
    obtain ⟨t', ht', e⟩ := mem_image.1 hB
    exact hdisj3 t ht t' ht' e.symm
  have hU : ∀ q ∈ Mb, q.1 ∈ U ∧ q.2 ∈ U := fun q hq =>
    ⟨(hM.1 q (hMbM q hq)).1, (hM.1 q (hMbM q hq)).2.1⟩
  have hsq' : ∀ x ∈ K, ∀ a b, fl x a ∈ M3.image (·.1) → fl x b ∈ M3.image (·.2.1) →
      b ∉ F (fl x a) → a ∉ F (fl x b) → fl (fl x a) b ∈ K := by
    intro x hx a b ha hb h1 h2
    obtain ⟨t, ht, ea⟩ := mem_image.1 ha
    obtain ⟨t', ht', eb⟩ := mem_image.1 hb
    obtain ⟨q, hq, rfl⟩ := hmem3 t ht
    obtain ⟨q', hq', rfl⟩ := hmem3 t' ht'
    have ea' : red q = fl x a := ea
    have eb' : blue q' = fl x b := eb
    have hUa : fl x a ∈ U := by
      rw [← ea']; rcases (hred q hq).2.2.1 with e | e <;> rw [e]
      · exact (hU q hq).1
      · exact (hU q hq).2
    have hUb : fl x b ∈ U := by
      rw [← eb']; rcases (hred q' hq').2.2.2 with e | e <;> rw [e]
      · exact (hU q' hq').1
      · exact (hU q' hq').2
    apply hsq x hx a b hUa hUb _ h1 h2
    intro e
    have p1 := (hred q hq).1
    have p2 := (hred q' hq').2.1
    rw [ea'] at p1
    rw [eb'] at p2
    have : par (fl x a) = par (fl x b) := by simp only [hpar, e]
    omega
  have hlp := lp_bound K (M3.image (·.1)) (M3.image (·.2.1)) F d hF hsq' hdisjRB hn ⟨_, hfeas⟩
  have hcR : (M3.image (·.1)).card = M3.card :=
    card_image_of_injOn (fun t ht t' ht' e => hinj1 t ht t' ht' e)
  rw [hcR, hcard3] at hlp
  calc M.card ≤ 2 * Mb.card := hRs
    _ ≤ 2 * (2 * (d + 2) * K.card) := Nat.mul_le_mul_left _ hlp
    _ = 4 * (d + 2) * K.card := by ring

theorem cover (F : Finset (Fin n) → Finset (Fin n)) (d : ℕ) (hF : ∀ A, (F A).card ≤ d)
    (hn : 0 < n)
    (hsq : ∀ x ∈ K, ∀ a b, fl x a ∈ U → fl x b ∈ U → typ (fl x a) ≠ typ (fl x b) →
      b ∉ F (fl x a) → a ∉ F (fl x b) → fl (fl x a) b ∈ K) :
    ∃ D ⊆ U, D.card ≤ 8 * (d + 2) * K.card ∧
      ∀ x ∈ K, ∀ a b, fl x a ∈ U → fl x a ∉ D → fl x b ∈ U → fl x b ∉ D →
        typ (fl x a) = typ (fl x b) := by
  classical
  set cands := (U ×ˢ U).powerset.filter (fun M => IsMatch K U typ M) with hc
  have hne : cands.Nonempty := ⟨∅, by
    rw [hc, mem_filter]; exact ⟨empty_mem_powerset _, by unfold IsMatch; simp⟩⟩
  obtain ⟨M, hMc, hmax⟩ := exists_max_image cands card hne
  rw [hc, mem_filter, mem_powerset] at hMc
  obtain ⟨hMsub, hM⟩ := hMc
  refine ⟨M.image Prod.fst ∪ M.image Prod.snd, ?_, ?_, ?_⟩
  · intro A hA
    rcases mem_union.1 hA with h | h
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact (mem_product.1 (hMsub hq)).1
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact (mem_product.1 (hMsub hq)).2
  · calc (M.image Prod.fst ∪ M.image Prod.snd).card
        ≤ (M.image Prod.fst).card + (M.image Prod.snd).card := card_union_le _ _
      _ ≤ M.card + M.card := add_le_add card_image_le card_image_le
      _ ≤ 2 * (4 * (d + 2) * K.card) := by
          have := matching_bound K U typ F d hF hn hsq M hM
          omega
      _ = 8 * (d + 2) * K.card := by ring
  · intro x hx a b ha haD hb hbD
    by_contra hty
    set q0 := (fl x a, fl x b)
    have hq0 : q0 ∉ M := by
      intro h; apply haD; exact mem_union_left _ (mem_image_of_mem _ h)
    have hnotD : ∀ A, A ∉ M.image Prod.fst ∪ M.image Prod.snd → ∀ q ∈ M, A ≠ q.1 ∧ A ≠ q.2 := by
      intro A hA q hq
      constructor
      · rintro rfl; exact hA (mem_union_left _ (mem_image_of_mem _ hq))
      · rintro rfl; exact hA (mem_union_right _ (mem_image_of_mem _ hq))
    have hM' : IsMatch K U typ (insert q0 M) := by
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases mem_insert.1 hq with rfl | hq
        · exact ⟨ha, hb, hty, x, hx, a, b, rfl, rfl⟩
        · exact hM.1 q hq
      · intro q hq q' hq' hne
        rcases mem_insert.1 hq with rfl | hq <;> rcases mem_insert.1 hq' with rfl | hq'
        · exact absurd rfl hne
        · have h1 := hnotD _ haD q' hq'
          have h2 := hnotD _ hbD q' hq'
          exact ⟨h1.1, h1.2, h2.1, h2.2⟩
        · have h1 := hnotD _ haD q hq
          have h2 := hnotD _ hbD q hq
          exact ⟨fun e => h1.1 e.symm, fun e => h2.1 e.symm, fun e => h1.2 e.symm, fun e => h2.2 e.symm⟩
        · exact hM.2 q hq q' hq' hne
    have hin : insert q0 M ∈ cands := by
      rw [hc, mem_filter, mem_powerset]
      refine ⟨?_, hM'⟩
      intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact mem_product.2 ⟨ha, hb⟩
      · exact hMsub hq
    have := hmax _ hin
    rw [card_insert_of_notMem hq0] at this
    omega

end Match

end CoilP

namespace CoilP

open Finset
open Boundless.Problems.Curated.CoilInTheBoxDensity

variable {n : ℕ}

theorem modne (L p a b : ℕ) (hab : a < b) (hb : b < a + L) : (p + a) % L ≠ (p + b) % L := by
  intro h
  have h1 : a ≡ b [MOD L] := Nat.ModEq.add_left_cancel' p h
  have h2 : L ∣ b - a := (Nat.modEq_iff_dvd' (le_of_lt hab)).mp h1
  have h3 : 0 < b - a := by omega
  have h4 := Nat.le_of_dvd h3 h2
  omega

section Coil

variable {L : ℕ} {v : Fin L → Finset (Fin n)} (hv : IsCoil n L v)

/-- the cyclic sequence of the coil -/
def cyc (hL : 0 < L) (v : Fin L → Finset (Fin n)) (m : ℕ) : Finset (Fin n) := v ⟨m % L, Nat.mod_lt _ hL⟩

include hv in
theorem cyc_eq (hL : 0 < L) (p q : ℕ) : cyc hL v p = cyc hL v q ↔ p % L = q % L := by
  unfold cyc
  constructor
  · intro h; have := hv.2.1 h; simpa using this
  · intro h; congr 1; exact Fin.ext h

include hv in
theorem cyc_adj (hL : 0 < L) (p q : ℕ) :
    HAdj (cyc hL v p) (cyc hL v q) ↔ (q % L = (p + 1) % L ∨ p % L = (q + 1) % L) := by
  unfold cyc
  have := hv.2.2 ⟨p % L, Nat.mod_lt _ hL⟩ ⟨q % L, Nat.mod_lt _ hL⟩
  simp only [Nat.mod_add_mod] at this
  exact this

theorem mem_image_cyc (hL : 0 < L) (x : Finset (Fin n)) :
    x ∈ univ.image v ↔ ∃ m, x = cyc hL v m := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.1 h
    refine ⟨i.val, ?_⟩
    unfold cyc; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  · rintro ⟨m, rfl⟩
    exact mem_image_of_mem _ (mem_univ _)

include hv in
theorem cyc_step (hL : 0 < L) (p : ℕ) : ∃ a, cyc hL v (p + 1) = fl (cyc hL v p) a := by
  rw [← hadj_iff, cyc_adj hv hL]
  left; rfl

/-- labels -/
noncomputable def lab (hL : 0 < L) (hv : IsCoil n L v) (p : ℕ) : Fin n := (cyc_step hv hL p).choose

theorem lab_spec (hL : 0 < L) (p : ℕ) : cyc hL v (p + 1) = fl (cyc hL v p) (lab hL hv p) :=
  (cyc_step hv hL p).choose_spec

theorem nbr (hL : 0 < L) (_hL3 : 3 ≤ L) (p : ℕ) (d : Fin n) :
    fl (cyc hL v (p + 1)) d ∈ univ.image v ↔ (d = lab hL hv p ∨ d = lab hL hv (p + 1)) := by
  rw [mem_image_cyc hL]
  have s1 := lab_spec hv hL p
  have s2 := lab_spec hv hL (p + 1)
  constructor
  · rintro ⟨q, hq⟩
    have hadj : HAdj (cyc hL v (p + 1)) (cyc hL v q) := (hadj_iff _ _).2 ⟨d, hq.symm⟩
    rw [cyc_adj hv hL] at hadj
    rcases hadj with h | h
    · right
      have e : cyc hL v q = cyc hL v (p + 1 + 1) := (cyc_eq hv hL _ _).2 h
      rw [e, s2] at hq
      exact fl_inj hq
    · left
      have h' : p % L = q % L := Nat.ModEq.add_right_cancel' 1 h
      have e : cyc hL v q = cyc hL v p := (cyc_eq hv hL _ _).2 h'.symm
      rw [e, s1] at hq
      have : fl (fl (cyc hL v p) (lab hL hv p)) d = fl (fl (cyc hL v p) (lab hL hv p)) (lab hL hv p) := by
        rw [fl_fl]; exact hq
      exact fl_inj this
  · rintro (rfl | rfl)
    · exact ⟨p, by rw [s1, fl_fl]⟩
    · exact ⟨p + 1 + 1, by rw [s2]⟩

theorem labT1 (hL : 0 < L) (hL3 : 3 ≤ L) (p : ℕ) : lab hL hv p ≠ lab hL hv (p + 1) := by
  intro h
  have s1 := lab_spec hv hL p
  have s2 := lab_spec hv hL (p + 1)
  have e : cyc hL v (p + 2) = cyc hL v p := by
    show cyc hL v (p + 1 + 1) = _
    rw [s2, s1, ← h, fl_fl]
  rw [cyc_eq hv hL] at e
  exact modne L p 0 2 (by omega) (by omega) (by simpa using e.symm)

theorem labT2 (hL : 0 < L) (hL5 : 5 ≤ L) (p : ℕ) : lab hL hv p ≠ lab hL hv (p + 2) := by
  intro h
  have s1 := lab_spec hv hL p
  have s2 := lab_spec hv hL (p + 1)
  have s3 := lab_spec hv hL (p + 2)
  have e : cyc hL v (p + 3) = fl (cyc hL v p) (lab hL hv (p + 1)) := by
    show cyc hL v (p + 2 + 1) = _
    rw [s3]
    show fl (cyc hL v (p + 1 + 1)) _ = _
    rw [s2, s1, ← h]
    simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  have hadj : HAdj (cyc hL v p) (cyc hL v (p + 3)) := (hadj_iff _ _).2 ⟨_, e⟩
  rw [cyc_adj hv hL] at hadj
  rcases hadj with h1 | h1
  · exact modne L p 1 3 (by omega) (by omega) h1.symm
  · exact modne L p 0 4 (by omega) (by omega) (by simpa using h1)

theorem labD2 (hL : 0 < L) (hL7 : 7 ≤ L) (p : ℕ) (h0 : lab hL hv p = lab hL hv (p + 3)) :
    lab hL hv (p + 1) ≠ lab hL hv (p + 4) := by
  intro h
  have s1 := lab_spec hv hL p
  have s2 := lab_spec hv hL (p + 1)
  have s3 := lab_spec hv hL (p + 2)
  have s4 := lab_spec hv hL (p + 3)
  have s5 := lab_spec hv hL (p + 4)
  have e : cyc hL v (p + 5) = fl (cyc hL v p) (lab hL hv (p + 2)) := by
    show cyc hL v (p + 4 + 1) = _
    rw [s5]
    show fl (cyc hL v (p + 3 + 1)) _ = _
    rw [s4]
    show fl (fl (cyc hL v (p + 2 + 1)) _) _ = _
    rw [s3]
    show fl (fl (fl (cyc hL v (p + 1 + 1)) _) _) _ = _
    rw [s2, s1, ← h0, ← h]
    simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  have hadj : HAdj (cyc hL v p) (cyc hL v (p + 5)) := (hadj_iff _ _).2 ⟨_, e⟩
  rw [cyc_adj hv hL] at hadj
  rcases hadj with h1 | h1
  · exact modne L p 1 5 (by omega) (by omega) h1.symm
  · exact modne L p 0 6 (by omega) (by omega) (by simpa using h1)

include hv in
theorem labNe (hL : 0 < L) (hL9 : 9 ≤ L) (p : ℕ) : cyc hL v (p + 8) ≠ cyc hL v p := by
  intro e
  rw [cyc_eq hv hL] at e
  exact modne L p 0 8 (by omega) (by omega) (by simpa using e.symm)

include hv in
/-- the two coil neighbours of a coil vertex -/
theorem tau_card (hL : 0 < L) (hL3 : 3 ≤ L) (A : Finset (Fin n)) (hA : A ∈ univ.image v) :
    (univ.filter (fun d => fl A d ∈ univ.image v)).card = 2 := by
  obtain ⟨m, rfl⟩ := (mem_image_cyc hL A).1 hA
  have e : cyc hL v m = cyc hL v (m + L - 1 + 1) := by
    rw [cyc_eq hv hL]
    have : m + L - 1 + 1 = m + L := by omega
    rw [this, Nat.add_mod_right]
  rw [e]
  have : univ.filter (fun d => fl (cyc hL v (m + L - 1 + 1)) d ∈ univ.image v) =
      {lab hL hv (m + L - 1), lab hL hv (m + L - 1 + 1)} := by
    ext d
    rw [mem_filter, nbr hv hL hL3, mem_insert, mem_singleton]
    simp
  rw [this, card_pair (labT1 hv hL hL3 _)]

end Coil

end CoilP

namespace CoilP

open Finset

variable {n : ℕ}

section Cnt

variable (S X : Finset (Finset (Fin n))) (σ : Finset (Fin n) → Finset (Fin n))

def tau (x : Finset (Fin n)) : Finset (Fin n) := univ.filter (fun d => fl x d ∈ S)

def Exc (x : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun ν => fl x ν ∈ X ∧ tau S (fl x ν) ≠ σ x)

def Gx (x : Finset (Fin n)) : Finset (Fin n) := Exc S X σ x ∪ (if x ∈ S then tau S x else ∅)

def CandD : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, x => Gx S X σ x
  | k + 1, x => Gx S X σ x ∪ (σ x).biUnion (fun α => CandD k (fl x α))

theorem G_sub (k : ℕ) (x : Finset (Fin n)) : Gx S X σ x ⊆ CandD S X σ k x := by
  cases k with
  | zero => exact Subset.refl _
  | succ k => exact subset_union_left

theorem step_sub (k : ℕ) (x : Finset (Fin n)) (α : Fin n) (hα : α ∈ σ x) :
    CandD S X σ k (fl x α) ⊆ CandD S X σ (k + 1) x := by
  intro ν hν
  show ν ∈ Gx S X σ x ∪ (σ x).biUnion (fun α => CandD S X σ k (fl x α))
  exact mem_union_right _ (mem_biUnion.2 ⟨α, hα, hν⟩)

theorem cand_card (P : ℕ) (hG : ∀ x, (Gx S X σ x).card ≤ P) (hσ : ∀ x, (σ x).card ≤ 2) (k : ℕ) :
    ∀ x, (CandD S X σ k x).card + P ≤ P * 2 ^ (k + 1) := by
  induction k with
  | zero => intro x; have := hG x; simp only [CandD, zero_add, pow_one]; omega
  | succ k ih =>
    intro x
    show (Gx S X σ x ∪ (σ x).biUnion (fun α => CandD S X σ k (fl x α))).card + P ≤ P * 2 ^ (k + 1 + 1)
    have h1 := card_union_le (Gx S X σ x) ((σ x).biUnion (fun α => CandD S X σ k (fl x α)))
    have h2 := card_biUnion_le (s := σ x) (t := fun α => CandD S X σ k (fl x α))
    have h3 : ∑ α ∈ σ x, (CandD S X σ k (fl x α)).card ≤ ∑ α ∈ σ x, (P * 2 ^ (k + 1) - P) :=
      sum_le_sum (fun α _ => by have := ih (fl x α); omega)
    rw [sum_const, smul_eq_mul] at h3
    have h4 : (σ x).card * (P * 2 ^ (k + 1) - P) ≤ 2 * (P * 2 ^ (k + 1) - P) :=
      Nat.mul_le_mul_right _ (hσ x)
    have h5 := hG x
    have h6 : P ≤ P * 2 ^ (k + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    have h7 : P * 2 ^ (k + 1 + 1) = 2 * (P * 2 ^ (k + 1)) := by ring
    omega

theorem walk (hXS : X ⊆ S) (k : ℕ) : ∀ (V : ℕ → Finset (Fin n)) (s : Finset (Fin n)) (ν : Fin n)
    (k' : ℕ), k ≤ k' → (∀ i ≤ k, V i ∈ X) →
    (∀ i < k, ∃ δ, fl (V i) δ ∈ S ∧ V (i + 1) = fl (V i) δ) →
    fl (V 0) ν = s → fl (V k) ν ∈ S → ν ∈ CandD S X σ k' s := by
  induction k with
  | zero =>
    intro V s ν k' _ hX _ h0 hk
    apply G_sub
    apply mem_union_right
    have hs : s ∈ S := h0 ▸ hk
    rw [ite_eq_left hs]
    unfold tau
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← fl_eq_iff.mp h0]
    exact hXS (hX 0 (le_refl _))
  | succ k ih =>
    intro V s ν k' hk' hX hst h0 hk
    have hV0 : fl s ν = V 0 := (fl_eq_iff.mp h0).symm
    by_cases hex : tau S (V 0) ≠ σ s
    · apply G_sub
      apply mem_union_left
      unfold Exc
      rw [mem_filter, hV0]
      exact ⟨mem_univ _, hX 0 (by omega), hex⟩
    · push Not at hex
      obtain ⟨δ, hδS, hδ⟩ := hst 0 (by omega)
      have hδσ : δ ∈ σ s := by
        rw [← hex]; unfold tau; rw [mem_filter]; exact ⟨mem_univ _, hδS⟩
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      apply step_sub S X σ k'' s δ hδσ
      apply ih (fun i => V (i + 1)) (fl s δ) ν k'' (by omega)
      · intro i hi; exact hX (i + 1) (by omega)
      · intro i hi; exact hst (i + 1) (by omega)
      · show fl (V (0 + 1)) ν = fl s δ
        rw [hδ, fl_comm, h0]
      · exact hk

end Cnt

end CoilP

namespace CoilP

open Finset

variable {n : ℕ}

section Apps

variable (S : Finset (Finset (Fin n))) (e : Fin n)

def Tset : Finset (Finset (Fin n)) := univ.filter (fun w => w ∉ S ∧ fl w e ∉ S)
def Zset : Finset (Finset (Fin n)) := univ.filter (fun w => w ∉ S ∧ fl w e ∈ S)

theorem mem_T_or_Z (w : Finset (Fin n)) (hw : w ∉ S) : w ∈ Tset S e ∨ w ∈ Zset S e := by
  by_cases h : fl w e ∈ S
  · right; simp [Zset, hw, h]
  · left; simp [Tset, hw, h]

theorem zdeg (u : Finset (Fin n)) :
    (univ.filter (fun d => fl u d ∈ Zset S e)) ⊆ tau S (fl u e) := by
  intro d hd
  simp only [mem_filter, mem_univ, true_and, Zset] at hd
  unfold tau; simp only [mem_filter, mem_univ, true_and]
  rw [fl_comm]; exact hd.2

variable (hτ : ∀ A ∈ S, (tau S A).card = 2)

include hτ in
theorem star (y : Finset (Fin n)) (d1 d2 d3 : Fin n) (hy : y ∉ S) (h1 : fl y d1 ∉ S)
    (h2 : fl y d2 ∉ S) (h3 : fl y d3 ∉ S) (n12 : d1 ≠ d2) (n13 : d1 ≠ d3) (n23 : d2 ≠ d3) :
    y ∈ Tset S e ∨ fl y d1 ∈ Tset S e ∨ fl y d2 ∈ Tset S e ∨ fl y d3 ∈ Tset S e := by
  by_contra hc
  push Not at hc
  obtain ⟨t0, t1, t2, t3⟩ := hc
  have z0 : fl y e ∈ S := by
    by_contra h; exact t0 (by simp [Tset, hy, h])
  have zi : ∀ d, fl y d ∉ S → fl y d ∉ Tset S e → d ∈ tau S (fl y e) := by
    intro d hd ht
    unfold tau; simp only [mem_filter, mem_univ, true_and]
    rw [fl_comm]; by_contra h; exact ht (by simp [Tset, hd, h])
  have hsub : ({d1, d2, d3} : Finset (Fin n)) ⊆ tau S (fl y e) := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact zi _ h1 t1
    · exact zi _ h2 t2
    · exact zi _ h3 t3
  have := card_le_card hsub
  rw [hτ _ z0, card_eq_three.mpr ⟨d1, d2, d3, n12, n13, n23, rfl⟩] at this
  omega

include hτ in
/-- first application of the covering lemma -/
theorem app1 (hn : 0 < n) : ∃ D1 ⊆ S ∪ Zset S e, D1.card ≤ 32 * (Tset S e).card ∧
    ∀ L ∈ Tset S e, ∀ a b, fl L a ∈ S → fl L a ∉ D1 → fl L b ∈ Zset S e → fl L b ∉ D1 → False := by
  classical
  let typ1 : Finset (Fin n) → Finset (Fin n) := fun A => if A ∈ S then ∅ else {e}
  let F1 : Finset (Fin n) → Finset (Fin n) := fun A =>
    if A ∈ S then tau S A else if A ∈ Zset S e then univ.filter (fun d => fl A d ∈ Zset S e) else ∅
  have hF1 : ∀ A, (F1 A).card ≤ 2 := by
    intro A
    by_cases h1 : A ∈ S
    · simp only [F1, ite_eq_left h1]; exact (hτ A h1).le
    · by_cases h2 : A ∈ Zset S e
      · simp only [F1, ite_eq_right h1, ite_eq_left h2]
        have hz : fl A e ∈ S := by simp only [Zset, mem_filter] at h2; exact h2.2.2
        rw [← hτ _ hz]
        exact card_le_card (zdeg S e A)
      · simp [F1, h1, h2]
  have hZS : ∀ A, A ∈ Zset S e → A ∉ S := fun A h => by
    simp only [Zset, mem_filter] at h; exact h.2.1
  have hsq : ∀ x ∈ Tset S e, ∀ a b, fl x a ∈ S ∪ Zset S e → fl x b ∈ S ∪ Zset S e →
      typ1 (fl x a) ≠ typ1 (fl x b) → b ∉ F1 (fl x a) → a ∉ F1 (fl x b) →
      fl (fl x a) b ∈ Tset S e := by
    intro x _ a b ha hb hty h1 h2
    have yc : fl (fl x a) b = fl (fl x b) a := fl_comm x a b
    by_cases hA : fl x a ∈ S
    · have hB : fl x b ∉ S := by
        intro hB; apply hty; simp only [typ1, ite_eq_left hA, ite_eq_left hB]
      have hBZ : fl x b ∈ Zset S e := by
        rcases mem_union.1 hb with h | h
        · exact absurd h hB
        · exact h
      by_cases hy : fl (fl x a) b ∈ S
      · exfalso; apply h1; simp only [F1, ite_eq_left hA]; unfold tau
        simp only [mem_filter, mem_univ, true_and]; exact hy
      · rcases mem_T_or_Z S e _ hy with h | h
        · exact h
        · exfalso; apply h2; simp only [F1, ite_eq_right hB, ite_eq_left hBZ, mem_filter, mem_univ, true_and]
          rw [← yc]; exact h
    · have hAZ : fl x a ∈ Zset S e := by
        rcases mem_union.1 ha with h | h
        · exact absurd h hA
        · exact h
      have hB : fl x b ∈ S := by
        by_contra hB; apply hty; simp only [typ1, ite_eq_right hA, ite_eq_right hB]
      by_cases hy : fl (fl x a) b ∈ S
      · exfalso; apply h2; simp only [F1, ite_eq_left hB]; unfold tau
        simp only [mem_filter, mem_univ, true_and]; rw [← yc]; exact hy
      · rcases mem_T_or_Z S e _ hy with h | h
        · exact h
        · exfalso; apply h1; simp only [F1, ite_eq_right hA, ite_eq_left hAZ, mem_filter, mem_univ, true_and]
          exact h
  obtain ⟨D1, hD1U, hD1c, hD1⟩ := cover (Tset S e) (S ∪ Zset S e) typ1 F1 2 hF1 hn hsq
  refine ⟨D1, hD1U, by omega, ?_⟩
  intro L hL a b ha haD hb hbD
  have := hD1 L hL a b (mem_union_left _ ha) haD (mem_union_right _ hb) hbD
  simp only [typ1, ite_eq_left ha, ite_eq_right (hZS _ hb)] at this
  exact absurd this.symm (singleton_nonempty e).ne_empty

end Apps

end CoilP

namespace CoilP

open Finset

variable {n : ℕ}

section App2

variable (S : Finset (Finset (Fin n))) (e : Fin n) (hτ : ∀ A ∈ S, (tau S A).card = 2)

include hτ in
theorem app2 (hn : 0 < n) : ∃ X ⊆ S, ∃ σ : Finset (Fin n) → Finset (Fin n),
    (∀ x, (σ x).card ≤ 2) ∧ (∀ x, (Exc S X σ x).card ≤ 12) ∧
    (S \ X).card ≤ 2208 * (Tset S e).card := by
  classical
  obtain ⟨D1, _, hD1c, hcov1⟩ := app1 S e hτ hn
  set K2 := Tset S e ∪ D1 with hK2
  set U2 := S.filter (fun A => A ∉ D1 ∧ ∀ d ∈ tau S A, fl A d ∉ D1) with hU2
  let F2 : Finset (Fin n) → Finset (Fin n) := fun A =>
    if A ∈ S then tau S A ∪ (tau S A).biUnion (fun d => tau S (fl A d)) else ∅
  have hU2S : U2 ⊆ S := filter_subset _ _
  have hF2 : ∀ A, (F2 A).card ≤ 6 := by
    intro A
    by_cases hA : A ∈ S
    · simp only [F2, ite_eq_left hA]
      have h1 := card_union_le (tau S A) ((tau S A).biUnion (fun d => tau S (fl A d)))
      have h2 := card_biUnion_le (s := tau S A) (t := fun d => tau S (fl A d))
      have h3 : ∑ d ∈ tau S A, (tau S (fl A d)).card = ∑ d ∈ tau S A, 2 := by
        apply sum_congr rfl
        intro d hd
        apply hτ
        unfold tau at hd; exact (mem_filter.1 hd).2
      rw [h3, sum_const, smul_eq_mul, hτ A hA] at h2
      rw [hτ A hA] at h1
      omega
    · simp [F2, hA]
  have hF2sub : ∀ A ∈ S, tau S A ⊆ F2 A := by
    intro A hA; simp only [F2, ite_eq_left hA]; exact subset_union_left
  have hF2sub' : ∀ A ∈ S, ∀ d ∈ tau S A, tau S (fl A d) ⊆ F2 A := by
    intro A hA d hd x hx
    simp only [F2, ite_eq_left hA]
    exact mem_union_right _ (mem_biUnion.2 ⟨d, hd, hx⟩)
  have memtau : ∀ A d, d ∈ tau S A ↔ fl A d ∈ S := by
    intro A d; unfold tau; simp
  -- the leaf argument
  have leaf : ∀ A ∈ U2, ∀ c α, α ∈ tau S A → fl A c ∉ S → fl (fl A c) α ∈ Tset S e →
      fl A c ∈ K2 := by
    intro A hA c α hα hyS hLT
    by_cases hyT : fl A c ∈ Tset S e
    · exact mem_union_left _ hyT
    have hyZ : fl A c ∈ Zset S e := by
      rcases mem_T_or_Z S e _ hyS with h | h
      · exact absurd h hyT
      · exact h
    have hAU := (mem_filter.1 hA).2
    have hW : fl A α ∈ S := (memtau A α).1 hα
    have hWD : fl A α ∉ D1 := hAU.2 α hα
    have e1 : fl (fl (fl A c) α) c = fl A α := by
      simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
    have e2 : fl (fl (fl A c) α) α = fl A c := fl_fl _ _
    by_contra hyK
    have hyD : fl A c ∉ D1 := fun h => hyK (mem_union_right _ h)
    exact hcov1 _ hLT c α (by rw [e1]; exact hW) (by rw [e1]; exact hWD)
      (by rw [e2]; exact hyZ) (by rw [e2]; exact hyD)
  have hsq2 : ∀ x a b, fl x a ∈ U2 → fl x b ∈ U2 → tau S (fl x a) ≠ tau S (fl x b) →
      b ∉ F2 (fl x a) → a ∉ F2 (fl x b) → fl (fl x a) b ∈ K2 := by
    intro x a b ha hb hty h1 h2
    have hAS := hU2S ha
    have hBS := hU2S hb
    have yc : fl (fl x a) b = fl (fl x b) a := fl_comm x a b
    have hyS : fl (fl x a) b ∉ S := by
      rw [← memtau]; exact fun h => h1 (hF2sub _ hAS h)
    have hAl : ∀ α ∈ tau S (fl x a), fl (fl (fl x a) b) α ∉ S := by
      intro α hα h
      apply h1
      apply hF2sub' _ hAS α hα
      rw [memtau, fl_comm]; exact h
    have hBl : ∀ β ∈ tau S (fl x b), fl (fl (fl x a) b) β ∉ S := by
      intro β hβ h
      apply h2
      apply hF2sub' _ hBS β hβ
      rw [memtau, fl_comm, ← yc]; exact h
    obtain ⟨α1, α2, h12, hpair⟩ := card_eq_two.1 (hτ _ hAS)
    obtain ⟨δ, hδB, hδA⟩ : ∃ δ ∈ tau S (fl x b), δ ∉ tau S (fl x a) := by
      by_contra hc
      push Not at hc
      apply hty
      symm
      apply eq_of_subset_of_card_le hc
      exact le_of_eq (by rw [hτ _ hAS, hτ _ hBS])
    have hα1 : α1 ∈ tau S (fl x a) := by rw [hpair]; simp
    have hα2 : α2 ∈ tau S (fl x a) := by rw [hpair]; simp
    have n13 : α1 ≠ δ := fun h => hδA (h ▸ hα1)
    have n23 : α2 ≠ δ := fun h => hδA (h ▸ hα2)
    rcases star S e hτ _ α1 α2 δ hyS (hAl α1 hα1) (hAl α2 hα2) (hBl δ hδB) h12 n13 n23 with
      h | h | h | h
    · exact mem_union_left _ h
    · exact leaf _ ha b α1 hα1 hyS h
    · exact leaf _ ha b α2 hα2 hyS h
    · rw [yc] at h hyS ⊢
      exact leaf _ hb a δ hδB hyS h
  obtain ⟨D2, hD2U, hD2c, hcov2⟩ := cover K2 U2 (tau S) F2 6 hF2 hn (fun x _ => hsq2 x)
  set X := U2 \ D2 with hX
  have hXS : X ⊆ S := fun A hA => hU2S (mem_sdiff.1 hA).1
  have hσex : ∀ x, ∃ t : Finset (Fin n), t.card ≤ 2 ∧
      (univ.filter (fun ν => fl x ν ∈ X ∧ tau S (fl x ν) ≠ t)).card ≤ 12 := by
    intro x
    set Dx := univ.filter (fun a => fl x a ∈ X) with hDx
    by_cases hne : Dx.Nonempty
    · have hmaj : ∀ a ∈ Dx, ∀ b ∈ Dx, tau S (fl x a) ≠ tau S (fl x b) →
          b ∈ F2 (fl x a) ∨ a ∈ F2 (fl x b) := by
        intro a ha b hb hty
        by_contra hc
        push Not at hc
        have haX : fl x a ∈ X := (mem_filter.1 ha).2
        have hbX : fl x b ∈ X := (mem_filter.1 hb).2
        have hy := hsq2 x a b (mem_sdiff.1 haX).1 (mem_sdiff.1 hbX).1 hty hc.1 hc.2
        have e1 : fl (fl (fl x a) b) b = fl x a := fl_fl _ _
        have e2 : fl (fl (fl x a) b) a = fl x b := by
          simp only [fl, symmDiff_assoc, symmDiff_left_comm, symmDiff_comm, symmDiff_symmDiff_cancel_left]
        have := hcov2 _ hy b a (by rw [e1]; exact (mem_sdiff.1 haX).1)
          (by rw [e1]; exact (mem_sdiff.1 haX).2) (by rw [e2]; exact (mem_sdiff.1 hbX).1)
          (by rw [e2]; exact (mem_sdiff.1 hbX).2)
        rw [e1, e2] at this
        exact hty this
      obtain ⟨a0, ha0, hcard⟩ := majority Dx (fun a => tau S (fl x a)) (fun a => F2 (fl x a)) 6
        (fun a => hF2 _) hmaj hne
      refine ⟨tau S (fl x a0), ?_, ?_⟩
      · exact (hτ _ (hXS (mem_filter.1 ha0).2)).le
      · have hfe : univ.filter (fun ν => fl x ν ∈ X ∧ tau S (fl x ν) ≠ tau S (fl x a0)) =
            Dx.filter (fun b => tau S (fl x b) ≠ tau S (fl x a0)) := by
          rw [hDx, filter_filter]
        rw [hfe]
        exact hcard
    · refine ⟨∅, by simp, ?_⟩
      rw [not_nonempty_iff_eq_empty] at hne
      have : univ.filter (fun ν => fl x ν ∈ X ∧ tau S (fl x ν) ≠ ∅) ⊆ Dx := by
        intro ν hν; rw [hDx, mem_filter]; exact ⟨mem_univ _, (mem_filter.1 hν).2.1⟩
      rw [hne] at this
      rw [subset_empty.1 this]; simp
  choose σ hσ2 hσE using hσex
  refine ⟨X, hXS, σ, hσ2, fun x => hσE x, ?_⟩
  -- size of S \ X
  have hsub1 : S \ X ⊆ (S \ U2) ∪ D2 := by
    intro A hA
    rw [mem_sdiff] at hA
    by_cases hU : A ∈ U2
    · apply mem_union_right
      by_contra hD; exact hA.2 (mem_sdiff.2 ⟨hU, hD⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hA.1, hU⟩)
  have hsub2 : S \ U2 ⊆ D1 ∪ (D1.filter (fun W => W ∈ S)).biUnion (fun W => (tau S W).image (fl W)) := by
    intro A hA
    rw [mem_sdiff] at hA
    by_cases hAD : A ∈ D1
    · exact mem_union_left _ hAD
    · apply mem_union_right
      have : ¬ ∀ d ∈ tau S A, fl A d ∉ D1 := by
        intro h; apply hA.2; rw [hU2, mem_filter]; exact ⟨hA.1, hAD, h⟩
      push Not at this
      obtain ⟨d, hd, hdD⟩ := this
      rw [mem_biUnion]
      refine ⟨fl A d, mem_filter.2 ⟨hdD, (memtau A d).1 hd⟩, ?_⟩
      rw [mem_image]
      exact ⟨d, by rw [memtau, fl_fl]; exact hA.1, fl_fl A d⟩
  have hc2 : ((D1.filter (fun W => W ∈ S)).biUnion (fun W => (tau S W).image (fl W))).card ≤
      2 * D1.card := by
    calc _ ≤ ∑ W ∈ D1.filter (fun W => W ∈ S), ((tau S W).image (fl W)).card := card_biUnion_le
      _ ≤ ∑ W ∈ D1.filter (fun W => W ∈ S), 2 := by
          apply sum_le_sum; intro W hW
          rw [← hτ W (mem_filter.1 hW).2]; exact card_image_le
      _ = 2 * (D1.filter (fun W => W ∈ S)).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * D1.card := Nat.mul_le_mul_left _ (card_filter_le _ _)
  have hK2c : K2.card ≤ (Tset S e).card + D1.card := card_union_le _ _
  have e1 := card_le_card hsub1
  have e2 := card_union_le (S \ U2) D2
  have e3 := card_le_card hsub2
  have e4 := card_union_le D1 ((D1.filter (fun W => W ∈ S)).biUnion (fun W => (tau S W).image (fl W)))
  omega

end App2

end CoilP

namespace CoilP

open Finset
open Boundless.Problems.Curated.CoilInTheBoxDensity

variable {n : ℕ}

theorem fiber8 {L : ℕ} (_hL : 0 < L) (c : ℕ → Finset (Fin n)) (hc : ∀ p q, c p = c q → p % L = q % L)
    (A : Finset (Fin n)) (B : Finset ℕ) (hB : ∀ b ∈ B, b < L ∧ ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ c (b + j) = A) :
    B.card ≤ 8 := by
  rcases B.eq_empty_or_nonempty with h | ⟨b0, hb0⟩
  · rw [h]; simp
  obtain ⟨_, j0, _, _, hA0⟩ := hB b0 hb0
  set Q := b0 + j0
  have hsub : B ⊆ (Icc 1 8).image (fun j => (Q + 8 * L - j) % L) := by
    intro b hb
    obtain ⟨hbL, j, hj1, hj8, hA⟩ := hB b hb
    rw [mem_image]
    refine ⟨j, mem_Icc.2 ⟨hj1, hj8⟩, ?_⟩
    have h1 : (b + j) % L = Q % L := hc _ _ (by rw [hA, hA0])
    have h2 : (Q + 8 * L - j + j) % L = (b + j) % L := by
      have : Q + 8 * L - j + j = Q + L * 8 := by omega
      rw [this, Nat.add_mul_mod_self_left, h1]
    have h3 : (Q + 8 * L - j) % L = b % L := Nat.ModEq.add_right_cancel' j h2
    rw [h3, Nat.mod_eq_of_lt hbL]
  calc B.card ≤ ((Icc 1 8).image (fun j => (Q + 8 * L - j) % L)).card := card_le_card hsub
    _ ≤ (Icc 1 8).card := card_image_le
    _ = 8 := by simp

theorem coil_core {L : ℕ} {v : Fin L → Finset (Fin n)} (hv : IsCoil n L v) (hL12 : 12 ≤ L)
    (hn : 0 < n) (e : Fin n) : L ≤ 19344 * (Tset (univ.image v) e).card := by
  have hL : 0 < L := by omega
  set S := univ.image v with hS
  set T := Tset S e with hT
  have hτ : ∀ A ∈ S, (tau S A).card = 2 := fun A hA => tau_card hv hL (by omega) A hA
  obtain ⟨X, hXS, σ, hσ2, hσE, hSX⟩ := app2 S e hτ hn
  rw [← hT] at hSX
  set c := cyc hL v with hcdef
  set w := lab hL hv with hwdef
  have cS : ∀ m, c m ∈ S := fun m => (mem_image_cyc hL _).2 ⟨m, rfl⟩
  have cstep : ∀ p, c (p + 1) = fl (c p) (w p) := fun p => lab_spec hv hL p
  have hG : ∀ x, (Gx S X σ x).card ≤ 14 := by
    intro x
    unfold Gx
    have h1 := card_union_le (Exc S X σ x) (if x ∈ S then tau S x else ∅)
    have h2 := hσE x
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx] at h1 ⊢; rw [hτ x hx] at h1; omega
    · rw [ite_eq_right hx, union_empty]; omega
  have hcand : ∀ s, (CandD S X σ 3 s).card ≤ 210 := by
    intro s
    have := cand_card S X σ 14 hG hσ2 3 s
    norm_num at this
    omega
  -- window lemma for each start b
  have hwin : ∀ b, ∃ j r, Valid j r ∧ fl (c (b + j)) (w (b + r)) ∈ T := by
    intro b
    exact window S T (fun m => c (b + m)) (fun m => w (b + m))
      (fun p => cstep (b + p))
      (fun p d => nbr hv hL (by omega) (b + p) d)
      (fun p => labT1 hv hL (by omega) (b + p))
      (fun p => labT2 hv hL (by omega) (b + p))
      (fun y d1 d2 d3 => star S e hτ y d1 d2 d3)
      (fun p => labNe hv hL (by omega) (b + p))
      (fun p h => labD2 hv hL (by omega) (b + p) h)
  -- arms give candidates
  have harm : ∀ b, (∀ m, 1 ≤ m → m ≤ 8 → c (b + m) ∈ X) →
      ∃ s ν j, s ∈ T ∧ ν ∈ CandD S X σ 3 s ∧ 1 ≤ j ∧ j ≤ 8 ∧ fl s ν = c (b + j) := by
    intro b hint
    obtain ⟨j, r, hval, hT'⟩ := hwin b
    obtain ⟨hj1, hj8, hr1, hr7, hcase⟩ := hval
    refine ⟨_, w (b + r), j, hT', ?_, hj1, hj8, fl_fl _ _⟩
    rcases hcase with ⟨hjr, hrj⟩ | ⟨hrj, hjr⟩
    · apply walk S X σ hXS (r - j) (fun i => c (b + j + i)) _ (w (b + r)) 3 (by omega)
      · intro i hi
        have h := hint (j + i) (by omega) (by omega)
        rw [← add_assoc] at h
        exact h
      · intro i hi
        refine ⟨w (b + j + i), ?_, cstep (b + j + i)⟩
        rw [← cstep]; exact cS _
      · rfl
      · show fl (c (b + j + (r - j))) (w (b + r)) ∈ S
        have : b + j + (r - j) = b + r := by omega
        rw [this, ← cstep]; exact cS _
    · apply walk S X σ hXS (j - (r + 1)) (fun i => c (b + j - i)) _ (w (b + r)) 3 (by omega)
      · intro i hi
        have := hint (j - i) (by omega) (by omega)
        have e : b + (j - i) = b + j - i := by omega
        rw [e] at this; exact this
      · intro i hi
        obtain ⟨m, hm⟩ : ∃ m, b + j - i = m + 1 := ⟨b + j - i - 1, by omega⟩
        have hm2 : b + j - (i + 1) = m := by omega
        refine ⟨w m, ?_, ?_⟩
        · show fl (c (b + j - i)) (w m) ∈ S
          rw [hm, cstep, fl_fl]; exact cS _
        · show c (b + j - (i + 1)) = fl (c (b + j - i)) (w m)
          rw [hm, hm2, cstep, fl_fl]
      · show fl (c (b + j - 0)) (w (b + r)) = fl (c (b + j)) (w (b + r))
        rw [Nat.sub_zero]
      · show fl (c (b + j - (j - (r + 1)))) (w (b + r)) ∈ S
        have : b + j - (j - (r + 1)) = b + r + 1 := by omega
        rw [this, cstep, fl_fl]; exact cS _
  -- counting
  set Ib : Finset ℕ := (range L).filter (fun b : ℕ => ∀ m ∈ (Icc 1 8 : Finset ℕ), c (b + m) ∈ X)
    with hIb
  set Nb : Finset ℕ := (range L).filter (fun b : ℕ => ¬ ∀ m ∈ (Icc 1 8 : Finset ℕ), c (b + m) ∈ X)
    with hNb
  have hsplit : Ib.card + Nb.card = L := by
    rw [hIb, hNb, card_filter_add_card_filter_not, card_range]
  have hceq : ∀ p q, c p = c q → p % L = q % L := fun p q h => (cyc_eq hv hL p q).1 h
  -- intact windows
  have hf : ∀ b, ∃ q : Finset (Fin n) × Fin n, b ∈ Ib →
      (q.1 ∈ T ∧ q.2 ∈ CandD S X σ 3 q.1 ∧ ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ fl q.1 q.2 = c (b + j)) := by
    intro b
    by_cases hb : b ∈ Ib
    · obtain ⟨s, ν, j, h1, h2, h3, h4, h5⟩ :=
        harm b (fun m h1 h8 => (mem_filter.1 hb).2 m (mem_Icc.2 ⟨h1, h8⟩))
      exact ⟨(s, ν), fun _ => ⟨h1, h2, j, h3, h4, h5⟩⟩
    · exact ⟨(∅, e), fun h => absurd h hb⟩
  choose f hfspec using hf
  set P := T.biUnion (fun s => (CandD S X σ 3 s).image (fun ν => (s, ν))) with hP
  have hPc : P.card ≤ 210 * T.card := by
    calc P.card ≤ ∑ s ∈ T, ((CandD S X σ 3 s).image (fun ν => (s, ν))).card := card_biUnion_le
      _ ≤ ∑ s ∈ T, 210 := sum_le_sum (fun s _ => le_trans card_image_le (hcand s))
      _ = 210 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hIbc : Ib.card ≤ 8 * P.card := by
    apply card_le_mul_card_image_of_maps_to (f := f)
    · intro b hb
      obtain ⟨h1, h2, _⟩ := hfspec b hb
      rw [hP, mem_biUnion]
      exact ⟨(f b).1, h1, mem_image.2 ⟨(f b).2, h2, rfl⟩⟩
    · intro q _
      apply fiber8 hL c hceq (fl q.1 q.2)
      intro b hb
      rw [mem_filter] at hb
      obtain ⟨_, _, j, hj1, hj8, hj⟩ := hfspec b hb.1
      refine ⟨mem_range.1 (mem_filter.1 hb.1).1, j, hj1, hj8, ?_⟩
      rw [← hj, hb.2]
  -- non-intact windows
  have hg : ∀ b, ∃ m, b ∈ Nb → (1 ≤ m ∧ m ≤ 8 ∧ c (b + m) ∉ X) := by
    intro b
    by_cases hb : b ∈ Nb
    · have := (mem_filter.1 hb).2
      push Not at this
      obtain ⟨m, hm, h3⟩ := this
      exact ⟨m, fun _ => ⟨(mem_Icc.1 hm).1, (mem_Icc.1 hm).2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose g hgspec using hg
  have hNbc : Nb.card ≤ 8 * (S \ X).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun b => c (b + g b))
    · intro b hb
      obtain ⟨_, _, h3⟩ := hgspec b hb
      exact mem_sdiff.2 ⟨cS _, h3⟩
    · intro A _
      apply fiber8 hL c hceq A
      intro b hb
      rw [mem_filter] at hb
      obtain ⟨h1, h2, _⟩ := hgspec b hb.1
      exact ⟨mem_range.1 (mem_filter.1 hb.1).1, g b, h1, h2, hb.2⟩
  omega

end CoilP

namespace CoilP

open Finset
open Boundless.Problems.Curated.CoilInTheBoxDensity

theorem dir_choice {n L : ℕ} {v : Fin L → Finset (Fin n)} (hv : IsCoil n L v) (hn : 0 < n) :
    ∃ e : Fin n, n * ((univ.image v).filter (fun A => fl A e ∈ univ.image v)).card ≤ 2 * L := by
  classical
  have hL : 0 < L := by have := hv.1; omega
  set S := univ.image v with hS
  have hcard : S.card = L := by
    rw [hS, card_image_of_injective _ hv.2.1, card_univ, Fintype.card_fin]
  have hsum : ∑ e : Fin n, (S.filter (fun A => fl A e ∈ S)).card = 2 * L := by
    simp only [card_filter]
    rw [sum_comm]
    have : ∀ A ∈ S, ∑ e : Fin n, (if fl A e ∈ S then 1 else 0) = 2 := by
      intro A hA
      rw [← card_filter]
      exact tau_card hv hL (by have := hv.1; omega) A hA
    rw [sum_congr rfl this, sum_const, smul_eq_mul, hcard, mul_comm]
  by_contra hc
  push Not at hc
  have : ∑ e : Fin n, 2 * L < ∑ e : Fin n, n * (S.filter (fun A => fl A e ∈ S)).card :=
    sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ (fun e _ => hc e)
  have e1 : ∑ e : Fin n, n * (S.filter (fun A => fl A e ∈ S)).card = n * (2 * L) := by
    rw [← mul_sum, hsum]
  have e2 : ∑ e : Fin n, 2 * L = n * (2 * L) := by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [e1, e2] at this
  exact lt_irrefl _ this

theorem T_card {n : ℕ} (S : Finset (Finset (Fin n))) (e : Fin n) :
    (Tset S e).card + 2 * S.card = 2 ^ n + (S.filter (fun A => fl A e ∈ S)).card := by
  classical
  set S' := S.image (fun A => fl A e) with hS'
  have hS'c : S'.card = S.card := card_image_of_injective _ (fun a b h => fl_inj_left h)
  have hmem' : ∀ w, w ∈ S' ↔ fl w e ∈ S := by
    intro w; rw [hS', mem_image]
    constructor
    · rintro ⟨A, hA, rfl⟩; rw [fl_fl]; exact hA
    · intro h; exact ⟨fl w e, h, fl_fl w e⟩
  have hinter : S ∩ S' = S.filter (fun A => fl A e ∈ S) := by
    ext w; rw [mem_inter, mem_filter, hmem']
  have hT : Tset S e = univ \ (S ∪ S') := by
    ext w; simp only [Tset, mem_filter, mem_univ, true_and, mem_sdiff, mem_union, hmem']; tauto
  have h1 := card_union_add_card_inter S S'
  have h2 : (univ \ (S ∪ S')).card + (S ∪ S').card = 2 ^ n := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [hT, ← hinter]
  omega

end CoilP

open Finset CoilP in
theorem BR.solution : Boundless.Problems.Curated.CoilInTheBoxDensity.Goal := by
  refine ⟨4 * 19344 + 1, 4 * 19344 + 2, 8 * 19344, by omega, ?_⟩
  intro n L hN v hv
  have hn : 0 < n := by omega
  have hL4 := hv.1
  set S := univ.image v with hS
  have hcard : S.card = L := by
    rw [hS, card_image_of_injective _ hv.2.1, card_univ, Fintype.card_fin]
  have hLle : L ≤ 2 ^ n := by
    rw [← hcard]
    calc S.card ≤ (univ : Finset (Finset (Fin n))).card := card_le_card (subset_univ _)
      _ = 2 ^ n := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  set N' := 2 ^ (n - 1) with hN'
  have hN'32 : 32 ≤ N' := by
    rw [hN']
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hL12 : L < 12
  · omega
  push Not at hL12
  obtain ⟨e, he⟩ := dir_choice hv hn
  have hcore := coil_core hv hL12 hn e
  have hT := T_card S e
  rw [hcard] at hT
  set t := (Tset S e).card
  set m := (S.filter (fun A => fl A e ∈ S)).card
  have h1 : n * L ≤ 19344 * (n * t) := by
    calc n * L ≤ n * (19344 * t) := Nat.mul_le_mul_left n hcore
      _ = 19344 * (n * t) := by ring
  have h2 : n * t + 2 * (n * L) ≤ 2 * (n * N') + 2 * L := by
    have : n * t + 2 * (n * L) = n * 2 ^ n + n * m := by
      calc n * t + 2 * (n * L) = n * (t + 2 * L) := by ring
        _ = n * (2 ^ n + m) := by rw [hT]
        _ = n * 2 ^ n + n * m := by ring
    rw [this, hpow]
    have : n * (2 * N') = 2 * (n * N') := by ring
    omega
  have h3 : L ≤ 2 * N' := hpow ▸ hLle
  have h4 : 8 * 19344 * N' ≤ n * N' := Nat.mul_le_mul_right N' hN
  have key : n * ((4 * 19344 + 2) * L) ≤ n * ((4 * 19344 + 1) * N') := by
    have e1 : n * ((4 * 19344 + 2) * L) = (4 * 19344 + 2) * (n * L) := by ring
    have e2 : n * ((4 * 19344 + 1) * N') = (4 * 19344 + 1) * (n * N') := by ring
    rw [e1, e2]
    omega
  have := Nat.le_of_mul_le_mul_left key hn
  exact this
