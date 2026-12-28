import Boundless.Problems.Curated.SzykulaCompressSeries
import Mathlib.Data.Nat.Find

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SzykulaSmall

open Boundless.Problems.Curated.SzykulaCompressSeries

def step (k : ℕ) (c : Bool) (i : ℕ) : ℕ := if c then stepB k i else stepA k i

theorem run_nil (k i : ℕ) : run k i [] = i := rfl

theorem run_cons (k i : ℕ) (c : Bool) (w : List Bool) :
    run k i (c :: w) = run k (step k c i) w := rfl

theorem stepA_lt {k i : ℕ} (h : i < 3 * k + 6) : stepA k i < 3 * k + 6 := by
  unfold stepA; split_ifs <;> omega

theorem stepB_lt {k i : ℕ} (h : i < 3 * k + 6) : stepB k i < 3 * k + 6 := by
  unfold stepB; split_ifs <;> omega

theorem step_lt {k i : ℕ} (c : Bool) (h : i < 3 * k + 6) : step k c i < 3 * k + 6 := by
  cases c
  · exact stepA_lt h
  · exact stepB_lt h

theorem pot_bound (k : ℕ) (f : ℕ → ℕ → ℕ)
    (hA : ∀ x, x < 3 * k + 6 → ∀ y, y < 3 * k + 6 → f x y ≤ f (stepA k x) (stepA k y) + 1)
    (hB : ∀ x, x < 3 * k + 6 → ∀ y, y < 3 * k + 6 → f x y ≤ f (stepB k x) (stepB k y) + 1)
    (hD : ∀ x, x < 3 * k + 6 → f x x = 0) :
    ∀ w : List Bool, ∀ x y, x < 3 * k + 6 → y < 3 * k + 6 → run k x w = run k y w →
      f x y ≤ w.length := by
  intro w
  induction w with
  | nil =>
    intro x y hx _ h
    rw [run_nil, run_nil] at h
    subst h
    simp [hD x hx]
  | cons c w ih =>
    intro x y hx hy h
    rw [run_cons, run_cons] at h
    have h1 := ih _ _ (step_lt c hx) (step_lt c hy) h
    simp only [List.length_cons]
    cases c
    · have h2 := hA x hx y hy
      simp only [step] at h1
      simp at h1
      omega
    · have h2 := hB x hx y hy
      simp only [step] at h1
      simp at h1
      omega

def look (t : List (List ℕ)) (x y : ℕ) : ℕ := (t.getD x []).getD y 0

def checkPot (k : ℕ) (t : List (List ℕ)) : Bool :=
  (List.range (3 * k + 6)).all fun x => (List.range (3 * k + 6)).all fun y =>
    decide (look t x y ≤ look t (stepA k x) (stepA k y) + 1) &&
    decide (look t x y ≤ look t (stepB k x) (stepB k y) + 1) &&
    (decide (x ≠ y) || decide (look t x y = 0)) &&
    (decide (x ≠ 0) || decide (y = 0) || decide (4 * k + 8 ≤ look t x y))

def checkSync (k : ℕ) (w : List Bool) : Bool :=
  (List.range (3 * k + 6)).all fun i => decide (run k i w = run k 0 w)

theorem holds_of (k : ℕ) (t : List (List ℕ)) (sw : List Bool) (j : ℕ)
    (h1 : checkPot k t = true) (h2 : checkSync k sw = true)
    (h3 : j < 3 * k + 6 ∧ j ≠ 0 ∧ run k 0 (witness k) = run k j (witness k)) : HoldsAt k := by
  have hP : ∀ x, x < 3 * k + 6 → ∀ y, y < 3 * k + 6 →
      look t x y ≤ look t (stepA k x) (stepA k y) + 1 ∧
      look t x y ≤ look t (stepB k x) (stepB k y) + 1 ∧
      (x ≠ y ∨ look t x y = 0) ∧ (x ≠ 0 ∨ y = 0 ∨ 4 * k + 8 ≤ look t x y) := by
    intro x hx y hy
    unfold checkPot at h1
    rw [List.all_eq_true] at h1
    have := h1 x (List.mem_range.2 hx)
    rw [List.all_eq_true] at this
    have := this y (List.mem_range.2 hy)
    simpa [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc, or_assoc] using this
  have hwl : (witness k).length = 4 * k + 8 := by
    simp [witness]
    omega
  refine ⟨⟨sw, ?_⟩, ⟨j, h3⟩, ?_⟩
  · intro i i' hi hi'
    unfold checkSync at h2
    rw [List.all_eq_true] at h2
    have a := h2 i (List.mem_range.2 hi)
    have b := h2 i' (List.mem_range.2 hi')
    simp only [decide_eq_true_eq] at a b
    rw [a, b]
  · rintro w ⟨j', hj', hj0, hrun⟩
    have hb := pot_bound k (look t) (fun x hx y hy => (hP x hx y hy).1)
      (fun x hx y hy => (hP x hx y hy).2.1)
      (fun x hx => by
        rcases (hP x hx x hx).2.2.1 with h | h
        · exact absurd rfl h
        · exact h) w 0 j' (by omega) hj' hrun
    rcases (hP 0 (by omega) j' hj').2.2.2 with h | h | h
    · exact absurd rfl h
    · exact absurd h hj0
    · omega

def tbl1 : List (List ℕ) :=
  [[0, 12, 12, 12, 12, 12, 12, 12, 12],
   [12, 0, 12, 11, 12, 12, 6, 12, 11],
   [12, 12, 0, 12, 10, 7, 12, 5, 10],
   [12, 11, 12, 0, 8, 9, 1, 9, 4],
   [12, 12, 10, 8, 0, 2, 8, 1, 3],
   [12, 12, 7, 9, 2, 0, 11, 2, 2],
   [12, 6, 12, 1, 8, 11, 0, 10, 6],
   [12, 12, 5, 9, 1, 2, 10, 0, 5],
   [12, 11, 10, 4, 3, 2, 6, 5, 0]]
def sw1 : List Bool :=
  [true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true]
def tbl2 : List (List ℕ) :=
  [[0, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16],
   [16, 0, 16, 15, 16, 16, 16, 16, 8, 16, 15, 16],
   [16, 16, 0, 16, 14, 16, 16, 9, 16, 7, 16, 14],
   [16, 15, 16, 0, 16, 13, 10, 16, 1, 16, 6, 13],
   [16, 16, 14, 16, 0, 11, 12, 2, 16, 1, 12, 5],
   [16, 16, 16, 13, 11, 0, 3, 11, 15, 11, 2, 4],
   [16, 16, 16, 10, 12, 3, 0, 16, 10, 14, 3, 3],
   [16, 16, 9, 16, 2, 11, 16, 0, 16, 2, 15, 4],
   [16, 8, 16, 1, 16, 15, 10, 16, 0, 16, 8, 15],
   [16, 16, 7, 16, 1, 11, 14, 2, 16, 0, 14, 7],
   [16, 15, 16, 6, 12, 2, 3, 15, 8, 14, 0, 8],
   [16, 16, 14, 13, 5, 4, 3, 4, 15, 7, 8, 0]]
def sw2 : List Bool :=
  [true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true]
def tbl3 : List (List ℕ) :=
  [[0, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20],
   [20, 0, 20, 19, 20, 20, 20, 20, 20, 20, 10, 20, 19, 20, 20],
   [20, 20, 0, 20, 18, 20, 20, 20, 20, 11, 20, 9, 20, 18, 20],
   [20, 19, 20, 0, 20, 17, 20, 20, 12, 20, 1, 20, 8, 20, 17],
   [20, 20, 18, 20, 0, 20, 16, 13, 20, 2, 20, 1, 20, 7, 16],
   [20, 20, 20, 17, 20, 0, 14, 15, 3, 20, 19, 20, 2, 15, 6],
   [20, 20, 20, 20, 16, 14, 0, 4, 14, 20, 20, 18, 14, 3, 5],
   [20, 20, 20, 20, 13, 15, 4, 0, 20, 13, 20, 13, 19, 4, 4],
   [20, 20, 20, 12, 20, 3, 14, 20, 0, 20, 12, 20, 3, 20, 5],
   [20, 20, 11, 20, 2, 20, 20, 13, 20, 0, 20, 2, 20, 6, 20],
   [20, 10, 20, 1, 20, 19, 20, 20, 12, 20, 0, 20, 10, 20, 19],
   [20, 20, 9, 20, 1, 20, 18, 13, 20, 2, 20, 0, 20, 9, 18],
   [20, 19, 20, 8, 20, 2, 14, 19, 3, 20, 10, 20, 0, 19, 10],
   [20, 20, 18, 20, 7, 15, 3, 4, 20, 6, 20, 9, 19, 0, 11],
   [20, 20, 20, 17, 16, 6, 5, 4, 5, 20, 19, 18, 10, 11, 0]]
def sw3 : List Bool :=
  [true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true]
def tbl4 : List (List ℕ) :=
  [[0, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
   [24, 0, 24, 23, 24, 24, 24, 24, 24, 24, 24, 24, 12, 24, 23, 24, 24, 24],
   [24, 24, 0, 24, 22, 24, 24, 24, 24, 24, 24, 13, 24, 11, 24, 22, 24, 24],
   [24, 23, 24, 0, 24, 21, 24, 24, 24, 24, 14, 24, 1, 24, 10, 24, 21, 24],
   [24, 24, 22, 24, 0, 24, 20, 24, 24, 15, 24, 2, 24, 1, 24, 9, 24, 20],
   [24, 24, 24, 21, 24, 0, 24, 19, 16, 24, 3, 24, 23, 24, 2, 24, 8, 19],
   [24, 24, 24, 24, 20, 24, 0, 17, 18, 4, 24, 24, 24, 22, 24, 3, 18, 7],
   [24, 24, 24, 24, 24, 19, 17, 0, 5, 17, 24, 24, 24, 24, 23, 17, 4, 6],
   [24, 24, 24, 24, 24, 16, 18, 5, 0, 24, 16, 24, 24, 24, 16, 24, 5, 5],
   [24, 24, 24, 24, 15, 24, 4, 17, 24, 0, 24, 15, 24, 15, 24, 4, 24, 6],
   [24, 24, 24, 14, 24, 3, 24, 24, 16, 24, 0, 24, 14, 24, 3, 24, 7, 24],
   [24, 24, 13, 24, 2, 24, 24, 24, 24, 15, 24, 0, 24, 2, 24, 8, 24, 24],
   [24, 12, 24, 1, 24, 23, 24, 24, 24, 24, 14, 24, 0, 24, 12, 24, 23, 24],
   [24, 24, 11, 24, 1, 24, 22, 24, 24, 15, 24, 2, 24, 0, 24, 11, 24, 22],
   [24, 23, 24, 10, 24, 2, 24, 23, 16, 24, 3, 24, 12, 24, 0, 24, 12, 23],
   [24, 24, 22, 24, 9, 24, 3, 17, 24, 4, 24, 8, 24, 11, 24, 0, 24, 13],
   [24, 24, 24, 21, 24, 8, 18, 4, 5, 24, 7, 24, 23, 24, 12, 24, 0, 14],
   [24, 24, 24, 24, 20, 19, 7, 6, 5, 6, 24, 24, 24, 22, 23, 13, 14, 0]]
def sw4 : List Bool :=
  [true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true]
def tbl5 : List (List ℕ) :=
  [[0, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28],
   [28, 0, 28, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 14, 28, 27, 28, 28, 28, 28],
   [28, 28, 0, 28, 26, 28, 28, 28, 28, 28, 28, 28, 28, 15, 28, 13, 28, 26, 28, 28, 28],
   [28, 27, 28, 0, 28, 25, 28, 28, 28, 28, 28, 28, 16, 28, 1, 28, 12, 28, 25, 28, 28],
   [28, 28, 26, 28, 0, 28, 24, 28, 28, 28, 28, 17, 28, 2, 28, 1, 28, 11, 28, 24, 28],
   [28, 28, 28, 25, 28, 0, 28, 23, 28, 28, 18, 28, 3, 28, 27, 28, 2, 28, 10, 28, 23],
   [28, 28, 28, 28, 24, 28, 0, 28, 22, 19, 28, 4, 28, 28, 28, 26, 28, 3, 28, 9, 22],
   [28, 28, 28, 28, 28, 23, 28, 0, 20, 21, 5, 28, 28, 28, 28, 28, 27, 28, 4, 21, 8],
   [28, 28, 28, 28, 28, 28, 22, 20, 0, 6, 20, 28, 28, 28, 28, 28, 28, 28, 20, 5, 7],
   [28, 28, 28, 28, 28, 28, 19, 21, 6, 0, 28, 19, 28, 28, 28, 28, 28, 19, 28, 6, 6],
   [28, 28, 28, 28, 28, 18, 28, 5, 20, 28, 0, 28, 18, 28, 28, 28, 18, 28, 5, 28, 7],
   [28, 28, 28, 28, 17, 28, 4, 28, 28, 19, 28, 0, 28, 17, 28, 17, 28, 4, 28, 8, 28],
   [28, 28, 28, 16, 28, 3, 28, 28, 28, 28, 18, 28, 0, 28, 16, 28, 3, 28, 9, 28, 28],
   [28, 28, 15, 28, 2, 28, 28, 28, 28, 28, 28, 17, 28, 0, 28, 2, 28, 10, 28, 28, 28],
   [28, 14, 28, 1, 28, 27, 28, 28, 28, 28, 28, 28, 16, 28, 0, 28, 14, 28, 27, 28, 28],
   [28, 28, 13, 28, 1, 28, 26, 28, 28, 28, 28, 17, 28, 2, 28, 0, 28, 13, 28, 26, 28],
   [28, 27, 28, 12, 28, 2, 28, 27, 28, 28, 18, 28, 3, 28, 14, 28, 0, 28, 14, 28, 27],
   [28, 28, 26, 28, 11, 28, 3, 28, 28, 19, 28, 4, 28, 10, 28, 13, 28, 0, 28, 15, 28],
   [28, 28, 28, 25, 28, 10, 28, 4, 20, 28, 5, 28, 9, 28, 27, 28, 14, 28, 0, 28, 16],
   [28, 28, 28, 28, 24, 28, 9, 21, 5, 6, 28, 8, 28, 28, 28, 26, 28, 15, 28, 0, 17],
   [28, 28, 28, 28, 28, 23, 22, 8, 7, 6, 7, 28, 28, 28, 28, 28, 27, 28, 16, 17, 0]]
def sw5 : List Bool :=
  [true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true]

theorem h1 : HoldsAt 1 := holds_of 1 tbl1 sw1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem h2 : HoldsAt 2 := holds_of 2 tbl2 sw2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem h3 : HoldsAt 3 := holds_of 3 tbl3 sw3 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem h4 : HoldsAt 4 := holds_of 4 tbl4 sw4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem h5 : HoldsAt 5 := holds_of 5 tbl5 sw5 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem smallK : SmallK := by
  intro k hk1 hk5
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end SzykulaSmall


namespace SzykulaLarge

open Boundless.Problems.Curated.SzykulaCompressSeries

def Le (k u v M : ℕ) : Prop :=
  u = v
  ∨ 4*k+8 ≤ M
  ∨ (u+v = 2*k+7 ∧ 3 ≤ u ∧ u ≤ k+3 ∧ u ≤ M+2)
  ∨ (v = u+2*k+1 ∧ 4 ≤ u ∧ u ≤ k+4 ∧ u ≤ M+3)
  ∨ (u+v = 4*k+8 ∧ 2*k+5 ≤ v ∧ v ≤ 3*k+4 ∧ v ≤ M+2*k+3)
  ∨ (1 ≤ u ∧ u ≤ k+2 ∧ v = 2*k+3+u ∧ 2*k+5 ≤ M+u)
  ∨ (u = k+3 ∧ v = 3*k+5 ∧ 2*k+5 ≤ M+u)
  ∨ (u+v = 2*k+5 ∧ 2 ≤ u ∧ u ≤ k+2 ∧ u+2*k+3 ≤ M)
  ∨ (u+v = 4*k+10 ∧ k+5 ≤ u ∧ u ≤ 2*k+3 ∧ u ≤ M+3)
  ∨ (2*k+5 ≤ u ∧ u ≤ 3*k+3 ∧ v = u+2 ∧ u ≤ M+2)
  ∨ (u = 3*k+4 ∧ v = 3*k+5 ∧ u ≤ M+2)
  ∨ (v = u+2 ∧ u ≤ 2*k+2 ∧ 4*k+8 ≤ M+u)
  ∨ (u = 2*k+4 ∧ v = 2*k+6 ∧ 4*k+8 ≤ M+u)
  ∨ (k+1 ≤ u ∧ u ≤ 2*k+1 ∧ u+v = 4*k+6 ∧ 4*k+8 ≤ M+u)
  ∨ (u ≤ k ∧ v = 2*k+5+u ∧ 4*k+8 ≤ M+u)
  ∨ (u = 6 ∧ v = 2*k+5 ∧ 4*k+6 ≤ M)
  ∨ (u = 5 ∧ v = 2*k+4 ∧ 4*k+7 ≤ M)
  ∨ (u = 7 ∧ v = 2*k+6 ∧ 4*k+7 ≤ M)
  ∨ (u = 2*k+5 ∧ v = 2*k+9 ∧ 4*k+6 ≤ M)
  ∨ (u = 2*k+4 ∧ v = 2*k+8 ∧ 4*k+7 ≤ M)
  ∨ (u = 2*k+6 ∧ v = 2*k+10 ∧ 4*k+7 ≤ M)

theorem stepA_cases (k x : ℕ) (hx : x < 3*k+6) :
    (x = 0 ∧ stepA k x = 0) ∨ (x = 2*k+5 ∧ stepA k x = 3)
    ∨ (x = 3*k+5 ∧ x % 2 = 0 ∧ stepA k x = x)
    ∨ (1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ stepA k x = x+1)
    ∨ (2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ stepA k x = x-1)
    ∨ (2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ stepA k x = x+1)
    ∨ (2*k+7 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 1 ∧ stepA k x = x-1) := by
  unfold stepA
  split_ifs
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega, by omega⟩))))))

theorem stepB_cases (k x : ℕ) (hx : x < 3*k+6) :
    (x = 2*k+4 ∧ stepB k x = 2)
    ∨ (x = 3*k+5 ∧ x % 2 = 1 ∧ stepB k x = x)
    ∨ (x ≤ 2*k+3 ∧ x % 2 = 0 ∧ stepB k x = x+1)
    ∨ (1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ stepB k x = x-1)
    ∨ (2*k+5 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 1 ∧ stepB k x = x+1)
    ∨ (2*k+6 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 0 ∧ stepB k x = x-1) := by
  unfold stepB
  split_ifs
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega, by omega⟩)))))

set_option maxHeartbeats 0 in
theorem coreA_0_1_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 0 ∧ a = 0) (cy : y = 2*k+5 ∧ b = 3)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_0_2_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 0 ∧ a = 0) (cy : y = 3*k+5 ∧ y % 2 = 0 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_0_3_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 0 ∧ a = 0) (cy : 1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_0_4_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 0 ∧ a = 0) (cy : 2 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_0_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 0 ∧ a = 0) (cy : 2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_0_6_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 0 ∧ a = 0) (cy : 2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_1_2_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 2*k+5 ∧ a = 3) (cy : y = 3*k+5 ∧ y % 2 = 0 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_1_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 2*k+5 ∧ a = 3) (cy : 2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_1_6_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 2*k+5 ∧ a = 3) (cy : 2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_3_1_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) (cy : y = 2*k+5 ∧ b = 3)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_3_1_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) (cy : y = 2*k+5 ∧ b = 3)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_3_2_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) (cy : y = 3*k+5 ∧ y % 2 = 0 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_3_3_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) (cy : 1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_3_4_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) (cy : 2 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_3_4_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) (cy : 2 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_3_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) (cy : 2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · rcases (show (y = x+2*k+1 ∧ 4 ≤ x ∧ x ≤ k+4 ∧ x ≤ (M+1)+3) ∨ (x+y = 2*k+7 ∧ 3 ≤ x ∧ x ≤ k+3 ∧ x ≤ (M+1)+2) by omega) with hh|hh
    · exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
    · exact Or.inr (Or.inr (Or.inl hh))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_3_6_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) (cy : 2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · rcases (show (x+y = 4*k+8 ∧ 2*k+5 ≤ y ∧ y ≤ 3*k+4 ∧ y ≤ (M+1)+2*k+3) ∨ (x = k+3 ∧ y = 3*k+5 ∧ 2*k+5 ≤ (M+1)+x) by omega) with hh|hh
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_4_1_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) (cy : y = 2*k+5 ∧ b = 3)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_4_1_eq (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) (cy : y = 2*k+5 ∧ b = 3)
    (hab : a = b) (h : Le k a a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_4_1_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) (cy : y = 2*k+5 ∧ b = 3)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_4_2_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) (cy : y = 3*k+5 ∧ y % 2 = 0 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_4_3_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) (cy : 1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_4_4_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) (cy : 2 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_4_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) (cy : 2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases (show (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ x+y = 4*k+6 ∧ 4*k+8 ≤ (M+1)+x) ∨ (y = x+2 ∧ x ≤ 2*k+2 ∧ 4*k+8 ≤ (M+1)+x) by omega) with hh|hh
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_4_6_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) (cy : 2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_5_1_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ a = x+1) (cy : y = 2*k+5 ∧ b = 3)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_5_2_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ a = x+1) (cy : y = 3*k+5 ∧ y % 2 = 0 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_5_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ a = x+1) (cy : 2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rcases (show (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2 ∧ x ≤ (M+1)+2) ∨ (x = 2*k+4 ∧ y = 2*k+6 ∧ 4*k+8 ≤ (M+1)+x) by omega) with hh|hh
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_5_6_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ a = x+1) (cy : 2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_5_6_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ a = x+1) (cy : 2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_6_2_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+7 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 1 ∧ a = x-1) (cy : y = 3*k+5 ∧ y % 2 = 0 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_6_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+7 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 1 ∧ a = x-1) (cy : 2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreA_6_6_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+7 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 1 ∧ a = x-1) (cy : 2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))

set_option maxHeartbeats 0 in
theorem coreB_0_1_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 2*k+4 ∧ a = 2) (cy : y = 3*k+5 ∧ y % 2 = 1 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_0_4_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 2*k+4 ∧ a = 2) (cy : 2*k+5 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 1 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_0_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x = 2*k+4 ∧ a = 2) (cy : 2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_2_0_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) (cy : y = 2*k+4 ∧ b = 2)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_2_0_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) (cy : y = 2*k+4 ∧ b = 2)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_2_1_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) (cy : y = 3*k+5 ∧ y % 2 = 1 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_2_2_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) (cy : y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_2_3_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) (cy : 1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_2_3_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) (cy : 1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_2_4_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) (cy : 2*k+5 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 1 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_2_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) (cy : 2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · rcases (show (x+y = 4*k+8 ∧ 2*k+5 ≤ y ∧ y ≤ 3*k+4 ∧ y ≤ (M+1)+2*k+3) ∨ (x = k+3 ∧ y = 3*k+5 ∧ 2*k+5 ≤ (M+1)+x) by omega) with hh|hh
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_3_0_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) (cy : y = 2*k+4 ∧ b = 2)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_3_0_eq (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) (cy : y = 2*k+4 ∧ b = 2)
    (hab : a = b) (h : Le k a a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_3_0_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) (cy : y = 2*k+4 ∧ b = 2)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_3_1_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) (cy : y = 3*k+5 ∧ y % 2 = 1 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_3_2_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) (cy : y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_3_3_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) (cy : 1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_3_4_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) (cy : 2*k+5 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 1 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_3_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) (cy : 2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_4_1_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+5 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 1 ∧ a = x+1) (cy : y = 3*k+5 ∧ y % 2 = 1 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_4_4_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+5 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 1 ∧ a = x+1) (cy : 2*k+5 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 1 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))

set_option maxHeartbeats 0 in
theorem coreB_4_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+5 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 1 ∧ a = x+1) (cy : 2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_4_5_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+5 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 1 ∧ a = x+1) (cy : 2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_5_1_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+6 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 0 ∧ a = x-1) (cy : y = 3*k+5 ∧ y % 2 = 1 ∧ b = y)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_5_4_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+6 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 0 ∧ a = x-1) (cy : 2*k+5 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 1 ∧ b = y+1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

set_option maxHeartbeats 0 in
theorem coreB_5_5_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : 2*k+6 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 0 ∧ a = x-1) (cy : 2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ b = y-1)
    (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  unfold Le at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exfalso; omega
  · exact Or.inr (Or.inl (by omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))))))))))))
  · exfalso; omega
  · exfalso; omega

theorem coreA_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : (x = 0 ∧ a = 0) ∨ (x = 2*k+5 ∧ a = 3) ∨ (x = 3*k+5 ∧ x % 2 = 0 ∧ a = x) ∨ (1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) ∨ (2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) ∨ (2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ a = x+1) ∨ (2*k+7 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 1 ∧ a = x-1))
    (cy : (y = 0 ∧ b = 0) ∨ (y = 2*k+5 ∧ b = 3) ∨ (y = 3*k+5 ∧ y % 2 = 0 ∧ b = y) ∨ (1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y+1) ∨ (2 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y-1) ∨ (2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ b = y+1) ∨ (2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)) (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  rcases cx with cx|cx|cx|cx|cx|cx|cx
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreA_0_1_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_0_2_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_0_3_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_0_4_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_0_5_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_0_6_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exact coreA_1_2_lt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exact coreA_1_5_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_1_6_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreA_3_1_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_3_2_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_3_3_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_3_4_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_3_5_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_3_6_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreA_4_1_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_4_2_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_4_3_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_4_4_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_4_5_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_4_6_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exact coreA_5_2_lt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exact coreA_5_5_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_5_6_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exact coreA_6_2_lt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exact coreA_6_5_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreA_6_6_lt k x y M a b hk hx hy hxy cx cy hab h

theorem coreA_eq (k x y M a : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : (x = 0 ∧ a = 0) ∨ (x = 2*k+5 ∧ a = 3) ∨ (x = 3*k+5 ∧ x % 2 = 0 ∧ a = x) ∨ (1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) ∨ (2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) ∨ (2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ a = x+1) ∨ (2*k+7 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 1 ∧ a = x-1))
    (cy : (y = 0 ∧ a = 0) ∨ (y = 2*k+5 ∧ a = 3) ∨ (y = 3*k+5 ∧ y % 2 = 0 ∧ a = y) ∨ (1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ a = y+1) ∨ (2 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 0 ∧ a = y-1) ∨ (2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ a = y+1) ∨ (2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ a = y-1)) (h : Le k a a M) : Le k x y (M+1) := by
  have hab : a = a := rfl
  rcases cx with cx|cx|cx|cx|cx|cx|cx
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreA_4_1_eq k x y M a a hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

theorem coreA_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : (x = 0 ∧ a = 0) ∨ (x = 2*k+5 ∧ a = 3) ∨ (x = 3*k+5 ∧ x % 2 = 0 ∧ a = x) ∨ (1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x+1) ∨ (2 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x-1) ∨ (2*k+4 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 0 ∧ a = x+1) ∨ (2*k+7 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 1 ∧ a = x-1))
    (cy : (y = 0 ∧ b = 0) ∨ (y = 2*k+5 ∧ b = 3) ∨ (y = 3*k+5 ∧ y % 2 = 0 ∧ b = y) ∨ (1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y+1) ∨ (2 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y-1) ∨ (2*k+4 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 0 ∧ b = y+1) ∨ (2*k+7 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 1 ∧ b = y-1)) (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  rcases cx with cx|cx|cx|cx|cx|cx|cx
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreA_3_1_gt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exact coreA_3_4_gt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreA_4_1_gt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreA_5_1_gt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact coreA_5_6_gt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

theorem localA (k x y M : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (h : Le k (min (stepA k x) (stepA k y)) (max (stepA k x) (stepA k y)) M) :
    Le k (min x y) (max x y) (M+1) := by
  have cx := stepA_cases k x hx
  have cy := stepA_cases k y hy
  generalize stepA k x = a at cx h
  generalize stepA k y = b at cy h
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [min_eq_left hxy.le, max_eq_right hxy.le]
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [min_eq_left hab.le, max_eq_right hab.le] at h
      exact coreA_lt k x y M a b hk hx hy hxy cx cy hab h
    · rw [min_self, max_self] at h
      exact coreA_eq k x y M a hk hx hy hxy cx cy h
    · rw [min_eq_right hab.le, max_eq_left hab.le] at h
      exact coreA_gt k x y M a b hk hx hy hxy cx cy hab h
  · rw [min_self, max_self]; exact Or.inl rfl
  · rw [min_eq_right hxy.le, max_eq_left hxy.le]
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [min_eq_left hab.le, max_eq_right hab.le] at h
      exact coreA_gt k y x M b a hk hy hx hxy cy cx hab h
    · rw [min_self, max_self] at h
      exact coreA_eq k y x M a hk hy hx hxy cy cx h
    · rw [min_eq_right hab.le, max_eq_left hab.le] at h
      exact coreA_lt k y x M b a hk hy hx hxy cy cx hab h

theorem coreB_lt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : (x = 2*k+4 ∧ a = 2) ∨ (x = 3*k+5 ∧ x % 2 = 1 ∧ a = x) ∨ (x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) ∨ (1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) ∨ (2*k+5 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 1 ∧ a = x+1) ∨ (2*k+6 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 0 ∧ a = x-1))
    (cy : (y = 2*k+4 ∧ b = 2) ∨ (y = 3*k+5 ∧ y % 2 = 1 ∧ b = y) ∨ (y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y+1) ∨ (1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y-1) ∨ (2*k+5 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 1 ∧ b = y+1) ∨ (2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ b = y-1)) (hab : a < b) (h : Le k a b M) : Le k x y (M+1) := by
  rcases cx with cx|cx|cx|cx|cx|cx
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreB_0_1_lt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exact coreB_0_4_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_0_5_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exact coreB_2_0_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_2_1_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_2_2_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_2_3_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_2_4_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_2_5_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exact coreB_3_0_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_3_1_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_3_2_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_3_3_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_3_4_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_3_5_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreB_4_1_lt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exact coreB_4_4_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_4_5_lt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exact coreB_5_1_lt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exact coreB_5_4_lt k x y M a b hk hx hy hxy cx cy hab h
    · exact coreB_5_5_lt k x y M a b hk hx hy hxy cx cy hab h

theorem coreB_eq (k x y M a : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : (x = 2*k+4 ∧ a = 2) ∨ (x = 3*k+5 ∧ x % 2 = 1 ∧ a = x) ∨ (x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) ∨ (1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) ∨ (2*k+5 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 1 ∧ a = x+1) ∨ (2*k+6 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 0 ∧ a = x-1))
    (cy : (y = 2*k+4 ∧ a = 2) ∨ (y = 3*k+5 ∧ y % 2 = 1 ∧ a = y) ∨ (y ≤ 2*k+3 ∧ y % 2 = 0 ∧ a = y+1) ∨ (1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ a = y-1) ∨ (2*k+5 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 1 ∧ a = y+1) ∨ (2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ a = y-1)) (h : Le k a a M) : Le k x y (M+1) := by
  have hab : a = a := rfl
  rcases cx with cx|cx|cx|cx|cx|cx
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exact coreB_3_0_eq k x y M a a hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

theorem coreB_gt (k x y M a b : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hxy : x < y) (cx : (x = 2*k+4 ∧ a = 2) ∨ (x = 3*k+5 ∧ x % 2 = 1 ∧ a = x) ∨ (x ≤ 2*k+3 ∧ x % 2 = 0 ∧ a = x+1) ∨ (1 ≤ x ∧ x ≤ 2*k+3 ∧ x % 2 = 1 ∧ a = x-1) ∨ (2*k+5 ≤ x ∧ x < 3*k+5 ∧ x % 2 = 1 ∧ a = x+1) ∨ (2*k+6 ≤ x ∧ x ≤ 3*k+5 ∧ x % 2 = 0 ∧ a = x-1))
    (cy : (y = 2*k+4 ∧ b = 2) ∨ (y = 3*k+5 ∧ y % 2 = 1 ∧ b = y) ∨ (y ≤ 2*k+3 ∧ y % 2 = 0 ∧ b = y+1) ∨ (1 ≤ y ∧ y ≤ 2*k+3 ∧ y % 2 = 1 ∧ b = y-1) ∨ (2*k+5 ≤ y ∧ y < 3*k+5 ∧ y % 2 = 1 ∧ b = y+1) ∨ (2*k+6 ≤ y ∧ y ≤ 3*k+5 ∧ y % 2 = 0 ∧ b = y-1)) (hab : b < a) (h : Le k b a M) : Le k x y (M+1) := by
  rcases cx with cx|cx|cx|cx|cx|cx
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exact coreB_2_0_gt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exact coreB_2_3_gt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exact coreB_3_0_gt k x y M a b hk hx hy hxy cx cy hab h
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact coreB_4_5_gt k x y M a b hk hx hy hxy cx cy hab h
  · rcases cy with cy|cy|cy|cy|cy|cy
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega

theorem localB (k x y M : ℕ) (hk : 6 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (h : Le k (min (stepB k x) (stepB k y)) (max (stepB k x) (stepB k y)) M) :
    Le k (min x y) (max x y) (M+1) := by
  have cx := stepB_cases k x hx
  have cy := stepB_cases k y hy
  generalize stepB k x = a at cx h
  generalize stepB k y = b at cy h
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [min_eq_left hxy.le, max_eq_right hxy.le]
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [min_eq_left hab.le, max_eq_right hab.le] at h
      exact coreB_lt k x y M a b hk hx hy hxy cx cy hab h
    · rw [min_self, max_self] at h
      exact coreB_eq k x y M a hk hx hy hxy cx cy h
    · rw [min_eq_right hab.le, max_eq_left hab.le] at h
      exact coreB_gt k x y M a b hk hx hy hxy cx cy hab h
  · rw [min_self, max_self]; exact Or.inl rfl
  · rw [min_eq_right hxy.le, max_eq_left hxy.le]
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [min_eq_left hab.le, max_eq_right hab.le] at h
      exact coreB_gt k y x M b a hk hy hx hxy cy cx hab h
    · rw [min_self, max_self] at h
      exact coreB_eq k y x M a hk hy hx hxy cy cx h
    · rw [min_eq_right hab.le, max_eq_left hab.le] at h
      exact coreB_lt k y x M b a hk hy hx hxy cy cx hab h


def T (k i : ℕ) : ℕ := stepA k (stepB k i)
def U (k i : ℕ) : ℕ := stepB k (stepA k i)
def wT (m : ℕ) : List Bool := (List.replicate m [true, false]).flatten
def wU (m : ℕ) : List Bool := (List.replicate m [false, true]).flatten

theorem run_append (k i : ℕ) (w1 w2 : List Bool) :
    run k i (w1 ++ w2) = run k (run k i w1) w2 := by
  simp [run, List.foldl_append]

theorem wT_add (a b : ℕ) : wT (a + b) = wT a ++ wT b := by
  unfold wT; rw [List.replicate_add, List.flatten_append]

theorem wU_add (a b : ℕ) : wU (a + b) = wU a ++ wU b := by
  unfold wU; rw [List.replicate_add, List.flatten_append]

theorem run_wT_add (k i a b : ℕ) : run k i (wT (a + b)) = run k (run k i (wT a)) (wT b) := by
  rw [wT_add, run_append]

theorem run_wU_add (k i a b : ℕ) : run k i (wU (a + b)) = run k (run k i (wU a)) (wU b) := by
  rw [wU_add, run_append]

theorem run_wT_zero (k i : ℕ) : run k i (wT 0) = i := rfl
theorem run_wU_zero (k i : ℕ) : run k i (wU 0) = i := rfl
theorem run_wT_one (k i : ℕ) : run k i (wT 1) = T k i := rfl
theorem run_wU_one (k i : ℕ) : run k i (wU 1) = U k i := rfl

theorem run_wT_succ (k i m : ℕ) : run k i (wT (m + 1)) = run k (T k i) (wT m) := by
  rw [Nat.add_comm, wT_add, run_append, run_wT_one]

theorem run_wU_succ (k i m : ℕ) : run k i (wU (m + 1)) = run k (U k i) (wU m) := by
  rw [Nat.add_comm, wU_add, run_append, run_wU_one]

/-! one-step facts -/

theorem T_even_lo {k i : ℕ} (h0 : i % 2 = 0) (h1 : i ≤ 2*k+2) : T k i = i + 2 := by
  have hb : stepB k i = i + 1 := by unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [T, hb]; unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem T_odd_lo {k i : ℕ} (h0 : i % 2 = 1) (h1 : 3 ≤ i) (h2 : i ≤ 2*k+3) : T k i = i - 2 := by
  have hb : stepB k i = i - 1 := by unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [T, hb]; unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem T_one (k : ℕ) : T k 1 = 0 := by
  have hb : stepB k 1 = 0 := by unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [T, hb]; unfold stepA; simp

theorem T_s (k : ℕ) : T k (2*k+4) = 1 := by
  have hb : stepB k (2*k+4) = 2 := by unfold stepB; simp
  rw [T, hb]; unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_odd_lo {k i : ℕ} (h0 : i % 2 = 1) (h1 : i ≤ 2*k+1) : U k i = i + 2 := by
  have ha : stepA k i = i + 1 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_top (k : ℕ) : U k (2*k+3) = 2 := by
  have ha : stepA k (2*k+3) = 2*k+4 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; simp

theorem U_even_lo {k i : ℕ} (h0 : i % 2 = 0) (h1 : 2 ≤ i) (h2 : i ≤ 2*k+2) : U k i = i - 2 := by
  have ha : stepA k i = i - 1 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_zero (k : ℕ) : U k 0 = 1 := by
  have ha : stepA k 0 = 0 := by unfold stepA; simp
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_s (k : ℕ) (hk : 1 ≤ k) : U k (2*k+4) = 2*k+6 := by
  have ha : stepA k (2*k+4) = 2*k+5 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_t (k : ℕ) : U k (2*k+5) = 2 := by
  have ha : stepA k (2*k+5) = 3 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_even_P2 {k i : ℕ} (h0 : i % 2 = 0) (h1 : 2*k+6 ≤ i) (h2 : i + 2 ≤ 3*k+5) :
    U k i = i + 2 := by
  have ha : stepA k i = i + 1 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_odd_P2 {k i : ℕ} (h0 : i % 2 = 1) (h1 : 2*k+7 ≤ i) (h2 : i ≤ 3*k+5) :
    U k i = i - 2 := by
  have ha : stepA k i = i - 1 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_top_odd {k : ℕ} (h0 : (3*k+5) % 2 = 1) (hk : 1 ≤ k) : U k (3*k+4) = 3*k+5 := by
  have ha : stepA k (3*k+4) = 3*k+5 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem U_top_even {k : ℕ} (h0 : (3*k+5) % 2 = 0) (hk : 1 ≤ k) : U k (3*k+5) = 3*k+4 := by
  have ha : stepA k (3*k+5) = 3*k+5 := by unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [U, ha]; unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

/-! iterated segments -/

theorem Tm_even (k r : ℕ) : ∀ i, i % 2 = 0 → i + 2*r ≤ 2*k+4 → run k i (wT r) = i + 2*r := by
  induction r with
  | zero => intro i _ _; rfl
  | succ r ih =>
    intro i h0 h1
    rw [run_wT_succ, T_even_lo h0 (by omega), ih _ (by omega) (by omega)]; omega

theorem Tm_odd (k r : ℕ) : ∀ i, i % 2 = 1 → 2*r+1 ≤ i → i ≤ 2*k+3 → run k i (wT r) = i - 2*r := by
  induction r with
  | zero => intro i _ _ _; rfl
  | succ r ih =>
    intro i h0 h1 h2
    rw [run_wT_succ, T_odd_lo h0 (by omega) h2, ih _ (by omega) (by omega) (by omega)]; omega

theorem Um_odd (k r : ℕ) : ∀ i, i % 2 = 1 → i + 2*r ≤ 2*k+3 → run k i (wU r) = i + 2*r := by
  induction r with
  | zero => intro i _ _; rfl
  | succ r ih =>
    intro i h0 h1
    rw [run_wU_succ, U_odd_lo h0 (by omega), ih _ (by omega) (by omega)]; omega

theorem Um_even (k r : ℕ) : ∀ i, i % 2 = 0 → 2*r ≤ i → i ≤ 2*k+2 → run k i (wU r) = i - 2*r := by
  induction r with
  | zero => intro i _ _ _; rfl
  | succ r ih =>
    intro i h0 h1 h2
    rw [run_wU_succ, U_even_lo h0 (by omega) h2, ih _ (by omega) (by omega) (by omega)]; omega

theorem Um_even_P2 (k r : ℕ) : ∀ i, i % 2 = 0 → 2*k+6 ≤ i → i + 2*r ≤ 3*k+5 →
    run k i (wU r) = i + 2*r := by
  induction r with
  | zero => intro i _ _ _; rfl
  | succ r ih =>
    intro i h0 h1 h2
    rw [run_wU_succ, U_even_P2 h0 h1 (by omega), ih _ (by omega) (by omega) (by omega)]; omega

theorem Um_odd_P2 (k r : ℕ) : ∀ i, i % 2 = 1 → 2*k+5+2*r ≤ i → i ≤ 3*k+5 →
    run k i (wU r) = i - 2*r := by
  induction r with
  | zero => intro i _ _ _; rfl
  | succ r ih =>
    intro i h0 h1 h2
    rw [run_wU_succ, U_odd_P2 h0 (by omega) h2, ih _ (by omega) (by omega) (by omega)]; omega

/-! composite runs -/

/-- `U^{k+1}` takes `q_{2k+6}` round `P2` back to `q_2`. -/
theorem Um_P2_round (k : ℕ) (hk : 1 ≤ k) : run k (2*k+6) (wU (k+1)) = 2 := by
  obtain ⟨q, hq | hq⟩ : ∃ q, k = 2*q+2 ∨ k = 2*q+1 := ⟨(k-1)/2, by omega⟩
  · have h1 : run k (2*k+6) (wU q) = 3*k+4 := by
      rw [Um_even_P2 k q _ (by omega) (by omega) (by omega)]; omega
    have h2 : U k (3*k+4) = 3*k+5 := U_top_odd (by omega) hk
    have h3 : run k (3*k+5) (wU (q+1)) = 2*k+5 := by
      rw [Um_odd_P2 k (q+1) _ (by omega) (by omega) (by omega)]; omega
    rw [show k+1 = q + (1 + ((q+1) + 1)) by omega, run_wU_add k _ q, h1,
      run_wU_add k _ 1, run_wU_one, h2, run_wU_add k _ (q+1) 1, h3, run_wU_one, U_t]
  · have h1 : run k (2*k+6) (wU q) = 3*k+5 := by
      rw [Um_even_P2 k q _ (by omega) (by omega) (by omega)]; omega
    have h2 : U k (3*k+5) = 3*k+4 := U_top_even (by omega) hk
    have h3 : run k (3*k+4) (wU q) = 2*k+5 := by
      rw [Um_odd_P2 k q _ (by omega) (by omega) (by omega)]; omega
    rw [show k+1 = q + (1 + (q + 1)) by omega, run_wU_add k _ q, h1,
      run_wU_add k _ 1, run_wU_one, h2, run_wU_add k _ q 1, h3, run_wU_one, U_t]

theorem Um_s (k : ℕ) (hk : 1 ≤ k) : run k (2*k+4) (wU (k+2)) = 2 := by
  rw [show k+2 = (k+1)+1 by omega, run_wU_succ, U_s k hk, Um_P2_round k hk]

theorem T_from_zero (k : ℕ) : run k 0 (wT (k+2)) = 2*k+4 := by
  rw [Tm_even k (k+2) 0 (by omega) (by omega)]; omega

theorem T_from_two (k : ℕ) : run k 2 (wT (k+2)) = 1 := by
  have h1 : run k 2 (wT (k+1)) = 2*k+4 := by
    rw [Tm_even k (k+1) 2 (by omega) (by omega)]; omega
  rw [show k+2 = (k+1)+1 by omega, run_wT_add k _ (k+1) 1, h1, run_wT_one, T_s]

theorem U_from_one (k : ℕ) : run k 1 (wU (k+2)) = 2 := by
  have h1 : run k 1 (wU (k+1)) = 2*k+3 := by
    rw [Um_odd k (k+1) 1 (by omega) (by omega)]; omega
  rw [show k+2 = (k+1)+1 by omega, run_wU_add k _ (k+1) 1, h1, run_wU_one, U_top]

theorem witness_eq (k : ℕ) : witness k = wT (k+2) ++ wU (k+2) := rfl

theorem compress (k : ℕ) (hk : 1 ≤ k) : run k 0 (witness k) = run k 2 (witness k) := by
  rw [witness_eq, run_append, run_append, T_from_zero, T_from_two, Um_s k hk, U_from_one]

/-! synchronization -/

theorem T_P2_odd {k i : ℕ} (h0 : i % 2 = 1) (h1 : 2*k+5 ≤ i) (h2 : i + 2 ≤ 3*k+5) :
    T k i = i + 2 := by
  have hb : stepB k i = i + 1 := by unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [T, hb]; unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem T_P2_top {k : ℕ} (h0 : (3*k+4) % 2 = 1) (hk : 1 ≤ k) : T k (3*k+4) = 3*k+5 := by
  have hb : stepB k (3*k+4) = 3*k+5 := by unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [T, hb]; unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem T_P2_e {k : ℕ} (h0 : (3*k+5) % 2 = 1) (hk : 1 ≤ k) : T k (3*k+5) = 3*k+4 := by
  have hb : stepB k (3*k+5) = 3*k+5 := by unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [T, hb]; unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem T_P2_even {k i : ℕ} (h0 : i % 2 = 0) (h1 : 2*k+8 ≤ i) (h2 : i ≤ 3*k+5) :
    T k i = i - 2 := by
  have hb : stepB k i = i - 1 := by unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [T, hb]; unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem T_2k6 (k : ℕ) (hk : 1 ≤ k) : T k (2*k+6) = 3 := by
  have hb : stepB k (2*k+6) = 2*k+5 := by unfold stepB; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all
  rw [T, hb]; unfold stepA; split_ifs <;> first | omega | (exfalso; simp_all) | simp_all

theorem T_cases (k i : ℕ) (hk : 6 ≤ k) (hi : i < 3*k+6) :
    (i % 2 = 0 ∧ i ≤ 2*k+2 ∧ T k i = i+2) ∨ (i = 2*k+4 ∧ T k i = 1) ∨ (i = 1 ∧ T k i = 0)
    ∨ (i % 2 = 1 ∧ 3 ≤ i ∧ i ≤ 2*k+3 ∧ T k i = i-2)
    ∨ (i % 2 = 1 ∧ 2*k+5 ≤ i ∧ i+2 ≤ 3*k+5 ∧ T k i = i+2)
    ∨ (i = 3*k+4 ∧ i % 2 = 1 ∧ T k i = 3*k+5) ∨ (i = 3*k+5 ∧ i % 2 = 1 ∧ T k i = 3*k+4)
    ∨ (i % 2 = 0 ∧ 2*k+8 ≤ i ∧ i ≤ 3*k+5 ∧ T k i = i-2) ∨ (i = 2*k+6 ∧ T k i = 3) := by
  rcases (show (i % 2 = 0 ∧ i ≤ 2*k+2) ∨ i = 2*k+4 ∨ i = 1 ∨ (i % 2 = 1 ∧ 3 ≤ i ∧ i ≤ 2*k+3)
    ∨ (i % 2 = 1 ∧ 2*k+5 ≤ i ∧ i+2 ≤ 3*k+5) ∨ (i = 3*k+4 ∧ i % 2 = 1)
    ∨ (i = 3*k+5 ∧ i % 2 = 1) ∨ (i % 2 = 0 ∧ 2*k+8 ≤ i ∧ i ≤ 3*k+5) ∨ i = 2*k+6 by omega)
    with h|h|h|h|h|h|h|h|h
  · exact Or.inl ⟨h.1, h.2, T_even_lo h.1 h.2⟩
  · subst h; exact Or.inr (Or.inl ⟨rfl, T_s k⟩)
  · subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, T_one k⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, T_odd_lo h.1 h.2.1 h.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, T_P2_odd h.1 h.2.1 h.2.2⟩))))
  · obtain ⟨h1, h2⟩ := h; subst h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2, T_P2_top h2 (by omega)⟩)))))
  · obtain ⟨h1, h2⟩ := h; subst h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2, T_P2_e h2 (by omega)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h.1, h.2.1, h.2.2, T_P2_even h.1 h.2.1 h.2.2⟩)))))))
  · subst h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, T_2k6 k (by omega)⟩)))))))

def Cset (k i : ℕ) : Prop := (i % 2 = 0 ∧ i ≤ 2*k+4) ∨ i = 1

def hgt (k i : ℕ) : ℕ :=
  if (i % 2 = 0 ∧ i ≤ 2*k+4) ∨ i = 1 then 0
  else if i ≤ 2*k+3 then (i-1)/2
  else if i % 2 = 0 then (i-2*k-6)/2 + 2
  else 2*k + (3*k+5-i)

theorem step_hgt (k i : ℕ) (hk : 6 ≤ k) (hi : i < 3*k+6) :
    T k i < 3*k+6 ∧ (Cset k i → Cset k (T k i)) ∧ (¬ Cset k i → hgt k (T k i) < hgt k i) := by
  have c := T_cases k i hk hi
  generalize T k i = j at c
  unfold Cset hgt
  rcases c with ⟨h1, h2, h3⟩|⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3, h4⟩|⟨h1, h2, h3⟩|⟨h1, h2, h3⟩
    |⟨h1, h2, h3, h4⟩|⟨h1, h2⟩
  all_goals (refine ⟨by omega, by omega, ?_⟩; split_ifs <;> omega)

theorem hgt_zero {k i : ℕ} (h : Cset k i) : hgt k i = 0 := by
  unfold hgt; unfold Cset at h
  split_ifs
  rfl

theorem hgt_bound (k i : ℕ) (hk : 1 ≤ k) (hi : i < 3*k+6) : hgt k i ≤ 3*k := by
  unfold hgt; split_ifs <;> omega

theorem hgt_reach (k : ℕ) (hk : 6 ≤ k) (r : ℕ) :
    ∀ i, i < 3*k+6 → hgt k i ≤ r → Cset k (run k i (wT r)) := by
  induction r with
  | zero =>
    intro i hi h
    rw [run_wT_zero]
    by_contra hc
    have := (step_hgt k i hk hi).2.2 hc
    omega
  | succ r ih =>
    intro i hi h
    rw [run_wT_succ]
    obtain ⟨h1, h2, h3⟩ := step_hgt k i hk hi
    apply ih _ h1
    by_cases hc : Cset k i
    · rw [hgt_zero (h2 hc)]; omega
    · have := h3 hc; omega

def uw (k : ℕ) : List Bool := wT (k+2) ++ wU (k+3)

theorem U_two (k : ℕ) : U k 2 = 0 := by
  have := U_even_lo (k := k) (i := 2) (by omega) (by omega) (by omega); omega

theorem u_zero (k : ℕ) (hk : 1 ≤ k) : run k 0 (uw k) = 0 := by
  rw [uw, run_append, T_from_zero, show k+3 = (k+2)+1 by omega, run_wU_add k _ (k+2) 1, Um_s k hk,
    run_wU_one, U_two]

theorem u_two (k : ℕ) : run k 2 (uw k) = 0 := by
  rw [uw, run_append, T_from_two, show k+3 = (k+2)+1 by omega, run_wU_add k _ (k+2) 1, U_from_one,
    run_wU_one, U_two]

theorem U_from_zero (k : ℕ) : run k 0 (wU (k+3)) = 2 := by
  rw [show k+3 = 1+(k+2) by omega, run_wU_add k _ 1 (k+2), run_wU_one, U_zero, U_from_one]

theorem u_top (k : ℕ) : run k (2*k+3) (uw k) = 2 := by
  have h1 : run k (2*k+3) (wT (k+1)) = 1 := by
    rw [Tm_odd k (k+1) _ (by omega) (by omega) (by omega)]; omega
  rw [uw, run_append, show k+2 = (k+1)+1 by omega, run_wT_add k _ (k+1) 1, h1, run_wT_one, T_one,
    U_from_zero]

theorem u_odd (k q : ℕ) (hq : q ≤ k) : run k (2*q+1) (uw k) = 2*q+3 := by
  have h1 : run k (2*q+1) (wT q) = 1 := by
    rw [Tm_odd k q _ (by omega) (by omega) (by omega)]; omega
  have h2 : run k 0 (wT (k+1-q)) = 2*(k+1-q) := by
    rw [Tm_even k _ 0 (by omega) (by omega)]; omega
  have h3 : run k (2*(k+1-q)) (wU (k+1-q)) = 0 := by
    rw [Um_even k (k+1-q) _ (by omega) (by omega) (by omega)]; omega
  have h4 : run k 1 (wU (q+1)) = 2*q+3 := by
    rw [Um_odd k (q+1) 1 (by omega) (by omega)]; omega
  rw [uw, run_append, show k+2 = q+(1+(k+1-q)) by omega, run_wT_add k _ q, h1,
    run_wT_add k _ 1, run_wT_one, T_one, h2,
    show k+3 = (k+1-q)+(1+(q+1)) by omega, run_wU_add k _ (k+1-q), h3,
    run_wU_add k _ 1, run_wU_one, U_zero, h4]

theorem u_one (k : ℕ) : run k 1 (uw k) = 3 := by
  have h1 : run k 0 (wT (k+1)) = 2*k+2 := by
    rw [Tm_even k (k+1) 0 (by omega) (by omega)]; omega
  have h2 : run k (2*k+2) (wU (k+1)) = 0 := by
    rw [Um_even k (k+1) _ (by omega) (by omega) (by omega)]; omega
  have h3 : U k 1 = 3 := by
    have := U_odd_lo (k := k) (i := 1) (by omega) (by omega); omega
  rw [uw, run_append, show k+2 = 1+(k+1) by omega, run_wT_add k _ 1 (k+1), run_wT_one, T_one, h1,
    show k+3 = (k+1)+(1+1) by omega, run_wU_add k _ (k+1), h2, run_wU_add k _ 1 1,
    run_wU_one, run_wU_one, U_zero, h3]

theorem u_four (k : ℕ) : run k 4 (uw k) = 2 := by
  have h1 : run k 4 (wT k) = 2*k+4 := by
    rw [Tm_even k k 4 (by omega) (by omega)]; omega
  rw [uw, run_append, show k+2 = k+(1+1) by omega, run_wT_add k _ k, h1, run_wT_add k _ 1 1,
    run_wT_one, run_wT_one, T_s, T_one, U_from_zero]

theorem u_even (k j : ℕ) (h3 : 3 ≤ j) (hj : j ≤ k+2) : run k (2*j) (uw k) = 2*k+9-2*j := by
  have h1 : run k (2*j) (wT (k+2-j)) = 2*k+4 := by
    rw [Tm_even k (k+2-j) (2*j) (by omega) (by omega)]; omega
  have h2 : run k 0 (wT (j-2)) = 2*(j-2) := by
    rw [Tm_even k (j-2) 0 (by omega) (by omega)]; omega
  have h4 : run k (2*(j-2)) (wU (j-2)) = 0 := by
    rw [Um_even k (j-2) _ (by omega) (by omega) (by omega)]; omega
  have h5 : run k 1 (wU (k+4-j)) = 2*k+9-2*j := by
    rw [Um_odd k (k+4-j) 1 (by omega) (by omega)]; omega
  rw [uw, run_append, show k+2 = (k+2-j)+(1+(1+(j-2))) by omega, run_wT_add k _ (k+2-j), h1,
    run_wT_add k _ 1, run_wT_one, T_s, run_wT_add k _ 1, run_wT_one, T_one, h2,
    show k+3 = (j-2)+(1+(k+4-j)) by omega, run_wU_add k _ (j-2), h4,
    run_wU_add k _ 1, run_wU_one, U_zero, h5]

def Tset (k i : ℕ) : Prop := i = 0 ∨ i = 2 ∨ (i % 2 = 1 ∧ i ≤ 2*k+3)

def rho (k i : ℕ) : ℕ := if i = 0 then 0 else if i = 2 then 1 else 2 + (2*k+3-i)/2

theorem u_C (k i : ℕ) (hk : 1 ≤ k) (h : Cset k i) : Tset k (run k i (uw k)) := by
  unfold Cset at h
  unfold Tset
  rcases h with ⟨h0, h1⟩ | h
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2*j := ⟨i/2, by omega⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h|h|h|h
    · subst h; left; exact u_zero k hk
    · subst h; left; exact u_two k
    · subst h; right; left; exact u_four k
    · right; right; rw [u_even k j h (by omega)]; omega
  · subst h; rw [u_one]; omega

def uu (k m : ℕ) : List Bool := (List.replicate m (uw k)).flatten

theorem uu_succ (k m : ℕ) : uu k (m+1) = uw k ++ uu k m := by
  simp [uu, List.replicate_succ]

theorem rho_reach (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    ∀ i, Tset k i → rho k i ≤ m → run k i (uu k m) = 0 := by
  induction m with
  | zero =>
    intro i hT h
    have : i = 0 := by unfold rho at h; split_ifs at h <;> omega
    subst this; rfl
  | succ m ih =>
    intro i hT h
    rw [uu_succ, run_append]
    unfold Tset at hT
    rcases hT with h0 | h0 | ⟨h0, h1⟩
    · subst h0; rw [u_zero k hk]; exact ih 0 (Or.inl rfl) (by unfold rho; simp)
    · subst h0; rw [u_two k]; exact ih 0 (Or.inl rfl) (by unfold rho; simp)
    · rcases (show i = 2*k+3 ∨ i ≤ 2*k+1 by omega) with h2 | h2
      · subst h2; rw [u_top k]
        apply ih 2 (Or.inr (Or.inl rfl))
        unfold rho at h ⊢; split_ifs at h ⊢ <;> omega
      · obtain ⟨q, rfl⟩ : ∃ q, i = 2*q+1 := ⟨i/2, by omega⟩
        rw [u_odd k q (by omega)]
        apply ih _ (Or.inr (Or.inr ⟨by omega, by omega⟩))
        unfold rho at h ⊢; split_ifs at h ⊢ <;> omega

theorem rho_bound (k i : ℕ) (h : Tset k i) : rho k i ≤ k+3 := by
  unfold Tset at h; unfold rho; split_ifs <;> omega

def syncWord (k : ℕ) : List Bool := wT (3*k) ++ uw k ++ uu k (k+3)

theorem sync_all (k : ℕ) (hk : 6 ≤ k) (i : ℕ) (hi : i < 3*k+6) : run k i (syncWord k) = 0 := by
  rw [syncWord, run_append, run_append]
  have hC := hgt_reach k hk (3*k) i hi (hgt_bound k i (by omega) hi)
  have hT := u_C k _ (by omega) hC
  exact rho_reach k (by omega) (k+3) _ hT (rho_bound k _ hT)

theorem synchronizing (k : ℕ) (hk : 6 ≤ k) : Synchronizing k :=
  ⟨syncWord k, fun i j hi hj => by rw [sync_all k hk i hi, sync_all k hk j hj]⟩


noncomputable instance instDecLe (k u v M : ℕ) : Decidable (Le k u v M) := Classical.dec _

/-- The potential: the least `M` with `Le k (min x y) (max x y) M`. -/
noncomputable def G (k x y : ℕ) : ℕ :=
  Nat.find (⟨4*k+8, Or.inr (Or.inl (Nat.le_refl _))⟩ : ∃ M, Le k (min x y) (max x y) M)

theorem G_spec (k x y : ℕ) : Le k (min x y) (max x y) (G k x y) := by
  unfold G; exact Nat.find_spec _

theorem G_le (k x y M : ℕ) (h : Le k (min x y) (max x y) M) : G k x y ≤ M := by
  unfold G; exact Nat.find_min' _ h

theorem lower (k : ℕ) (hk : 6 ≤ k) (w : List Bool) (hw : CompressesQ0 k w) :
    (witness k).length ≤ w.length := by
  obtain ⟨j, hj, hj0, hrun⟩ := hw
  have hb := SzykulaSmall.pot_bound k (G k)
    (fun x hx y hy => G_le _ _ _ _ (localA k x y _ hk hx hy (G_spec k _ _)))
    (fun x hx y hy => G_le _ _ _ _ (localB k x y _ hk hx hy (G_spec k _ _)))
    (fun x _ => Nat.le_zero.mp (G_le _ _ _ _ (Or.inl (by simp))))
    w 0 j (by omega) hj hrun
  have hL : 4*k+8 ≤ G k 0 j := by
    by_contra hlt
    have hs := G_spec k 0 j
    unfold Le at hs
    omega
  have hwl : (witness k).length = 4*k+8 := by
    simp [witness]
    omega
  omega

theorem holds (k : ℕ) (hk : 6 ≤ k) : HoldsAt k :=
  ⟨synchronizing k hk, ⟨2, by omega, by omega, compress k (by omega)⟩, lower k hk⟩

theorem largeK : LargeK := fun k hk => holds k hk

end SzykulaLarge

theorem BR.solution : Boundless.Problems.Curated.SzykulaCompressSeries.Goal :=
  Boundless.Problems.Curated.SzykulaCompressSeries.regimes_cover SzykulaSmall.smallK SzykulaLarge.largeK
