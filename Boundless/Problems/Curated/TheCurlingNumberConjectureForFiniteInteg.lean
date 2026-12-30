/-!
# FM614: The Curling Number Conjecture

Primary source:
  Benjamin Chaffin and N. J. A. Sloane,
  "The Curling Number Conjecture",
  arXiv:0912.2382v5 [math.CO] (Dec 2009 / May 2010), Abstract and Section 1, Conjecture 1.
  URL: https://arxiv.org/abs/0912.2382

Follow-up context:
  - Benjamin Chaffin, John P. Linderman, and N. J. A. Sloane,
    "On Curling Numbers of Integer Sequences",
    J. Integer Sequences 16 (2013), Art. 13.4.3 / arXiv:1212.6102v3, Section 1 & Section 7.
  - Levi van de Pol (Vandepol), "Upper Bounds on the Growth Rate of Gijswijt's Sequence",
    J. Integer Sequences 28 (2025), Art. 25.4.6 / arXiv:2209.04657 (confirms the Curling Number
    Conjecture remains open).

Verbatim open conjecture (`arXiv:0912.2382v5`, Section 1, Conjecture 1):
  "If one starts with any initial sequence of integers $S$, and extends it by repeatedly
  appending the curling number of the current sequence, the sequence will eventually reach $1$."

Formalization notes:
  - Completely standalone Lean 4 `v4.36.0` formalization (zero external imports).
  - Unlike Batch 209 `FoundationalMath.lean` (`S0 : List Nat` with `∀ a ∈ S0, 1 ≤ a`), models
    arbitrary finite nonempty integer sequences `s0 : List Int` (`s0 ≠ []`) directly matching
    Conjecture 1 of Chaffin and Sloane (including `0` and negative integers, as in Section 1's
    illustrative sequence `[0, 1, 2, 2, 1, 2, 2, 1, 2, 2]`).
  - Uses core Lean `Int.ofNat (curls t)` without Mathlib cast dependencies and verifies
    uniqueness of curling numbers plus explicit Section 1 curling-number witnesses
    (`isCurlingNumber_2_3_one`, `hasSuffixPower_sec1_example`, `fm614_sanity_trajectory_2_3`).
-/

namespace DriveCurated.Batch209.FM614

/-- Concatenate a finite sequence `y` with itself `k` times (`y ^ k`). -/
def repeatSeq {α : Type} (y : List α) : Nat → List α
  | 0 => []
  | k + 1 => y ++ repeatSeq y k

/-- `HasSuffixPower s k` asserts that `s` decomposes as `x ++ y^k` for some
    (possibly empty) prefix `x` and nonempty repeating block `y`. -/
def HasSuffixPower (s : List Int) (k : Nat) : Prop :=
  ∃ x y : List Int, y ≠ [] ∧ s = x ++ repeatSeq y k

/-- `IsCurlingNumber s c` asserts that `c ≥ 1` is the maximum exponent `k` for which
    `s` admits a suffix decomposition `x ++ y^k` with `y ≠ []`. -/
def IsCurlingNumber (s : List Int) (c : Nat) : Prop :=
  1 ≤ c ∧ HasSuffixPower s c ∧ ∀ k : Nat, HasSuffixPower s k → k ≤ c

/-- A curling-number trajectory starting from `s0`: `seq 0 = s0`, and for every `t ≥ 0`,
    `curls t` is the curling number of `seq t` and `seq (t + 1)` appends `curls t`. -/
def IsCurlingTrajectory (s0 : List Int) (seq : Nat → List Int) (curls : Nat → Nat) : Prop :=
  seq 0 = s0 ∧
  ∀ t : Nat, IsCurlingNumber (seq t) (curls t) ∧ seq (t + 1) = seq t ++ [Int.ofNat (curls t)]

/-- **Curling Number Conjecture (Chaffin & Sloane, arXiv:0912.2382v5, Conjecture 1)**:
    For every nonempty finite starting sequence `s0` of integers, any valid curling-number
    trajectory eventually attains curling number `1` at some finite step `t`. -/
def CurlingNumberConjecture : Prop :=
  ∀ s0 : List Int, s0 ≠ [] →
    ∀ (seq : Nat → List Int) (curls : Nat → Nat),
      IsCurlingTrajectory s0 seq curls →
      ∃ t : Nat, curls t = 1

/-- Curling numbers are uniquely determined by the sequence. -/
theorem isCurlingNumber_unique {s : List Int} {c₁ c₂ : Nat}
    (h₁ : IsCurlingNumber s c₁) (h₂ : IsCurlingNumber s c₂) : c₁ = c₂ :=
  Nat.le_antisymm (h₂.2.2 c₁ h₁.2.1) (h₁.2.2 c₂ h₂.2.1)

private theorem len_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
      show ys.length = 0 + ys.length
      omega
  | cons _ tl ih =>
      show (tl ++ ys).length + 1 = (tl.length + 1) + ys.length
      rw [ih]
      omega

private theorem ge_of_repeatSeq_ge2 {α : Type} (y : List α) (hy : 1 ≤ y.length) :
    ∀ j : Nat, 2 ≤ (repeatSeq y (j + 2)).length
  | 0 => by
      have h1 := len_append y []
      have h2 := len_append y (y ++ [])
      show 2 ≤ (y ++ (y ++ [])).length
      rw [h2, h1]
      omega
  | j + 1 => by
      have ih := ge_of_repeatSeq_ge2 y hy j
      have h2 := len_append y (repeatSeq y (j + 2))
      show 2 ≤ (y ++ repeatSeq y (j + 2)).length
      rw [h2]
      omega

/-- Sanity check 1: `[2, 3]` has curling number `1` (Section 1 termination condition). -/
theorem isCurlingNumber_2_3_one : IsCurlingNumber ([2, 3] : List Int) 1 := by
  refine ⟨Nat.le_refl 1, ⟨[], [2, 3], ?_, rfl⟩, ?_⟩
  · intro h
    cases h
  · intro k hk
    by_cases hk1 : k ≤ 1
    · exact hk1
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j : Nat, k = j + 2 := ⟨k - 2, by omega⟩
      rcases hk with ⟨x, y, hy, hEq⟩
      have hlen : 2 = x.length + (repeatSeq y (j + 2)).length := by
        have hL := congrArg List.length hEq
        rw [len_append] at hL
        exact hL
      cases y with
      | nil => exact absurd rfl hy
      | cons a ys =>
          have hypos : 1 ≤ (a :: ys).length := by
            show 1 ≤ ys.length + 1
            omega
          have hrep2 : 2 ≤ (repeatSeq (a :: ys) (j + 2)).length :=
            ge_of_repeatSeq_ge2 (a :: ys) hypos j
          cases x with
          | nil =>
              cases ys with
              | nil =>
                  cases j with
                  | zero =>
                      change ([2, 3] : List Int) = [a, a] at hEq
                      injection hEq with h2a htl
                      injection htl with h3a _
                      omega
                  | succ j' =>
                      have hsub : 2 ≤ (repeatSeq [a] (j' + 2)).length :=
                        ge_of_repeatSeq_ge2 [a] hypos j'
                      have hstep : (repeatSeq [a] (j' + 3)).length =
                          ([a] : List Int).length + (repeatSeq [a] (j' + 2)).length :=
                        len_append [a] (repeatSeq [a] (j' + 2))
                      have hxnil : ([] : List Int).length = 0 := rfl
                      have ha1 : ([a] : List Int).length = 1 := rfl
                      rw [hxnil, hstep, ha1] at hlen
                      omega
              | cons b ys' =>
                  have hy2 : 2 ≤ (a :: b :: ys').length := by
                    show 2 ≤ ys'.length + 2
                    omega
                  have hs1 : (repeatSeq (a :: b :: ys') (j + 2)).length =
                      (a :: b :: ys').length + (repeatSeq (a :: b :: ys') (j + 1)).length :=
                    len_append (a :: b :: ys') (repeatSeq (a :: b :: ys') (j + 1))
                  have hs2 : (repeatSeq (a :: b :: ys') (j + 1)).length =
                      (a :: b :: ys').length + (repeatSeq (a :: b :: ys') j).length :=
                    len_append (a :: b :: ys') (repeatSeq (a :: b :: ys') j)
                  have hxnil : ([] : List Int).length = 0 := rfl
                  rw [hxnil, hs1, hs2] at hlen
                  omega
          | cons x0 xs =>
              have hxpos : 1 ≤ (x0 :: xs).length := by
                show 1 ≤ xs.length + 1
                omega
              omega

/-- Sanity check 2: Section 1's sequence `[0, 1, 2, 2, 1, 2, 2, 1, 2, 2]` has suffix power `3`. -/
theorem hasSuffixPower_sec1_example :
    HasSuffixPower ([0, 1, 2, 2, 1, 2, 2, 1, 2, 2] : List Int) 3 :=
  ⟨[0], [1, 2, 2], (fun h => by cases h), rfl⟩

/-- Sanity check 3: any curling trajectory starting at `[2, 3]` reaches curling number `1` at `t = 0`. -/
theorem fm614_sanity_trajectory_2_3
    (seq : Nat → List Int) (curls : Nat → Nat)
    (htraj : IsCurlingTrajectory ([2, 3] : List Int) seq curls) :
    ∃ t : Nat, curls t = 1 := by
  refine ⟨0, ?_⟩
  have hc0 : IsCurlingNumber (seq 0) (curls 0) := (htraj.2 0).1
  rw [htraj.1] at hc0
  exact isCurlingNumber_unique hc0 isCurlingNumber_2_3_one

end DriveCurated.Batch209.FM614
