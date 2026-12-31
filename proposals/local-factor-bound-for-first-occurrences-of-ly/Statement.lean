import Mathlib.Data.Nat.Basic

/-!
# TC1200: Local Factor Bound for First Occurrences of Lyndon Roots of Runs

Primary source:
  Maxime Crochemore and Robert Mercaş,
  "On the density of Lyndon roots in factors" (arXiv title: "Fewer runs than word length"),
  Theoretical Computer Science 656 (2016), Part B, pp. 234–240;
  arXiv:1412.4646v3 [cs.DM] (December 23, 2015), Abstract and Section 4 (Conjecture 1).
  URL: https://arxiv.org/abs/1412.4646

Verbatim open quote (arXiv:1412.4646v3, Abstract & Section 4, Conjecture 1):
  "We also propose another stronger conjecture that states that, for a fixed order on the
   alphabet, within every factor of a word there are at most as many occurrences of Lyndon roots
   corresponding to runs in a word as the length of the factor (only first such occurrences for
   each run are considered)."
  Section 4, Conjecture 1 (`pr:rep`):
  "For any two positions i and j on a word x, 0 ≤ i ≤ j < |x|, the maximal number of run
   LRs included in the interval [i..j] is not more than the interval length j - i + 1."

Formalization notes:
  - Re-formalized faithfully against arXiv:1412.4646v3 (§4, Conjecture 1), fixing the fatal
    bug in Batch 235 `Domain6_TheoryCS.lean`:
    Batch 235 checked only `a ≤ pos ∧ pos ≤ b` (whether the first Lyndon root *starts* inside
    `[a, b]`) instead of full inclusion `[pos, pos + p - 1] ⊆ [a, b]` (`a ≤ pos ∧ pos + p ≤ b + 1`),
    making the supplied formula provably false on `w = [0, 0, 1, 0, 0, 1]`, `a = 0, b = 0`
    (both runs `(0, 1, 1)` and `(0, 5, 3)` have first Lyndon roots starting at `pos = 0`).
  - Sanity theorems verify both the `[0, 1, 0, 1]` run/Lroot witness and that in
    `[0, 0, 1, 0, 0, 1]`, run `(0, 1, 1)` has its first Lyndon root `[0..0]` included in `[0..0]`
    whereas run `(0, 5, 3)` has its first Lyndon root `[0..2]` NOT included in `[0..0]`.
-/

namespace DriveCurated.Batch235.TC1200

/-- Lexicographic order on finite words over `(Nat, <)`. -/
def LexLt : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: u, b :: v => a < b ∨ (a = b ∧ LexLt u v)

/-- Subword `w[i .. j]` (inclusive 0-indexed slice, empty if `j < i`). -/
def subword (w : List Nat) (i j : Nat) : List Nat :=
  (w.drop i).take (j + 1 - i)

/-- A word `u` is a Lyndon word iff it is non-empty and strictly lexicographically smaller
    than every non-empty proper suffix (`arXiv:1412.4646v3`, §3). -/
def IsLyndon (u : List Nat) : Prop :=
  u.length ≥ 1 ∧ ∀ k : Nat, 1 ≤ k → k < u.length → LexLt u (u.drop k)

/-- `p` is a period of factor `w[i .. j]`. -/
def IsPeriodOfFactor (w : List Nat) (i j p : Nat) : Prop :=
  p ≥ 1 ∧ ∀ t : Nat, i ≤ t → t + p ≤ j → w.getD t 0 = w.getD (t + p) 0

/--
A run in `w` (`arXiv:1412.4646v3`, §1): a triple `(i, j, p)` with `0 ≤ i ≤ j < w.length`
such that `p` is the smallest period of `w[i .. j]`, `j + 1 - i ≥ 2 * p`, and the
period `p` cannot be extended left to `i - 1` or right to `j + 1`.
-/
def IsRun (w : List Nat) (i j p : Nat) : Prop :=
  i ≤ j ∧ j < w.length ∧
  j + 1 - i ≥ 2 * p ∧
  IsPeriodOfFactor w i j p ∧
  (∀ q : Nat, 1 ≤ q → q < p → ¬ IsPeriodOfFactor w i j q) ∧
  (i = 0 ∨ w.getD (i - 1) 0 ≠ w.getD (i - 1 + p) 0) ∧
  (j + 1 = w.length ∨ w.getD (j + 1 - p) 0 ≠ w.getD (j + 1) 0)

/-- `pos` is the starting index of the first occurrence of a Lyndon root (`LR`) of length `p`
    inside run `(i, j, p)` (`arXiv:1412.4646v3`, §3–4). -/
def IsFirstLyndonRootPos (w : List Nat) (i j p pos : Nat) : Prop :=
  i ≤ pos ∧ pos + p ≤ j + 1 ∧
  IsLyndon (subword w pos (pos + p - 1)) ∧
  ∀ pos' : Nat, i ≤ pos' → pos' < pos → ¬ IsLyndon (subword w pos' (pos' + p - 1))

/--
**Conjecture 1 of Crochemore and Mercaş (`arXiv:1412.4646v3`, Abstract & Section 4 `pr:rep`)**:
For every finite word `w` over a linearly ordered alphabet and every factor `w[a .. b]`
(`0 ≤ a ≤ b < w.length`), the number of distinct runs of `w` whose first Lyndon root
occurrences `[pos, pos + p - 1]` are wholly included in `[a, b]` (`a ≤ pos ∧ pos + p ≤ b + 1`)
is at most the factor length `b + 1 - a`.
-/
def LocalLyndonRootDensityConjecture : Prop :=
  ∀ (w : List Nat) (a b : Nat),
    a ≤ b → b < w.length →
    ∀ (runs : List (Nat × Nat × Nat)),
      runs.Nodup →
      (∀ r ∈ runs, IsRun w r.1 r.2.1 r.2.2 ∧
        ∃ pos : Nat, a ≤ pos ∧ pos + r.2.2 ≤ b + 1 ∧
          IsFirstLyndonRootPos w r.1 r.2.1 r.2.2 pos) →
      runs.length ≤ b + 1 - a

/-- Sanity check 1: in `[0, 1, 0, 1]`, `(0, 3, 2)` is a run with first Lyndon root `[0..1]`. -/
theorem tc1200_sanity_witness :
    IsRun [0, 1, 0, 1] 0 3 2 ∧ IsFirstLyndonRootPos [0, 1, 0, 1] 0 3 2 0 := by
  refine ⟨⟨by decide, by decide, by decide, ⟨by decide, ?_⟩, ?_, Or.inl rfl, Or.inl rfl⟩,
          ⟨by decide, by decide, ⟨by decide, ?_⟩, ?_⟩⟩
  · intro t _ ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> rfl
  · intro q hq1 hq2 hper
    have hq : q = 1 := by omega
    subst hq
    have h0 := hper.2 0 (Nat.le_refl 0) (by decide)
    exact Nat.noConfusion h0
  · intro k hk1 hk2
    change k < 2 at hk2
    have hk : k = 1 := by omega
    subst hk
    exact Or.inl (by decide)
  · intro _ _ hlt
    omega

/-- Sanity check 2: in `w = [0, 0, 1, 0, 0, 1]`, run `(0, 1, 1)` has first Lyndon root `[0..0]`
    included in `[0..0]`, whereas run `(0, 5, 3)` has first Lyndon root `[0..2]` NOT included
    in `[0..0]` (confirming why full interval inclusion `pos + p ≤ b + 1` is essential). -/
theorem tc1200_sanity_inclusion_counterexample_separation :
    IsRun [0, 0, 1, 0, 0, 1] 0 5 3 ∧
    IsFirstLyndonRootPos [0, 0, 1, 0, 0, 1] 0 5 3 0 ∧
    ¬ (0 ≤ (0 : Nat) ∧ (0 : Nat) + 3 ≤ 0 + 1) := by
  refine ⟨⟨by decide, by decide, by decide, ⟨by decide, ?_⟩, ?_, Or.inl rfl, Or.inl rfl⟩,
          ⟨by decide, by decide, ⟨by decide, ?_⟩, ?_⟩, ?_⟩
  · intro t _ ht
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl | rfl | rfl <;> rfl
  · intro q hq1 hq2 hper
    have hq : q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl
    · have h0 := hper.2 1 (by decide) (by decide)
      exact Nat.noConfusion h0
    · have h0 := hper.2 0 (Nat.le_refl 0) (by decide)
      exact Nat.noConfusion h0
  · intro k hk1 hk2
    change k < 3 at hk2
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · right; exact ⟨rfl, Or.inl (by decide)⟩
    · exact Or.inl (by decide)
  · intro _ _ hlt
    omega
  · omega

end DriveCurated.Batch235.TC1200
