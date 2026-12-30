import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# TC1211 — Syntactic Complexity of Proper Suffix-Convex Regular Languages

Source: Corwin Sinnamon (2018),
"Complexity of Proper Suffix-Convex Regular Languages" (arXiv:1805.03375v2),
Section 6 (Conjecture 1).

Verbatim quote:
  "Conjecture 1. For n >= 3, the syntactic complexity of any proper suffix-convex
  language of complexity at most n is at most n(n - 1)^{n-2} + (n - 1)^2."
-/

namespace DriveCurated.Batch238.TC1211

/-- A complete deterministic finite automaton (DFA) with `n` states over alphabet `Fin σ`. -/
structure DFA (n σ : Nat) where
  start : Fin n
  step : Fin n → Fin σ → Fin n
  accept : Fin n → Bool

/-- Transition function extended to words. -/
def DFA.run {n σ : Nat} (A : DFA n σ) (q : Fin n) : List (Fin σ) → Fin n
  | [] => q
  | a :: w => A.run (A.step q a) w

/-- Language accepted by `A`. -/
def DFA.accepts {n σ : Nat} (A : DFA n σ) (w : List (Fin σ)) : Prop :=
  A.accept (A.run A.start w) = true

/-- Every state of `A` is reachable from `A.start`. -/
def DFA.IsReachable {n σ : Nat} (A : DFA n σ) : Prop :=
  ∀ q : Fin n, ∃ w : List (Fin σ), A.run A.start w = q

/-- All distinct states of `A` are distinguishable (inequivalent Myhill-Nerode classes). -/
def DFA.IsStateMinimal {n σ : Nat} (A : DFA n σ) : Prop :=
  ∀ p q : Fin n, p ≠ q → ∃ w : List (Fin σ), A.accept (A.run p w) ≠ A.accept (A.run q w)

/-- `A` is a minimal DFA (every state is reachable and pairwise distinct states are distinguishable). -/
def DFA.IsMinimal {n σ : Nat} (A : DFA n σ) : Prop :=
  A.IsReachable ∧ A.IsStateMinimal

/-- `L` is suffix-convex iff `u ++ v ++ w ∈ L` and `w ∈ L` imply `v ++ w ∈ L`. -/
def IsSuffixConvex {σ : Nat} (L : List (Fin σ) → Prop) : Prop :=
  ∀ u v w : List (Fin σ), L (u ++ v ++ w) → L w → L (v ++ w)

/-- `L` is a left ideal (`Σ^* L ⊆ L`). -/
def IsLeftIdeal {σ : Nat} (L : List (Fin σ) → Prop) : Prop :=
  ∀ u w : List (Fin σ), L w → L (u ++ w)

/-- `L` is suffix-closed (no word gains membership only by prefixing). -/
def IsSuffixClosed {σ : Nat} (L : List (Fin σ) → Prop) : Prop :=
  ∀ u w : List (Fin σ), L (u ++ w) → L w

/-- `L` is suffix-free (no proper suffix of a word in `L` belongs to `L`). -/
def IsSuffixFree {σ : Nat} (L : List (Fin σ) → Prop) : Prop :=
  ∀ u w : List (Fin σ), u ≠ [] → L w → ¬ L (u ++ w)

/-- `L` is proper suffix-convex iff it is suffix-convex and neither a left ideal, nor suffix-closed, nor suffix-free. -/
def IsProperSuffixConvex {σ : Nat} (L : List (Fin σ) → Prop) : Prop :=
  IsSuffixConvex L ∧ ¬ IsLeftIdeal L ∧ ¬ IsSuffixClosed L ∧ ¬ IsSuffixFree L

/-- The syntactic complexity of the language accepted by minimal DFA `A` (the cardinality
of its transition semigroup `{ δ_w : w ∈ Σ^+ }`) is at most `bound`. -/
def SyntacticComplexityLe {n σ : Nat} (A : DFA n σ) (bound : Nat) : Prop :=
  ∃ reps : List (List (Fin σ)),
    reps.length ≤ bound ∧
    ∀ w : List (Fin σ), w ≠ [] → ∃ r ∈ reps, r ≠ [] ∧ ∀ q : Fin n, A.run q w = A.run q r

/--
**Sinnamon Conjecture 1 (`arXiv:1805.03375v2`):**
For every `n ≥ 3`, every proper suffix-convex regular language with state complexity
`m ≤ n` (`1 ≤ m`) over a nonempty alphabet (`1 ≤ σ`) has syntactic complexity at most
`n * (n - 1) ^ (n - 2) + (n - 1) ^ 2`.
-/
def ProperSuffixConvexSyntacticComplexity : Prop :=
  ∀ (n m σ : Nat), 3 ≤ n → 1 ≤ m → m ≤ n → 1 ≤ σ →
    ∀ A : DFA m σ,
      A.IsMinimal →
      IsProperSuffixConvex A.accepts →
      SyntacticComplexityLe A (n * (n - 1) ^ (n - 2) + (n - 1) ^ 2)

private theorem fin2_eq (c : Fin 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => exfalso; omega

private theorem fin3_eq (q : Fin 3) : q = 0 ∨ q = 1 ∨ q = 2 := by
  rcases q with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => exfalso; omega

private def aPlusDFA : DFA 3 2 where
  start := 0
  step q c :=
    if q = 0 then (if c = 0 then 1 else 2)
    else if q = 1 then (if c = 0 then 1 else 2)
    else 2
  accept q := decide (q = 1)

private theorem aPlus_run_2 (w : List (Fin 2)) : aPlusDFA.run 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons c ws ih =>
      have hstep : aPlusDFA.step 2 c = 2 := by
        simp [aPlusDFA]
      simp only [DFA.run, hstep]
      exact ih

private theorem aPlus_run_all_zero (w : List (Fin 2)) (hne : w ≠ []) (hz : ∀ c ∈ w, c = 0) :
    aPlusDFA.run 0 w = 1 ∧ aPlusDFA.run 1 w = 1 ∧ aPlusDFA.run 2 w = 2 := by
  induction w with
  | nil => contradiction
  | cons c ws ih =>
      have hc : c = 0 := hz c (List.mem_cons.mpr (Or.inl rfl))
      subst hc
      have h0 : aPlusDFA.step 0 0 = 1 := by decide
      have h1 : aPlusDFA.step 1 0 = 1 := by decide
      have h2 : aPlusDFA.step 2 0 = 2 := by decide
      simp only [DFA.run, h0, h1, h2]
      cases ws with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons c' ws' =>
          have hne' : c' :: ws' ≠ [] := by simp
          have hz' : ∀ x ∈ c' :: ws', x = 0 := fun x hx => hz x (List.mem_cons_of_mem _ hx)
          have hrec := ih hne' hz'
          exact ⟨hrec.2.1, hrec.2.1, hrec.2.2⟩

private theorem aPlus_run_has_one (w : List (Fin 2)) :
    ∀ q : Fin 3, (∃ c ∈ w, c = 1) → aPlusDFA.run q w = 2 := by
  induction w with
  | nil =>
      intro _ ⟨_, hc, _⟩
      simp at hc
  | cons a ws ih =>
      intro q ⟨c, hc, hc1⟩
      rw [List.mem_cons] at hc
      rcases hc with rfl | hmem
      · subst hc1
        rcases fin3_eq q with rfl | rfl | rfl
        · have hs : aPlusDFA.step 0 1 = 2 := by decide
          simp only [DFA.run, hs]
          exact aPlus_run_2 ws
        · have hs : aPlusDFA.step 1 1 = 2 := by decide
          simp only [DFA.run, hs]
          exact aPlus_run_2 ws
        · have hs : aPlusDFA.step 2 1 = 2 := by decide
          simp only [DFA.run, hs]
          exact aPlus_run_2 ws
      · simp only [DFA.run]
        exact ih (aPlusDFA.step q a) ⟨c, hmem, hc1⟩

private theorem aPlus_accepts_iff (w : List (Fin 2)) :
    aPlusDFA.accepts w ↔ w ≠ [] ∧ ∀ c ∈ w, c = 0 := by
  constructor
  · intro hacc
    by_cases hne : w = []
    · subst hne
      simp [DFA.accepts, DFA.run, aPlusDFA] at hacc
    · refine ⟨hne, fun c hc => ?_⟩
      rcases fin2_eq c with rfl | rfl
      · rfl
      · exfalso
        have h2 : aPlusDFA.run 0 w = 2 := aPlus_run_has_one w 0 ⟨1, hc, rfl⟩
        change aPlusDFA.accept (aPlusDFA.run 0 w) = true at hacc
        rw [h2] at hacc
        simp [aPlusDFA] at hacc
  · rintro ⟨hne, hz⟩
    have h1 := (aPlus_run_all_zero w hne hz).1
    change aPlusDFA.accept (aPlusDFA.run 0 w) = true
    rw [h1]
    simp [aPlusDFA]

/-- Sanity check: the minimal 3-state DFA for `L = a^+` over `{a, b}` (`n = 3`) is
minimal, proper suffix-convex, and has syntactic complexity `2 ≤ 10 = 3 * 2^1 + 2^2`. -/
theorem tc1211_sanity_witness :
    aPlusDFA.IsMinimal ∧
    IsProperSuffixConvex aPlusDFA.accepts ∧
    SyntacticComplexityLe aPlusDFA (3 * (3 - 1) ^ (3 - 2) + (3 - 1) ^ 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q
    rcases fin3_eq q with rfl | rfl | rfl
    · exact ⟨[], rfl⟩
    · exact ⟨[0], by decide⟩
    · exact ⟨[1], by decide⟩
  · intro p q hpq
    rcases fin3_eq p with rfl | rfl | rfl <;> rcases fin3_eq q with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨[], by decide⟩
    · exact ⟨[0], by decide⟩
    · exact ⟨[], by decide⟩
    · exact absurd rfl hpq
    · exact ⟨[], by decide⟩
    · exact ⟨[0], by decide⟩
    · exact ⟨[], by decide⟩
    · exact absurd rfl hpq
  · intro u v w huv hw
    have hw' := (aPlus_accepts_iff w).mp hw
    have huv' := (aPlus_accepts_iff (u ++ v ++ w)).mp huv
    refine (aPlus_accepts_iff (v ++ w)).mpr ⟨?_, fun c hc => ?_⟩
    · intro hvw
      have : w = [] := by
        cases v with
        | nil => simpa using hvw
        | cons _ _ => simp at hvw
      exact hw'.1 this
    · have hmem : c ∈ u ++ v ++ w := by
        rw [List.append_assoc]
        exact List.mem_append.mpr (Or.inr hc)
      exact huv'.2 c hmem
  · intro hideal
    have h0 : aPlusDFA.accepts [0] := (aPlus_accepts_iff [0]).mpr ⟨by simp, by simp⟩
    have h10 := hideal [1] [0] h0
    have h1 := ((aPlus_accepts_iff ([1] ++ [0])).mp h10).2 1 (by simp)
    exact absurd h1 (by decide)
  · intro hclosed
    have h0 : aPlusDFA.accepts ([0] ++ []) := (aPlus_accepts_iff [0]).mpr ⟨by simp, by simp⟩
    have hnil := hclosed [0] [] h0
    have := (aPlus_accepts_iff []).mp hnil
    exact this.1 rfl
  · intro hfree
    have h1 : aPlusDFA.accepts [0] := (aPlus_accepts_iff [0]).mpr ⟨by simp, by simp⟩
    have h2 : aPlusDFA.accepts ([0] ++ [0]) :=
      (aPlus_accepts_iff ([0] ++ [0])).mpr ⟨by simp, by simp⟩
    exact hfree [0] [0] (by simp) h1 h2
  · refine ⟨[[0], [1]], by decide, fun w hne => ?_⟩
    by_cases h1 : ∃ c ∈ w, c = 1
    · refine ⟨[1], by simp, by simp, fun q => ?_⟩
      rw [aPlus_run_has_one w q h1]
      rcases fin3_eq q with rfl | rfl | rfl <;> decide
    · have hz : ∀ c ∈ w, c = 0 := fun c hc => by
        rcases fin2_eq c with rfl | rfl
        · rfl
        · exact absurd ⟨1, hc, rfl⟩ h1
      have hall := aPlus_run_all_zero w hne hz
      refine ⟨[0], by simp, by simp, fun q => ?_⟩
      rcases fin3_eq q with rfl | rfl | rfl
      · rw [hall.1]; decide
      · rw [hall.2.1]; decide
      · rw [hall.2.2]; decide

end DriveCurated.Batch238.TC1211
