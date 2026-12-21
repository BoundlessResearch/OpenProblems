/-
Boundless Curated (literature): is the conjugacy problem decidable for every automatic group?

Source (Sarah Rees, "The development of the theory of automatic groups", arXiv:2205.14911, 2022):
"it is an open question whether the conjugacy problem is soluble for automatic groups."

What `Goal` states: for every group `G` admitting an automatic structure (Epstein, Cannon, Holt,
Levy, Paterson, and Thurston, 1992) over a finite generating alphabet `Fin k`, there exists a
total computable decider (in `Nat.Partrec`) deciding whether two input words over `Fin k`
represent conjugate elements of `G`.
-/
import Mathlib.Computability.Partrec
import Mathlib.Algebra.Group.Defs

namespace Boundless.Problems.Curated.AutomaticGroupConjugacy

/-- A deterministic finite automaton over alphabet `Fin alpha`. -/
structure DFA (alpha : Nat) where
  states : Nat
  states_pos : 0 < states
  start : Fin states
  step : Fin states → Fin alpha → Fin states
  accept : Fin states → Bool

/-- Acceptance of a finite word by a DFA. -/
def DFA.accepts {alpha : Nat} (M : DFA alpha) (w : List (Fin alpha)) : Prop :=
  M.accept (w.foldl M.step M.start) = true

/-- Pad two words over `Fin k` to equal length using symbol `k` (in `Fin (k + 1)`),
    and pair them into a single word over `Fin ((k + 1) * (k + 1))`. -/
def padPair {k : Nat} (u v : List (Fin k)) : List (Fin ((k + 1) * (k + 1))) :=
  let len := max u.length v.length
  (List.range len).map fun i =>
    let a : Nat := match u[i]? with | some x => x.val | none => k
    let b : Nat := match v[i]? with | some y => y.val | none => k
    have ha : a < k + 1 := by
      dsimp [a]
      cases h : u[i]? with
      | none => exact Nat.lt_succ_self k
      | some x => exact Nat.lt_succ_of_lt x.isLt
    have hb : b < k + 1 := by
      dsimp [b]
      cases h : v[i]? with
      | none => exact Nat.lt_succ_self k
      | some y => exact Nat.lt_succ_of_lt y.isLt
    ⟨a * (k + 1) + b, by
      have h1 : a * (k + 1) + b < a * (k + 1) + (k + 1) := Nat.add_lt_add_left hb _
      have h2 : a * (k + 1) + (k + 1) = (a + 1) * (k + 1) := by rw [Nat.succ_mul]
      have h3 : (a + 1) * (k + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) ha
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

/-- Evaluation of a word over generators `gen : Fin k → G` in a group `G`. -/
def evalWord {G : Type} [Group G] {k : Nat} (gen : Fin k → G) : List (Fin k) → G
  | [] => 1
  | a :: w => gen a * evalWord gen w

/-- An automatic structure on a group `G` (Epstein et al., 1992). -/
structure AutomaticStructure (G : Type) [Group G] where
  k : Nat
  k_pos : 0 < k
  gen : Fin k → G
  lang : DFA k
  surj : ∀ g : G, ∃ w : List (Fin k), lang.accepts w ∧ evalWord gen w = g
  eqAut : DFA ((k + 1) * (k + 1))
  eqAut_spec : ∀ u v : List (Fin k),
    eqAut.accepts (padPair u v) ↔ (lang.accepts u ∧ lang.accepts v ∧ evalWord gen u = evalWord gen v)
  mulAut : Fin k → DFA ((k + 1) * (k + 1))
  mulAut_spec : ∀ (a : Fin k) (u v : List (Fin k)),
    (mulAut a).accepts (padPair u v) ↔
      (lang.accepts u ∧ lang.accepts v ∧ evalWord gen u * gen a = evalWord gen v)

/-- Prefix-free encoding of a finite word over `Fin k`. -/
def encodeWord {k : Nat} : List (Fin k) → Nat
  | [] => 0
  | x :: xs => Nat.pair x.val (encodeWord xs) + 1

/-- **CS-F-LOG-0139 (Rees 2022, arXiv:2205.14911)**:
    is the conjugacy problem decidable for every automatic group? -/
def Goal : Prop :=
  ∀ (G : Type) [Group G] (S : AutomaticStructure G),
    ∃ dec : Nat → Nat,
      Nat.Partrec (fun n => Part.some (dec n)) ∧
      ∀ u v : List (Fin S.k),
        (dec (Nat.pair (encodeWord u) (encodeWord v)) ≠ 0) ↔
          ∃ g : G, g * evalWord S.gen u = evalWord S.gen v * g

end Boundless.Problems.Curated.AutomaticGroupConjugacy
