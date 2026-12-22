/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B132db-TC789): the
Grytczuk–Pawlik–Pleszczyński tangram shuffle-square conjecture.

Question: Grytczuk, Pawlik and Pleszczyński, "Reconstructing Shuffle Squares from Cuts" (WORDS 2025
Open Problem Session, Nancy, p. 39), conjecture that for every `k ≥ 2` and every `k`-ary tangram `W`
(a word in which each letter occurs an even number of times) there is a factorization of `W` into
`k + 1` factors some permutation of which concatenates to a shuffle square (a word that splits into
two equal complementary subsequences). No 2025–2026 resolution was found.

What `Goal` states: for every `k ≥ 2` and every tangram `W` over `Fin k`, there exist `k + 1` factors
whose in-order concatenation is `W` and a permutation of those factors whose concatenation is a
shuffle square.

Formalisation / modelling choices:
* `IsTangram`: every letter occurs an even number of times.
* `IsShuffleSquare W`: there is a 0/1 mask over the positions of `W` whose selected subsequence
  equals the complementary subsequence.
* Factors are given as a function `Fin (k+1) → List (Fin k)` with `(List.finRange (k+1)).flatMap`
  recovering `W`; the reordering is an arbitrary bijection `π` on `Fin (k+1)`.
-/
import Mathlib.Algebra.Group.Even
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.Basic

namespace Boundless.Problems.Curated.TangramShuffleSquareCut

/-- Subsequence of `W` selected by the boolean mask. -/
def extractSubseq {α : Type} : List α → List Bool → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, b :: bs => if b then x :: extractSubseq xs bs else extractSubseq xs bs

/-- `W` is a shuffle square: its positions split into two equal complementary subsequences. -/
def IsShuffleSquare {α : Type} (W : List α) : Prop :=
  ∃ mask : List Bool, mask.length = W.length ∧
    extractSubseq W mask = extractSubseq W (mask.map (!·))

/-- `W` over `Fin k` is a tangram: every letter occurs an even number of times. -/
def IsTangram (k : Nat) (W : List (Fin k)) : Prop :=
  ∀ a : Fin k, Even (W.count a)

/-- **Grytczuk–Pawlik–Pleszczyński conjecture**: every `k`-ary tangram has a `(k+1)`-factor cut that
    reorders to a shuffle square. -/
def Goal : Prop :=
  ∀ (k : Nat), k ≥ 2 →
    ∀ (W : List (Fin k)), IsTangram k W →
      ∃ (factors : Fin (k + 1) → List (Fin k)) (π : Fin (k + 1) → Fin (k + 1)),
        Function.Bijective π ∧
        (List.finRange (k + 1)).flatMap factors = W ∧
        IsShuffleSquare ((List.finRange (k + 1)).flatMap fun i => factors (π i))

end Boundless.Problems.Curated.TangramShuffleSquareCut
