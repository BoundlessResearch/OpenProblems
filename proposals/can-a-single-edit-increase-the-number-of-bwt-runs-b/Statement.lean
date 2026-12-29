/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136db-DB702): can a single edit
increase the number of BWT runs by a factor `Ω(log n)` on words with `r = ω(1)`?

Question: for a word `w` let `r(w)` be the number of maximal equal-letter runs of its
Burrows–Wheeler transform. Akagi, Funakoshi and Inenaga show that one edit (insertion, deletion or
substitution of a character) multiplies `r` by at most `O(log n log r)`. Giuliani, Inenaga, Lipták,
Romana, Sciortino and Urbina (Bit catastrophes for the Burrows-Wheeler Transform, arXiv:2404.10426,
Theory Comput. Syst. 2025) attain a `Θ(log n)` factor on families with `r = 2`, and ask (Sec. 6):
"First, we ask whether there exist families of words with r = ω(1) for which edit operations can
cause a multiplicative increase of Ω(log n)."

What `Goal` states: there are an alphabet of size `σ ≥ 2`, a sequence of words `w_k` whose lengths
and BWT run counts both tend to infinity, and constants `p, q ≥ 1` such that for all large `k` some
single edit `w'` of `w_k` has `q · r(w') ≥ p · r(w_k) · ⌊log₂ |w_k|⌋`.

Formalisation choices:
* The BWT is the cyclic-rotation transform without an end marker (last letters of the
  lexicographically sorted rotations), the variant `r` the source uses for combinatorics on words.
* An edit is one insertion, deletion or substitution of a letter of the same alphabet. `Goal`
  allows any one of the three operations to witness the increase at each `k` (the source's
  question covers edit operations in general).
* `log n` is `Nat.log2`, which changes the bound only by a constant factor.
-/
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.BwtRunsLogEditSensitivityUnboundedRuns

/-- Cyclic rotation (conjugate) of a word `w` starting at index `i mod |w|`. -/
def rotateWord {σ : Nat} (w : List (Fin σ)) (i : Nat) : List (Fin σ) :=
  if w.length = 0 then []
  else
    let k := i % w.length
    w.drop k ++ w.take k

/-- Lexicographical `≤` comparison on words over `Fin σ`. -/
def wordLexLE {σ : Nat} : List (Fin σ) → List (Fin σ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a.val < b.val then true
      else if b.val < a.val then false
      else wordLexLE as bs

/-- Insert a word into a lexicographically sorted list of words. -/
def lexInsert {σ : Nat} (x : List (Fin σ)) : List (List (Fin σ)) → List (List (Fin σ))
  | [] => [x]
  | y :: ys => if wordLexLE x y then x :: y :: ys else y :: lexInsert x ys

/-- Deterministic lexicographical sort of a list of words. -/
def lexSort {σ : Nat} : List (List (Fin σ)) → List (List (Fin σ))
  | [] => []
  | x :: xs => lexInsert x (lexSort xs)

/-- List of all `|w|` cyclic rotations (conjugates) of `w`. -/
def allRotations {σ : Nat} (w : List (Fin σ)) : List (List (Fin σ)) :=
  (List.range w.length).map (rotateWord w)

/-- The Burrows–Wheeler Transform `BWT(w)`: the sequence of last characters of the
    lexicographically sorted cyclic rotations of `w`. -/
def bwt {σ : Nat} (w : List (Fin σ)) : List (Fin σ) :=
  (lexSort (allRotations w)).filterMap List.getLast?

/-- Number of maximal equal-letter runs in a word `v`. -/
def numRuns {σ : Nat} : List (Fin σ) → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if a = b then 0 else 1) + numRuns (b :: rest)

/-- Number of maximal equal-letter runs `r(w)` of `BWT(w)`. -/
def bwtRuns {σ : Nat} (w : List (Fin σ)) : Nat :=
  numRuns (bwt w)

/-- Single-character insertion: `w'` is obtained from `w` by inserting `c` at position `i ≤ |w|`. -/
def IsCharInsertion {σ : Nat} (w w' : List (Fin σ)) : Prop :=
  ∃ (i : Nat) (c : Fin σ), i ≤ w.length ∧ w' = w.take i ++ [c] ++ w.drop i

/-- Single-character deletion: `w'` is obtained from `w` by deleting position `i < |w|`. -/
def IsCharDeletion {σ : Nat} (w w' : List (Fin σ)) : Prop :=
  ∃ (i : Nat), i < w.length ∧ w' = w.take i ++ w.drop (i + 1)

/-- Single-character substitution: `w'` is obtained from `w` by replacing position `i < |w|`
    with a character `c : Fin σ`. -/
def IsCharSubstitution {σ : Nat} (w w' : List (Fin σ)) : Prop :=
  ∃ (i : Nat) (c : Fin σ), i < w.length ∧ w' = w.take i ++ [c] ++ w.drop (i + 1)

/-- `w'` is obtained from `w` by a single edit operation (insertion, deletion, or substitution). -/
def IsSingleEdit {σ : Nat} (w w' : List (Fin σ)) : Prop :=
  IsCharInsertion w w' ∨ IsCharDeletion w w' ∨ IsCharSubstitution w w'

/-- A single edit can multiply the BWT run count by `Ω(log n)` on a family with `r = ω(1)`. -/
def Goal : Prop :=
  ∃ (σ : Nat), 2 ≤ σ ∧
    ∃ (w : Nat → List (Fin σ)),
      (∀ k : Nat, 2 ≤ (w k).length) ∧
      (∀ M : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → M ≤ (w k).length) ∧
      (∀ M : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → M ≤ bwtRuns (w k)) ∧
      ∃ (p q K : Nat), 1 ≤ p ∧ 1 ≤ q ∧
        ∀ k : Nat, K ≤ k →
          ∃ w' : List (Fin σ),
            IsSingleEdit (w k) w' ∧
            q * bwtRuns w' ≥ p * bwtRuns (w k) * Nat.log2 (w k).length

end Boundless.Problems.Curated.BwtRunsLogEditSensitivityUnboundedRuns
