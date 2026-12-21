/-
Boundless Curated (literature): is the word problem decidable for every general Artin group?

Source (Islam Foniqi, "The submonoid and rational subset membership problems for Artin groups",
arXiv:2409.17375, Sections 1.1 and 1.3): "This problem is still open for Artin groups."

What `Goal` states: for every finite Artin presentation `A(Γ)` on `n ≥ 1` generators with symmetric
edge labels `m_{ij} ∈ {2, 3, …} ∪ {∞}` and relators `alt(s_i, s_j; m_{ij}) = alt(s_j, s_i; m_{ij})`,
there exists a total computable decider (in `Nat.Partrec`) that decides whether an input word over
`{s_i^{±1}}` represents the identity element of `PresentedGroup (artinRels Γ)`.
-/
import Mathlib.Computability.Partrec
import Mathlib.GroupTheory.PresentedGroup

namespace Boundless.Problems.Curated.ArtinGroupWordProblem

/-- A finite Artin presentation graph on `Fin n` with symmetric labels in `{2, 3, …} ∪ {∞}`
    (`none` represents `∞`, i.e., no defining relation between `i` and `j`). -/
structure ArtinMatrix (n : Nat) where
  label : Fin n → Fin n → Option Nat
  diag_none : ∀ i, label i i = none
  symm : ∀ i j, label i j = label j i
  ge_two : ∀ i j k, label i j = some k → 2 ≤ k

/-- The alternating word `s_i s_j s_i ⋯` of length `k` in `FreeGroup (Fin n)`. -/
def altWord {n : Nat} : Fin n → Fin n → Nat → FreeGroup (Fin n)
  | _, _, 0 => 1
  | i, j, k + 1 => FreeGroup.of i * altWord j i k

/-- The defining relator set `{ alt(i, j, k) * alt(j, i, k)⁻¹ | label i j = some k }`. -/
def artinRels {n : Nat} (A : ArtinMatrix n) : Set (FreeGroup (Fin n)) :=
  { r | ∃ (i j : Fin n) (k : Nat), A.label i j = some k ∧ r = altWord i j k * (altWord j i k)⁻¹ }

/-- The Artin group `A(Γ)` defined by `A`. -/
abbrev ArtinGroup {n : Nat} (A : ArtinMatrix n) :=
  PresentedGroup (artinRels A)

/-- Evaluation of a signed generator word (`true` = `s_i`, `false` = `s_i⁻¹`) in `ArtinGroup A`. -/
def evalSignedWord {n : Nat} (A : ArtinMatrix n) : List (Fin n × Bool) → ArtinGroup A
  | [] => 1
  | (i, true) :: w => PresentedGroup.of i * evalSignedWord A w
  | (i, false) :: w => (PresentedGroup.of i)⁻¹ * evalSignedWord A w

/-- Prefix-free Cantor-pair encoding of a signed generator word. -/
def encodeSignedWord {n : Nat} : List (Fin n × Bool) → Nat
  | [] => 0
  | (i, sgn) :: w => Nat.pair (Nat.pair i.val (if sgn then 1 else 0)) (encodeSignedWord w) + 1

/-- **CS-F-LOG-0140 (Foniqi 2024, arXiv:2409.17375)**:
    is the word problem decidable for every general Artin group? -/
def Goal : Prop :=
  ∀ (n : Nat), 0 < n → ∀ (A : ArtinMatrix n),
    ∃ dec : Nat → Nat,
      Nat.Partrec (fun x => Part.some (dec x)) ∧
      ∀ w : List (Fin n × Bool), (dec (encodeSignedWord w) ≠ 0) ↔ evalSignedWord A w = 1

end Boundless.Problems.Curated.ArtinGroupWordProblem
