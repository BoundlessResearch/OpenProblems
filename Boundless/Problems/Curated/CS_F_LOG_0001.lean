import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Pairing

/-!
Open Problem CS-F-LOG-0001:
Is it decidable whether a finite semigroup is finitely based?

Primary source:
- João Araújo, Jan Hůla, Mikoláš Janota, Edmond W. H. Lee, and Bartosz Naskręcki,
  "Proving at Scale for Universal Algebra", arXiv:2610.02500 (2026).

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.CS_F_LOG_0001

/-- A finite semigroup given explicitly by its order `n > 0` and an associative
multiplication table on `Fin n`. -/
structure FinSemigroup where
  n : ℕ
  hn : 0 < n
  mul : Fin n → Fin n → Fin n
  assoc : ∀ a b c : Fin n, mul (mul a b) c = mul a (mul b c)

/-- Non-empty semigroup words over countably many variables indexed by `ℕ`. -/
inductive SemiWord where
  | var : ℕ → SemiWord
  | cons : ℕ → SemiWord → SemiWord
  deriving DecidableEq

/-- Evaluate a semigroup word in a `FinSemigroup` under a variable assignment. -/
def evalFinWord (S : FinSemigroup) (env : ℕ → Fin S.n) : SemiWord → Fin S.n
  | SemiWord.var i => env i
  | SemiWord.cons i w => S.mul (env i) (evalFinWord S env w)

/-- Evaluate a semigroup word in an arbitrary `Semigroup T` under a variable assignment. -/
def evalWord {T : Type} [Semigroup T] (env : ℕ → T) : SemiWord → T
  | SemiWord.var i => env i
  | SemiWord.cons i w => env i * evalWord env w

/-- A semigroup identity `u ≈ v` holds in `S` if `u` and `v` evaluate equally
under every assignment of variables into `S`. -/
def SatisfiesInFin (S : FinSemigroup) (idPair : SemiWord × SemiWord) : Prop :=
  ∀ env : ℕ → Fin S.n, evalFinWord S env idPair.1 = evalFinWord S env idPair.2

/-- A semigroup identity `u ≈ v` holds in an arbitrary semigroup `T`. -/
def SatisfiesIn (T : Type) [Semigroup T] (idPair : SemiWord × SemiWord) : Prop :=
  ∀ env : ℕ → T, evalWord env idPair.1 = evalWord env idPair.2

/-- A finite semigroup `S` is finitely based if there exists a finite list `B`
of identities valid in `S` such that every identity valid in `S` is a semantic
consequence of `B` across all semigroups (equivalently, by Birkhoff's
completeness theorem for equational logic, derivable from `B`). -/
def IsFinitelyBased (S : FinSemigroup) : Prop :=
  ∃ B : List (SemiWord × SemiWord),
    (∀ eq ∈ B, SatisfiesInFin S eq) ∧
    ∀ eq : SemiWord × SemiWord, SatisfiesInFin S eq →
      ∀ (T : Type) [Semigroup T], (∀ b ∈ B, SatisfiesIn T b) → SatisfiesIn T eq

/-- Constructive injective encoding of a list of natural numbers via `Nat.pair`. -/
def encodeNatList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair x (encodeNatList xs) + 1

/-- Flatten the `n × n` multiplication table of `S` in row-major order into a
list of natural numbers. -/
def tableEntries (S : FinSemigroup) : List ℕ :=
  (List.finRange S.n).flatMap fun i =>
    (List.finRange S.n).map fun j => (S.mul i j).val

/-- Explicit injective encoding of a finite semigroup's order and multiplication
table into `ℕ`. -/
def encodeFinSemigroup (S : FinSemigroup) : ℕ :=
  Nat.pair S.n (encodeNatList (tableEntries S))

/-- Open Problem CS-F-LOG-0001: Is there a total computable algorithm that,
given the multiplication table of a finite semigroup `S`, decides whether `S`
is finitely based? -/
def OpenProblem : Prop :=
  ∃ decide : ℕ → Bool,
    Computable decide ∧
    ∀ S : FinSemigroup,
      (decide (encodeFinSemigroup S) = true ↔ IsFinitelyBased S)

end Boundless.Curated.CS_F_LOG_0001
