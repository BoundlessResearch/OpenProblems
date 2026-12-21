/-
Boundless Curated (literature; B127db-TC768): is the infinite clique problem for synchronous
ω-regular binary relations decidable?

Source (Pascal Bergsträßer, "Ramsey Quantifiers in First-Order Logic: Complexity and Applications
to Verification", PhD thesis, RPTU Kaiserslautern-Landau, 2025, p. 10 (PDF p. 22), doi:10.26204/KLUEDO/9049, citing Dietrich Kuske,
STACS 2010): "Decidability of the infinite clique problem for ω-regular relations is a longstanding
open problem [Kus10]."

What `Goal` states: there exists a total computable decider (in `Nat.Partrec`) that, given the
explicit natural-number encoding of any synchronous nondeterministic Büchi automaton `A` over a
nonempty finite alphabet, accepts if and only if `A` recognizes an ω-regular binary relation
containing an infinite symmetric clique.
-/
import Mathlib.Computability.Partrec

namespace Boundless.Problems.Curated.OmegaRegularInfiniteClique

/-- A synchronous nondeterministic Büchi automaton reading pairs of letters from `Fin alpha`
    in lock-step. -/
structure SyncBuchiAut where
  alpha : Nat
  alpha_pos : 0 < alpha
  states : Nat
  states_pos : 0 < states
  init : Fin states → Bool
  trans : Fin states → Fin alpha → Fin alpha → Fin states → Bool
  acc : Fin states → Bool

/-- Acceptance of a pair of ω-words `(u, v)` by a synchronous nondeterministic Büchi automaton. -/
def Accepts (A : SyncBuchiAut) (u v : Nat → Fin A.alpha) : Prop :=
  ∃ ρ : Nat → Fin A.states,
    A.init (ρ 0) = true ∧
    (∀ i : Nat, A.trans (ρ i) (u i) (v i) (ρ (i + 1)) = true) ∧
    (∀ n : Nat, ∃ m : Nat, n ≤ m ∧ A.acc (ρ m) = true)

/-- `A` has an infinite symmetric clique: an infinite sequence of pairwise distinct ω-words
    such that every ordered pair of distinct elements is accepted by `A`. -/
def HasInfiniteClique (A : SyncBuchiAut) : Prop :=
  ∃ f : Nat → (Nat → Fin A.alpha),
    Function.Injective f ∧
    ∀ i j : Nat, i ≠ j → Accepts A (f i) (f j)

/-- Prefix-free Cantor-pair encoding of a list of natural numbers. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.pair x (encodeNatList xs) + 1

/-- Explicit encoding of a `SyncBuchiAut` as a natural number. -/
def encodeAut (A : SyncBuchiAut) : Nat :=
  let initBits := (List.finRange A.states).map fun q => if A.init q then 1 else 0
  let accBits := (List.finRange A.states).map fun q => if A.acc q then 1 else 0
  let transBits :=
    (List.finRange A.states).flatMap fun q =>
      (List.finRange A.alpha).flatMap fun a =>
        (List.finRange A.alpha).flatMap fun b =>
          (List.finRange A.states).map fun q' =>
            if A.trans q a b q' then 1 else 0
  Nat.pair (Nat.pair A.alpha A.states)
    (Nat.pair (encodeNatList initBits) (Nat.pair (encodeNatList accBits) (encodeNatList transBits)))

/-- **CS-F-LOG-0138 (Kuske 2010; Bergsträßer 2024)**:
    is the infinite clique problem for synchronous ω-regular binary relations decidable? -/
def Goal : Prop :=
  ∃ dec : Nat → Nat,
    Nat.Partrec (fun n => Part.some (dec n)) ∧
    ∀ A : SyncBuchiAut, (dec (encodeAut A) ≠ 0) ↔ HasInfiniteClique A

end Boundless.Problems.Curated.OmegaRegularInfiniteClique
