import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B182ai-AS1525): is the set `N₀`
of positive integers `n` for which `Sp_{2n}(2)` contains no irreducible unisingular subgroup infinite?

Source: Alexandre Zalesski, "Unisingular subgroups of symplectic group Sp_{2n}(2) for 2n < 250"
(arXiv:2401.16075v1, 29 Jan 2024), Conjecture 1: "N₀ is infinite", where N₀ is the set of integers
`n ≥ 1` such that `Sp_{2n}(2)` contains no unisingular irreducible subgroup, and a linear group is
unisingular if every element of it has eigenvalue 1. Reconfirmed open in Zalesski's problem list
arXiv:2509.24018v1, Problem 26(b) (28 Sep 2025).

What `Goal` states: for every bound `N` there is `n ≥ N` with `n ≥ 1` such that there is no subgroup
`H ⊆ Sp_{2n}(2)` that is both unisingular and irreducible — i.e. `N₀` is unbounded, hence infinite.

Modelling choices:
* `Sp_{2n}(2)` acts on `(ZMod 2)^{2n}`, with the standard non-degenerate alternating form `sympJ n`
  (anti-diagonal of 1s; over `ZMod 2` this is alternating, as the diagonal is zero). `InSp2n n M`
  says `M` preserves the form.
* A subgroup is modelled as a set `H` of matrices closed under `1` and `*` with every element in
  `Sp_{2n}(2)`; for a finite group, closure under the identity and the product is sufficient to be a
  subgroup (every element has finite order, so inverses are positive powers and lie in `H`).
* `IsUnisingular H`: every `M ∈ H` fixes a nonzero vector (`M.mulVec v = v`, i.e. has eigenvalue 1).
* `IsIrreducible H`: the only `H`-invariant `ZMod 2`-subspaces of `(ZMod 2)^{2n}` are `⊥` and `⊤`.
* `Goal` is not trivially true: the trivial subgroup `H = {1}` is unisingular but not irreducible for
  `n ≥ 1`, so the inner existential is a genuine constraint.
-/

namespace Boundless.Problems.Curated.Sp2nUnisingularInfinite

/-- Standard non-degenerate alternating symplectic form matrix `J_n` on `(ZMod 2)^{2n}`:
anti-diagonal 1s (symmetric with zero diagonal since `i + j + 1 = 2n` implies `i ≠ j`). -/
def sympJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2) :=
  Matrix.of fun i j => if i.val + j.val + 1 = 2 * n then 1 else 0

/-- `M` belongs to the symplectic group `Sp_{2n}(2)` preserving `sympJ n`. -/
def InSp2n (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) : Prop :=
  M.transpose * sympJ n * M = sympJ n

/-- `H` is a subgroup of `Sp_{2n}(2)` (for a finite group, closure under `1` and `*` suffices). -/
def IsSpSubgroup (n : ℕ) (H : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2))) : Prop :=
  (∀ M ∈ H, InSp2n n M) ∧
  (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)) ∈ H ∧
  (∀ M₁ ∈ H, ∀ M₂ ∈ H, M₁ * M₂ ∈ H)

/-- Every matrix in `H` has eigenvalue `1` over `ZMod 2`. -/
def IsUnisingular {n : ℕ} (H : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2))) : Prop :=
  ∀ M ∈ H, ∃ v : Fin (2 * n) → ZMod 2, v ≠ 0 ∧ M.mulVec v = v

/-- `H` acts irreducibly on `(ZMod 2)^{2n}`: the only `H`-invariant subspaces are `⊥` and `⊤`. -/
def IsIrreducible {n : ℕ} (H : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2))) : Prop :=
  ∀ W : Submodule (ZMod 2) (Fin (2 * n) → ZMod 2),
    (∀ M ∈ H, ∀ v ∈ W, M.mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- Conjecture 1 (Zalesski): there are infinitely many positive integers `n` such that
`Sp_{2n}(2)` has no irreducible unisingular subgroup. -/
def Goal : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ¬ ∃ H : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)),
      IsSpSubgroup n H ∧ IsUnisingular H ∧ IsIrreducible H

end Boundless.Problems.Curated.Sp2nUnisingularInfinite
