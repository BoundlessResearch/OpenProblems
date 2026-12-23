/-
Boundless Curated MATH-CO-COMB-0162: is there no conflict-free placement of `n^{d-1}` queens on the
modular torus `ℤ_n^d` whenever `n` has a prime divisor below `2^d`?

Question: Kada Williams (arXiv:2404.18237, "Torus Queen Independence", 2024; v4 2026) studies
non-attacking (conflict-free) queen placements on the `d`-dimensional modular torus `(ℤ/nℤ)^d`, where
a queen attacks along any nonzero king-move direction `u ∈ {-1,0,1}^d`. Source (abstract): "We
conjecture and partially prove that no n^{d-1} queens on ℤ_n^d are conflict-free if n is divisible by
a prime less than 2^d." The case `d = 2` is Pólya's 1918 result; higher dimensions are partially
proven.

What `Goal` states: for every dimension `d ≥ 2` and every integer `n ≥ 2` that is divisible by some
prime `p < 2^d`, there is no conflict-free placement of `n^{d-1}` queens on `ℤ_n^d`.

Modelling choices:
* Positions live in `Fin d → ZMod n`; two distinct positions `x, y` attack each other if
  `x - y = t · u` for some scalar `t : ZMod n` and nonzero direction `u ∈ {-1,0,1}^d`.
* A placement of `M` queens is a map `Q : Fin M → (Fin d → ZMod n)`; conflict-free means `Q` is
  injective and no two (indexed) queens attack each other. `Goal` takes `M = n^{d-1}`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic

namespace Boundless.Problems.Curated.TorusQueenPrimeDivisorObstruction

/-- Two distinct queen positions `x, y ∈ (ℤ/nℤ)^d` attack each other on the `d`-dimensional modular
torus if `x - y = t · u` for some scalar `t ∈ ℤ/nℤ` and a nonzero king-move direction
`u ∈ {-1,0,1}^d \ {0}`. -/
def TorusQueensAttack {n d : ℕ} (x y : Fin d → ZMod n) : Prop :=
  x ≠ y ∧
  ∃ (t : ZMod n) (u : Fin d → ℤ),
    (∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1) ∧
    (∃ i, u i ≠ 0) ∧
    ∀ i : Fin d, x i - y i = t * (u i : ZMod n)

/-- A set of `M` queens on `ℤ_n^d` is conflict-free (independent) if all positions are distinct and
no pair attacks each other. -/
def IsConflictFreeTorusQueens {n d M : ℕ} (Q : Fin M → (Fin d → ZMod n)) : Prop :=
  Function.Injective Q ∧ ∀ a b : Fin M, ¬ TorusQueensAttack (Q a) (Q b)

/-- For every dimension `d ≥ 2` and every integer `n ≥ 2` divisible by some prime `p < 2^d`, there
is no conflict-free placement of `n^{d-1}` queens on the modular torus `ℤ_n^d` (Williams, 2024). -/
def Goal : Prop :=
  ∀ (d n : ℕ), 2 ≤ d → 2 ≤ n →
    (∃ p : ℕ, Nat.Prime p ∧ p < 2 ^ d ∧ p ∣ n) →
    ∀ Q : Fin (n ^ (d - 1)) → (Fin d → ZMod n), ¬ IsConflictFreeTorusQueens Q

end Boundless.Problems.Curated.TorusQueenPrimeDivisorObstruction
