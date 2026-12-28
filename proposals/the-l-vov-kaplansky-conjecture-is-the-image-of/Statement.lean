/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B198ai-AS1562): the
L'vov–Kaplansky conjecture over `ℂ`.

For a multilinear noncommutative polynomial `f(x_1, …, x_d) = ∑_{σ ∈ S_d} c_σ x_{σ(1)} ⋯ x_{σ(d)}`
over `ℂ`, the conjecture states that the image `f(M_n(ℂ)^d)` is a vector subspace of `M_n(ℂ)`;
since the span of the image is one of `{0}`, the scalars, `sl_n` or `M_n` (Brešar–Klep), this is
equivalent to the image being one of these four spaces. Known: `n = 2` (Kanel-Belov, Malev and
Rowen), `d = 3` for all `n` (Vitas), and all `n ≥ N_d` for each `d` (arXiv:2612.07291). The
source states that the conjecture is open in general for `n ≥ 3` and `d ≥ 4`.

Formalisation choices:
* The polynomial is given by its coefficients `c σ`; monomials are ordered products via
  `List.prod`.
* `Goal` states the four-space form for all `n, d ≥ 1`.
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Boundless.Problems.Curated.LvovKaplanskyConjecture

/-- `f(X_1, …, X_d) = ∑_σ c_σ X_{σ(1)} ⋯ X_{σ(d)}`. -/
def evalMultilinear {n d : ℕ} (c : Equiv.Perm (Fin d) → ℂ)
    (X : Fin d → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ σ : Equiv.Perm (Fin d), c σ • ((List.finRange d).map (fun i => X (σ i))).prod

/-- The image of `f` on `M_n(ℂ)^d`. -/
def image (n d : ℕ) (c : Equiv.Perm (Fin d) → ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  Set.range (evalMultilinear (n := n) c)

/-- The L'vov–Kaplansky conjecture over `ℂ`. -/
def Goal : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → ∀ c : Equiv.Perm (Fin d) → ℂ,
    image n d c = {0} ∨
    image n d c = {M | ∃ z : ℂ, M = z • (1 : Matrix (Fin n) (Fin n) ℂ)} ∨
    image n d c = {M | M.trace = 0} ∨
    image n d c = Set.univ

end Boundless.Problems.Curated.LvovKaplanskyConjecture
