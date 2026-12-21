/-
Boundless Curated DriveCurated B125fm-CG446 — Optimality of modular codes among uniacute spherical
L-codes in high dimensions.

Source: Saba Lepsveridze, Aleksandre Saatashvili, Yufei Zhao, "Uniacute Spherical Codes",
Combinatorica 45, 8 (2025); arXiv:2311.17734. Definition 2.4 (template), Definition 2.5 (modular
code), Conjecture 2.6 (Modularity).

Conjecture 2.6 (verbatim): "Let α, β ∈ (0,1) and L ⊆ [−1,−β] ∪ {α} with α ∈ L. Then
N_L(d) = N_L^mod(d) + o(d) as d → ∞", where N_L(d) is the maximum size of a spherical L-code in
R^d and N_L^mod(d) the maximum size of a modular one.

`Goal` states Conjecture 2.6 in equivalent relational form: for all admissible α, β, L and every
ε > 0, there is a dimension threshold d0 such that in every dimension d ≥ d0, every L-code is
matched in size, up to εd, by some MODULAR L-code. (Since modular codes are themselves L-codes,
N_L^mod(d) ≤ N_L(d) always; the relational statement gives N_L(d) ≤ N_L^mod(d) + εd for d ≥ d0,
i.e. N_L(d) − N_L^mod(d) = o(d). The two forms are equivalent because for fixed d the sizes are
bounded, so the maxima are attained.)

Modelling choices (and the fix to the originally supplied statement):
* CODES ARE CONCRETE. An L-code of size n in R^d is an injective family c : Fin n → (Fin d → ℝ) of
  unit vectors (⟨c i, c i⟩ = 1) whose pairwise inner products ⟨c i, c j⟩ (i ≠ j) lie in L. "Max
  size" is the cardinality n of such a family. MODULAR is Definitions 2.4–2.5: there is a block
  labelling of the indices and a template matrix T whose (i,j) entry is α when i, j share a block
  and a constant γ ∈ L∖{α} depending only on the two blocks otherwise, with T positive
  semidefinite, such that Gram(c) − T is positive semidefinite. The originally supplied statement
  left maxCodeSize and maxModularCodeSize as free functions ℕ → ℕ in a structure, so the goal
  (eventual equality) was refuted by the model maxCode = 1, maxMod = 0 and provably false, with
  neither "code", "max size" nor "modular" carrying any real meaning. Encoding the geometry
  concretely fixes this.
* L is an arbitrary set with α ∈ L ⊆ [−1,−β] ∪ {α}, exactly as in the conjecture; α, β ∈ (0,1).
* The conjecture's o(d) slack is kept (the supplied version even strengthened it to exact eventual
  equality): the bound is n ≤ m + εd for every ε > 0, which is N_L(d) − N_L^mod(d) = o(d).
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Interval.Set.Basic

namespace Boundless.Problems.Curated.ModularSphericalCodesOptimal

/-- Euclidean inner product on `Fin d → ℝ`. -/
def ip {d : Nat} (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

/-- A spherical `L`-code of size `n` in `ℝ^d`: an injective family of unit vectors whose pairwise
    inner products lie in `L`. -/
def IsLCode {n d : Nat} (L : Set ℝ) (c : Fin n → (Fin d → ℝ)) : Prop :=
  Function.Injective c ∧
  (∀ i, ip (c i) (c i) = 1) ∧
  (∀ i j, i ≠ j → ip (c i) (c j) ∈ L)

/-- Gram matrix of a code. -/
def gram {n d : Nat} (c : Fin n → (Fin d → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ip (c i) (c j)

/-- Template matrix (Definition 2.4) for a block labelling `blk` and off-block values `γ`: entry
    `(i,j)` is `α` when `i` and `j` share a block, else the block-constant value `γ (blk i) (blk j)`. -/
def templateMatrix {n : Nat} (α : ℝ) (blk : Fin n → Fin n) (γ : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if blk i = blk j then α else γ (blk i) (blk j)

/-- A code is modular (Definition 2.5): there is a template `T` (positive semidefinite, off-block
    values in `L∖{α}`) with `Gram(c) − T` positive semidefinite. -/
def IsModular {n d : Nat} (α : ℝ) (L : Set ℝ) (c : Fin n → (Fin d → ℝ)) : Prop :=
  ∃ (blk : Fin n → Fin n) (γ : Fin n → Fin n → ℝ),
    (∀ a b, a ≠ b → γ a b ∈ L ∧ γ a b ≠ α) ∧
    (templateMatrix α blk γ).PosSemidef ∧
    ((gram c) - templateMatrix α blk γ).PosSemidef

/--
**CG446 (Lepsveridze–Saatashvili–Zhao, arXiv:2311.17734, Conjecture 2.6):**
For every uniacute `L ⊆ [−1,−β] ∪ {α}` (with `α ∈ L`, `α, β ∈ (0,1)`) and every `ε > 0`, there is a
dimension threshold beyond which every spherical `L`-code is matched in size, up to `εd`, by a
modular `L`-code — i.e. `N_L(d) = N_L^mod(d) + o(d)`.
-/
def Goal : Prop :=
  ∀ (α β : ℝ) (L : Set ℝ),
    0 < α → α < 1 → 0 < β → β < 1 →
    α ∈ L → L ⊆ Set.Icc (-1 : ℝ) (-β) ∪ {α} →
    ∀ ε : ℝ, 0 < ε →
      ∃ d0 : Nat, ∀ d : Nat, d0 ≤ d →
        ∀ (n : Nat) (c : Fin n → (Fin d → ℝ)),
          IsLCode L c →
            ∃ (m : Nat) (c' : Fin m → (Fin d → ℝ)),
              IsLCode L c' ∧ IsModular α L c' ∧ (n : ℝ) ≤ (m : ℝ) + ε * (d : ℝ)

end Boundless.Problems.Curated.ModularSphericalCodesOptimal
