/-
Boundless Curated CS-F-CPLX-0378: the corrected dense-core conjecture with an explicit
`O(log n)` loss for the Karchmer–Wigderson composition `U_m ◇ KW_g`.

Source: N. Chukhin, A. S. Kulikov, I. Mihajlin and A. Smal, "Solving One of Many Instances Is Almost as Hard as Solving One"
(arXiv:2611.36230v1, 26 Nov 2026). Theorem 1.8 refutes the
uniform formulation of the Dinur–Meir dense-core conjecture [DM16, Conjecture 9.4], and
Section 7.3 (Question 7.3, "A corrected dense-core conjecture") asks whether an explicit
`O(log n)` loss repairs it. This file formalises Question 7.3.

Model (taken verbatim from the source; see README for the exact wording):
* Inputs live in `{0,1}^{m×n}`, i.e. `m × n` Boolean matrices `Fin m → Fin n → Bool`; row `i`
  of a matrix `A` is `A i : Fin n → Bool`.
* `g : {0,1}^n → {0,1}` is nonconstant, and `gᵐ(A) = (g(A_1), …, g(A_m))`.
* The composed relation `(U_m ◇ KW_g)` on a pair `(A, B)`: a valid output is either a cell
  `(i, j)` with `A i j ≠ B i j`, or "reject" (`none`); rejecting is allowed only when
  `gᵐ(A) = gᵐ(B)` (i.e. `g (A i) = g (B i)` for every row `i`). The relation is total.
* `KW_g`: Alice holds `x` with `g x = false`, Bob holds `y` with `g y = true`; they must
  output a coordinate `j` with `x j ≠ y j`. Karchmer and Wigderson showed `D(g) = CC(KW_g)`,
  the minimum communication cost (= formula depth of `g`).
* A deterministic protocol is a binary tree; each internal node belongs to one player and is
  labelled by a `Bool`-valued function of that player's input; depth = worst-case bits sent;
  `CC` of a relation on `X × X` is the minimum depth of a protocol correct on all of `X × X`.
* A subset `X ⊆ X0` of a core `X0` has relative density `|X| / |X0|`.

What `Goal` states (Question 7.3): there exist absolute constants `C, c > 0` such that for
every `m ≥ 1`, every `n`, and every nonconstant `g`, there is a nonempty core
`X0 ⊆ {0,1}^{m×n}` with the property that every subset `X ⊆ X0` of relative density at least
`2^(−m + loss)`, where `loss = C · √m · (log (m+2))^c`, has
`CC((U_m ◇ KW_g)|_{X×X}) ≥ D(g) − (loss + C · log n)`.

Modelling choices (all documented so faithfulness is auditable):
* `D(g)` is pinned exactly to `CC(KW_g)` by quantifying over `Dg : ℕ` under BOTH the lower
  bound (no protocol of depth `< Dg` solves `KW_g`) and the achievability (`∃` a protocol of
  depth `Dg` that solves `KW_g`); only the true formula depth satisfies both, so the body
  speaks about `D(g)` and no other value. (The earlier supplied statement used `Dg` as a
  mere lower bound, which weakened it.)
* `CC(relation|_{X×X}) ≥ b` is written as `∀ d, ∀ protocol of depth d solving on X × X,
  d ≥ b`. Protocols here have EXACT depth `d`; since a solving protocol can always be padded
  upward, this quantification equals "the minimum solving depth is `≥ b`".
* The relative-density guard `2^(−m + loss)` is a real power (`Real.rpow`). The paper poses
  the question "whenever the density threshold is at most one"; when `loss > m` the threshold
  exceeds `1`, so no `X ⊆ X0` can meet it and the hypothesis is vacuous — the guard is
  therefore self-enforcing and is left implicit.
* Logarithms are natural logs; the base of the polylog and of the `log n` term only changes
  the absolute constants `C, c`, which are existentially quantified, so this is faithful.
* `m ≥ 1` excludes the empty-matrix degeneracy (`m = 0`), where "reject" always solves the
  composed relation at depth `0`.

This is the low-density regime that Theorem 1.8 leaves open: Theorem 1.7 proves the `O(log n)`
loss only at constant relative density `(1 + 2^{1−m})/3`, and Theorem 1.8 refutes the
`Õ(√m)`-loss form, so `Goal` is neither a known theorem nor refuted. Nothing is proved here.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.CorrectedDenseCoreConjecture

/-- A deterministic two-party communication protocol of exact depth `d` on `A × B` with
outputs in `Out`: a binary tree whose internal nodes belong to Alice (query a `Bool` of her
input) or Bob (query a `Bool` of his input), and whose leaves carry outputs. -/
inductive DetCommProto (A B Out : Type) : Nat → Type
  | leaf (out : Out) : DetCommProto A B Out 0
  | alice {d : Nat} (bit : A → Bool) (t f : DetCommProto A B Out d) :
      DetCommProto A B Out (d + 1)
  | bob {d : Nat} (bit : B → Bool) (t f : DetCommProto A B Out d) :
      DetCommProto A B Out (d + 1)

/-- The output of a protocol on an input pair `(x, y)`. -/
def DetCommProto.eval {A B Out : Type} :
    {d : Nat} → DetCommProto A B Out d → A → B → Out
  | 0, .leaf o, _, _ => o
  | _ + 1, .alice bit t f, x, y => if bit x then t.eval x y else f.eval x y
  | _ + 1, .bob bit t f, x, y => if bit y then t.eval x y else f.eval x y

/-- `P` solves the Karchmer–Wigderson relation `KW_g`: on every pair `(x, y)` with
`g x = false` and `g y = true`, the output coordinate is one where `x` and `y` differ. -/
def SolvesKW {n : Nat} (g : (Fin n → Bool) → Bool)
    {d : Nat} (P : DetCommProto (Fin n → Bool) (Fin n → Bool) (Fin n) d) : Prop :=
  ∀ x y : Fin n → Bool, g x = false → g y = true → x (P.eval x y) ≠ y (P.eval x y)

/-- `P` solves the composed relation `(U_m ◇ KW_g)` restricted to `X × X`: on every pair of
matrices from `X`, a cell output must be a genuine point of difference, and the "reject"
output (`none`) is valid only when the two matrices agree under `g` on every row. -/
def SolvesComposed {m n : Nat} (g : (Fin n → Bool) → Bool)
    (X : Finset (Fin m → Fin n → Bool)) {d : Nat}
    (P : DetCommProto (Fin m → Fin n → Bool) (Fin m → Fin n → Bool)
      (Option (Fin m × Fin n)) d) : Prop :=
  ∀ A ∈ X, ∀ B ∈ X,
    match P.eval A B with
    | some ij => A ij.1 ij.2 ≠ B ij.1 ij.2
    | none => ∀ i : Fin m, g (A i) = g (B i)

/-- The loss term `C · √m · (log (m + 2))^c`. -/
noncomputable def lossTerm (C c : ℝ) (m : Nat) : ℝ :=
  C * Real.sqrt (m : ℝ) * Real.rpow (Real.log ((m : ℝ) + 2)) c

/--
**Question 7.3 (Chukhin–Kulikov–Mihajlin–Smal 2026, arXiv:2611.36230v1)**: does an explicit
`O(log n)` loss repair the uniform dense-core conjecture for `U_m ◇ KW_g`? There exist
absolute constants `C, c > 0` such that for every `m ≥ 1`, every `n` and every nonconstant
`g`, some nonempty core `X0 ⊆ {0,1}^{m×n}` satisfies: for every subset `X ⊆ X0` of relative
density at least `2^(−m + C√m(log(m+2))^c)`, the communication complexity of
`(U_m ◇ KW_g)` restricted to `X × X` is at least `D(g) − (C√m(log(m+2))^c + C·log n)`.
-/
def Goal : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (m n : Nat) (g : (Fin n → Bool) → Bool),
      1 ≤ m →
      (∃ x0 x1 : Fin n → Bool, g x0 = false ∧ g x1 = true) →
      ∀ Dg : Nat,
        (∀ d : Nat, d < Dg →
          ∀ P : DetCommProto (Fin n → Bool) (Fin n → Bool) (Fin n) d, ¬ SolvesKW g P) →
        (∃ P : DetCommProto (Fin n → Bool) (Fin n → Bool) (Fin n) Dg, SolvesKW g P) →
        ∃ X0 : Finset (Fin m → Fin n → Bool), X0.Nonempty ∧
          ∀ X : Finset (Fin m → Fin n → Bool), X ⊆ X0 →
            (X.card : ℝ) ≥ (X0.card : ℝ) * Real.rpow 2 (-(m : ℝ) + lossTerm C c m) →
            ∀ (d : Nat)
              (P : DetCommProto (Fin m → Fin n → Bool) (Fin m → Fin n → Bool)
                (Option (Fin m × Fin n)) d),
              SolvesComposed g X P →
              (d : ℝ) ≥ (Dg : ℝ) - (lossTerm C c m + C * Real.log (n : ℝ))

end Boundless.Problems.Curated.CorrectedDenseCoreConjecture
