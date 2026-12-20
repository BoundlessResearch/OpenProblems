/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B121fm-FM439): if a prime `p`
divides the degree of no finite Galois extension of a field `K`, is `K` large in the sense of Pop?

Source: W. Johnson, "A conjecture on Galois groups and large fields", arXiv:2610.41843v1
(October 2026), Conjecture 1.2: "Suppose that Gal(K) is prime-to-p, in the sense that for every
finite Galois extension L/K, the degree [L:K] is prime to p. Then K is large." No relation between
`p` and the characteristic of `K` is assumed (footnote 1), and `K` need not be perfect. Large means:
every smooth algebraic curve over `K` with a `K`-rational point has infinitely many of them.

What `Goal` states. For every prime `p` and every field `K` such that `p ∤ [L : K]` for every finite
Galois extension `L/K`, the field `K` is existentially closed in the Laurent series field `K((t))`.

Modelling choices.
* Largeness is stated through Pop's characterization: a field is large iff it is existentially
  closed in `K((t))` (Bary-Soroker–Fehm, "Open problems in the theory of ample fields",
  arXiv:1106.1310, Proposition 2.1 (1) ⇔ (3), citing Pop, Ann. of Math. 144 (1996)). Mathlib has no
  smooth curves with rational points in a usable form, while `LaurentSeries K` is available.
* Existential closedness is stated for finite systems of polynomial equations with coefficients in
  `K`: an existential sentence with parameters from `K` is a disjunction of conjunctions of
  equations and inequations, a disjunction is satisfiable iff one disjunct is, and over a field an
  inequation `f ≠ 0` is equivalent to `∃ y, f y - 1 = 0`. So this is exactly `K ≼∃ K((t))`.
* Finite Galois extensions are quantified over fields `L : Type` with `[Algebra K L]`,
  `[FiniteDimensional K L]` and `[IsGalois K L]`; `K : Type`, which loses nothing since every finite
  extension of `K` has an isomorphic copy in the same universe.
* Finite fields fail the hypothesis (they have extensions of every degree), so `K` is infinite
  without a separate guard.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.MvPolynomial.Basic

namespace Boundless.Problems.Curated.PrimeToPGaloisLargeField

/-- `Gal(K)` is prime to `p`: `p` divides the degree of no finite Galois extension of `K`. -/
def GaloisPrimeTo (p : ℕ) (K : Type) [Field K] : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
    ¬ p ∣ Module.finrank K L

/-- `K` is existentially closed in `K((t))`: every finite system of polynomial equations over `K`
that has a solution in `K((t))` has a solution in `K`. -/
def ExistentiallyClosedInLaurentSeries (K : Type) [Field K] : Prop :=
  ∀ (n : ℕ) (F : Finset (MvPolynomial (Fin n) K)),
    (∃ x : Fin n → LaurentSeries K, ∀ f ∈ F, MvPolynomial.aeval x f = 0) →
      ∃ x : Fin n → K, ∀ f ∈ F, MvPolynomial.eval x f = 0

/-- Johnson's conjecture: a field whose absolute Galois group is prime to some prime `p` is large
(stated via Pop's equivalent: existentially closed in `K((t))`). -/
def Goal : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (K : Type) [Field K],
    GaloisPrimeTo p K → ExistentiallyClosedInLaurentSeries K

end Boundless.Problems.Curated.PrimeToPGaloisLargeField
