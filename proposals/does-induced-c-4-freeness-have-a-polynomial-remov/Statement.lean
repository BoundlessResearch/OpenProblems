/-
Boundless Curated CS-F-GRPH-0582 (Drive B137db-TC807): does
induced `C₄`-freeness have a polynomial removal lemma?

Source: L. Gishboliner, A. Shapira, "Polynomial Property Testing" (survey, arXiv:2508.16878),
Conjecture 3.6: `q_{ind-C₄-free}(ε) = poly(1/ε)`; "The first key open case for Problem 3.14 is
the case `𝓕 = {C₄}` (i.e., Conjecture 3.6)." By Alon–Shapira and Alon–Fox (their Theorem 3.5),
induced `F`-freeness is polynomially testable for `F ∈ {P₂, P̄₂, P₃, P̄₃, P₄}` and needs
`(1/ε)^{Ω(log 1/ε)}` queries for every other `F` except `C₄` and `C̄₄`; the best upper bound for
`C₄` is `2^{poly(1/ε)}` (Gishboliner–Shapira).

What `Goal` states: there are `c > 0` and `k ≥ 1` such that for all `0 < ε < 1`, `n ≥ 1` and
every simple graph `G` on `n` vertices that is `ε`-far from induced `C₄`-free (every induced
`C₄`-free simple graph on the same vertex set differs from `G` in at least `ε n²` vertex pairs),
`G` has at least `c εᵏ n⁴` induced copies of `C₄`.

Modelling choices:
* This is the standard counting form of a polynomial removal lemma for a single forbidden
  induced subgraph; it is equivalent to the survey's sampling form `q(ε) = poly(1/ε)` (a sample of
  `poly(1/ε)` vertices then contains an induced `C₄` with probability `0.99`, and conversely).
* Graphs are symmetric loopless Boolean adjacency matrices on `Fin n`; distance counts unordered
  pairs `u < v` where the adjacencies differ.
* Copies are labelled 4-tuples `(a, b, c, d)` of distinct vertices with `ab, bc, cd, da` edges and
  `ac, bd` non-edges; each induced `C₄` is counted 8 times, which only changes `c`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod

namespace Boundless.Problems.Curated.PolynomialInducedC4Removal

/-- A graph on `Fin n` as a Boolean adjacency matrix. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- Simple undirected: loopless and symmetric. -/
def Simple {n : ℕ} (g : Graph n) : Prop :=
  (∀ v, g v v = false) ∧ ∀ u v, g u v = g v u

/-- Number of unordered pairs `u < v` on which `G` and `H` differ. -/
noncomputable def editDist {n : ℕ} (G H : Graph n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G p.1 p.2 ≠ H p.1 p.2)).card

/-- `a - b - c - d - a` is an induced 4-cycle of `G`. -/
def IsInducedC4 {n : ℕ} (G : Graph n) (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  G a b = true ∧ G b c = true ∧ G c d = true ∧ G d a = true ∧
  G a c = false ∧ G b d = false

/-- `G` has no induced 4-cycle. -/
def IsInducedC4Free {n : ℕ} (G : Graph n) : Prop :=
  ∀ a b c d : Fin n, ¬ IsInducedC4 G a b c d

open Classical in
/-- Number of labelled induced 4-cycles of `G`. -/
noncomputable def inducedC4Count {n : ℕ} (G : Graph n) : ℕ :=
  (Finset.univ.filter (fun t : Fin n × Fin n × Fin n × Fin n =>
    IsInducedC4 G t.1 t.2.1 t.2.2.1 t.2.2.2)).card

/-- `G` is `ε`-far from induced `C₄`-free. -/
def IsEpsFar {n : ℕ} (G : Graph n) (ε : ℝ) : Prop :=
  ∀ H : Graph n, Simple H → IsInducedC4Free H → ε * (n : ℝ) ^ 2 ≤ (editDist G H : ℝ)

/-- Conjecture 3.6 of Gishboliner–Shapira: a polynomial induced `C₄`-removal lemma. -/
def Goal : Prop :=
  ∃ (c : ℝ) (k : ℕ), 0 < c ∧ 1 ≤ k ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, 1 ≤ n → ∀ G : Graph n, Simple G → IsEpsFar G ε →
      c * ε ^ k * (n : ℝ) ^ 4 ≤ (inducedC4Count G : ℝ)

end Boundless.Problems.Curated.PolynomialInducedC4Removal
