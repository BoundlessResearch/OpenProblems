/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B150db-TC861): is the
Coester–Tudose lower bound `D_k` the exact deterministic competitive ratio for chasing sets of
cardinality at most `k` (metrical service systems, width-`k` layered graph traversal)?

Source: C. Coester and A. Tudose, "Chasing Small Sets Optimally Against Adaptive Adversaries",
arXiv:2605.10927v1 (May 2026). They define `D_1 = 1`, `D_{k+1} = 2 D_k + √(8 + 8 D_k) + 3`, prove
that every deterministic online algorithm has competitive ratio at least `D_k` (Theorem 3), and
write: "We conjecture that D_k is exactly tight for all k ≥ 1. We prove that this indeed holds for
k = 3." (`D_2 = 9` was known to be optimal, Chrobak–Larmore 1991.)

What `Goal` states: for every `k ≥ 1` there is a deterministic online algorithm whose cost on every
instance with request sets of size between `1` and `k` is at most `D_k` times the cost of every
offline solution (hence of the optimum).

Modelling choices:
* Problem (Section 1 of the source): the player starts at `s0`; at each time a set `S_t` with
  `1 ≤ |S_t| ≤ k` is revealed and the player moves to a point of `S_t`, paying the distance. The
  competitive ratio is strict, exactly as the source defines it: cost `≤ ρ · OPT`, with no additive
  constant.
* Metric spaces: instances are finite metric spaces on `Fin n` (every instance only involves
  finitely many points). The algorithm sees the whole labelled space in its input, so we make it
  online in the metric sense by the condition `online`: its choice may depend only on the metric
  and the label order restricted to `s0` and the points revealed so far; formally it must commute
  with every map that preserves distances and the order of labels on the revealed points. The order
  is kept so that deterministic tie-breaking is possible; the adversary chooses the labels. This
  matches the source, where the metric is revealed only through the requests.
* The algorithm may depend on `k` (∀ k ∃ algorithm). The source's algorithms do not know `k` in
  advance; the conjecture asks, for each `k`, whether ratio `D_k` is attainable for sets of size at
  most `k`, which is what is stated. For `k = 1` the move is forced and the ratio is `1 = D_1`; the
  source proves `k = 2, 3`.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Image

namespace Boundless.Problems.Curated.ChasingSmallSetsExactRatio

/-- The Coester–Tudose sequence: `D 1 = 1`, `D (k+1) = 2 D k + √(8 + 8 D k) + 3`
(`D 0` is unused). -/
noncomputable def D : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * D (k + 1) + Real.sqrt (8 + 8 * D (k + 1)) + 3

/-- A finite metric space on `Fin n`. -/
structure FinMetric where
  n : ℕ
  dist : Fin n → Fin n → ℝ
  dist_self : ∀ x, dist x x = 0
  eq_of_dist_eq_zero : ∀ x y, dist x y = 0 → x = y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- The start point together with all points revealed in `hist`. -/
def revealed {M : FinMetric} (s0 : Fin M.n) (hist : List (Finset (Fin M.n))) :
    Finset (Fin M.n) :=
  insert s0 (hist.foldr (· ∪ ·) ∅)

/-- A deterministic online algorithm: after the requests `hist` it stands at
`choose M s0 hist`, a point of the last request; its choice depends only on the metric and the
label order on the revealed points. -/
structure OnlineAlg where
  choose : (M : FinMetric) → Fin M.n → List (Finset (Fin M.n)) → Fin M.n
  valid : ∀ (M : FinMetric) (s0 : Fin M.n) (hist : List (Finset (Fin M.n)))
    (S : Finset (Fin M.n)), S.Nonempty → choose M s0 (hist ++ [S]) ∈ S
  online : ∀ (M M' : FinMetric) (f : Fin M.n → Fin M'.n) (s0 : Fin M.n)
    (hist : List (Finset (Fin M.n))),
    (∀ x ∈ revealed s0 hist, ∀ y ∈ revealed s0 hist,
      M'.dist (f x) (f y) = M.dist x y ∧ (x < y → f x < f y)) →
    choose M' (f s0) (hist.map (Finset.image f)) = f (choose M s0 hist)

/-- Total length of the walk `s0 → p₁ → p₂ → ⋯`. -/
def pathCost (M : FinMetric) : Fin M.n → List (Fin M.n) → ℝ
  | _, [] => 0
  | cur, p :: rest => M.dist cur p + pathCost M p rest

/-- The positions of `A` after each request. -/
def trajectory (A : OnlineAlg) (M : FinMetric) (s0 : Fin M.n)
    (reqs : List (Finset (Fin M.n))) : List (Fin M.n) :=
  (List.range reqs.length).map fun t => A.choose M s0 (reqs.take (t + 1))

/-- Coester–Tudose conjecture: for every `k ≥ 1` some deterministic online algorithm is strictly
`D k`-competitive for chasing sets of cardinality at most `k`. -/
def Goal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A : OnlineAlg,
    ∀ (M : FinMetric) (s0 : Fin M.n) (reqs : List (Finset (Fin M.n))),
      (∀ S ∈ reqs, 1 ≤ S.card ∧ S.card ≤ k) →
      ∀ pts : List (Fin M.n), List.Forall₂ (fun p S => p ∈ S) pts reqs →
        pathCost M s0 (trajectory A M s0 reqs) ≤ D k * pathCost M s0 pts

end Boundless.Problems.Curated.ChasingSmallSetsExactRatio
