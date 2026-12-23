/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B146db-TC846): is there a
deterministic proportional cake-cutting protocol in the Robertson–Webb model using `O(n)` cut
queries and `O(n log n)` evaluation queries?

Source: S. Arndt, S. Im, B. Moseley and K. Pruhs, No, Cake Cutting Really is a Piece of Cake
(arXiv:2606.07238v3, SODA 2027), Open Question 2: "For deterministic algorithms, what is the
optimal tradeoff between the number of cut queries and the number of evaluation queries, when the
number of cut queries is in the range from Ω(n) to O(n log n)? In particular, when the number of
cut queries is O(n), can the number of evaluation queries be O(n log n)?" Their Late-Early
algorithm uses `O(n)` cuts and `O(n²)` evaluations; Even–Paz uses `O(n log n)` cuts; Edmonds and
Pruhs prove `Ω(n log n)` queries in total. N. Shah announced (August 2026, no public proof located
by the authors) `O_ε(n)` cuts with `O_ε(n^{1+ε})` evaluations; unverified, and not `O(n log n)`.

What `Goal` states (the "yes" side of the "in particular" question): there is `C` such that for
every `n ≥ 2` some deterministic Robertson–Webb protocol for `n` players, on every profile of
valuations and every admissible way of answering cut queries, makes at most `C n` cut queries and
at most `C n (⌊log₂ n⌋ + 1)` evaluation queries and ends with an assignment of the pieces between
consecutive cut points in which every player gets value at least `1/n`.

Modelling choices:
* Valuations: player `p` is described by `F_p(x) = V_p(0, x)`, any continuous nondecreasing
  `F_p : [0,1] → [0,1]` with `F_p(0) = 0`, `F_p(1) = 1`; `V_p(a, b) = F_p(b) − F_p(a)`. This covers
  the source's model (densities `μ_p ≥ 0` with integral one, zero-value regions allowed, Section
  3.7). Allowing every continuous `F_p` changes nothing for Robertson–Webb protocols: a run only
  sees finitely many values, and piecewise-linear interpolation of them gives a density
  valuation with the same run and the same piece values.
* Queries: `Cut_p(α)` returns some `y ∈ [0,1]` with `F_p(y) = α` (targets are clamped to
  `[0,1]`); in zero-value regions the answer is chosen adversarially and may differ between
  repeated calls (the responder may depend on the query number), as in Section 3.7.
  `Eval_p(y)` returns `F_p(y)` for a point `y` returned by an earlier cut query (an index outside
  the list evaluates the known point `0`).
* Protocols are deterministic adaptive trees over real answers; at a leaf the elementary intervals
  between consecutive points of `{0, 1} ∪ {cut answers}` (sorted) are assigned to players, so a
  player's part may be a union of intervals, as the source allows. Players are truthful.
* `log n` is written as `⌊log₂ n⌋ + 1`, the same up to a constant factor for `n ≥ 2`.
-/
import Mathlib.Data.List.Sort
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Log

namespace Boundless.Problems.Curated.ProportionalCakeLinearCutsFewEvals

/-- `F` is a valuation: continuous and nondecreasing on `[0,1]`, from `0` to `1`. -/
def IsValuation (F : ℝ → ℝ) : Prop :=
  F 0 = 0 ∧ F 1 = 1 ∧ MonotoneOn F (Set.Icc 0 1) ∧ ContinuousOn F (Set.Icc 0 1)

/-- Deterministic Robertson–Webb protocol for `n` players. -/
inductive Protocol (n : ℕ) where
  /-- Stop; `owner j` receives the `j`-th elementary interval. -/
  | done (owner : ℕ → Fin n)
  /-- Ask `Cut_p(α)` and continue with the answer. -/
  | cut (p : Fin n) (α : ℝ) (next : ℝ → Protocol n)
  /-- Ask `Eval_p` at the `i`-th earlier cut answer and continue with the answer. -/
  | eval (p : Fin n) (i : ℕ) (next : ℝ → Protocol n)

/-- Result of a run: query counts, the cut answers in order, and the final assignment. -/
structure Outcome (n : ℕ) where
  cuts : ℕ
  evals : ℕ
  points : List ℝ
  owner : ℕ → Fin n

/-- Clamp a target to `[0,1]`. -/
noncomputable def clamp (α : ℝ) : ℝ := max 0 (min 1 α)

/-- Run a protocol with valuations `F` and cut responder `resp` (query number, player, target),
starting from the cut answers `pts`. -/
noncomputable def run {n : ℕ} (F : Fin n → ℝ → ℝ) (resp : ℕ → Fin n → ℝ → ℝ) :
    Protocol n → List ℝ → Outcome n
  | .done o, pts => ⟨0, 0, pts, o⟩
  | .cut p α next, pts =>
      let y := resp pts.length p (clamp α)
      let r := run F resp (next y) (pts ++ [y])
      { r with cuts := r.cuts + 1 }
  | .eval p i next, pts =>
      let r := run F resp (next (F p (pts.getD i 0))) pts
      { r with evals := r.evals + 1 }

/-- The responder answers every cut query correctly. -/
def ValidResponder {n : ℕ} (F : Fin n → ℝ → ℝ) (resp : ℕ → Fin n → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (p : Fin n) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
    resp k p α ∈ Set.Icc (0 : ℝ) 1 ∧ F p (resp k p α) = α

/-- Sorted endpoints of the elementary intervals. -/
noncomputable def marks (pts : List ℝ) : List ℝ :=
  List.insertionSort (· ≤ ·) (0 :: pts ++ [1])

/-- Value to player `p` of the intervals assigned to it. -/
noncomputable def share {n : ℕ} (F : Fin n → ℝ → ℝ) (out : Outcome n) (p : Fin n) : ℝ :=
  let z := marks out.points
  ∑ j ∈ Finset.range (z.length - 1),
    if out.owner j = p then F p (z.getD (j + 1) 1) - F p (z.getD j 0) else 0

/-- Proportional cake cutting with `O(n)` cuts and `O(n log n)` evaluations. -/
def Goal : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : Protocol n,
    ∀ (F : Fin n → ℝ → ℝ), (∀ p, IsValuation (F p)) →
    ∀ (resp : ℕ → Fin n → ℝ → ℝ), ValidResponder F resp →
      let out := run F resp P []
      out.cuts ≤ C * n ∧ out.evals ≤ C * n * (Nat.log 2 n + 1) ∧
        ∀ p : Fin n, (1 : ℝ) / n ≤ share F out p

end Boundless.Problems.Curated.ProportionalCakeLinearCutsFewEvals
