/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B175ai-AS1473): the
Flammant finite-graph boundary-avoidance percolation conjecture.

Flammant (A finite-graph conjecture related to θ(p_c)=0 for Bernoulli bond percolation on ℤ^d,
arXiv:2609.03492v2, 2026), Conjecture 2.2, asserts a single universal function
`φ : (0,∞) → ℝ` with `φ(ε) → 1` as `ε → 0`, independent of the finite graph `G`, the origin
`o`, the boundary set `B`, and the parameter `p ∈ (0,1)`, such that whenever every boundary
vertex `b ∈ B` carries an increasing event `E_b` of probability at least `1 - ε` under
i.i.d. Bernoulli(p) bond percolation, then
`φ(ε) · P[o ↔ B] ≤ P[∃ b ∈ B, (o ↔ b) ∧ E_b]`. Flammant proves it for finite planar graphs
under a geometric assumption on the origin and the boundary, with explicit `φ(ε) = 1 - 2√ε`,
and states the general case is open: "While the general conjecture remains open, we prove it
here for finite planar graphs under a geometric assumption on the origin and the boundary, with
the explicit bound 1 - 2√ε."

The conjecture is a *sufficient* finite-graph condition that implies `θ(p_c) = 0` for critical
Bernoulli bond percolation on ℤ^d for every `d ≥ 2`; it overlaps the finite-graph program of
Kozma–Nitzan. VALUE NOTE: the targeted corollary `θ(p_c) = 0` has itself been CLAIMED RESOLVED
in 2026 (the OpenAI mathematics release / Valency hub, DOI 10.83295/4d2x-yzc8; follow-up
writeups arXiv:2610.10502 and arXiv:2610.30063; a Lean4 formalization), and that claim is on the
site as `MATH-AN-PR-0001` (review pending). The implication is one-directional, so a proof of
`θ(p_c) = 0` by other means does NOT prove this strictly stronger finite-graph statement:
Conjecture 2.2 remains open and distinct, but its value is reduced because its main motivation
may already be settled.

`Goal` states Conjecture 2.2 exactly as above.

Modelling choices:
* The graph is a finite loopless multigraph on `Fin n` with `m` indexed edges; a configuration
  is `w : Fin m → Bool` (`w e = true` means edge `e` is open). This is an exact, finite,
  measure-free encoding, so `P[·]` is a genuine finite sum of Bernoulli weights.
* `0 < p` and `p < 1` match the paper's exclusion of `p ∈ {0,1}`.
* `φ(ε) → 1` as `ε → 0⁺` is written `∀ δ > 0, ∃ η > 0, ∀ ε ∈ (0,η), |φ(ε) - 1| < δ`.
* Events are increasing (`IsIncreasingEvent`), matching the increasing events `E_b` of the
  conjecture; `o ↔ B` and the joint event `∃ b, (o ↔ b) ∧ E_b` are the two connection events.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.FlammantFiniteGraphPercolation

/-- A finite undirected loopless multigraph on `Fin n` with `m` indexed edges. -/
structure FiniteMultigraph (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
  loopless : ∀ e : Fin m, src e ≠ dst e

/-- Open-path reachability between `u` and `v` in a bond-percolation configuration
`w : Fin m → Bool` (`w e = true` means edge `e` is open). -/
inductive OpenReachable {n m : ℕ} (G : FiniteMultigraph n m) (w : Fin m → Bool) :
    Fin n → Fin n → Prop
  | refl (v : Fin n) : OpenReachable G w v v
  | step_fwd {u v : Fin n} (e : Fin m) :
      w e = true → G.src e = u → OpenReachable G w (G.dst e) v → OpenReachable G w u v
  | step_bwd {u v : Fin n} (e : Fin m) :
      w e = true → G.dst e = u → OpenReachable G w (G.src e) v → OpenReachable G w u v

/-- Bernoulli(`p`) weight of a configuration `w : Fin m → Bool`. -/
noncomputable def bernoulliWeight {m : ℕ} (p : ℝ) (w : Fin m → Bool) : ℝ :=
  ∏ e : Fin m, if w e then p else (1 - p)

/-- Probability of an event `A` on `{0,1}^E` under i.i.d. Bernoulli(`p`) bond percolation. -/
noncomputable def percProb {m : ℕ} (p : ℝ) (A : (Fin m → Bool) → Prop) : ℝ :=
  letI := Classical.decPred A
  ∑ w : Fin m → Bool, if A w then bernoulliWeight p w else 0

/-- An event `A` is increasing if opening additional edges preserves membership. -/
def IsIncreasingEvent {m : ℕ} (A : (Fin m → Bool) → Prop) : Prop :=
  ∀ w1 w2 : Fin m → Bool, (∀ e : Fin m, w1 e = true → w2 e = true) → A w1 → A w2

/-- The Flammant finite-graph boundary-avoidance percolation conjecture (Conjecture 2.2). -/
def Goal : Prop :=
  ∃ phi : ℝ → ℝ,
    (∀ delta > 0, ∃ eta > 0, ∀ eps : ℝ, 0 < eps → eps < eta → |phi eps - 1| < delta) ∧
    ∀ (n m : ℕ) (G : FiniteMultigraph n m) (o : Fin n) (B : Finset (Fin n)) (p eps : ℝ),
      0 < p → p < 1 → 0 < eps →
      ∀ E : Fin n → (Fin m → Bool) → Prop,
        (∀ b ∈ B, IsIncreasingEvent (E b)) →
        (∀ b ∈ B, 1 - eps ≤ percProb p (E b)) →
        phi eps * percProb p (fun w => ∃ b ∈ B, OpenReachable G w o b) ≤
          percProb p (fun w => ∃ b ∈ B, OpenReachable G w o b ∧ E b w)

end Boundless.Problems.Curated.FlammantFiniteGraphPercolation
