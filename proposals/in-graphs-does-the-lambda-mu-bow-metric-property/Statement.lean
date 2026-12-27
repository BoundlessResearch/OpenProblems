/-
Boundless Curated (Curated Formal Open Problems (Drive), B172db-DB806): does the
`(λ, μ)`-bow metric property imply Gromov `δ`-hyperbolicity in graphs?

Source: Feodor F. Dragan, Guillaume Ducoffe, Michel Habib, Laurent Viennot, "Bow Metrics and
Hyperbolicity" (arXiv:2411.16548, Nov 2024). The paper states, verbatim: "We conjecture that, in
graphs, (λ,μ)-bow metric indeed implies hyperbolicity and show that our conjecture is true for
several large families of graphs." The converse (hyperbolic ⇒ bow metric) is the known direction.

What `Goal` states: for every pair of parameters `lam μ : ℕ` there is a single bound `twoDelta : ℕ`
such that every finite connected (unweighted, simple) graph `G` whose shortest-path metric satisfies
the `(lam, μ)`-bow metric property is `(twoDelta / 2)`-hyperbolic in the four-point sense.

Modelling choices:
* Graphs are finite, connected, simple and unweighted (`ConnFinGraph`), with shortest-path distance
  given by the predicate `IsGraphDist G u v d` ("`d` is the minimum walk length from `u` to `v`").
  This correctly restricts the question to graphs, as the conjecture does.
* `δ`-hyperbolicity is Gromov's four-point condition, scaled by `2` (`twoDelta = 2δ`) so that the
  statement stays over `ℕ` and avoids halves: the largest of the three distance sums exceeds the
  second-largest by at most `2δ`.
* The `(lam, μ)`-bow metric condition is rendered from the paper's definition (a four-point
  inequality along a shared shortest subpath of length `> lam`). CAVEAT: the bow-metric inequality
  was not checked line by line against the paper's exact definition, but captures the stated shape
  (`d(u,x) + μ ≥ d(u,v) + d(v,w) + d(w,x)` when `v,w` lie on the respective shortest paths and
  `d(v,w) > lam`).
-/
import Mathlib.Data.Fin.Basic

namespace Boundless.Problems.Curated.BowMetricImpliesHyperbolicity

/-- A finite connected unweighted simple graph on `Fin n` (`n ≥ 1`). -/
structure ConnFinGraph (n : Nat) where
  n_pos : n ≥ 1
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false
  connected : ∀ u v : Fin n,
    ∃ (len : Nat) (p : Fin (len + 1) → Fin n),
      p ⟨0, Nat.zero_lt_succ len⟩ = u ∧
      p ⟨len, Nat.lt_succ_self len⟩ = v ∧
      ∀ i : Fin len, adj (p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true

/-- Existence of a walk of length `len` between `u` and `v` in `G`. -/
def HasWalkOfLen {n : Nat} (G : ConnFinGraph n) (u v : Fin n) (len : Nat) : Prop :=
  ∃ p : Fin (len + 1) → Fin n,
    p ⟨0, Nat.zero_lt_succ len⟩ = u ∧
    p ⟨len, Nat.lt_succ_self len⟩ = v ∧
    ∀ i : Fin len, G.adj (p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true

/-- Shortest-path distance predicate `IsGraphDist G u v d`: `d` is the minimum walk length from
`u` to `v`. -/
def IsGraphDist {n : Nat} (G : ConnFinGraph n) (u v : Fin n) (d : Nat) : Prop :=
  HasWalkOfLen G u v d ∧ ∀ d' < d, ¬ HasWalkOfLen G u v d'

/-- `G` satisfies the `(lam, μ)`-bow metric property (Dragan, Ducoffe, Habib & Viennot 2024): for
every four vertices `u, v, w, x` such that `v` lies on a shortest `(u, w)`-path
(`d(u,v) + d(v,w) = d(u,w)`), `w` lies on a shortest `(v, x)`-path (`d(v,w) + d(w,x) = d(v,x)`), and
the shared shortest subpath has length `d(v, w) > lam`, we have
`d(u, x) + μ ≥ d(u, v) + d(v, w) + d(w, x)`. -/
def SatisfiesBowMetric {n : Nat} (G : ConnFinGraph n) (lam mu : Nat) : Prop :=
  ∀ (u v w x : Fin n) (duv dvw dwx duw dvx dux : Nat),
    IsGraphDist G u v duv →
    IsGraphDist G v w dvw →
    IsGraphDist G w x dwx →
    IsGraphDist G u w duw →
    IsGraphDist G v x dvx →
    IsGraphDist G u x dux →
    duv + dvw = duw →
    dvw + dwx = dvx →
    dvw > lam →
    dux + mu ≥ duv + dvw + dwx

/-- Gromov `δ`-hyperbolicity (four-point condition, integer-scaled `2δ` to avoid halves): for every
four vertices `u, v, w, x`, the largest of the three distance sums `d(u,v)+d(w,x)`,
`d(u,w)+d(v,x)`, `d(u,x)+d(v,w)` exceeds the second-largest by at most `2δ`. -/
def IsDeltaHyperbolic {n : Nat} (G : ConnFinGraph n) (twoDelta : Nat) : Prop :=
  ∀ (u v w x : Fin n) (duv dwx duw dvx dux dvw : Nat),
    IsGraphDist G u v duv →
    IsGraphDist G w x dwx →
    IsGraphDist G u w duw →
    IsGraphDist G v x dvx →
    IsGraphDist G u x dux →
    IsGraphDist G v w dvw →
    let s₁ := duv + dwx
    let s₂ := duw + dvx
    let s₃ := dux + dvw
    s₁ ≤ max s₂ s₃ + twoDelta ∧
    s₂ ≤ max s₁ s₃ + twoDelta ∧
    s₃ ≤ max s₁ s₂ + twoDelta

/-- **Open problem (Dragan, Ducoffe, Habib & Viennot, arXiv:2411.16548, Nov 2024).** For every
`lam, μ : ℕ`, is there a constant `twoDelta : ℕ` such that every finite connected graph satisfying
the `(lam, μ)`-bow metric is `(twoDelta / 2)`-hyperbolic? -/
def Goal : Prop :=
  ∀ lam mu : Nat,
    ∃ twoDelta : Nat,
      ∀ (n : Nat) (G : ConnFinGraph n),
        SatisfiesBowMetric G lam mu →
        IsDeltaHyperbolic G twoDelta

end Boundless.Problems.Curated.BowMetricImpliesHyperbolicity
