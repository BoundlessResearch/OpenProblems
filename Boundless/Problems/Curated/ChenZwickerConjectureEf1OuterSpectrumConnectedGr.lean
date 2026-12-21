/-
Boundless Curated (literature): the Chen–Zwicker conjecture on contiguity of the `EF1^outer`
spectrum of connected graphs.

Source (Nicolas Bousquet, Frank Connor, Agnès Totschnig and Sébastien Zeitoun, "Fair Division of
Graphs: Beyond Traceability", arXiv:2608.29902v1, 30 Aug 2026, Conjecture 1, attributed to Jiehua
Chen and William S. Zwicker, "Cutsets and EF1 Fair Division of Graphs", arXiv:2402.05884 / AAMAS 2024): "The EF1^outer spectrum of any connected graph must be composed of an initial yes string,
followed by a (possibly empty) no string, followed by an infinite string of yes."

What `Goal` states: for every finite connected simple graph `G` on `m ≥ 1` vertices, there exist
`1 ≤ a < b` such that for every `k ≥ 1`, every `k`-agent arbitrary (heterogeneous) nonnegative
additive valuation instance (fixing the heterogeneous additive valuation class, distinct from CA/CM)
over `V(G)` admits a connected `EF1^outer` allocation if and only if `k ≤ a ∨ b ≤ k` (where
`b = a + 1` captures an empty "no" string).
-/
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.ChenZwickerEF1OuterSpectrum

/-- A simple undirected graph on `Fin m`. -/
structure SimpleGraphFin (m : Nat) where
  adj : Fin m → Fin m → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- Connectivity of a vertex subset `S` in `G`: every two vertices in `S` are linked by a path
    staying inside `S`. -/
def IsConnectedSubset {m : Nat} (G : SimpleGraphFin m) (S : Fin m → Prop) : Prop :=
  ∀ u v : Fin m, S u → S v →
    Relation.ReflTransGen (fun x y : Fin m => S x ∧ S y ∧ G.adj x y) u v

/-- A complete allocation `alloc : Fin m → Fin k` is connected if every agent's bundle induces
    a connected subgraph (empty bundles are trivially connected). -/
def IsConnectedAlloc {m k : Nat} (G : SimpleGraphFin m) (alloc : Fin m → Fin k) : Prop :=
  ∀ i : Fin k, IsConnectedSubset G (fun v => alloc v = i)

/-- Additive valuation of agent `i`'s bundle `X_owner`. -/
noncomputable def bundleVal {m k : Nat} (v : Fin m → ℝ) (alloc : Fin m → Fin k)
    (owner : Fin k) : ℝ :=
  (List.finRange m).foldl (fun acc g => if alloc g = owner then acc + v g else acc) 0

/-- An allocation is `EF1^outer`: for every pair of agents `i, j`, either `i` does not envy `j`,
    or there is an outer good `g` in `j`'s bundle (whose removal leaves `j`'s bundle connected)
    such that removing `g` eliminates `i`'s envy toward `j`. -/
def IsEF1Outer {m k : Nat} (G : SimpleGraphFin m) (val : Fin k → Fin m → ℝ)
    (alloc : Fin m → Fin k) : Prop :=
  ∀ i j : Fin k,
    bundleVal (val i) alloc i ≥ bundleVal (val i) alloc j ∨
    ∃ g : Fin m,
      alloc g = j ∧
      IsConnectedSubset G (fun v => alloc v = j ∧ v ≠ g) ∧
      bundleVal (val i) alloc i ≥ bundleVal (val i) alloc j - val i g

/-- `k` belongs to the `EF1^outer` spectrum of `G` if every `k`-agent nonnegative additive
    valuation instance on `G` admits a connected `EF1^outer` allocation. -/
def InEF1OuterSpectrum {m : Nat} (G : SimpleGraphFin m) (k : Nat) : Prop :=
  k ≥ 1 ∧
  ∀ (val : Fin k → Fin m → ℝ),
    (∀ i v, 0 ≤ val i v) →
    ∃ alloc : Fin m → Fin k, IsConnectedAlloc G alloc ∧ IsEF1Outer G val alloc

/-- **Chen–Zwicker Conjecture (Chen & Zwicker 2024; Bousquet et al., arXiv:2608.29902, Conjecture 1)**:
    for every finite connected graph `G`, its `EF1^outer` spectrum consists of a nonempty initial
    prefix `1..a`, a possibly empty middle gap `a+1..b-1`, and an infinite suffix `b..∞`. -/
def Goal : Prop :=
  ∀ (m : Nat), m ≥ 1 → ∀ (G : SimpleGraphFin m),
    IsConnectedSubset G (fun _ => True) →
    ∃ a b : Nat, 1 ≤ a ∧ a < b ∧
      ∀ k : Nat, k ≥ 1 → (InEF1OuterSpectrum G k ↔ (k ≤ a ∨ b ≤ k))

end Boundless.Problems.Curated.ChenZwickerEF1OuterSpectrum
