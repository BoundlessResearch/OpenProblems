/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B167db-TC925): the randomized
Aanderaa–Karp–Rosenberg (Yao–Karp) conjecture. Is the bounded-error randomized query complexity of
every nontrivial monotone graph property on `n` vertices `Ω(n²)`?

Source: Xiaoming Sun, "An Ω(n^{7/5}) Randomized Query Lower Bound for Monotone Graph Properties"
(arXiv:2612.06110v1, 3 Dec 2026). The abstract states the conjecture `R(f) = Ω(n²)` for every
nontrivial monotone graph property and proves only the improved lower bound `R(f) = Ω(n^{7/5})`,
superseding Hajnal's `Ω(n^{4/3})`; the full conjecture is left open.

This is the RANDOMIZED (bounded-error) version. It is DISTINCT from the deterministic evasiveness
conjecture `D(f) = C(n,2)` (site entry CS-F-CPLX-0002) and from the Saks–Wigderson read-once-formula
zero-error question (CS-F-CPLX-0322).

What `Goal` states: there is an absolute constant `c > 0` such that for every `n ≥ 2` and every
nontrivial, monotone, permutation-invariant graph property `f` on `n` vertices, every finite-support
randomized edge-query decision tree that computes `f` with success probability at least `2/3` on
every input uses query cost (worst-case depth over the support) at least `c · n²`.

Modelling choices:
* A graph is a symmetric, irreflexive Boolean adjacency function on `Fin n` (`SimpleGraphBool`).
* A graph property is a Boolean function invariant under vertex permutations (`IsGraphProperty`),
  monotone (adding edges preserves `true`), and nontrivial (`false` somewhere, `true` elsewhere).
* A randomized decision tree of cost `q` is a non-empty finite list of weighted deterministic
  edge-query trees, each of depth `≤ q`, with positive total weight, that outputs `f G` with
  probability `≥ 2/3` on every `G` (written `3·okW ≥ 2·totalW` to avoid division). This is the
  standard finite-support randomized decision-tree model; the bound `R_{1/3}(f) = Ω(n²)` is written
  as a lower bound on `q` valid for every such tree.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.RandomizedAKRConjecture

/-- An undirected simple graph on vertex set `Fin n`, as a symmetric irreflexive Boolean
    adjacency function. -/
structure SimpleGraphBool (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- A graph property on `n` vertices is invariant under vertex permutations. -/
def IsGraphProperty {n : Nat} (f : SimpleGraphBool n → Bool) : Prop :=
  ∀ (G₁ G₂ : SimpleGraphBool n) (π : Equiv.Perm (Fin n)),
    (∀ u v, G₂.adj u v = G₁.adj (π u) (π v)) → f G₁ = f G₂

/-- A graph property is monotone if adding edges preserves `true`. -/
def IsMonotoneProp {n : Nat} (f : SimpleGraphBool n → Bool) : Prop :=
  ∀ G₁ G₂ : SimpleGraphBool n,
    (∀ u v, G₁.adj u v = true → G₂.adj u v = true) →
    f G₁ = true → f G₂ = true

/-- A graph property is nontrivial if it is `false` on some graph and `true` on another. -/
def IsNontrivialProp {n : Nat} (f : SimpleGraphBool n → Bool) : Prop :=
  (∃ G₀ : SimpleGraphBool n, f G₀ = false) ∧ (∃ G₁ : SimpleGraphBool n, f G₁ = true)

/-- Deterministic edge-query decision tree on `n`-vertex graphs. -/
inductive GraphDecTree (n : Nat) where
  | leaf (out : Bool)
  | query (u v : Fin n) (ifFalse ifTrue : GraphDecTree n)

/-- Evaluate a decision tree on a graph `G`. -/
def GraphDecTree.eval {n : Nat} (G : SimpleGraphBool n) : GraphDecTree n → Bool
  | .leaf b => b
  | .query u v t0 t1 => if G.adj u v then t1.eval G else t0.eval G

/-- Worst-case query depth of a decision tree. -/
def GraphDecTree.depth {n : Nat} : GraphDecTree n → Nat
  | .leaf _ => 0
  | .query _ _ t0 t1 => 1 + max t0.depth t1.depth

/-- A finite-support randomized decision tree of query cost at most `q`: a non-empty list of
    weighted deterministic trees `(weight, tree)` with positive total weight, each of depth `≤ q`,
    that outputs `f G` with probability at least `2/3` on every input graph `G`. -/
def HasRandQueryCost {n : Nat} (f : SimpleGraphBool n → Bool) (q : Nat) : Prop :=
  ∃ dist : List (Nat × GraphDecTree n),
    dist ≠ [] ∧
    (∀ entry ∈ dist, entry.1 > 0 ∧ entry.2.depth ≤ q) ∧
    let totalW := (dist.map Prod.fst).sum
    ∀ G : SimpleGraphBool n,
      let okW := ((dist.filter (fun entry => entry.2.eval G == f G)).map Prod.fst).sum
      3 * okW ≥ 2 * totalW

/-- **The randomized Aanderaa–Karp–Rosenberg (Yao–Karp) conjecture** (Sun, arXiv:2612.06110v1):
    there exists an absolute constant `c > 0` such that for every `n ≥ 2` and every nontrivial
    monotone graph property `f` on `n` vertices, no bounded-error randomized decision tree computes
    `f` with fewer than `c · n²` queries, i.e. `R_{1/3}(f) = Ω(n²)`. -/
def Goal : Prop :=
  ∃ c : Real, c > 0 ∧
    ∀ (n : Nat), n ≥ 2 →
      ∀ f : SimpleGraphBool n → Bool,
        IsGraphProperty f → IsMonotoneProp f → IsNontrivialProp f →
        ∀ q : Nat, HasRandQueryCost f q → (q : Real) ≥ c * (n : Real) ^ 2

end Boundless.Problems.Curated.RandomizedAKRConjecture
