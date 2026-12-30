import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# TC1216 — No-Tree Conjecture for Swap Equilibria under Extreme Vertex Destruction

Source: Lasse Kliemann, Elmira Shirazi Sheykhdarabadi, and Anand Srivastav (2017),
"Swap Equilibria under Link and Vertex Destruction",
Games 8(1), 14 (2017), https://doi.org/10.3390/g8010014
(arXiv:1611.05656v1), Abstract & Section 2.2 ("Open Problems", Conjecture (ii);
Section 1 in arXiv preprint).

Verbatim quote (Games 2017, Section 2.2):
  "We conjecture for n = \Omega(1): ...
  (ii) There is no SE graph under extreme vertex destruction that is a tree (this
  extends our non-existence result for trees with one max-sep vertex to trees in general)."
Next sentence:
  "Recall that we prove that unless the graph is two-connected, an SE cannot contain
  cycles for the uniform vertex destroyer."
-/

namespace DriveCurated.Batch239.TC1216

/-- A finite simple undirected graph on `n` vertices. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

private theorem bool_swap_or (a b c d : Bool) :
    ((a && b) || (c && d)) = ((d && c) || (b && a)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem decide_eq_symm {n : Nat} (u v : Fin n) :
    decide (u = v) = decide (v = u) := by
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := fun e => h e.symm
    simp [h, h']

private def pairMatch {n : Nat} (u v x y : Fin n) : Bool :=
  (decide (u = x) && decide (v = y)) || (decide (u = y) && decide (v = x))

private theorem pairMatch_symm {n : Nat} (u v x y : Fin n) :
    pairMatch u v x y = pairMatch v u x y :=
  bool_swap_or _ _ _ _

/-- Edge swap `G + (a, b, c)`: removes `{a, b}` and inserts `{a, c}` (when `a ≠ c`). -/
def SimpleGraph.swap {n : Nat} (G : SimpleGraph n) (a b c : Fin n) : SimpleGraph n where
  adj u v :=
    !(decide (u = v)) &&
      (pairMatch u v a c || (!(pairMatch u v a b) && G.adj u v))
  symm u v := by
    rw [decide_eq_symm u v, pairMatch_symm u v a c, pairMatch_symm u v a b, G.symm u v]
  loopless u := by
    have hu : decide (u = u) = true := decide_eq_true rfl
    rw [hu]
    rfl

/-- Edge removal `G - ab`: removes `{a, b}` without inserting a replacement edge. -/
def SimpleGraph.removeEdge {n : Nat} (G : SimpleGraph n) (a b : Fin n) : SimpleGraph n where
  adj u v := !(pairMatch u v a b) && G.adj u v
  symm u v := by
    rw [pairMatch_symm u v a b, G.symm u v]
  loopless u := by
    simp [G.loopless u]

/-- Boolean `k`-step reachability relation in a graph with adjacency predicate `stepAdj`. -/
def reachSteps {n : Nat} : Nat → (Fin n → Fin n → Bool) → Fin n → Fin n → Bool
  | 0, _, u, v => decide (u = v)
  | k + 1, stepAdj, u, v =>
      reachSteps k stepAdj u v ||
        (List.finRange n).any (fun w => reachSteps k stepAdj u w && stepAdj w v)

/-- Adjacency restricted to `V_n \ {banned}` (destroying `banned` deletes all its incident edges). -/
def adjAvoiding {n : Nat} (G : SimpleGraph n) (banned : Fin n) (x y : Fin n) : Bool :=
  !(decide (x = banned)) && !(decide (y = banned)) && G.adj x y

/-- Whether `dst` remains reachable from `src` in `G` after deleting all edges incident to `banned`. -/
def reachWithout {n : Nat} (G : SimpleGraph n) (banned src dst : Fin n) : Bool :=
  !(decide (src = banned)) && !(decide (dst = banned)) &&
    reachSteps n (adjAvoiding G banned) src dst

/-- `G` is connected iff every ordered pair `(u, v)` is reachable in at most `n` steps. -/
def SimpleGraph.IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, reachSteps n G.adj u v = true

/-- `G` is a tree iff it is connected and every edge is a bridge. -/
def SimpleGraph.IsTree {n : Nat} (G : SimpleGraph n) : Prop :=
  G.IsConnected ∧ ∀ a b : Fin n, G.adj a b = true → ¬ (G.removeEdge a b).IsConnected

/-- Relevance `rel_G(u, v)`: number of other vertices `w ≠ v` from which `v` is cut off
when all edges incident to `u` are removed (`rel_G(v, v) = n - 1`). -/
def rel {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Nat :=
  ((List.finRange n).filter (fun w => !(decide (w = v)) && !(reachWithout G u v w))).length

/-- Separation `sep_G(u)`: number of ordered vertex pairs `(v, w)` disconnected
when all edges incident to `u` are removed. -/
def sep {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  (List.finRange n).foldl (fun acc v => acc + rel G u v) 0

/-- Maximum separation `sep_max(G) = max_{u ∈ V_n} sep_G(u)`. -/
def sepMax {n : Nat} (G : SimpleGraph n) : Nat :=
  (List.finRange n).foldl (fun mx u => max mx (sep G u)) 0

/-- Set `V_max(G)` of max-sep vertices attaining `sep_max(G)`. -/
def maxSepVerts {n : Nat} (G : SimpleGraph n) : List (Fin n) :=
  (List.finRange n).filter (fun u => decide (sep G u = sepMax G))

/-- Number of max-sep vertices `n_max(G) = |V_max(G)|` (at least `1` when `1 ≤ n`). -/
def maxSepCount {n : Nat} (G : SimpleGraph n) : Nat :=
  (maxSepVerts G).length

/-- Numerator `∑_{u ∈ V_max(G)} rel_G(u, v)` of player `v`'s expected destruction cost `C_G(v)`. -/
def costNum {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (maxSepVerts G).foldl (fun acc u => acc + rel G u v) 0

/-- Exact comparison `C_G(a) ≤ C_{G'}(a)` cleared over positive denominators `|V_max|`:
`costNum G a * maxSepCount G' ≤ costNum G' a * maxSepCount G`. -/
def costLe {n : Nat} (G G' : SimpleGraph n) (a : Fin n) : Prop :=
  costNum G a * maxSepCount G' ≤ costNum G' a * maxSepCount G

/-- `G` is a swap equilibrium (SE) under the extreme vertex destroyer iff `G` is connected
and no player `a` can strictly decrease `C(a)` by either a swap `G + (a, b, c)` or a
single-edge removal `G - ab` (disconnected graphs have infinite cost and cannot improve). -/
def IsExtremeVertexSE {n : Nat} (G : SimpleGraph n) : Prop :=
  G.IsConnected ∧
  (∀ a b c : Fin n,
    G.adj a b = true → G.adj a c = false → a ≠ c →
    (G.swap a b c).IsConnected →
    costLe G (G.swap a b c) a) ∧
  (∀ a b : Fin n,
    G.adj a b = true →
    (G.removeEdge a b).IsConnected →
    costLe G (G.removeEdge a b) a)

/--
**Kliemann–Sheykhdarabadi–Srivastav Conjecture (*Games* 2017, Section 2.2 (ii)):**
For sufficiently large `n` (`n = Ω(1)`), no tree on `n` vertices is a swap equilibrium
under extreme vertex destruction.
-/
def ExtremeVertexNoTreeSEConjecture : Prop :=
  ∃ N0 : Nat, 3 ≤ N0 ∧ ∀ n : Nat, N0 ≤ n →
    ∀ G : SimpleGraph n, G.IsTree → ¬ IsExtremeVertexSE G

private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => exfalso; omega

private def path3Graph : SimpleGraph 3 where
  adj u v := pairMatch u v 0 1 || pairMatch u v 1 2
  symm u v := by
    rw [pairMatch_symm u v 0 1, pairMatch_symm u v 1 2]
  loopless u := by
    rcases fin3_eq u with rfl | rfl | rfl <;> decide

/-- Sanity witness for TC1216: the 3-vertex path `P_3` (`0 - 1 - 2`) is a tree swap
equilibrium under extreme vertex destruction (explaining why the conjecture requires `n = Ω(1)`). -/
theorem tc1216_sanity_witness :
    path3Graph.IsTree ∧ IsExtremeVertexSE path3Graph := by
  have hConn : path3Graph.IsConnected := by
    intro u v
    rcases fin3_eq u with rfl | rfl | rfl <;>
      rcases fin3_eq v with rfl | rfl | rfl <;>
      decide
  refine ⟨⟨hConn, ?_⟩, ⟨hConn, ?_, ?_⟩⟩
  · intro a b hab hRemConn
    rcases fin3_eq a with rfl | rfl | rfl <;>
      rcases fin3_eq b with rfl | rfl | rfl
    · revert hab; decide
    · have h02 := hRemConn 0 2
      revert h02; decide
    · revert hab; decide
    · have h02 := hRemConn 0 2
      revert h02; decide
    · revert hab; decide
    · have h02 := hRemConn 0 2
      revert h02; decide
    · revert hab; decide
    · have h02 := hRemConn 0 2
      revert h02; decide
    · revert hab; decide
  · intro a b c hab hac hne _
    simp only [costLe]
    rcases fin3_eq a with rfl | rfl | rfl <;>
      rcases fin3_eq b with rfl | rfl | rfl <;>
      rcases fin3_eq c with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (revert hab; decide)
  · intro a b hab hRemConn
    rcases fin3_eq a with rfl | rfl | rfl <;>
      rcases fin3_eq b with rfl | rfl | rfl
    · exact absurd hab (by decide)
    · exfalso; have h02 := hRemConn 0 2; revert h02; decide
    · exact absurd hab (by decide)
    · exfalso; have h02 := hRemConn 0 2; revert h02; decide
    · exact absurd hab (by decide)
    · exfalso; have h02 := hRemConn 0 2; revert h02; decide
    · exact absurd hab (by decide)
    · exfalso; have h02 := hRemConn 0 2; revert h02; decide
    · exact absurd hab (by decide)

end DriveCurated.Batch239.TC1216
