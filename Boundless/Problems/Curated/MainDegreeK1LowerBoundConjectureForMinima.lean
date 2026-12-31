import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# TC1190: Main Degree-(k+1) Lower Bound Conjecture for Minimal k-Extendable Bipartite Graphs

Primary source:
  Amit Kumar Mallik, Ajit A. Diwan, and Nishad Kothari,
  "Extremal minimal bipartite matching covered graphs",
  Journal of Combinatorics 17 (2026), pp. 559–606;
  arXiv:2404.06445v3 [math.CO] (July 11, 2025), Section 1 and Section 8 (Conjecture 8.9).
  URL: https://arxiv.org/abs/2404.06445

Verbatim open quote (arXiv:2404.06445v3, Section 8, Conjecture 8.9):
  "In a minimal bipartite k-extendable graph, |V_{k+1}| >= (2 / (2k - 1)) * (m - n + 2k)."

2026 update:
  Xiaoling He, "The maximum number of edges in minimal k-extendable bipartite graphs",
  arXiv:2611.29504v1 [math.CO] (November 22, 2026), resolved Conjecture 8.11 of Mallik,
  Diwan, and Kothari (showing |E(G)| <= (2k+1)(|V(G)|-2k)/2 for all |V(G)| >= 6k), while
  the Main Conjecture (Conjecture 8.9) relating |V_{k+1}| to m and n remains open.

Formalization notes:
  - Note from arXiv:2611.29504v1 §2 (and elementary matching extension): every minimal
    k-extendable graph for k >= 1 is necessarily simple (no parallel edges or loops), so
    restricting to finite `SimpleGraph n` is exact.
  - Cleaned self-contained from batch submission `Domain6_TheoryCS.lean`, fixing `Bool`
    predicate syntax in `deleteEdge` and adding Mathlib `Fin` decidability/tactic imports.
  - The inequality `(2k - 1) * |V_{k+1}| >= 2(m - n + 2k)` is expressed division-free and
    underflow-free over `Nat` as `2 * numEdges G + 4 * k <= (2 * k - 1) * numVertsOfDeg G (k + 1) + 2 * n`.
-/

namespace DriveCurated.Batch233.TC1190

/-- A finite simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Walk predicate for `SimpleGraph n`. -/
def IsWalk {n : Nat} (G : SimpleGraph n) : List (Fin n) → Fin n → Fin n → Prop
  | [], _, _ => False
  | [x], u, v => x = u ∧ x = v
  | x :: y :: rest, u, v => x = u ∧ G.adj x y = true ∧ IsWalk G (y :: rest) y v

/-- `G` is connected if every pair of vertices is joined by a walk. -/
def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, ∃ p, IsWalk G p u v

/-- Bipartiteness via a proper 2-coloring. -/
def IsBipartite {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ color : Fin n → Bool, ∀ u v, G.adj u v = true → color u ≠ color v

/-- Number of undirected edges in `G`. -/
def numEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  ((List.finRange n).flatMap fun u =>
    (List.finRange n).filter fun v => decide (u.val < v.val) && G.adj u v).length

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter fun u => G.adj v u).length

/-- Number of vertices of `G` having degree exactly `d` (`|V_d|`). -/
def numVertsOfDeg {n : Nat} (G : SimpleGraph n) (d : Nat) : Nat :=
  ((List.finRange n).filter fun v => decide (deg G v = d)).length

/-- A matching of `G` is a list of pairwise vertex-disjoint edges `(u, v)` with `u.val < v.val`. -/
def IsMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) ∧
  (∀ i j : Fin M.length, i ≠ j →
    M[i].1 ≠ M[j].1 ∧ M[i].1 ≠ M[j].2 ∧ M[i].2 ≠ M[j].1 ∧ M[i].2 ≠ M[j].2)

/-- A perfect matching covers all `n` vertices (`2 * |M| = n`). -/
def IsPerfectMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsMatching G M ∧ 2 * M.length = n

/-- `G` is `k`-extendable: connected, has a matching of size `k`, and every matching of size
    `k` extends to a perfect matching. -/
def IsKExtendable {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  IsConnected G ∧
  (∃ M, IsMatching G M ∧ M.length = k) ∧
  (∀ M, IsMatching G M → M.length = k →
    ∃ P, IsPerfectMatching G P ∧ ∀ e ∈ M, e ∈ P)

/-- Delete edge `{a, b}` from `G`. -/
def deleteEdge {n : Nat} (G : SimpleGraph n) (a b : Fin n) : SimpleGraph n where
  adj := fun u v =>
    if decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) then false else G.adj u v
  symm := fun u v => by
    rw [G.symm u v]
    by_cases hua : u = a <;> by_cases hvb : v = b <;> by_cases hub : u = b <;> by_cases hva : v = a <;>
      simp [hua, hvb, hub, hva]
  loopless := fun u => by
    split
    · rfl
    · exact G.loopless u

/-- Minimal `k`-extendable: `k`-extendable, and deleting any edge destroys `k`-extendability. -/
def IsMinimalKExtendable {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  IsKExtendable G k ∧
  ∀ u v : Fin n, G.adj u v = true → ¬ IsKExtendable (deleteEdge G u v) k

/-- **Open Problem TC1190** (Mallik, Diwan, and Kothari `arXiv:2404.06445v3`, Conjecture 8.9):
    In every minimal `k`-extendable bipartite graph (`k ≥ 1`, `n ≥ 2k + 2`) on `n` vertices
    with `m = numEdges G` edges, `|V_{k+1}| ≥ (2 / (2k - 1)) * (m - n + 2k)`, written
    division-free and underflow-free as `2 * m + 4 * k ≤ (2 * k - 1) * |V_{k+1}| + 2 * n`. -/
def MainDegreeKPlusOneConjecture : Prop :=
  ∀ (n k : Nat) (G : SimpleGraph n),
    k ≥ 1 →
    n ≥ 2 * k + 2 →
    IsBipartite G →
    IsMinimalKExtendable G k →
    2 * numEdges G + 4 * k ≤ (2 * k - 1) * numVertsOfDeg G (k + 1) + 2 * n

/-! ### Sanity Witness (`C₄`) -/

/-- The 4-cycle `C₄` on `Fin 4`. -/
def c4Graph : SimpleGraph 4 where
  adj := fun u v =>
    decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
            (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
            (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) ∨
            (u.val = 3 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 3))
  symm := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  loopless := by
    intro u
    fin_cases u <;> decide

/-- Sanity check: `C₄` is bipartite, has `4` edges, `4` vertices of degree `2`, admits a
    perfect matching `{(0,1), (2,3)}`, and satisfies the conjectured bound tightly
    (`2*4 + 4*1 = 12 ≤ 1*4 + 2*4 = 12`). -/
theorem tc1190_sanity_witness :
    IsBipartite c4Graph ∧
    numEdges c4Graph = 4 ∧
    numVertsOfDeg c4Graph 2 = 4 ∧
    IsPerfectMatching c4Graph [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)] ∧
    2 * numEdges c4Graph + 4 * 1 ≤ (2 * 1 - 1) * numVertsOfDeg c4Graph (1 + 1) + 2 * 4 := by
  refine ⟨⟨fun v => decide (v.val % 2 = 0), ?_⟩, by decide, by decide, ?_, by decide⟩
  · intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [c4Graph]
  · refine ⟨⟨?_, ?_⟩, rfl⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

end DriveCurated.Batch233.TC1190
