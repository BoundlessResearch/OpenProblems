import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# SE995: Logarithmic-Step Convergence of Alternating-Direction Label-Propagation Graph Connectivity

Primary source:
  Paul Burkhardt,
  "Graph Connectivity in Log Steps Using Label Propagation",
  Parallel Processing Letters 31(4), 2021, 2150021; arXiv:1808.06705v6 (Dec 2021),
  Abstract and Section 4 (Conjecture 1, `cnj:convergence`).
  URL: https://arxiv.org/abs/1808.06705

Verbatim open quote (arXiv:1808.06705v6, Section 4, Conjecture 1):
  "Algorithm 1 converges in $O(\log n)$ steps."
(Abstract: "We leave the proof of convergence as an open problem.")

Formalization notes:
  - Re-formalized faithfully against arXiv:1808.06705v6 Algorithm 1 (§4), fixing the
    fatal bug in Batch 234 `Domain4_SoftwarePL.lean`, where `stepLabelProp` replaced
    directed edge `(v, u)` by `(nextLbl v, nextLbl u)` instead of Algorithm 1's `(u, L_k[v])`
    / `(u, v)`, causing `0 - 1 - 2` to stall permanently with label `1` at vertex `2`.
  - Sanity theorem proves on the 3-vertex path `0 - 1 - 2` that our faithful Algorithm 1
    converges to the minimum label `0` on all three vertices after step `1`.
-/

namespace DriveCurated.Batch234.SE995

/-- Simple undirected graph on `n` vertices (`Fin n`). -/
structure SimpleGraphV (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- Minimum of two vertex indices in `Fin n`. -/
def minFin {n : Nat} (a b : Fin n) : Fin n :=
  if a.val ≤ b.val then a else b

/-- Initial directed edge list `E_1`: both `(v, u)` and `(u, v)` for every undirected edge. -/
def initEdges {n : Nat} (G : SimpleGraphV n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun v =>
    ((List.finRange n).filter (fun u => G.adj v u)).map (fun u => (v, u)))

/-- Initial vertex labels `L_1[v] = min({v} ∪ N(v))`. -/
def initLabels {n : Nat} (G : SimpleGraphV n) (v : Fin n) : Fin n :=
  ((List.finRange n).filter (fun u => G.adj v u)).foldl minFin v

/-- Single step of Burkhardt's Algorithm 1 (`arXiv:1808.06705v6`, §4):
    Starting from `L_{k+1} := L_k`, for every directed edge `(v, u) ∈ E_k`:
    - if `u ≠ L_k[v]` (label propagation), update `L_{k+1}[u] := min(L_{k+1}[u], L_k[v])`
      and emit `(u, L_k[v])` to `E_{k+1}`;
    - else (`u = L_k[v]`, symmetrization), emit `(u, v)` to `E_{k+1}`. -/
def stepAlg1 {n : Nat} (st : (Fin n → Fin n) × List (Fin n × Fin n)) :
    (Fin n → Fin n) × List (Fin n × Fin n) :=
  let L := st.1
  let E := st.2
  E.foldl (fun (acc : (Fin n → Fin n) × List (Fin n × Fin n)) (e : Fin n × Fin n) =>
    let L' := acc.1
    let E' := acc.2
    let v := e.1
    let u := e.2
    let lv := L v
    if u ≠ lv then
      (fun w => if w = u then minFin (L' w) lv else L' w, (u, lv) :: E')
    else
      (L', (u, v) :: E')) (L, [])

/-- State `(L_{k+1}, E_{k+1})` after `k` steps of Algorithm 1. -/
def runAlg1 {n : Nat} (G : SimpleGraphV n) :
    Nat → (Fin n → Fin n) × List (Fin n × Fin n)
  | 0 => (initLabels G, initEdges G)
  | k + 1 => stepAlg1 (runAlg1 G k)

/-- Undirected reachability (`u` and `v` lie in the same connected component of `G`). -/
def Connected {n : Nat} (G : SimpleGraphV n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun u v => G.adj u v = true)

/-- Labels have converged to the exact component-minimum vertex indices by step `k`. -/
def ConvergedAt {n : Nat} (G : SimpleGraphV n) (k : Nat) : Prop :=
  let L := (runAlg1 G k).1
  ∀ v : Fin n, Connected G v (L v) ∧ ∀ u : Fin n, Connected G v u → (L v).val ≤ u.val

/--
**Conjecture 1 of Burkhardt (`arXiv:1808.06705v6`, Section 4, `cnj:convergence`)**:
Algorithm 1 converges in `O(log n)` steps on every simple undirected graph of size `n`.
-/
def LabelPropLogStepsConjecture : Prop :=
  ∃ C N₀ : Nat, 0 < C ∧ 2 ≤ N₀ ∧
    ∀ (n : Nat), N₀ ≤ n → ∀ G : SimpleGraphV n,
      ConvergedAt G (C * Nat.log2 n)

/-- Path graph `0 - 1 - 2` on `3` vertices (where the buggy Batch 234 step stalled at `1`). -/
private def path3 : SimpleGraphV 3 where
  adj u v := decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
                     (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1))
  loopless v := by fin_cases v <;> decide
  symm u v := by fin_cases u <;> fin_cases v <;> decide

theorem se995_sanity_path3_converges_step1 :
    ∀ v : Fin 3, (runAlg1 path3 1).1 v = ⟨0, by decide⟩ := by
  intro v
  fin_cases v <;> decide

end DriveCurated.Batch234.SE995
