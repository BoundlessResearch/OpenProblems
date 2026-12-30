/-!
# TC1159: List Equitable Total Coloring Conjecture

Primary source:
  Hemanshu Kaul, Jeffrey A. Mudrock, and Michael J. Pelsmajer,
  "Total Equitable List Coloring",
  Graphs and Combinatorics 34 (2018) / arXiv:1803.07450v1 [math.CO] (20 Mar 2018),
  Abstract and Section 1.2 (Conjecture 9).
  URL: https://arxiv.org/abs/1803.07450

Follow-up context:
  Jeffrey A. Mudrock, Max Marsh, and Tim Wagstrom,
  "On List Equitable Total Colorings of the Generalized Theta Graph",
  Discussiones Mathematicae Graph Theory / arXiv:1908.01657v1 (2 Aug 2019),
  verifying Conjecture 9 for subdivisions of stars and generalized theta graphs, while
  the general conjecture remains open.

Verbatim open quote (arXiv:1803.07450v1, Section 1.2, Conjecture 9):
  "Conjecture 9. For every graph G, T(G) is equitably k-choosable for each
  k ≥ max{χ_l(T(G)), Δ(G) + 2}."

Formalization notes:
  - Self-contained zero-Mathlib formalization adapted faithfully from Batch 225 `Domain6_TheoryCS.lean`.
  - `TotalElem G` and `totalAdj G` canonically represent `V(T(G)) = V(G) ∪ E(G)` and the total graph `T(G)`.
  - `IsEquitablyTotalKChoosable G k` captures equitable `k`-choosability via the division-free ceiling
    condition `k * cnt < (allTotalElems G).length + k`.
  - `TotalEquitableListColoringConjecture` formalizes Conjecture 9 for all finite simple graphs (`n ≥ 1`,
    including disconnected graphs).
  - Sanity theorem `sanity_K1_equitably_2_choosable` verifies `T(K₁)` is equitably `2`-choosable.
-/

namespace DriveCurated.Batch225.TC1159

/-- A finite simple undirected graph on `Fin n`. -/
structure UGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Degree of a vertex in `UGraph n`. -/
def deg {n : Nat} (G : UGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Elements of the total graph `T(G)` of a simple graph `G` on `Fin n`. -/
inductive TotalElem {n : Nat} (G : UGraph n) where
  | vtx (v : Fin n) : TotalElem G
  | edg (u v : Fin n) (hlt : u.val < v.val) (hadj : G.adj u v = true) : TotalElem G
deriving DecidableEq

/-- Adjacency in the total graph `T(G)`. -/
def totalAdj {n : Nat} (G : UGraph n) : TotalElem G → TotalElem G → Bool
  | .vtx u, .vtx v => G.adj u v
  | .vtx x, .edg u v _ _ => decide (x = u ∨ x = v)
  | .edg u v _ _, .vtx x => decide (x = u ∨ x = v)
  | .edg u1 v1 _ _, .edg u2 v2 _ _ =>
    if u1 = u2 ∧ v1 = v2 then false
    else decide (u1 = u2 ∨ u1 = v2 ∨ v1 = u2 ∨ v1 = v2)

/-- Duplicate-free finite list of all elements of `T(G)`. -/
def allTotalElems {n : Nat} (G : UGraph n) : List (TotalElem G) :=
  (List.finRange n).map TotalElem.vtx ++
  (List.finRange n).flatMap (fun u =>
    (List.finRange n).filterMap (fun v =>
      if hlt : u.val < v.val then
        if hadj : G.adj u v = true then some (TotalElem.edg u v hlt hadj)
        else none
      else none))

/-- Maximum degree `Δ(G)` of `G`. -/
def maxDeg {n : Nat} (G : UGraph n) : Nat :=
  (List.finRange n).foldl (fun acc v => max acc (deg G v)) 0

/-- A `k`-list assignment for `T(G)`: each element receives a duplicate-free list of `k` colors. -/
def IsKListAssignment {n : Nat} (G : UGraph n) (k : Nat) (L : TotalElem G → List Nat) : Prop :=
  ∀ e : TotalElem G, (L e).Nodup ∧ (L e).length = k

/-- A proper `L`-coloring of `T(G)`. -/
def IsProperTotalListColoring {n : Nat} (G : UGraph n) (L : TotalElem G → List Nat)
    (col : TotalElem G → Nat) : Prop :=
  (∀ e : TotalElem G, col e ∈ L e) ∧
  (∀ e1 e2 : TotalElem G, totalAdj G e1 e2 = true → col e1 ≠ col e2)

/-- `T(G)` is `k`-choosable (`χ_l(T(G)) ≤ k`). -/
def IsTotalKChoosable {n : Nat} (G : UGraph n) (k : Nat) : Prop :=
  ∀ L : TotalElem G → List Nat, IsKListAssignment G k L →
    ∃ col : TotalElem G → Nat, IsProperTotalListColoring G L col

/-- `T(G)` is equitably `k`-choosable (division-free ceiling bound: `k * cnt < |V(T(G))| + k`). -/
def IsEquitablyTotalKChoosable {n : Nat} (G : UGraph n) (k : Nat) : Prop :=
  k ≥ 1 ∧
  ∀ L : TotalElem G → List Nat, IsKListAssignment G k L →
    ∃ col : TotalElem G → Nat,
      IsProperTotalListColoring G L col ∧
      ∀ c : Nat,
        let cnt := ((allTotalElems G).filter (fun e => decide (col e = c))).length
        k * cnt < (allTotalElems G).length + k

/-- TC1159 Open Conjecture (`arXiv:1803.07450v1`, Conjecture 9): For every simple graph `G` (`n ≥ 1`)
    and `k ≥ max(χ_l(T(G)), Δ(G) + 2)`, `T(G)` is equitably `k`-choosable. -/
def TotalEquitableListColoringConjecture : Prop :=
  ∀ (n : Nat) (G : UGraph n) (k : Nat),
    n ≥ 1 →
    k ≥ maxDeg G + 2 →
    IsTotalKChoosable G k →
    IsEquitablyTotalKChoosable G k

/-- Sanity witness for TC1159: on `K₁` (`1` vertex, `0` edges), `T(K₁)` has `1` element and is
    equitably `2`-choosable. -/
theorem sanity_K1_equitably_2_choosable :
    ∃ G : UGraph 1, maxDeg G = 0 ∧ IsEquitablyTotalKChoosable G 2 := by
  let G : UGraph 1 := {
    adj := fun _ _ => false
    symm := fun _ _ => rfl
    loopless := fun _ => rfl
  }
  refine ⟨G, by decide, by decide, fun L hL => ?_⟩
  let v0 : TotalElem G := TotalElem.vtx ⟨0, by decide⟩
  have hlen : (L v0).length = 2 := (hL v0).2
  cases hlist : L v0 with
  | nil => rw [hlist] at hlen; cases hlen
  | cons c0 rest =>
    refine ⟨fun _ => c0, ⟨?_, ?_⟩, ?_⟩
    · intro e
      cases e with
      | vtx v =>
        have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt))
        subst hv
        rw [hlist]
        exact List.Mem.head _
      | edg _ _ _ hadj => cases hadj
    · intro e1 e2 hadj
      cases e1 with
      | vtx v1 =>
        cases e2 with
        | vtx v2 => simp [totalAdj, G] at hadj
        | edg _ _ _ h => cases h
      | edg _ _ _ h => cases h
    · intro c
      have htot : allTotalElems G = [v0] := by decide
      rw [htot]
      by_cases hc : c0 = c
      · subst hc; simp
      · simp [hc]

end DriveCurated.Batch225.TC1159
