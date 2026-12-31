/-!
# TC1168: Bipartiteness of Optimal Minimally k-Connected Graphs

Primary source:
  Lucas Mol, Ortrud R. Oellermann, and Vibhav Oswal,
  "On the Average (Edge-)Connectivity of Minimally k-(Edge-)Connected Graphs",
  arXiv:2106.04083v2 [math.CO] (22 Jul 2021) / Bulletin of the ICA 94 (2022), 95–110,
  Abstract and Section 1 (Conjecture 1.2).
  URL: https://arxiv.org/abs/2106.04083

Verbatim open quote (arXiv:2106.04083v2, Abstract):
  "Based on a recent structure result for minimally 2-connected graphs we conjecture that, for
  every integer k >= 3, if G is an optimal minimally k-connected graph of order n >= 2k+1, then G
  is bipartite, with the set of vertices of degree k and the set of vertices of degree exceeding
  k as its partite sets."

Formalization notes:
  - Fixes two critical flaws in Batch 227 `Domain6_TheoryCS.lean`'s `LocalConnAtLeast`:
      1. Missing `Function.Injective paths` allowed repeating the direct edge `[u, v]` arbitrarily
         many times when `G.adj u v = true`, making `TotalLocalConnAtLeast` unbounded.
      2. Missing `(paths i).Nodup` allowed non-simple walks `[u, v, u, v, ...]` with no internal
         vertices outside `{u, v}`, also making `LocalConnAtLeast` hold for arbitrary `r`.
  - Requiring `IsSimplePath G u v (paths i)` (which enforces `Nodup`, `head? = some u`,
    `getLast? = some v`, length `≥ 2`, and valid edges), `Function.Injective paths`, and
    pairwise disjointness of internal vertices (`w ≠ u ∧ w ≠ v`) guarantees exact internally
    vertex-disjoint (and edge-disjoint) simple `u`-`v` paths, matching `κ_G(u, v) ≥ r`.
  - Sanity theorems prove `κ_{K₂}(0, 1) = 1` (specifically `LocalConnAtLeast K2 0 1 1` and
    `¬ LocalConnAtLeast K2 0 1 2`, directly verifying the fix) and `IsBipartiteByDegreeK K34 3`.
-/

namespace DriveCurated.Batch227.TC1168

/-- Simple undirected graph on `n` vertices. -/
structure UndirGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  sym : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Degree of vertex `v` in `G`. -/
def UndirGraph.deg {n : Nat} (G : UndirGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter fun u => G.adj v u).length

/-- A simple `u`-`v` path in `G`: a duplicate-free list of vertices of length `≥ 2` starting at
    `u`, ending at `v`, with consecutive vertices adjacent in `G`. -/
def IsSimplePath {n : Nat} (G : UndirGraph n) (u v : Fin n) (p : List (Fin n)) : Prop :=
  p.head? = some u ∧
  p.getLast? = some v ∧
  p.length ≥ 2 ∧
  p.Nodup ∧
  ∀ idx : Nat, (h : idx + 1 < p.length) → G.adj (p[idx]'(by omega)) (p[idx + 1]'h) = true

/-- Local vertex connectivity `κ_G(u, v) ≥ r`: there exist `r` distinct, pairwise internally
    vertex-disjoint simple `u`-`v` paths in `G`. Injectivity ensures at most one path is the
    direct edge `[u, v]`; `Nodup` excludes oscillating walks `[u, v, u, v, ...]`. -/
def LocalConnAtLeast {n : Nat} (G : UndirGraph n) (u v : Fin n) (r : Nat) : Prop :=
  ∃ paths : Fin r → List (Fin n),
    (∀ i : Fin r, IsSimplePath G u v (paths i)) ∧
    (∀ i j : Fin r, paths i = paths j → i = j) ∧
    (∀ i j : Fin r, i ≠ j →
      ∀ w : Fin n, w ≠ u → w ≠ v → w ∈ paths i → w ∉ paths j)

/-- Global vertex connectivity `κ(G) ≥ k` (by Whitney's theorem, `n ≥ k + 1` and
    `κ_G(u, v) ≥ k` for all distinct `u, v`). -/
def IsKConnected {n : Nat} (G : UndirGraph n) (k : Nat) : Prop :=
  n ≥ k + 1 ∧ ∀ u v : Fin n, u ≠ v → LocalConnAtLeast G u v k

/-- Delete undirected edge `{a, b}` from `G`. -/
def UndirGraph.deleteEdge {n : Nat} (G : UndirGraph n) (a b : Fin n) : UndirGraph n where
  adj := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then false else G.adj u v
  sym := by
    intro u v
    by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · have h' : (v = a ∧ u = b) ∨ (v = b ∧ u = a) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp [h, h']
    · have h' : ¬ ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by
        intro hc
        apply h
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp [h, h', G.sym u v]
  loopless := by
    intro u
    by_cases h : (u = a ∧ u = b) ∨ (u = b ∧ u = a)
    · simp [h]
    · simp [h, G.loopless u]

/-- `G` is minimally `k`-connected: `κ(G) = k` and `κ(G - e) < k` for every edge `e` of `G`. -/
def IsMinimallyKConnected {n : Nat} (G : UndirGraph n) (k : Nat) : Prop :=
  IsKConnected G k ∧ ¬ IsKConnected G (k + 1) ∧
  ∀ a b : Fin n, G.adj a b = true → ¬ IsKConnected (G.deleteEdge a b) k

/-- Total ordered-pair local connectivity `2 K(G) = n(n - 1) κ̄(G) ≥ tot`. -/
def TotalLocalConnAtLeast {n : Nat} (G : UndirGraph n) (tot : Nat) : Prop :=
  ∃ f : Fin n → Fin n → Nat,
    (∀ u v : Fin n, u ≠ v → LocalConnAtLeast G u v (f u v)) ∧
    ((List.finRange n).foldl (fun acc u =>
      acc + (List.finRange n).foldl (fun acc2 v =>
        if u = v then acc2 else acc2 + f u v) 0) 0) ≥ tot

/-- `G` is an optimal minimally `k`-connected graph of order `n`: minimally `k`-connected and
    achieving maximum average connectivity `κ̄(G)` among all minimally `k`-connected graphs of
    order `n`. -/
def IsOptimalMinimallyKConnected {n : Nat} (G : UndirGraph n) (k : Nat) : Prop :=
  IsMinimallyKConnected G k ∧
  ∀ (H : UndirGraph n) (tot : Nat),
    IsMinimallyKConnected H k →
    TotalLocalConnAtLeast H tot →
    TotalLocalConnAtLeast G tot

/-- `G` is degree-partitioned for parameter `k`: every vertex has degree `≥ k`, and every edge
    joins a vertex of degree `k` to a vertex of degree `> k`. -/
def IsBipartiteByDegreeK {n : Nat} (G : UndirGraph n) (k : Nat) : Prop :=
  (∀ v : Fin n, G.deg v ≥ k) ∧
  ∀ u v : Fin n, G.adj u v = true →
    (G.deg u = k ∧ G.deg v > k) ∨ (G.deg u > k ∧ G.deg v = k)

/-- TC1168 Open Problem (Mol, Oellermann & Oswal 2021, Abstract & Conjecture 1.2):
    For every `k ≥ 3` and `n ≥ 2k + 1`, is every optimal minimally `k`-connected graph of order `n`
    bipartite with partite sets `{v : deg(v) = k}` and `{v : deg(v) > k}`? -/
def OptimalMinimallyKConnectedBipartite : Prop :=
  ∀ (k n : Nat), k ≥ 3 → n ≥ 2 * k + 1 →
    ∀ (G : UndirGraph n),
      IsOptimalMinimallyKConnected G k →
      IsBipartiteByDegreeK G k

/-- Sanity check 1: on the single-edge graph `K₂`, `κ_{K₂}(0, 1) = 1` (in particular
    `LocalConnAtLeast K2 0 1 1` holds and `LocalConnAtLeast K2 0 1 2` is false, verifying the
    fix of Batch 227's duplicate-direct-edge and non-simple-walk bugs). -/
theorem sanity_K2_local_conn_eq_one :
    let K2 : UndirGraph 2 := {
      adj := fun u v => u != v
      sym := by intro u v; revert u v; decide
      loopless := by intro u; revert u; decide
    }
    LocalConnAtLeast K2 ⟨0, by decide⟩ ⟨1, by decide⟩ 1 ∧
    ¬ LocalConnAtLeast K2 ⟨0, by decide⟩ ⟨1, by decide⟩ 2 := by
  intro K2
  have huniq : ∀ p : List (Fin 2),
      IsSimplePath K2 ⟨0, by decide⟩ ⟨1, by decide⟩ p →
      p = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
    intro p ⟨hhead, hlast, hlen, hnodup, _⟩
    match p with
    | [] => simp at hlen
    | [a] => simp at hlen
    | [a, b] =>
        simp at hhead hlast
        subst hhead; subst hlast; rfl
    | a :: b :: c :: rest =>
        have hnod1 := List.nodup_cons.mp hnodup
        have hnod2 := List.nodup_cons.mp hnod1.2
        have hab : a ≠ b := fun h => hnod1.1 (h ▸ List.Mem.head _)
        have hac : a ≠ c := fun h => hnod1.1 (List.Mem.tail _ (h ▸ List.Mem.head _))
        have hbc : b ≠ c := fun h => hnod2.1 (h ▸ List.Mem.head _)
        exfalso
        have : a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val :=
          ⟨fun h => hab (Fin.ext h), fun h => hac (Fin.ext h), fun h => hbc (Fin.ext h)⟩
        omega
  constructor
  · refine ⟨fun _ => [⟨0, by decide⟩, ⟨1, by decide⟩], ?_, ?_, ?_⟩
    · intro _
      dsimp only
      refine ⟨rfl, rfl, by decide, by decide, ?_⟩
      intro idx hidx
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0
      rfl
    · intro i j _
      exact Fin.ext (by omega)
    · intro i j hij
      exact absurd (Fin.ext (by omega)) hij
  · rintro ⟨paths, hsp, hinj, _⟩
    have h0 := huniq (paths ⟨0, by decide⟩) (hsp ⟨0, by decide⟩)
    have h1 := huniq (paths ⟨1, by decide⟩) (hsp ⟨1, by decide⟩)
    have heq : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := hinj _ _ (h0.trans h1.symm)
    exact absurd heq (by decide)

/-- Sanity check 2: the complete bipartite graph `K_{3, 4}` (order `7 = 2 * 3 + 1`) is
    degree-partitioned with partite sets `{v : deg(v) = 3}` and `{v : deg(v) > 3}`. -/
theorem sanity_K34_bipartite_by_deg3 :
    let K34 : UndirGraph 7 := {
      adj := fun u v =>
        (decide (u.val < 3) && decide (v.val ≥ 3)) ||
        (decide (u.val ≥ 3) && decide (v.val < 3))
      sym := by
        intro u v
        rw [Bool.or_comm]
        simp [Bool.and_comm]
      loopless := by
        intro u
        by_cases h : u.val < 3
        · have h2 : ¬ (u.val ≥ 3) := by omega
          simp [h, h2]
        · have h2 : u.val ≥ 3 := by omega
          simp [h, h2]
    }
    IsBipartiteByDegreeK K34 3 := by
  intro K34
  have hdeg : ∀ v : Fin 7, K34.deg v = if v.val < 3 then 4 else 3 := by
    intro ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | _ + 7 => omega
  refine ⟨?_, ?_⟩
  · intro v
    rw [hdeg v]
    split <;> omega
  · intro u v hadj
    rw [hdeg u, hdeg v]
    by_cases hu : u.val < 3
    · have hu2 : ¬ (u.val ≥ 3) := by omega
      simp [K34, hu, hu2] at hadj
      have hv : ¬ (v.val < 3) := by omega
      right
      simp [hu, hv]
    · have hu2 : u.val ≥ 3 := by omega
      simp [K34, hu, hu2] at hadj
      left
      simp [hu, hadj]

end DriveCurated.Batch227.TC1168
