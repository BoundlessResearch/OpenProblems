/-!
# TC1330: `O(n log^2 n)`-Size Biclique Covers for Capped Graphs

Primary Source:
  Jean Cardinal and Yelena Yuditsky,
  "Compact Representation of Semilinear and Terrain-Like Graphs",
  33rd Annual European Symposium on Algorithms (ESA 2025),
  LIPIcs Vol. 351, Article 67, pp. 67:1–67:17,
  DOI: 10.4230/LIPIcs.ESA.2025.67;
  Full version: arXiv:2507.00252v1 [cs.CG] (Jun 30, 2025), Section 8 (Open questions).
  URL: https://arxiv.org/abs/2507.00252

Open question summary (Section 8, Open questions):
  "The question of improving the upper bound also remains for capped graphs;
   do capped graphs [have] $O(n\log^2 n)$-size biclique covers?" (Section 8 asks
   whether every n-vertex capped graph possesses an O(n log^2 n)-size cover.)

Immediate next sentence:
  "For both capped and non-jumping graphs we showed an upper bound of
   $O(n \log^3 n)$ on the size of their biclique cover."

Formalization notes (standalone Core Lean 4):
  - An ordered graph `g` on `n` vertices is represented via its Boolean adjacency
    predicate `adj : Fin n -> Fin n -> Bool` with irreflexivity and symmetry
    (`IsSimpleGraph g`) and standard order `0 < 1 < ... < n - 1`.
  - `IsCappedGraph g` requires that for all ordered vertices `i < j < k < l`,
    if `(i, k)` and `(j, l)` are edges then `(i, l)` is also an edge.
  - Each biclique `B = (left, right)` in a cover has duplicate-free vertex lists
    (`nodupFin B.left = true`, `nodupFin B.right = true`, disjointness follows
    from irreflexivity when all cross-pairs are edges), and `bicliqueCoverSize cov`
    sums `B.left.length + B.right.length` across all bicliques `B` in `cov`.
  - Structural `log2Floor n` computes `floor(log_2 n)` so `log2Floor 2 = 1` and
    `log2Floor 4 = 2` reduce cleanly in the kernel.
  - `tc1330_sanity_k4_capped_cover` verifies `IsCappedGraph`, `IsBicliqueCover`,
    and the explicit `O(n log^2 n)` size bound (`8 <= 1 * 4 * 2 * 2 = 16`) on `K_4`.
-/

namespace DriveCurated.Batch268.TC1330

-- =========================================================================
-- Core Helpers and Structural Binary Logarithm
-- =========================================================================

def log2FloorAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n + 1 =>
    if n + 1 < 2 then 0 else 1 + log2FloorAux fuel ((n + 1) / 2)

/-- Structural `floor(log_2 n)` for natural numbers (`log2Floor 2 = 1`, `log2Floor 4 = 2`). -/
def log2Floor (n : Nat) : Nat :=
  log2FloorAux n n

@[reducible]
def memFin {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | y :: ys => if x.val == y.val then true else memFin x ys

@[reducible]
def nodupFin {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => (!memFin x xs) && nodupFin xs

-- =========================================================================
-- Ordered Simple Graphs, Capped Graphs, and Biclique Covers
-- =========================================================================

structure SimpleGraph (n : Nat) : Type where
  adj : Fin n → Fin n → Bool

def IsSimpleGraph {n : Nat} (g : SimpleGraph n) : Prop :=
  (∀ u : Fin n, g.adj u u = false) ∧
  (∀ u v : Fin n, g.adj u v = g.adj v u)

/-- A simple ordered graph is capped if for every `i < j < k < l`,
    edges `(i, k)` and `(j, l)` force the capping edge `(i, l)`. -/
def IsCappedGraph {n : Nat} (g : SimpleGraph n) : Prop :=
  IsSimpleGraph g ∧
  ∀ i j k l : Fin n,
    i.val < j.val → j.val < k.val → k.val < l.val →
    g.adj i k = true → g.adj j l = true → g.adj i l = true

structure Biclique (n : Nat) : Type where
  left  : List (Fin n)
  right : List (Fin n)

@[reducible]
def InCover {n : Nat} (B : Biclique n) : List (Biclique n) → Prop
  | [] => False
  | B' :: rest => B = B' ∨ InCover B rest

/-- A list `cov` of bicliques covers every edge of `g`, where each biclique
    consists of duplicate-free vertex subsets `B.left`, `B.right` forming a
    complete bipartite subgraph of `g`. -/
def IsBicliqueCover {n : Nat} (g : SimpleGraph n) (cov : List (Biclique n)) : Prop :=
  (∀ B : Biclique n, InCover B cov →
    nodupFin B.left = true ∧
    nodupFin B.right = true ∧
    ∀ u v : Fin n, memFin u B.left = true → memFin v B.right = true → g.adj u v = true) ∧
  (∀ u v : Fin n, g.adj u v = true →
    ∃ B : Biclique n, InCover B cov ∧
      ((memFin u B.left = true ∧ memFin v B.right = true) ∨
       (memFin v B.left = true ∧ memFin u B.right = true)))

/-- Size of a biclique cover: sum of vertex counts across all bicliques. -/
def bicliqueCoverSize {n : Nat} : List (Biclique n) → Nat
  | [] => 0
  | B :: rest => B.left.length + B.right.length + bicliqueCoverSize rest

/-- Open Problem TC1330 (`LIPIcs.ESA.2025.67` / `arXiv:2507.00252`, Section 8):
    Does every `n`-vertex capped graph (`n >= 2`) have a biclique cover of size
    at most `c * n * (floor(log_2 n))^2` for some universal constant `c >= 1`? -/
def TC1330_CappedGraphBicliqueCover : Prop :=
  ∃ c : Nat, 1 ≤ c ∧
    ∀ (n : Nat) (g : SimpleGraph n), 2 ≤ n → IsCappedGraph g →
      ∃ cov : List (Biclique n),
        IsBicliqueCover g cov ∧
        bicliqueCoverSize cov ≤ c * n * log2Floor n * log2Floor n

-- =========================================================================
-- Sanity Witness: 4-Vertex Complete Graph `K_4`
-- =========================================================================

@[reducible] private def f0 : Fin 4 := ⟨0, by decide⟩
@[reducible] private def f1 : Fin 4 := ⟨1, by decide⟩
@[reducible] private def f2 : Fin 4 := ⟨2, by decide⟩
@[reducible] private def f3 : Fin 4 := ⟨3, by decide⟩

private theorem fin4_cases (u : Fin 4) : u = f0 ∨ u = f1 ∨ u = f2 ∨ u = f3 := by
  rcases u with ⟨uv, hu⟩
  have h : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext rfl)))

@[reducible]
def k4Graph : SimpleGraph 4 where
  adj u v := u.val != v.val

@[reducible]
def k4Biclique1 : Biclique 4 where
  left  := [f0, f1]
  right := [f2, f3]

@[reducible]
def k4Biclique2 : Biclique 4 where
  left  := [f0]
  right := [f1]

@[reducible]
def k4Biclique3 : Biclique 4 where
  left  := [f2]
  right := [f3]

@[reducible]
def k4Cover : List (Biclique 4) :=
  [k4Biclique1, k4Biclique2, k4Biclique3]

theorem tc1330_sanity_k4_capped_cover :
    IsCappedGraph k4Graph ∧
    IsBicliqueCover k4Graph k4Cover ∧
    bicliqueCoverSize k4Cover ≤ 1 * 4 * log2Floor 4 * log2Floor 4 := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro u
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rfl
  · intro u v
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl <;> rfl
  · intro i j k l hij hjk hkl _ _
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd (Nat.lt_trans hij (Nat.lt_trans hjk hkl)) (by decide)
  · intro B hB
    dsimp [k4Cover, InCover] at hB
    rcases hB with rfl | hB
    · refine ⟨rfl, rfl, ?_⟩
      intro u v hu hv
      rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
        first | rfl | exact False.elim (Bool.noConfusion hu) | exact False.elim (Bool.noConfusion hv)
    · rcases hB with rfl | hB
      · refine ⟨rfl, rfl, ?_⟩
        intro u v hu hv
        rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
          first | rfl | exact False.elim (Bool.noConfusion hu) | exact False.elim (Bool.noConfusion hv)
      · rcases hB with rfl | hB
        · refine ⟨rfl, rfl, ?_⟩
          intro u v hu hv
          rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
            rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
            first | rfl | exact False.elim (Bool.noConfusion hu) | exact False.elim (Bool.noConfusion hv)
        · exact False.elim hB
  · intro u v huv
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl
    · exact False.elim (Bool.noConfusion huv)
    · exact ⟨k4Biclique2, Or.inr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique1, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique1, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique2, Or.inr (Or.inl rfl), Or.inr ⟨rfl, rfl⟩⟩
    · exact False.elim (Bool.noConfusion huv)
    · exact ⟨k4Biclique1, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique1, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique1, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique1, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact False.elim (Bool.noConfusion huv)
    · exact ⟨k4Biclique3, Or.inr (Or.inr (Or.inl rfl)), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique1, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique1, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨k4Biclique3, Or.inr (Or.inr (Or.inl rfl)), Or.inr ⟨rfl, rfl⟩⟩
    · exact False.elim (Bool.noConfusion huv)
  · decide

end DriveCurated.Batch268.TC1330
