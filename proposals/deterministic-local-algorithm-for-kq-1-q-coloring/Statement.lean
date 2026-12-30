import Mathlib.Data.Fin.Basic

/-!
# SE1001: Deterministic LOCAL Algorithm for (kq + 1 : q)-Coloring of High-Girth Graphs

Primary source:
  Nicolas Bousquet, Louis Esperet, and François Pirot,
  "Distributed algorithms for fractional coloring",
  SIROCCO 2021; arXiv:2012.01752v2 [cs.DC] (March 12, 2021), Section 1 (Introduction).
  URL: https://arxiv.org/abs/2012.01752

Verbatim open quote (arXiv:2012.01752v2, Section 1):
  "We conjecture that more generally, graphs of girth \Omega(q) and maximum average degree
   k + O(1/q) (where k >= 2 and q are integers) have a (kq + 1 : q)-coloring that can be
   computed efficiently by a deterministic algorithm in the LOCAL model (the fact that such a
   coloring exists is a simple consequence of [25] but the proof there uses flows and does not
   seem to be efficiently implementable in the LOCAL model)."

Immediately following text (Section 2, `The LOCAL model of computation`):
  "All our results are proved in the LOCAL model, introduced by Linial [L92]."

Formalization notes:
  - Self-contained against Mathlib `v4.36.0` (standard `Graph`, `Simple`, and `LOCAL` model).
  - Fixes three defects in Batch 236 `Domain4_SoftwarePL.lean`:
    1. `SameLocalBall` now requires a genuine ID-preserving rooted graph isomorphism between
       the induced `r`-balls `B_r(v1)` in `g1` and `B_r(v2)` in `g2` (bidirectional bijection
       `iso`/`inv` on `WithinDist` neighborhoods, fixing the missing surjectivity bug that made
       empty graphs locally indistinguishable from 1-edge graphs and rendered the supplied
       proposition provably false for `n > (kq + 1)^q`).
    2. Places the universal `mad` constant `cMad ≥ 1` in the denominator
       `mad(g) <= k + 1 / (cMad * q)` (`MaxAvgDegreeAtMost g (k * q * cMad + 1) (q * cMad)`),
       faithfully expressing `k + Omega(1/q)` (e.g., `cMad = 40` in Theorem 5 for `k = 2`)
       instead of allowing `cMad = 0` (`mad <= k`) in the numerator.
    3. Quantifies the round-complexity parameters `cRound, dRound` inside `∀ k q`, matching
       `O_{k,q}(polylog n)` deterministic LOCAL efficiency (cf. Theorem 5's `O(q log n + q^2)`).
  - Sanity theorem verifies that `C_5` admits a valid `(5 : 2)`-fractional coloring (`k = 2, q = 2`).
-/

namespace DriveCurated.Batch236.SE1001

/-- Undirected graph on `n` vertices via Boolean adjacency predicate. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- Simple undirected graph: no self-loops and symmetric adjacency. -/
def Simple {n : Nat} (g : Graph n) : Prop :=
  (∀ u, g u u = false) ∧ (∀ u v, g u v = g v u)

/-- Existence of a simple cycle of length `len` (`3 ≤ len`) in graph `g`. -/
def HasCycleOfLength {n : Nat} (g : Graph n) (len : Nat) : Prop :=
  ∃ (_ : 3 ≤ len) (cyc : Fin len → Fin n),
    (∀ i j : Fin len, cyc i = cyc j → i = j) ∧
    ∀ i : Fin len, g (cyc i) (cyc ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩) = true

/-- A graph has girth at least `gr` if it has no simple cycle of length strictly less than `gr`. -/
def HasGirthAtLeast {n : Nat} (g : Graph n) (gr : Nat) : Prop :=
  ∀ len, len < gr → ¬ HasCycleOfLength g len

/-- Twice the number of edges induced by a vertex subset `S`. -/
def twiceInducedEdges {n : Nat} (g : Graph n) (S : Fin n → Bool) : Nat :=
  (List.finRange n).foldl
    (fun acc u =>
      if S u then
        acc + (List.finRange n).foldl
          (fun acc2 v => if S v && g u v then acc2 + 1 else acc2) 0
      else acc) 0

/-- Number of vertices in a vertex subset `S`. -/
def subsetSize {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc u => if S u then acc + 1 else acc) 0

/-- Division-free bound `mad(g) <= num / den` (`den ≥ 1`). -/
def MaxAvgDegreeAtMost {n : Nat} (g : Graph n) (num den : Nat) : Prop :=
  ∀ S : Fin n → Bool, subsetSize S ≥ 1 →
    twiceInducedEdges g S * den ≤ num * subsetSize S

/-- Valid `(a : b)`-fractional coloring of `g`: each vertex gets `b` distinct colors in `Fin a`,
    and adjacent vertices get disjoint color lists. -/
def IsFractionalColoring {n : Nat} (g : Graph n) (a b : Nat)
    (col : Fin n → List (Fin a)) : Prop :=
  (∀ v, (col v).length = b ∧ (col v).Nodup) ∧
  (∀ u v, g u v = true → ∀ c ∈ col u, c ∉ col v)

/-- Reachability within at most `r` hops in graph `g`. -/
def WithinDist {n : Nat} (g : Graph n) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | r + 1, u, v => WithinDist g r u v ∨ ∃ w, WithinDist g r u w ∧ g w v = true

/-- Two graphs with unique vertex IDs have isomorphic induced `r`-balls around `v1` and `v2`,
    preserving roots `v1 ↦ v2`, vertex IDs, and all edges inside the balls. -/
def SameLocalBall {n : Nat} (g1 g2 : Graph n) (id1 id2 : Fin n → Nat)
    (r : Nat) (v1 v2 : Fin n) : Prop :=
  ∃ (iso inv : Fin n → Fin n),
    iso v1 = v2 ∧
    (∀ u, WithinDist g1 r v1 u →
      WithinDist g2 r v2 (iso u) ∧ inv (iso u) = u ∧ id2 (iso u) = id1 u) ∧
    (∀ u', WithinDist g2 r v2 u' →
      WithinDist g1 r v1 (inv u') ∧ iso (inv u') = u') ∧
    (∀ u w, WithinDist g1 r v1 u → WithinDist g1 r v1 w → g1 u w = g2 (iso u) (iso w))

/-- A deterministic `r(n)`-round LOCAL algorithm outputting a list of colors in `Fin a`
    for every vertex of any `n`-vertex graph with injective IDs. -/
structure LocalColoringAlg (a : Nat) where
  rounds : Nat → Nat
  output : ∀ (n : Nat), Graph n → (Fin n → Nat) → Fin n → List (Fin a)
  locality : ∀ (n : Nat) (g1 g2 : Graph n) (id1 id2 : Fin n → Nat) (v1 v2 : Fin n),
    (∀ u w, id1 u = id1 w → u = w) →
    (∀ u w, id2 u = id2 w → u = w) →
    SameLocalBall g1 g2 id1 id2 (rounds n) v1 v2 →
    output n g1 id1 v1 = output n g2 id2 v2

/--
Open Problem SE1001 (Bousquet, Esperet, and Pirot, `arXiv:2012.01752v2`, Section 1):
There exist universal constants `cGirth, cMad >= 1` such that for all integers `k >= 2` and
`q >= 1`, there exists a deterministic LOCAL algorithm running in `O_{k,q}((log n)^{dRound})`
rounds that computes a `(k*q + 1 : q)`-coloring on every simple `n`-vertex graph (`n >= 1`)
of girth at least `cGirth * q` and maximum average degree at most `k + 1 / (cMad * q)`.
-/
def DistributedFractionalColoringLOCAL : Prop :=
  ∃ cGirth cMad : Nat, cGirth ≥ 1 ∧ cMad ≥ 1 ∧
    ∀ k q : Nat, k ≥ 2 → q ≥ 1 →
      ∃ (alg : LocalColoringAlg (k * q + 1)) (cRound dRound : Nat),
        (∀ n : Nat, n ≥ 1 → alg.rounds n ≤ cRound * (Nat.log2 (n + 1) + 1) ^ dRound) ∧
        ∀ (n : Nat) (g : Graph n) (ids : Fin n → Nat),
          n ≥ 1 →
          Simple g →
          (∀ u w, ids u = ids w → u = w) →
          HasGirthAtLeast g (cGirth * q) →
          MaxAvgDegreeAtMost g (k * q * cMad + 1) (q * cMad) →
          IsFractionalColoring g (k * q + 1) q (alg.output n g ids)

/-- Sanity witness for SE1001: the 5-cycle `C_5` has a valid `(5 : 2)`-coloring
    (`k = 2, q = 2`, `kq + 1 = 5`). -/
theorem se1001_sanity_witness :
    let c5 : Graph 5 := fun u v =>
      (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val
    let col : Fin 5 → List (Fin 5) := fun v =>
      [⟨(2 * v.val) % 5, Nat.mod_lt _ (by decide)⟩,
       ⟨(2 * v.val + 1) % 5, Nat.mod_lt _ (by decide)⟩]
    IsFractionalColoring c5 5 2 col := by
  constructor
  · exact (by decide : ∀ v : Fin 5,
      ([⟨(2 * v.val) % 5, Nat.mod_lt _ (by decide)⟩,
        ⟨(2 * v.val + 1) % 5, Nat.mod_lt _ (by decide)⟩] : List (Fin 5)).length = 2 ∧
      ([⟨(2 * v.val) % 5, Nat.mod_lt _ (by decide)⟩,
        ⟨(2 * v.val + 1) % 5, Nat.mod_lt _ (by decide)⟩] : List (Fin 5)).Nodup)
  · exact (by decide : ∀ (u v : Fin 5),
      (((u.val + 1) % 5 == v.val) || ((v.val + 1) % 5 == u.val)) = true →
      ∀ (c : Fin 5),
        c ∈ ([⟨(2 * u.val) % 5, Nat.mod_lt _ (by decide)⟩,
              ⟨(2 * u.val + 1) % 5, Nat.mod_lt _ (by decide)⟩] : List (Fin 5)) →
        c ∉ ([⟨(2 * v.val) % 5, Nat.mod_lt _ (by decide)⟩,
              ⟨(2 * v.val + 1) % 5, Nat.mod_lt _ (by decide)⟩] : List (Fin 5)))

end DriveCurated.Batch236.SE1001
