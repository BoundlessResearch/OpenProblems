/-!
# SE1110 — Non-MC-Finite Hereditary or Monotone Graph Classes

Primary source:
  Eldar Fischer and Johann A. Makowsky,
  "Extensions and Limits of the Specker-Blatter Theorem",
  32nd EACSL Annual Conference on Computer Science Logic (CSL 2024),
  LIPIcs Vol. 288, Article 26, pp. 26:1-26:20 (`10.4230/LIPIcs.CSL.2024.26` /
  `arXiv:2206.12135v2`), Section 6 and Section 10 (Problem 34, p. 26:18).

Verbatim open quote (Section 10, Problem 34, p. 26:18):
  "Are there hereditary or monotone classes of graphs C such that SpC(n) is not MC-finite?"

Immediately following sentence (Section 10, p. 26:18):
  "An analogue question arises when we replace graphs by finite relational τ -structures."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization of Problem 34.
  - Represents labeled simple graphs on `Fin n` via symmetric, loopless adjacency
    predicates `adj : Fin n -> Fin n -> Bool`.
  - Both `IsHereditary` (closed under induced subgraphs) and `IsMonotone` (closed under
    non-induced subgraphs) entail invariance under vertex-relabeling isomorphisms.
  - Counts labeled `n`-vertex graphs in `C` via duplicate-free enumeration of injective
    `n * n` adjacency bit-lists `encodeSimpleGraph G`, matching the labeled counting
    function `Sp_C(n)`.
  - Expresses modular C-finiteness (`IsMCFinite`) with nonnegative modular recurrence
    coefficients over `coeffs : List Nat` modulo each `m > 0`, which is equivalent to
    integer coefficients modulo `m`.
  - Sanity theorem proves non-vacuity on the edgeless graph class (`Sp(n) = 1`).
-/

namespace DriveCurated.Batch273.SE1110

/-- A finite simple labeled graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : forall u v, adj u v = adj v u
  loopless : forall u, adj u u = false

/-- A graph `H` on `Fin m` is an induced subgraph of `G` on `Fin n` via an injection `f`. -/
def IsInducedSubgraph {m n : Nat} (H : SimpleGraph m) (G : SimpleGraph n) : Prop :=
  exists f : Fin m -> Fin n,
    (forall u v, f u = f v -> u = v) /\
    (forall u v, H.adj u v = G.adj (f u) (f v))

/-- A graph `H` on `Fin m` is a (not necessarily induced) subgraph of `G` on `Fin n`. -/
def IsSubgraph {m n : Nat} (H : SimpleGraph m) (G : SimpleGraph n) : Prop :=
  exists f : Fin m -> Fin n,
    (forall u v, f u = f v -> u = v) /\
    (forall u v, H.adj u v = true -> G.adj (f u) (f v) = true)

/-- A class of finite labeled simple graphs. -/
def GraphClass : Type := forall n : Nat, SimpleGraph n -> Prop

/-- A graph class is hereditary if it is closed under induced subgraphs. -/
def IsHereditary (C : GraphClass) : Prop :=
  forall m n (H : SimpleGraph m) (G : SimpleGraph n),
    C n G -> IsInducedSubgraph H G -> C m H

/-- A graph class is monotone if it is closed under subgraphs (vertex and edge deletions). -/
def IsMonotone (C : GraphClass) : Prop :=
  forall m n (H : SimpleGraph m) (G : SimpleGraph n),
    C n G -> IsSubgraph H G -> C m H

/-- A labeled simple graph on `Fin n` is encoded by its `n * n` adjacency bit-list. -/
def encodeSimpleGraph {n : Nat} (G : SimpleGraph n) : List Bool :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => G.adj u v))

/-- The speed (labeled counting function) `Sp_C(n)` equals `s n` if there is a
    duplicate-free list of length `s n` enumerating the adjacency encodings of all
    graphs in `C` on `Fin n`. -/
def HasSpeed (C : GraphClass) (s : Nat -> Nat) : Prop :=
  forall n : Nat,
    exists L : List (List Bool),
      L.Nodup /\
      L.length = s n /\
      (forall bs, bs ∈ L <-> exists G : SimpleGraph n, C n G /\ encodeSimpleGraph G = bs)

/-- Linear combination `sum_{i=0}^{p-1} c_i * s(n + i)` indexed cleanly by recursion. -/
def linCombAux (s : Nat -> Nat) (idx : Nat) : List Nat -> Nat
  | [] => 0
  | c :: cs => c * s idx + linCombAux s (idx + 1) cs

/-- Linear combination of sequence entries with modular recurrence coefficients. -/
def linComb (coeffs : List Nat) (s : Nat -> Nat) (n : Nat) : Nat :=
  linCombAux s n coeffs

/-- Modularly C-finite (MC-finite) integer sequence (Fischer-Makowsky, Section 6). -/
def IsMCFinite (s : Nat -> Nat) : Prop :=
  forall m : Nat, m > 0 ->
    exists (r p : Nat) (coeffs : List Nat),
      p > 0 /\
      coeffs.length = p /\
      forall n : Nat, n >= r ->
        s (n + p) % m = linComb coeffs s n % m

/-- SE1110 Open Problem (CSL 2024, Problem 34):
    Does there exist a hereditary or monotone class of finite simple graphs `C`
    whose labeled counting sequence `s(n) = Sp_C(n)` is not MC-finite? -/
def se1110_open_problem : Prop :=
  exists (C : GraphClass) (s : Nat -> Nat),
    (IsHereditary C \/ IsMonotone C) /\
    HasSpeed C s /\
    Not (IsMCFinite s)

/-- Non-vacuity witness for SE1110: the class of edgeless graphs is both hereditary and
    monotone, and the constant sequence `s(n) = 1` is MC-finite. -/
def edgelessClass : GraphClass :=
  fun n G => forall u v : Fin n, G.adj u v = false

theorem se1110_sanity_witness :
    IsHereditary edgelessClass /\ IsMonotone edgelessClass /\ IsMCFinite (fun _ => 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n H G hG ⟨f, _, hadj⟩ u v
    rw [hadj u v, hG (f u) (f v)]
  · intro m n H G hG ⟨f, _, hadj⟩ u v
    cases h : H.adj u v with
    | false => rfl
    | true =>
      have h1 := hadj u v h
      rw [hG (f u) (f v)] at h1
      nomatch h1
  · intro m _
    refine ⟨0, 1, [1], by decide, rfl, ?_⟩
    intro n _
    simp [linComb, linCombAux]

end DriveCurated.Batch273.SE1110
