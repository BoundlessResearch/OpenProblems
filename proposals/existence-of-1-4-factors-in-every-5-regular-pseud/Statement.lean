/-!
# TC1331: Existence of `{1, 4}`-Factors in Every 5-Regular Pseudograph

Primary Source:
  Sanjana Kolisetty, Linh Le, Ilya Volkovich, and Mihalis Yannakakis,
  "The Complexity of Finding S-Factors in Regular Graphs",
  39th IARCS Annual Conference on Foundations of Software Technology and
  Theoretical Computer Science (FSTTCS 2019), LIPIcs Vol. 150, Article 21,
  pp. 21:1–21:12, DOI: 10.4230/LIPIcs.FSTTCS.2019.21, Section 1.1 & Section 2.1.
  See also: Anton Bernshteyn, Omid Khormali, Ryan R. Martin, Jonathan Rollin,
  Danny Rorabaugh, Songling Shan, and Andrew J. Uzzell,
  "Regular colorings and factors of regular graphs", arXiv:1603.09384 (2016),
  Conjecture 1.4.

Verbatim open quote (LIPIcs.FSTTCS.2019.21, Section 1.1, p. 21:3):
  "There are specific sets S, for which it is an open problem in graph theory
   whether every (2\ell + 1)-regular graph has an S-factor. A simple concrete
   example is the case of S = {1, 4} for degree-5 graphs (the conjecture in this
   case is that there is always an S-factor)."

Immediate next sentence:
  "The theorem tells us that, even though we may not know the answer to the
   open problem for a particular S, if it does not hold trivially for all graphs
   and there is a counterexample, then the corresponding S-factor problem is
   NP-hard; that is, there is a way to use any counterexample (as a black box)
   to generate an NP-hardness reduction."

Formalization notes (standalone Core Lean 4):
  - Section 2.1 of `LIPIcs.FSTTCS.2019.21` explicitly specifies that graphs are
    general finite graphs (pseudographs), allowing both self-loops and parallel
    edges (`edges : List (Fin numVerts × Fin numVerts)`).
  - By standard graph-factor degree counting, a self-loop `(x, x)` contributes
    `2` to the degree of vertex `x`, while a non-loop edge contributes `1` to each
    endpoint (`edgeDeg x e`).
  - A spanning subgraph (factor) is specified by a Boolean edge-selection mask
    `sel : List Bool` of length `g.edges.length`, and `HasOneFourFactor g` asks
    for a spanning subgraph in which every vertex has degree `1` or `4`.
  - Sanity witnesses cover both a 2-vertex 5-regular looped multigraph
    (`twoVertLooped5Reg`) and the simple complete graph `K_6` (`k6Graph`).
-/

namespace DriveCurated.Batch268.TC1331

-- =========================================================================
-- General Finite Graphs (Pseudographs with Self-Loops and Parallel Edges)
-- =========================================================================

structure Pseudograph : Type where
  numVerts : Nat
  edges    : List (Fin numVerts × Fin numVerts)

/-- Degree contribution of a single edge `(a, b)` at vertex `x`: a non-loop
    incident edge adds `1`, whereas a self-loop `(x, x)` adds `2`. -/
def edgeDeg {n : Nat} (x : Fin n) (e : Fin n × Fin n) : Nat :=
  (if e.1.val == x.val then 1 else 0) + (if e.2.val == x.val then 1 else 0)

def graphDegAux {n : Nat} (x : Fin n) : List (Fin n × Fin n) → Nat
  | [] => 0
  | e :: es => edgeDeg x e + graphDegAux x es

def deg (g : Pseudograph) (x : Fin g.numVerts) : Nat :=
  graphDegAux x g.edges

/-- `g` is `r`-regular if every vertex has degree `r`. -/
def IsRegular (g : Pseudograph) (r : Nat) : Prop :=
  ∀ x : Fin g.numVerts, deg g x = r

def factorDegAux {n : Nat} (x : Fin n) : List (Fin n × Fin n) → List Bool → Nat
  | e :: es, true :: bs => edgeDeg x e + factorDegAux x es bs
  | _ :: es, false :: bs => factorDegAux x es bs
  | _, _ => 0

/-- `g` has a `{1, 4}`-factor if some subset of edges induces a spanning
    subgraph in which every vertex has degree `1` or `4`. -/
def HasOneFourFactor (g : Pseudograph) : Prop :=
  ∃ sel : List Bool,
    sel.length = g.edges.length ∧
    ∀ x : Fin g.numVerts,
      let d := factorDegAux x g.edges sel
      d = 1 ∨ d = 4

/-- Open Problem TC1331 (`LIPIcs.FSTTCS.2019.21`, Sec. 1.1; Bernshteyn et al. Conj. 1.4):
    Every finite 5-regular pseudograph has a `{1, 4}`-factor. -/
def TC1331_FiveRegularPseudographOneFourFactor : Prop :=
  ∀ g : Pseudograph, IsRegular g 5 → HasOneFourFactor g

-- =========================================================================
-- Sanity Witness 1: 2-Vertex 5-Regular Looped Multigraph
-- =========================================================================

@[reducible] private def u0 : Fin 2 := ⟨0, by decide⟩
@[reducible] private def u1 : Fin 2 := ⟨1, by decide⟩

private theorem fin2_cases (u : Fin 2) : u = u0 ∨ u = u1 := by
  rcases u with ⟨uv, hu⟩
  have h : uv = 0 ∨ uv = 1 := by omega
  rcases h with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

@[reducible]
def twoVertLooped5Reg : Pseudograph where
  numVerts := 2
  edges    := [(u0, u0), (u0, u0), (u1, u1), (u1, u1), (u0, u1)]

theorem tc1331_sanity_looped_5reg :
    IsRegular twoVertLooped5Reg 5 ∧ HasOneFourFactor twoVertLooped5Reg := by
  refine ⟨?_, ⟨[false, false, false, false, true], rfl, ?_⟩⟩
  · intro x
    rcases fin2_cases x with rfl | rfl <;> rfl
  · intro x
    rcases fin2_cases x with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

-- =========================================================================
-- Sanity Witness 2: Simple Complete Graph `K_6`
-- =========================================================================

@[reducible] private def w0 : Fin 6 := ⟨0, by decide⟩
@[reducible] private def w1 : Fin 6 := ⟨1, by decide⟩
@[reducible] private def w2 : Fin 6 := ⟨2, by decide⟩
@[reducible] private def w3 : Fin 6 := ⟨3, by decide⟩
@[reducible] private def w4 : Fin 6 := ⟨4, by decide⟩
@[reducible] private def w5 : Fin 6 := ⟨5, by decide⟩

private theorem fin6_cases (u : Fin 6) :
    u = w0 ∨ u = w1 ∨ u = w2 ∨ u = w3 ∨ u = w4 ∨ u = w5 := by
  rcases u with ⟨uv, hu⟩
  have h : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 ∨ uv = 4 ∨ uv = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext rfl)))))

@[reducible]
def k6Graph : Pseudograph where
  numVerts := 6
  edges    := [ (w0, w1), (w0, w2), (w0, w3), (w0, w4), (w0, w5),
                (w1, w2), (w1, w3), (w1, w4), (w1, w5),
                (w2, w3), (w2, w4), (w2, w5),
                (w3, w4), (w3, w5),
                (w4, w5) ]

@[reducible]
def k6MatchingMask : List Bool :=
  [ true,  false, false, false, false,
    false, false, false, false,
    true,  false, false,
    false, false,
    true ]

theorem tc1331_sanity_k6_5reg :
    IsRegular k6Graph 5 ∧ HasOneFourFactor k6Graph := by
  refine ⟨?_, ⟨k6MatchingMask, rfl, ?_⟩⟩
  · intro x
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro x
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

end DriveCurated.Batch268.TC1331
