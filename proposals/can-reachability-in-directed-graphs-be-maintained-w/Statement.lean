/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136db-DB700): can directed
reachability be maintained with quantifier-free update formulas (`DynProp`) under single-edge
deletions?

Question: Schwentick, Vortmeier and Zeume (Sketches of Dynamic Complexity, SIGMOD Record 49(2),
2020, Future work) ask, as Open question 3: "Can reachability be maintained with quantifier-free
update formulas under single-edge deletions?" The same paper proves that Reach cannot be maintained
with quantifier-free update rules and binary auxiliary relations (Thm 3.5), and states: "It is open
whether Reach can be maintained with quantifier-free update rules under single edge modifications."
So even the insertions-and-deletions case is open for quantifier-free rules; only binary auxiliary
relations are ruled out. (Under insertions only, storing the transitive closure works.)

What `Goal` states: there is a dynamic program with finitely many auxiliary relations of fixed
arities, one quantifier-free update formula per auxiliary relation, and an initialisation of the
auxiliary relations for every initial graph, such that for every directed graph on `n ≥ 1` vertices
and every finite sequence of single-edge deletions, the designated binary auxiliary relation equals
reachability (reflexive-transitive closure) in the current graph.

Formalisation choices:
* Initialisation: the source's question does not fix an initialisation regime; `Goal` allows the
  auxiliary relations to be initialised by an arbitrary function of the initial graph, the most
  permissive convention (so a negative answer is the strongest lower bound).
* Update formulas are quantifier-free over equality, the current edge relation and the auxiliary
  relations, with the deleted edge `(u, v)` available as two extra parameters; all auxiliary
  relations are updated simultaneously from the state before the deletion. Deleting a non-edge
  leaves the graph unchanged (the program can test `E(u, v)`).
* The query relation is auxiliary relation `0`, of arity `2`.
-/
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.DynPropReachabilityUnderDeletions

/-- Directed graph on `n` vertices represented by its Boolean adjacency relation. -/
abbrev DirectedGraph (n : Nat) := Fin n → Fin n → Bool

/-- Reflexive-transitive directed reachability in a directed graph `E` on `Fin n`. -/
inductive DirectedReachable {n : Nat} (E : DirectedGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : DirectedReachable E u u
  | step {u v w : Fin n} : E u v = true → DirectedReachable E v w → DirectedReachable E u w

/-- Delete a single directed edge `(u, v)` from a directed graph `E`. -/
def deleteEdge {n : Nat} (E : DirectedGraph n) (u v : Fin n) : DirectedGraph n :=
  fun x y => if x = u ∧ y = v then false else E x y

/-- An auxiliary database state over `Fin n` for a finite list of auxiliary relation arities. -/
abbrev AuxState (auxArities : List Nat) (n : Nat) :=
  (i : Fin auxArities.length) → (Fin (auxArities.get i) → Fin n) → Bool

/-- Quantifier-free first-order update formula over the input directed edge relation `E`,
    equality, and a finite list of auxiliary relations with arities `auxArities`,
    having `numVars` free variables. -/
inductive QFFormula (auxArities : List Nat) (numVars : Nat) where
  | top : QFFormula auxArities numVars
  | bot : QFFormula auxArities numVars
  | eq (a b : Fin numVars) : QFFormula auxArities numVars
  | edge (a b : Fin numVars) : QFFormula auxArities numVars
  | aux (rel : Fin auxArities.length) (args : Fin (auxArities.get rel) → Fin numVars) :
      QFFormula auxArities numVars
  | neg (φ : QFFormula auxArities numVars) : QFFormula auxArities numVars
  | conj (φ ψ : QFFormula auxArities numVars) : QFFormula auxArities numVars
  | disj (φ ψ : QFFormula auxArities numVars) : QFFormula auxArities numVars

/-- Evaluate a quantifier-free update formula on graph `E`, auxiliary state `aux`,
    and variable assignment `env : Fin numVars → Fin n`. -/
def evalQFFormula {auxArities : List Nat} {numVars n : Nat}
    (E : DirectedGraph n) (aux : AuxState auxArities n) (env : Fin numVars → Fin n) :
    QFFormula auxArities numVars → Bool
  | .top => true
  | .bot => false
  | .eq a b => decide (env a = env b)
  | .edge a b => E (env a) (env b)
  | .aux rel args => aux rel (fun j => env (args j))
  | .neg φ => !(evalQFFormula E aux env φ)
  | .conj φ ψ => evalQFFormula E aux env φ && evalQFFormula E aux env ψ
  | .disj φ ψ => evalQFFormula E aux env φ || evalQFFormula E aux env ψ

/-- Extend a `k`-tuple assignment `tup : Fin k → Fin n` with the two deleted-edge endpoints
    `u, v : Fin n` at positions `k` and `k + 1`. -/
def extendWithDeletedEdge {k n : Nat} (tup : Fin k → Fin n) (u v : Fin n) :
    Fin (k + 2) → Fin n :=
  fun idx =>
    if h1 : idx.val < k then
      tup ⟨idx.val, h1⟩
    else if idx.val = k then
      u
    else
      v

/-- A quantifier-free dynamic program (`DynProp`) for maintaining a binary query under
    single-edge deletions. Auxiliary relation `0` is the designated binary query relation
    (`auxArities[0]? = some 2`). -/
structure DynPropDelProgram where
  auxArities : List Nat
  hQueryArity : auxArities[0]? = some 2
  delRule : (i : Fin auxArities.length) → QFFormula auxArities (auxArities.get i + 2)

/-- Simultaneous quantifier-free update of all auxiliary relations after deleting edge `(u, v)`. -/
def applyDelStep (prog : DynPropDelProgram) {n : Nat}
    (state : DirectedGraph n × AuxState prog.auxArities n) (e : Fin n × Fin n) :
    DirectedGraph n × AuxState prog.auxArities n :=
  let (E, aux) := state
  let (u, v) := e
  let E' := deleteEdge E u v
  let aux' : AuxState prog.auxArities n := fun i tup =>
    evalQFFormula E aux (extendWithDeletedEdge tup u v) (prog.delRule i)
  (E', aux')

/-- Execute a finite sequence of single-edge deletions from an initial graph and auxiliary state. -/
def applyDelSeq (prog : DynPropDelProgram) {n : Nat}
    (E0 : DirectedGraph n) (aux0 : AuxState prog.auxArities n)
    (seq : List (Fin n × Fin n)) :
    DirectedGraph n × AuxState prog.auxArities n :=
  seq.foldl (applyDelStep prog) (E0, aux0)

/-- Read the designated binary query relation (index `0`) from an auxiliary state. -/
def readQueryRel (prog : DynPropDelProgram) {n : Nat}
    (aux : AuxState prog.auxArities n) (s t : Fin n) : Bool :=
  have hlen : 0 < prog.auxArities.length := by
    cases h : prog.auxArities with
    | nil =>
      have h0 := prog.hQueryArity
      simp [h] at h0
    | cons _ _ => simp
  have harity : prog.auxArities.get ⟨0, hlen⟩ = 2 := by
    have h0 := prog.hQueryArity
    have hget : prog.auxArities[0]? = some (prog.auxArities.get ⟨0, hlen⟩) := by
      simp [List.getElem?_eq_getElem hlen]
    rw [hget] at h0
    exact Option.some.inj h0
  aux ⟨0, hlen⟩ (fun j => if j.val = 0 then s else t)


/-- Reachability is maintainable in `DynProp` under single-edge deletions (arbitrary initialisation). -/
def Goal : Prop :=
  ∃ (prog : DynPropDelProgram)
    (init : (n : Nat) → DirectedGraph n → AuxState prog.auxArities n),
    ∀ (n : Nat), 1 ≤ n →
    ∀ (E0 : DirectedGraph n) (seq : List (Fin n × Fin n)),
      let (E_final, aux_final) := applyDelSeq prog E0 (init n E0) seq
      ∀ (s t : Fin n),
        DirectedReachable E_final s t ↔ readQueryRel prog aux_final s t = true

end Boundless.Problems.Curated.DynPropReachabilityUnderDeletions
