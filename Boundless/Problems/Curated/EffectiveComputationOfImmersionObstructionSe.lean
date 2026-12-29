import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Basic

/-!
# TC1108: Effective Computation of Immersion Obstruction Sets from MSO₂ Descriptions

Primary source:
  Archontia C. Giannopoulou, Iosif Salem, and Dimitris Zoros,
  "Effective Computation of Immersion Obstructions for Unions of Graph Classes",
  arXiv:1207.5636v1 [cs.DS] (SWAT 2012 / J. Comput. System Sci. 2014), Section 5 (Conclusions).
  URL: https://arxiv.org/abs/1207.5636

Verbatim open quote (Section 5, Conclusions and further work):
  "Finally, it was proven by B. Courcelle, R. Downey and M. Fellows [10] that the obstruction
  set of a minor-closed graph class C cannot be computed by an algorithm whose input is a
  description of C as an MSO-sentence. The computability of the obstruction set of an
  immersion-closed graph class C, given solely an MSO description of C, remains an open problem."

Formalization notes:
  - Standalone deterministic one-tape Turing machine model with unbounded two-way tape (`Tape`,
    `Table q`, `runTM`) outputting canonical prefix-free bitstrings.
  - Finite undirected multigraphs `Multigraph` (`V`, `E`, `ends : Fin E → Fin V × Fin V`).
  - Proper graph immersion `IsImmersedIn H G`: injective vertex map `φ : Fin H.V → Fin G.V` and
    edge-walk map `ψ : Fin H.E → List (Fin G.E)` assigning to every edge of `H` a nonempty trail
    between `φ (H.ends e).1` and `φ (H.ends e).2` whose edge lists are pairwise disjoint across
    distinct edges of `H`.
  - Concrete typed de Bruijn `MSO₂` syntax (`MSO2Formula`, `MSO2Sentence := MSO2Formula 0 0 0 0`)
    over vertex/edge first-order variables, vertex-set/edge-set second-order variables, and
    incidence `inc`, with exact graph-structure semantics `evalMSO2`.
  - Sanity theorems `isImmersedIn_refl`, `k2_not_immersedIn_e2`, and
    `allGraphsSentence_closed_and_obs` verify proper immersion semantics and non-vacuity.
-/

namespace DriveCurated.Batch212.TC1108

/-! ### Standalone Halting Output Turing Machine and Prefix-Free Encodings -/

/-- Tape cell alphabet (`none` denotes blank). -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells strictly left of the head (nearest first) and from head right. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the cell currently under the tape head (`none` when off the stored right list). -/
def headCell (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the tape head and move one cell left (`false`) or right (`true`). -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then
    ⟨write :: t.left, t.right.tail⟩
  else
    match t.left with
    | [] => ⟨[], none :: write :: t.right.tail⟩
    | c :: cs => ⟨cs, c :: write :: t.right.tail⟩

/-- Deterministic TM instruction with `q + 1` control states. -/
inductive Instruction (q : ℕ) where
  | halt
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Finite-state transition table. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Instruction q

/-- Initial tape holding input `x : List Bool`, head positioned at cell `0`. -/
def initTape (x : List Bool) : Tape :=
  ⟨[], x.map some⟩

/-- Read contiguous output bits rightward from the head until the first blank cell `none`. -/
def readTapeOutput : List Cell → List Bool
  | some b :: rest => b :: readTapeOutput rest
  | _ => []

/-- Execute TM `m` up to `fuel` steps, returning `some out` when `.halt` is reached. -/
def runTM {q : ℕ} (m : Table q) : ℕ → Fin (q + 1) → Tape → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, state, tape =>
      match m state (headCell tape) with
      | .halt => some (readTapeOutput tape.right)
      | .step next write dir => runTM m fuel next (move tape write dir)

/-- Prefix-free unary encoding `1^k 0` of a natural number `k`. -/
def encodeNat (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-! ### Finite Multigraphs and Proper Graph Immersion -/

/-- A finite undirected multigraph with `V` vertices, `E` edges, and endpoint incidence map. -/
structure Multigraph where
  V : ℕ
  E : ℕ
  ends : Fin E → Fin V × Fin V

/-- Edge `e` of `G` connects `a` and `b` in either orientation. -/
def edgeConnects (G : Multigraph) (e : Fin G.E) (a b : Fin G.V) : Prop :=
  ((G.ends e).1 = a ∧ (G.ends e).2 = b) ∨ ((G.ends e).2 = a ∧ (G.ends e).1 = b)

/-- `w : List (Fin G.E)` is a valid undirected edge walk in `G` from `s` to `t`. -/
def IsEdgeWalk (G : Multigraph) : Fin G.V → Fin G.V → List (Fin G.E) → Prop
  | s, t, [] => s = t
  | s, t, e :: es => ∃ mid : Fin G.V, edgeConnects G e s mid ∧ IsEdgeWalk G mid t es

/--
Proper graph immersion (`H ≤_im G`): there exist an injective vertex mapping
`φ : Fin H.V → Fin G.V` and an edge-walk mapping `ψ : Fin H.E → List (Fin G.E)` sending each
edge `e` of `H` to a nonempty duplicate-free walk from `φ (H.ends e).1` to `φ (H.ends e).2`
such that walks assigned to distinct edges of `H` share no edges in `G`.
-/
def IsImmersedIn (H G : Multigraph) : Prop :=
  ∃ (φ : Fin H.V → Fin G.V) (ψ : Fin H.E → List (Fin G.E)),
    Function.Injective φ ∧
    (∀ e : Fin H.E, ψ e ≠ [] ∧ (ψ e).Nodup ∧
      IsEdgeWalk G (φ (H.ends e).1) (φ (H.ends e).2) (ψ e)) ∧
    (∀ e₁ e₂ : Fin H.E, e₁ ≠ e₂ → ∀ g : Fin G.E, g ∈ ψ e₁ → g ∉ ψ e₂)

/-! ### MSO₂ Syntax, Graph Incidence Semantics, and Canonical Encodings -/

/--
Concrete typed de Bruijn syntax for Monadic Second-Order Logic (`MSO₂`) over the graph
incidence signature `τ_G = {V, E, I}`, indexed by counts `(nv, ne, nV, nE)` of in-scope
first-order vertex, first-order edge, second-order vertex-set, and second-order edge-set
variables.
-/
inductive MSO2Formula : ℕ → ℕ → ℕ → ℕ → Type
  | eqV {nv ne nV nE : ℕ} (x y : Fin nv) : MSO2Formula nv ne nV nE
  | eqE {nv ne nV nE : ℕ} (a b : Fin ne) : MSO2Formula nv ne nV nE
  | inc {nv ne nV nE : ℕ} (x : Fin nv) (a : Fin ne) : MSO2Formula nv ne nV nE
  | memV {nv ne nV nE : ℕ} (x : Fin nv) (X : Fin nV) : MSO2Formula nv ne nV nE
  | memE {nv ne nV nE : ℕ} (a : Fin ne) (F : Fin nE) : MSO2Formula nv ne nV nE
  | bot {nv ne nV nE : ℕ} : MSO2Formula nv ne nV nE
  | neg {nv ne nV nE : ℕ} (φ : MSO2Formula nv ne nV nE) : MSO2Formula nv ne nV nE
  | conj {nv ne nV nE : ℕ} (φ ψ : MSO2Formula nv ne nV nE) : MSO2Formula nv ne nV nE
  | existsV {nv ne nV nE : ℕ} (φ : MSO2Formula (nv + 1) ne nV nE) : MSO2Formula nv ne nV nE
  | existsE {nv ne nV nE : ℕ} (φ : MSO2Formula nv (ne + 1) nV nE) : MSO2Formula nv ne nV nE
  | existsVSet {nv ne nV nE : ℕ} (φ : MSO2Formula nv ne (nV + 1) nE) : MSO2Formula nv ne nV nE
  | existsESet {nv ne nV nE : ℕ} (φ : MSO2Formula nv ne nV (nE + 1)) : MSO2Formula nv ne nV nE

/-- Closed `MSO₂` sentences over graphs (zero free variables). -/
abbrev MSO2Sentence := MSO2Formula 0 0 0 0

/-- Prepend an element at index `0` in a de Bruijn valuation `Fin n → α`. -/
def finCons {α : Type} {n : ℕ} (x : α) (f : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨i + 1, h⟩ => f ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Satisfaction relation `G, env ⊨ φ` for `MSO₂` formulas on a finite multigraph `G`. -/
def evalMSO2 (G : Multigraph) {nv ne nV nE : ℕ}
    (envV : Fin nv → Fin G.V)
    (envE : Fin ne → Fin G.E)
    (envVS : Fin nV → Fin G.V → Bool)
    (envES : Fin nE → Fin G.E → Bool) :
    MSO2Formula nv ne nV nE → Prop
  | .eqV x y => envV x = envV y
  | .eqE a b => envE a = envE b
  | .inc x a =>
      let v := envV x
      let e := envE a
      (G.ends e).1 = v ∨ (G.ends e).2 = v
  | .memV x X => envVS X (envV x) = true
  | .memE a F => envES F (envE a) = true
  | .bot => False
  | .neg φ => ¬ evalMSO2 G envV envE envVS envES φ
  | .conj φ ψ =>
      evalMSO2 G envV envE envVS envES φ ∧ evalMSO2 G envV envE envVS envES ψ
  | .existsV φ =>
      ∃ v : Fin G.V, evalMSO2 G (finCons v envV) envE envVS envES φ
  | .existsE φ =>
      ∃ a : Fin G.E, evalMSO2 G envV (finCons a envE) envVS envES φ
  | .existsVSet φ =>
      ∃ S : Fin G.V → Bool, evalMSO2 G envV envE (finCons S envVS) envES φ
  | .existsESet φ =>
      ∃ S : Fin G.E → Bool, evalMSO2 G envV envE envVS (finCons S envES) φ

/-- The graph class defined by closed `MSO₂` sentence `φ`. -/
def MSO2Class (φ : MSO2Sentence) (G : Multigraph) : Prop :=
  evalMSO2 G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 φ

/-- Canonical prefix-free bitstring encoding of an `MSO₂` formula. -/
def encodeMSO2 {nv ne nV nE : ℕ} : MSO2Formula nv ne nV nE → List Bool
  | .eqV x y => encodeNat 0 ++ encodeNat x.val ++ encodeNat y.val
  | .eqE a b => encodeNat 1 ++ encodeNat a.val ++ encodeNat b.val
  | .inc x a => encodeNat 2 ++ encodeNat x.val ++ encodeNat a.val
  | .memV x X => encodeNat 3 ++ encodeNat x.val ++ encodeNat X.val
  | .memE a F => encodeNat 4 ++ encodeNat a.val ++ encodeNat F.val
  | .bot => encodeNat 5
  | .neg φ => encodeNat 6 ++ encodeMSO2 φ
  | .conj φ ψ => encodeNat 7 ++ encodeMSO2 φ ++ encodeMSO2 ψ
  | .existsV φ => encodeNat 8 ++ encodeMSO2 φ
  | .existsE φ => encodeNat 9 ++ encodeMSO2 φ
  | .existsVSet φ => encodeNat 10 ++ encodeMSO2 φ
  | .existsESet φ => encodeNat 11 ++ encodeMSO2 φ

/-- Canonical prefix-free bitstring encoding of a finite multigraph. -/
def encodeMultigraph (G : Multigraph) : List Bool :=
  encodeNat G.V ++ encodeNat G.E ++
  (List.finRange G.E).flatMap fun e =>
    encodeNat (G.ends e).1.val ++ encodeNat (G.ends e).2.val

/-- Canonical prefix-free encoding of a finite list of multigraphs. -/
def encodeMultigraphList (obs : List Multigraph) : List Bool :=
  encodeNat obs.length ++ obs.flatMap encodeMultigraph

/-! ### Immersion-Closed Classes, Minimal Obstruction Sets, and Open Problem -/

/-- A class `C` of finite multigraphs is closed under taking immersions. -/
def IsImmersionClosed (C : Multigraph → Prop) : Prop :=
  ∀ H G : Multigraph, C G → IsImmersedIn H G → C H

/-- `obs` is a minimal finite immersion obstruction set for `C`: `C` excludes exactly the
graphs admitting an immersion from `obs`, every member of `obs` is `≤_im`-minimal outside `C`,
and distinct entries of `obs` are mutually `≤_im`-incomparable. -/
def IsMinimalImmersionObstructionSet (C : Multigraph → Prop) (obs : List Multigraph) : Prop :=
  (∀ G : Multigraph, C G ↔ ∀ H ∈ obs, ¬ IsImmersedIn H G) ∧
  (∀ H ∈ obs, ¬ C H ∧ ∀ H' : Multigraph, IsImmersedIn H' H → ¬ IsImmersedIn H H' → C H') ∧
  obs.Pairwise (fun H₁ H₂ => ¬ IsImmersedIn H₁ H₂ ∧ ¬ IsImmersedIn H₂ H₁)

/--
**Open Problem (`arXiv:1207.5636`, Giannopoulou, Salem, and Zoros, Section 5 Conclusions)**:
Does there exist a single halting Turing machine that, given solely the canonical encoding
`encodeMSO2 φ` of any `MSO₂` sentence `φ` whose graph class `MSO2Class φ` is immersion-closed,
outputs the canonical encoding of its finite minimal immersion obstruction set `obs(MSO2Class φ)`?
-/
def MSOImmersionObstructionComputable : Prop :=
  ∃ (q : ℕ) (M : Table q),
    ∀ φ : MSO2Sentence,
      IsImmersionClosed (MSO2Class φ) →
      ∃ (fuel : ℕ) (obs : List Multigraph),
        runTM M fuel 0 (initTape (encodeMSO2 φ)) = some (encodeMultigraphList obs) ∧
        IsMinimalImmersionObstructionSet (MSO2Class φ) obs

/-! ### Sanity Theorems -/

/-- Sanity check 1: every multigraph is immersed in itself (`IsImmersedIn G G`). -/
theorem isImmersedIn_refl (G : Multigraph) : IsImmersedIn G G := by
  refine ⟨id, fun e => [e], fun _ _ h => h, ?_, ?_⟩
  · intro e
    refine ⟨(by intro h; cases h), List.nodup_singleton e, ?_⟩
    exact ⟨(G.ends e).2, Or.inl ⟨rfl, rfl⟩, rfl⟩
  · intro e₁ e₂ hne g hg₁ hg₂
    simp only [List.mem_singleton] at hg₁ hg₂
    exact hne (hg₁.symm.trans hg₂)

/-- Concrete 2-vertex complete graph `K_2` (1 edge) and edgeless graph `E_2` (0 edges). -/
def k2Graph : Multigraph where
  V := 2
  E := 1
  ends := fun _ => (0, 1)

def e2Graph : Multigraph where
  V := 2
  E := 0
  ends := fun e => Fin.elim0 e

/-- Sanity check 2: `K_2` is not immersed in the edgeless graph `E_2`. -/
theorem k2_not_immersedIn_e2 : ¬ IsImmersedIn k2Graph e2Graph := by
  rintro ⟨_, ψ, _, hwalk, _⟩
  let e0 : Fin k2Graph.E := ⟨0, by decide⟩
  have hne : ψ e0 ≠ [] := (hwalk e0).1
  cases h : ψ e0 with
  | nil => exact hne h
  | cons e _ => exact absurd e.isLt (Nat.not_lt_zero e.val)

/-- The tautological `MSO₂` sentence `¬ ⊥` defining the class of all finite multigraphs. -/
def allGraphsSentence : MSO2Sentence := .neg .bot

/-- Sanity check 3: the `MSO₂`-definable class of all finite multigraphs is immersion-closed
and admits the empty obstruction set `[]`. -/
theorem allGraphsSentence_closed_and_obs :
    IsImmersionClosed (MSO2Class allGraphsSentence) ∧
    IsMinimalImmersionObstructionSet (MSO2Class allGraphsSentence) [] := by
  refine ⟨?_, ?_, ?_, List.Pairwise.nil⟩
  · intro _ _ _ _ hbot
    exact hbot
  · intro G
    simp [MSO2Class, allGraphsSentence, evalMSO2]
  · intro H hmem
    cases hmem

end DriveCurated.Batch212.TC1108
