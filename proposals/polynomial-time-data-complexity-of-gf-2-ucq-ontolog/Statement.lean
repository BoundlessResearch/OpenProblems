/-!
# DB1030 — Polynomial-Time Data Complexity of (GF₂, UCQ) Ontology-Mediated Query Evaluation on Bounded-Cliquewidth Databases

Primary source:
  Carsten Lutz, Leif Sabellek, and Lukas Schulze (2022),
  "Ontology-Mediated Querying on Databases of Bounded Cliquewidth",
  KR 2022 / arXiv:2205.02190v2 [cs.DB] (September 2022), Section 3.4 and Section 5 ("Conclusion").
  URL: https://arxiv.org/abs/2205.02190

Verbatim open quotes:
  - Section 3.4 (`cw.tex` L2049-2058):
    "Theorem~\ref{thmtwtwo} is relevant because we leave open the corresponding case for cliquewidth,
     that is, we do not even know whether OMQ evaluation in $(\text{GF}_2,\text{UCQ})$ on databases
     of bounded cliquewidth is in \PTime in data complexity."
  - Section 5 (`cw.tex` L2091-2096):
    "We leave open the interesting question whether OMQ evaluation in $(\text{GF}_2,\text{(U)CQ})$ on
     databases of bounded cliquewidth is in \PTime in data complexity."

Immediately following sentence (Section 3.4, `cw.tex` L2054-2058):
  "We remark that the overall running time in Theorem~\ref{thmtwtwo} cannot be improved to single
   exponential because OMQ evaluation in $(\ALCI,\text{CQ})$ is \TwoExpTime-complete in combined
   complexity on databases of the form $\{ A(c) \}$ \cite{DBLP:conf/dlog/Lutz07}."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Formalizes databases with unary and binary predicates (including self-loops `r(c, c)`),
    `k`-expressions (`KExpr k`: single-constant leaves with unary facts and self-loops, disjoint union,
    `α^r_{i,j}` edge insertion for `i ≠ j`, and `ρ_{i → j}` relabeling) defining `HasCliquewidthLe k D`.
  - Formalizes the full guarded two-variable fragment `GF_2` (`GF2Formula`, variables `x, y`,
    unary/binary/equality guards, Boolean connectives, single- and two-variable guarded existential
    quantification `isGF2Sentence`), unions of conjunctive queries (`UCQ`), and first-order
    certain-answer semantics `OMQEntails` under the **Unique Name Assumption (`UNA`)** (`constInj`).
  - Uses promise data-complexity (`HasCliquewidthLe k D`) for fixed `(k, O, q)` via a deterministic
    single-tape Turing machine `DetTM` on an injective prefix-free encoding (`encodeDBQuery`), avoiding
    the unrelated open problem of deciding exact `cliquewidth(D) ≤ k` for fixed `k ≥ 4`.
  - Sanity proofs verify `encodeDBQuery_injective`, UNA non-collapse (`db1030_sanity_una`), and
    self-loop cliquewidth-1 OMQ entailment (`db1030_sanity_cw1_selfloop`).
-/

namespace DriveCurated.Batch246.DB1030

/-! ### Standalone Deterministic Finite-State Turing Machine Model -/

abbrev Cell := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Cell
  head : Cell
  right : List Cell
  deriving DecidableEq, Repr

def Tape.init : List Bool → Tape
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

def Tape.move (t : Tape) (wr : Cell) : Dir → Tape
  | .stay => { t with head := wr }
  | .left =>
      match t.left with
      | [] => { left := [], head := none, right := wr :: t.right }
      | c :: cs => { left := cs, head := c, right := wr :: t.right }
  | .right =>
      match t.right with
      | [] => { left := wr :: t.left, head := none, right := [] }
      | c :: cs => { left := wr :: t.left, head := c, right := cs }

inductive DetAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | halt (acc : Bool)
  deriving DecidableEq, Repr

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDetSteps {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Option Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Option Bool :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt acc => some acc
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

/-! ### Prefix-Free Injective Binary Encodings -/

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [encodeNatPF, decodeNatPF]
    | succ n =>
        have ihm := ih ((n + 1) / 2) (by omega)
        have heq : encodeNatPF (n + 1) ++ rest =
            false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
          rw [encodeNatPF]
          rfl
        rw [heq, decodeNatPF, ihm]
        dsimp only
        by_cases hmod : (n + 1) % 2 = 1
        · rw [hmod]
          have hb : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)
        · have hmod0 : (n + 1) % 2 = 0 := by omega
          rw [hmod0]
          have hb : (if (0 == 1 : Bool) then (1 : Nat) else 0) = 0 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs ys r₁ r₂ heq
  induction xs generalizing ys r₁ r₂ with
  | nil =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons _ _ =>
          dsimp only [encodeListPF] at heq
          cases heq
  | cons x xs ih =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          cases heq
      | cons y ys =>
          dsimp only [encodeListPF] at heq
          injection heq with _ htail
          change enc x ++ encodeListPF enc xs ++ r₁ = enc y ++ encodeListPF enc ys ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, hrest⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ hrest
          exact ⟨rfl, hr⟩

def encodePairPF {α β : Type} (encA : α → List Bool) (encB : β → List Bool) : α × β → List Bool
  | (a, b) => encA a ++ encB b

theorem prefixInj_encodePairPF {α β : Type} {encA : α → List Bool} {encB : β → List Bool}
    (ha : PrefixInj encA) (hb : PrefixInj encB) : PrefixInj (encodePairPF encA encB) := by
  intro p₁ p₂ r₁ r₂ heq
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  dsimp only [encodePairPF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := ha a₁ a₂ _ _ heq
  obtain ⟨rfl, h2⟩ := hb b₁ b₂ r₁ r₂ h1
  exact ⟨rfl, h2⟩

/-! ### Databases and Bounded Cliquewidth via `k`-Expressions -/

structure DB where
  consts : List Nat
  unaryFacts : List (Nat × Nat)
  binaryFacts : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

def ValidDB (D : DB) : Prop :=
  D.consts.Nodup ∧
  (∀ p ∈ D.unaryFacts, p.2 ∈ D.consts) ∧
  (∀ t ∈ D.binaryFacts, t.2.1 ∈ D.consts ∧ t.2.2 ∈ D.consts)

def SameDB (D₁ D₂ : DB) : Prop :=
  (∀ c : Nat, c ∈ D₁.consts ↔ c ∈ D₂.consts) ∧
  (∀ p : Nat × Nat, p ∈ D₁.unaryFacts ↔ p ∈ D₂.unaryFacts) ∧
  (∀ t : Nat × Nat × Nat, t ∈ D₁.binaryFacts ↔ t ∈ D₂.binaryFacts)

inductive KExpr (k : Nat) where
  | leaf (c : Nat) (lbl : Nat) (unary : List Nat) (selfLoops : List Nat)
  | union (s₁ s₂ : KExpr k)
  | addEdges (r : Nat) (i j : Nat) (s : KExpr k)
  | relabel (i j : Nat) (s : KExpr k)
  deriving DecidableEq, Repr

def addEdgesRight (r i j cA lA : Nat) : List (Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (cB, lB) :: rest =>
      if lA == i && lB == j then
        (r, cA, cB) :: addEdgesRight r i j cA lA rest
      else
        addEdgesRight r i j cA lA rest

def addCrossEdges (r i j : Nat) (labs : List (Nat × Nat)) :
    List (Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (cA, lA) :: rest => addEdgesRight r i j cA lA labs ++ addCrossEdges r i j labs rest

def evalKExpr {k : Nat} : KExpr k → DB × List (Nat × Nat)
  | .leaf c lbl u loops =>
      ({ consts := [c]
       , unaryFacts := u.map (fun A => (A, c))
       , binaryFacts := loops.map (fun r => (r, c, c)) },
       [(c, lbl)])
  | .union s₁ s₂ =>
      let r₁ := evalKExpr s₁
      let r₂ := evalKExpr s₂
      ({ consts := r₁.1.consts ++ r₂.1.consts
       , unaryFacts := r₁.1.unaryFacts ++ r₂.1.unaryFacts
       , binaryFacts := r₁.1.binaryFacts ++ r₂.1.binaryFacts },
       r₁.2 ++ r₂.2)
  | .addEdges r i j s =>
      let res := evalKExpr s
      ({ res.1 with binaryFacts := res.1.binaryFacts ++ addCrossEdges r i j res.2 res.2 },
       res.2)
  | .relabel i j s =>
      let res := evalKExpr s
      (res.1, res.2.map (fun (c, l) => (c, if l == i then j else l)))

def ValidKExpr {k : Nat} : KExpr k → Prop
  | .leaf _ lbl _ _ => lbl < k
  | .union s₁ s₂ =>
      ValidKExpr s₁ ∧ ValidKExpr s₂ ∧
      (∀ c : Nat, c ∈ (evalKExpr s₁).1.consts → c ∉ (evalKExpr s₂).1.consts)
  | .addEdges _ i j s => i < k ∧ j < k ∧ i ≠ j ∧ ValidKExpr s
  | .relabel i j s => i < k ∧ j < k ∧ ValidKExpr s

def HasCliquewidthLe (k : Nat) (D : DB) : Prop :=
  ∃ s : KExpr k, ValidKExpr s ∧ SameDB (evalKExpr s).1 D

/-! ### Guarded Two-Variable Fragment `GF_2` with Equality and `UCQ`s -/

inductive GF2Atom where
  | top
  | unary (pred : Nat) (v : Bool)
  | binary (pred : Nat) (u v : Bool)
  | eq (u v : Bool)
  deriving DecidableEq, Repr

def hasAtomVar (z : Bool) : GF2Atom → Bool
  | .top => false
  | .unary _ v => z == v
  | .binary _ u v => (z == u) || (z == v)
  | .eq u v => (z == u) || (z == v)

inductive GF2Formula where
  | atom (a : GF2Atom)
  | neg (φ : GF2Formula)
  | conj (φ ψ : GF2Formula)
  | disj (φ ψ : GF2Formula)
  | existsOne (v : Bool) (guard : GF2Atom) (body : GF2Formula)
  | existsTwo (guard : GF2Atom) (body : GF2Formula)
  deriving DecidableEq, Repr

def hasFreeVar (z : Bool) : GF2Formula → Bool
  | .atom a => hasAtomVar z a
  | .neg φ => hasFreeVar z φ
  | .conj φ ψ => hasFreeVar z φ || hasFreeVar z ψ
  | .disj φ ψ => hasFreeVar z φ || hasFreeVar z ψ
  | .existsOne v g body => !(z == v) && (hasAtomVar z g || hasFreeVar z body)
  | .existsTwo _ _ => false

def isGuardedGF2 : GF2Formula → Bool
  | .atom _ => true
  | .neg φ => isGuardedGF2 φ
  | .conj φ ψ => isGuardedGF2 φ && isGuardedGF2 ψ
  | .disj φ ψ => isGuardedGF2 φ && isGuardedGF2 ψ
  | .existsOne v g body =>
      isGuardedGF2 body &&
      hasAtomVar v g &&
      (!hasFreeVar false body || hasAtomVar false g) &&
      (!hasFreeVar true body || hasAtomVar true g)
  | .existsTwo g body =>
      isGuardedGF2 body && hasAtomVar false g && hasAtomVar true g

def isGF2Sentence (φ : GF2Formula) : Bool :=
  isGuardedGF2 φ && !hasFreeVar false φ && !hasFreeVar true φ

abbrev GF2Ontology := List GF2Formula

def ValidGF2Ontology (O : GF2Ontology) : Prop :=
  ∀ φ ∈ O, isGF2Sentence φ = true

structure CQ where
  arity : Nat
  numExVars : Nat
  unaryAtoms : List (Nat × Nat)
  binaryAtoms : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

structure UCQ where
  arity : Nat
  disjuncts : List CQ
  deriving DecidableEq, Repr

def ValidUCQ (q : UCQ) : Prop :=
  ∀ cq ∈ q.disjuncts,
    cq.arity = q.arity ∧
    (∀ a ∈ cq.unaryAtoms, a.2 < cq.arity + cq.numExVars) ∧
    (∀ b ∈ cq.binaryAtoms, b.2.1 < cq.arity + cq.numExVars ∧ b.2.2 < cq.arity + cq.numExVars)

/-! ### Certain-Answer Semantics under the Unique Name Assumption (`UNA`) -/

structure Interp (Dom : Type) where
  constInterp : Nat → Dom
  constInj : Function.Injective constInterp
  unaryInterp : Nat → Dom → Prop
  binaryInterp : Nat → Dom → Dom → Prop

def pickVar {Dom : Type} (vx vy : Dom) (v : Bool) : Dom :=
  if v then vy else vx

def evalGF2Atom {Dom : Type} (I : Interp Dom) (vx vy : Dom) : GF2Atom → Prop
  | .top => True
  | .unary A v => I.unaryInterp A (pickVar vx vy v)
  | .binary r u v => I.binaryInterp r (pickVar vx vy u) (pickVar vx vy v)
  | .eq u v => pickVar vx vy u = pickVar vx vy v

def evalGF2 {Dom : Type} (I : Interp Dom) (vx vy : Dom) : GF2Formula → Prop
  | .atom a => evalGF2Atom I vx vy a
  | .neg φ => ¬ evalGF2 I vx vy φ
  | .conj φ ψ => evalGF2 I vx vy φ ∧ evalGF2 I vx vy ψ
  | .disj φ ψ => evalGF2 I vx vy φ ∨ evalGF2 I vx vy ψ
  | .existsOne false g body => ∃ x' : Dom, evalGF2Atom I x' vy g ∧ evalGF2 I x' vy body
  | .existsOne true g body => ∃ y' : Dom, evalGF2Atom I vx y' g ∧ evalGF2 I vx y' body
  | .existsTwo g body => ∃ x' y' : Dom, evalGF2Atom I x' y' g ∧ evalGF2 I x' y' body

def IsModelOf {Dom : Type} (I : Interp Dom) (D : DB) (O : GF2Ontology) : Prop :=
  (∀ p ∈ D.unaryFacts, I.unaryInterp p.1 (I.constInterp p.2)) ∧
  (∀ t ∈ D.binaryFacts, I.binaryInterp t.1 (I.constInterp t.2.1) (I.constInterp t.2.2)) ∧
  (∀ φ ∈ O, evalGF2 I (I.constInterp 0) (I.constInterp 0) φ)

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

def lookupCQVar {Dom : Type} (I : Interp Dom) (ans : List Nat) (ex : Nat → Dom)
    (arity i : Nat) : Dom :=
  if i < arity then I.constInterp (nthNat ans i) else ex (i - arity)

def EvalCQ {Dom : Type} (I : Interp Dom) (ans : List Nat) (cq : CQ) : Prop :=
  ∃ ex : Nat → Dom,
    (∀ a ∈ cq.unaryAtoms, I.unaryInterp a.1 (lookupCQVar I ans ex cq.arity a.2)) ∧
    (∀ b ∈ cq.binaryAtoms,
      I.binaryInterp b.1 (lookupCQVar I ans ex cq.arity b.2.1) (lookupCQVar I ans ex cq.arity b.2.2))

def EvalUCQ {Dom : Type} (I : Interp Dom) (ans : List Nat) (q : UCQ) : Prop :=
  ∃ cq ∈ q.disjuncts, EvalCQ I ans cq

def OMQEntails (O : GF2Ontology) (q : UCQ) (D : DB) (ans : List Nat) : Prop :=
  ∀ (Dom : Type) (I : Interp Dom), IsModelOf I D O → EvalUCQ I ans q

/-! ### Prefix-Free Encoding of `(D, ans)` and Open Problem Statement -/

def encodeDB (D : DB) : List Bool :=
  encodeListPF encodeNatPF D.consts ++
  encodeListPF (encodePairPF encodeNatPF encodeNatPF) D.unaryFacts ++
  encodeListPF (encodePairPF encodeNatPF (encodePairPF encodeNatPF encodeNatPF)) D.binaryFacts

theorem prefixInj_encodeDB : PrefixInj encodeDB := by
  intro a b r₁ r₂ heq
  rcases a with ⟨ca, ua, ba⟩
  rcases b with ⟨cb, ub, bb⟩
  dsimp only [encodeDB] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF ca cb _ _ heq
  obtain ⟨rfl, h2⟩ :=
    prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
      ua ub _ _ h1
  obtain ⟨rfl, hr⟩ :=
    prefixInj_encodeListPF
      (prefixInj_encodePairPF prefixInj_encodeNatPF
        (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF))
      ba bb r₁ r₂ h2
  exact ⟨rfl, hr⟩

def encodeDBQuery (p : DB × List Nat) : List Bool :=
  encodePairPF encodeDB (encodeListPF encodeNatPF) p

theorem encodeDBQuery_injective : Function.Injective encodeDBQuery := by
  intro a b heq
  have ha : encodeDBQuery a ++ [] = encodeDBQuery b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodePairPF prefixInj_encodeDB (prefixInj_encodeListPF prefixInj_encodeNatPF)
    a b [] [] ha).1

/--
**DB1030 (`arXiv:2205.02190v2`, Section 3.4 & Section 5):**
Is OMQ evaluation in `(GF_2, UCQ)` in `PTime` in data complexity on databases of bounded cliquewidth?
That is, for every cliquewidth bound `k ≥ 1`, every valid `GF_2` ontology `O`, and every valid `UCQ` `q`,
is there a polynomial-time deterministic Turing machine deciding `O, D ⊨ q(ans)` on all databases
`D` of cliquewidth at most `k` and answer tuples `ans` over `adom(D)`?
-/
def GF2UCQBoundedCliquewidthInPTimeData : Prop :=
  ∀ (k : Nat) (O : GF2Ontology) (q : UCQ),
    1 ≤ k → ValidGF2Ontology O → ValidUCQ q →
      ∃ (tmStates : Nat) (M : DetTM tmStates) (C d : Nat),
        ∀ (D : DB) (ans : List Nat),
          ValidDB D → HasCliquewidthLe k D → ans.length = q.arity → (∀ c ∈ ans, c ∈ D.consts) →
            let w := encodeDBQuery (D, ans)
            let steps := C * (w.length + 1) ^ d + 1
            (OMQEntails O q D ans → runDetSteps M w steps = some true) ∧
            (¬ OMQEntails O q D ans → runDetSteps M w steps = some false)

/-! ### Non-Vacuity Sanity Witnesses -/

/-- Sanity witness for `UNA`: `{A(0), B(1)}` is consistent with `∀ x, ¬ (A(x) ∧ B(x))`, so
    it does not entail the empty UCQ `⊥`. -/
theorem db1030_sanity_una :
    let O : GF2Ontology :=
      [.neg (.existsOne false (.eq false false)
        (.conj (.atom (.unary 0 false)) (.atom (.unary 1 false))))]
    let D : DB := { consts := [0, 1], unaryFacts := [(0, 0), (1, 1)], binaryFacts := [] }
    let qBot : UCQ := { arity := 0, disjuncts := [] }
    ValidGF2Ontology O ∧ ValidUCQ qBot ∧ ¬ OMQEntails O qBot D [] := by
  let O : GF2Ontology :=
    [.neg (.existsOne false (.eq false false)
      (.conj (.atom (.unary 0 false)) (.atom (.unary 1 false))))]
  let D : DB := { consts := [0, 1], unaryFacts := [(0, 0), (1, 1)], binaryFacts := [] }
  let qBot : UCQ := { arity := 0, disjuncts := [] }
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    simp only [List.mem_singleton] at hφ
    subst hφ
    rfl
  · intro cq hcq
    cases hcq
  · intro hent
    let I : Interp Nat := {
      constInterp := fun n => n
      constInj := fun _ _ h => h
      unaryInterp := fun A d => (A = 0 ∧ d = 0) ∨ (A = 1 ∧ d = 1)
      binaryInterp := fun _ _ _ => False
    }
    have hmod : IsModelOf I D O := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [I]
      · intro t ht
        cases ht
      · intro φ hφ
        simp only [O, List.mem_singleton] at hφ
        subst hφ
        rintro ⟨x', _, hx0, hx1⟩
        rcases hx0 with ⟨_, hx0d⟩ | ⟨h01, _⟩
        · rcases hx1 with ⟨h10, _⟩ | ⟨_, hx1d⟩
          · omega
          · omega
        · omega
    obtain ⟨cq, hcq, _⟩ := hent Nat I hmod
    cases hcq

/-- Sanity witness for bounded cliquewidth + self-loops: `{r(0, 0)}` has cliquewidth `≤ 1` and
    with `O = [∀ x (r(x, x) → B(x))]` entails `B(0)`. -/
theorem db1030_sanity_cw1_selfloop :
    let O : GF2Ontology :=
      [.neg (.existsOne false (.eq false false)
        (.conj (.atom (.binary 0 false false)) (.neg (.atom (.unary 1 false)))))]
    let D : DB := { consts := [0], unaryFacts := [], binaryFacts := [(0, 0, 0)] }
    let q : UCQ := { arity := 1, disjuncts := [{ arity := 1, numExVars := 0, unaryAtoms := [(1, 0)], binaryAtoms := [] }] }
    ValidGF2Ontology O ∧ ValidUCQ q ∧ HasCliquewidthLe 1 D ∧ OMQEntails O q D [0] := by
  let O : GF2Ontology :=
    [.neg (.existsOne false (.eq false false)
      (.conj (.atom (.binary 0 false false)) (.neg (.atom (.unary 1 false)))))]
  let D : DB := { consts := [0], unaryFacts := [], binaryFacts := [(0, 0, 0)] }
  let q : UCQ := { arity := 1, disjuncts := [{ arity := 1, numExVars := 0, unaryAtoms := [(1, 0)], binaryAtoms := [] }] }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ hφ
    simp only [List.mem_singleton] at hφ
    subst hφ
    rfl
  · intro cq hcq
    simp only [List.mem_singleton] at hcq
    subst hcq
    refine ⟨rfl, fun a ha => by simp at ha; subst ha; decide, fun _ hb => by cases hb⟩
  · refine ⟨KExpr.leaf 0 0 [] [0], by simp [ValidKExpr], ?_, ?_, ?_⟩
    · intro c; simp [evalKExpr]
    · intro p; simp [evalKExpr]
    · intro t; simp [evalKExpr]
  · intro Dom I ⟨_, hbin, hO⟩
    have hr00 : I.binaryInterp 0 (I.constInterp 0) (I.constInterp 0) :=
      hbin (0, 0, 0) (by simp)
    have hsatO := hO (.neg (.existsOne false (.eq false false)
      (.conj (.atom (.binary 0 false false)) (.neg (.atom (.unary 1 false)))))) (by simp)
    have hb0 : I.unaryInterp 1 (I.constInterp 0) := by
      apply Classical.byContradiction
      intro hnb
      exact hsatO ⟨I.constInterp 0, rfl, hr00, hnb⟩
    refine ⟨{ arity := 1, numExVars := 0, unaryAtoms := [(1, 0)], binaryAtoms := [] }, by simp, ?_⟩
    refine ⟨fun _ => I.constInterp 0, fun a ha => ?_, fun _ hb => by cases hb⟩
    simp only [List.mem_singleton] at ha
    subst ha
    simp only [lookupCQVar, nthNat]
    exact hb0

end DriveCurated.Batch246.DB1030
