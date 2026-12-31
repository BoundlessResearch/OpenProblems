/-!
# DB1029 — #P-Hardness of Counting Most Specific Temporal Path Separators under Bounded Example Counts

Primary source:
  Jean Christoph Jung, Vladislav Ryzhikov, Frank Wolter, and Michael Zakharyaschev (2024),
  "Extremal Separation Problems for Temporal Instance Queries",
  IJCAI 2024 / arXiv:2405.03511v2 [cs.DB] (June 2024), Section 6 ("Complexity of Counting").
  URL: https://arxiv.org/abs/2405.03511

Verbatim open quote (`arxiv.tex` L1129-1133):
  "Theorem~\ref{lem:consnew+} does not hold for counting most specific separators in $\Qint$, which is
   easily seen to be in $\PTime$ if $|E^+|$ is bounded. It remains open whether some version of this
   theorem holds for most specific separators in $\Qpnd$ or $\Qpd$."

Immediately following sentence (`arxiv.tex` L1147):
  "The frontiers defined in Section~\ref{sec:frontiers} give a polytime algorithm for computing a most
   specific/general separator starting from any given separator."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Formalizes finite temporal data instances `D : List (List Nat)` with **strict timestamp-0**
    semantics (`EvalPathZero D q`, matching `D, 0 ⊨ q`) over `(ℕ, <)` where `◇` is strict future (`t' > t`)
    and `○` is next timestamp (`t + 1`).
  - Formalizes both path query classes: `Qp[○◇]` (`isQpd = false`) and `Qp[◇]` (`isQpd = true`),
    query separation `Separates E q`, semantic entailment `QueryEntails`, equivalence `QueryEquiv`,
    most specific separators `IsMSS E isQpd q`, and cardinality `HasMSSCount E isQpd c` modulo `≡`.
  - Formalizes `#P`-hardness faithfully via polynomial-time deterministic oracle Turing reductions
    (`DetOracleTM`, `SharpPHardBoundedMSS`) from `#SAT` (`CNFFormula`, `satCount`), replacing the
    batch formalization's erroneous outer `∃ t` semantics and hardcoded `(2, 1)` parsimonious reduction.
  - Sanity proofs verify `encodeExampleSet_injective`, `encodeCNF_injective`, strict timestamp-0
    semantics (`db1029_sanity_strict_zero`), exact MSS count `1` on a concrete `(1, 1)` example set
    (`db1029_sanity_mss_count_one`), and `#SAT` witness count `3` (`db1029_sanity_satcount`).
-/

namespace DriveCurated.Batch246.DB1029

/-! ### Standalone Tape & Deterministic Oracle Turing Machine Model -/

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

def encodeBoolPF : Bool → List Bool
  | b => [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ heq
  cases a with
  | false =>
      cases b with
      | false =>
          dsimp only [encodeBoolPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | true =>
          dsimp only [encodeBoolPF] at heq
          cases heq
  | true =>
      cases b with
      | false =>
          dsimp only [encodeBoolPF] at heq
          cases heq
      | true =>
          dsimp only [encodeBoolPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩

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

def decodeBinLSB : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeBinLSB bs

inductive OracleAction (q : Nat) where
  | step (next : Fin (q + 1)) (wrWork : Cell) (dWork : Dir)
      (wrAns : Cell) (dAns : Dir) (pushQuery : Option Bool) (emitOut : Option Bool)
  | ask (next : Fin (q + 1))
  | halt
  deriving DecidableEq, Repr

structure DetOracleTM (q : Nat) where
  step : Fin (q + 1) → Cell → Cell → OracleAction q

def runOracleSteps {q : Nat} (M : DetOracleTM q) (oracle : List Bool → Nat)
    (x : List Bool) (steps : Nat) : Option Nat :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (work ans : Tape)
      (query revOut : List Bool) : Option Nat :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st work.head ans.head with
        | .halt => some (decodeBinLSB revOut.reverse)
        | .ask next =>
            let reply := encodeNatPF (oracle query)
            loop k' next work (Tape.init reply) [] revOut
        | .step next wrW dW wrA dA pushQ emitB =>
            let query' := match pushQ with | some b => query ++ [b] | none => query
            let revOut' := match emitB with | some b => b :: revOut | none => revOut
            loop k' next (work.move wrW dW) (ans.move wrA dA) query' revOut'
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x) (Tape.init []) [] []

/-! ### Temporal Data Instances, Path Queries, and Most Specific Separators -/

/-- Finite temporal data instance: `D[t]` lists the unary predicates true at timestamp `t : Nat`. -/
abbrev TemporalInst := List (List Nat)

def nthAtoms : TemporalInst → Nat → List Nat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: rest, t + 1 => nthAtoms rest t

/-- Path query `ρ₀ ∧ op₁(ρ₁ ∧ op₂(ρ₂ ∧ ...))` where `false = ◇` (strict future) and `true = ○` (next). -/
structure PathQuery where
  headAtoms : List Nat
  steps : List (Bool × List Nat)
  deriving DecidableEq, Repr

def evalPathAt (D : TemporalInst) : Nat → List Nat → List (Bool × List Nat) → Prop
  | t, atoms, [] => ∀ a ∈ atoms, a ∈ nthAtoms D t
  | t, atoms, (op, nextAtoms) :: rest =>
      (∀ a ∈ atoms, a ∈ nthAtoms D t) ∧
      if op then
        evalPathAt D (t + 1) nextAtoms rest
      else
        ∃ t' : Nat, t < t' ∧ evalPathAt D t' nextAtoms rest

/-- Strict timestamp-0 satisfaction (`D, 0 ⊨ q`). -/
def EvalPathZero (D : TemporalInst) (q : PathQuery) : Prop :=
  evalPathAt D 0 q.headAtoms q.steps

def InClass (isQpd : Bool) (q : PathQuery) : Prop :=
  if isQpd then (∀ s ∈ q.steps, s.1 = false) else True

structure ExampleSet where
  pos : List TemporalInst
  neg : List TemporalInst
  deriving DecidableEq, Repr

def Separates (E : ExampleSet) (q : PathQuery) : Prop :=
  (∀ D ∈ E.pos, EvalPathZero D q) ∧ (∀ D ∈ E.neg, ¬ EvalPathZero D q)

def QueryEntails (q₁ q₂ : PathQuery) : Prop :=
  ∀ D : TemporalInst, EvalPathZero D q₁ → EvalPathZero D q₂

def QueryEquiv (q₁ q₂ : PathQuery) : Prop :=
  QueryEntails q₁ q₂ ∧ QueryEntails q₂ q₁

def IsMSS (E : ExampleSet) (isQpd : Bool) (q : PathQuery) : Prop :=
  InClass isQpd q ∧
  Separates E q ∧
  ∀ q' : PathQuery, InClass isQpd q' → Separates E q' → QueryEntails q' q → QueryEntails q q'

/-- `c` is the number of equivalence classes (modulo `≡`) of most specific `Q`-separators of `E`. -/
def HasMSSCount (E : ExampleSet) (isQpd : Bool) (c : Nat) : Prop :=
  ∃ reps : List PathQuery,
    reps.Nodup ∧
    (∀ q ∈ reps, IsMSS E isQpd q) ∧
    (∀ q₁ ∈ reps, ∀ q₂ ∈ reps, q₁ ≠ q₂ → ¬ QueryEquiv q₁ q₂) ∧
    (∀ q : PathQuery, IsMSS E isQpd q → ∃ r ∈ reps, QueryEquiv q r) ∧
    reps.length = c

/-! ### Encodings, `#SAT`, and `#P`-Hardness Reduction -/

def encodeTemporalInst : TemporalInst → List Bool :=
  encodeListPF (encodeListPF encodeNatPF)

theorem prefixInj_encodeTemporalInst : PrefixInj encodeTemporalInst :=
  prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF)

def encodeExampleSet (E : ExampleSet) : List Bool :=
  encodeListPF encodeTemporalInst E.pos ++ encodeListPF encodeTemporalInst E.neg

theorem encodeExampleSet_injective : Function.Injective encodeExampleSet := by
  intro a b heq
  rcases a with ⟨pa, na⟩
  rcases b with ⟨pb, nb⟩
  dsimp only [encodeExampleSet] at heq
  have ha : encodeListPF encodeTemporalInst pa ++ encodeListPF encodeTemporalInst na ++ [] =
      encodeListPF encodeTemporalInst pb ++ encodeListPF encodeTemporalInst nb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeListPF prefixInj_encodeTemporalInst pa pb _ _ ha
  obtain ⟨rfl, _⟩ := prefixInj_encodeListPF prefixInj_encodeTemporalInst na nb [] [] h1
  rfl

structure CNFFormula where
  numVars : Nat
  clauses : List (List (Nat × Bool))
  deriving DecidableEq, Repr

def ValidCNF (φ : CNFFormula) : Prop :=
  ∀ cl ∈ φ.clauses, ∀ lit ∈ cl, lit.1 < φ.numVars

def encodeCNF (φ : CNFFormula) : List Bool :=
  encodeNatPF φ.numVars ++
  encodeListPF (encodeListPF (encodePairPF encodeNatPF encodeBoolPF)) φ.clauses

theorem encodeCNF_injective : Function.Injective encodeCNF := by
  intro a b heq
  rcases a with ⟨va, ca⟩
  rcases b with ⟨vb, cb⟩
  dsimp only [encodeCNF] at heq
  have ha : encodeNatPF va ++
      encodeListPF (encodeListPF (encodePairPF encodeNatPF encodeBoolPF)) ca ++ [] =
      encodeNatPF vb ++
      encodeListPF (encodeListPF (encodePairPF encodeNatPF encodeBoolPF)) cb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF va vb _ _ ha
  obtain ⟨rfl, _⟩ :=
    prefixInj_encodeListPF
      (prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeBoolPF))
      ca cb [] [] h1
  rfl

def allAssigns : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allAssigns n).map (false :: ·) ++ (allAssigns n).map (true :: ·)

def nthBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => nthBool bs k

def evalClause (assign : List Bool) (cl : List (Nat × Bool)) : Bool :=
  cl.any (fun (v, s) => nthBool assign v == s)

def evalCNF (φ : CNFFormula) (assign : List Bool) : Bool :=
  φ.clauses.all (evalClause assign)

def satCount (φ : CNFFormula) : Nat :=
  ((allAssigns φ.numVars).filter (evalCNF φ)).length

def ValidCountingOracle (isQpd : Bool) (cPos cNeg : Nat) (oracle : List Bool → Nat) : Prop :=
  ∀ E : ExampleSet,
    E.pos ≠ [] → E.pos.length ≤ cPos → E.neg.length ≤ cNeg →
      HasMSSCount E isQpd (oracle (encodeExampleSet E))

def SharpPHardBoundedMSS (isQpd : Bool) (cPos cNeg : Nat) : Prop :=
  ∃ (q : Nat) (M : DetOracleTM q) (C d : Nat),
    ∀ (oracle : List Bool → Nat),
      ValidCountingOracle isQpd cPos cNeg oracle →
      ∀ φ : CNFFormula, ValidCNF φ →
        ∃ steps : Nat,
          steps ≤ C * ((encodeCNF φ).length + 1) ^ d + 1 ∧
          runOracleSteps M oracle (encodeCNF φ) steps = some (satCount φ)

/--
**DB1029 (`arXiv:2405.03511v2`, Section 6):**
Does some analogue of Theorem 22 (`#P`-hardness under bounded example counts `|E^+| ≤ cPos`,
`|E^-| ≤ cNeg`) hold for counting most specific separators in `Qp[○◇]` (`isQpd = false`) or
`Qp[◇]` (`isQpd = true`)?
-/
def BoundedMSSCountingSharpPHard : Prop :=
  (∃ cPos cNeg : Nat, 1 ≤ cPos ∧ 1 ≤ cNeg ∧ SharpPHardBoundedMSS false cPos cNeg) ∨
  (∃ cPos cNeg : Nat, 1 ≤ cPos ∧ 1 ≤ cNeg ∧ SharpPHardBoundedMSS true cPos cNeg)

/-! ### Non-Vacuity Sanity Witnesses -/

/-- Strict timestamp-0 semantics: `◇ A_0` fails on `{A_0(0)}` (only holds at `0`) and holds on `[[], [0]]`. -/
theorem db1029_sanity_strict_zero :
    let q : PathQuery := { headAtoms := [], steps := [(false, [0])] }
    ¬ EvalPathZero [[0]] q ∧ EvalPathZero [[], [0]] q := by
  let q : PathQuery := { headAtoms := [], steps := [(false, [0])] }
  constructor
  · intro h
    rcases h with ⟨_, t', ht', ha⟩
    have h0 : 0 ∈ nthAtoms [[0]] t' := ha 0 (by simp)
    cases t' with
    | zero => omega
    | succ k =>
        cases k <;> simp [nthAtoms] at h0
  · refine ⟨fun _ h => (by cases h), ⟨1, (by omega), ?_⟩⟩
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    simp [nthAtoms]

private theorem eval_pos_forces_atoms_zero :
    ∀ steps : List (Bool × List Nat), ∀ t : Nat, ∀ atoms : List Nat,
      evalPathAt [[], [0]] t atoms steps →
      (∀ a ∈ atoms, a = 0) ∧ (∀ s ∈ steps, ∀ a ∈ s.2, a = 0) := by
  intro steps
  induction steps with
  | nil =>
      intro t atoms h
      refine ⟨fun a ha => ?_, fun _ hs => by cases hs⟩
      have hmem := h a ha
      cases t with
      | zero => simp [nthAtoms] at hmem
      | succ k =>
          cases k with
          | zero => simp [nthAtoms] at hmem; exact hmem
          | succ _ => simp [nthAtoms] at hmem
  | cons st rest ih =>
      intro t atoms h
      rcases h with ⟨hat, hnext⟩
      have hcur : ∀ a ∈ atoms, a = 0 := by
        intro a ha
        have hmem := hat a ha
        cases t with
        | zero => simp [nthAtoms] at hmem
        | succ k =>
            cases k with
            | zero => simp [nthAtoms] at hmem; exact hmem
            | succ _ => simp [nthAtoms] at hmem
      cases op : st.1 with
      | true =>
          simp only [op, ite_true] at hnext
          have ihres := ih (t + 1) st.2 hnext
          refine ⟨hcur, fun s hs a ha => ?_⟩
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hsrest
          · exact ihres.1 a ha
          · exact ihres.2 s hsrest a ha
      | false =>
          simp only [op] at hnext
          rcases hnext with ⟨t', _, ht'⟩
          have ihres := ih t' st.2 ht'
          refine ⟨hcur, fun s hs a ha => ?_⟩
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hsrest
          · exact ihres.1 a ha
          · exact ihres.2 s hsrest a ha

private theorem eval_empty_of_all_nil :
    ∀ steps : List (Bool × List Nat), ∀ t : Nat, ∀ atoms : List Nat,
      atoms = [] → (∀ s ∈ steps, s.2 = []) → evalPathAt [[]] t atoms steps := by
  intro steps
  induction steps with
  | nil =>
      intro t atoms hat _ a ha
      subst hat
      cases ha
  | cons st rest ih =>
      intro t atoms hat hsteps
      refine ⟨fun a ha => (by subst hat; cases ha), ?_⟩
      have hst : st.2 = [] := hsteps st (by simp)
      have hrest : ∀ s ∈ rest, s.2 = [] := fun s hs => hsteps s (by simp [hs])
      cases st.1 with
      | false =>
          exact ⟨t + 1, by omega, ih (t + 1) st.2 hst hrest⟩
      | true =>
          exact ih (t + 1) st.2 hst hrest

private theorem evalPathAt_head {D : TemporalInst} {t : Nat} {atoms : List Nat}
    {rest : List (Bool × List Nat)} (h : evalPathAt D t atoms rest) :
    ∀ a ∈ atoms, a ∈ nthAtoms D t := by
  cases rest with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem step_zero_implies_future_zero :
    ∀ steps : List (Bool × List Nat), ∀ D : TemporalInst, ∀ t : Nat, ∀ atoms : List Nat,
      evalPathAt D t atoms steps →
      (∃ s ∈ steps, 0 ∈ s.2) →
      ∃ t' : Nat, t < t' ∧ 0 ∈ nthAtoms D t' := by
  intro steps
  induction steps with
  | nil =>
      intro _ _ _ _ ⟨_, hs, _⟩
      cases hs
  | cons st rest ih =>
      intro D t atoms h ⟨s, hs, h0⟩
      rcases h with ⟨_, hnext⟩
      simp only [List.mem_cons] at hs
      cases op : st.1 with
      | true =>
          simp only [op] at hnext
          rcases hs with rfl | hsrest
          · exact ⟨t + 1, by omega, evalPathAt_head hnext 0 h0⟩
          · obtain ⟨t'', ht'', hmem⟩ := ih D (t + 1) st.2 hnext ⟨s, hsrest, h0⟩
            exact ⟨t'', by omega, hmem⟩
      | false =>
          simp only [op] at hnext
          rcases hnext with ⟨t1, ht1, ht1eval⟩
          rcases hs with rfl | hsrest
          · exact ⟨t1, ht1, evalPathAt_head ht1eval 0 h0⟩
          · obtain ⟨t'', ht'', hmem⟩ := ih D t1 st.2 ht1eval ⟨s, hsrest, h0⟩
            exact ⟨t'', by omega, hmem⟩

private theorem eval_ge2_forces_nil :
    ∀ steps : List (Bool × List Nat), ∀ t : Nat, ∀ atoms : List Nat,
      2 ≤ t → evalPathAt [[], [0]] t atoms steps →
      atoms = [] ∧ (∀ s ∈ steps, s.2 = []) := by
  intro steps
  induction steps with
  | nil =>
      intro t atoms ht2 h
      refine ⟨?_, fun _ hs => by cases hs⟩
      cases atoms with
      | nil => rfl
      | cons a _ =>
          have hmem : a ∈ nthAtoms [[], [0]] t := h a (by simp)
          rcases t with _ | _ | k
          · omega
          · omega
          · simp [nthAtoms] at hmem
  | cons st rest ih =>
      intro t atoms ht2 h
      rcases h with ⟨hat, hnext⟩
      have hatNil : atoms = [] := by
        cases atoms with
        | nil => rfl
        | cons a _ =>
            have hmem : a ∈ nthAtoms [[], [0]] t := hat a (by simp)
            rcases t with _ | _ | k
            · omega
            · omega
            · simp [nthAtoms] at hmem
      cases op : st.1 with
      | true =>
          simp only [op] at hnext
          have ihres := ih (t + 1) st.2 (by omega) hnext
          refine ⟨hatNil, fun s hs => ?_⟩
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hsrest
          · exact ihres.1
          · exact ihres.2 s hsrest
      | false =>
          simp only [op] at hnext
          rcases hnext with ⟨t1, ht1, ht1eval⟩
          have ihres := ih t1 st.2 (by omega) ht1eval
          refine ⟨hatNil, fun s hs => ?_⟩
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hsrest
          · exact ihres.1
          · exact ihres.2 s hsrest

private theorem eval_of_head_and_nil_tail :
    ∀ rest : List (Bool × List Nat), ∀ D : TemporalInst, ∀ t : Nat, ∀ atoms : List Nat,
      (∀ a ∈ atoms, a ∈ nthAtoms D t) →
      (∀ s ∈ rest, s.2 = []) →
      evalPathAt D t atoms rest := by
  intro rest
  induction rest with
  | nil =>
      intro D t atoms hat _
      exact hat
  | cons st rest ih =>
      intro D t atoms hat hnil
      refine ⟨hat, ?_⟩
      have hst : st.2 = [] := hnil st (by simp)
      have hrest : ∀ s ∈ rest, s.2 = [] := fun s hs => hnil s (by simp [hs])
      cases st.1 with
      | false =>
          exact ⟨t + 1, by omega, ih D (t + 1) st.2 (fun _ ha => by rw [hst] at ha; cases ha) hrest⟩
      | true =>
          exact ih D (t + 1) st.2 (fun _ ha => by rw [hst] at ha; cases ha) hrest

/-- Sanity witness: on `E = ([[[], [0]]], [[[]]])`, `HasMSSCount E true 1` (`◇ A_0` is unique MSS). -/
theorem db1029_sanity_mss_count_one :
    let E : ExampleSet := { pos := [[[], [0]]], neg := [[[]]] }
    HasMSSCount E true 1 := by
  let E : ExampleSet := { pos := [[[], [0]]], neg := [[[]]] }
  let q0 : PathQuery := { headAtoms := [], steps := [(false, [0])] }
  have hSepFacts : ∀ q' : PathQuery, Separates E q' →
      q'.headAtoms = [] ∧ (∀ s ∈ q'.steps, ∀ a ∈ s.2, a = 0) ∧ (∃ s ∈ q'.steps, 0 ∈ s.2) := by
    intro q' ⟨hpos, hneg⟩
    have hqpos : EvalPathZero [[], [0]] q' := hpos [[], [0]] (by simp [E])
    have hqneg : ¬ EvalPathZero [[]] q' := hneg [[]] (by simp [E])
    have hat0 : q'.headAtoms = [] := by
      cases h : q'.headAtoms with
      | nil => rfl
      | cons a _ =>
          have hmem : a ∈ q'.headAtoms := by rw [h]; simp
          cases hst : q'.steps with
          | nil =>
              have hbad : a ∈ nthAtoms [[], [0]] 0 := by
                have hqpos' := hqpos
                dsimp only [EvalPathZero] at hqpos'
                rw [hst] at hqpos'
                exact hqpos' a hmem
              simp [nthAtoms] at hbad
          | cons st rest =>
              have hbad : a ∈ nthAtoms [[], [0]] 0 := by
                have hqpos' := hqpos
                dsimp only [EvalPathZero] at hqpos'
                rw [hst] at hqpos'
                exact hqpos'.1 a hmem
              simp [nthAtoms] at hbad
    have hzeros : ∀ s ∈ q'.steps, ∀ a ∈ s.2, a = 0 :=
      (eval_pos_forces_atoms_zero q'.steps 0 q'.headAtoms hqpos).2
    have hhas0 : ∃ s ∈ q'.steps, 0 ∈ s.2 := by
      apply Classical.byContradiction
      intro hno0
      apply hqneg
      apply eval_empty_of_all_nil q'.steps 0 q'.headAtoms hat0
      intro s hs
      cases hs2 : s.2 with
      | nil => rfl
      | cons a _ =>
          have ha : a ∈ s.2 := by rw [hs2]; simp
          have ha0 : a = 0 := hzeros s hs a ha
          subst ha0
          exact False.elim (hno0 ⟨s, hs, ha⟩)
    exact ⟨hat0, hzeros, hhas0⟩
  have hEntQ0 : ∀ q' : PathQuery, Separates E q' → QueryEntails q' q0 := by
    intro q' hsep' D hD
    have ⟨_, _, hhas0⟩ := hSepFacts q' hsep'
    obtain ⟨t', ht', h0mem⟩ := step_zero_implies_future_zero q'.steps D 0 q'.headAtoms hD hhas0
    refine ⟨fun _ h => (by cases h), ⟨t', (by omega), ?_⟩⟩
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact h0mem
  have hQ0Ent : ∀ q' : PathQuery, InClass true q' → Separates E q' → QueryEntails q0 q' := by
    intro q' hcls' hsep' D hD
    have ⟨hat0, hzeros, hhas0⟩ := hSepFacts q' hsep'
    have hqpos : EvalPathZero [[], [0]] q' := hsep'.1 [[], [0]] (by simp [E])
    obtain ⟨_, t1D, ht1D, h0D⟩ := hD
    have h0Dmem : 0 ∈ nthAtoms D t1D := h0D 0 (by simp)
    cases hst : q'.steps with
    | nil =>
        rcases hhas0 with ⟨s, hs, _⟩
        rw [hst] at hs
        cases hs
    | cons st rest =>
        have hstFalse : st.1 = false := hcls' st (by rw [hst]; simp)
        have hstZeros : ∀ a ∈ st.2, a = 0 := hzeros st (by rw [hst]; simp)
        have hnilRest : ∀ s ∈ rest, s.2 = [] := by
          have hqpos' := hqpos
          dsimp only [EvalPathZero] at hqpos'
          rw [hst] at hqpos'
          rcases hqpos' with ⟨_, hnext⟩
          cases op : st.1 with
          | true => exact False.elim (Bool.noConfusion (op.symm.trans hstFalse))
          | false =>
              simp only [op] at hnext
              rcases hnext with ⟨t1, ht1pos, ht1eval⟩
              cases rest with
              | nil => intro _ hs; cases hs
              | cons st2 rest2 =>
                  rcases ht1eval with ⟨_, hnext2⟩
                  cases op2 : st2.1 with
                  | true =>
                      simp only [op2] at hnext2
                      have hge2 := eval_ge2_forces_nil rest2 (t1 + 1) st2.2 (by omega) hnext2
                      intro s hs
                      simp only [List.mem_cons] at hs
                      rcases hs with rfl | hs2
                      · exact hge2.1
                      · exact hge2.2 s hs2
                  | false =>
                      simp only [op2] at hnext2
                      rcases hnext2 with ⟨t2, ht2gt, ht2eval⟩
                      have hge2 := eval_ge2_forces_nil rest2 t2 st2.2 (by omega) ht2eval
                      intro s hs
                      simp only [List.mem_cons] at hs
                      rcases hs with rfl | hs2
                      · exact hge2.1
                      · exact hge2.2 s hs2
        rcases st with ⟨op, ats⟩
        cases op with
        | true => cases hstFalse
        | false =>
            dsimp only [EvalPathZero]
            rw [hst]
            refine ⟨fun a ha => (by rw [hat0] at ha; cases ha), ?_⟩
            change ∃ t' : Nat, 0 < t' ∧ evalPathAt D t' ats rest
            refine ⟨t1D, ht1D, eval_of_head_and_nil_tail rest D t1D ats (fun a ha => ?_) hnilRest⟩
            rw [hstZeros a ha]
            exact h0Dmem
  have hsepQ0 : Separates E q0 := by
    refine ⟨fun D hD => ?_, fun D hD => ?_⟩
    · simp only [E, List.mem_singleton] at hD
      subst hD
      exact db1029_sanity_strict_zero.2
    · simp only [E, List.mem_singleton] at hD
      subst hD
      intro h
      rcases h with ⟨_, t', ht', ha⟩
      have h0 := ha 0 (by simp)
      cases t' with
      | zero => omega
      | succ k => cases k <;> simp [nthAtoms] at h0
  have hmssQ0 : IsMSS E true q0 := by
    refine ⟨fun s hs => by simp [q0] at hs; subst hs; rfl, hsepQ0, ?_⟩
    intro q' hcls' hsep' _
    exact hQ0Ent q' hcls' hsep'
  refine ⟨[q0], List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil, ?_, ?_, ?_, rfl⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact hmssQ0
  · intro q₁ h₁ q₂ h₂ hne
    simp only [List.mem_singleton] at h₁ h₂
    subst h₁; subst h₂
    exact False.elim (hne rfl)
  · intro q hq
    refine ⟨q0, by simp, ?_, ?_⟩
    · exact hEntQ0 q hq.2.1
    · exact hQ0Ent q hq.1 hq.2.1

/-- Sanity witness for `#SAT`: `x₀ ∨ ¬ x₁` over 2 variables has 3 satisfying assignments. -/
theorem db1029_sanity_satcount :
    satCount { numVars := 2, clauses := [[(0, true), (1, false)]] } = 3 := by
  decide

end DriveCurated.Batch246.DB1029
