import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Notation

/-!
# DB955: Separation of Dynamic First-Order Logic and Dynamic Conjunctive Queries

Primary source:
  Thomas Zeume and Thomas Schwentick,
  "Dynamic Conjunctive Queries",
  ICDT 2014 / Journal of Computer and System Sciences 88 (2017) /
  arXiv:1704.01286v1 [cs.LO] (5 Apr 2017), Abstract & Sections 2–3, 6.
  URL: https://arxiv.org/abs/1704.01286

Verbatim open quote (Abstract):
  "Although many different combinations of these features are possible, they basically yield
  five important fragments for the standard semantics, characterized by the addition of
  (1) arbitrary quantification and atomic negation, (2) existential quantification and atomic
  negation, (3) existential quantification, (4) atomic negation (but no quantification), and
  by (5) no addition to the basic language at all. While fragments (3), (4) and (5) can be
  separated, it remains open whether fragments (1), (2) and (3) are actually different."

Section 6 (Discussion and Future Work):
  "Although we have a good picture of the relationship of the various fragments now, it
  remains open whether the remaining classes DynCQ, DynCQ¬ and DynFO can be separated or
  collapsed."

Formalization notes:
  - Relational schemas `Schema := List ℕ` assign an arbitrary finite arity to each relation
    symbol, and `Struct σ n` interprets each relation on a finite nonempty domain `Fin n` (`1 ≤ n`).
  - Dynamic programs over `(σ_in, σ_aux)` use arbitrary initialization mappings
    `init : ∀ n, 1 ≤ n → Struct σ_in n → Struct σ_aux n`, single-tuple insertion/deletion
    modifications (`Modif`), and update formulas over the combined schema `σ_in ∪ σ_aux`
    evaluated on the pre-modification state (`stepProgram`, matching §2 Definition 1).
  - By Theorems 3.1–3.2 of Zeume and Schwentick, Fragment (1) is `DynFO` (`Fragment.fo`),
    Fragment (2) collapses to `DynCQ¬ = Dyn∃*FO = DynUCQ¬` (`Fragment.existsNegCQ`), and
    Fragment (3) collapses to `DynCQ = DynUCQ` (`Fragment.posCQ`).
  - `DynamicCQSeparation` states `(MaintainsIn .fo ≠ MaintainsIn .existsNegCQ) ∨
    (MaintainsIn .existsNegCQ ≠ MaintainsIn .posCQ)`.
  - Sanity theorems establish syntactic monotonicity (`posCQ_imp_existsNegCQ`), inclusion of
    maintainable classes (`maintainsIn_posCQ_subset_existsNegCQ`,
    `maintainsIn_existsNegCQ_subset_fo`), and a concrete `DynCQ¬` maintenance proof for the
    non-empty unary relation query `∃ x, U(x)` (`unaryNonEmptyQuery_in_existsNegCQ`).
-/

namespace DriveCurated.Batch221.DB955

/-! ### Relational Schemas, Finite Structures, and First-Order Update Formulas -/

/-- Purely relational schema represented as a list of relation arities. -/
abbrev Schema := List ℕ

/-- Tuple of `k` elements over the finite domain `Fin n`. -/
abbrev Tuple (n k : ℕ) := Fin k → Fin n

/-- Finite structure interpreting each relation symbol of `σ` over `Fin n`. -/
abbrev Struct (σ : Schema) (n : ℕ) : Type :=
  ∀ r : Fin σ.length, Tuple n (σ[r.val]'r.isLt) → Prop

/-- Relation symbols of the combined schema `τ = σ_in ∪ σ_aux`. -/
inductive RelSym (σ_in σ_aux : Schema) where
  | inp (r : Fin σ_in.length)
  | aux (r : Fin σ_aux.length)

/-- Arity of a relation symbol in `σ_in ∪ σ_aux`. -/
def RelSym.arity {σ_in σ_aux : Schema} : RelSym σ_in σ_aux → ℕ
  | .inp r => σ_in[r.val]'r.isLt
  | .aux r => σ_aux[r.val]'r.isLt

/-- Typed de Bruijn syntax for first-order update formulas with `m` free variables over
`(σ_in, σ_aux)`. -/
inductive FOFormula (σ_in σ_aux : Schema) : ℕ → Type where
  | rel {m : ℕ} (r : RelSym σ_in σ_aux) (args : Fin r.arity → Fin m) :
      FOFormula σ_in σ_aux m
  | eq {m : ℕ} (x y : Fin m) : FOFormula σ_in σ_aux m
  | neg {m : ℕ} (φ : FOFormula σ_in σ_aux m) : FOFormula σ_in σ_aux m
  | conj {m : ℕ} (φ ψ : FOFormula σ_in σ_aux m) : FOFormula σ_in σ_aux m
  | disj {m : ℕ} (φ ψ : FOFormula σ_in σ_aux m) : FOFormula σ_in σ_aux m
  | ex {m : ℕ} (φ : FOFormula σ_in σ_aux (m + 1)) : FOFormula σ_in σ_aux m
  | all {m : ℕ} (φ : FOFormula σ_in σ_aux (m + 1)) : FOFormula σ_in σ_aux m

/-- Prepend a newly bound domain element at de Bruijn index `0`. -/
def finCons {α : Type} {m : ℕ} (x : α) (env : Fin m → α) : Fin (m + 1) → α
  | ⟨0, _⟩ => x
  | ⟨i + 1, h⟩ => env ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Lookup relation symbol `r` in the combined state `(I, A)`. -/
def evalRel {σ_in σ_aux : Schema} {n : ℕ} (I : Struct σ_in n) (A : Struct σ_aux n) :
    ∀ r : RelSym σ_in σ_aux, Tuple n r.arity → Prop
  | .inp r, t => I r t
  | .aux r, t => A r t

/-- Tarski semantics `(D, I, A), env ⊨ φ` for first-order formulas on finite domain `Fin n`. -/
def evalFO {σ_in σ_aux : Schema} {n : ℕ} (I : Struct σ_in n) (A : Struct σ_aux n) :
    ∀ {m : ℕ}, (Fin m → Fin n) → FOFormula σ_in σ_aux m → Prop
  | _, env, .rel r args => evalRel I A r (fun i => env (args i))
  | _, env, .eq x y => env x = env y
  | _, env, .neg φ => ¬ evalFO I A env φ
  | _, env, .conj φ ψ => evalFO I A env φ ∧ evalFO I A env ψ
  | _, env, .disj φ ψ => evalFO I A env φ ∨ evalFO I A env ψ
  | _, env, .ex φ => ∃ x : Fin n, evalFO I A (finCons x env) φ
  | _, env, .all φ => ∀ x : Fin n, evalFO I A (finCons x env) φ

/-! ### Syntactic Update Fragments (`FO`, `CQ¬`, `CQ`) -/

/-- Quantifier-free conjunction of positive relational or equality atoms. -/
def IsPosAtomConj {σ_in σ_aux : Schema} : ∀ {m : ℕ}, FOFormula σ_in σ_aux m → Prop
  | _, .rel _ _ => True
  | _, .eq _ _ => True
  | _, .conj φ ψ => IsPosAtomConj φ ∧ IsPosAtomConj ψ
  | _, _ => False

/-- Positive conjunctive queries (`CQ`, Fragment 3): prenex existential quantification over a
conjunction of positive atoms. By Theorem 3.2 (`arXiv:1704.01286`), `DynCQ = DynUCQ`. -/
def PosCQ {σ_in σ_aux : Schema} : ∀ {m : ℕ}, FOFormula σ_in σ_aux m → Prop
  | _, .ex φ => PosCQ φ
  | _, φ => IsPosAtomConj φ

/-- Atomic literal: positive atom or negated atom (`R(x⃗)`, `¬R(x⃗)`, `x = y`, `x ≠ y`). -/
def IsLiteral {σ_in σ_aux : Schema} : ∀ {m : ℕ}, FOFormula σ_in σ_aux m → Prop
  | _, .rel _ _ => True
  | _, .eq _ _ => True
  | _, .neg (.rel _ _) => True
  | _, .neg (.eq _ _) => True
  | _, _ => False

/-- Quantifier-free conjunction of atomic literals. -/
def IsLitConj {σ_in σ_aux : Schema} : ∀ {m : ℕ}, FOFormula σ_in σ_aux m → Prop
  | _, .conj φ ψ => IsLitConj φ ∧ IsLitConj ψ
  | _, φ => IsLiteral φ

/-- Conjunctive queries with atomic negation (`CQ¬`, Fragment 2): prenex existential
quantification over a conjunction of literals. By Theorem 3.1 (`arXiv:1704.01286`),
`DynCQ¬ = DynUCQ¬ = Dyn∃*FO = Dyn∀*FO`. -/
def ExistsNegCQ {σ_in σ_aux : Schema} : ∀ {m : ℕ}, FOFormula σ_in σ_aux m → Prop
  | _, .ex φ => ExistsNegCQ φ
  | _, φ => IsLitConj φ

/-- The three upper dynamic fragments (`arXiv:1704.01286`, Abstract & §3):
(1) `fo` (`DynFO`), (2) `existsNegCQ` (`DynCQ¬`), (3) `posCQ` (`DynCQ`). -/
inductive Fragment where
  | fo
  | existsNegCQ
  | posCQ
  deriving DecidableEq, Repr

/-- Formula membership predicate for a dynamic update fragment. -/
def InFragment (frag : Fragment) {σ_in σ_aux : Schema} {m : ℕ}
    (φ : FOFormula σ_in σ_aux m) : Prop :=
  match frag with
  | .fo => True
  | .existsNegCQ => ExistsNegCQ φ
  | .posCQ => PosCQ φ

/-! ### Single-Tuple Modifications, Dynamic Programs, and Maintainability (§2) -/

/-- Single-tuple insertion or deletion modification to an input relation over `Fin n`. -/
inductive Modif (σ_in : Schema) (n : ℕ) where
  | ins (r : Fin σ_in.length) (t : Tuple n (σ_in[r.val]'r.isLt))
  | del (r : Fin σ_in.length) (t : Tuple n (σ_in[r.val]'r.isLt))

/-- Apply a single modification `m` to the input database `I`. -/
def applyModif {σ_in : Schema} {n : ℕ} (m : Modif σ_in n) (I : Struct σ_in n) : Struct σ_in n :=
  fun r' t =>
    match m with
    | .ins r a => I r' t ∨ (r' = r ∧ HEq t a)
    | .del r a => I r' t ∧ ¬ (r' = r ∧ HEq t a)

/-- Apply a sequence `α = δ₁ ... δ_k` of modifications left-to-right to `I`. -/
def applyModifSeq {σ_in : Schema} {n : ℕ} :
    List (Modif σ_in n) → Struct σ_in n → Struct σ_in n
  | [], I => I
  | m :: ms, I => applyModifSeq ms (applyModif m I)

/-- Concatenate a modified input tuple `a` and a target auxiliary tuple `b`. -/
def appendTuple {n k₁ k₂ : ℕ} (a : Tuple n k₁) (b : Tuple n k₂) : Tuple n (k₁ + k₂) :=
  fun i => if h : i.val < k₁ then a ⟨i.val, h⟩ else b ⟨i.val - k₁, by omega⟩

/-- Update program assigning a formula `φ^q_δ(x⃗; y⃗)` for every auxiliary relation `q` and every
insertion/deletion operation `δ` on an input relation `r` (§2, Definition 1). -/
structure UpdateProgram (σ_in σ_aux : Schema) where
  upd : ∀ (q : Fin σ_aux.length) (r : Fin σ_in.length) (_isIns : Bool),
    FOFormula σ_in σ_aux ((σ_in[r.val]'r.isLt) + (σ_aux[q.val]'q.isLt))

/-- Every update formula of `P` lies in fragment `frag`. -/
def ProgramInFragment (frag : Fragment) {σ_in σ_aux : Schema}
    (P : UpdateProgram σ_in σ_aux) : Prop :=
  ∀ q r isIns, InFragment frag (P.upd q r isIns)

/-- Single execution step `P_δ(I, A) = (δ(I), A')`, evaluating each update formula on the
pre-modification state `(I, A)`. -/
def stepProgram {σ_in σ_aux : Schema} {n : ℕ} (P : UpdateProgram σ_in σ_aux)
    (m : Modif σ_in n) (st : Struct σ_in n × Struct σ_aux n) :
    Struct σ_in n × Struct σ_aux n :=
  let (I, A) := st
  let I' := applyModif m I
  let A' : Struct σ_aux n := fun q b =>
    match m with
    | .ins r a => evalFO I A (appendTuple a b) (P.upd q r true)
    | .del r a => evalFO I A (appendTuple a b) (P.upd q r false)
  (I', A')

/-- Execute `P` across a modification sequence `α` starting from `(I, A)`. -/
def execProgram {σ_in σ_aux : Schema} {n : ℕ} (P : UpdateProgram σ_in σ_aux) :
    List (Modif σ_in n) → Struct σ_in n × Struct σ_aux n → Struct σ_in n × Struct σ_aux n
  | [], st => st
  | m :: ms, st => execProgram P ms (stepProgram P m st)

/-- A static relational database query over input schema `σ_in` of output arity `outArity`,
evaluated uniformly across all finite nonempty domains `Fin n` (`1 ≤ n`). -/
structure DynamicQuery where
  σ_in : Schema
  outArity : ℕ
  eval : ∀ n : ℕ, 1 ≤ n → Struct σ_in n → Tuple n outArity → Prop

/-- A query `Q` is maintainable in `Dyn(frag)` (§2, Definitions 2–3) if there exist a finite
auxiliary schema `σ_aux := Q.outArity :: extraAux` (with designated output predicate at index
`0`), an update program `P` in `frag`, and an arbitrary initialization mapping
`init : ∀ n, 1 ≤ n → Struct Q.σ_in n → Struct σ_aux n` such that after every modification
sequence `α` from every initial database `D`, auxiliary relation `0` matches `Q(α(D))`. -/
def MaintainsIn (frag : Fragment) (Q : DynamicQuery) : Prop :=
  ∃ (extraAux : Schema) (P : UpdateProgram Q.σ_in (Q.outArity :: extraAux))
    (init : ∀ n : ℕ, 1 ≤ n → Struct Q.σ_in n → Struct (Q.outArity :: extraAux) n),
    ProgramInFragment frag P ∧
    ∀ (n : ℕ) (hn : 1 ≤ n) (D : Struct Q.σ_in n) (α : List (Modif Q.σ_in n)),
      let (_, A_final) := execProgram P α (D, init n hn D)
      ∀ t : Tuple n Q.outArity,
        A_final ⟨0, Nat.zero_lt_succ _⟩ t ↔ Q.eval n hn (applyModifSeq α D) t

/--
**Open Problem (`arXiv:1704.01286v1`, Abstract & Sections 3, 6):**
Does at least one of the remaining separations among Fragments (1), (2), and (3) hold under
arbitrary initialization: `DynFO ≠ DynCQ¬` or `DynCQ¬ ≠ DynCQ`?
-/
def DynamicCQSeparation : Prop :=
  (MaintainsIn .fo ≠ MaintainsIn .existsNegCQ) ∨
  (MaintainsIn .existsNegCQ ≠ MaintainsIn .posCQ)

/-! ### Sanity Theorems -/

/-- Every quantifier-free positive atom conjunction is a literal conjunction. -/
theorem isPosAtomConj_imp_isLitConj {σ_in σ_aux : Schema} :
    ∀ {m : ℕ} {φ : FOFormula σ_in σ_aux m}, IsPosAtomConj φ → IsLitConj φ
  | _, .rel _ _, _ => trivial
  | _, .eq _ _, _ => trivial
  | _, .conj _ _, h => ⟨isPosAtomConj_imp_isLitConj h.1, isPosAtomConj_imp_isLitConj h.2⟩
  | _, .neg _, h => False.elim h
  | _, .disj _ _, h => False.elim h
  | _, .ex _, h => False.elim h
  | _, .all _, h => False.elim h

/-- Syntactic monotonicity: every `PosCQ` formula belongs to `ExistsNegCQ`. -/
theorem posCQ_imp_existsNegCQ {σ_in σ_aux : Schema} :
    ∀ {m : ℕ} {φ : FOFormula σ_in σ_aux m}, PosCQ φ → ExistsNegCQ φ := by
  intro m φ h
  induction φ with
  | rel _ _ => exact isPosAtomConj_imp_isLitConj h
  | eq _ _ => exact isPosAtomConj_imp_isLitConj h
  | neg _ _ => exact isPosAtomConj_imp_isLitConj h
  | conj _ _ _ _ => exact isPosAtomConj_imp_isLitConj h
  | disj _ _ _ _ => exact isPosAtomConj_imp_isLitConj h
  | ex _ ih => exact ih h
  | all _ _ => exact isPosAtomConj_imp_isLitConj h

/-- Syntactic monotonicity: every `ExistsNegCQ` formula belongs to `FO`. -/
theorem existsNegCQ_imp_fo {σ_in σ_aux : Schema} {m : ℕ} {φ : FOFormula σ_in σ_aux m}
    (_ : ExistsNegCQ φ) : InFragment .fo φ :=
  trivial

/-- Dynamic class inclusion `DynCQ ⊆ DynCQ¬`. -/
theorem maintainsIn_posCQ_subset_existsNegCQ (Q : DynamicQuery) :
    MaintainsIn .posCQ Q → MaintainsIn .existsNegCQ Q := by
  rintro ⟨extraAux, P, init, hfrag, hcorr⟩
  refine ⟨extraAux, P, init, ?_, hcorr⟩
  intro q r isIns
  exact posCQ_imp_existsNegCQ (hfrag q r isIns)

/-- Dynamic class inclusion `DynCQ¬ ⊆ DynFO`. -/
theorem maintainsIn_existsNegCQ_subset_fo (Q : DynamicQuery) :
    MaintainsIn .existsNegCQ Q → MaintainsIn .fo Q := by
  rintro ⟨extraAux, P, init, _, hcorr⟩
  exact ⟨extraAux, P, init, fun _ _ _ => trivial, hcorr⟩

/-- Input schema `[1]` with a single unary relation `U`. -/
abbrev unarySchema : Schema := [1]

/-- The 0-ary query `∃ x, U(x)` asking whether unary relation `U` is non-empty. -/
def unaryNonEmptyQuery : DynamicQuery where
  σ_in := unarySchema
  outArity := 0
  eval n _ D _ := ∃ x : Fin n, D ⟨0, by decide⟩ (fun _ => x)

/-- Concrete `ExistsNegCQ` (`DynCQ¬`) update program maintaining `∃ x, U(x)` with no extra
auxiliary relations (`extraAux = []`): insertion yields `∃ x, x = x`, deletion yields
`∃ x, U(x) ∧ x ≠ a`. -/
def unaryProg : UpdateProgram unarySchema [0] where
  upd q r isIns :=
    have har : 1 < (unarySchema[r.val]'r.isLt) + ([0][q.val]'q.isLt) + 1 := by
      rcases r with ⟨_ | mr, hr⟩
      · rcases q with ⟨_ | mq, hq⟩
        · exact Nat.lt_succ_self 1
        · simp at hq
      · simp at hr
    match isIns with
    | true =>
        .ex (.eq ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩)
    | false =>
        .ex (.conj
          (.rel (.inp r) (fun _ => ⟨0, Nat.zero_lt_succ _⟩))
          (.neg (.eq ⟨0, Nat.zero_lt_succ _⟩ ⟨1, har⟩)))

private theorem unaryStep_ok (n : ℕ) (hn : 1 ≤ n) (m : Modif unarySchema n)
    (I : Struct unarySchema n) (A : Struct [0] n) (t : Tuple n 0) :
    (stepProgram unaryProg m (I, A)).2 ⟨0, Nat.zero_lt_succ 0⟩ t ↔
      ∃ x : Fin n, applyModif m I ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => x) := by
  cases m with
  | ins r a =>
      rcases r with ⟨_ | mr, hr⟩
      · change (evalFO I A (appendTuple a t) (unaryProg.upd ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, hr⟩ true)) ↔
          ∃ x : Fin n, applyModif (Modif.ins ⟨0, hr⟩ a) I ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => x)
        dsimp only [unaryProg, applyModif, evalFO, finCons]
        constructor
        · intro _
          refine ⟨a ⟨0, Nat.zero_lt_succ 0⟩, Or.inr ⟨rfl, heq_of_eq (funext fun i => ?_)⟩⟩
          have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          subst hi
          rfl
        · intro _
          exact ⟨⟨0, hn⟩, rfl⟩
      · simp at hr
  | del r a =>
      rcases r with ⟨_ | mr, hr⟩
      · change (evalFO I A (appendTuple a t) (unaryProg.upd ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, hr⟩ false)) ↔
          ∃ x : Fin n, applyModif (Modif.del ⟨0, hr⟩ a) I ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => x)
        dsimp only [unaryProg, applyModif, evalFO, evalRel, finCons, appendTuple]
        constructor
        · rintro ⟨x, hx1, hx2⟩
          refine ⟨x, hx1, ?_⟩
          rintro ⟨_, hheq⟩
          apply hx2
          split
          · have hfun : (fun _ : Fin (unarySchema[0]) => x) = a := eq_of_heq hheq
            exact congrFun hfun ⟨0, Nat.zero_lt_succ 0⟩
          · next h => exact absurd (Nat.zero_lt_succ 0) h
        · rintro ⟨x, hx1, hx2⟩
          refine ⟨x, hx1, ?_⟩
          intro hxeq
          apply hx2
          refine ⟨rfl, heq_of_eq (funext fun i => ?_)⟩
          have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          subst hi
          split at hxeq
          · exact hxeq
          · next h => exact absurd (Nat.zero_lt_succ 0) h
      · simp at hr

private theorem unary_exec_ok (n : ℕ) (hn : 1 ≤ n) :
    ∀ (α : List (Modif unarySchema n)) (I : Struct unarySchema n) (A : Struct [0] n),
      (∀ t : Tuple n 0, A ⟨0, Nat.zero_lt_succ 0⟩ t ↔ ∃ x : Fin n, I ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => x)) →
      ∀ t : Tuple n 0,
        (execProgram unaryProg α (I, A)).2 ⟨0, Nat.zero_lt_succ 0⟩ t ↔
          ∃ x : Fin n, applyModifSeq α I ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => x)
  | [], _, _, hA, t => hA t
  | m :: ms, I, A, _, t => by
      dsimp only [execProgram, applyModifSeq]
      exact unary_exec_ok n hn ms (applyModif m I) (stepProgram unaryProg m (I, A)).2
        (fun t' => unaryStep_ok n hn m I A t') t

/-- Sanity theorem: the non-empty unary set query `∃ x, U(x)` is maintainable in `DynCQ¬`
(`MaintainsIn .existsNegCQ`) and hence in `DynFO`. -/
theorem unaryNonEmptyQuery_in_existsNegCQ : MaintainsIn .existsNegCQ unaryNonEmptyQuery := by
  refine ⟨[], unaryProg, (fun n _ D _ _ => ∃ x : Fin n, D ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => x)), ?_, ?_⟩
  · intro q r isIns
    rcases q with ⟨_ | mq, hq⟩
    · rcases r with ⟨_ | mr, hr⟩
      · cases isIns
        · exact ⟨trivial, trivial⟩
        · exact trivial
      · dsimp [unaryNonEmptyQuery, unarySchema] at hr; omega
    · simp at hq
  · intro n hn D α t
    exact unary_exec_ok n hn α D (fun _ _ => ∃ x : Fin n, D ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => x))
      (fun _ => Iff.rfl) t

end DriveCurated.Batch221.DB955
