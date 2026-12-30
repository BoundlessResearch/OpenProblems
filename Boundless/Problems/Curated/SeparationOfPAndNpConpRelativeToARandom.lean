import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum

/-!
# TC1097: Separation of P and NP ∩ coNP Relative to a Random Oracle

Primary source:
  John M. Hitchcock, Adewale Sekoni, and Hadi Shafei,
  "Random Permutations in Computational Complexity",
  50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025),
  LIPIcs Vol. 345, pp. 58:1-58:17; arXiv:2511.08786v1 [cs.CC] (November 11, 2025).
  (Note: restored first author John M. Hitchcock, omitted in the original batch metadata.)
  URL: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2025.58
  URL: https://arxiv.org/abs/2511.08786

Verbatim open quote (Abstract):
  "Whether P^A = NP^A \cap coNP^A holds relative to a random oracle A remains open."

Formalization notes:
  - Cantor space `ℕ → Bool` is equipped with the infinite i.i.d. fair-coin product probability
    measure `cantorMeasure := MeasureTheory.Measure.infinitePi (fun _ => coinMeasure)` via
    `ProbabilityTheory.bernoulliMeasure`.
  - `queryEquiv : List Bool ≃ ℕ` gives an explicit computable bijective base-2 encoding of
    binary query strings, mapping `ω : ℕ → Bool` to `oracleOf ω : List Bool → Bool`.
  - `OracleTable q` models a genuine finite-state two-tape Oracle Turing machine (work tape +
    query tape over `Option Bool`, finite control state `Fin (q + 1)`, local single-step
    transitions, and oracle invocation `.askOracle` reading `A (extractQuery query)` and resetting
    the query tape).
  - `InPOracle`, `InNPOracle`, and `InCoNPOracle` are defined uniformly from `runOracleTM` within
    polynomial fuel `polyBound c k x.length = c * (x.length + 1) ^ k`.
  - `BennettGillRandomOracle` states the classical Bennett-Gill (1981) conjecture in its
    almost-everywhere separation polarity (`∀ᵐ ω ∂cantorMeasure, P^{oracleOf ω} ≠ NP^{oracleOf ω} ∩ coNP^{oracleOf ω}`);
    by Kolmogorov's 0-1 law, its truth value vs. its negation (`P^A = NP^A ∩ coNP^A` a.s.) is open.
  - Sanity theorems prove `queryEquiv` round-trip correctness (`decodeQuery_encodeQuery`,
    `encodeQuery_decodeQuery`), `empty_in_POracle`, `inPOracle_subset_inNPOracle`, and
    `inPOracle_subset_inCoNPOracle`.
-/

namespace DriveCurated.Batch210.TC1097

/-! ### Computable Bijection `List Bool ≃ ℕ` and Random-Oracle Measure Space -/

/-- Bijective base-2 encoding of binary strings into `ℕ` (`[] ↦ 0`, `false :: bs ↦ 2 * n + 1`,
`true :: bs ↦ 2 * n + 2`). -/
def encodeQuery : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * encodeQuery bs + (if b then 2 else 1)

/-- Inverse of `encodeQuery`, decoding `ℕ` back to a unique binary query string. -/
def decodeQuery : ℕ → List Bool
  | 0 => []
  | n + 1 => (if n % 2 = 1 then true else false) :: decodeQuery (n / 2)
decreasing_by omega

theorem decodeQuery_encodeQuery (xs : List Bool) : decodeQuery (encodeQuery xs) = xs := by
  induction xs with
  | nil => simp [encodeQuery, decodeQuery]
  | cons b bs ih =>
      cases b
      · have he : encodeQuery (false :: bs) = 2 * encodeQuery bs + 1 := rfl
        rw [he, decodeQuery]
        have hdiv : (2 * encodeQuery bs) / 2 = encodeQuery bs := by omega
        simp [hdiv, ih]
      · have he : encodeQuery (true :: bs) = (2 * encodeQuery bs + 1) + 1 := rfl
        rw [he, decodeQuery]
        have hmod : (2 * encodeQuery bs + 1) % 2 = 1 := by omega
        have hdiv : (2 * encodeQuery bs + 1) / 2 = encodeQuery bs := by omega
        simp [hmod, hdiv, ih]

theorem encodeQuery_decodeQuery (n : ℕ) : encodeQuery (decodeQuery n) = n := by
  refine Nat.strong_induction_on n fun n ih => ?_
  cases n with
  | zero => simp [decodeQuery, encodeQuery]
  | succ m =>
      have ihm : encodeQuery (decodeQuery (m / 2)) = m / 2 := ih (m / 2) (by omega)
      by_cases hmod : m % 2 = 1
      · rw [decodeQuery]
        simp [hmod, encodeQuery, ihm]
        omega
      · rw [decodeQuery]
        simp [hmod, encodeQuery, ihm]
        omega

/-- Explicit computable equivalence between binary query strings and natural numbers. -/
def queryEquiv : List Bool ≃ ℕ where
  toFun := encodeQuery
  invFun := decodeQuery
  left_inv := decodeQuery_encodeQuery
  right_inv := encodeQuery_decodeQuery

/-- Fair-coin probability measure on `Bool` (`1/2` on `true`, `1/2` on `false`). -/
noncomputable def coinMeasure : MeasureTheory.Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance isProbabilityMeasure_coinMeasure : MeasureTheory.IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure
  infer_instance

/-- Standard fair-coin Cantor product measure on infinite binary sequences `ℕ → Bool`. -/
noncomputable def cantorMeasure : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ => coinMeasure)

instance isProbabilityMeasure_cantorMeasure : MeasureTheory.IsProbabilityMeasure cantorMeasure := by
  unfold cantorMeasure
  infer_instance

/-- Oracle predicate `List Bool → Bool` associated with a Cantor-space point `ω : ℕ → Bool`. -/
def oracleOf (ω : ℕ → Bool) : List Bool → Bool :=
  fun q => ω (queryEquiv q)

/-! ### Finite-State Two-Tape Oracle Turing Machines -/

/-- Languages over `{false, true}*`. -/
abbrev Language := List Bool → Prop

/-- An oracle is a total Boolean function on binary strings. -/
abbrev Oracle := List Bool → Bool

/-- Tape cell alphabet (`none` represents blank). -/
abbrev Cell := Option Bool

/-- Two-way infinite tape represented by cells left of the head (nearest first) and from the head
onward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the symbol currently under the tape head (`none` if blank). -/
def readHead (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the head and shift one cell left or right. -/
def moveTape (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else
    let c := match t.left with
      | [] => none
      | a :: _ => a
    ⟨t.left.tail, c :: write :: t.right.tail⟩

/-- Initial work tape holding input `x` with the head on its first symbol. -/
def initTape (x : List Bool) : Tape :=
  ⟨[], x.map some⟩

/-- Extract the written Boolean query string from the query tape. -/
def extractQuery (t : Tape) : List Bool :=
  (t.left.reverse ++ t.right).filterMap id

/-- Instruction of a two-tape Oracle Turing machine with `q + 1` control states. -/
inductive OracleInstr (q : ℕ) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (workWrite : Cell) (workRight : Bool)
      (queryWrite : Cell) (queryRight : Bool)
  | askOracle (ifTrue ifFalse : Fin (q + 1))

/-- Uniform finite-state transition table reading control state, work-tape cell, query-tape cell,
and one nondeterministic choice bit. -/
abbrev OracleTable (q : ℕ) :=
  Fin (q + 1) → Cell → Cell → Bool → OracleInstr q

/-- Execute an `OracleTable` with oracle `A`, choice stream `choose`, and step budget `fuel`,
returning `none` if fuel is exhausted before halting. -/
def runOracleTM {q : ℕ} (M : OracleTable q) (A : Oracle) (choose : ℕ → Bool) :
    ℕ → Fin (q + 1) → Tape → Tape → Option Bool
  | 0, _, _, _ => none
  | fuel + 1, st, work, query =>
      match M st (readHead work) (readHead query) (choose fuel) with
      | .accept => some true
      | .reject => some false
      | .step next ww wr qw qr =>
          runOracleTM M A choose fuel next (moveTape work ww wr) (moveTape query qw qr)
      | .askOracle ifTrue ifFalse =>
          let next := if A (extractQuery query) then ifTrue else ifFalse
          runOracleTM M A choose fuel next work ⟨[], []⟩

/-- Standard polynomial time bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : ℕ) : ℕ := c * (n + 1) ^ k

/-- Relativized `P^A`: languages decided by a deterministic polynomial-time two-tape Oracle TM. -/
def InPOracle (A : Oracle) (L : Language) : Prop :=
  ∃ (q c k : ℕ) (M : OracleTable q),
    ∀ x : List Bool,
      (L x → runOracleTM M A (fun _ => false) (polyBound c k x.length) 0
        (initTape x) ⟨[], []⟩ = some true) ∧
      (¬ L x → runOracleTM M A (fun _ => false) (polyBound c k x.length) 0
        (initTape x) ⟨[], []⟩ = some false)

/-- Relativized `NP^A`: languages accepted by a nondeterministic polynomial-time two-tape
Oracle TM. -/
def InNPOracle (A : Oracle) (L : Language) : Prop :=
  ∃ (q c k : ℕ) (M : OracleTable q),
    ∀ x : List Bool,
      L x ↔ ∃ choices : ℕ → Bool,
        runOracleTM M A choices (polyBound c k x.length) 0 (initTape x) ⟨[], []⟩ = some true

/-- Relativized `coNP^A`: languages whose complement belongs to `NP^A`. -/
def InCoNPOracle (A : Oracle) (L : Language) : Prop :=
  InNPOracle A (fun x => ¬ L x)

/-- Oracle separation predicate `P^A ≠ NP^A ∩ coNP^A`. -/
def RelativizedPSeparatesNPInterCoNP (A : Oracle) : Prop :=
  ∃ L : Language, InNPOracle A L ∧ InCoNPOracle A L ∧ ¬ InPOracle A L

/--
**Bennett–Gill Random Oracle Problem** (Bennett & Gill 1981; Hitchcock, Sekoni, and Shafei,
`LIPIcs.MFCS.2025.58` / `arXiv:2511.08786`):
Does `P^A ≠ NP^A ∩ coNP^A` hold with probability `1` relative to a fair-coin random oracle `A`?
(Stated in the Bennett–Gill separation polarity `∀ᵐ ω ∂cantorMeasure, P^{oracleOf ω} ≠ NP^{oracleOf ω} ∩ coNP^{oracleOf ω}`;
by Kolmogorov's 0-1 law, whether this measure-1 separation or its measure-1 equality negation
holds remains open.)
-/
def BennettGillRandomOracle : Prop :=
  ∀ᵐ ω ∂cantorMeasure, RelativizedPSeparatesNPInterCoNP (oracleOf ω)

/-! ### Sanity Theorems -/

/-- Sanity check 1: the empty language belongs to `P^A` for every oracle `A`. -/
theorem empty_in_POracle (A : Oracle) : InPOracle A (fun _ => False) := by
  refine ⟨0, 1, 0, fun _ _ _ _ => .reject, fun x => ⟨fun h => False.elim h, fun _ => rfl⟩⟩

private theorem runOracleTM_det_eq {q : ℕ} (M : OracleTable q) (A : Oracle) (choices : ℕ → Bool) :
    ∀ (fuel : ℕ) (st : Fin (q + 1)) (work query : Tape),
      runOracleTM (fun s cw cq _ => M s cw cq false) A choices fuel st work query =
        runOracleTM M A (fun _ => false) fuel st work query
  | 0, _, _, _ => rfl
  | fuel + 1, st, work, query => by
      dsimp only [runOracleTM]
      cases h : M st (readHead work) (readHead query) false with
      | accept => rfl
      | reject => rfl
      | step next ww wr qw qr =>
          exact runOracleTM_det_eq M A choices fuel next
            (moveTape work ww wr) (moveTape query qw qr)
      | askOracle ifTrue ifFalse =>
          exact runOracleTM_det_eq M A choices fuel
            (if A (extractQuery query) then ifTrue else ifFalse) work ⟨[], []⟩

/-- Sanity check 2: `P^A ⊆ NP^A` for every oracle `A`. -/
theorem inPOracle_subset_inNPOracle {A : Oracle} {L : Language} (h : InPOracle A L) :
    InNPOracle A L := by
  rcases h with ⟨q, c, k, M, hM⟩
  refine ⟨q, c, k, fun s cw cq _ => M s cw cq false, fun x => ?_⟩
  constructor
  · intro hLx
    refine ⟨fun _ => false, ?_⟩
    rw [runOracleTM_det_eq]
    exact (hM x).1 hLx
  · rintro ⟨choices, hrun⟩
    rw [runOracleTM_det_eq] at hrun
    by_contra hnLx
    have hfalse := (hM x).2 hnLx
    rw [hfalse] at hrun
    cases hrun

private def flipOracleInstr {q : ℕ} : OracleInstr q → OracleInstr q
  | .accept => .reject
  | .reject => .accept
  | .step next ww wr qw qr => .step next ww wr qw qr
  | .askOracle ifTrue ifFalse => .askOracle ifTrue ifFalse

private def flipOracleTable {q : ℕ} (M : OracleTable q) : OracleTable q :=
  fun s cw cq b => flipOracleInstr (M s cw cq b)

private theorem runOracleTM_flip {q : ℕ} (M : OracleTable q) (A : Oracle) (choose : ℕ → Bool) :
    ∀ (fuel : ℕ) (st : Fin (q + 1)) (work query : Tape),
      runOracleTM (flipOracleTable M) A choose fuel st work query =
        (runOracleTM M A choose fuel st work query).map (fun b => !b)
  | 0, _, _, _ => rfl
  | fuel + 1, st, work, query => by
      dsimp only [runOracleTM, flipOracleTable]
      cases h : M st (readHead work) (readHead query) (choose fuel) with
      | accept => rfl
      | reject => rfl
      | step next ww wr qw qr =>
          dsimp only [flipOracleInstr]
          exact runOracleTM_flip M A choose fuel next
            (moveTape work ww wr) (moveTape query qw qr)
      | askOracle ifTrue ifFalse =>
          dsimp only [flipOracleInstr]
          exact runOracleTM_flip M A choose fuel
            (if A (extractQuery query) then ifTrue else ifFalse) work ⟨[], []⟩

/-- Sanity check 3: `P^A ⊆ coNP^A` for every oracle `A`. -/
theorem inPOracle_subset_inCoNPOracle {A : Oracle} {L : Language} (h : InPOracle A L) :
    InCoNPOracle A L := by
  rcases h with ⟨q, c, k, M, hM⟩
  refine inPOracle_subset_inNPOracle ⟨q, c, k, flipOracleTable M, fun x => ?_⟩
  constructor
  · intro hnLx
    rw [runOracleTM_flip, (hM x).2 hnLx]
    rfl
  · intro hnnLx
    rw [runOracleTM_flip, (hM x).1 (Classical.not_not.mp hnnLx)]
    rfl

end DriveCurated.Batch210.TC1097
