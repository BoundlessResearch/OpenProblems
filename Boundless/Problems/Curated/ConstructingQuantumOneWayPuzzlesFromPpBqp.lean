import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SC1329: Constructing Quantum One-Way Puzzles from PP ≠ BQP

Primary source:
  Taiga Hiroka, Min-Hsiu Hsieh, and Tomoyuki Morimae,
  "Hardness of Quantum Distribution Learning and Quantum Cryptography",
  arXiv:2507.01292v1 [quant-ph] (July 2, 2025), Abstract, Section 1, and Definition 2.15.
  URL: https://arxiv.org/abs/2507.01292

Related 2026 literature:
  - Atul Mantri, "EFI Pairs Without One-Way Puzzles: Oracle Separations from Communication
    Complexity", arXiv:2609.11901v1 (September 10, 2026).
  - Morteza Saberikamarposhti, "Quantum Meta-Complexity Is All You Need: Characterizing One-Way
    Puzzles via Time-Bounded Kolmogorov Complexity", arXiv:2609.02687v1 (September 2, 2026).

Verbatim open quote (Abstract & Section 1):
  "The existence of OWPuzzs implies PP != BQP [Cavalar, Goldin, Gray, Hall, Liu, and
  Pelecanos 2025], while the converse remains an open question."
  "Can OWPuzzs be constructed solely from PP != BQP?"

Formalization notes:
  - `InPP` (`PP : Language → Prop`) models unbounded-error probabilistic polynomial time using a
    standalone deterministic Turing machine over `(x, coins)` accepting iff `2 * count > 2 ^ rLen`.
  - Uniform `QPTMachine`s generate `{H, T, CNOT}` quantum circuits over `(Fin N → Bool) → ℂ` via a
    polynomial-time two-tape deterministic transducer TM, initialized in `|0^N⟩` and measured in
    the computational basis under the exact Born distribution (`InBQP`, `BQP`).
  - `ExistsOneWayPuzzle` encodes Definition 2.15 of `arXiv:2507.01292`: a uniform QPT sampler
    `Samp(1^n) -> (ans, puzz)` and an unbounded `[0, 1]`-valued verifier `Vrfy` satisfying
    `1 - n^(-d) ≤ expectedCorrect Samp Vrfy n` and `expectedAdvSuccess Samp Vrfy Adv n ≤ n^(-d)`
    for every `d : ℕ` and every uniform QPT adversary `Adv`.
  - Sanity theorems prove `{H, T, CNOT}` unitarity, the `H` involution `apply1Q_gateH_involution`,
    circuit norm conservation `applyCircuit_preserves_normSq`, `initZeroState_normSq`,
    `empty_in_PP`, and `empty_in_BQP`.
-/

namespace DriveCurated.Batch142.SC1329

/-! ### Standalone Deterministic Turing Machine and `PP` -/

/-- Languages over `{false, true}*`. -/
abbrev Language := List Bool → Prop

/-- Work-tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape represented by cells left of the head and from the head onward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the cell under the tape head (`none` if blank). -/
def readHead (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the head and move one cell left or right. -/
def moveTape (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else
    let c := match t.left with
      | [] => none
      | a :: _ => a
    ⟨t.left.tail, c :: write :: t.right.tail⟩

/-- Instruction of a deterministic two-tape transducer TM with `q + 1` control states. -/
inductive Instruction (q : ℕ) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool) (emit : Option Bool)

/-- Deterministic transition table. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Instruction q

/-- Initial tape holding input `x`. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Boolean acceptance execution of a DTM with step budget `fuel`. -/
def runDTMBool {q : ℕ} (M : Table q) : ℕ → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, st, work =>
      match M st (readHead work) with
      | .accept => true
      | .reject => false
      | .step next write dir _ => runDTMBool M fuel next (moveTape work write dir)

/-- Transducer execution returning emitted output bits on `.accept`. -/
def runDTMOut {q : ℕ} (M : Table q) :
    ℕ → Fin (q + 1) → Tape → List Bool → Option (List Bool)
  | 0, _, _, _ => none
  | fuel + 1, st, work, outRev =>
      match M st (readHead work) with
      | .accept => some outRev.reverse
      | .reject => none
      | .step next write dir emit =>
          let outRev' := match emit with
            | none => outRev
            | some b => b :: outRev
          runDTMOut M fuel next (moveTape work write dir) outRev'

/-- Run `M` from state `0` on `initTape x` with empty output tape. -/
def runDTM {q : ℕ} (M : Table q) (fuel : ℕ) (x : List Bool) : Option (List Bool) :=
  runDTMOut M fuel 0 (initTape x) []

/-- Standard polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : ℕ) : ℕ := c * (n + 1) ^ k

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary security parameter `1^n`. -/
def unary (n : ℕ) : List Bool := List.replicate n true

/-- Unbounded-error probabilistic polynomial time (`PP`): `L x` holds iff strictly more than
half of the `rLen = poly(|x|)` random coin strings lead `M(x, coins)` to accept in poly time. -/
def InPP (L : Language) : Prop :=
  ∃ (q cR kR cT kT : ℕ) (M : Table q),
    1 ≤ cR ∧ 1 ≤ cT ∧
    ∀ x : List Bool,
      let rLen := polyBound cR kR x.length
      let count := (Finset.univ.filter fun r : Fin rLen → Bool =>
        let inp := pair x ((List.finRange rLen).map r)
        runDTMBool M (polyBound cT kT inp.length) 0 (initTape inp) = true).card
      L x ↔ 2 * count > 2 ^ rLen

/-- Complexity class `PP`. -/
def PP : Language → Prop := InPP

/-! ### Prefix-Free Binary Encoding and Circuit Decoding -/

/-- Little-endian binary encoding without trailing zeros (`binary 0 = []`). -/
def binary : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Decode a little-endian binary bitstring back to `ℕ`. -/
def ofBinary : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBinary bs

/-- Decode a unary prefix `1^len 0` from the front of a bitstring. -/
def decodeUnaryPrefixAux (acc : ℕ) : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (acc, rest)
  | true :: rest => decodeUnaryPrefixAux (acc + 1) rest

/-- Decode one prefix-free natural number encoded as `1^{|bin k|} 0 (bin k)`. -/
def decodeBinNat (bits : List Bool) : Option (ℕ × List Bool) :=
  match decodeUnaryPrefixAux 0 bits with
  | none => none
  | some (len, rest) =>
      if len ≤ rest.length then some (ofBinary (rest.take len), rest.drop len)
      else none

/-- Split a delimited bitstring `(ans, puzz)` where each bit of `ans` is prefixed by `true`
and terminated by `false :: _ :: puzz`. -/
def splitDelimitedAux (accRev : List Bool) : List Bool → List Bool × List Bool
  | true :: b :: rest => splitDelimitedAux (b :: accRev) rest
  | false :: _ :: rest => (accRev.reverse, rest)
  | rest => (accRev.reverse, rest)

/-- Decode a classical pair `(ans, puzz)` from a measurement bitstring. -/
def splitDelimited (bits : List Bool) : List Bool × List Bool :=
  splitDelimitedAux [] bits

/-- Decode a single output string `ans'` from an adversary's measurement bitstring. -/
def takeDelimited (bits : List Bool) : List Bool :=
  (splitDelimited bits).1

/-! ### Quantum Circuits Over `{H, T, CNOT}` and Uniform QPT Machines -/

def boolToFin2 : Bool → Fin 2
  | false => 0
  | true => 1

def fin2ToBool : Fin 2 → Bool
  | 0 => false
  | _ => true

private theorem boolToFin2_fin2ToBool (a : Fin 2) : boolToFin2 (fin2ToBool a) = a := by
  revert a
  decide

private theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  revert b
  decide

def pairToFin4 : Bool × Bool → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

def fin4ToPair : Fin 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | 3 => (true, true)

private theorem pairToFin4_fin4ToPair (a : Fin 4) : pairToFin4 (fin4ToPair a) = a := by
  revert a
  decide

private theorem fin4ToPair_pairToFin4 (p : Bool × Bool) : fin4ToPair (pairToFin4 p) = p := by
  revert p
  decide

/-- Factor `Fin N → Bool` into background wires and a single target wire `q`. -/
def split1Equiv {N : ℕ} (q : Fin N) :
    (Fin N → Bool) ≃ (({ i : Fin N // i ≠ q } → Bool) × Fin 2) where
  toFun x := (fun i => x i.1, boolToFin2 (x q))
  invFun p i := if h : i = q then fin2ToBool p.2 else p.1 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : i = q
    · subst h
      simp [fin2ToBool_boolToFin2]
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, hi⟩
      simp [hi]
    · simp [boolToFin2_fin2ToBool]

/-- Factor `Fin N → Bool` into background wires and two distinct target wires `(q₁, q₂)`. -/
def split2Equiv {N : ℕ} {q₁ q₂ : Fin N} (hq : q₁ ≠ q₂) :
    (Fin N → Bool) ≃ (({ i : Fin N // i ≠ q₁ ∧ i ≠ q₂ } → Bool) × Fin 4) where
  toFun x := (fun i => x i.1, pairToFin4 (x q₁, x q₂))
  invFun p i :=
    if h₁ : i = q₁ then (fin4ToPair p.2).1
    else if h₂ : i = q₂ then (fin4ToPair p.2).2
    else p.1 ⟨i, ⟨h₁, h₂⟩⟩
  left_inv x := by
    funext i
    by_cases h₁ : i = q₁
    · subst h₁
      simp [fin4ToPair_pairToFin4]
    · by_cases h₂ : i = q₂
      · subst h₂
        simp [hq.symm, fin4ToPair_pairToFin4]
      · simp [h₁, h₂]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, hi⟩
      simp [hi.1, hi.2]
    · simp [hq.symm, pairToFin4_fin4ToPair]

/-- Real inverse square root `1 / √2`. -/
noncomputable def invSqrt2 : ℝ := 1 / Real.sqrt 2

/-- Single-qubit Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def gateHMat : Fin 2 → Fin 2 → ℂ
  | 0, 0 => (invSqrt2 : ℂ)
  | 0, 1 => (invSqrt2 : ℂ)
  | 1, 0 => (invSqrt2 : ℂ)
  | 1, 1 => -(invSqrt2 : ℂ)

/-- Single-qubit `T` phase gate matrix `diag(1, exp(iπ/4)) = diag(1, (1 + i)/√2)`. -/
noncomputable def gateTMat : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => (invSqrt2 : ℂ) * (1 + Complex.I)

/-- Basis permutation corresponding to `CNOT`. -/
def cnotPerm : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2

/-- Two-qubit `CNOT` unitary matrix. -/
def gateCNOTMat (i j : Fin 4) : ℂ :=
  if i = cnotPerm j then 1 else 0

/-- Gates from `{H, T, CNOT}` on `N` qubits. -/
inductive QGate (N : ℕ) where
  | H (q : Fin N)
  | T (q : Fin N)
  | CNOT (ctrl tgt : Fin N) (hne : ctrl ≠ tgt)

/-- A quantum circuit over `{H, T, CNOT}` on `N` qubits. -/
abbrev QCircuit (N : ℕ) := List (QGate N)

/-- Apply a 1-qubit gate `U` on wire `q` of an `N`-qubit statevector `ψ`. -/
def apply1Q (U : Fin 2 → Fin 2 → ℂ) {N : ℕ} (q : Fin N)
    (ψ : (Fin N → Bool) → ℂ) : (Fin N → Bool) → ℂ :=
  fun x => ∑ a : Fin 2, U (boolToFin2 (x q)) a * ψ (Function.update x q (fin2ToBool a))

/-- Apply a 2-qubit gate `U` on distinct wires `(q₁, q₂)` of an `N`-qubit statevector `ψ`. -/
def apply2Q (U : Fin 4 → Fin 4 → ℂ) {N : ℕ} (q₁ q₂ : Fin N)
    (ψ : (Fin N → Bool) → ℂ) : (Fin N → Bool) → ℂ :=
  fun x =>
    ∑ a : Fin 4,
      U (pairToFin4 (x q₁, x q₂)) a *
        ψ (Function.update (Function.update x q₁ (fin4ToPair a).1) q₂ (fin4ToPair a).2)

/-- Execute a single `{H, T, CNOT}` gate on `ψ`. -/
noncomputable def applyGate {N : ℕ} :
    QGate N → ((Fin N → Bool) → ℂ) → ((Fin N → Bool) → ℂ)
  | .H q, ψ => apply1Q gateHMat q ψ
  | .T q, ψ => apply1Q gateTMat q ψ
  | .CNOT ctrl tgt _, ψ => apply2Q gateCNOTMat ctrl tgt ψ

/-- Execute a quantum circuit sequentially on `ψ`. -/
noncomputable def applyCircuit {N : ℕ} (C : QCircuit N)
    (ψ : (Fin N → Bool) → ℂ) : (Fin N → Bool) → ℂ :=
  C.foldl (fun acc g => applyGate g acc) ψ

/-- Initial all-zero state `|0^N⟩` on `N` qubits. -/
def initZeroState (N : ℕ) : (Fin N → Bool) → ℂ :=
  fun z => if ∀ i : Fin N, z i = false then 1 else 0

/-- Bounded-fuel decoder for `{H, T, CNOT}` gate lists on `N` qubits. -/
def decodeGatesAux (N : ℕ) : ℕ → List Bool → Option (QCircuit N)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, false :: false :: rest =>
      match decodeBinNat rest with
      | some (q, rest') =>
          if hq : q < N then
            match decodeGatesAux N fuel rest' with
            | some gs => some (.H ⟨q, hq⟩ :: gs)
            | none => none
          else none
      | none => none
  | fuel + 1, false :: true :: rest =>
      match decodeBinNat rest with
      | some (q, rest') =>
          if hq : q < N then
            match decodeGatesAux N fuel rest' with
            | some gs => some (.T ⟨q, hq⟩ :: gs)
            | none => none
          else none
      | none => none
  | fuel + 1, true :: false :: rest =>
      match decodeBinNat rest with
      | some (q1, rest1) =>
          match decodeBinNat rest1 with
          | some (q2, rest2) =>
              if h1 : q1 < N then
                if h2 : q2 < N then
                  if hne : q1 ≠ q2 then
                    match decodeGatesAux N fuel rest2 with
                    | some gs => some (.CNOT ⟨q1, h1⟩ ⟨q2, h2⟩ (fun h => hne (congrArg Fin.val h)) :: gs)
                    | none => none
                  else none
                else none
              else none
          | none => none
      | none => none
  | _ + 1, _ => none

/-- Decode `(N, C)` with `1 ≤ N` from the output bitstring of a uniform circuit-synthesizing TM. -/
def decodeCircuit (bits : List Bool) : Option (Σ N : ℕ, QCircuit N) :=
  match decodeBinNat bits with
  | some (N, rest) =>
      if 1 ≤ N then
        match decodeGatesAux N rest.length rest with
        | some C => some ⟨N, C⟩
        | none => none
      else none
  | none => none

/-- Uniform quantum polynomial-time (`QPT`) machine specification: a deterministic Turing machine
synthesizing a polynomial-size `{H, T, CNOT}` quantum circuit for each input `x`. -/
structure QPTMachine where
  numStates : ℕ
  genTM : Table numStates
  cT : ℕ
  kT : ℕ
  cG : ℕ
  kG : ℕ
  hCT : 1 ≤ cT
  hCG : 1 ≤ cG

/-- Run `Q`'s circuit-generation TM on classical input `x` and decode the synthesized circuit. -/
def runQPTCirc (Q : QPTMachine) (x : List Bool) : Option (Σ N : ℕ, QCircuit N) :=
  match runDTM Q.genTM (polyBound Q.cT Q.kT x.length) x with
  | none => none
  | some out => decodeCircuit out

/-- `Q` is a valid uniform QPT algorithm iff on every classical input `x`, `genTM` halts in
`polyBound cT kT |x|` steps and outputs a valid `{H, T, CNOT}` circuit on `1 ≤ N ≤ poly(|x|)`
qubits with at most `poly(|x|)` gates. -/
def IsValidQPT (Q : QPTMachine) : Prop :=
  ∀ x : List Bool, ∃ (N : ℕ) (C : QCircuit N),
    runQPTCirc Q x = some ⟨N, C⟩ ∧
    1 ≤ N ∧
    N ≤ polyBound Q.cG Q.kG x.length ∧
    C.length ≤ polyBound Q.cG Q.kG x.length

/-- Acceptance probability (first qubit measured as `true`) of running `C` on `|0^N⟩`. -/
noncomputable def qptAcceptProb (N : ℕ) (hN : 1 ≤ N) (C : QCircuit N) : ℝ :=
  ∑ z : Fin N → Bool,
    if z ⟨0, hN⟩ = true then Complex.normSq (applyCircuit C (initZeroState N) z) else 0

/-- Bounded-error quantum polynomial time (`BQP`). -/
def InBQP (L : Language) : Prop :=
  ∃ Q : QPTMachine, IsValidQPT Q ∧
    ∀ x : List Bool,
      ∃ (N : ℕ) (hN : 1 ≤ N) (C : QCircuit N),
        runQPTCirc Q x = some ⟨N, C⟩ ∧
        (L x → qptAcceptProb N hN C ≥ (2 : ℝ) / 3) ∧
        (¬ L x → qptAcceptProb N hN C ≤ (1 : ℝ) / 3)

/-- Complexity class `BQP`. -/
def BQP : Language → Prop := InBQP

/-! ### Quantum One-Way Puzzles (Hiroka, Hsieh, and Morimae 2025, Definition 2.15) -/

/-- Expected verification acceptance probability for honest sampler `(ans, puzz) ← Samp(1^n)`. -/
noncomputable def expectedCorrect (Samp : QPTMachine) (Vrfy : List Bool → List Bool → ℝ)
    (n : ℕ) : ℝ :=
  match runQPTCirc Samp (unary n) with
  | none => 0
  | some ⟨N, C⟩ =>
      let ψ := applyCircuit C (initZeroState N)
      ∑ z : Fin N → Bool,
        let (ans, puzz) := splitDelimited ((List.finRange N).map z)
        Complex.normSq (ψ z) * Vrfy ans puzz

/-- Expected verification acceptance probability achieved by uniform QPT adversary `Adv(1^n, puzz)`
on puzzles generated by `Samp(1^n)`. -/
noncomputable def expectedAdvSuccess (Samp : QPTMachine) (Vrfy : List Bool → List Bool → ℝ)
    (Adv : QPTMachine) (n : ℕ) : ℝ :=
  match runQPTCirc Samp (unary n) with
  | none => 0
  | some ⟨Ns, Cs⟩ =>
      let ψ := applyCircuit Cs (initZeroState Ns)
      ∑ z : Fin Ns → Bool,
        let puzz := (splitDelimited ((List.finRange Ns).map z)).2
        Complex.normSq (ψ z) *
          match runQPTCirc Adv (pair (unary n) puzz) with
          | none => 0
          | some ⟨Na, Ca⟩ =>
              let φ := applyCircuit Ca (initZeroState Na)
              ∑ w : Fin Na → Bool,
                let ans' := takeDelimited ((List.finRange Na).map w)
                Complex.normSq (φ w) * Vrfy ans' puzz

/-- Existence of a cryptographic quantum One-Way Puzzle (`OWPuzz`, Definition 2.15 of
`arXiv:2507.01292`): a uniform QPT sampler `Samp` and unbounded `[0, 1]`-valued verifier `Vrfy`
satisfying inverse-superpolynomial completeness error and inverse-superpolynomial one-wayness
against every uniform QPT adversary `Adv`. -/
def ExistsOneWayPuzzle : Prop :=
  ∃ (Samp : QPTMachine) (Vrfy : List Bool → List Bool → ℝ),
    IsValidQPT Samp ∧
    (∀ a p : List Bool, 0 ≤ Vrfy a p ∧ Vrfy a p ≤ 1) ∧
    (∀ d : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 - (n : ℝ) ^ (-(d : ℤ)) ≤ expectedCorrect Samp Vrfy n) ∧
    (∀ Adv : QPTMachine, IsValidQPT Adv →
      ∀ d : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        expectedAdvSuccess Samp Vrfy Adv n ≤ (n : ℝ) ^ (-(d : ℤ)))

/--
**Open Problem (Hiroka, Hsieh, and Morimae, `arXiv:2507.01292v1`, Abstract & Section 1)**:
Does `PP ≠ BQP` imply the existence of quantum One-Way Puzzles (`OWPuzzs`)?
-/
def PPNeqBQPImpliesOneWayPuzzles : Prop :=
  (PP ≠ BQP) → ExistsOneWayPuzzle

/-! ### Sanity Theorems (Unitarity, Hadamard Involution, Normalization, and Empty Languages) -/

private theorem invSqrt2_mul_self_complex :
    ((invSqrt2 : ℂ) * (invSqrt2 : ℂ)) = (1 / 2 : ℂ) := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : invSqrt2 * Real.sqrt 2 = 1 := one_div_mul_cancel hne
  have hmul : (invSqrt2 * invSqrt2) * 2 = 1 := by
    calc
      (invSqrt2 * invSqrt2) * 2
          = (invSqrt2 * invSqrt2) * (Real.sqrt 2 * Real.sqrt 2) := by rw [h2]
      _ = (invSqrt2 * Real.sqrt 2) * (invSqrt2 * Real.sqrt 2) := by ring
      _ = 1 * 1 := by rw [h1]
      _ = 1 := one_mul 1
  have hR : invSqrt2 * invSqrt2 = 1 / 2 := by linarith
  calc
    (invSqrt2 : ℂ) * (invSqrt2 : ℂ) = ((invSqrt2 * invSqrt2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
    _ = ((1 / 2 : ℝ) : ℂ) := by rw [hR]
    _ = (1 / 2 : ℂ) := by norm_num

private theorem star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private theorem fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | j, hj⟩
  · left; exact Fin.ext rfl
  · right; exact Fin.ext rfl
  · omega

/-- Sanity check 1a: `gateHMat` is unitary. -/
theorem gateH_unitary (j k : Fin 2) :
    ∑ i : Fin 2, gateHMat i j * star (gateHMat i k) = if j = k then 1 else 0 := by
  rw [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    rcases fin2_eq_zero_or_one k with rfl | rfl
  · simp [gateHMat, star_ofReal_eq, invSqrt2_mul_self_complex]; norm_num
  · simp [gateHMat, star_neg, star_ofReal_eq, invSqrt2_mul_self_complex]
  · simp [gateHMat, star_ofReal_eq, invSqrt2_mul_self_complex]
  · simp [gateHMat, star_neg, star_ofReal_eq, invSqrt2_mul_self_complex]; norm_num

/-- Sanity check 1b: `gateHMat` is an involution (`H * H = I`). -/
theorem gateH_mul_self (i k : Fin 2) :
    ∑ j : Fin 2, gateHMat i j * gateHMat j k = if i = k then 1 else 0 := by
  rw [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one k with rfl | rfl
  · simp [gateHMat, invSqrt2_mul_self_complex]; norm_num
  · simp [gateHMat, invSqrt2_mul_self_complex]
  · simp [gateHMat, invSqrt2_mul_self_complex]
  · simp [gateHMat, invSqrt2_mul_self_complex]; norm_num

/-- Sanity check 1c: applying a Hadamard gate twice on wire `q` returns the exact input state. -/
theorem apply1Q_gateH_involution {N : ℕ} (q : Fin N) (ψ : (Fin N → Bool) → ℂ) :
    apply1Q gateHMat q (apply1Q gateHMat q ψ) = ψ := by
  funext x
  unfold apply1Q
  have hinner : ∀ a : Fin 2,
      (∑ b : Fin 2, gateHMat (boolToFin2 (Function.update x q (fin2ToBool a) q)) b *
        ψ (Function.update (Function.update x q (fin2ToBool a)) q (fin2ToBool b))) =
      ∑ b : Fin 2, gateHMat a b * ψ (Function.update x q (fin2ToBool b)) := by
    intro a
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Function.update_self, boolToFin2_fin2ToBool, Function.update_idem]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcollapse : ∀ b : Fin 2,
      (∑ a : Fin 2, gateHMat (boolToFin2 (x q)) a *
        (gateHMat a b * ψ (Function.update x q (fin2ToBool b)))) =
      if boolToFin2 (x q) = b then ψ (Function.update x q (fin2ToBool b)) else 0 := by
    intro b
    have hmul : ∀ a : Fin 2,
        gateHMat (boolToFin2 (x q)) a * (gateHMat a b * ψ (Function.update x q (fin2ToBool b))) =
        (gateHMat (boolToFin2 (x q)) a * gateHMat a b) * ψ (Function.update x q (fin2ToBool b)) :=
      fun a => (mul_assoc _ _ _).symm
    simp_rw [hmul, ← Finset.sum_mul, gateH_mul_self]
    split_ifs <;> simp
  simp_rw [hcollapse, Fintype.sum_ite_eq, fin2ToBool_boolToFin2]
  have hupd : Function.update x q (x q) = x := by
    funext i
    by_cases h : i = q
    · subst h
      exact Function.update_self _ _ _
    · exact Function.update_of_ne h _ _
  rw [hupd]

/-- Sanity check 1d: `gateTMat` is unitary. -/
theorem gateT_unitary (j k : Fin 2) :
    ∑ i : Fin 2, gateTMat i j * star (gateTMat i k) = if j = k then 1 else 0 := by
  rw [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    rcases fin2_eq_zero_or_one k with rfl | rfl
  · simp [gateTMat]
  · simp [gateTMat]
  · simp [gateTMat]
  · simp only [gateTMat, zero_mul, zero_add]
    split_ifs with h
    · rw [star_mul', star_ofReal_eq, star_add, star_one, Complex.star_def, Complex.conj_I]
      calc
        ((invSqrt2 : ℂ) * (1 + Complex.I)) * ((invSqrt2 : ℂ) * (1 + -Complex.I))
            = ((invSqrt2 : ℂ) * (invSqrt2 : ℂ)) * (1 - Complex.I ^ 2) := by ring
        _ = (1 / 2 : ℂ) * (1 - (-1)) := by rw [invSqrt2_mul_self_complex, Complex.I_sq]
        _ = 1 := by norm_num
    · exact False.elim (h trivial)

private theorem cnotPerm_inj_iff (j k : Fin 4) : cnotPerm j = cnotPerm k ↔ j = k := by
  revert j k
  decide

/-- Sanity check 1e: `gateCNOTMat` is unitary. -/
theorem gateCNOT_unitary (j k : Fin 4) :
    ∑ i : Fin 4, gateCNOTMat i j * star (gateCNOTMat i k) = if j = k then 1 else 0 := by
  have hterm : ∀ i : Fin 4,
      gateCNOTMat i j * star (gateCNOTMat i k) =
        if i = cnotPerm j then (if cnotPerm j = cnotPerm k then (1 : ℂ) else 0) else 0 := by
    intro i
    unfold gateCNOTMat
    split_ifs with h1 h2 h3 <;> simp_all
  simp_rw [hterm, Fintype.sum_ite_eq', cnotPerm_inj_iff]

private theorem ofReal_normSq_eq_mul_star (z : ℂ) :
    (Complex.normSq z : ℂ) = z * star z := by
  rw [Complex.star_def]
  exact (Complex.mul_conj z).symm

/-- Sanity check 2a: any unitary matrix preserves squared Euclidean norm. -/
theorem unitary_preserves_normSq {m : ℕ} (U : Fin m → Fin m → ℂ)
    (hU : ∀ j k : Fin m, ∑ i : Fin m, U i j * star (U i k) = if j = k then 1 else 0)
    (ψ : Fin m → ℂ) :
    ∑ i : Fin m, Complex.normSq (∑ j : Fin m, U i j * ψ j) =
      ∑ j : Fin m, Complex.normSq (ψ j) := by
  have hC :
      ((∑ i : Fin m, Complex.normSq (∑ j : Fin m, U i j * ψ j) : ℝ) : ℂ) =
        ((∑ j : Fin m, Complex.normSq (ψ j) : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_sum, ofReal_normSq_eq_mul_star, star_sum, star_mul']
    have hProd :
        ∑ i : Fin m, (∑ j : Fin m, U i j * ψ j) * ∑ j : Fin m, star (U i j) * star (ψ j) =
          ∑ j : Fin m, ∑ k : Fin m, (ψ j * star (ψ k)) * ∑ i : Fin m, U i j * star (U i k) := by
      trans ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (U i j * ψ j) * (star (U i k) * star (ψ k))
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact Fintype.sum_mul_sum _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    rw [hProd]
    simp_rw [hU]
    have hCollapse : ∀ j : Fin m,
        (∑ k : Fin m, (ψ j * star (ψ k)) * if j = k then (1 : ℂ) else 0) = ψ j * star (ψ j) := by
      intro j
      have hIf : ∀ k : Fin m,
          (ψ j * star (ψ k)) * (if j = k then (1 : ℂ) else 0) =
            if j = k then ψ j * star (ψ k) else 0 := by
        intro k
        split_ifs <;> simp
      simp_rw [hIf, Fintype.sum_ite_eq]
    simp_rw [hCollapse]
  exact Complex.ofReal_inj.mp hC

private theorem apply1Q_preserves_normSq (U : Fin 2 → Fin 2 → ℂ)
    (hU : ∀ j k : Fin 2, ∑ i : Fin 2, U i j * star (U i k) = if j = k then 1 else 0)
    {N : ℕ} (q : Fin N) (ψ : (Fin N → Bool) → ℂ) :
    ∑ x : Fin N → Bool, Complex.normSq (apply1Q U q ψ x) =
      ∑ x : Fin N → Bool, Complex.normSq (ψ x) := by
  have hSplitL :
      ∑ x : Fin N → Bool, Complex.normSq (apply1Q U q ψ x) =
        ∑ p : ({ i : Fin N // i ≠ q } → Bool) × Fin 2,
          Complex.normSq (∑ a : Fin 2, U p.2 a * ψ ((split1Equiv q).symm (p.1, a))) := by
    refine Fintype.sum_equiv (split1Equiv q) _ _ (fun x => ?_)
    refine congrArg Complex.normSq (Finset.sum_congr rfl fun a _ => ?_)
    have hx : (split1Equiv q).symm ((split1Equiv q x).1, a) =
        Function.update x q (fin2ToBool a) := by
      funext i
      by_cases h : i = q
      · subst h
        simp [split1Equiv, Function.update_self]
      · simp [split1Equiv, h, Function.update_of_ne]
    change U (boolToFin2 (x q)) a * ψ (Function.update x q (fin2ToBool a)) =
      U (boolToFin2 (x q)) a * ψ ((split1Equiv q).symm ((split1Equiv q x).1, a))
    rw [hx]
  have hSplitR :
      ∑ x : Fin N → Bool, Complex.normSq (ψ x) =
        ∑ p : ({ i : Fin N // i ≠ q } → Bool) × Fin 2,
          Complex.normSq (ψ ((split1Equiv q).symm p)) := by
    refine Fintype.sum_equiv (split1Equiv q) _ _ (fun x => ?_)
    simp
  rw [hSplitL, hSplitR, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bg _ => ?_
  exact unitary_preserves_normSq U hU (fun a => ψ ((split1Equiv q).symm (bg, a)))

private theorem apply2Q_preserves_normSq (U : Fin 4 → Fin 4 → ℂ)
    (hU : ∀ j k : Fin 4, ∑ i : Fin 4, U i j * star (U i k) = if j = k then 1 else 0)
    {N : ℕ} {q₁ q₂ : Fin N} (hq : q₁ ≠ q₂) (ψ : (Fin N → Bool) → ℂ) :
    ∑ x : Fin N → Bool, Complex.normSq (apply2Q U q₁ q₂ ψ x) =
      ∑ x : Fin N → Bool, Complex.normSq (ψ x) := by
  have hSplitL :
      ∑ x : Fin N → Bool, Complex.normSq (apply2Q U q₁ q₂ ψ x) =
        ∑ p : ({ i : Fin N // i ≠ q₁ ∧ i ≠ q₂ } → Bool) × Fin 4,
          Complex.normSq (∑ a : Fin 4, U p.2 a * ψ ((split2Equiv hq).symm (p.1, a))) := by
    refine Fintype.sum_equiv (split2Equiv hq) _ _ (fun x => ?_)
    refine congrArg Complex.normSq (Finset.sum_congr rfl fun a _ => ?_)
    have hx : (split2Equiv hq).symm ((split2Equiv hq x).1, a) =
        Function.update (Function.update x q₁ (fin4ToPair a).1) q₂ (fin4ToPair a).2 := by
      funext i
      by_cases h₁ : i = q₁
      · subst h₁
        simp [split2Equiv, Function.update_of_ne hq, Function.update_self]
      · by_cases h₂ : i = q₂
        · subst h₂
          simp [split2Equiv, hq.symm, Function.update_self]
        · simp [split2Equiv, h₁, h₂]
    change U (pairToFin4 (x q₁, x q₂)) a *
        ψ (Function.update (Function.update x q₁ (fin4ToPair a).1) q₂ (fin4ToPair a).2) =
      U (pairToFin4 (x q₁, x q₂)) a * ψ ((split2Equiv hq).symm ((split2Equiv hq x).1, a))
    rw [hx]
  have hSplitR :
      ∑ x : Fin N → Bool, Complex.normSq (ψ x) =
        ∑ p : ({ i : Fin N // i ≠ q₁ ∧ i ≠ q₂ } → Bool) × Fin 4,
          Complex.normSq (ψ ((split2Equiv hq).symm p)) := by
    refine Fintype.sum_equiv (split2Equiv hq) _ _ (fun x => ?_)
    simp
  rw [hSplitL, hSplitR, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bg _ => ?_
  exact unitary_preserves_normSq U hU (fun a => ψ ((split2Equiv hq).symm (bg, a)))

private theorem applyGate_preserves_normSq {N : ℕ} (g : QGate N) (ψ : (Fin N → Bool) → ℂ) :
    ∑ x : Fin N → Bool, Complex.normSq (applyGate g ψ x) =
      ∑ x : Fin N → Bool, Complex.normSq (ψ x) := by
  cases g with
  | H q => exact apply1Q_preserves_normSq gateHMat gateH_unitary q ψ
  | T q => exact apply1Q_preserves_normSq gateTMat gateT_unitary q ψ
  | CNOT ctrl tgt hne => exact apply2Q_preserves_normSq gateCNOTMat gateCNOT_unitary hne ψ

/-- Sanity check 2b: every `{H, T, CNOT}` circuit preserves the squared Euclidean norm. -/
theorem applyCircuit_preserves_normSq {N : ℕ} (C : QCircuit N) (ψ : (Fin N → Bool) → ℂ) :
    ∑ x : Fin N → Bool, Complex.normSq (applyCircuit C ψ x) =
      ∑ x : Fin N → Bool, Complex.normSq (ψ x) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change ∑ x : Fin N → Bool, Complex.normSq (applyCircuit gs (applyGate g ψ) x) =
      ∑ x : Fin N → Bool, Complex.normSq (ψ x)
    rw [ih, applyGate_preserves_normSq]

/-- Sanity check 3: the initial computational-basis state `|0^N⟩` is normalized and every Born
measurement probability is nonnegative. -/
theorem initZeroState_normSq (N : ℕ) :
    ∑ z : Fin N → Bool, Complex.normSq (initZeroState N z) = 1 := by
  have hTerm : ∀ z : Fin N → Bool,
      Complex.normSq (initZeroState N z) =
        if z = (fun _ => false) then (1 : ℝ) else 0 := by
    intro z
    have hiff : (∀ i : Fin N, z i = false) ↔ z = (fun _ => false) := funext_iff.symm
    by_cases h : ∀ i : Fin N, z i = false
    · have hz : z = (fun _ => false) := hiff.mp h
      have hlhs : initZeroState N z = 1 := by
        unfold initZeroState
        split_ifs
        rfl
      rw [hlhs, hz, Complex.normSq_one]
      simp only [ite_true]
    · have hz : z ≠ (fun _ => false) := fun he => h (hiff.mpr he)
      have hlhs : initZeroState N z = 0 := by
        unfold initZeroState
        split_ifs
        rfl
      rw [hlhs, Complex.normSq_zero]
      simp only [hz, ite_false]
  simp_rw [hTerm, Fintype.sum_ite_eq']

theorem normSq_nonneg_of_circuit {N : ℕ} (C : QCircuit N) (z : Fin N → Bool) :
    0 ≤ Complex.normSq (applyCircuit C (initZeroState N) z) :=
  Complex.normSq_nonneg _

/-- Sanity check 4: the empty language belongs to `PP`. -/
theorem empty_in_PP : PP (fun _ => False) := by
  refine ⟨0, 1, 0, 1, 0, fun _ _ => .reject, le_rfl, le_rfl, fun x => ?_⟩
  dsimp only
  have hzero : ∀ r : Fin (polyBound 1 0 x.length) → Bool,
      runDTMBool (fun (_ : Fin 1) (_ : Cell) => Instruction.reject)
        (polyBound 1 0 (pair x ((List.finRange (polyBound 1 0 x.length)).map r)).length)
        0 (initTape (pair x ((List.finRange (polyBound 1 0 x.length)).map r))) = false := by
    intro r
    have hlen : 1 ≤ polyBound 1 0 (pair x ((List.finRange (polyBound 1 0 x.length)).map r)).length := by
      simp [polyBound]
    cases h : polyBound 1 0 (pair x ((List.finRange (polyBound 1 0 x.length)).map r)).length with
    | zero => omega
    | succ f => rfl
  have hfilt : (Finset.univ.filter fun r : Fin (polyBound 1 0 x.length) → Bool =>
      runDTMBool (fun (_ : Fin 1) (_ : Cell) => Instruction.reject)
        (polyBound 1 0 (pair x ((List.finRange (polyBound 1 0 x.length)).map r)).length)
        0 (initTape (pair x ((List.finRange (polyBound 1 0 x.length)).map r))) = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _
    rw [hzero r]
    decide
  rw [hfilt, Finset.card_empty]
  constructor
  · exact False.elim
  · intro h
    have hp : 0 < 2 ^ polyBound 1 0 x.length := Nat.pow_pos (by omega)
    omega

private def emptyGenTable : Table 3
  | 0, _ => .step 1 none true (some true)
  | 1, _ => .step 2 none true (some false)
  | 2, _ => .step 3 none true (some true)
  | _, _ => .accept

private def emptyQPT : QPTMachine where
  numStates := 3
  genTM := emptyGenTable
  cT := 4
  kT := 0
  cG := 1
  kG := 0
  hCT := by omega
  hCG := by omega

private theorem emptyQPT_run (x : List Bool) :
    runQPTCirc emptyQPT x = some ⟨1, []⟩ := by
  have hfuel : polyBound emptyQPT.cT emptyQPT.kT x.length = 4 := by
    simp [emptyQPT, polyBound]
  unfold runQPTCirc
  rw [hfuel]
  rfl

/-- Sanity check 5: the empty language belongs to `BQP`. -/
theorem empty_in_BQP : BQP (fun _ => False) := by
  refine ⟨emptyQPT, ?_, ?_⟩
  · intro x
    refine ⟨1, [], emptyQPT_run x, le_rfl, ?_, ?_⟩
    · simp [emptyQPT, polyBound]
    · simp [emptyQPT, polyBound]
  · intro x
    refine ⟨1, le_rfl, [], emptyQPT_run x, False.elim, fun _ => ?_⟩
    have hzero : qptAcceptProb 1 (le_refl 1) [] = 0 := by
      unfold qptAcceptProb applyCircuit initZeroState
      dsimp only [List.foldl]
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with hz h0
      · have hbot := h0 ⟨0, le_refl 1⟩
        rw [hz] at hbot
        cases hbot
      · simp
      · rfl
    rw [hzero]
    norm_num

end DriveCurated.Batch142.SC1329
