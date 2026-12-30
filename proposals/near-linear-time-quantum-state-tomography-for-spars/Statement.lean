import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1133: Near-Linear-Time Quantum State Tomography for Sparse Rank-r Mixed States

Primary source:
  Aniruddha Sen,
  "Learning Sparse Quantum States",
  arXiv:2609.12219v1 [quant-ph] (September 10, 2026), Abstract & Section 1.4 (Open Questions).
  URL: https://arxiv.org/abs/2609.12219

Related literature:
  - Angelos Pelecanos, Jack Spilecki, Ewin Tang, and John Wright,
    "Mixed state tomography reduces to pure state tomography", arXiv:2511.15806 (2025).
  - Filippo Girardi, Francesco Anna Mele, and Ludovico Lami,
    "Random purification channel made simple", arXiv:2511.23451 (2025).
  - Sabee Grewal, M. Gupta, William He, Aniruddha Sen, and Mihir Singhal,
    "Nearly Time-Optimal Pure State Tomography with Pauli Measurements", arXiv:2601.04444 (2026).
  - Su-un Lee, Liang Jiang, and Kunal Sharma,
    "Learning sparse quantum states from single-qubit measurements", arXiv:2609.35648 (2026).

Verbatim open quote (Abstract):
  "Obtaining time complexity nearly matching the sample complexity, for r>1, remains an important
  open question."

Formalization notes:
  - Unknown `n`-qubit `k`-sparse rank-`r` mixed states `ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ`
    are represented directly via normalized sparse ensembles `W : Fin r → (Fin n → Bool) → ℂ`
    (`∑ j x, Complex.normSq (W j x) = 1` and `∃ S, S.card ≤ k ∧ ∀ j x, x ∉ S → W j x = 0`),
    setting `ρ x y = ∑ j, W j x * star (W j y)`, which enforces Hermiticity, positive
    semidefiniteness, trace `1`, rank `≤ r`, and `k`-sparsity by construction.
  - Multi-copy evolution `ρ^{\otimes m} ⊗ |0^a⟩⟨0^a|` acts on `(Fin (m * n + a) → Bool) → ℂ` via
    unitary `{H, T, CNOT}` quantum circuits (`evolveDensityMatrix` and Kraus/Born probabilities
    `bornProbCircuit m n a W circ z = ∑ J, Complex.normSq (applyCircuit circ (initComponent m n a W J) z)`).
  - Uniform deterministic two-tape Turing machines `genTM` (synthesizing `(m, a, circ)`) and
    `postTM` (post-processing `(n, k, r, eNum, eDen, z)` into a sparse normalized ensemble `W_hat`)
    run in `O~(B)` steps where `B = Nat.ceil ((n * k * r * eDen : ℝ) / eNum)`.
  - Uhlmann fidelity `F(ρ, ρ_hat) ≥ 1 - ε` is expressed cleanly without matrix square roots via
    purifications (`HasUhlmannFidelityAtLeast`).
  - Sanity theorems establish unitarity of `{H, T, CNOT}`, circuit norm preservation, unit trace
    of `densityOfEnsemble`, Born probability conservation `bornProbCircuit_sum_eq_one`, and the
    self-fidelity property `uhlmannFidelity_self_ge`.
-/

namespace DriveCurated.Batch219.TC1133

/-! ### Standalone Two-Tape Deterministic Transducer Turing Machine -/

/-- A work-tape cell; `none` represents blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape represented by cells left of the head and from the head onward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the symbol under the tape head (`none` if blank). -/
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

/-- Instruction of a deterministic transducer TM with `q + 1` states, two read/write work tapes,
and a write-only output tape. -/
inductive Instruction (q : ℕ) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write1 : Cell) (goRight1 : Bool)
      (write2 : Cell) (goRight2 : Bool) (emit : Option Bool)

/-- Deterministic transition table reading state and scanned cells on both work tapes. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Cell → Instruction q

/-- Execute a two-work-tape transducer TM for at most `fuel` steps, returning the emitted output
bits on `.accept` and `none` on `.reject` or fuel exhaustion. -/
def runDTMOut {q : ℕ} (M : Table q) :
    ℕ → Fin (q + 1) → Tape → Tape → List Bool → Option (List Bool)
  | 0, _, _, _, _ => none
  | fuel + 1, st, work1, work2, outRev =>
      match M st (readHead work1) (readHead work2) with
      | .accept => some outRev.reverse
      | .reject => none
      | .step next write1 dir1 write2 dir2 emit =>
          let outRev' := match emit with
            | none => outRev
            | some b => b :: outRev
          runDTMOut M fuel next (moveTape work1 write1 dir1) (moveTape work2 write2 dir2) outRev'

/-- Run `M` from initial state `0`, work tape 1 containing `x`, blank work tape 2, and empty output tape. -/
def runDTM {q : ℕ} (M : Table q) (fuel : ℕ) (x : List Bool) : Option (List Bool) :=
  runDTMOut M fuel 0 ⟨[], x.map some⟩ ⟨[], []⟩ []

/-! ### Prefix-Free Binary Encoding and Decoding -/

/-- Little-endian binary encoding without trailing zeros (`binary 0 = []`). -/
def binary : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Decode a little-endian binary bitstring to `ℕ`. -/
def ofBinary : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBinary bs

/-- Prefix-free encoding `1^{|bin k|} 0 (bin k)` of a natural number. -/
def encodeBinNat (k : ℕ) : List Bool :=
  let bs := binary k
  List.replicate bs.length true ++ [false] ++ bs

/-- Decode a unary prefix `1^len 0` from the front of a bitstring. -/
def decodeUnaryPrefixAux (acc : ℕ) : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (acc, rest)
  | true :: rest => decodeUnaryPrefixAux (acc + 1) rest

/-- Decode one prefix-free natural number encoded with `encodeBinNat`. -/
def decodeBinNat (bits : List Bool) : Option (ℕ × List Bool) :=
  match decodeUnaryPrefixAux 0 bits with
  | none => none
  | some (len, rest) =>
      if len ≤ rest.length then some (ofBinary (rest.take len), rest.drop len)
      else none

/-- Canonical encoding of `(n, k, r, eNum, eDen)`. -/
def encodeParams (n k r eNum eDen : ℕ) : List Bool :=
  encodeBinNat n ++ encodeBinNat k ++ encodeBinNat r ++ encodeBinNat eNum ++ encodeBinNat eDen

/-- Canonical bitstring representation of `z : Fin N → Bool`. -/
def encodeBits (N : ℕ) (z : Fin N → Bool) : List Bool :=
  (List.finRange N).map z

/-! ### Quantum Circuits Over `{H, T, CNOT}` and Mixed-State Semantics -/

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

/-- Basis permutation corresponding to `CNOT` (`(c, t) ↦ (c, c ⊕ t)`). -/
def cnotPerm : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2

/-- Two-qubit `CNOT` unitary matrix. -/
def gateCNOTMat (i j : Fin 4) : ℂ :=
  if i = cnotPerm j then 1 else 0

/-- Gates from the universal fault-tolerant gate set `{H, T, CNOT}` on `N` qubits. -/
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

/-- Execute a circuit sequentially on statevector `ψ`. -/
noncomputable def applyCircuit {N : ℕ} (C : QCircuit N)
    (ψ : (Fin N → Bool) → ℂ) : (Fin N → Bool) → ℂ :=
  C.foldl (fun acc g => applyGate g acc) ψ

/-- Computational-basis unitary matrix `U_{x, y} = ⟨x| U |y⟩` induced by circuit `C`. -/
noncomputable def circuitMatrix {N : ℕ} (C : QCircuit N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun x y => applyCircuit C (fun z => if z = y then 1 else 0) x

/-- Mixed-state conjugation `ρ ↦ U ρ U†` under quantum circuit `C`. -/
noncomputable def evolveDensityMatrix {N : ℕ} (C : QCircuit N)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun x y =>
    ∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
      circuitMatrix C x u * ρ u v * star (circuitMatrix C y v)

/-! ### Sparse Rank-r Mixed States, Multi-Copy Born Semantics, and Uhlmann Fidelity -/

/-- Density matrix `ρ = ∑_{j=0}^{r-1} |W_j⟩⟨W_j|` induced by ensemble `W`. -/
def densityOfEnsemble {n r : ℕ} (W : Fin r → (Fin n → Bool) → ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => ∑ j : Fin r, W j x * star (W j y)

/-- Normalization and `k`-sparsity of an `n`-qubit rank-`≤ r` ensemble `W`. -/
def IsSparseRankREnsemble (n k r : ℕ) (W : Fin r → (Fin n → Bool) → ℂ) : Prop :=
  (∑ j : Fin r, ∑ x : Fin n → Bool, Complex.normSq (W j x) = 1) ∧
  (∃ S : Finset (Fin n → Bool), S.card ≤ k ∧ ∀ j : Fin r, ∀ x : Fin n → Bool, x ∉ S → W j x = 0)

/-- Initial `(m * n + a)`-qubit pure component `|W_{J(0)}⟩ ⊗ ... ⊗ |W_{J(m-1)}⟩ ⊗ |0^a⟩`
in the decomposition of `ρ^{\otimes m} ⊗ |0^a⟩⟨0^a|`. -/
def initComponent (m n a : ℕ) {r : ℕ} (W : Fin r → (Fin n → Bool) → ℂ)
    (J : Fin m → Fin r) (z : Fin (m * n + a) → Bool) : ℂ :=
  if ∀ j : Fin a, z ⟨m * n + j.val, by omega⟩ = false then
    ∏ t : Fin m, W (J t) (fun q : Fin n => z ⟨n * t.val + q.val, by
      have ht := t.isLt
      have hq := q.isLt
      have h1 : n * t.val + q.val < n * t.val + n := Nat.add_lt_add_left hq _
      have h2 : n * t.val + n = n * (t.val + 1) := by rw [Nat.mul_succ]
      have h3 : n * (t.val + 1) ≤ n * m := Nat.mul_le_mul_left n ht
      have h4 : n * m = m * n := Nat.mul_comm n m
      omega⟩)
  else 0

/-- Exact Born probability of observing computational-basis string `z : Fin (m * n + a) → Bool`
when evolving `ρ^{\otimes m} ⊗ |0^a⟩⟨0^a|` by circuit `C` and measuring all wires. -/
noncomputable def bornProbCircuit (m n a : ℕ) {r : ℕ}
    (W : Fin r → (Fin n → Bool) → ℂ) (C : QCircuit (m * n + a))
    (z : Fin (m * n + a) → Bool) : ℝ :=
  ∑ J : Fin m → Fin r, Complex.normSq (applyCircuit C (initComponent m n a W J) z)

/-- `Φ : ((Fin n → Bool) × Fin E) → ℂ` purifies density matrix `ρ` iff
`Tr_E(|Φ⟩⟨Φ|) = ρ`. -/
def IsPurificationOf {n E : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (Φ : ((Fin n → Bool) × Fin E) → ℂ) : Prop :=
  ∀ x y : Fin n → Bool, ∑ e : Fin E, Φ (x, e) * star (Φ (y, e)) = ρ x y

/-- Uhlmann fidelity characterization `F(ρ, σ) ≥ threshold`: there exists an environment
dimension `E ≥ 1` and purifications `Φ₁` of `ρ` and `Φ₂` of `σ` satisfying
`|⟨Φ₁ | Φ₂⟩|^2 ≥ threshold`. -/
def HasUhlmannFidelityAtLeast {n : ℕ}
    (ρ σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (threshold : ℝ) : Prop :=
  ∃ (E : ℕ) (Φ₁ Φ₂ : ((Fin n → Bool) × Fin E) → ℂ),
    1 ≤ E ∧
    IsPurificationOf ρ Φ₁ ∧
    IsPurificationOf σ Φ₂ ∧
    Complex.normSq (∑ x : Fin n → Bool, ∑ e : Fin E, star (Φ₁ (x, e)) * Φ₂ (x, e)) ≥ threshold

/-! ### Decoding Generated Circuits and Sparse Classical Descriptions -/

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

/-- Decode `(m, a, circ : QCircuit (m * n + a))` from the bitstring output of `genTM`. -/
def decodeCircuitSpec (n : ℕ) (bits : List Bool) :
    Option (Σ (m a : ℕ), QCircuit (m * n + a)) :=
  match decodeBinNat bits with
  | some (m, rest1) =>
      match decodeBinNat rest1 with
      | some (a, rest2) =>
          match decodeGatesAux (m * n + a) rest2.length rest2 with
          | some circ => some ⟨m, a, circ⟩
          | none => none
      | none => none
  | none => none

/-- Bounded-fuel decoder for sparse ensemble tuples `(x ∈ {0,1}^n, j < r, re/den + i·im/den)`. -/
noncomputable def decodeSparseEntriesAux (n r : ℕ) :
    ℕ → List Bool → Option (List ((Fin n → Bool) × Fin r × ℂ))
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, b :: bs =>
      let bits := b :: bs
      if bits.length < n then none
      else
        let xBits := bits.take n
        let rest0 := bits.drop n
        match decodeBinNat rest0 with
        | none => none
        | some (j, rest1) =>
            if hj : j < r then
              match rest1 with
              | sRe :: sIm :: rest2 =>
                  match decodeBinNat rest2 with
                  | none => none
                  | some (reNum, rest3) =>
                      match decodeBinNat rest3 with
                      | none => none
                      | some (imNum, rest4) =>
                          match decodeBinNat rest4 with
                          | none => none
                          | some (den, rest5) =>
                              if den = 0 then none
                              else
                                let reVal : ℝ :=
                                  (if sRe then -(reNum : ℝ) else (reNum : ℝ)) / (den : ℝ)
                                let imVal : ℝ :=
                                  (if sIm then -(imNum : ℝ) else (imNum : ℝ)) / (den : ℝ)
                                let amp : ℂ := (reVal : ℂ) + (imVal : ℂ) * Complex.I
                                let xVec : Fin n → Bool := fun i => xBits.getD i.val false
                                match decodeSparseEntriesAux n r fuel rest5 with
                                | none => none
                                | some tail => some ((xVec, ⟨j, hj⟩, amp) :: tail)
              | _ => none
            else none

open Classical in
/-- Decode a normalized `k`-sparse rank-`r` mixed-state ensemble `W_hat` from the bitstring
output of `postTM`. Fails (`none`) if decoding fails, support cardinality exceeds `k`, or the
decoded ensemble is identically zero. -/
noncomputable def decodeSparseNormalized (n k r : ℕ) (bits : List Bool) :
    Option (Fin r → (Fin n → Bool) → ℂ) :=
  match decodeSparseEntriesAux n r bits.length bits with
  | none => none
  | some entries =>
      let support : Finset (Fin n → Bool) := entries.foldl (fun S e => insert e.1 S) ∅
      if support.card ≤ k then
        let W_raw : Fin r → (Fin n → Bool) → ℂ := fun j x =>
          entries.foldl (fun acc e => if e.1 = x ∧ e.2.1 = j then acc + e.2.2 else acc) 0
        let normSqSum : ℝ := ∑ j : Fin r, ∑ x : Fin n → Bool, Complex.normSq (W_raw j x)
        if 0 < normSqSum then
          let scale : ℂ := (Real.sqrt normSqSum : ℂ)
          some (fun j x => W_raw j x / scale)
        else none
      else none

/-! ### Open Problem Statement (Sen 2026, Abstract & Section 1.4) -/

section OpenProblem

open Classical

/--
**Open Problem (Aniruddha Sen, `arXiv:2609.12219v1`, Abstract & Section 1.4)**:
Does there exist a uniform quantum tomography algorithm for `n`-qubit `k`-sparse rank-`r`
(`2 ≤ r ≤ 2^n`, `1 ≤ k ≤ 2^n`) mixed quantum states achieving near-linear copy, gate, and
classical post-processing complexity `O~(n * k * r / ε)`?

Specifically, there exist constants `C ≥ 1`, `d : ℕ` and deterministic two-tape Turing machines
`genTM` and `postTM` such that for all `n ≥ 1`, `1 ≤ k ≤ 2^n`, `2 ≤ r ≤ 2^n`, and rational
infidelity parameter `ε = eNum / eDen ∈ (0, 1/2]`, with `B = ⌈nkr / ε⌉` and
`bound = C * B * (⌊log₂(B + 2)⌋ + 2)^d`:
1. `genTM` halts in `≤ bound` steps and outputs a quantum circuit `circ` over `{H, T, CNOT}` on
   `m * n + a ≤ bound` qubits (`m ≥ 1` copies) with `circ.length ≤ bound`;
2. For every `k`-sparse rank-`r` mixed state `ρ` (given by ensemble `W`), measuring all qubits of
   `circ(ρ^{\otimes m} ⊗ |0^a⟩⟨0^a|)` and running `postTM` in `≤ bound` steps recovers a `k`-sparse
   rank-`r` estimate `ρ_hat` satisfying Uhlmann fidelity `F(ρ, ρ_hat) ≥ 1 - ε` with probability
   at least `2 / 3`.
-/
def SparseMixedStateNearLinearTimeTomography : Prop :=
  ∃ (C d qGen qPost : ℕ) (genTM : Table qGen) (postTM : Table qPost),
    1 ≤ C ∧
    ∀ (n k r eNum eDen : ℕ),
      1 ≤ n → 1 ≤ k → k ≤ 2 ^ n → 2 ≤ r → r ≤ 2 ^ n → 0 < eNum → 2 * eNum ≤ eDen →
      let B := Nat.ceil (((n * k * r * eDen : ℕ) : ℝ) / (eNum : ℝ))
      let bound := C * B * (Nat.log 2 (B + 2) + 2) ^ d
      ∃ (m a : ℕ) (circ : QCircuit (m * n + a)) (genOut : List Bool),
        runDTM genTM bound (encodeParams n k r eNum eDen) = some genOut ∧
        decodeCircuitSpec n genOut = some ⟨m, a, circ⟩ ∧
        1 ≤ m ∧ m * n + a ≤ bound ∧ circ.length ≤ bound ∧
        ∀ (W : Fin r → (Fin n → Bool) → ℂ),
          IsSparseRankREnsemble n k r W →
          let ρ := densityOfEnsemble W
          let ε : ℝ := (eNum : ℝ) / (eDen : ℝ)
          (∑ z : Fin (m * n + a) → Bool,
            if ∃ (postOut : List Bool) (W_hat : Fin r → (Fin n → Bool) → ℂ),
                runDTM postTM bound (encodeParams n k r eNum eDen ++ encodeBits (m * n + a) z) =
                  some postOut ∧
                decodeSparseNormalized n k r postOut = some W_hat ∧
                HasUhlmannFidelityAtLeast ρ (densityOfEnsemble W_hat) (1 - ε)
            then bornProbCircuit m n a W circ z
            else 0) ≥ (2 : ℝ) / 3

end OpenProblem

/-! ### Sanity Theorems (Unitarity, Probability Conservation, Trace 1, and Self-Fidelity) -/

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

/-- Sanity check 1a: the Hadamard gate `gateHMat` is unitary. -/
theorem gateH_unitary (j k : Fin 2) :
    ∑ i : Fin 2, gateHMat i j * star (gateHMat i k) = if j = k then 1 else 0 := by
  rw [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    rcases fin2_eq_zero_or_one k with rfl | rfl
  · simp [gateHMat, star_ofReal_eq, invSqrt2_mul_self_complex]; norm_num
  · simp [gateHMat, star_neg, star_ofReal_eq, invSqrt2_mul_self_complex]
  · simp [gateHMat, star_ofReal_eq, invSqrt2_mul_self_complex]
  · simp [gateHMat, star_neg, star_ofReal_eq, invSqrt2_mul_self_complex]; norm_num

/-- Sanity check 1b: the `T` phase gate `gateTMat` is unitary. -/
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

/-- Sanity check 1c: the two-qubit `CNOT` gate `gateCNOTMat` is unitary. -/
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

/-- Any unitary `m × m` matrix preserves the Euclidean norm squared `∑ |ψ_i|^2`. -/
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

/-- Single-qubit gate application preserves total squared norm. -/
theorem apply1Q_preserves_normSq (U : Fin 2 → Fin 2 → ℂ)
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

/-- Two-qubit gate application on distinct wires preserves total squared norm. -/
theorem apply2Q_preserves_normSq (U : Fin 4 → Fin 4 → ℂ)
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

/-- Sanity check 2: every `{H, T, CNOT}` circuit preserves the squared Euclidean norm of any statevector. -/
theorem applyCircuit_preserves_normSq {N : ℕ} (C : QCircuit N) (ψ : (Fin N → Bool) → ℂ) :
    ∑ x : Fin N → Bool, Complex.normSq (applyCircuit C ψ x) =
      ∑ x : Fin N → Bool, Complex.normSq (ψ x) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change ∑ x : Fin N → Bool, Complex.normSq (applyCircuit gs (applyGate g ψ) x) =
      ∑ x : Fin N → Bool, Complex.normSq (ψ x)
    rw [ih, applyGate_preserves_normSq]

/-- Sanity check 3: any normalized rank-`≤ r` ensemble induces a unit-trace Hermitian density matrix. -/
theorem densityOfEnsemble_trace_one {n r : ℕ} (W : Fin r → (Fin n → Bool) → ℂ)
    (hW : ∑ j : Fin r, ∑ x : Fin n → Bool, Complex.normSq (W j x) = 1) :
    (∀ x y : Fin n → Bool, densityOfEnsemble W x y = star (densityOfEnsemble W y x)) ∧
      ∑ x : Fin n → Bool, densityOfEnsemble W x x = 1 := by
  constructor
  · intro x y
    simp only [densityOfEnsemble, Matrix.of_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have hdiag : ∀ x : Fin n → Bool,
        densityOfEnsemble W x x = ∑ j : Fin r, (Complex.normSq (W j x) : ℂ) := by
      intro x
      simp only [densityOfEnsemble, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (ofReal_normSq_eq_mul_star (W j x)).symm
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    simp_rw [← Complex.ofReal_sum]
    rw [hW, Complex.ofReal_one]

/-- Splitting equivalence between `(Fin (m * n + a) → Bool)` and `((Fin m → Fin n → Bool) × (Fin a → Bool))`. -/
private def splitCopiesAncEquiv (m n a : ℕ) (hn : 0 < n) :
    (Fin (m * n + a) → Bool) ≃ ((Fin m → Fin n → Bool) × (Fin a → Bool)) where
  toFun z :=
    (fun t q => z ⟨n * t.val + q.val, by
      have ht := t.isLt
      have hq := q.isLt
      have h1 : n * t.val + q.val < n * t.val + n := Nat.add_lt_add_left hq _
      have h2 : n * t.val + n = n * (t.val + 1) := by rw [Nat.mul_succ]
      have h3 : n * (t.val + 1) ≤ n * m := Nat.mul_le_mul_left n ht
      have h4 : n * m = m * n := Nat.mul_comm n m
      omega⟩,
     fun j => z ⟨m * n + j.val, by have hj := j.isLt; omega⟩)
  invFun p i :=
    if h : i.val < m * n then
      p.1 ⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩ ⟨i.val % n, Nat.mod_lt _ hn⟩
    else
      p.2 ⟨i.val - m * n, by have hi := i.isLt; omega⟩
  left_inv z := by
    funext i
    by_cases h : i.val < m * n
    · dsimp only
      split_ifs
      refine congrArg z (Fin.ext ?_)
      exact Nat.div_add_mod i.val n
    · dsimp only
      split_ifs
      refine congrArg z (Fin.ext ?_)
      dsimp only
      omega
  right_inv p := by
    apply Prod.ext
    · funext t q
      dsimp only
      have ht := t.isLt
      have hq := q.isLt
      have hlt : n * t.val + q.val < m * n := by
        have h1 : n * t.val + q.val < n * t.val + n := Nat.add_lt_add_left hq _
        have h2 : n * t.val + n = n * (t.val + 1) := by rw [Nat.mul_succ]
        have h3 : n * (t.val + 1) ≤ n * m := Nat.mul_le_mul_left n ht
        have h4 : n * m = m * n := Nat.mul_comm n m
        omega
      split_ifs
      have hdiv : (n * t.val + q.val) / n = t.val := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hq, Nat.add_zero]
      have hmod : (n * t.val + q.val) % n = q.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
      exact congrArg₂ p.1 (Fin.ext hdiv) (Fin.ext hmod)
    · funext j
      dsimp only
      have hnot : ¬ (m * n + j.val < m * n) := by omega
      split_ifs
      refine congrArg p.2 (Fin.ext ?_)
      dsimp only
      omega

/-- Packaging equivalence `(Fin m → Fin r) × (Fin m → Fin n → Bool) ≃ (Fin m → (Fin r × (Fin n → Bool)))`. -/
private def pairPiEquiv (m r n : ℕ) :
    ((Fin m → Fin r) × (Fin m → Fin n → Bool)) ≃ (Fin m → (Fin r × (Fin n → Bool))) where
  toFun p t := (p.1 t, p.2 t)
  invFun K := (fun t => (K t).1, fun t => (K t).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Sanity check 4: measuring all qubits of `circ(ρ^{\otimes m} ⊗ |0^a⟩⟨0^a|)` yields a total
Born probability distribution summing to `1`. -/
theorem bornProbCircuit_sum_eq_one (m n a r : ℕ) (hn : 0 < n)
    (W : Fin r → (Fin n → Bool) → ℂ)
    (hW : ∑ j : Fin r, ∑ x : Fin n → Bool, Complex.normSq (W j x) = 1)
    (C : QCircuit (m * n + a)) :
    ∑ z : Fin (m * n + a) → Bool, bornProbCircuit m n a W C z = 1 := by
  unfold bornProbCircuit
  rw [Finset.sum_comm]
  have hunit : ∀ J : Fin m → Fin r,
      ∑ z : Fin (m * n + a) → Bool, Complex.normSq (applyCircuit C (initComponent m n a W J) z) =
        ∑ z : Fin (m * n + a) → Bool, Complex.normSq (initComponent m n a W J z) :=
    fun J => applyCircuit_preserves_normSq C _
  simp_rw [hunit]
  have hsplit : ∀ J : Fin m → Fin r,
      ∑ z : Fin (m * n + a) → Bool, Complex.normSq (initComponent m n a W J z) =
        ∑ x : Fin m → Fin n → Bool, ∏ t : Fin m, Complex.normSq (W (J t) (x t)) := by
    intro J
    have hEq :
        ∑ z : Fin (m * n + a) → Bool, Complex.normSq (initComponent m n a W J z) =
          ∑ p : (Fin m → Fin n → Bool) × (Fin a → Bool),
            if p.2 = (fun _ => false) then
              Complex.normSq (∏ t : Fin m, W (J t) (p.1 t))
            else 0 := by
      refine Fintype.sum_equiv (splitCopiesAncEquiv m n a hn) _ _ (fun z => ?_)
      have hcond :
          (∀ j : Fin a, z ⟨m * n + j.val, by have hj := j.isLt; omega⟩ = false) ↔
            (splitCopiesAncEquiv m n a hn z).2 = (fun _ => false) := by
        constructor
        · intro h
          funext j
          exact h j
        · intro h j
          exact congrFun h j
      unfold initComponent
      split_ifs with hc hcr1 hcr2
      · rfl
      · exact False.elim (hcr1 (hcond.mp hc))
      · exact False.elim (hc (hcond.mpr hcr2))
      · exact Complex.normSq_zero
    rw [hEq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_ite_eq']
    exact map_prod Complex.normSq (fun t => W (J t) (x t)) Finset.univ
  simp_rw [hsplit]
  have hProd :
      (∑ x : Fin m → Fin r, ∑ y : Fin m → Fin n → Bool,
          ∏ t : Fin m, Complex.normSq (W (x t) (y t))) =
        ∑ p : (Fin m → Fin r) × (Fin m → Fin n → Bool),
          ∏ t : Fin m, Complex.normSq (W (p.1 t) (p.2 t)) :=
    (Fintype.sum_prod_type (fun p : (Fin m → Fin r) × (Fin m → Fin n → Bool) =>
      ∏ t : Fin m, Complex.normSq (W (p.1 t) (p.2 t)))).symm
  rw [hProd]
  have hPair :
      ∑ p : (Fin m → Fin r) × (Fin m → Fin n → Bool),
          ∏ t : Fin m, Complex.normSq (W (p.1 t) (p.2 t)) =
        ∑ K : Fin m → (Fin r × (Fin n → Bool)),
          ∏ t : Fin m, Complex.normSq (W (K t).1 (K t).2) :=
    Fintype.sum_equiv (pairPiEquiv m r n) _ _ (fun _ => rfl)
  rw [hPair]
  have hpi :
      ∑ K : Fin m → (Fin r × (Fin n → Bool)),
          ∏ t : Fin m, Complex.normSq (W (K t).1 (K t).2) =
        ∏ _t : Fin m, ∑ p : Fin r × (Fin n → Bool), Complex.normSq (W p.1 p.2) := by
    rw [← Fintype.piFinset_univ]
    exact Finset.sum_prod_piFinset Finset.univ
      (fun (_ : Fin m) (p : Fin r × (Fin n → Bool)) => Complex.normSq (W p.1 p.2))
  rw [hpi]
  have hfactor : ∑ p : Fin r × (Fin n → Bool), Complex.normSq (W p.1 p.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact hW
  simp [hfactor]

/-- Sanity check 5: every normalized rank-`≤ r` (`r ≥ 1`) density matrix has Uhlmann fidelity
`1 ≥ 1 - ε` with itself for all `ε ≥ 0`. -/
theorem uhlmannFidelity_self_ge {n r : ℕ} (hr : 1 ≤ r)
    (W : Fin r → (Fin n → Bool) → ℂ)
    (hW : ∑ j : Fin r, ∑ x : Fin n → Bool, Complex.normSq (W j x) = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    HasUhlmannFidelityAtLeast (densityOfEnsemble W) (densityOfEnsemble W) (1 - ε) := by
  refine ⟨r, fun (p : (Fin n → Bool) × Fin r) => W p.2 p.1,
    fun (p : (Fin n → Bool) × Fin r) => W p.2 p.1, hr, ?_, ?_, ?_⟩
  · intro x y
    rfl
  · intro x y
    rfl
  · have hsum : (∑ x : Fin n → Bool, ∑ e : Fin r, star (W e x) * W e x) = (1 : ℂ) := by
      have hmul : ∀ (x : Fin n → Bool) (e : Fin r),
          star (W e x) * W e x = (Complex.normSq (W e x) : ℂ) := by
        intro x e
        rw [mul_comm]
        exact (ofReal_normSq_eq_mul_star (W e x)).symm
      simp_rw [hmul]
      rw [Finset.sum_comm]
      simp_rw [← Complex.ofReal_sum]
      rw [hW, Complex.ofReal_one]
    rw [hsum, Complex.normSq_one]
    linarith

end DriveCurated.Batch219.TC1133
