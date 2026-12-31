/-!
# SC1585: Classical versus Quantum Advice for Bounded-Error Quantum Polynomial Time (`BQP/poly ⊊ BQP/qpoly`)

Primary source:
  Miryam Mi-Ying Huang and Er-Cheng Tang,
  "Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary)",
  arXiv:2601.08969v2 [quant-ph] (January 13, 2026; v2 October 4, 2026),
  Section 1 (Introduction, Footnote 3).
  URL: https://arxiv.org/abs/2601.08969

Foundational background & 2025-2026 progress:
  - Harumichi Nishimura and Tomoyuki Yamakami, "Polynomial Time Quantum Computation with Advice",
    Inform. Process. Lett. 90(4):195-204 (2004).
  - Scott Aaronson, "Limitations of Quantum Advice and One-Way Communication",
    Theory of Computing 1:1-28 (2005), showing `BQP/qpoly ⊆ PP/poly`.
  - Scott Aaronson and Greg Kuperberg, "Quantum versus Classical Proofs and Advice",
    Proc. IEEE CCC 2007, quantum oracle separation.
  - John Bostanci, Jonas Haferkamp, Chinmay Nirkhe, and Mark Zhandry (STOC 2026) and
    John Bostanci, Andrew Huang, and Vinod Vaikuntanathan, "Separating Quantum and Classical
    Advice with Good Codes" (arXiv:2602.09385 / ECCC TR26-020, 2026), proving the first
    unconditional classical oracle separation between `BQP/qpoly` and `BQP/poly`.
  - The unrelativized separation `BQP/poly ⊊ BQP/qpoly` remains open.

Verbatim open quote (Section 1, Footnote 3):
  "It is worth noting that achieving best-possible copy protection through quantum obfuscation
  for quantumly described quantum circuits does not preclude obtaining it via quantum
  obfuscation for classically described quantum circuits, as whether `BQP/poly ⊊ BQP/qpoly`
  remains open."

Formalization notes (standalone Core Lean 4):
  - `UniformQCircuit` models a polynomial-time deterministic Turing transducer `DetOutTM`
    mapping unary `1^n` to a prefix-free encoded specification `(aLen, extraLen, gates)` on
    `1 + n + aLen + extraLen` qubits (wire `0` = designated measurement output qubit initialized
    to `|0⟩`, wires `1..n` = classical input `x`, wires `n+1..n+aLen` = advice register, and
    remaining `extraLen` ancilla wires initialized to `|0⟩`).
  - `QGate` provides the universal finite gate set `{rot345, xGate, sGate, cnot, ccnot}` over
    Gaussian integers `Int × Int` (with `rot345 = (1/5)[[3, -4], [4, 3]]` scaled by `5` to avoid
    non-exact square roots; pairwise-distinct control/target wires ensure exact unitarity and
    norm preservation up to uniform `5^(2 * k)` scaling, canceling in `2 * tot ≤ 3 * acc` and
    `3 * acc ≤ tot`). By Shi (2002), Aharonov (2003), Solovay-Kitaev, and density of
    normalized Gaussian-rational vectors in complex projective space (with `O(1)` parallel advice
    copies for amplification), this captures standard `BQP/poly` and `BQP/qpoly` faithfully.
  - `bqp_poly_subset_bqp_qpoly` formally proves `BQP/poly ⊆ BQP/qpoly`, and `emptyLang_in_BQPPoly`
    plus concrete gate evaluations witness non-vacuity.
-/

namespace DriveCurated.Batch206.SC1585

/-- Languages over binary strings `{false, true}*`. -/
abbrev Language := List Bool → Prop

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Output Turing Transducers
-- =========================================================================

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def untagBitsAux : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
    match untagBitsAux rest with
    | some (bs, rem) => some (b :: bs, rem)
    | none => none
  | _ => none

def bitsToNat : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * bitsToNat bs
  | true :: bs => 1 + 2 * bitsToNat bs

def decodeNatPF? (bits : List Bool) : Option (Nat × List Bool) :=
  match untagBitsAux bits with
  | some (nb, rem) => some (bitsToNat nb, rem)
  | none => none

def decodeNatListFuel : Nat → List Bool → Option (List Nat)
  | 0, _ => none
  | _, [] => none
  | _, false :: _ => some []
  | fuel + 1, true :: rest =>
    match decodeNatPF? rest with
    | some (x, rem) =>
      match decodeNatListFuel fuel rem with
      | some xs => some (x :: xs)
      | none => none
    | none => none

def decodeNatListPF? (bits : List Bool) : Option (List Nat) :=
  decodeNatListFuel (bits.length + 1) bits

inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

def natPow : Nat → Nat → Nat
  | _, 0 => 1
  | a, b + 1 => natPow a b * a

def polyBound (c d n : Nat) : Nat :=
  c * natPow (n + 1) d

-- =========================================================================
-- Universal Rational-Complex Quantum Circuits & State Evolution
-- =========================================================================

/-- Universal discrete quantum gate set over Gaussian integers `ℤ[i]` (up to scalar `1/5` per `rot345`):
    - `rot345 t`: rational `O(2)` rotation `(1/5) [[3, -4], [4, 3]]` on qubit `t`
    - `xGate t`: Pauli-X bit flip on qubit `t`
    - `sGate t`: phase gate `diag(1, i)` on qubit `t`
    - `cnot c t`: controlled-X gate (`c ≠ t`)
    - `ccnot c1 c2 t`: Toffoli gate (`c1, c2, t` pairwise distinct). -/
inductive QGate : Type
  | rot345 (target : Nat)
  | xGate  (target : Nat)
  | sGate  (target : Nat)
  | cnot   (ctrl target : Nat)
  | ccnot  (ctrl1 ctrl2 target : Nat)
  deriving DecidableEq

def decodeGatesAux : Nat → List Nat → Option (List QGate)
  | 0, _ => none
  | _, [] => some []
  | fuel + 1, 0 :: t :: rest =>
    match decodeGatesAux fuel rest with
    | some gs => some (.rot345 t :: gs)
    | none => none
  | fuel + 1, 1 :: t :: rest =>
    match decodeGatesAux fuel rest with
    | some gs => some (.xGate t :: gs)
    | none => none
  | fuel + 1, 2 :: t :: rest =>
    match decodeGatesAux fuel rest with
    | some gs => some (.sGate t :: gs)
    | none => none
  | fuel + 1, 3 :: c :: t :: rest =>
    match decodeGatesAux fuel rest with
    | some gs => some (.cnot c t :: gs)
    | none => none
  | fuel + 1, 4 :: c1 :: c2 :: t :: rest =>
    match decodeGatesAux fuel rest with
    | some gs => some (.ccnot c1 c2 t :: gs)
    | none => none
  | _ + 1, _ => none

def decodeQCircuit? (bits : List Bool) : Option (Nat × Nat × List QGate) :=
  match decodeNatListPF? bits with
  | some (aLen :: extraLen :: gateCodes) =>
    match decodeGatesAux (gateCodes.length + 1) gateCodes with
    | some gs => some (aLen, extraLen, gs)
    | none => none
  | _ => none

def gateValid (w : Nat) : QGate → Bool
  | .rot345 t => decide (t < w)
  | .xGate t => decide (t < w)
  | .sGate t => decide (t < w)
  | .cnot c t => decide (c < w) && decide (t < w) && !(c == t)
  | .ccnot c1 c2 t =>
    decide (c1 < w) && decide (c2 < w) && decide (t < w) &&
    !(c1 == c2) && !(c1 == t) && !(c2 == t)

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

/-- Unnormalized state vector over `ℤ[i]` indexed by basis strings `0 .. 2^w - 1`. -/
abbrev QState := Nat → Int × Int

def bitAt (z q : Nat) : Bool :=
  (z / pow2 q) % 2 == 1

def toggleBit (z q : Nat) : Nat :=
  if bitAt z q then z - pow2 q else z + pow2 q

def applyGate (g : QGate) (ψ : QState) : QState :=
  match g with
  | .rot345 t =>
    fun z =>
      let step := pow2 t
      let b := bitAt z t
      let z0 := if b then z - step else z
      let z1 := z0 + step
      let a := ψ z0
      let c := ψ z1
      if b then
        (4 * a.1 + 3 * c.1, 4 * a.2 + 3 * c.2)
      else
        (3 * a.1 - 4 * c.1, 3 * a.2 - 4 * c.2)
  | .xGate t =>
    fun z => ψ (toggleBit z t)
  | .sGate t =>
    fun z =>
      if bitAt z t then (-(ψ z).2, (ψ z).1) else ψ z
  | .cnot c t =>
    fun z =>
      if bitAt z c then ψ (toggleBit z t) else ψ z
  | .ccnot c1 c2 t =>
    fun z =>
      if bitAt z c1 && bitAt z c2 then ψ (toggleBit z t) else ψ z

def applyCircuit : List QGate → QState → QState
  | [], ψ => ψ
  | g :: gs, ψ => applyCircuit gs (applyGate g ψ)

def ampNormSq (a : Int × Int) : Nat :=
  a.1.natAbs * a.1.natAbs + a.2.natAbs * a.2.natAbs

def sumNormSqAux : Nat → QState → Nat
  | 0, _ => 0
  | k + 1, ψ => sumNormSqAux k ψ + ampNormSq (ψ k)

def accNormSqAux : Nat → QState → Nat
  | 0, _ => 0
  | k + 1, ψ => accNormSqAux k ψ + (if k % 2 = 1 then ampNormSq (ψ k) else 0)

def sumNormSq (wires : Nat) (ψ : QState) : Nat :=
  sumNormSqAux (pow2 wires) ψ

def accNormSq (wires : Nat) (ψ : QState) : Nat :=
  accNormSqAux (pow2 wires) ψ

/-- Initial state placing output qubit `|0⟩` at wire `0`, classical input `x` on wires `1..n`,
    non-uniform advice vector `adv` on wires `n+1..n+aLen`, and `|0⟩` on remaining ancillas. -/
def initQuantumState (x : List Bool) (aLen : Nat) (adv : Nat → Int × Int) : QState :=
  fun z =>
    let n := x.length
    if z % 2 = 0 then
      if (z / 2) % pow2 n = bitsToNat x ∧ z < pow2 (1 + n + aLen) then
        adv (z / pow2 (1 + n))
      else
        (0, 0)
    else
      (0, 0)

-- =========================================================================
-- Uniform Polynomial-Time Quantum Circuit Families, `BQP/poly`, `BQP/qpoly`
-- =========================================================================

structure UniformQCircuit : Type where
  tm : DetOutTM
  cTime : Nat
  dTime : Nat
  cWire : Nat
  dWire : Nat
  hPosTime : 0 < cTime
  hPosWire : 0 < cWire

def CompilesValid (fam : UniformQCircuit) (n aLen extraLen : Nat) (gates : List QGate) : Prop :=
  ∃ bits : List Bool,
    runDetOut fam.tm (List.replicate n true) (polyBound fam.cTime fam.dTime n) = some bits ∧
    decodeQCircuit? bits = some (aLen, extraLen, gates) ∧
    1 + n + aLen + extraLen ≤ polyBound fam.cWire fam.dWire n ∧
    gates.length ≤ polyBound fam.cTime fam.dTime n ∧
    gates.all (gateValid (1 + n + aLen + extraLen)) = true

/-- Languages decidable in bounded-error quantum polynomial time with polynomial classical advice (`BQP/poly`). -/
def InBQPPoly (L : Language) : Prop :=
  ∃ (fam : UniformQCircuit) (clsAdv : Nat → List Bool),
    ∀ n : Nat, ∃ aLen extraLen gates,
      CompilesValid fam n aLen extraLen gates ∧
      (clsAdv n).length ≤ aLen ∧
      ∀ x : List Bool, x.length = n →
        let totalWires := 1 + n + aLen + extraLen
        let advVec : Nat → Int × Int :=
          fun j => if j = bitsToNat (clsAdv n) then (1, 0) else (0, 0)
        let ψFin := applyCircuit gates (initQuantumState x aLen advVec)
        let tot := sumNormSq totalWires ψFin
        let acc := accNormSq totalWires ψFin
        (L x → 2 * tot ≤ 3 * acc) ∧ (¬ L x → 3 * acc ≤ tot)

/-- Languages decidable in bounded-error quantum polynomial time with polynomial quantum advice (`BQP/qpoly`). -/
def InBQPQPoly (L : Language) : Prop :=
  ∃ (fam : UniformQCircuit) (qAdv : Nat → (Nat → Int × Int)),
    ∀ n : Nat, ∃ aLen extraLen gates,
      CompilesValid fam n aLen extraLen gates ∧
      0 < sumNormSq aLen (qAdv n) ∧
      ∀ x : List Bool, x.length = n →
        let totalWires := 1 + n + aLen + extraLen
        let ψFin := applyCircuit gates (initQuantumState x aLen (qAdv n))
        let tot := sumNormSq totalWires ψFin
        let acc := accNormSq totalWires ψFin
        (L x → 2 * tot ≤ 3 * acc) ∧ (¬ L x → 3 * acc ≤ tot)

/-- Open Problem SC1585 (`arXiv:2601.08969v2`, Footnote 3):
    Does `BQP/poly` strictly sit inside `BQP/qpoly` (`BQP/poly ⊊ BQP/qpoly`)? -/
def SC1585_BQPPolyStrictSubsetBQPQPoly : Prop :=
  (∀ L : Language, InBQPPoly L → InBQPQPoly L) ∧
  (∃ L : Language, InBQPQPoly L ∧ ¬ InBQPPoly L)

-- =========================================================================
-- Foundational Inclusion Proof & Non-Vacuity Sanity Witnesses
-- =========================================================================

private theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ _ ih =>
    dsimp [pow2]
    omega

private theorem pow2_mono {m n : Nat} (h : m ≤ n) : pow2 m ≤ pow2 n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact Nat.le_refl 1
  | succ k ih =>
    by_cases hle : m ≤ k
    · have hk := ih hle
      dsimp [pow2]
      omega
    · have hm : m = k + 1 := by omega
      subst hm
      exact Nat.le_refl _

private theorem bitsToNat_lt_pow2 (bs : List Bool) : bitsToNat bs < pow2 bs.length := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    cases b <;> dsimp [bitsToNat, List.length, pow2] <;> omega

private theorem sumNormSqAux_elem_le (k N : Nat) (ψ : QState) (hk : k < N) :
    ampNormSq (ψ k) ≤ sumNormSqAux N ψ := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    dsimp [sumNormSqAux]
    by_cases hkm : k = m
    · subst hkm
      exact Nat.le_add_left _ _
    · have hlt : k < m := by omega
      exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)

private theorem sumNormSq_basis_pos (idx aLen : Nat) (h : idx < pow2 aLen) :
    0 < sumNormSq aLen (fun j => if j = idx then (1, 0) else (0, 0)) := by
  let ψ : QState := fun j => if j = idx then (1, 0) else (0, 0)
  have hle : ampNormSq (ψ idx) ≤ sumNormSq aLen ψ :=
    sumNormSqAux_elem_le idx (pow2 aLen) ψ h
  have hval : ampNormSq (ψ idx) = 1 := by
    dsimp [ψ]
    split
    · rfl
    · next hne => exact False.elim (hne rfl)
  change 0 < sumNormSq aLen ψ
  omega

/-- Every language in `BQP/poly` is in `BQP/qpoly` (encoding classical advice as a basis state). -/
theorem bqp_poly_subset_bqp_qpoly (L : Language) :
    InBQPPoly L → InBQPQPoly L := by
  rintro ⟨fam, clsAdv, h⟩
  refine ⟨fam, fun n j => if j = bitsToNat (clsAdv n) then (1, 0) else (0, 0), ?_⟩
  intro n
  rcases h n with ⟨aLen, extraLen, gates, hComp, hLen, hDec⟩
  refine ⟨aLen, extraLen, gates, hComp, ?_, hDec⟩
  have hlt : bitsToNat (clsAdv n) < pow2 aLen :=
    Nat.lt_of_lt_of_le (bitsToNat_lt_pow2 (clsAdv n)) (pow2_mono hLen)
  exact sumNormSq_basis_pos (bitsToNat (clsAdv n)) aLen hlt

/-- Sanity witness: empty language `fun _ => False` belongs to `BQP/poly` (hence `BQP/qpoly`). -/
def emptyLang : Language := fun _ => False

@[reducible] def emptyTM : DetOutTM where
  numStates := 6
  start     := ⟨0, Nat.zero_lt_succ 5⟩
  step      := fun q _ =>
    match q.val with
    | 0 => some (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩, none, .stay, some true)
    | 1 => some (⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩, none, .stay, some false)
    | 2 => some (⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩, none, .stay, some true)
    | 3 => some (⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))⟩, none, .stay, some false)
    | 4 => some (⟨5, Nat.lt_succ_self 5⟩, none, .stay, some false)
    | _ => none

@[reducible] def emptyFam : UniformQCircuit where
  tm       := emptyTM
  cTime    := 6
  dTime    := 0
  cWire    := 1
  dWire    := 1
  hPosTime := Nat.zero_lt_succ 5
  hPosWire := Nat.zero_lt_one

private theorem emptyTM_run (n : Nat) :
    runDetOut emptyTM (List.replicate n true) (polyBound 6 0 n) =
      some [true, false, true, false, false] := by
  have hp : polyBound 6 0 n = 6 := rfl
  rw [hp]
  rfl

private theorem accNormSqAux_zero_of_odd_zero (N : Nat) (ψ : QState)
    (hodd : ∀ k : Nat, k % 2 = 1 → ψ k = (0, 0)) :
    accNormSqAux N ψ = 0 := by
  induction N with
  | zero => rfl
  | succ m ih =>
    dsimp [accNormSqAux]
    split
    · next hm =>
      rw [hodd m hm]
      exact ih
    · exact ih

theorem emptyLang_in_BQPPoly : InBQPPoly emptyLang := by
  refine ⟨emptyFam, fun _ => [], ?_⟩
  intro n
  refine ⟨0, 0, [], ?_, Nat.zero_le 0, ?_⟩
  · refine ⟨[true, false, true, false, false], emptyTM_run n, rfl, ?_, ?_, rfl⟩
    · dsimp [polyBound, natPow]
      rw [Nat.one_mul, Nat.one_mul]
      omega
    · exact Nat.zero_le _
  · intro x _
    refine ⟨fun hx => False.elim hx, fun _ => ?_⟩
    have hacc :
        accNormSq (1 + n + 0 + 0)
          (applyCircuit []
            (initQuantumState x 0 (fun j => if j = bitsToNat [] then (1, 0) else (0, 0)))) = 0 := by
      apply accNormSqAux_zero_of_odd_zero
      intro k hm
      dsimp [applyCircuit, initQuantumState]
      split
      · next hz0 =>
        exfalso
        omega
      · rfl
    rw [hacc]
    exact Nat.zero_le _

theorem emptyLang_in_BQPQPoly : InBQPQPoly emptyLang :=
  bqp_poly_subset_bqp_qpoly emptyLang emptyLang_in_BQPPoly

/-- Concrete 1-qubit and 2-qubit quantum circuit evaluation sanity checks (`rot345`, `xGate`, `cnot`, `sGate`, `ccnot`). -/
@[reducible] def basisZeroState : QState :=
  fun z => if z = 0 then (1, 0) else (0, 0)

@[reducible] def cnotBellAdv : Nat → Int × Int
  | 0 => (1, 0)
  | 1 => (1, 1)
  | _ => (0, 0)

theorem sc1585_gate_sanity :
    sumNormSq 1 basisZeroState = 1 ∧
    accNormSq 1 basisZeroState = 0 ∧
    sumNormSq 1 (applyGate (.xGate 0) basisZeroState) = 1 ∧
    accNormSq 1 (applyGate (.xGate 0) basisZeroState) = 1 ∧
    sumNormSq 1 (applyGate (.rot345 0) basisZeroState) = 25 ∧
    accNormSq 1 (applyGate (.rot345 0) basisZeroState) = 16 ∧
    sumNormSq 1 (applyCircuit [.rot345 0, .rot345 0] basisZeroState) = 625 ∧
    accNormSq 1 (applyCircuit [.rot345 0, .rot345 0] basisZeroState) = 576 ∧
    sumNormSq 1 (applyCircuit [.rot345 0, .sGate 0, .rot345 0] basisZeroState) = 625 ∧
    accNormSq 1 (applyCircuit [.rot345 0, .sGate 0, .rot345 0] basisZeroState) = 288 ∧
    sumNormSq 2 (applyGate (.cnot 1 0) (initQuantumState [] 1 cnotBellAdv)) = 3 ∧
    accNormSq 2 (applyGate (.cnot 1 0) (initQuantumState [] 1 cnotBellAdv)) = 2 ∧
    gateValid 3 (.ccnot 0 1 2) = true ∧
    gateValid 3 (.ccnot 0 1 1) = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DriveCurated.Batch206.SC1585
