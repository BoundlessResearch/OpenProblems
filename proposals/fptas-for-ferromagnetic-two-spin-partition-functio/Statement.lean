/-!
# TC1204: FPTAS for Ferromagnetic Two-Spin Partition Functions up to the Critical Threshold

Primary source:
  Heng Guo, Jingcheng Liu, and Pinyan Lu,
  "Zeros of ferromagnetic 2-spin systems",
  arXiv:1907.06156v1 [cs.DS] (July 14, 2019), Section 1, Conjecture 1 ([GL18]).
  URL: https://arxiv.org/abs/1907.06156

Verbatim open quote (arXiv:1907.06156v1, Section 1, Conjecture 1):
  "Let β, γ, λ be positive parameters such that β >= γ and β γ > 1. If λ <= λ_c where
   λ_c := (β / γ)^{d_c} and d_c := sqrt(β γ) / (sqrt(β γ) - 1), then a fully polynomial-time
   approximation scheme (FPTAS) exists for Z_{spin}."

Immediately following sentence:
  "Conjecture 1 is confirmed in [GL18] for the case of γ <= 1."

Formalization notes:
  - Self-contained (core Lean 4, zero external imports; standard one-tape Turing machine model,
    `FP`, and prefix-free graph/rational encodings included directly).
  - Re-formalized faithfully from Equation (2) (`eqn:weight` and `eqn:Z`) of `arXiv:1907.06156v1`,
    fixing a critical bug in Batch 236 `Domain6_TheoryCS.lean`:
    `spinConfigWeight` previously assigned `β` to `(1, 1)`-edges and `γ` to `(0, 0)`-edges,
    contradicting `w(σ) = β^{m_0(σ)} γ^{m_1(σ)} λ^{n_1(σ)}` (and inverting the ferromagnetic
    external-field regime relative to `β ≥ γ`).
  - Preserves the exact Dedekind rational-bracket encoding of `λ ≤ (β/γ)^{√(βγ)/(√(βγ)-1)}`:
    for all integers `p > q ≥ 1` with `(p - q)^2 β γ ≥ p^2` (equivalently `p/q ≥ d_c`),
    `λ^q γ^p ≤ β^p`.
  - Sanity theorems verify both the 1-vertex partition function `Z_spin = 2` and the `(0, 0)` vs
    `(1, 1)` asymmetry on `K_2` (`w(0, 0) = β = 3`, `w(1, 1) = γ = 2`, `Z_spin(K_2; 3, 2, 1) = 7`).
-/

namespace DriveCurated.Batch236.TC1204

/-- Languages over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state and move. -/
inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Transition table: state, scanned cell, choice bit. -/
abbrev Table (q : Nat) := Fin (q + 1) → Cell → Bool → Instruction q

/-- Run with fuel; the choice bit at a step is `choose` of the remaining fuel. -/
def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Recognition within time bound `T` (deterministic when `branching = false`). -/
def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Deterministic polynomial time `P`. -/
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary prefix-free natural number encoding `1^k 0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary encoding, no trailing zero. -/
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- Polynomial-time computable functions `FP`. -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-- Adjacency matrix on `n` vertices. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- Simple undirected graph: loopless and symmetric. -/
def Simple {n : Nat} (g : Graph n) : Prop :=
  (∀ v, g v v = false) ∧ ∀ u v, g u v = g v u

/-- `encodeNat n` followed by the adjacency matrix row by row. -/
def encodeGraph {n : Nat} (g : Graph n) : List Bool :=
  encodeNat n ++ (List.finRange n).flatMap fun i => (List.finRange n).map fun j => g i j

/-- Exact positive rational number `num / den` (`num > 0`, `den > 0`). -/
structure PosRat where
  num : Nat
  den : Nat
  numPos : 0 < num
  denPos : 0 < den

def PosRat.one : PosRat := ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩

def PosRat.mul (a b : PosRat) : PosRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.numPos b.numPos, Nat.mul_pos a.denPos b.denPos⟩

def PosRat.add (a b : PosRat) : PosRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
    Nat.add_pos_left (Nat.mul_pos a.numPos b.denPos) _,
    Nat.mul_pos a.denPos b.denPos⟩

def PosRat.pow (a : PosRat) : Nat → PosRat
  | 0 => PosRat.one
  | k + 1 => PosRat.mul a (PosRat.pow a k)

def PosRat.le (a b : PosRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

def PosRat.lt (a b : PosRat) : Prop :=
  a.num * b.den < b.num * a.den

/-- Weight of a single spin configuration `σ : Fin n → Bool` on graph `g` (`eqn:weight`):
    `w(σ) = β^{m_0(σ)} γ^{m_1(σ)} λ^{n_1(σ)}`, where `m_0(σ)` counts `(false, false)` edges,
    `m_1(σ)` counts `(true, true)` edges, and `n_1(σ)` counts `true` vertices. -/
def spinConfigWeight {n : Nat} (g : Graph n) (beta gamma lam : PosRat)
    (sigma : Fin n → Bool) : PosRat :=
  let vWeight := (List.finRange n).foldl
    (fun acc v => if sigma v then PosRat.mul acc lam else acc) PosRat.one
  (List.finRange n).foldl
    (fun acc u =>
      (List.finRange n).foldl
        (fun acc2 v =>
          if u.val < v.val && g u v then
            if !sigma u && !sigma v then PosRat.mul acc2 beta
            else if sigma u && sigma v then PosRat.mul acc2 gamma
            else acc2
          else acc2) acc) vWeight

/-- Exact ferromagnetic 2-spin partition function `Z_spin(g; β, γ, λ)` summed over
    all `2^n` spin configurations (`eqn:Z`). -/
def ZSpin {n : Nat} (g : Graph n) (beta gamma lam : PosRat) : PosRat :=
  let configs := (List.range (2 ^ n)).map (fun mask (v : Fin n) => ((mask / (2 ^ v.val)) % 2) == 1)
  match configs with
  | [] => PosRat.one
  | c0 :: cs => cs.foldl (fun acc c => PosRat.add acc (spinConfigWeight g beta gamma lam c))
      (spinConfigWeight g beta gamma lam c0)

/-- Exact condition `λ ≤ λ_c = (β / γ)^{√(βγ) / (√(βγ) - 1)}` via rational upper brackets
    `p / q ≥ d_c` (equivalently `p > q ≥ 1` and `(p - q)^2 β γ ≥ p^2`), requiring
    `λ^q γ^p ≤ β^p`. -/
def BelowCriticalThreshold (beta gamma lam : PosRat) : Prop :=
  ∀ (p q : Nat) (_ : q ≥ 1) (_ : p > q),
    PosRat.le (PosRat.mul ⟨p * p, 1, Nat.mul_pos (by omega) (by omega), Nat.zero_lt_one⟩ PosRat.one)
      (PosRat.mul ⟨(p - q) * (p - q), 1, Nat.mul_pos (by omega) (by omega), Nat.zero_lt_one⟩
        (PosRat.mul beta gamma)) →
    PosRat.le (PosRat.mul (PosRat.pow lam q) (PosRat.pow gamma p)) (PosRat.pow beta p)

/-- Decode a binary output string as a positive rational `(num + 1) / (den + 1)`. -/
def encodesPosRat (bits : List Bool) (r : PosRat) : Prop :=
  bits = pair (binary (r.num - 1)) (binary (r.den - 1))

/-- Existence of a deterministic FPTAS for `ZSpin` at fixed parameters `(β, γ, λ)`. -/
def HasFPTASForZSpin (beta gamma lam : PosRat) : Prop :=
  ∃ alg : List Bool → List Bool,
    FP alg ∧
    ∀ (n epsInv : Nat) (g : Graph n),
      n ≥ 1 → ∀ (_ : epsInv ≥ 2), Simple g →
      ∃ Zhat : PosRat,
        encodesPosRat (alg (pair (encodeGraph g) (encodeNat epsInv))) Zhat ∧
        PosRat.le
          (PosRat.mul ⟨epsInv - 1, epsInv, by omega, by omega⟩ (ZSpin g beta gamma lam))
          Zhat ∧
        PosRat.le Zhat
          (PosRat.mul ⟨epsInv + 1, epsInv, by omega, by omega⟩ (ZSpin g beta gamma lam))

/--
Open Problem TC1204 (Guo, Liu, and Lu, `arXiv:1907.06156v1`, Section 1, Conjecture 1):
For all positive rational parameters `β, γ, λ` with `β ≥ γ`, `β γ > 1`, and `λ ≤ λ_c`,
does an FPTAS exist for `Z_spin`?
-/
def FerromagneticTwoSpinFPTAS : Prop :=
  ∀ beta gamma lam : PosRat,
    PosRat.le gamma beta →
    PosRat.lt PosRat.one (PosRat.mul beta gamma) →
    BelowCriticalThreshold beta gamma lam →
    HasFPTASForZSpin beta gamma lam

/-- Sanity witness 1: on the 1-vertex edgeless graph with `β = 2, γ = 2, λ = 1`,
    the partition function equals `2`. -/
theorem tc1204_sanity_witness :
    let g : Graph 1 := fun _ _ => false
    let two : PosRat := ⟨2, 1, by decide, by decide⟩
    let z := ZSpin g two two PosRat.one
    z.num * 1 = 2 * z.den := by
  decide

/-- Sanity witness 2: on `K₂` with `β = 3, γ = 2, λ = 1`, the `(0, 0)` configuration has weight
    `β = 3`, the `(1, 1)` configuration has weight `γ = 2`, and `Z_spin(K₂; 3, 2, 1) = 7`. -/
theorem tc1204_sanity_asymmetry :
    let k2 : Graph 2 := fun u v => u.val != v.val
    let three : PosRat := ⟨3, 1, by decide, by decide⟩
    let two : PosRat := ⟨2, 1, by decide, by decide⟩
    let w0 := spinConfigWeight k2 three two PosRat.one (fun _ => false)
    let w1 := spinConfigWeight k2 three two PosRat.one (fun _ => true)
    let z := ZSpin k2 three two PosRat.one
    w0.num * 1 = 3 * w0.den ∧ w1.num * 1 = 2 * w1.den ∧ z.num * 1 = 7 * z.den := by
  decide

end DriveCurated.Batch236.TC1204
