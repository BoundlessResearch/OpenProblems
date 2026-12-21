import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# CS-F-CPLX-0006 — Can Freivalds's matrix multiplication check be fully derandomized?

Is there a deterministic algorithm that, given $n \times n$ matrices $A, B, C$ either
1. with integer entries in $[-n^c, n^c]$, or
2. over a finite field $\mathbb{F}_q$ with $q = p^r \le n^c$ (represented explicitly as
   $\mathbb{F}_p[X]/(f)$ for a monic irreducible polynomial $f \in \mathbb{F}_p[X]$ of degree $r$),

(for any fixed constant $c \ge 1$) decides whether $AB = C$ in $\widetilde{O}(n^2)$ time,
i.e., $O(n^2 (\log n)^d)$ bit operations for a constant $d$?

## References
- Rūsiņš Freivalds, *Fast probabilistic algorithms*,
  MFCS 1979, LNCS 74, pp. 57–69.
- Huck Bennett, Karthik Gajulapalli, Alexander Golovnev, and Evelyn Warton,
  *Matrix Multiplication Verification Using Coding Theory*,
  arXiv:2309.16176 (2023; RANDOM 2024).
- Xiangle Chen,
  *Deterministic Verification and Computation of Real Matrix Products Have the Same Arithmetic Exponent*,
  arXiv:2611.34814 (2026).
-/

namespace Boundless.Curated.CS_F_CPLX_0006

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1), with `[1]` representing `0`. -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Signed binary encoding of an integer using `4` for the minus sign. -/
def encodeIntBin (z : ℤ) : List ℕ :=
  if z < 0 then 4 :: encodeNatBin z.natAbs else encodeNatBin z.natAbs

/-- Delimited binary encoding of an $n \times n$ integer matrix using `3` between entries. -/
def encodeIntMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : List ℕ :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      encodeIntBin (M i j) ++ [3]

/-- Canonical binary encoding of a bounded-integer MMV instance $(n, A, B, C)$ using `5`
as the matrix separator (`0` is reserved for blank). -/
def encodeMMVInstance (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℤ) : List ℕ :=
  encodeNatBin n ++ [5] ++ encodeIntMatrix n A ++ [5] ++
    encodeIntMatrix n B ++ [5] ++ encodeIntMatrix n C

/-- Binary encoding of a polynomial in $\mathbb{F}_p[X]$ by its first `len` coefficients
in $\{0, \dots, p - 1\}$, separated by `3`. -/
def encodePolyCoeffs {p : ℕ} [NeZero p] (len : ℕ) (g : Polynomial (ZMod p)) : List ℕ :=
  (List.finRange len).flatMap fun d =>
    encodeNatBin (g.coeff d.val).val ++ [3]

/-- Binary encoding of an $n \times n$ matrix over $\mathbb{F}_p[X]/(f)$ (each entry has
degree `< r`), using `4` between matrix entries and `3` between polynomial coefficients. -/
def encodeFFMatrix {p : ℕ} [NeZero p] (n r : ℕ)
    (M : Matrix (Fin n) (Fin n) (Polynomial (ZMod p))) : List ℕ :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      encodePolyCoeffs r (M i j) ++ [4]

/-- Canonical binary encoding of a finite-field MMV instance $(n, p, r, f, A, B, C)$ with
$q = p^r$, using `5` as the block separator (`0` is reserved for blank). -/
def encodeFFMMVInstance {p : ℕ} [NeZero p] (n r : ℕ) (f : Polynomial (ZMod p))
    (A B C : Matrix (Fin n) (Fin n) (Polynomial (ZMod p))) : List ℕ :=
  encodeNatBin n ++ [5] ++ encodeNatBin p ++ [5] ++ encodeNatBin r ++ [5] ++
    encodePolyCoeffs (r + 1) f ++ [5] ++
    encodeFFMatrix n r A ++ [5] ++ encodeFFMatrix n r B ++ [5] ++ encodeFFMatrix n r C

/-- Predicate asserting that every entry of an integer matrix `M` lies in $[-B, B]$. -/
def entriesBounded {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (B : ℤ) : Prop :=
  ∀ i j : Fin n, -B ≤ M i j ∧ M i j ≤ B

/-- Predicate asserting that every entry of a polynomial matrix `M` is in canonical
reduced form of degree `< r`. -/
def entriesDegLt {p : ℕ} {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial (ZMod p))) (r : ℕ) :
    Prop :=
  ∀ i j : Fin n, (M i j).natDegree < r

/-- Tape head movement direction on a deterministic multitape Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset induced by a head movement. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A deterministic multitape Turing machine with tape alphabet `{0, ..., alphabetSize - 1}`,
where `0` is blank and `1..5` encode inputs and outputs. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 6 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates → (Fin numTapes → Fin alphabetSize) →
      Fin numStates × (Fin numTapes → Fin alphabetSize × Move)

/-- Runtime configuration of a deterministic multitape Turing machine. -/
structure Config (M : DetTM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → ℕ
  heads : Fin M.numTapes → ℤ

/-- Initial configuration with `input` on tape `0` at positions `0, ..., len - 1` and all
other cells blank (`0`). -/
def DetTM.initConfig (M : DetTM) (input : List ℕ) : Config M where
  state := M.initState
  tapes := fun t pos =>
    if t.val = 0 then
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some sym => sym
        | none => 0
      else 0
    else 0
  heads := fun _ => 0

/-- Single deterministic step of `M` (idempotent once halted). -/
def DetTM.step (M : DetTM) (cfg : Config M) : Config M :=
  if M.isHalt cfg.state then
    cfg
  else
    let readSyms : Fin M.numTapes → Fin M.alphabetSize := fun t =>
      let sym := cfg.tapes t (cfg.heads t)
      if h : sym < M.alphabetSize then ⟨sym, h⟩ else ⟨0, by have := M.hAlpha; omega⟩
    let (nextState, actions) := M.transition cfg.state readSyms
    { state := nextState
      tapes := fun t pos =>
        if pos = cfg.heads t then (actions t).1.val else cfg.tapes t pos
      heads := fun t => cfg.heads t + (actions t).2.delta }

/-- Run `M` for `t` steps from the initial configuration on `input`. -/
def DetTM.run (M : DetTM) (input : List ℕ) : ℕ → Config M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/-- Bounded-integer domain: deterministic $\widetilde{O}(n^2)$-time verification of
$A B = C$ for $n \times n$ integer matrices with entries in $[-n^c, n^c]$. -/
def BoundedIntMMV : Prop :=
  ∀ c : ℕ, 1 ≤ c →
    ∃ (M : DetTM) (K d : ℕ), 0 < K ∧
      ∀ n : ℕ, 2 ≤ n →
        let B_bound : ℤ := (n : ℤ) ^ c
        ∀ A B C : Matrix (Fin n) (Fin n) ℤ,
          entriesBounded A B_bound →
          entriesBounded B B_bound →
          entriesBounded C B_bound →
          ∃ t ≤ K * n ^ 2 * (Nat.log 2 n + 1) ^ d,
            let cfg := M.run (encodeMMVInstance n A B C) t
            M.isHalt cfg.state = true ∧
            (cfg.tapes ⟨0, M.hTapes⟩ 0 = 2 ↔ A * B = C)

/-- Finite-field domain: deterministic $\widetilde{O}(n^2)$-time verification of $A B = C$
for $n \times n$ matrices over $\mathbb{F}_q \cong \mathbb{F}_p[X]/(f)$ with
$q = p^r \le n^c$, $p$ prime, $r \ge 1$, and $f \in \mathbb{F}_p[X]$ monic irreducible of
degree $r$. -/
def FiniteFieldMMV : Prop :=
  ∀ c : ℕ, 1 ≤ c →
    ∃ (M : DetTM) (K d : ℕ), 0 < K ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ (p : ℕ) (hp : Nat.Prime p) (r : ℕ),
          1 ≤ r → p ^ r ≤ n ^ c →
          ∀ f : Polynomial (ZMod p),
            f.Monic → Irreducible f → f.natDegree = r →
            ∀ A B C : Matrix (Fin n) (Fin n) (Polynomial (ZMod p)),
              entriesDegLt A r →
              entriesDegLt B r →
              entriesDegLt C r →
              letI : NeZero p := ⟨hp.ne_zero⟩
              ∃ t ≤ K * n ^ 2 * (Nat.log 2 n + 1) ^ d,
                let cfg := M.run (encodeFFMMVInstance n r f A B C) t
                M.isHalt cfg.state = true ∧
                (cfg.tapes ⟨0, M.hTapes⟩ 0 = 2 ↔
                  ∀ i j : Fin n, (A * B) i j %ₘ f = C i j %ₘ f)

/--
Full derandomization of Freivalds's matrix multiplication check across both input domains
(bounded integer matrices with entries in $[-n^c, n^c]$ and finite fields $\mathbb{F}_q$
with $q \le n^c$):
`BoundedIntMMV ∧ FiniteFieldMMV`.
-/
def OpenProblem : Prop :=
  BoundedIntMMV ∧ FiniteFieldMMV

end Boundless.Curated.CS_F_CPLX_0006
