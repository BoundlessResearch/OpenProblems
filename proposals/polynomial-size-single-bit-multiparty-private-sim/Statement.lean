/-!
# SC1518 — Polynomial-Size and Sub-Quasipolynomial Single-Bit Multiparty PSM Protocols

Primary source:
  Marshall Ball, Vladimir Podolskii, and Morgan Prior (2026),
  "Quasipolynomial-size Private Simultaneous Messages, Improved PIR and LDC",
  arXiv:2612.15483v1 [cs.CC, cs.CR] (December 2026), Section 1.4 ("Open problems"),
  Section 2 (Definition 1), and Section 4 (Remark 21).
  URL: https://arxiv.org/abs/2612.15483

Verbatim open quote (`v2/intro.tex` Section 1.4 L312):
  "Within our approach both the number of masked products and the number of terms of the
   low-degree remainder are $n^{\Theta(\log n)}$ (Remark~\ref{rem:bound}), so new ideas
   are needed even for $n^{o(\log n)}$."

Immediately preceding and following sentences (`v2/intro.tex` L312):
  Preceding: "\item \emph{Polynomial size.} Does every function have a PSM protocol with
              communication $n^{O(1)}$?"
  Following: "The best lower bounds are quadratic."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 189 `Module03_SecurityCryptoDP.lean`'s trivial tautology (`n0 := 1`,
    `improvedComm := eps * totalPSMCommCost p`, unconstrained `totalPSMCommCost` / `bestKnownBound`,
    missing single-bit PSM semantics).
  - Faithfully models an `n`-party single-bit Private Simultaneous Messages (PSM) protocol
    (equivalently, a perfect Decomposable Randomized Encoding, `v2/prelims.tex` Definition 1):
    finite nonempty shared randomness `Fin randCount`, per-party fixed bit-lengths `msgLen : Fin n → Nat`,
    local encoders `enc : (i : Fin n) → Bool → Fin randCount → List Bool` of length `msgLen i`,
    and referee decoder `dec : List (List Bool) → Bool`.
  - Perfect correctness holds for every input `x : Fin n → Bool` and every shared seed `r`.
  - Perfect privacy requires identical transcript distributions over uniform `r : Fin randCount`
    for every pair `x, x'` with `f x = f x'`, expressed exactly via finite seed frequency counts
    `transcriptCount P x t = transcriptCount P x' t`.
  - Formalizes both the headline polynomial-size question (`PolynomialSizePSM`: `totalComm P ≤ C * n ^ k`)
    and the intermediate sub-quasipolynomial barrier (`SubQuasipolySizePSM`: `(totalComm P) ^ k ≤ 2 ^ ((bitLen n) ^ 2)`
    for all `k ≥ 1` and sufficiently large `n`, capturing `2^{o(log^2 n)} = n^{o(log n)}`).
  - Verified non-vacuity sanity proofs (`sc1518_sanity_xor2` and `sc1518_sanity_xor2_optimal`)
    construct an explicit valid 2-party XOR protocol of total communication `2` and prove that no
    valid 2-party XOR protocol can use total communication `< 2`.
-/

namespace DriveCurated.Batch189.SC1518

/-! ### Elementary Helpers -/

def boolNot : Bool → Bool
  | false => true
  | true => false

def boolEq : Bool → Bool → Bool
  | false, false => true
  | true, true => true
  | _, _ => false

def boolListEq : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => boolEq a b && boolListEq as bs
  | _, _ => false

def transcriptEq : List (List Bool) → List (List Bool) → Bool
  | [], [] => true
  | x :: xs, y :: ys => boolListEq x y && transcriptEq xs ys
  | _, _ => false

def listFromFin {α : Type} : {k : Nat} → (Fin k → α) → List α
  | 0, _ => []
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ :: listFromFin (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFinNat (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def countFin : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, p =>
      (if p ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) +
      countFin (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1
decreasing_by omega

/-! ### Single-Bit Multiparty PSM Model -/

/-- An `n`-party single-bit Private Simultaneous Messages (PSM) protocol with finite
    uniform shared randomness `Fin randCount` (`0 < randCount`) and fixed per-party
    message lengths `msgLen i`. -/
structure SingleBitPSM (n : Nat) where
  randCount : Nat
  randPos : 0 < randCount
  msgLen : Fin n → Nat
  enc : (i : Fin n) → Bool → Fin randCount → List Bool
  encLen : ∀ (i : Fin n) (b : Bool) (r : Fin randCount), (enc i b r).length = msgLen i
  dec : List (List Bool) → Bool

/-- Total communication complexity `c_1 + ... + c_n` in bits. -/
def totalComm {n : Nat} (P : SingleBitPSM n) : Nat :=
  sumFinNat P.msgLen

/-- Joint message transcript `(M_0(x_0, r), ..., M_{n-1}(x_{n-1}, r))` for input `x` and seed `r`. -/
def evalTranscript {n : Nat} (P : SingleBitPSM n) (x : Fin n → Bool)
    (r : Fin P.randCount) : List (List Bool) :=
  listFromFin (fun i => P.enc i (x i) r)

/-- Exact number of seeds `r : Fin P.randCount` yielding transcript `t` on input `x`. -/
def transcriptCount {n : Nat} (P : SingleBitPSM n) (x : Fin n → Bool)
    (t : List (List Bool)) : Nat :=
  countFin (fun r : Fin P.randCount => transcriptEq (evalTranscript P x r) t)

/-- Perfect correctness: the referee recovers `f x` for every input `x` and every seed `r`. -/
def IsCorrect {n : Nat} (P : SingleBitPSM n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x : Fin n → Bool) (r : Fin P.randCount),
    P.dec (evalTranscript P x r) = f x

/-- Perfect privacy: for every `x, x'` with `f x = f x'`, the transcript distributions
    under uniform `r : Fin P.randCount` are identical. -/
def IsPerfectlyPrivate {n : Nat} (P : SingleBitPSM n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x x' : Fin n → Bool), f x = f x' →
    ∀ t : List (List Bool), transcriptCount P x t = transcriptCount P x' t

/-- A perfectly correct and perfectly private single-bit PSM protocol for `f`. -/
def ValidPSM {n : Nat} (P : SingleBitPSM n) (f : (Fin n → Bool) → Bool) : Prop :=
  IsCorrect P f ∧ IsPerfectlyPrivate P f

/-! ### Open Problems (`arXiv:2612.15483v1`, Section 1.4) -/

/--
**SC1518 (`arXiv:2612.15483v1`, Section 1.4, "Polynomial size"):**
Does every Boolean function `f : {0,1}^n → {0,1}` have an `n`-party single-bit PSM protocol
with polynomial total communication `n^{O(1)}`?
-/
def PolynomialSizePSM : Prop :=
  ∃ C k : Nat, 1 ≤ C ∧ 1 ≤ k ∧
    ∀ n : Nat, 2 ≤ n → ∀ f : (Fin n → Bool) → Bool,
      ∃ P : SingleBitPSM n, ValidPSM P f ∧ totalComm P ≤ C * n ^ k

/--
**SC1518 (Sub-quasipolynomial barrier, `arXiv:2612.15483v1`, Section 1.4):**
Does every Boolean function `f : {0,1}^n → {0,1}` have an `n`-party single-bit PSM protocol
with communication `n^{o(log n)} = 2^{o(log^2 n)}`, i.e., for every fixed integer `k ≥ 1`,
eventually `(totalComm P) ^ k ≤ 2 ^ ((bitLen n) ^ 2)`?
-/
def SubQuasipolySizePSM : Prop :=
  ∀ k : Nat, 1 ≤ k → ∃ n0 : Nat, 2 ≤ n0 ∧
    ∀ n : Nat, n0 ≤ n → ∀ f : (Fin n → Bool) → Bool,
      ∃ P : SingleBitPSM n, ValidPSM P f ∧ ((totalComm P) ^ k) ≤ 2 ^ ((bitLen n) ^ 2)

/-! ### Non-Vacuity Sanity Witnesses -/

private abbrev idx0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩

private abbrev idx1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

private def boolXor : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

private def xor2Fn (x : Fin 2 → Bool) : Bool :=
  boolXor (x idx0) (x idx1)

private def xor2Mask (b : Bool) (r : Fin 2) : List Bool :=
  match r.val with
  | 0 => [b]
  | _ => [boolNot b]

private def xor2Dec : List (List Bool) → Bool
  | [b0 :: _, b1 :: _] => boolXor b0 b1
  | _ => false

private def xor2Protocol : SingleBitPSM 2 where
  randCount := 2
  randPos := by omega
  msgLen := fun _ => 1
  enc := fun _ b r => xor2Mask b r
  encLen := by
    intro _ b r
    rcases r with ⟨v, _⟩
    cases v <;> rfl
  dec := xor2Dec

private theorem bool_dichotomy (b : Bool) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem xor2Count_eq (x : Fin 2 → Bool) (t : List (List Bool)) :
    transcriptCount xor2Protocol x t =
      (if transcriptEq [[x idx0], [x idx1]] t then 1 else 0) +
      (if transcriptEq [[boolNot (x idx0)], [boolNot (x idx1)]] t then 1 else 0) :=
  rfl

/-- Sanity witness 1: the standard 1-bit-masked 2-party XOR protocol (`xor2Protocol`) is a valid
    single-bit PSM protocol with `totalComm = 2` (and `bitLen 4 = 3`). -/
theorem sc1518_sanity_xor2 :
    bitLen 4 = 3 ∧
    totalComm xor2Protocol = 2 ∧
    ValidPSM xor2Protocol xor2Fn := by
  refine ⟨by simp [bitLen], rfl, ?_, ?_⟩
  · intro x r
    change xor2Dec [xor2Mask (x idx0) r, xor2Mask (x idx1) r] = boolXor (x idx0) (x idx1)
    rcases bool_dichotomy (x idx0) with h0 | h0 <;>
    rcases bool_dichotomy (x idx1) with h1 | h1 <;>
    rw [h0, h1] <;>
    · rcases r with ⟨v, hv⟩
      cases v with
      | zero => rfl
      | succ v' =>
          cases v' with
          | zero => rfl
          | succ k => exact absurd hv (by change ¬ k + 2 < 2; omega)
  · intro x x' hfx t
    rw [xor2Count_eq x t, xor2Count_eq x' t]
    dsimp only [xor2Fn] at hfx
    rcases bool_dichotomy (x idx0) with hx0 | hx0 <;>
    rcases bool_dichotomy (x idx1) with hx1 | hx1 <;>
    rcases bool_dichotomy (x' idx0) with hx0' | hx0' <;>
    rcases bool_dichotomy (x' idx1) with hx1' | hx1' <;>
    rw [hx0, hx1, hx0', hx1'] at hfx ⊢ <;>
    dsimp only [boolXor] at hfx <;>
    first
    | exact absurd hfx (by decide)
    | exact rfl
    | (dsimp only [boolNot]; exact Nat.add_comm _ _)

private theorem list_eq_nil_of_length_zero {α : Type} :
    ∀ l : List α, l.length = 0 → l = []
  | [], _ => rfl
  | _ :: _, h => by simp at h

private def twoBit (b0 b1 : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => b0
  | ⟨_ + 1, _⟩ => b1

private theorem xor2_ff : xor2Fn (twoBit false false) = false := rfl
private theorem xor2_tf : xor2Fn (twoBit true false) = true := rfl
private theorem xor2_ft : xor2Fn (twoBit false true) = true := rfl

/-- Sanity witness 2: every valid 2-party PSM protocol for `xor2Fn` requires at least `2` bits
    of total communication (matching `totalComm xor2Protocol = 2`). -/
theorem sc1518_sanity_xor2_optimal (P : SingleBitPSM 2) (hValid : ValidPSM P xor2Fn) :
    2 ≤ totalComm P := by
  apply Nat.le_of_not_lt
  intro hLt
  have hSum : P.msgLen idx0 + P.msgLen idx1 < 2 := by
    change P.msgLen idx0 + (P.msgLen idx1 + 0) < 2 at hLt
    omega
  have hZero : P.msgLen idx0 = 0 ∨ P.msgLen idx1 = 0 := by omega
  let r0 : Fin P.randCount := ⟨0, P.randPos⟩
  rcases hZero with hm0 | hm1
  · have he0 : P.enc idx0 false r0 = [] :=
      list_eq_nil_of_length_zero _ (by rw [P.encLen, hm0])
    have he1 : P.enc idx0 true r0 = [] :=
      list_eq_nil_of_length_zero _ (by rw [P.encLen, hm0])
    have ht : evalTranscript P (twoBit false false) r0 = evalTranscript P (twoBit true false) r0 := by
      change [P.enc idx0 false r0, P.enc idx1 false r0] = [P.enc idx0 true r0, P.enc idx1 false r0]
      rw [he0, he1]
    have hc1 := hValid.1 (twoBit false false) r0
    have hc2 := hValid.1 (twoBit true false) r0
    rw [ht, xor2_ff] at hc1
    rw [xor2_tf] at hc2
    rw [hc1] at hc2
    cases hc2
  · have he0 : P.enc idx1 false r0 = [] :=
      list_eq_nil_of_length_zero _ (by rw [P.encLen, hm1])
    have he1 : P.enc idx1 true r0 = [] :=
      list_eq_nil_of_length_zero _ (by rw [P.encLen, hm1])
    have ht : evalTranscript P (twoBit false false) r0 = evalTranscript P (twoBit false true) r0 := by
      change [P.enc idx0 false r0, P.enc idx1 false r0] = [P.enc idx0 false r0, P.enc idx1 true r0]
      rw [he0, he1]
    have hc1 := hValid.1 (twoBit false false) r0
    have hc2 := hValid.1 (twoBit false true) r0
    rw [ht, xor2_ff] at hc1
    rw [xor2_ft] at hc2
    rw [hc1] at hc2
    cases hc2

end DriveCurated.Batch189.SC1518
