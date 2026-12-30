/-
Copyright (c) 2026 Boundless. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
# TC1130: Constant-`d` Exact Unanimous Vote Problem (`d ≥ 3`)

Formalization of the open algorithmic question from Evan J. R. Brody, Haya Diwan,
Lisa Hellerstein, and Thomas Lidbetter, *On Extensions of the Unanimous Vote Problem*
(`arXiv:2609.36508v1`, September 2026), Section 3 and Section 6: for every fixed constant
number of faces `d ≥ 3`, can the exact `d`-ary Unanimous Vote scheduling problem be
decided in deterministic polynomial time?

The `d = 2` binary case was solved in polynomial time by F. D. Keles, L. Hellerstein,
K. Marwaha, C. Musco, and X. Yang (SOSA 2026, `arXiv:2510.16678`), whereas when `d` is
unbounded and part of the input, the problem is NP-hard (Brody et al., Appendix C.2).
-/

namespace DriveCurated.Batch218.TC1130

/-- Binary decision languages over `{false, true}*`. -/
abbrev Language := List Bool → Prop

/-- Single-tape Turing machine tape cell. -/
inductive Cell
  | blank
  | bit (b : Bool)
  deriving DecidableEq

/-- Two-way infinite tape represented as reversed left list, active cell, and right list. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

/-- Head movement direction on a one-tape Turing machine. -/
inductive Dir
  | stay
  | left
  | right
  deriving DecidableEq

/-- Advance tape head by one cell in direction `d`. -/
def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := .blank, right := t.head :: t.right }
      | x :: xs => { left := xs, head := x, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := .blank, right := [] }
      | x :: xs => { left := t.head :: t.left, head := x, right := xs }

/-- Transition instruction for a deterministic Turing machine with `k` states. -/
structure Instruction (k : ℕ) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Transition table mapping state and read symbol to an instruction. -/
abbrev Table (k : ℕ) := Fin k → Cell → Instruction k

/-- Deterministic single-tape Turing machine with explicit accepting and rejecting states. -/
structure TM where
  numStates : ℕ
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Table numStates

/-- Run deterministic Turing machine `M` for at most `t` steps from state `q` and tape `tp`. -/
def run (M : TM) : ℕ → Fin M.numStates → Tape → Option Bool
  | 0, _, _ => none
  | t + 1, q, tp =>
      if q = M.accept then some true
      else if q = M.reject then some false
      else
        let instr := M.step q tp.head
        run M t instr.nextState (move instr.dir { tp with head := instr.write })

/-- Initialize the single tape with binary input `x : List Bool`. -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- `M` decides language `L` within time bound `T`. -/
def TimeRecognized (M : TM) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∀ x : List Bool,
    (L x → run M (T x.length) M.start (initTape x) = some true) ∧
      (¬ L x → run M (T x.length) M.start (initTape x) = some false)

/-- Polynomial time bound `T n ≤ c * (n + 1) ^ k`. -/
def polyBound (T : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, T n ≤ c * (n + 1) ^ k

/-- Deterministic polynomial time complexity class `P`. -/
def InP (L : Language) : Prop :=
  ∃ (M : TM) (T : ℕ → ℕ), polyBound T ∧ TimeRecognized M T L

/-- An instance of the `d`-ary Unanimous Vote problem with `n ≥ 1` independent
rational dice `p : Fin n → Fin d → ℚ`. -/
structure UnanimousVoteInstance (d : ℕ) where
  n : ℕ
  n_pos : 0 < n
  p : Fin n → Fin d → ℚ
  nonneg : ∀ i c, 0 ≤ p i c
  sum_one : ∀ i, ∑ c : Fin d, p i c = 1

/-- Probability that the first `k` dice rolled under permutation `π` all land on color `c`.
For `k ≤ n`, this equals `∏_{j=0}^{k-1} p (π j) c`. -/
def rollPrefixProb {d n : ℕ} (p : Fin n → Fin d → ℚ) (π : Equiv.Perm (Fin n))
    (k : ℕ) (c : Fin d) : ℚ :=
  ∏ j ∈ Finset.range k, if h : j < n then p (π ⟨j, h⟩) c else 1

/-- Exact rational expected number of rolls under schedule `π`:
`1 + ∑_{k=1}^{n-1} ∑_{c < d} ∏_{j=0}^{k-1} p (π j) c`. -/
def expectedRolls {d n : ℕ} (p : Fin n → Fin d → ℚ) (π : Equiv.Perm (Fin n)) : ℚ :=
  1 + ∑ k ∈ Finset.Ico 1 n, ∑ c : Fin d, rollPrefixProb p π k c

/-- Least-significant-bit-first binary digits of a natural number (`0 ↦ []`). -/
def encodeNatBits : ℕ → List Bool
  | 0 => []
  | n + 1 => (decide ((n + 1) % 2 = 1)) :: encodeNatBits ((n + 1) / 2)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by decide)

/-- Self-delimiting (prefix-free) binary encoding of a natural number: each bit `b` is
encoded as `[true, b]`, terminated by `[false, false]`. -/
def encodeBinNat (n : ℕ) : List Bool :=
  (encodeNatBits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a rational number `q : ℚ` using its sign bit,
numerator magnitude `q.num.natAbs`, and positive denominator `q.den`. -/
def encodeRat (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (encodeBinNat q.num.natAbs ++ encodeBinNat q.den)

/-- Canonical self-delimiting binary encoding of a `d`-ary Unanimous Vote threshold
instance `(inst, B)` in row-major order. -/
def encodeUnanimousVote {d : ℕ} (inst : UnanimousVoteInstance d) (B : ℚ) : List Bool :=
  encodeBinNat inst.n ++
    ((List.finRange inst.n).flatMap fun i =>
      (List.finRange d).flatMap fun c => encodeRat (inst.p i c)) ++
    encodeRat B

/-- Decision predicate asserting the existence of a roll ordering `π` whose exact
expected number of rolls is at most `B`. -/
def HasScheduleWithExpectedRollsLe {d : ℕ} (inst : UnanimousVoteInstance d) (B : ℚ) : Prop :=
  ∃ π : Equiv.Perm (Fin inst.n), expectedRolls inst.p π ≤ B

/-- Threshold decision language for the `d`-ary Unanimous Vote problem under `encodeUnanimousVote`. -/
def UnanimousVoteLang (d : ℕ) : Language :=
  fun x => ∃ (inst : UnanimousVoteInstance d) (B : ℚ),
    x = encodeUnanimousVote inst B ∧ HasScheduleWithExpectedRollsLe inst B

/-- **Constant-`d` Exact Unanimous Vote Open Problem (TC1130 / arXiv:2609.36508v1, §6)**:
For every fixed face count `d ≥ 3`, is the `d`-ary Unanimous Vote threshold problem
decidable in deterministic polynomial time (`InP`)? -/
def ConstantDAryUnanimousVoteExactPoly : Prop :=
  ∀ d : ℕ, 3 ≤ d → InP (UnanimousVoteLang d)

/-- With `n = 1` die, every schedule performs exactly `1` roll. -/
theorem expectedRolls_n_one {d : ℕ} (p : Fin 1 → Fin d → ℚ) (π : Equiv.Perm (Fin 1)) :
    expectedRolls p π = 1 := by
  unfold expectedRolls
  rw [Finset.Ico_self]
  simp

/-- With `n = 2` dice, every schedule performs `2` rolls in expectation regardless of `p` or `π`. -/
theorem expectedRolls_n_two {d : ℕ} (p : Fin 2 → Fin d → ℚ)
    (hsum : ∀ i, ∑ c : Fin d, p i c = 1) (π : Equiv.Perm (Fin 2)) :
    expectedRolls p π = 2 := by
  unfold expectedRolls
  have hico2 : Finset.Ico 1 2 = {1} := Nat.Ico_succ_singleton 1
  rw [hico2, Finset.sum_singleton]
  have hprob : ∀ c : Fin d, rollPrefixProb p π 1 c = p (π ⟨0, by decide⟩) c := by
    intro c
    rw [rollPrefixProb, Finset.prod_range_one]
    simp
  simp_rw [hprob]
  rw [hsum (π ⟨0, by decide⟩)]
  norm_num

/-- Concrete 3-die, 3-face distribution: dice `0` and `1` are `50/50` on colors `{0, 1}`,
while die `2` is deterministic on color `2`. -/
def sampleDieProb (i c : Fin 3) : ℚ :=
  if i = 2 then (if c = 2 then 1 else 0)
  else (if c = 2 then 0 else 1 / 2)

theorem sampleDieProb_nonneg : ∀ i c : Fin 3, 0 ≤ sampleDieProb i c := by
  intro i c
  unfold sampleDieProb
  by_cases hi : i = 2 <;> by_cases hc : c = 2 <;> simp [hi, hc]

theorem sampleDieProb_sum_one : ∀ i : Fin 3, ∑ c : Fin 3, sampleDieProb i c = 1 := by
  intro i
  rw [Fin.sum_univ_three]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases hi : i = 2 <;> simp [sampleDieProb, hi, h02, h12]
  norm_num

/-- Concrete 3-ary instance on 3 dice. -/
abbrev sampleVoteInst : UnanimousVoteInstance 3 :=
  { n := 3
    n_pos := by decide
    p := sampleDieProb
    nonneg := sampleDieProb_nonneg
    sum_one := sampleDieProb_sum_one }

/-- Rolling `(0, 1, 2)` on `sampleVoteInst` takes `5 / 2` expected rolls. -/
theorem sampleVoteInst_refl_eq :
    expectedRolls sampleVoteInst.p (Equiv.refl (Fin 3)) = 5 / 2 := by
  unfold expectedRolls
  have hico2 : Finset.Ico 1 2 = {1} := Nat.Ico_succ_singleton 1
  have hico3 : Finset.Ico 1 3 = insert 2 (Finset.Ico 1 2) :=
    Nat.Ico_succ_right_eq_insert_Ico (by decide : 1 ≤ 2)
  change 1 + ∑ k ∈ Finset.Ico 1 3, ∑ c : Fin 3,
    rollPrefixProb sampleVoteInst.p (Equiv.refl (Fin 3)) k c = 5 / 2
  rw [hico3, Finset.sum_insert (by simp), hico2, Finset.sum_singleton]
  have h1 : ∀ c : Fin 3, rollPrefixProb sampleVoteInst.p (Equiv.refl (Fin 3)) 1 c =
      sampleDieProb 0 c := by
    intro c
    rw [rollPrefixProb, Finset.prod_range_one]
    simp [sampleDieProb]
  have h2 : ∀ c : Fin 3, rollPrefixProb sampleVoteInst.p (Equiv.refl (Fin 3)) 2 c =
      sampleDieProb 0 c * sampleDieProb 1 c := by
    intro c
    rw [rollPrefixProb, Finset.prod_range_succ, Finset.prod_range_one]
    simp [sampleDieProb]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp_rw [h1, h2, Fin.sum_univ_three]
  simp [sampleDieProb, h02, h12]
  norm_num

/-- Rolling `(2, 1, 0)` on `sampleVoteInst` guarantees immediate termination after roll 2,
yielding exact expected rolls `2`. -/
theorem sampleVoteInst_swap_eq :
    expectedRolls sampleVoteInst.p (Equiv.swap (0 : Fin 3) 2) = 2 := by
  unfold expectedRolls
  have hico2 : Finset.Ico 1 2 = {1} := Nat.Ico_succ_singleton 1
  have hico3 : Finset.Ico 1 3 = insert 2 (Finset.Ico 1 2) :=
    Nat.Ico_succ_right_eq_insert_Ico (by decide : 1 ≤ 2)
  change 1 + ∑ k ∈ Finset.Ico 1 3, ∑ c : Fin 3,
    rollPrefixProb sampleVoteInst.p (Equiv.swap (0 : Fin 3) 2) k c = 2
  rw [hico3, Finset.sum_insert (by simp), hico2, Finset.sum_singleton]
  have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 :=
    Equiv.swap_apply_left (0 : Fin 3) 2
  have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
  have h1 : ∀ c : Fin 3, rollPrefixProb sampleVoteInst.p (Equiv.swap (0 : Fin 3) 2) 1 c =
      sampleDieProb 2 c := by
    intro c
    rw [rollPrefixProb, Finset.prod_range_one]
    have hlt : (0 : ℕ) < 3 := by decide
    simp [hlt, sampleDieProb]
  have h2 : ∀ c : Fin 3, rollPrefixProb sampleVoteInst.p (Equiv.swap (0 : Fin 3) 2) 2 c =
      sampleDieProb 2 c * sampleDieProb 1 c := by
    intro c
    rw [rollPrefixProb, Finset.prod_range_succ, Finset.prod_range_one]
    have hlt0 : (0 : ℕ) < 3 := by decide
    have hlt1 : (1 : ℕ) < 3 := by decide
    simp only [hlt0, hlt1, dite_true]
    change sampleDieProb (Equiv.swap (0 : Fin 3) 2 0) c *
      sampleDieProb (Equiv.swap (0 : Fin 3) 2 1) c =
      sampleDieProb 2 c * sampleDieProb 1 c
    rw [hs0, hs1]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp_rw [h1, h2, Fin.sum_univ_three]
  simp [sampleDieProb, h02, h12]
  norm_num

/-- Verified threshold witness on `sampleVoteInst`: `B = 2` is achievable via `swap 0 2`,
while the identity permutation gives `5 / 2 > 2`. -/
theorem sampleVoteInst_witness :
    HasScheduleWithExpectedRollsLe sampleVoteInst 2 ∧
      ¬ (expectedRolls sampleVoteInst.p (Equiv.refl (Fin 3)) ≤ 2) := by
  refine ⟨⟨Equiv.swap (0 : Fin 3) 2, le_of_eq sampleVoteInst_swap_eq⟩, ?_⟩
  rw [sampleVoteInst_refl_eq]
  norm_num

end DriveCurated.Batch218.TC1130
