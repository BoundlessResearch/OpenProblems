import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1109: Safety-Player Winning Policy Construction in Quantitative Reachability Bidding Games on MDPs

Primary source:
  Guy Avni, Martin Kurečka, Kaushik Mallik, Petr Novotný, and Suman Sadhukhan,
  "Bidding Games on Markov Decision Processes with Quantitative Reachability Objectives",
  arXiv:2412.19609v1 [cs.GT] (AAMAS 2025), Problem 1 (Section 3) & Section 5.
  URL: https://arxiv.org/abs/2412.19609

Verbatim open quote (Section 5, and Problem 1 in Section 3):
  "Our proof also constructs the winning policy for the reachability player, if one exists;
  the construction of the safety player's winning policy remains open."

Formalization notes:
  - Continuous Richman bidding games on finite MDPs (`BiddingMDP`) partitioned into control
    vertices (`isControl = true`) and random vertices (`isControl = false`) with rational
    transition distributions `transProb : Fin V → Fin V → ℚ`.
  - Continuous real-valued budgets `B' ∈ [0, 1]` for the Reachability player (`1 - B'` for the
    Safety player), with ties (`bS ≤ bR`) awarded to the Reachability player as in Section 3.
  - Exact finite-horizon reachability probability `reachProb M T σ τ h v0 B0 [v0]` matching the
    cylinder-measure probability `P_{v0, B0}^{σ, τ}(Reach^{M,h}(T))`, so safety winning for the
    unbounded reachability objective is `∀ σ h, reachProb M T σ τ h v0 B0 [v0] ≤ p`.
  - Exact 2D safety value iteration `sVal` (Section 4, Equations 2–4) and limit interior
    `InSafetyInterior` (`⟨s-val*⟩` in Section 5, Theorem 5.1).
  - Effective computable safety policies modeled by halting Turing machines `tm : Table q`
    computing an adaptive dyadic precision `m(hist)` and a rational bid + valid move
    `(bNum, bDen, w)` from `(hist, m, ⌊B_S · 2^m⌋)`, embedded faithfully into `Policy M` via
    `toPolicy`.
  - Sanity theorems `safeSinkInst_valid_and_interior`, `constZeroPolicyTM_valid`, and
    `constZeroPolicyTM_winning` verify the model on a sink-safe MDP with `B0 = 1/2 < 1`, `p = 0`.
-/

namespace DriveCurated.Batch213.TC1109

/-! ### Standalone Output Turing Machine and Prefix-Free Encodings -/

/-- Tape cell alphabet (`none` denotes blank). -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells strictly left of head (nearest first) and from head right. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the cell currently under the tape head. -/
def headCell (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the tape head and move one cell left (`false`) or right (`true`). -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then
    ⟨write :: t.left, t.right.tail⟩
  else
    match t.left with
    | [] => ⟨[], none :: write :: t.right.tail⟩
    | c :: cs => ⟨cs, c :: write :: t.right.tail⟩

/-- Deterministic TM instruction with `q + 1` control states. -/
inductive Instruction (q : ℕ) where
  | halt
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Finite-state transition table. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Instruction q

/-- Initial tape holding input `x : List Bool`, head positioned at cell `0`. -/
def initTape (x : List Bool) : Tape :=
  ⟨[], x.map some⟩

/-- Read contiguous output bits rightward from the head until the first blank cell `none`. -/
def readTapeOutput : List Cell → List Bool
  | some b :: rest => b :: readTapeOutput rest
  | _ => []

/-- Execute TM `m` up to `fuel` steps, returning `some out` upon reaching `.halt`. -/
def runTM {q : ℕ} (m : Table q) : ℕ → Fin (q + 1) → Tape → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, state, tape =>
      match m state (headCell tape) with
      | .halt => some (readTapeOutput tape.right)
      | .step next write dir => runTM m fuel next (move tape write dir)

/-- Prefix-free unary encoding `1^k 0` of a natural number. -/
def encodeNat (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-- Prefix-free encoding of an integer (sign bit followed by unary magnitude). -/
def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

/-- Prefix-free encoding of a rational number `(num, den)`. -/
def encodeRat (q : ℚ) : List Bool :=
  encodeInt q.num ++ encodeNat q.den

/-- Canonical encoding of a tape cell. -/
def encodeCell : Cell → List Bool
  | none => [false]
  | some false => [true, false]
  | some true => [true, true]

/-- Canonical list of all tape cell values. -/
def allCells : List Cell :=
  [none, some false, some true]

/-- Canonical prefix-free encoding of a TM instruction. -/
def encodeInstr {q : ℕ} : Instruction q → List Bool
  | .halt => [false]
  | .step next write dir => [true] ++ encodeNat next.val ++ encodeCell write ++ [dir]

/-- Canonical prefix-free encoding of a Turing machine transition table. -/
def encodeTM (q : ℕ) (tm : Table q) : List Bool :=
  encodeNat q ++
  (List.finRange (q + 1)).flatMap fun s =>
    allCells.flatMap fun c => encodeInstr (tm s c)

/-! ### Continuous Richman Bidding Games on MDPs -/

/-- A finite Markov Decision Process partitioned into control (`isControl = true`) and random
(`isControl = false`) states, with control transition relation `edge` and rational random
transition distribution `transProb`. -/
structure BiddingMDP where
  V : ℕ
  isControl : Fin V → Bool
  edge : Fin V → Fin V → Bool
  transProb : Fin V → Fin V → ℚ

/-- Structural validity of a `BiddingMDP`: nonempty state space, every control vertex has at
least one outgoing edge, and every random vertex has a nonnegative rational distribution
summing to `1`. -/
def BiddingMDP.isValid (M : BiddingMDP) : Prop :=
  1 ≤ M.V ∧
  (∀ v : Fin M.V, M.isControl v = true → ∃ w : Fin M.V, M.edge v w = true) ∧
  (∀ v : Fin M.V, M.isControl v = false →
    (∀ w : Fin M.V, 0 ≤ M.transProb v w) ∧
    (∑ w : Fin M.V, M.transProb v w) = 1)

/-- Quantitative reachability bidding game instance `⟨M, T, v0, B0, p⟩`. -/
structure BiddingInstance where
  M : BiddingMDP
  T : Fin M.V → Bool
  v0 : Fin M.V
  B0 : ℚ
  p : ℚ

/-- Instance validity: valid MDP with `B0, p ∈ ℚ ∩ [0, 1]`. -/
def BiddingInstance.isValid (inst : BiddingInstance) : Prop :=
  inst.M.isValid ∧
  0 ≤ inst.B0 ∧ inst.B0 ≤ 1 ∧
  0 ≤ inst.p ∧ inst.p ≤ 1

/-- Canonical prefix-free encoding of a quantitative reachability MDP bidding instance. -/
def encodeBiddingInstance (inst : BiddingInstance) : List Bool :=
  encodeNat inst.M.V ++
  (List.finRange inst.M.V).map inst.M.isControl ++
  (List.finRange inst.M.V).flatMap (fun u =>
    (List.finRange inst.M.V).map fun v => inst.M.edge u v) ++
  (List.finRange inst.M.V).flatMap (fun u =>
    (List.finRange inst.M.V).flatMap fun v => encodeRat (inst.M.transProb u v)) ++
  (List.finRange inst.M.V).map inst.T ++
  encodeNat inst.v0.val ++
  encodeRat inst.B0 ++
  encodeRat inst.p

/-- General continuous Richman bidding policy `(B', hist) ↦ (bid, nextVertex)` obeying
budget feasibility `0 ≤ bid ≤ B'` and control-edge legality. -/
structure Policy (M : BiddingMDP) where
  bid : ℝ → List (Fin M.V) → ℝ
  move : ℝ → List (Fin M.V) → Fin M.V
  bid_nonneg : ∀ B' hist, 0 ≤ B' → B' ≤ 1 → 0 ≤ bid B' hist
  bid_le : ∀ B' hist, 0 ≤ B' → B' ≤ 1 → bid B' hist ≤ B'
  move_valid : ∀ B' hist v, hist.getLast? = some v → M.isControl v = true →
    M.edge v (move B' hist) = true

/-- Exact finite-horizon reachability probability `P^{σ, τ}(Reach^{M, h}(T))` induced by
policies `(σ, τ)` from state `v`, Reachability budget `B'`, and finite path history `hist`.
Ties (`bS ≤ bR`) are awarded to the Reachability player. -/
noncomputable def reachProb (M : BiddingMDP) (T : Fin M.V → Bool)
    (σ τ : Policy M) : ℕ → Fin M.V → ℝ → List (Fin M.V) → ℝ
  | 0, v, _, _ => if T v then 1 else 0
  | h + 1, v, B', hist =>
      if T v then 1
      else if M.isControl v then
        let bR := σ.bid B' hist
        let u := σ.move B' hist
        let bS := τ.bid (1 - B') hist
        let w := τ.move (1 - B') hist
        if bS ≤ bR then
          reachProb M T σ τ h u (B' - bR) (hist ++ [u])
        else
          reachProb M T σ τ h w (B' + bS) (hist ++ [w])
      else
        ∑ w : Fin M.V, (M.transProb v w : ℝ) * reachProb M T σ τ h w B' (hist ++ [w])

/-- Safety policy `τ` is winning for `⟨M, T, v0, B0, p⟩` iff against every Reachability policy
`σ` and every finite horizon `h`, the probability of reaching `T` within `h` steps is at most
`p` (equivalently `sup_h P_h ≤ p`). -/
def IsWinningSafetyPolicy (M : BiddingMDP) (T : Fin M.V → Bool)
    (v0 : Fin M.V) (B0 p : ℝ) (τ : Policy M) : Prop :=
  ∀ (σ : Policy M) (h : ℕ), reachProb M T σ τ h v0 B0 [v0] ≤ p

/-! ### 2D Safety Value Iteration and Limit Interior (Section 4 & Theorem 5.1) -/

/-- Base safety value set `s-val_v^0` (Equation 2 of `arXiv:2412.19609`). -/
def sValZero (M : BiddingMDP) (T : Fin M.V → Bool) (v : Fin M.V) (B p : ℝ) : Prop :=
  0 ≤ B ∧ B ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧ (T v = true → B = 0 ∨ p = 1)

/-- Finite-horizon safety value sets `s-val_v^i` (Equations 2–4 of `arXiv:2412.19609`). -/
def sVal (M : BiddingMDP) (T : Fin M.V → Bool) : ℕ → Fin M.V → ℝ → ℝ → Prop
  | 0, v, B, p => sValZero M T v B p
  | i + 1, v, B, p =>
      0 ≤ B ∧ B ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧
      if T v then
        B = 0 ∨ p = 1
      else if M.isControl v then
        ∃ (Bminus Bplus : ℝ) (w : Fin M.V),
          M.edge v w = true ∧
          sVal M T i w Bminus p ∧
          (∀ u : Fin M.V, M.edge v u = true → sVal M T i u Bplus p) ∧
          B = (Bminus + Bplus) / 2
      else
        ∃ pw : Fin M.V → ℝ,
          (∀ w : Fin M.V, 0 < M.transProb v w → sVal M T i w B (pw w)) ∧
          p = ∑ w : Fin M.V, (M.transProb v w : ℝ) * pw w

/-- Limit safety value set `s-val*_v = ⋂_i s-val_v^i`. -/
def sValStar (M : BiddingMDP) (T : Fin M.V → Bool) (v : Fin M.V) (B p : ℝ) : Prop :=
  ∀ i : ℕ, sVal M T i v B p

/-- `(B0, p)` lies in the interior `⟨s-val*_{v0}⟩` relative to `[0, 1]^2` (Theorem 5.1(2)). -/
def InSafetyInterior (inst : BiddingInstance) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ B' p' : ℝ,
      0 ≤ B' → B' ≤ 1 → 0 ≤ p' → p' ≤ 1 →
      |B' - (inst.B0 : ℝ)| < ε → |p' - (inst.p : ℝ)| < ε →
      sValStar inst.M inst.T inst.v0 B' p'

/-! ### Computable TM Safety Policies -/

/-- Query input asking a policy TM for the dyadic budget precision `m(hist)`. -/
def encodePrecQuery {V : ℕ} (hist : List (Fin V)) : List Bool :=
  false :: encodeNat hist.length ++ hist.flatMap (fun v => encodeNat v.val)

/-- Query input asking a policy TM for `(bNum, bDen, nextVertex)` given `(hist, m, k)` where
`k = ⌊B_S · 2^m⌋`. -/
def encodeActionQuery {V : ℕ} (hist : List (Fin V)) (m k : ℕ) : List Bool :=
  true :: encodeNat hist.length ++ hist.flatMap (fun v => encodeNat v.val) ++
    encodeNat m ++ encodeNat k

/-- A halting TM `tm : Table q` represents a valid computable policy for MDP `M` when it always
halts with a precision `m` on `encodePrecQuery` and a budget-respecting legal rational move
`(bNum, bDen, w)` on `encodeActionQuery` for all `k ≤ 2^m`. -/
def IsValidPolicyTM (M : BiddingMDP) {q : ℕ} (tm : Table q) : Prop :=
  (∀ hist : List (Fin M.V),
    ∃ (m fuel : ℕ), runTM tm fuel 0 (initTape (encodePrecQuery hist)) = some (encodeNat m)) ∧
  (∀ (hist : List (Fin M.V)) (m k : ℕ), k ≤ 2 ^ m →
    ∃ (bNum bDen : ℕ) (w : Fin M.V) (fuel : ℕ),
      1 ≤ bDen ∧
      bNum * 2 ^ m ≤ k * bDen ∧
      (∀ v : Fin M.V, hist.getLast? = some v → M.isControl v = true → M.edge v w = true) ∧
      runTM tm fuel 0 (initTape (encodeActionQuery hist m k)) =
        some (encodeNat bNum ++ encodeNat bDen ++ encodeNat w.val))

section
open Classical

/-- Extract the precision `m(hist)` computed by a valid policy TM. -/
noncomputable def decodePrec (M : BiddingMDP) {q : ℕ} (tm : Table q)
    (hvalid : IsValidPolicyTM M tm) (hist : List (Fin M.V)) : ℕ :=
  Classical.choose (hvalid.1 hist)

/-- Compile a valid computable policy TM `tm` into a continuous Richman `Policy M` evaluating
`B_S` via its `m(hist)`-bit dyadic floor `k = min ⌊B_S · 2^m⌋ (2^m)`. -/
noncomputable def toPolicy (M : BiddingMDP) {q : ℕ} (tm : Table q)
    (hvalid : IsValidPolicyTM M tm) : Policy M where
  bid B' hist :=
    if _hB : 0 ≤ B' then
      let m := decodePrec M tm hvalid hist
      let k := min (Nat.floor (B' * (2 : ℝ) ^ m)) (2 ^ m)
      let hk : k ≤ 2 ^ m := Nat.min_le_right _ _
      let hact := hvalid.2 hist m k hk
      let bNum := Classical.choose hact
      let bDen := Classical.choose (Classical.choose_spec hact)
      (bNum : ℝ) / (bDen : ℝ)
    else 0
  move B' hist :=
    let m := decodePrec M tm hvalid hist
    let k := min (Nat.floor (B' * (2 : ℝ) ^ m)) (2 ^ m)
    let hk : k ≤ 2 ^ m := Nat.min_le_right _ _
    let hact := hvalid.2 hist m k hk
    Classical.choose (Classical.choose_spec (Classical.choose_spec hact))
  bid_nonneg B' hist hB0 _ := by
    dsimp only
    simp only [hB0, ↓reduceDIte]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  bid_le B' hist hB0 _ := by
    dsimp only
    simp only [hB0, ↓reduceDIte]
    let m := decodePrec M tm hvalid hist
    let k := min (Nat.floor (B' * (2 : ℝ) ^ m)) (2 ^ m)
    let hk : k ≤ 2 ^ m := Nat.min_le_right _ _
    let hact := hvalid.2 hist m k hk
    let bNum := Classical.choose hact
    let h1 := Classical.choose_spec hact
    let bDen := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let h3 := Classical.choose_spec h2
    have hspec := Classical.choose_spec h3
    change (bNum : ℝ) / (bDen : ℝ) ≤ B'
    have hbDen : 1 ≤ bDen := hspec.1
    have hmul : bNum * 2 ^ m ≤ k * bDen := hspec.2.1
    have hbDenPos : (0 : ℝ) < (bDen : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hbDen
    rw [div_le_iff₀ hbDenPos]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have hk_le_floor : (k : ℝ) ≤ (Nat.floor (B' * (2 : ℝ) ^ m) : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_left _ _)
    have hfloor_le : (Nat.floor (B' * (2 : ℝ) ^ m) : ℝ) ≤ B' * (2 : ℝ) ^ m :=
      Nat.floor_le (mul_nonneg hB0 h2pos.le)
    have hk_le : (k : ℝ) ≤ B' * (2 : ℝ) ^ m := hk_le_floor.trans hfloor_le
    have hmulR : ((bNum * 2 ^ m : ℕ) : ℝ) ≤ ((k * bDen : ℕ) : ℝ) := Nat.cast_le.mpr hmul
    push_cast at hmulR
    have hk_mul : (k : ℝ) * (bDen : ℝ) ≤ (B' * (2 : ℝ) ^ m) * (bDen : ℝ) :=
      mul_le_mul_of_nonneg_right hk_le hbDenPos.le
    have hcomb : (bNum : ℝ) * (2 : ℝ) ^ m ≤ (B' * (bDen : ℝ)) * (2 : ℝ) ^ m :=
      calc
        (bNum : ℝ) * (2 : ℝ) ^ m ≤ (k : ℝ) * (bDen : ℝ) := hmulR
        _ ≤ (B' * (2 : ℝ) ^ m) * (bDen : ℝ) := hk_mul
        _ = (B' * (bDen : ℝ)) * (2 : ℝ) ^ m := by ring
    exact le_of_mul_le_mul_right hcomb h2pos
  move_valid B' hist v hlast hctrl := by
    dsimp only
    let m := decodePrec M tm hvalid hist
    let k := min (Nat.floor (B' * (2 : ℝ) ^ m)) (2 ^ m)
    let hk : k ≤ 2 ^ m := Nat.min_le_right _ _
    let hact := hvalid.2 hist m k hk
    let h1 := Classical.choose_spec hact
    let h2 := Classical.choose_spec h1
    let h3 := Classical.choose_spec h2
    have hspec := Classical.choose_spec h3
    exact hspec.2.2.1 v hlast hctrl

end

/--
**Open Problem (`arXiv:2412.19609`, Avni, Kurečka, Mallik, Novotný, and Sadhukhan, Section 5 & Problem 1)**:
Does there exist a halting Turing machine `solver` that, given any valid continuous Richman MDP
quantitative reachability instance `inst = ⟨M, T, v0, B0, p⟩` with `(B0, p) ∈ ⟨s-val*_{v0}⟩`,
computes the canonical encoding of a halting policy TM `pol` whose induced continuous policy is
winning for the Safety player?
-/
def SafetyWinningPolicyConstruction : Prop :=
  ∃ (q : ℕ) (solver : Table q),
    ∀ inst : BiddingInstance,
      inst.isValid →
      InSafetyInterior inst →
      ∃ (fuel : ℕ) (pq : ℕ) (pol : Table pq),
        runTM solver fuel 0 (initTape (encodeBiddingInstance inst)) = some (encodeTM pq pol) ∧
        ∃ hpol : IsValidPolicyTM inst.M pol,
          IsWinningSafetyPolicy inst.M inst.T inst.v0 (inst.B0 : ℝ) (inst.p : ℝ)
            (toPolicy inst.M pol hpol)

/-! ### Sanity Theorems: Sink-Safe MDP (`B0 = 1/2 < 1`, `p = 0`) -/

/-- A 2-state MDP with control safe sink `0` (self-loop only) and random target sink `1`. -/
def safeSinkMDP : BiddingMDP where
  V := 2
  isControl := fun v => decide (v.val = 0)
  edge := fun _ v => decide (v.val = 0)
  transProb := fun _ v => if v.val = 1 then 1 else 0

def safeSinkT : Fin safeSinkMDP.V → Bool := fun v => decide (v.val = 1)

private abbrev vZero : Fin safeSinkMDP.V := ⟨0, by decide⟩

def safeSinkInst : BiddingInstance where
  M := safeSinkMDP
  T := safeSinkT
  v0 := vZero
  B0 := 1 / 2
  p := 0

private theorem safeSinkMDP_sVal_zero (i : ℕ) :
    ∀ B' p' : ℝ, 0 ≤ B' → B' ≤ 1 → 0 ≤ p' → p' ≤ 1 →
      sVal safeSinkMDP safeSinkT i vZero B' p' := by
  induction i with
  | zero =>
      intro B' p' hB0 hB1 hp0 hp1
      refine ⟨hB0, hB1, hp0, hp1, fun hT => ?_⟩
      simp [safeSinkT] at hT
  | succ i ih =>
      intro B' p' hB0 hB1 hp0 hp1
      refine ⟨hB0, hB1, hp0, hp1, ?_⟩
      have hT0 : safeSinkT vZero = false := rfl
      have hctrl : safeSinkMDP.isControl vZero = true := rfl
      simp only [hT0, Bool.false_eq_true, ↓reduceIte, hctrl]
      refine ⟨B', B', vZero, rfl, ih B' p' hB0 hB1 hp0 hp1, fun u hu => ?_, by ring⟩
      have hu0 : u = vZero := Fin.ext (by
        simp only [safeSinkMDP, decide_eq_true_eq] at hu
        exact hu)
      subst hu0
      exact ih B' p' hB0 hB1 hp0 hp1

/-- Sanity check 1: `safeSinkInst` is valid and `(1/2, 0)` lies in the safety interior `⟨s-val*⟩`. -/
theorem safeSinkInst_valid_and_interior :
    safeSinkInst.isValid ∧ InSafetyInterior safeSinkInst := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · decide
  · intro v _
    exact ⟨vZero, rfl⟩
  · intro v _
    refine ⟨fun w => ?_, ?_⟩
    · change (0 : ℚ) ≤ if w.val = 1 then 1 else 0
      split_ifs <;> norm_num
    · exact (by rw [Fin.sum_univ_two]; norm_num :
        (∑ w : Fin 2, (if w.val = 1 then (1 : ℚ) else 0)) = 1)
  · norm_num [safeSinkInst]
  · refine ⟨1 / 4, by norm_num, fun B' p' hB0 hB1 hp0 hp1 _ _ i => ?_⟩
    exact safeSinkMDP_sVal_zero i B' p' hB0 hB1 hp0 hp1

/-- Concrete 10-state policy TM outputting `m = 0` on precision queries and `(0, 1, 0)` (bid `0`,
move to `0`) on action queries. Matches state first so states `1..9` reduce symbolically. -/
def constZeroPolicyTM : Table 9 := fun s c =>
  match s.val with
  | 0 =>
      match c with
      | some true => .step ⟨2, by decide⟩ (some false) true
      | _ => .step ⟨1, by decide⟩ (some false) true
  | 1 => .step ⟨9, by decide⟩ none false
  | 2 => .step ⟨3, by decide⟩ (some true) true
  | 3 => .step ⟨4, by decide⟩ (some false) true
  | 4 => .step ⟨5, by decide⟩ (some false) true
  | 5 => .step ⟨6, by decide⟩ none false
  | 6 => .step ⟨7, by decide⟩ (some false) false
  | 7 => .step ⟨8, by decide⟩ (some false) false
  | 8 => .step ⟨9, by decide⟩ (some true) false
  | _ => .halt

/-- Sanity check 2: `constZeroPolicyTM` is a valid halting computable policy TM for `safeSinkMDP`. -/
theorem constZeroPolicyTM_valid : IsValidPolicyTM safeSinkMDP constZeroPolicyTM := by
  refine ⟨?_, ?_⟩
  · intro hist
    refine ⟨0, 3, rfl⟩
  · intro hist m k _
    refine ⟨0, 1, vZero, 10, by omega, by simp, ?_, rfl⟩
    intro v _ _
    rfl

private theorem reachProb_safeSink_zero (σ τ : Policy safeSinkMDP) :
    ∀ (h : ℕ) (B' : ℝ) (hist : List (Fin safeSinkMDP.V)),
      hist.getLast? = some vZero →
      reachProb safeSinkMDP safeSinkT σ τ h vZero B' hist = 0 := by
  intro h
  induction h with
  | zero =>
      intro B' hist _
      rfl
  | succ h ih =>
      intro B' hist hlast
      have hT0 : safeSinkT vZero = false := rfl
      have hC0 : safeSinkMDP.isControl vZero = true := rfl
      dsimp only [reachProb]
      simp only [hT0, Bool.false_eq_true, ↓reduceIte, hC0]
      have huEdge : safeSinkMDP.edge vZero (σ.move B' hist) = true :=
        σ.move_valid B' hist vZero hlast hC0
      have hwEdge : safeSinkMDP.edge vZero (τ.move (1 - B') hist) = true :=
        τ.move_valid (1 - B') hist vZero hlast hC0
      have hu : σ.move B' hist = vZero := Fin.ext (by
        simp only [safeSinkMDP, decide_eq_true_eq] at huEdge
        exact huEdge)
      have hw : τ.move (1 - B') hist = vZero := Fin.ext (by
        simp only [safeSinkMDP, decide_eq_true_eq] at hwEdge
        exact hwEdge)
      rw [hu, hw]
      split_ifs
      · exact ih _ _ List.getLast?_concat
      · exact ih _ _ List.getLast?_concat

/-- Sanity check 3: `constZeroPolicyTM` wins the safety game on `safeSinkInst` (`B0 = 1/2 < 1`),
keeping target reachability probability equal to `0` at every horizon `h`. -/
theorem constZeroPolicyTM_winning :
    IsWinningSafetyPolicy safeSinkMDP safeSinkT vZero (safeSinkInst.B0 : ℝ) (safeSinkInst.p : ℝ)
      (toPolicy safeSinkMDP constZeroPolicyTM constZeroPolicyTM_valid) := by
  intro σ h
  rw [reachProb_safeSink_zero σ _ h _ [vZero] rfl]
  norm_num [safeSinkInst]

end DriveCurated.Batch213.TC1109
