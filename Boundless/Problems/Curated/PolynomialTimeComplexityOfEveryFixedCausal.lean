/-!
# TC1229 — Polynomial-Time Complexity of Every Fixed Causal-Distance Gap for Quartics over F_2

Primary source:
  Sebastian Ben Daniel (2026),
  "Causal distance: comparing randomized computations that must be matched in time",
  arXiv:2612.12703v1 [cs.CC] (December 2026),
  Section 6.4 ("Low degree") and Section 7 ("Open problems"), Problem 5 (`pr:degree`).
  URL: https://arxiv.org/abs/2612.12703

Verbatim open quote (`causal_distance_overview.tex` L647-649):
  "For quartics, is every fixed gap in P?"
Immediately following sentence (`causal_distance_overview.tex` L647-649):
  "The structure theorem of Haramaty and Shpilka already covers biased quartics [HS]; what is
   missing is the time-ordered part, a transport lemma for cubic tags with bounded query depth,
   the analogue of the quadratic-tag lemma behind Theorem thm:cubic(c)."

Formalization notes:
  - Zero-import core Lean 4 `v4.36.0` formalization.
  - Represents `F_2` polynomials of degree at most 4 in Algebraic Normal Form (`const ^^ ⨁_{m ∈ monomials} ∏_{v ∈ m} x_v`
    where each monomial has `length ≤ 4` and all variable indices `< numVars`).
  - Represents causal couplings `e_i(x_{< i})` on `N = numVars` ordered bits and computes the exact
    disagreement count over all `2^N` Boolean inputs (`d(P, Q) = 0` vs `d(P, Q) ≥ p / q`).
  - Encodes `numVars` in unary (`encodeNatUnary`) inside the concrete self-delimiting binary encoding
    `encodeQuarticPair` (proved injective in `encodeQuarticPair_injective`), ensuring `N ≤ |w|` as
    specified in `causal_distance_overview.tex` Section 6 L483 (`N` is polynomial in input length) and
    eliminating the uncomputable `EncodesQuarticPair` representation parameter of Batch 243.
  - Sanity witnesses verify `CausalDistZero` for `(x_1, x_0 ⊕ x_1)` (`d = 0`), a well-formed quartic
    monomial `x_0 x_1 x_2 x_3`, and `CausalDistAtLeast` (`d ≥ 1 / 2`) for `(x_0, x_1)` across every
    causal coupling.
-/

namespace DriveCurated.Batch243.TC1229

/-! ### Standalone Prefix-Free Binary Encodings -/

abbrev Language := List Bool → Prop

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

def encodeNatUnary : Nat → List Bool
  | 0 => [false]
  | n + 1 => true :: encodeNatUnary n

theorem prefixInj_encodeNatUnary : PrefixInj encodeNatUnary := by
  intro a b r₁ r₂ heq
  induction a generalizing b r₁ r₂ with
  | zero =>
      cases b with
      | zero =>
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | succ _ => cases heq
  | succ a ih =>
      cases b with
      | zero => cases heq
      | succ b =>
          injection heq with _ htail
          obtain ⟨rfl, hr⟩ := ih b r₁ r₂ htail
          exact ⟨rfl, hr⟩

def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [encodeNatPF, decodeNatPF]
    | succ n =>
        have ihm := ih ((n + 1) / 2) (by omega)
        have heq : encodeNatPF (n + 1) ++ rest =
            false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
          rw [encodeNatPF]
          rfl
        rw [heq, decodeNatPF, ihm]
        dsimp only
        by_cases hmod : (n + 1) % 2 = 1
        · rw [hmod]
          have hb : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)
        · have hmod0 : (n + 1) % 2 = 0 := by omega
          rw [hmod0]
          have hb : (if (0 == 1 : Bool) then (1 : Nat) else 0) = 0 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ h
  injection h with hb hr
  exact ⟨hb, hr⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro a b r₁ r₂ heq
  induction a generalizing b r₁ r₂ with
  | nil =>
      cases b with
      | nil =>
          injection heq with _ htail
          exact ⟨rfl, htail⟩
      | cons _ _ => cases heq
  | cons x xs ih =>
      cases b with
      | nil => cases heq
      | cons y ys =>
          injection heq with _ htail
          change (enc x ++ encodeListPF enc xs) ++ r₁ = (enc y ++ encodeListPF enc ys) ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, htail2⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ htail2
          exact ⟨rfl, hr⟩

/-! ### Standalone Polynomial-Time Deterministic Turing Machine Model -/

abbrev Cell := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Cell
  head : Cell
  right : List Cell
  deriving DecidableEq, Repr

def Tape.init : List Bool → Tape
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

def Tape.move (t : Tape) (wr : Cell) : Dir → Tape
  | .stay => { t with head := wr }
  | .left =>
      match t.left with
      | [] => { left := [], head := none, right := wr :: t.right }
      | c :: cs => { left := cs, head := c, right := wr :: t.right }
  | .right =>
      match t.right with
      | [] => { left := wr :: t.left, head := none, right := [] }
      | c :: cs => { left := wr :: t.left, head := c, right := cs }

inductive DetAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | halt (acc : Bool)
  deriving DecidableEq, Repr

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDet {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Bool :=
    match k with
    | 0 => false
    | k' + 1 =>
        match M.step st t.head with
        | .halt acc => acc
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

/-- Promise problem `(Yes, No)` decidable in deterministic polynomial time `P`. -/
def PromiseInP (Yes No : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q) (c d : Nat),
    ∀ x : List Bool,
      let steps := c * (x.length + 1) ^ d + 1
      (Yes x → runDet M x steps = true) ∧
      (No x → runDet M x steps = false)

/-! ### Degree-4 Polynomials over `F_2` and Causal Distance -/

def boolXor (a b : Bool) : Bool :=
  if a then !b else b

/-- Polynomial over `F_2` in Algebraic Normal Form: `const ⊕ ⨁_{m ∈ monomials} ∏_{v ∈ m} x_v`. -/
structure F2Poly where
  const : Bool
  monomials : List (List Nat)
  deriving DecidableEq, Repr

/-- Degree ≤ 4 with all variable indices in `{0, ..., numVars - 1}`. -/
def F2Poly.isQuartic (numVars : Nat) (P : F2Poly) : Bool :=
  P.monomials.all fun m => m.length ≤ 4 && m.all fun v => v < numVars

def evalMonomial (x : Nat → Bool) (m : List Nat) : Bool :=
  m.all x

def evalF2Poly (P : F2Poly) (x : Nat → Bool) : Bool :=
  P.monomials.foldl (fun acc m => boolXor acc (evalMonomial x m)) P.const

structure QuarticPair where
  numVars : Nat
  P : F2Poly
  Q : F2Poly
  deriving DecidableEq, Repr

def QuarticPair.isValid (inst : QuarticPair) : Bool :=
  1 ≤ inst.numVars && inst.P.isQuartic inst.numVars && inst.Q.isQuartic inst.numVars

def encodeF2Poly (P : F2Poly) : List Bool :=
  encodeBoolPF P.const ++ encodeListPF (encodeListPF encodeNatPF) P.monomials

theorem prefixInj_encodeF2Poly : PrefixInj encodeF2Poly := by
  intro a b r₁ r₂ heq
  rcases a with ⟨ca, ma⟩
  rcases b with ⟨cb, mb⟩
  dsimp only [encodeF2Poly] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeBoolPF ca cb _ _ heq
  obtain ⟨rfl, hr⟩ := prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF) ma mb r₁ r₂ h1
  exact ⟨rfl, hr⟩

/-- Self-delimiting binary encoding of `(numVars, P, Q)` with `numVars` in unary (`|w| ≥ N`). -/
def encodeQuarticPair (inst : QuarticPair) : List Bool :=
  encodeNatUnary inst.numVars ++ encodeF2Poly inst.P ++ encodeF2Poly inst.Q

theorem encodeQuarticPair_injective :
    ∀ a b : QuarticPair, encodeQuarticPair a = encodeQuarticPair b → a = b := by
  intro a b heq
  rcases a with ⟨na, pa, qa⟩
  rcases b with ⟨nb, pb, qb⟩
  dsimp only [encodeQuarticPair] at heq
  have ha : encodeNatUnary na ++ encodeF2Poly pa ++ encodeF2Poly qa ++ [] =
      encodeNatUnary nb ++ encodeF2Poly pb ++ encodeF2Poly qb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatUnary na nb _ _ ha
  obtain ⟨rfl, h2⟩ := prefixInj_encodeF2Poly pa pb _ _ h1
  obtain ⟨rfl, _⟩ := prefixInj_encodeF2Poly qa qb [] [] h2
  rfl

def natToBit (s i : Nat) : Bool :=
  (s / 2 ^ i) % 2 == 1

def bitsOf (n s : Nat) : Nat → Bool :=
  fun i => if i < n then natToBit s i else false

/-- Apply causal coupling `e_i(x_{< i})` (`causal_distance_overview.tex` Eq. `eq:coupling`):
`Y_i = X_i ⊕ e_i(X_0, ..., X_{i-1})` for `i < n`. -/
def coupleBits (e : Nat → (Nat → Bool) → Bool) (n : Nat) (x : Nat → Bool) : Nat → Bool :=
  fun i =>
    match Nat.blt i n with
    | true => boolXor (x i) (e i (fun j => match Nat.blt j i with | true => x j | false => false))
    | false => false

def countAcceptsFrom (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => (if f k then 1 else 0) + countAcceptsFrom f k

def disagreeCount (inst : QuarticPair) (e : Nat → (Nat → Bool) → Bool) : Nat :=
  countAcceptsFrom
    (fun s =>
      let x := bitsOf inst.numVars s
      let y := coupleBits e inst.numVars x
      evalF2Poly inst.P x != evalF2Poly inst.Q y)
    (2 ^ inst.numVars)

/-- `d(P, Q) = 0`: existence of an online recoding `e` under which `P(X) = Q(Y)` everywhere. -/
def CausalDistZero (inst : QuarticPair) : Prop :=
  ∃ e : Nat → (Nat → Bool) → Bool, disagreeCount inst e = 0

/-- `d(P, Q) ≥ p / q`: every causal coupling disagrees on at least a `p / q` fraction of `{0, 1}^N`. -/
def CausalDistAtLeast (inst : QuarticPair) (p q : Nat) : Prop :=
  ∀ e : Nat → (Nat → Bool) → Bool, p * 2 ^ inst.numVars ≤ q * disagreeCount inst e

def QuarticZeroLang : Language :=
  fun w => ∃ inst : QuarticPair,
    w = encodeQuarticPair inst ∧ inst.isValid = true ∧ CausalDistZero inst

def QuarticGapLang (p q : Nat) : Language :=
  fun w => ∃ inst : QuarticPair,
    w = encodeQuarticPair inst ∧ inst.isValid = true ∧ CausalDistAtLeast inst p q

/--
**TC1229 (Daniel, `arXiv:2612.12703v1`, Section 7, Problem 5):**
For degree-4 (`F_2`-quartic) polynomials, is every fixed constant causal-distance gap
(`d(P, Q) = 0` vs `d(P, Q) ≥ p / q` for `1 ≤ p ≤ q`) decidable in polynomial time?
-/
def QuarticFixedGapInP : Prop :=
  ∀ p q : Nat, 1 ≤ p → p ≤ q → PromiseInP QuarticZeroLang (QuarticGapLang p q)

/-! ### Non-Vacuity Sanity Witnesses -/

private def polyX1 : F2Poly := { const := false, monomials := [[1]] }
private def polyXor01 : F2Poly := { const := false, monomials := [[0], [1]] }
private def polyX0 : F2Poly := { const := false, monomials := [[0]] }
private def polyQuarticMono : F2Poly := { const := false, monomials := [[0, 1, 2, 3]] }

private def instZero : QuarticPair := ⟨2, polyX1, polyXor01⟩
private def instHalf : QuarticPair := ⟨2, polyX0, polyX1⟩
private def instDeg4 : QuarticPair := ⟨4, polyQuarticMono, polyQuarticMono⟩

private theorem eval_polyX0 (x : Nat → Bool) : evalF2Poly polyX0 x = x 0 := by
  change boolXor false (x 0 && true) = x 0
  cases x 0 <;> decide

private theorem eval_polyX1 (x : Nat → Bool) : evalF2Poly polyX1 x = x 1 := by
  change boolXor false (x 1 && true) = x 1
  cases x 1 <;> decide

private theorem pref0_eq_pref2 :
    (fun j : Nat => match Nat.blt j 1 with | true => bitsOf 2 0 j | false => false) =
    (fun j : Nat => match Nat.blt j 1 with | true => bitsOf 2 2 j | false => false) := by
  funext j
  cases j with
  | zero => decide
  | succ _ => rfl

private theorem pref1_eq_pref3 :
    (fun j : Nat => match Nat.blt j 1 with | true => bitsOf 2 1 j | false => false) =
    (fun j : Nat => match Nat.blt j 1 with | true => bitsOf 2 3 j | false => false) := by
  funext j
  cases j with
  | zero => decide
  | succ _ => rfl

/-- Sanity witness for TC1229:
1. `x_0 x_1 x_2 x_3` is a well-formed 4-variable quartic pair (`isValid = true`) with `d = 0`.
2. `(x_1, x_0 ⊕ x_1)` has causal distance `0` via the causal flip `Y_0 = X_0, Y_1 = X_1 ⊕ X_0`.
3. `(x_0, x_1)` satisfies `d ≥ 1 / 2` under every causal coupling (`CausalDistAtLeast instHalf 1 2`). -/
theorem tc1229_sanity_witness :
    instDeg4.isValid = true ∧
    CausalDistZero instDeg4 ∧
    instZero.isValid = true ∧
    CausalDistZero instZero ∧
    instHalf.isValid = true ∧
    CausalDistAtLeast instHalf 1 2 := by
  refine ⟨by decide, ?_, by decide, ?_, by decide, ?_⟩
  · refine ⟨fun _ _ => false, ?_⟩
    decide
  · refine ⟨fun i p => if i == 1 then p 0 else false, ?_⟩
    decide
  · intro e
    have hcnt : ∀ b0 b1 : Bool,
        e 1 (fun j => match Nat.blt j 1 with | true => bitsOf 2 0 j | false => false) = b0 →
        e 1 (fun j => match Nat.blt j 1 with | true => bitsOf 2 1 j | false => false) = b1 →
        disagreeCount instHalf e = 2 := by
      intro b0 b1 hb0 hb1
      have ht0 :
          (evalF2Poly polyX0 (bitsOf 2 0) !=
            evalF2Poly polyX1 (coupleBits e 2 (bitsOf 2 0))) = b0 := by
        rw [eval_polyX0, eval_polyX1]
        change (bitsOf 2 0 0 !=
          boolXor (bitsOf 2 0 1) (e 1 (fun j => match Nat.blt j 1 with | true => bitsOf 2 0 j | false => false))) = b0
        rw [hb0]
        cases b0 <;> decide
      have ht2 :
          (evalF2Poly polyX0 (bitsOf 2 2) !=
            evalF2Poly polyX1 (coupleBits e 2 (bitsOf 2 2))) = !b0 := by
        rw [eval_polyX0, eval_polyX1]
        change (bitsOf 2 2 0 !=
          boolXor (bitsOf 2 2 1) (e 1 (fun j => match Nat.blt j 1 with | true => bitsOf 2 2 j | false => false))) = !b0
        rw [← pref0_eq_pref2, hb0]
        cases b0 <;> decide
      have ht1 :
          (evalF2Poly polyX0 (bitsOf 2 1) !=
            evalF2Poly polyX1 (coupleBits e 2 (bitsOf 2 1))) = !b1 := by
        rw [eval_polyX0, eval_polyX1]
        change (bitsOf 2 1 0 !=
          boolXor (bitsOf 2 1 1) (e 1 (fun j => match Nat.blt j 1 with | true => bitsOf 2 1 j | false => false))) = !b1
        rw [hb1]
        cases b1 <;> decide
      have ht3 :
          (evalF2Poly polyX0 (bitsOf 2 3) !=
            evalF2Poly polyX1 (coupleBits e 2 (bitsOf 2 3))) = b1 := by
        rw [eval_polyX0, eval_polyX1]
        change (bitsOf 2 3 0 !=
          boolXor (bitsOf 2 3 1) (e 1 (fun j => match Nat.blt j 1 with | true => bitsOf 2 3 j | false => false))) = b1
        rw [← pref1_eq_pref3, hb1]
        cases b1 <;> decide
      change (if evalF2Poly polyX0 (bitsOf 2 3) != evalF2Poly polyX1 (coupleBits e 2 (bitsOf 2 3)) then 1 else 0) +
        ((if evalF2Poly polyX0 (bitsOf 2 2) != evalF2Poly polyX1 (coupleBits e 2 (bitsOf 2 2)) then 1 else 0) +
        ((if evalF2Poly polyX0 (bitsOf 2 1) != evalF2Poly polyX1 (coupleBits e 2 (bitsOf 2 1)) then 1 else 0) +
        ((if evalF2Poly polyX0 (bitsOf 2 0) != evalF2Poly polyX1 (coupleBits e 2 (bitsOf 2 0)) then 1 else 0) + 0))) = 2
      rw [ht0, ht1, ht2, ht3]
      cases b0 <;> cases b1 <;> decide
    have hval := hcnt _ _ rfl rfl
    change 1 * 2 ^ 2 ≤ 2 * disagreeCount instHalf e
    rw [hval]
    decide

end DriveCurated.Batch243.TC1229
