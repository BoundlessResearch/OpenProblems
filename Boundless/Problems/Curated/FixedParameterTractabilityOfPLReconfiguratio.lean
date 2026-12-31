/-!
Open Problem SE1074 (`LIPIcs.MFCS.2026.55`, Section 1 p. 3 & Section 4 p. 10):
Is the parameterized variant `p-phi-Reconfiguration` on uncolored paths—equivalently
`p-L-Reconfiguration` for regular languages `L subseteq {0, 1}*` under the token
jumping rule, parameterized by the number of tokens `k` (Hamming weight of the input
strings)—fixed-parameter tractable?

Primary Source:
- Kord Eickmeyer, Tatsuya Gima, Michael Lampis, Valia Mitsou, Edouard Nemery,
  Yota Otachi, Manolis Vasilakis, and Daniel Vaz,
  "Lower Bounds for Meta-Reconfiguration", MFCS 2026 (LIPIcs 386:55), Sections 1, 2, and 4.
-/

namespace DriveCurated.Batch261.SE1074

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Halting Turing Machines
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

def encodeBoolPF (b : Bool) : List Bool := [b]

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

def encodePairPF (x y : List Bool) : List Bool :=
  tagBits x ++ y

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

structure DetTM : Type where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def runDetLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (decide (q = tm.accept))
    | some (q', w, m) =>
      runDetLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDet (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetLoop tm tm.start (inp.map some) 0 fuel

def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

-- =========================================================================
-- Regular Languages (Binary DFA) & Token Jumping Reconfiguration
-- =========================================================================

/-- Deterministic finite automaton over `{false, true}` representing a regular language `L`. -/
structure BinDFA : Type where
  numStates : Nat
  hStates : 0 < numStates
  start : Fin numStates
  accept : Fin numStates → Bool
  step : Fin numStates → Bool → Fin numStates

def BinDFA.run (M : BinDFA) : Fin M.numStates → List Bool → Fin M.numStates
  | q, [] => q
  | q, b :: bs => M.run (M.step q b) bs

def BinDFA.accepts (M : BinDFA) (w : List Bool) : Bool :=
  M.accept (M.run M.start w)

/-- Number of tokens (`true` bits) in a binary string. -/
def hammingWeight : List Bool → Nat
  | [] => 0
  | true :: ws => hammingWeight ws + 1
  | false :: ws => hammingWeight ws

def getBitAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => getBitAt bs k

/-- Token jumping step (`LIPIcs.MFCS.2026.55`, Sec. 2 / Sec. 3): move one `true` token
    from index `i` to index `j != i` currently holding `false`, leaving all other positions fixed. -/
def TokenJumpStep (u v : List Bool) : Prop :=
  u.length = v.length ∧
  ∃ i j : Nat,
    i < u.length ∧ j < u.length ∧ i ≠ j ∧
    getBitAt u i = true ∧ getBitAt v i = false ∧
    getBitAt u j = false ∧ getBitAt v j = true ∧
    ∀ m : Nat, m < u.length → m ≠ i → m ≠ j → getBitAt u m = getBitAt v m

/-- Valid token-jumping reconfiguration sequence from `s` to `t` staying inside `L(M)`. -/
inductive TokenJumpReach (M : BinDFA) : List Bool → List Bool → Prop where
  | refl {w : List Bool} : M.accepts w = true → TokenJumpReach M w w
  | step {u v w : List Bool} :
      M.accepts u = true → TokenJumpStep u v → TokenJumpReach M v w → TokenJumpReach M u w

/-- SE1074 (Open Problem, Eickmeyer et al., MFCS 2026, Section 4):
    For every regular language `L = L(M) subseteq {0, 1}*`, is `p-L-Reconfiguration`
    (equivalently `p-phi-Reconfiguration` on uncolored paths under token jumping),
    parameterized by the token count `k = hammingWeight s`, fixed-parameter tractable? -/
def SE1074_RegularLanguageReconfigFPT : Prop :=
  ∀ M : BinDFA,
    ∃ (tm : DetTM) (fTM : DetOutTM) (f : Nat → Nat) (c d : Nat),
      (∀ k : Nat, ∃ tf : Nat, runDetOut fTM (encodeNatPF k) tf = some (encodeNatPF (f k))) ∧
      ∀ s t : List Bool,
        s.length = t.length →
        hammingWeight s = hammingWeight t →
        let k := hammingWeight s
        let inp := encodePairPF (encodeListPF encodeBoolPF s) (encodeListPF encodeBoolPF t)
        ∃ b : Bool,
          runDet tm inp (f k * polyBound c d inp.length) = some b ∧
          (TokenJumpReach M s t ↔ b = true)

-- =========================================================================
-- Sanity Witness: 1-State Universal DFA Reconfiguring `[true, false]` to `[false, true]`
-- =========================================================================

def se1074WitnessDFA : BinDFA :=
  { numStates := 1
    hStates := Nat.zero_lt_one
    start := ⟨0, Nat.zero_lt_one⟩
    accept := fun _ => true
    step := fun q _ => q }

theorem se1074_sanity_witness :
    TokenJumpReach se1074WitnessDFA [true, false] [false, true] := by
  have hstep : TokenJumpStep [true, false] [false, true] := by
    refine ⟨rfl, 0, 1, Nat.zero_lt_succ 1, Nat.lt_succ_self 1, by decide, rfl, rfl, rfl, rfl, ?_⟩
    intro m hm h0 h1
    dsimp [List.length] at hm
    omega
  exact TokenJumpReach.step rfl hstep (TokenJumpReach.refl rfl)

end DriveCurated.Batch261.SE1074
