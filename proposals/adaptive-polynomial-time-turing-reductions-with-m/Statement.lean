/-!
Open Problem TC1273 (arXiv:2612.15900v1, Dec 2026):
Does there exist a polynomial-time adaptive Turing reduction from `CollisionAvoid`
to `Avoid` making `poly(L)` adaptive queries on input circuits of description length `L`?

Primary Source:
- Jiatu Li and Tianqi Yang,
  "Generalized Range Avoidance, Collision Avoidance, and Reductions",
  arXiv:2612.15900v1 [cs.CC], Dec 2026, Section 1 (Footnote 1 and Figure 1) and Section 2.
-/

namespace DriveCurated.Batch254.TC1273

/-- Append associativity proved in core Init. -/
theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

/-- Prefix-injective binary encoding predicate. -/
def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

theorem inj_of_prefixInj {α : Type} {enc : α → List Bool} (hp : PrefixInj enc) :
    ∀ a b, enc a = enc b → a = b := by
  intro a b h
  have h' : enc a ++ [] = enc b ++ [] := by rw [h]
  exact (hp a b [] [] h').1

def encodeBoolPF : Bool → List Bool
  | false => [false]
  | true => [true]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r1 r2 h
  cases a <;> cases b <;> dsimp [encodeBoolPF] at h
  · injection h with _ hr; exact ⟨rfl, hr⟩
  · cases h
  · cases h
  · injection h with _ hr; exact ⟨rfl, hr⟩

def bitVal : Bool → Nat
  | false => 0
  | true => 1

def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 => incBits (natToBits n)

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => bitVal b + 2 * bitsToNat bs

theorem bitsToNat_incBits : ∀ bs : List Bool, bitsToNat (incBits bs) = bitsToNat bs + 1
  | [] => rfl
  | false :: _ => by dsimp [incBits, bitsToNat, bitVal]; omega
  | true :: bs => by
    dsimp [incBits, bitsToNat, bitVal]
    have ih := bitsToNat_incBits bs
    omega

theorem bitsToNat_natToBits : ∀ n : Nat, bitsToNat (natToBits n) = n
  | 0 => rfl
  | n + 1 => by
    dsimp [natToBits]
    rw [bitsToNat_incBits, bitsToNat_natToBits n]

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro a
  induction a with
  | nil =>
    intro b r1 r2 h
    cases b with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ htl
      exact ⟨rfl, htl⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro b r1 r2 h
    cases b with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have heq := res.1
      subst hb; subst heq
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool := tagBits (natToBits n)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

def encodePairPF {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool
  | (a, b) => ea a ++ eb b

theorem prefixInj_encodePairPF {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : PrefixInj ea) (hb : PrefixInj eb) : PrefixInj (encodePairPF ea eb) := by
  intro p1 p2 r1 r2 h
  cases p1 with | mk a1 b1 =>
  cases p2 with | mk a2 b2 =>
  dsimp [encodePairPF] at h
  rw [append_assoc_local, append_assoc_local] at h
  have ra := ha a1 a2 (eb b1 ++ r1) (eb b2 ++ r2) h
  have rb := hb b1 b2 r1 r2 ra.2
  have eqA := ra.1; have eqB := rb.1
  subst eqA; subst eqB
  exact ⟨rfl, rb.2⟩

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

theorem prefixInj_encodeListPF {α : Type} {ea : α → List Bool}
    (ha : PrefixInj ea) : PrefixInj (encodeListPF ea) := by
  intro xs
  induction xs with
  | nil =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [encodeListPF] at h
      cases h
  | cons x xs ih =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      cases h
    | cons y ys =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [append_assoc_local, append_assoc_local] at h1
      have rx := ha x y (encodeListPF ea xs ++ r1) (encodeListPF ea ys ++ r2) h1
      have rxs := ih ys r1 r2 rx.2
      have eqX := rx.1; have eqXs := rxs.1
      subst eqX; subst eqXs
      exact ⟨rfl, rxs.2⟩

/-- Multi-output combinational Boolean circuit. -/
inductive Gate : Type
  | input (i : Nat)
  | const (b : Bool)
  | not (g : Nat)
  | and (g1 g2 : Nat)
  | or (g1 g2 : Nat)
  deriving DecidableEq

structure BoolCircuit : Type where
  numInputs : Nat
  gates : List Gate
  outputs : List Nat
  deriving DecidableEq

def validGate (numInputs idx : Nat) : Gate → Bool
  | .input i => decide (i < numInputs)
  | .const _ => true
  | .not g => decide (g < idx)
  | .and g1 g2 => decide (g1 < idx) && decide (g2 < idx)
  | .or g1 g2 => decide (g1 < idx) && decide (g2 < idx)

def validGatesFrom (numInputs idx : Nat) : List Gate → Bool
  | [] => true
  | g :: gs => validGate numInputs idx g && validGatesFrom numInputs (idx + 1) gs

def ValidCircuit (C : BoolCircuit) : Bool :=
  validGatesFrom C.numInputs 0 C.gates &&
  C.outputs.all (fun idx => decide (idx < C.gates.length))

def listNthBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => listNthBool bs n

def evalGate (xs vals : List Bool) : Gate → Bool
  | .input i => listNthBool xs i
  | .const b => b
  | .not g => !(listNthBool vals g)
  | .and g1 g2 => listNthBool vals g1 && listNthBool vals g2
  | .or g1 g2 => listNthBool vals g1 || listNthBool vals g2

def evalGatesAux (xs vals : List Bool) : List Gate → List Bool
  | [] => vals
  | g :: gs => evalGatesAux xs (vals ++ [evalGate xs vals g]) gs

def evalCircuit (C : BoolCircuit) (xs : List Bool) : List Bool :=
  let vals := evalGatesAux xs [] C.gates
  C.outputs.map (fun idx => listNthBool vals idx)

/-- `Avoid`: given `C : {0,1}^n → {0,1}^{n+1}`, find `y ∉ Range(C)`. -/
def ValidAvoidInstance (C : BoolCircuit) : Prop :=
  ValidCircuit C = true ∧ C.outputs.length = C.numInputs + 1

def IsAvoidSolution (C : BoolCircuit) (y : List Bool) : Prop :=
  y.length = C.outputs.length ∧
  ∀ x : List Bool, x.length = C.numInputs → evalCircuit C x ≠ y

/-- `CollisionAvoid` (`2612.15900` Def. 2.3): given `C : {0,1}^n → {0,1}^n`, output
    `(NON-IMAGE, y)` with `y ∉ Range(C)` or `(NON-COLLISION, x)` with `C(x) ≠ C(x')` for all `x' ≠ x`. -/
inductive CollisionAvoidTag : Type
  | nonImage
  | nonCollision
  deriving DecidableEq

structure CollisionAvoidAns : Type where
  tag : CollisionAvoidTag
  bits : List Bool
  deriving DecidableEq

def ValidCollisionAvoidInstance (C : BoolCircuit) : Prop :=
  ValidCircuit C = true ∧ C.outputs.length = C.numInputs

def IsCollisionAvoidSolution (C : BoolCircuit) (ans : CollisionAvoidAns) : Prop :=
  ans.bits.length = C.numInputs ∧
  (ans.tag = .nonImage →
    ∀ x : List Bool, x.length = C.numInputs → evalCircuit C x ≠ ans.bits) ∧
  (ans.tag = .nonCollision →
    ∀ x' : List Bool, x'.length = C.numInputs →
      evalCircuit C x' = evalCircuit C ans.bits → x' = ans.bits)

/-- Prefix-free binary encodings for circuits and `CollisionAvoid` witnesses. -/
def encodeGatePF : Gate → List Bool
  | .input i => false :: false :: encodeNatPF i
  | .const b => false :: true :: encodeBoolPF b
  | .not g => true :: false :: false :: encodeNatPF g
  | .and g1 g2 => true :: false :: true :: (encodeNatPF g1 ++ encodeNatPF g2)
  | .or g1 g2 => true :: true :: (encodeNatPF g1 ++ encodeNatPF g2)

theorem prefixInj_encodeGatePF : PrefixInj encodeGatePF := by
  intro a b r1 r2 h
  cases a <;> cases b <;> dsimp [encodeGatePF] at h
  · injection h with _ h1; injection h1 with _ h2
    have res := prefixInj_encodeNatPF _ _ r1 r2 h2
    rw [res.1]; exact ⟨rfl, res.2⟩
  · injection h with _ h1; cases h1
  · cases h
  · cases h
  · cases h
  · injection h with _ h1; cases h1
  · injection h with _ h1; injection h1 with _ h2
    have res := prefixInj_encodeBoolPF _ _ r1 r2 h2
    rw [res.1]; exact ⟨rfl, res.2⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · injection h with _ h1; injection h1 with _ h2; injection h2 with _ h3
    have res := prefixInj_encodeNatPF _ _ r1 r2 h3
    rw [res.1]; exact ⟨rfl, res.2⟩
  · injection h with _ h1; injection h1 with _ h2; cases h2
  · injection h with _ h1; cases h1
  · cases h
  · cases h
  · injection h with _ h1; injection h1 with _ h2; cases h2
  · injection h with _ h1; injection h1 with _ h2; injection h2 with _ h3
    rw [append_assoc_local, append_assoc_local] at h3
    have rA := prefixInj_encodeNatPF _ _ _ _ h3
    have rB := prefixInj_encodeNatPF _ _ r1 r2 rA.2
    rw [rA.1, rB.1]; exact ⟨rfl, rB.2⟩
  · injection h with _ h1; cases h1
  · cases h
  · cases h
  · injection h with _ h1; cases h1
  · injection h with _ h1; cases h1
  · injection h with _ h1; injection h1 with _ h2
    rw [append_assoc_local, append_assoc_local] at h2
    have rA := prefixInj_encodeNatPF _ _ _ _ h2
    have rB := prefixInj_encodeNatPF _ _ r1 r2 rA.2
    rw [rA.1, rB.1]; exact ⟨rfl, rB.2⟩

def encodeCircuitPF (C : BoolCircuit) : List Bool :=
  encodePairPF encodeNatPF
    (encodePairPF (encodeListPF encodeGatePF) (encodeListPF encodeNatPF))
    (C.numInputs, (C.gates, C.outputs))

theorem prefixInj_encodeCircuitPF : PrefixInj encodeCircuitPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF prefixInj_encodeNatPF
    (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeGatePF) (prefixInj_encodeListPF prefixInj_encodeNatPF))
    (a.numInputs, (a.gates, a.outputs)) (b.numInputs, (b.gates, b.outputs)) r1 r2 h
  cases a; cases b
  dsimp at res
  have hn := congrArg Prod.fst res.1
  have hr := congrArg Prod.snd res.1
  have hg := congrArg Prod.fst hr
  have ho := congrArg Prod.snd hr
  dsimp at hn hg ho
  subst hn; subst hg; subst ho
  exact ⟨rfl, res.2⟩

def encodeCollisionAvoidTagPF : CollisionAvoidTag → List Bool
  | .nonImage => [false]
  | .nonCollision => [true]

theorem prefixInj_encodeCollisionAvoidTagPF : PrefixInj encodeCollisionAvoidTagPF := by
  intro a b r1 r2 h
  cases a <;> cases b <;> dsimp [encodeCollisionAvoidTagPF] at h
  · injection h with _ hr; exact ⟨rfl, hr⟩
  · cases h
  · cases h
  · injection h with _ hr; exact ⟨rfl, hr⟩

def encodeCollisionAvoidAnsPF (ans : CollisionAvoidAns) : List Bool :=
  encodePairPF encodeCollisionAvoidTagPF (encodeListPF encodeBoolPF) (ans.tag, ans.bits)

theorem prefixInj_encodeCollisionAvoidAnsPF : PrefixInj encodeCollisionAvoidAnsPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF prefixInj_encodeCollisionAvoidTagPF
    (prefixInj_encodeListPF prefixInj_encodeBoolPF)
    (a.tag, a.bits) (b.tag, b.bits) r1 r2 h
  cases a; cases b
  dsimp at res
  have ht := congrArg Prod.fst res.1
  have hb := congrArg Prod.snd res.1
  dsimp at ht hb
  subst ht; subst hb
  exact ⟨rfl, res.2⟩

/-- Deterministic Turing transducer with adaptive query/answer tapes to a search oracle `O`. -/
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

inductive OracleStep (S : Nat) : Type
  | work (q' : Fin S) (w : Option Bool) (mWork : Move) (mAns : Move)
      (qPush : Option Bool) (outPush : Option Bool)
  | query (q' : Fin S)

structure OracleDetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option Bool → Option (OracleStep numStates)

def runOracleLoop (tm : OracleDetOutTM) (O : List Bool → List Bool)
    (q : Fin tm.numStates) (workTape ansTape : List (Option Bool))
    (workHead ansHead : Nat) (qBuf outBuf : List Bool) (qCount : Nat) :
    Nat → Option (List Bool × Nat)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape workTape workHead) (readTape ansTape ansHead) with
    | none => some (outBuf, qCount)
    | some (.work q' w mw ma qp op) =>
      let qBuf' := match qp with | none => qBuf | some b => qBuf ++ [b]
      let outBuf' := match op with | none => outBuf | some b => outBuf ++ [b]
      runOracleLoop tm O q' (writeTape workTape workHead w) ansTape
        (moveHead workHead mw) (moveHead ansHead ma) qBuf' outBuf' qCount fuel
    | some (.query q') =>
      runOracleLoop tm O q' workTape ((O qBuf).map some)
        workHead 0 [] outBuf (qCount + 1) fuel

def runOracle (tm : OracleDetOutTM) (O : List Bool → List Bool)
    (inp : List Bool) (fuel : Nat) : Option (List Bool × Nat) :=
  runOracleLoop tm O tm.start (inp.map some) [] 0 0 [] [] 0 fuel

def ValidAvoidOracle (O : List Bool → List Bool) : Prop :=
  ∀ C : BoolCircuit, ValidAvoidInstance C → IsAvoidSolution C (O (encodeCircuitPF C))

/--
Open Problem TC1273 (`arXiv:2612.15900v1`, Section 1 fn. 1):
Does there exist a polynomial-time adaptive Turing reduction making `poly(L)` adaptive queries
from `CollisionAvoid` to `Avoid` (working for every valid `Avoid` oracle `O`)?
-/
def TC1273_PolyAdaptiveCollisionAvoidToAvoid : Prop :=
  ∃ (tm : OracleDetOutTM) (c d : Nat), ∀ (C : BoolCircuit),
    ValidCollisionAvoidInstance C →
    ∀ (O : List Bool → List Bool), ValidAvoidOracle O →
    let L := (encodeCircuitPF C).length
    ∃ (out : List Bool) (qCount : Nat) (ans : CollisionAvoidAns),
      runOracle tm O (encodeCircuitPF C) (c * (L ^ d + 1)) = some (out, qCount) ∧
      qCount ≤ c * (L ^ d + 1) ∧
      out = encodeCollisionAvoidAnsPF ans ∧
      IsCollisionAvoidSolution C ans

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

/-- Constant-false `1 → 1` circuit `C(x) = 0`. -/
def constZeroCircuit1 : BoolCircuit :=
  { numInputs := 1, gates := [.const false], outputs := [0] }

/-- Identity `1 → 1` circuit `C(x) = x`. -/
def idCircuit1 : BoolCircuit :=
  { numInputs := 1, gates := [.input 0], outputs := [0] }

theorem bool_list_len1 (x : List Bool) (hx : x.length = 1) : x = [false] ∨ x = [true] := by
  cases x with
  | nil => cases hx
  | cons b tl =>
    cases tl with
    | nil => cases b with | false => exact Or.inl rfl | true => exact Or.inr rfl
    | cons _ _ => cases hx

theorem sanity_constZeroCircuit1_witness :
    ValidCollisionAvoidInstance constZeroCircuit1 ∧
    IsCollisionAvoidSolution constZeroCircuit1 ⟨.nonImage, [true]⟩ ∧
    ¬ IsCollisionAvoidSolution constZeroCircuit1 ⟨.nonCollision, [false]⟩ := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, ?_, fun h => by cases h⟩, ?_⟩
  · intro _ x hx
    cases bool_list_len1 x hx with
    | inl h0 => subst h0; decide
    | inr h1 => subst h1; decide
  · intro ⟨_, _, hNC⟩
    have hEq := hNC rfl [true] rfl (by decide)
    cases hEq

theorem sanity_idCircuit1_witness :
    ValidCollisionAvoidInstance idCircuit1 ∧
    IsCollisionAvoidSolution idCircuit1 ⟨.nonCollision, [false]⟩ ∧
    ¬ IsCollisionAvoidSolution idCircuit1 ⟨.nonImage, [false]⟩ := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, (fun h => by cases h), ?_⟩, ?_⟩
  · intro _ x' hx' hEq
    cases bool_list_len1 x' hx' with
    | inl h0 => exact h0
    | inr h1 => subst h1; cases hEq
  · intro ⟨_, hNI, _⟩
    exact hNI rfl [false] rfl rfl

end DriveCurated.Batch254.TC1273
