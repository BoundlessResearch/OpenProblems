/-!
Open Problem SE1061 (`arXiv:1504.06534v1`, Section 4 and Section 5 Conclusion):
Is round-bounded model checking decidable for parameterized distributed ring
algorithms against full `DataPDL` (dropping the unambiguity restriction `DataPDL^⊖`)?

Primary Source:
- C. Aiswarya, Benedikt Bollig, and Paul Gastin,
  "An Automata-Theoretic Approach to the Verification of Distributed Algorithms",
  arXiv:1504.06534v1 [cs.LO], Apr 2015, Sections 2–5.
-/

namespace DriveCurated.Batch256.SE1061

/-- Prefix-free property for binary encodings. -/
def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2 : _, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

private theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private theorem lt_two_pow_succ : ∀ n : Nat, n < 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    have h := lt_two_pow_succ n
    change n + 1 < (2 ^ (n + 1)) * 2
    omega

private theorem bitsToNat_natToBitsAux :
    ∀ (k n : Nat), n < 2 ^ k → bitsToNat (natToBitsAux k n) = n
  | 0, n, hn => by
    change n < 1 at hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | _ + 1, 0, _ => rfl
  | k + 1, m + 1, hn => by
    have hdiv : (m + 1) / 2 < 2 ^ k := by
      change m + 1 < (2 ^ k) * 2 at hn
      omega
    have ih := bitsToNat_natToBitsAux k ((m + 1) / 2) hdiv
    simp only [natToBitsAux, bitsToNat]
    rw [ih]
    by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

private theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n :=
  bitsToNat_natToBitsAux (n + 1) n (lt_two_pow_succ n)

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

private theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro bs1
  induction bs1 with
  | nil =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have eq1 := res.1
      subst hb; subst eq1
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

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
  cases ra.1; cases rb.1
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
      cases rx.1; cases rxs.1
      exact ⟨rfl, rxs.2⟩

/-- Deterministic single-tape Turing transducer (`SE1055`/`SE1057`-style). -/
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

/-- Distributed algorithm syntax (`arXiv:1504.06534v1`, Definition 1):
    `s₀` is state `0`, and `id` is read-only register `0`. -/
inductive SendCmd : Type
  | skip
  | fwd
  | left (r : Nat)
  | right (r : Nat)
  | leftRight (rL rR : Nat)
  deriving DecidableEq

inductive RecCmd : Type
  | skip
  | left (r : Nat)
  | right (r : Nat)
  | leftRight (rL rR : Nat)
  deriving DecidableEq

inductive Guard : Type
  | lt (r1 r2 : Nat)
  | eq (r1 r2 : Nat)
  deriving DecidableEq

structure Update : Type where
  dst : Nat
  src : Nat
  deriving DecidableEq

structure Transition : Type where
  src : Nat
  dst : Nat
  send : SendCmd
  recv : RecCmd
  guards : List Guard
  updates : List Update
  deriving DecidableEq

structure DistAlg : Type where
  numStates : Nat
  numRegs : Nat
  transitions : List Transition
  deriving DecidableEq

def encodeSendCmdPF : SendCmd → List Bool
  | .skip => encodeNatPF 0
  | .fwd => encodeNatPF 1
  | .left r => encodeNatPF 2 ++ encodeNatPF r
  | .right r => encodeNatPF 3 ++ encodeNatPF r
  | .leftRight rL rR => encodeNatPF 4 ++ (encodeNatPF rL ++ encodeNatPF rR)

theorem prefixInj_encodeSendCmdPF : PrefixInj encodeSendCmdPF := by
  intro a
  cases a with
  | skip =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeSendCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case skip => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | fwd =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeSendCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case fwd => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | left r =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeSendCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case left r' =>
      have r1' := prefixInj_encodeNatPF r r' r1 r2 ht.2
      rw [r1'.1]; exact ⟨rfl, r1'.2⟩
    all_goals cases ht.1
  | right r =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeSendCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case right r' =>
      have r1' := prefixInj_encodeNatPF r r' r1 r2 ht.2
      rw [r1'.1]; exact ⟨rfl, r1'.2⟩
    all_goals cases ht.1
  | leftRight rL rR =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeSendCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case leftRight rL' rR' =>
      have hbody := ht.2
      repeat rw [append_assoc_local] at hbody
      have r1' := prefixInj_encodeNatPF rL rL' (encodeNatPF rR ++ r1) (encodeNatPF rR' ++ r2) hbody
      have r2' := prefixInj_encodeNatPF rR rR' r1 r2 r1'.2
      rw [r1'.1, r2'.1]; exact ⟨rfl, r2'.2⟩
    all_goals cases ht.1

def encodeRecCmdPF : RecCmd → List Bool
  | .skip => encodeNatPF 0
  | .left r => encodeNatPF 1 ++ encodeNatPF r
  | .right r => encodeNatPF 2 ++ encodeNatPF r
  | .leftRight rL rR => encodeNatPF 3 ++ (encodeNatPF rL ++ encodeNatPF rR)

theorem prefixInj_encodeRecCmdPF : PrefixInj encodeRecCmdPF := by
  intro a
  cases a with
  | skip =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeRecCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case skip => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | left r =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeRecCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case left r' =>
      have r1' := prefixInj_encodeNatPF r r' r1 r2 ht.2
      rw [r1'.1]; exact ⟨rfl, r1'.2⟩
    all_goals cases ht.1
  | right r =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeRecCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case right r' =>
      have r1' := prefixInj_encodeNatPF r r' r1 r2 ht.2
      rw [r1'.1]; exact ⟨rfl, r1'.2⟩
    all_goals cases ht.1
  | leftRight rL rR =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeRecCmdPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case leftRight rL' rR' =>
      have hbody := ht.2
      repeat rw [append_assoc_local] at hbody
      have r1' := prefixInj_encodeNatPF rL rL' (encodeNatPF rR ++ r1) (encodeNatPF rR' ++ r2) hbody
      have r2' := prefixInj_encodeNatPF rR rR' r1 r2 r1'.2
      rw [r1'.1, r2'.1]; exact ⟨rfl, r2'.2⟩
    all_goals cases ht.1

def encodeGuardPF : Guard → List Bool
  | .lt a b => false :: (encodeNatPF a ++ encodeNatPF b)
  | .eq a b => true :: (encodeNatPF a ++ encodeNatPF b)

theorem prefixInj_encodeGuardPF : PrefixInj encodeGuardPF := by
  intro a
  cases a with
  | lt x y =>
    intro b r1 r2 h
    cases b with
    | lt x' y' =>
      dsimp [encodeGuardPF] at h
      injection h with _ h1
      rw [append_assoc_local, append_assoc_local] at h1
      have ra := prefixInj_encodeNatPF x x' (encodeNatPF y ++ r1) (encodeNatPF y' ++ r2) h1
      have rb := prefixInj_encodeNatPF y y' r1 r2 ra.2
      rw [ra.1, rb.1]; exact ⟨rfl, rb.2⟩
    | eq _ _ =>
      dsimp [encodeGuardPF] at h
      cases h
  | eq x y =>
    intro b r1 r2 h
    cases b with
    | lt _ _ =>
      dsimp [encodeGuardPF] at h
      cases h
    | eq x' y' =>
      dsimp [encodeGuardPF] at h
      injection h with _ h1
      rw [append_assoc_local, append_assoc_local] at h1
      have ra := prefixInj_encodeNatPF x x' (encodeNatPF y ++ r1) (encodeNatPF y' ++ r2) h1
      have rb := prefixInj_encodeNatPF y y' r1 r2 ra.2
      rw [ra.1, rb.1]; exact ⟨rfl, rb.2⟩

def encodeUpdatePF (u : Update) : List Bool :=
  encodePairPF encodeNatPF encodeNatPF (u.dst, u.src)

theorem prefixInj_encodeUpdatePF : PrefixInj encodeUpdatePF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF
    (a.dst, a.src) (b.dst, b.src) r1 r2 h
  cases a; cases b
  dsimp at res
  have hd := congrArg Prod.fst res.1
  have hs := congrArg Prod.snd res.1
  dsimp at hd hs
  subst hd; subst hs
  exact ⟨rfl, res.2⟩

def encodeTransitionPF (t : Transition) : List Bool :=
  encodePairPF
    (encodePairPF encodeNatPF encodeNatPF)
    (encodePairPF
      (encodePairPF encodeSendCmdPF encodeRecCmdPF)
      (encodePairPF (encodeListPF encodeGuardPF) (encodeListPF encodeUpdatePF)))
    ((t.src, t.dst), ((t.send, t.recv), (t.guards, t.updates)))

theorem prefixInj_encodeTransitionPF : PrefixInj encodeTransitionPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF
    (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
    (prefixInj_encodePairPF
      (prefixInj_encodePairPF prefixInj_encodeSendCmdPF prefixInj_encodeRecCmdPF)
      (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeGuardPF)
        (prefixInj_encodeListPF prefixInj_encodeUpdatePF)))
    ((a.src, a.dst), ((a.send, a.recv), (a.guards, a.updates)))
    ((b.src, b.dst), ((b.send, b.recv), (b.guards, b.updates)))
    r1 r2 h
  cases a; cases b
  dsimp at res
  have h1 := congrArg (fun p => p.1.1) res.1
  have h2 := congrArg (fun p => p.1.2) res.1
  have h3 := congrArg (fun p => p.2.1.1) res.1
  have h4 := congrArg (fun p => p.2.1.2) res.1
  have h5 := congrArg (fun p => p.2.2.1) res.1
  have h6 := congrArg (fun p => p.2.2.2) res.1
  dsimp at h1 h2 h3 h4 h5 h6
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  exact ⟨rfl, res.2⟩

def encodeDistAlgPF (D : DistAlg) : List Bool :=
  encodePairPF (encodePairPF encodeNatPF encodeNatPF) (encodeListPF encodeTransitionPF)
    ((D.numStates, D.numRegs), D.transitions)

theorem prefixInj_encodeDistAlgPF : PrefixInj encodeDistAlgPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF
    (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
    (prefixInj_encodeListPF prefixInj_encodeTransitionPF)
    ((a.numStates, a.numRegs), a.transitions)
    ((b.numStates, b.numRegs), b.transitions)
    r1 r2 h
  cases a; cases b
  dsimp at res
  have h1 := congrArg (fun p => p.1.1) res.1
  have h2 := congrArg (fun p => p.1.2) res.1
  have h3 := congrArg (fun p => p.2) res.1
  dsimp at h1 h2 h3
  subst h1; subst h2; subst h3
  exact ⟨rfl, res.2⟩

/-- Comparison operators in `DataPDL` (`arXiv:1504.06534v1`, Section 3). -/
inductive CmpOp : Type
  | eq | ne | lt | le
  deriving DecidableEq

def encodeCmpOpPF : CmpOp → List Bool
  | .eq => encodeNatPF 0
  | .ne => encodeNatPF 1
  | .lt => encodeNatPF 2
  | .le => encodeNatPF 3

theorem prefixInj_encodeCmpOpPF : PrefixInj encodeCmpOpPF := by
  intro a
  cases a with
  | eq =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeCmpOpPF] at h <;> have ht := prefixInj_encodeNatPF _ _ _ _ h
    case eq => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | ne =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeCmpOpPF] at h <;> have ht := prefixInj_encodeNatPF _ _ _ _ h
    case ne => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | lt =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeCmpOpPF] at h <;> have ht := prefixInj_encodeNatPF _ _ _ _ h
    case lt => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | le =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeCmpOpPF] at h <;> have ht := prefixInj_encodeNatPF _ _ _ _ h
    case le => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1

/-- Combined syntax for full `DataPDL` local formulas and path formulas (`Definition 6`).
    Using one inductive avoids mutual-inductive `DecidableEq` boilerplate while
    `checkPDLKind` enforces exact syntactic separation between formulas and paths. -/
inductive PDLSyn : Type
  | marked
  | state (s : Nat)
  | neg (φ : PDLSyn)
  | and (φ ψ : PDLSyn)
  | box (π φ : PDLSyn)
  | regCmp (π1 : PDLSyn) (r1 : Nat) (op : CmpOp) (π2 : PDLSyn) (r2 : Nat)
  | test (φ : PDLSyn)
  | eps
  | left
  | right
  | up
  | down
  | alt (π1 π2 : PDLSyn)
  | comp (π1 π2 : PDLSyn)
  | star (π : PDLSyn)
  deriving DecidableEq

def encodePDLSynPF : PDLSyn → List Bool
  | .marked => encodeNatPF 0
  | .state s => encodeNatPF 1 ++ encodeNatPF s
  | .neg φ => encodeNatPF 2 ++ encodePDLSynPF φ
  | .and φ ψ => encodeNatPF 3 ++ (encodePDLSynPF φ ++ encodePDLSynPF ψ)
  | .box π φ => encodeNatPF 4 ++ (encodePDLSynPF π ++ encodePDLSynPF φ)
  | .regCmp π1 r1 op π2 r2 =>
    encodeNatPF 5 ++
      (encodePDLSynPF π1 ++ (encodeNatPF r1 ++ (encodeCmpOpPF op ++ (encodePDLSynPF π2 ++ encodeNatPF r2))))
  | .test φ => encodeNatPF 6 ++ encodePDLSynPF φ
  | .eps => encodeNatPF 7
  | .left => encodeNatPF 8
  | .right => encodeNatPF 9
  | .up => encodeNatPF 10
  | .down => encodeNatPF 11
  | .alt π1 π2 => encodeNatPF 12 ++ (encodePDLSynPF π1 ++ encodePDLSynPF π2)
  | .comp π1 π2 => encodeNatPF 13 ++ (encodePDLSynPF π1 ++ encodePDLSynPF π2)
  | .star π => encodeNatPF 14 ++ encodePDLSynPF π

theorem prefixInj_encodePDLSynPF : PrefixInj encodePDLSynPF := by
  intro a
  induction a with
  | marked =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case marked => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | state s =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case state t =>
      have rs := prefixInj_encodeNatPF s t r1 r2 ht.2
      rw [rs.1]; exact ⟨rfl, rs.2⟩
    all_goals cases ht.1
  | neg φ ih =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case neg ψ =>
      have rφ := ih ψ r1 r2 ht.2
      rw [rφ.1]; exact ⟨rfl, rφ.2⟩
    all_goals cases ht.1
  | and φ ψ ih1 ih2 =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case and φ' ψ' =>
      have hbody := ht.2
      repeat rw [append_assoc_local] at hbody
      have res1 := ih1 φ' (encodePDLSynPF ψ ++ r1) (encodePDLSynPF ψ' ++ r2) hbody
      have res2 := ih2 ψ' r1 r2 res1.2
      rw [res1.1, res2.1]; exact ⟨rfl, res2.2⟩
    all_goals cases ht.1
  | box π φ ih1 ih2 =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case box π' φ' =>
      have hbody := ht.2
      repeat rw [append_assoc_local] at hbody
      have res1 := ih1 π' (encodePDLSynPF φ ++ r1) (encodePDLSynPF φ' ++ r2) hbody
      have res2 := ih2 φ' r1 r2 res1.2
      rw [res1.1, res2.1]; exact ⟨rfl, res2.2⟩
    all_goals cases ht.1
  | regCmp π1 r1 op π2 r2 ih1 ih2 =>
    intro b s1 s2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case regCmp π1' r1' op' π2' r2' =>
      have h1 := ht.2
      repeat rw [append_assoc_local] at h1
      have res1 := ih1 π1'
        (encodeNatPF r1 ++ (encodeCmpOpPF op ++ (encodePDLSynPF π2 ++ (encodeNatPF r2 ++ s1))))
        (encodeNatPF r1' ++ (encodeCmpOpPF op' ++ (encodePDLSynPF π2' ++ (encodeNatPF r2' ++ s2)))) h1
      have h2 := res1.2
      repeat rw [append_assoc_local] at h2
      have res2 := prefixInj_encodeNatPF r1 r1'
        (encodeCmpOpPF op ++ (encodePDLSynPF π2 ++ (encodeNatPF r2 ++ s1)))
        (encodeCmpOpPF op' ++ (encodePDLSynPF π2' ++ (encodeNatPF r2' ++ s2))) h2
      have h3 := res2.2
      repeat rw [append_assoc_local] at h3
      have res3 := prefixInj_encodeCmpOpPF op op'
        (encodePDLSynPF π2 ++ (encodeNatPF r2 ++ s1))
        (encodePDLSynPF π2' ++ (encodeNatPF r2' ++ s2)) h3
      have h4 := res3.2
      repeat rw [append_assoc_local] at h4
      have res4 := ih2 π2' (encodeNatPF r2 ++ s1) (encodeNatPF r2' ++ s2) h4
      have res5 := prefixInj_encodeNatPF r2 r2' s1 s2 res4.2
      rw [res1.1, res2.1, res3.1, res4.1, res5.1]
      exact ⟨rfl, res5.2⟩
    all_goals cases ht.1
  | test φ ih =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case test ψ =>
      have rφ := ih ψ r1 r2 ht.2
      rw [rφ.1]; exact ⟨rfl, rφ.2⟩
    all_goals cases ht.1
  | eps =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case eps => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | left =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case left => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | right =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case right => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | up =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case up => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | down =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case down => exact ⟨rfl, ht.2⟩
    all_goals cases ht.1
  | alt π1 π2 ih1 ih2 =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case alt π1' π2' =>
      have hbody := ht.2
      repeat rw [append_assoc_local] at hbody
      have res1 := ih1 π1' (encodePDLSynPF π2 ++ r1) (encodePDLSynPF π2' ++ r2) hbody
      have res2 := ih2 π2' r1 r2 res1.2
      rw [res1.1, res2.1]; exact ⟨rfl, res2.2⟩
    all_goals cases ht.1
  | comp π1 π2 ih1 ih2 =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case comp π1' π2' =>
      have hbody := ht.2
      repeat rw [append_assoc_local] at hbody
      have res1 := ih1 π1' (encodePDLSynPF π2 ++ r1) (encodePDLSynPF π2' ++ r2) hbody
      have res2 := ih2 π2' r1 r2 res1.2
      rw [res1.1, res2.1]; exact ⟨rfl, res2.2⟩
    all_goals cases ht.1
  | star π ih =>
    intro b r1 r2 h
    cases b <;> dsimp [encodePDLSynPF] at h <;> (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case star π' =>
      have rπ := ih π' r1 r2 ht.2
      rw [rπ.1]; exact ⟨rfl, rπ.2⟩
    all_goals cases ht.1

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || memNat x ys

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && noDupNat xs

def validSend (numRegs : Nat) : SendCmd → Bool
  | .skip | .fwd => true
  | .left r | .right r => decide (r < numRegs)
  | .leftRight rL rR => decide (rL < numRegs) && decide (rR < numRegs)

def validRec (numRegs : Nat) : RecCmd → Bool
  | .skip => true
  | .left r => decide (1 ≤ r) && decide (r < numRegs)
  | .right r => decide (1 ≤ r) && decide (r < numRegs)
  | .leftRight rL rR =>
    decide (1 ≤ rL) && decide (rL < numRegs) &&
    decide (1 ≤ rR) && decide (rR < numRegs) &&
    decide (rL ≠ rR)

def validGuard (numRegs : Nat) : Guard → Bool
  | .lt a b | .eq a b => decide (a < numRegs) && decide (b < numRegs)

def validTransition (numStates numRegs : Nat) (t : Transition) : Bool :=
  decide (t.src < numStates) &&
  decide (t.dst < numStates) &&
  validSend numRegs t.send &&
  validRec numRegs t.recv &&
  t.guards.all (validGuard numRegs) &&
  t.updates.all (fun u => decide (1 ≤ u.dst) && decide (u.dst < numRegs) && decide (u.src < numRegs)) &&
  noDupNat (t.updates.map (fun u => u.dst))

def ValidDistAlg (D : DistAlg) : Bool :=
  decide (1 ≤ D.numStates) &&
  decide (1 ≤ D.numRegs) &&
  !(decide (D.transitions = [])) &&
  D.transitions.all (validTransition D.numStates D.numRegs)

/-- `true` validates local formulas; `false` validates path formulas. -/
def checkPDLKind : Bool → PDLSyn → Bool
  | true, .marked => true
  | true, .state _ => true
  | true, .neg φ => checkPDLKind true φ
  | true, .and φ ψ => checkPDLKind true φ && checkPDLKind true ψ
  | true, .box π φ => checkPDLKind false π && checkPDLKind true φ
  | true, .regCmp π1 _ _ π2 _ => checkPDLKind false π1 && checkPDLKind false π2
  | false, .test φ => checkPDLKind true φ
  | false, .eps | false, .left | false, .right | false, .up | false, .down => true
  | false, .alt π1 π2 => checkPDLKind false π1 && checkPDLKind false π2
  | false, .comp π1 π2 => checkPDLKind false π1 && checkPDLKind false π2
  | false, .star π => checkPDLKind false π
  | _, _ => false

def validDataPDLAux (numStates numRegs : Nat) : PDLSyn → Bool
  | .marked => true
  | .state s => decide (s < numStates)
  | .neg φ => validDataPDLAux numStates numRegs φ
  | .and φ ψ => validDataPDLAux numStates numRegs φ && validDataPDLAux numStates numRegs ψ
  | .box π φ => validDataPDLAux numStates numRegs π && validDataPDLAux numStates numRegs φ
  | .regCmp π1 r1 _ π2 r2 =>
    validDataPDLAux numStates numRegs π1 &&
    validDataPDLAux numStates numRegs π2 &&
    decide (r1 < numRegs) &&
    decide (r2 < numRegs)
  | .test φ => validDataPDLAux numStates numRegs φ
  | .eps | .left | .right | .up | .down => true
  | .alt π1 π2 => validDataPDLAux numStates numRegs π1 && validDataPDLAux numStates numRegs π2
  | .comp π1 π2 => validDataPDLAux numStates numRegs π1 && validDataPDLAux numStates numRegs π2
  | .star π => validDataPDLAux numStates numRegs π

def ValidDataPDL (D : DistAlg) (φ : PDLSyn) : Bool :=
  checkPDLKind true φ && validDataPDLAux D.numStates D.numRegs φ

/-- Synchronous ring semantics with transitive `fwd` message chains. -/
def stepRight (n : Nat) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

def stepLeft (n : Nat) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩

def findSenderFromLeftAux (n : Nat) (hn : 0 < n) (ts : Fin n → Transition)
    (regs : Fin n → Nat → Nat) (cur : Fin n) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    let prev := stepLeft n hn cur
    match (ts prev).send with
    | .fwd => findSenderFromLeftAux n hn ts regs prev fuel
    | .right r => some (regs prev r)
    | .leftRight _ r => some (regs prev r)
    | _ => none

def findSenderFromRightAux (n : Nat) (hn : 0 < n) (ts : Fin n → Transition)
    (regs : Fin n → Nat → Nat) (cur : Fin n) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    let nxt := stepRight n hn cur
    match (ts nxt).send with
    | .fwd => findSenderFromRightAux n hn ts regs nxt fuel
    | .left r => some (regs nxt r)
    | .leftRight r _ => some (regs nxt r)
    | _ => none

def afterRec (n : Nat) (hn : 0 < n) (ts : Fin n → Transition)
    (regs : Fin n → Nat → Nat) (i : Fin n) (r : Nat) : Nat :=
  match (ts i).recv with
  | .skip => regs i r
  | .left rl =>
    if r = rl then
      match findSenderFromLeftAux n hn ts regs i n with
      | some v => v
      | none => regs i r
    else regs i r
  | .right rr =>
    if r = rr then
      match findSenderFromRightAux n hn ts regs i n with
      | some v => v
      | none => regs i r
    else regs i r
  | .leftRight rl rr =>
    if r = rl then
      match findSenderFromLeftAux n hn ts regs i n with
      | some v => v
      | none => regs i r
    else if r = rr then
      match findSenderFromRightAux n hn ts regs i n with
      | some v => v
      | none => regs i r
    else regs i r

def lookupUpd : List Update → Nat → Option Nat
  | [], _ => none
  | u :: us, r => if u.dst = r then some u.src else lookupUpd us r

def afterUpd (upds : List Update) (hat : Nat → Nat) (r : Nat) : Nat :=
  match lookupUpd upds r with
  | some src => hat src
  | none => hat r

def guardHolds (hat : Nat → Nat) : Guard → Prop
  | .lt a b => hat a < hat b
  | .eq a b => hat a = hat b

structure RingRun (n k : Nat) : Type where
  trans : Fin k → Fin n → Transition
  states : Fin (k + 1) → Fin n → Nat
  regs : Fin (k + 1) → Fin n → Nat → Nat

def ValidRun (D : DistAlg) (n : Nat) (hn : 0 < n) (k : Nat)
    (pids : Fin n → Nat) (run : RingRun n k) : Prop :=
  (∀ i : Fin n,
    run.states ⟨0, Nat.zero_lt_succ k⟩ i = 0 ∧
    (∀ r : Nat, r < D.numRegs → run.regs ⟨0, Nat.zero_lt_succ k⟩ i r = pids i)) ∧
  (∀ j : Fin k, ∀ i : Fin n,
    let jCur : Fin (k + 1) := ⟨j.1, by omega⟩
    let jNext : Fin (k + 1) := ⟨j.1 + 1, by omega⟩
    let t := run.trans j i
    let hat := afterRec n hn (run.trans j) (run.regs jCur) i
    t ∈ D.transitions ∧
    t.src = run.states jCur i ∧
    run.states jNext i = t.dst ∧
    (∀ g : Guard, g ∈ t.guards → guardHolds hat g) ∧
    (∀ r : Nat, r < D.numRegs → run.regs jNext i r = afterUpd t.updates hat r))

inductive ReflTransRel {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (x : α) : ReflTransRel R x x
  | step {x y z : α} : R x y → ReflTransRel R y z → ReflTransRel R x z

def evalCmpOp : CmpOp → Nat → Nat → Prop
  | .eq, x, y => x = y
  | .ne, x, y => x ≠ y
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y

/-- Semantics of full `DataPDL` over the `(n × (k + 1))` configuration cylinder. -/
def evalPDLSyn (n : Nat) (hn : 0 < n) (k : Nat)
    (states : Fin (k + 1) → Fin n → Nat)
    (regs : Fin (k + 1) → Fin n → Nat → Nat)
    (m : Fin n) :
    PDLSyn → (Fin n × Fin (k + 1) → Prop) × (Fin n × Fin (k + 1) → Fin n × Fin (k + 1) → Prop)
  | .marked => (fun p => p.1 = m, fun _ _ => False)
  | .state s => (fun p => states p.2 p.1 = s, fun _ _ => False)
  | .neg φ => (fun p => ¬ (evalPDLSyn n hn k states regs m φ).1 p, fun _ _ => False)
  | .and φ ψ =>
    (fun p => (evalPDLSyn n hn k states regs m φ).1 p ∧ (evalPDLSyn n hn k states regs m ψ).1 p,
     fun _ _ => False)
  | .box π φ =>
    (fun p => ∀ q, (evalPDLSyn n hn k states regs m π).2 p q →
       (evalPDLSyn n hn k states regs m φ).1 q,
     fun _ _ => False)
  | .regCmp π1 r1 op π2 r2 =>
    (fun p => ∃ q1 q2,
       (evalPDLSyn n hn k states regs m π1).2 p q1 ∧
       (evalPDLSyn n hn k states regs m π2).2 p q2 ∧
       evalCmpOp op (regs q1.2 q1.1 r1) (regs q2.2 q2.1 r2),
     fun _ _ => False)
  | .test φ =>
    (fun _ => False, fun p q => p = q ∧ (evalPDLSyn n hn k states regs m φ).1 p)
  | .eps => (fun _ => False, fun p q => p = q)
  | .left => (fun _ => False, fun p q => p.2 = q.2 ∧ q.1 = stepLeft n hn p.1)
  | .right => (fun _ => False, fun p q => p.2 = q.2 ∧ q.1 = stepRight n hn p.1)
  | .up => (fun _ => False, fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 + 1)
  | .down => (fun _ => False, fun p q => p.1 = q.1 ∧ q.2.1 = p.2.1 + 1)
  | .alt π1 π2 =>
    (fun _ => False,
     fun p q => (evalPDLSyn n hn k states regs m π1).2 p q ∨
       (evalPDLSyn n hn k states regs m π2).2 p q)
  | .comp π1 π2 =>
    (fun _ => False,
     fun p q => ∃ mid, (evalPDLSyn n hn k states regs m π1).2 p mid ∧
       (evalPDLSyn n hn k states regs m π2).2 mid q)
  | .star π =>
    (fun _ => False, ReflTransRel (evalPDLSyn n hn k states regs m π).2)

/-- Round-bounded satisfaction `D ⊨_b ∀_rings ∀_runs ∀_m φ` over all rings of
    distinct natural-number pids (order-isomorphic to any infinite ordered domain)
    and all runs of `1 ≤ k ≤ b` rounds. -/
def RoundBoundedFullDataPDLSatisfies (D : DistAlg) (b : Nat) (φ : PDLSyn) : Prop :=
  ∀ (n : Nat) (hn : 0 < n) (pids : Fin n → Nat),
    (∀ i j : Fin n, pids i = pids j → i = j) →
    ∀ (k : Nat), 1 ≤ k → k ≤ b →
      ∀ run : RingRun n k,
        ValidRun D n hn k pids run →
        ∀ m : Fin n,
          (evalPDLSyn n hn k run.states run.regs m φ).1 (m, ⟨0, Nat.zero_lt_succ k⟩)

def encodeMCInstPF (D : DistAlg) (b : Nat) (φ : PDLSyn) : List Bool :=
  encodePairPF (encodePairPF encodeDistAlgPF encodeNatPF) encodePDLSynPF ((D, b), φ)

/--
Open Problem SE1061 (`arXiv:1504.06534v1`, Section 4 & Section 5 Conclusion):
Does there exist a deterministic Turing decider `tm` that, given a valid
distributed ring algorithm `D`, round bound `b ≥ 1`, and full `DataPDL` formula `φ`,
decides whether `φ` holds across all rings, all runs of at most `b` rounds, and all
marked processes?
-/
def SE1061_RoundBoundedFullDataPDLDecidable : Prop :=
  ∃ tm : DetOutTM, ∀ (D : DistAlg) (b : Nat) (φ : PDLSyn),
    ValidDistAlg D = true → 1 ≤ b → ValidDataPDL D φ = true →
    ∃ (fuel : Nat) (ans : Bool),
      runDetOut tm (encodeMCInstPF D b φ) fuel = some [ans] ∧
      (ans = true ↔ RoundBoundedFullDataPDLSatisfies D b φ)

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

private def exLoopAlg : DistAlg :=
  { numStates := 1
  , numRegs := 2
  , transitions := [
      { src := 0
      , dst := 0
      , send := .right 0
      , recv := .left 1
      , guards := []
      , updates := []
      }
    ]
  }

theorem se1061_sanity_valid_alg : ValidDistAlg exLoopAlg = true := by
  rfl

private def exProp : PDLSyn :=
  .box (.down) (.and (.state 0) (.regCmp .eps 0 .lt .eps 0))

theorem se1061_sanity_valid_formula : ValidDataPDL exLoopAlg exProp = true := by
  rfl

private def exTrivRun : RingRun 2 1 :=
  { trans := fun _ _ => { src := 0, dst := 0, send := .right 0, recv := .left 1, guards := [], updates := [] }
  , states := fun _ _ => 0
  , regs := fun j i r =>
      if j.1 = 0 then (if i.1 = 0 then 10 else 20)
      else if r = 0 then (if i.1 = 0 then 10 else 20)
      else (if i.1 = 0 then 20 else 10)
  }

theorem se1061_sanity_valid_run :
    ValidRun exLoopAlg 2 (by decide) 1 (fun i => if i.1 = 0 then 10 else 20) exTrivRun := by
  constructor
  · intro i
    refine ⟨rfl, ?_⟩
    intro r hr
    rcases i with ⟨iv, hi⟩
    have hi01 : iv = 0 ∨ iv = 1 := by omega
    have hr01 : r = 0 ∨ r = 1 := by dsimp [exLoopAlg] at hr; omega
    rcases hi01 with rfl | rfl <;> rcases hr01 with rfl | rfl <;> rfl
  · intro j i
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hj
    refine ⟨List.Mem.head _, rfl, rfl, ?_, ?_⟩
    · intro g hg; cases hg
    · intro r hr
      rcases i with ⟨iv, hi⟩
      have hi01 : iv = 0 ∨ iv = 1 := by omega
      have hr01 : r = 0 ∨ r = 1 := by dsimp [exLoopAlg] at hr; omega
      rcases hi01 with rfl | rfl <;> rcases hr01 with rfl | rfl <;>
        simp [exTrivRun, afterUpd, lookupUpd, afterRec, findSenderFromLeftAux, stepLeft]

theorem se1061_sanity_irrefl_regcmp :
    ¬ RoundBoundedFullDataPDLSatisfies exLoopAlg 1 exProp := by
  intro h
  have h0 := h 2 (by decide) (fun i => if i.1 = 0 then 10 else 20)
    (fun i j hij => by
      rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
      have hi01 : iv = 0 ∨ iv = 1 := by omega
      have hj01 : jv = 0 ∨ jv = 1 := by omega
      rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
      · rfl
      · simp at hij
      · simp at hij
      · rfl)
    1 (by decide) (by decide) exTrivRun se1061_sanity_valid_run ⟨0, by decide⟩
  have hstep : (evalPDLSyn 2 (by decide) 1 exTrivRun.states exTrivRun.regs ⟨0, by decide⟩ .down).2
      (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩) := ⟨rfl, rfl⟩
  have hres := h0 (⟨0, by decide⟩, ⟨1, by decide⟩) hstep
  rcases hres.2 with ⟨q1, q2, hq1, hq2, hlt⟩
  subst hq1; subst hq2
  exact Nat.lt_irrefl _ hlt

end DriveCurated.Batch256.SE1061
