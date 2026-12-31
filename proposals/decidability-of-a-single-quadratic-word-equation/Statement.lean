/-!
Open Problem SE1059 (`arXiv:2612.13897v1`, Section 4 Conclusion):
Is satisfiability decidable for a single quadratic word equation together with
a conjunction of length equalities?

Primary Source:
- Sankalp Gambhir,
  "Satisfiability of Word Equations with Length Constraints Is Undecidable",
  arXiv:2612.13897v1 [cs.FL], Dec 2026, Section 2 (Preliminaries) and Section 4 (Conclusion).
-/

namespace DriveCurated.Batch256.SE1059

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

/-- Symbols in word equations and length terms: constants (`Σ`) or variables (`𝒳`). -/
inductive WordAtom : Type
  | const (c : Nat)
  | var (v : Nat)
  deriving DecidableEq

/-- A single word equation `lhs = rhs` together with a conjunction of word-term
    length equalities `|L| = |R|` (`arXiv:2612.13897v1`, Section 2). -/
structure QuadWordEqInst : Type where
  alphaSize : Nat
  numVars : Nat
  lhs : List WordAtom
  rhs : List WordAtom
  lengthEqs : List (List WordAtom × List WordAtom)
  deriving DecidableEq

def encodeWordAtomPF : WordAtom → List Bool
  | .const c => false :: encodeNatPF c
  | .var v => true :: encodeNatPF v

theorem prefixInj_encodeWordAtomPF : PrefixInj encodeWordAtomPF := by
  intro a b r1 r2 h
  cases a with
  | const ca =>
    cases b with
    | const cb =>
      dsimp [encodeWordAtomPF] at h
      injection h with _ h1
      have res := prefixInj_encodeNatPF ca cb r1 r2 h1
      rw [res.1]
      exact ⟨rfl, res.2⟩
    | var _ =>
      dsimp [encodeWordAtomPF] at h
      cases h
  | var va =>
    cases b with
    | const _ =>
      dsimp [encodeWordAtomPF] at h
      cases h
    | var vb =>
      dsimp [encodeWordAtomPF] at h
      injection h with _ h1
      have res := prefixInj_encodeNatPF va vb r1 r2 h1
      rw [res.1]
      exact ⟨rfl, res.2⟩

def encodeWordPF : List WordAtom → List Bool :=
  encodeListPF encodeWordAtomPF

def encodeLengthEqsPF : List (List WordAtom × List WordAtom) → List Bool :=
  encodeListPF (encodePairPF encodeWordPF encodeWordPF)

def encodeInstPF (inst : QuadWordEqInst) : List Bool :=
  encodePairPF
    (encodePairPF encodeNatPF encodeNatPF)
    (encodePairPF (encodePairPF encodeWordPF encodeWordPF) encodeLengthEqsPF)
    ((inst.alphaSize, inst.numVars), ((inst.lhs, inst.rhs), inst.lengthEqs))

theorem prefixInj_encodeInstPF : PrefixInj encodeInstPF := by
  intro a b r1 r2 h
  have h1 := prefixInj_encodePairPF
    (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
    (prefixInj_encodePairPF
      (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeWordAtomPF)
        (prefixInj_encodeListPF prefixInj_encodeWordAtomPF))
      (prefixInj_encodeListPF
        (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeWordAtomPF)
          (prefixInj_encodeListPF prefixInj_encodeWordAtomPF))))
    ((a.alphaSize, a.numVars), ((a.lhs, a.rhs), a.lengthEqs))
    ((b.alphaSize, b.numVars), ((b.lhs, b.rhs), b.lengthEqs))
    r1 r2 h
  cases a; cases b
  dsimp at h1
  have ha := congrArg (fun p => p.1.1) h1.1
  have hn := congrArg (fun p => p.1.2) h1.1
  have hl := congrArg (fun p => p.2.1.1) h1.1
  have hr := congrArg (fun p => p.2.1.2) h1.1
  have hq := congrArg (fun p => p.2.2) h1.1
  dsimp at ha hn hl hr hq
  subst ha; subst hn; subst hl; subst hr; subst hq
  exact ⟨rfl, h1.2⟩

def validAtom (alphaSize numVars : Nat) : WordAtom → Bool
  | .const c => decide (c < alphaSize)
  | .var v => decide (v < numVars)

def validWord (alphaSize numVars : Nat) (w : List WordAtom) : Bool :=
  w.all (validAtom alphaSize numVars)

def WellFormedInst (inst : QuadWordEqInst) : Bool :=
  decide (1 ≤ inst.alphaSize) &&
  validWord inst.alphaSize inst.numVars inst.lhs &&
  validWord inst.alphaSize inst.numVars inst.rhs &&
  inst.lengthEqs.all (fun eq =>
    validWord inst.alphaSize inst.numVars eq.1 &&
    validWord inst.alphaSize inst.numVars eq.2)

def countVar (v : Nat) : List WordAtom → Nat
  | [] => 0
  | .const _ :: xs => countVar v xs
  | .var u :: xs => (if u = v then 1 else 0) + countVar v xs

/-- Every variable occurs at most twice in the single word equation `lhs = rhs`. -/
def IsQuadraticInst (inst : QuadWordEqInst) : Prop :=
  ∀ v : Nat, countVar v inst.lhs + countVar v inst.rhs ≤ 2

def evalWord (σ : Nat → List Nat) : List WordAtom → List Nat
  | [] => []
  | .const c :: xs => c :: evalWord σ xs
  | .var v :: xs => σ v ++ evalWord σ xs

/-- Satisfiability of a single word equation with a conjunction of word-term
    length equalities `|L| = |R|` over `Σ^*`. -/
def Satisfiable (inst : QuadWordEqInst) : Prop :=
  ∃ σ : Nat → List Nat,
    (∀ v : Nat, v < inst.numVars → (σ v).all (fun c => decide (c < inst.alphaSize)) = true) ∧
    evalWord σ inst.lhs = evalWord σ inst.rhs ∧
    (∀ eq : List WordAtom × List WordAtom, eq ∈ inst.lengthEqs →
      (evalWord σ eq.1).length = (evalWord σ eq.2).length)

/--
Open Problem SE1059 (`arXiv:2612.13897v1`, Section 4 Conclusion):
Does there exist a deterministic Turing machine `tm` that halts on every valid
quadratic word equation `lhs = rhs` paired with a conjunction of length equalities
`|L_i| = |R_i|` and decides whether the system is satisfiable over `Σ^*`?
-/
def SE1059_QuadraticWordEqLengthEqDecidable : Prop :=
  ∃ tm : DetOutTM, ∀ inst : QuadWordEqInst,
    WellFormedInst inst = true → IsQuadraticInst inst →
    ∃ (fuel : Nat) (b : Bool),
      runDetOut tm (encodeInstPF inst) fuel = some [b] ∧
      (b = true ↔ Satisfiable inst)

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

private def exSatInst : QuadWordEqInst :=
  { alphaSize := 2
  , numVars := 2
  , lhs := [.var 0, .const 0]
  , rhs := [.const 0, .var 1]
  , lengthEqs := [([.var 0], [.var 1]), ([.var 0, .const 1], [.const 1, .var 1])]
  }

theorem se1059_sanity_wellformed : WellFormedInst exSatInst = true := by
  rfl

theorem se1059_sanity_quadratic : IsQuadraticInst exSatInst := by
  intro v
  rcases v with _ | _ | v <;> simp [exSatInst, countVar] <;> omega

theorem se1059_sanity_satisfiable : Satisfiable exSatInst := by
  refine ⟨fun _ => [0], ?_, rfl, ?_⟩
  · intro v _; rfl
  · intro eq heq
    simp [exSatInst] at heq
    rcases heq with rfl | rfl <;> rfl

private def exUnsatLenInst : QuadWordEqInst :=
  { alphaSize := 2
  , numVars := 1
  , lhs := [.var 0]
  , rhs := [.var 0]
  , lengthEqs := [([.var 0, .const 0], [.var 0])]
  }

theorem se1059_sanity_unsat_length : ¬ Satisfiable exUnsatLenInst := by
  intro h
  rcases h with ⟨σ, _, _, hlen⟩
  have heq := hlen ([.var 0, .const 0], [.var 0]) (by simp [exUnsatLenInst])
  simp [evalWord] at heq

end DriveCurated.Batch256.SE1059
