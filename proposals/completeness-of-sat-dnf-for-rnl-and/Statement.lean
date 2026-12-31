/-!
Open Problem DB1056 (`arXiv:1906.09226v4`, PODS 2019 / JACM 2021, Section 4.1 & Conclusions):
Is `SAT-DNF` complete for the relation class `rNL` (and consequently `#DNF` complete for
`SpanL`) under polynomial-time parsimonious reductions (`|W_R(x)| = |W_{SAT-DNF}(f(x))|`)?

Primary Source:
- Marcelo Arenas, Luis Alberto Croquevielle, Rajesh Jayaram, and Cristian Riveros,
  "#NFA admits an FPRAS: Efficient Enumeration, Counting, and Uniform Generation for Logspace Classes",
  arXiv:1906.09226v4 [cs.CC], Jun 2021 (J. ACM 2021 / PODS 2019),
  Section 2 (`preliminaries.tex`), Section 4 (`cde.tex`), and Section 6 (`conclusions.tex`).
-/

namespace DriveCurated.Batch255.DB1056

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

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r1 r2 h
  dsimp [encodeBoolPF] at h
  injection h with ha hr
  subst ha
  exact ⟨rfl, hr⟩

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

/-- Deterministic single-tape Turing transducer defining `FP` functions. -/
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

def InFP (f : List Bool → List Bool) : Prop :=
  ∃ (tm : DetOutTM) (c d : Nat), ∀ x : List Bool,
    runDetOut tm x (c * (x.length + 2) ^ d) = some (f x)

/-- Nondeterministic log-space transducer (`NL`-transducer) with read-only input tape,
    `O(log |x|)`-bounded read/write work tape, and write-only binary output tape. -/
def clampMoveHead (bound h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => if h < bound then h + 1 else h

def readInputTape : List Bool → Nat → Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, k + 1 => readInputTape bs k

structure NLTransducer : Type where
  numStates : Nat
  start : Fin numStates
  isAccept : Fin numStates → Bool
  step : Fin numStates → Option Bool → Option Bool →
    List (Fin numStates × Option Bool × Move × Move × Option Bool)

inductive TransducerReach (M : NLTransducer) (x : List Bool) (spaceBound : Nat)
    (targetW : List Bool) :
    Fin M.numStates → Nat → Nat → List (Option Bool) → List Bool → Nat → Prop
  | done (q : Fin M.numStates) (ih wh : Nat) (wt : List (Option Bool))
      (out : List Bool) (fuel : Nat) :
      M.isAccept q = true → out = targetW →
      TransducerReach M x spaceBound targetW q ih wh wt out fuel
  | trans (q q' : Fin M.numStates) (ih wh : Nat) (wt : List (Option Bool))
      (out : List Bool) (fuel : Nat) (ww : Option Bool) (mi mw : Move) (ob : Option Bool) :
      (q', ww, mi, mw, ob) ∈ M.step q (readInputTape x ih) (readTape wt wh) →
      TransducerReach M x spaceBound targetW q'
        (clampMoveHead x.length ih mi)
        (clampMoveHead spaceBound wh mw)
        (writeTape wt wh ww)
        (match ob with | none => out | some b => out ++ [b])
        fuel →
      TransducerReach M x spaceBound targetW q ih wh wt out (fuel + 1)

/-- Class `rNL` (`arXiv:1906.09226v4`, Sec. 2 & 3): length-uniform `p`-relations computed
    by a polynomial-time, `O(log |x|)`-work-space write-only `NL`-transducer. -/
def InRNL (R : List Bool → List Bool → Prop) : Prop :=
  (∀ x w1 w2 : List Bool, R x w1 → R x w2 → w1.length = w2.length) ∧
  ∃ (M : NLTransducer) (cSpace cTime dTime : Nat),
    1 ≤ cSpace ∧ 1 ≤ cTime ∧ 1 ≤ dTime ∧
    ∀ x w : List Bool,
      R x w ↔
        TransducerReach M x (cSpace * (Nat.log2 (x.length + 2) + 1)) w
          M.start 0 0 [] [] (cTime * (x.length + 2) ^ dTime)

/-- Propositional DNF formulas and the relation `SAT-DNF`. -/
structure Lit : Type where
  var : Nat
  pol : Bool
  deriving DecidableEq

structure DNFFormula : Type where
  numVars : Nat
  terms : List (List Lit)
  deriving DecidableEq

def encodeLitPF (l : Lit) : List Bool :=
  encodePairPF encodeNatPF encodeBoolPF (l.var, l.pol)

theorem prefixInj_encodeLitPF : PrefixInj encodeLitPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeBoolPF
    (a.var, a.pol) (b.var, b.pol) r1 r2 h
  cases a; cases b
  dsimp at res
  have hv := congrArg Prod.fst res.1
  have hp := congrArg Prod.snd res.1
  dsimp at hv hp
  subst hv; subst hp
  exact ⟨rfl, res.2⟩

def encodeDNFPF (φ : DNFFormula) : List Bool :=
  encodePairPF encodeNatPF (encodeListPF (encodeListPF encodeLitPF)) (φ.numVars, φ.terms)

theorem prefixInj_encodeDNFPF : PrefixInj encodeDNFPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF prefixInj_encodeNatPF
    (prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeLitPF))
    (a.numVars, a.terms) (b.numVars, b.terms) r1 r2 h
  cases a; cases b
  dsimp at res
  have hn := congrArg Prod.fst res.1
  have ht := congrArg Prod.snd res.1
  dsimp at hn ht
  subst hn; subst ht
  exact ⟨rfl, res.2⟩

def ValidDNF (φ : DNFFormula) : Bool :=
  φ.terms.all (fun term => term.all (fun l => decide (l.var < φ.numVars)))

def getBit : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => getBit bs k

def evalDNF (φ : DNFFormula) (w : List Bool) : Bool :=
  φ.terms.any (fun term => term.all (fun l => decide (getBit w l.var = l.pol)))

def SatDNFRel (inp w : List Bool) : Prop :=
  ∃ φ : DNFFormula,
    ValidDNF φ = true ∧
    inp = encodeDNFPF φ ∧
    w.length = φ.numVars ∧
    evalDNF φ w = true

/-- Polynomial-time parsimonious reduction (`|W_R(x)| = |W_S(f(x))|` for all `x`):
    there exists `f ∈ FP` such that for every input `x`, there is a bijection between
    the witness set `{ w | R x w }` and `{ w | S (f x) w }`. -/
def ParsimoniousReduces (R S : List Bool → List Bool → Prop) : Prop :=
  ∃ f : List Bool → List Bool, InFP f ∧
    ∀ x : List Bool,
      ∃ (toFun : { w : List Bool // R x w } → { w : List Bool // S (f x) w })
        (invFun : { w : List Bool // S (f x) w } → { w : List Bool // R x w }),
        (∀ a, invFun (toFun a) = a) ∧ (∀ b, toFun (invFun b) = b)

/--
Open Problem DB1056 (`arXiv:1906.09226v4`, Section 4.1 & Section 6):
Is `SAT-DNF` complete for `rNL` (equivalently `#DNF` complete for `SpanL`) under
polynomial-time parsimonious reductions (`|W_R(x)| = |W_{SAT-DNF}(f(x))|`)?
-/
def DB1056_DNFCompleteForRNL : Prop :=
  ∀ R : List Bool → List Bool → Prop, InRNL R → ParsimoniousReduces R SatDNFRel

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

def sampleDNF : DNFFormula :=
  { numVars := 2, terms := [[⟨0, true⟩, ⟨1, true⟩], [⟨0, false⟩]] }

theorem db1056_sanity_valid_witness :
    ValidDNF sampleDNF = true ∧ SatDNFRel (encodeDNFPF sampleDNF) [false, true] := by
  exact ⟨rfl, sampleDNF, rfl, rfl, rfl, rfl⟩

theorem db1056_sanity_non_witness :
    ¬ SatDNFRel (encodeDNFPF sampleDNF) [true, false] := by
  intro ⟨φ, _, hEnc, _, hEval⟩
  have hApp : encodeDNFPF sampleDNF ++ [] = encodeDNFPF φ ++ [] := by rw [hEnc]
  have hEq := (prefixInj_encodeDNFPF sampleDNF φ [] [] hApp).1
  rw [← hEq] at hEval
  cases hEval

end DriveCurated.Batch255.DB1056
