/-!
Open Problem SE1064 (`arXiv:1804.11017v1`, Section 1 and Section 6 Problem 1):
Is there an algorithm that, given a regular language `L` (e.g. as a DFA), decides
whether `L` is closed under maximal site-directed insertion (`L ←_{max-sdi} L ⊆ L`),
and respectively whether `L` is closed under minimal site-directed insertion
(`L ←_{min-sdi} L ⊆ L`)?

Primary Source:
- Da-Jung Cho, Yo-Sub Han, Kai Salomaa, and Taylor J. Smith,
  "Site-Directed Insertion: Decision Problems, Maximality and Minimality",
  arXiv:1804.11017v1 [cs.FL], Apr 2018 (also Theor. Comput. Sci. 798:40-51, 2019),
  Section 2, Section 4, and Section 6 (Problem 1).
-/

namespace DriveCurated.Batch257.SE1064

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

/-- Deterministic single-tape Turing transducer. -/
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

/-- Deterministic finite automaton over alphabet `0, ..., alphaSize - 1`. -/
structure DFA : Type where
  numStates : Nat
  alphaSize : Nat
  start : Nat
  accept : List Bool
  trans : List (List Nat)
  deriving DecidableEq

def encodeDFARaw : DFA → (Nat × Nat) × (Nat × (List Bool × List (List Nat)))
  | d => ((d.numStates, d.alphaSize), (d.start, (d.accept, d.trans)))

def encodeDFAPF (d : DFA) : List Bool :=
  encodePairPF
    (encodePairPF encodeNatPF encodeNatPF)
    (encodePairPF encodeNatPF
      (encodePairPF (encodeListPF encodeBoolPF) (encodeListPF (encodeListPF encodeNatPF))))
    (encodeDFARaw d)

theorem prefixInj_encodeDFAPF : PrefixInj encodeDFAPF := by
  intro a b r1 r2 h
  have hp :=
    (prefixInj_encodePairPF
      (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
      (prefixInj_encodePairPF prefixInj_encodeNatPF
        (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeBoolPF)
          (prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF)))))
      (encodeDFARaw a) (encodeDFARaw b) r1 r2 h
  cases a; cases b
  dsimp [encodeDFARaw] at hp
  have h1 := congrArg (fun p => p.1.1) hp.1
  have h2 := congrArg (fun p => p.1.2) hp.1
  have h3 := congrArg (fun p => p.2.1) hp.1
  have h4 := congrArg (fun p => p.2.2.1) hp.1
  have h5 := congrArg (fun p => p.2.2.2) hp.1
  dsimp at h1 h2 h3 h4 h5
  subst h1; subst h2; subst h3; subst h4; subst h5
  exact ⟨rfl, hp.2⟩

def ValidDFA (d : DFA) : Bool :=
  decide (1 ≤ d.numStates) &&
  decide (1 ≤ d.alphaSize) &&
  decide (d.start < d.numStates) &&
  decide (d.accept.length = d.numStates) &&
  decide (d.trans.length = d.numStates) &&
  d.trans.all (fun row => decide (row.length = d.alphaSize) && row.all (fun q => decide (q < d.numStates)))

def getNatList : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNatList xs k

def getRowList : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => getRowList rs k

def getBoolList : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => getBoolList bs k

def stepDFA (d : DFA) (q a : Nat) : Nat :=
  getNatList (getRowList d.trans q) a

def runDFA (d : DFA) : Nat → List Nat → Nat
  | q, [] => q
  | q, a :: w => runDFA d (stepDFA d q a) w

def AcceptsDFA (d : DFA) (w : List Nat) : Bool :=
  w.all (fun a => decide (a < d.alphaSize)) &&
  getBoolList d.accept (runDFA d d.start w)

/-- Nonempty string `s` is unbordered iff it has no nonempty proper prefix that is also a suffix. -/
def IsUnbordered (s : List Nat) : Prop :=
  ∀ b pre suf : List Nat,
    b ≠ [] → b.length < s.length → s = b ++ suf → s = pre ++ b → False

/-- `w` arises from inserting `y = u ++ z ++ v` into `x = x1 ++ u ++ v ++ x2` at a locally maximal
    guide `(u, v)` (`arXiv:1804.11017v1`, Section 4): no nonempty extension `(u', v')` of `(u, v)`
    from the adjacent substrings `x1 = x1' ++ u'` and `x2 = v' ++ x2'` matches `y`. -/
def InMaxSDI (L : List Nat → Bool) (w : List Nat) : Prop :=
  ∃ x1 u z v x2 : List Nat,
    L (((x1 ++ u) ++ v) ++ x2) = true ∧
    L ((u ++ z) ++ v) = true ∧
    u ≠ [] ∧ v ≠ [] ∧
    w = (((x1 ++ u) ++ z) ++ v) ++ x2 ∧
    ¬ (∃ x1' u' v' x2' z' : List Nat,
        (u' ≠ [] ∨ v' ≠ []) ∧
        x1 = x1' ++ u' ∧
        x2 = v' ++ x2' ∧
        ((u' ++ u) ++ z') ++ (v ++ v') = (u ++ z) ++ v)

/-- `w` arises from minimal site-directed insertion (`arXiv:1804.11017v1`, Section 4):
    the insertion guide `(u, v)` consists of nonempty unbordered strings. -/
def InMinSDI (L : List Nat → Bool) (w : List Nat) : Prop :=
  ∃ x1 u z v x2 : List Nat,
    L (((x1 ++ u) ++ v) ++ x2) = true ∧
    L ((u ++ z) ++ v) = true ∧
    u ≠ [] ∧ v ≠ [] ∧
    IsUnbordered u ∧ IsUnbordered v ∧
    w = (((x1 ++ u) ++ z) ++ v) ++ x2

def IsMaxSDIClosed (L : List Nat → Bool) : Prop :=
  ∀ w : List Nat, InMaxSDI L w → L w = true

def IsMinSDIClosed (L : List Nat → Bool) : Prop :=
  ∀ w : List Nat, InMinSDI L w → L w = true

/--
Open Problem SE1064 (`arXiv:1804.11017v1`, Section 1 and Section 6 Problem 1):
Does there exist an algorithm (deterministic halting Turing machine) that for every
regular language `L` (given as a valid DFA) decides whether `L` is closed under
maximal site-directed insertion (`L ←_{max-sdi} L ⊆ L`), and respectively whether
`L` is closed under minimal site-directed insertion (`L ←_{min-sdi} L ⊆ L`)?
-/
def SE1064_RegularMaxMinSDIClosureDecidable : Prop :=
  (∃ tmMax : DetOutTM, ∀ d : DFA, ValidDFA d = true →
    ∃ (fuel : Nat) (b : Bool),
      runDetOut tmMax (encodeDFAPF d) fuel = some [b] ∧
      (b = true ↔ IsMaxSDIClosed (AcceptsDFA d))) ∧
  (∃ tmMin : DetOutTM, ∀ d : DFA, ValidDFA d = true →
    ∃ (fuel : Nat) (b : Bool),
      runDetOut tmMin (encodeDFAPF d) fuel = some [b] ∧
      (b = true ↔ IsMinSDIClosed (AcceptsDFA d)))

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

/-- Example 1 language (`arXiv:1804.11017v1`): `L = {ababab, acbab}` over `{a=0, b=1, c=2}`. -/
private def ex1Lang (w : List Nat) : Bool :=
  decide (w = [0, 1, 0, 1, 0, 1] ∨ w = [0, 2, 1, 0, 1])

private theorem length_append_local {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], _ => by dsimp; omega
  | _ :: xs, ys => by dsimp; rw [length_append_local xs ys]; omega

private def hasTwo : List Nat → Prop
  | [] => False
  | 2 :: _ => True
  | _ :: xs => hasTwo xs

private theorem hasTwo_append_right (xs ys : List Nat) :
    hasTwo ys → hasTwo (xs ++ ys) := by
  induction xs with
  | nil => exact id
  | cons x xs ih =>
    intro h
    cases x with
    | zero => exact ih h
    | succ k =>
      cases k with
      | zero => exact ih h
      | succ m =>
        cases m with
        | zero => exact trivial
        | succ _ => exact ih h

/-- Locally maximal position `x1 = abab`, `u = a`, `v = b`, `x2 = ""` (`|u|+|v| = 2 < 4`)
    produces `ababacbab ∈ L ←_{max-sdi} L` (`arXiv:1804.11017v1`, Example 1). -/
theorem se1064_sanity_ex1_local_max_sdi :
    InMaxSDI ex1Lang [0, 1, 0, 1, 0, 2, 1, 0, 1] := by
  refine ⟨[0, 1, 0, 1], [0], [2, 1, 0], [1], [], rfl, rfl, ?_, ?_, rfl, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · rintro ⟨x1', u', v', _, z', huv, hx1, hx2, heq⟩
    have hv_empty : v' = [] := by
      cases v' with
      | nil => rfl
      | cons _ _ => cases hx2
    subst hv_empty
    rcases huv with hu | hf
    · cases u' with
      | nil => exact hu rfl
      | cons hd tl =>
        cases tl with
        | nil =>
          dsimp at heq
          injection heq with _ h1
          injection h1 with h02 _
          cases h02
        | cons t ts =>
          dsimp at heq
          injection heq with _ h1
          injection h1 with ht2 _
          subst ht2
          have htwo : hasTwo (x1' ++ hd :: 2 :: ts) :=
            hasTwo_append_right x1' (hd :: 2 :: ts)
              (by
                cases hd with
                | zero => exact trivial
                | succ k =>
                  cases k with
                  | zero => exact trivial
                  | succ m =>
                    cases m with
                    | zero => exact trivial
                    | succ _ => exact trivial)
          rw [← hx1] at htwo
          cases htwo
    · exact hf rfl

theorem se1064_sanity_bordered_rejected : ¬ IsUnbordered [0, 1, 0, 1] := by
  intro h
  exact h [0, 1] [0, 1] [0, 1] (by intro e; cases e) (by decide) rfl rfl

theorem se1064_sanity_unbordered_012 : IsUnbordered [0, 1, 2] := by
  intro b pre suf hb hlt h1 h2
  cases b with
  | nil => exact hb rfl
  | cons x xs =>
    cases xs with
    | nil =>
      dsimp at h1 h2
      injection h1 with hx _
      cases pre with
      | nil =>
        have hl := congrArg List.length h2
        dsimp at hl
        omega
      | cons _ ps1 =>
        cases ps1 with
        | nil =>
          have hl := congrArg List.length h2
          dsimp at hl
          omega
        | cons _ ps2 =>
          cases ps2 with
          | nil =>
            injection h2 with _ h2'
            injection h2' with _ h2''
            injection h2'' with h2x _
            rw [← hx] at h2x
            cases h2x
          | cons _ _ =>
            have hl := congrArg List.length h2
            rw [length_append_local] at hl
            dsimp at hl
            omega
    | cons _ ys =>
      cases ys with
      | nil =>
        dsimp at h1 h2
        injection h1 with hx _
        cases pre with
        | nil =>
          have hl := congrArg List.length h2
          dsimp at hl
          omega
        | cons _ ps1 =>
          cases ps1 with
          | nil =>
            injection h2 with _ h2'
            injection h2' with h10 _
            rw [← hx] at h10
            cases h10
          | cons _ _ =>
            have hl := congrArg List.length h2
            rw [length_append_local] at hl
            dsimp at hl
            omega
      | cons _ _ =>
        dsimp at hlt
        omega

private def sampleDFA : DFA :=
  ⟨2, 2, 0, [false, true], [[1, 1], [1, 1]]⟩

theorem se1064_sanity_dfa_accepts :
    ValidDFA sampleDFA = true ∧ AcceptsDFA sampleDFA [0] = true ∧ AcceptsDFA sampleDFA [] = false :=
  ⟨rfl, rfl, rfl⟩

end DriveCurated.Batch257.SE1064
