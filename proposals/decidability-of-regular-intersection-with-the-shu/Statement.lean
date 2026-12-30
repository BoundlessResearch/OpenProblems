/-!
# TC1248 — Decidability of Emptiness for `R ∩ ⋃_w (w ⊔ w^r)` on Regular Languages

Primary source:
  Vesa Halava, Tero Harju, Dirk Nowotka, and Esa Sahla (2024),
  "Decision Problems on Copying and Shuffling",
  Fundamenta Informaticae 191(3-4) (2024), 269-288 / arXiv:2302.06248v1 [cs.FL], Section 3.
  URL: https://arxiv.org/abs/2302.06248

Verbatim open quote (`12335-test.tex` L581-584):
  "\begin{problem}
   Is it decidable for regular languages $R$ if $R$ contains an element of
   $w\shuffle w^r$ for some $w$?
   \end{problem}"

Immediately following sentence (`12335-test.tex` L599-600):
  "The problems with shuffles of words tend to be algorithmically difficult."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Eliminates Batch 247's unfaithful extra restriction `w ≠ []` (quantifying freely over all
    words `w` matching the exact wording of Problem 3 in `12335-test.tex`) and eliminates `Common.MachineModel`.
  - Uses a concrete complete DFA representation (`DFA`, `validDFA`, `AcceptsDFA`), the exact
    inductive interleaving relation `IsShuffle`, list reversal `List.reverse`, a prefix-free
    injective binary encoder `encodeDFA` (`encodeDFA_injective`), and a deterministic single-tape
    Turing machine decidability predicate `DecidesLanguage`.
  - Sanity proofs verify `encodeDFA_injective`, `isShuffle_length`, an empty-word positive witness
    (`tc1248_sanity_empty_word`), a nonempty non-palindrome shuffle witness `[0,1,0,1] ∈ [0,1] ⊔ [1,0]`
    (`tc1248_sanity_nonempty_nonpalindrome`), and an odd-length negative witness proving no word of
    odd length lies in `w ⊔ w^r` (`tc1248_sanity_odd_length_no`).
-/

namespace DriveCurated.Batch247.TC1248

/-! ### Standalone Deterministic Finite-State Turing Machine Model -/

abbrev Language := List Bool → Prop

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

def runDetSteps {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Option Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Option Bool :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt acc => some acc
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

def DecidesLanguage (L : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q), ∀ x : List Bool, ∃ steps : Nat,
    (L x → runDetSteps M x steps = some true) ∧
    (¬ L x → runDetSteps M x steps = some false)

/-! ### Prefix-Free Injective Binary Encodings -/

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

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
  dsimp only [encodeBoolPF] at h
  injection h with hab hr
  exact ⟨hab, hr⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs ys r₁ r₂ heq
  induction xs generalizing ys r₁ r₂ with
  | nil =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons _ _ =>
          dsimp only [encodeListPF] at heq
          cases heq
  | cons x xs ih =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          cases heq
      | cons y ys =>
          dsimp only [encodeListPF] at heq
          injection heq with _ htail
          change enc x ++ encodeListPF enc xs ++ r₁ = enc y ++ encodeListPF enc ys ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, hrest⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ hrest
          exact ⟨rfl, hr⟩

/-! ### Complete DFAs and Word Shuffle with Reversal -/

structure DFA where
  numStates : Nat
  alphabetSize : Nat
  init : Nat
  accept : List Bool
  trans : List (List Nat)
  deriving DecidableEq, Repr

def allList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allList p xs

def validDFA (A : DFA) : Bool :=
  decide (1 ≤ A.numStates) &&
  decide (1 ≤ A.alphabetSize) &&
  decide (A.init < A.numStates) &&
  decide (A.accept.length = A.numStates) &&
  decide (A.trans.length = A.numStates) &&
  allList (fun row =>
    decide (row.length = A.alphabetSize) &&
    allList (fun q' => decide (q' < A.numStates)) row) A.trans

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

def nthBool : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthBool xs k

def nthRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => nthRow rs k

def stepDFA (A : DFA) (q a : Nat) : Nat :=
  nthNat (nthRow A.trans q) a

def runDFA (A : DFA) (w : List Nat) : Nat :=
  w.foldl (stepDFA A) A.init

def inSigmaStar (alphabetSize : Nat) (w : List Nat) : Prop :=
  ∀ a ∈ w, a < alphabetSize

def AcceptsDFA (A : DFA) (w : List Nat) : Prop :=
  inSigmaStar A.alphabetSize w ∧ nthBool A.accept (runDFA A w) = true

inductive IsShuffle {α : Type} : List α → List α → List α → Prop where
  | nil : IsShuffle [] [] []
  | left (a : α) {u v z : List α} : IsShuffle u v z → IsShuffle (a :: u) v (a :: z)
  | right (b : α) {u v z : List α} : IsShuffle u v z → IsShuffle u (b :: v) (b :: z)

def DFAHasShuffleReverse (A : DFA) : Prop :=
  ∃ (w z : List Nat), IsShuffle w w.reverse z ∧ AcceptsDFA A z

/-! ### Prefix-Free Encoding & Decidability Question -/

def encodeDFA (A : DFA) : List Bool :=
  encodeNatPF A.numStates ++
  encodeNatPF A.alphabetSize ++
  encodeNatPF A.init ++
  encodeListPF encodeBoolPF A.accept ++
  encodeListPF (encodeListPF encodeNatPF) A.trans

theorem prefixInj_encodeDFA : PrefixInj encodeDFA := by
  intro a b r₁ r₂ heq
  rcases a with ⟨qa, aa, ia, fa, ta⟩
  rcases b with ⟨qb, ab, ib, fb, tb⟩
  dsimp only [encodeDFA] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF qa qb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF aa ab _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeNatPF ia ib _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeListPF prefixInj_encodeBoolPF fa fb _ _ h3
  obtain ⟨rfl, h5⟩ := prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF) ta tb r₁ r₂ h4
  exact ⟨rfl, h5⟩

theorem encodeDFA_injective : Function.Injective encodeDFA := by
  intro a b heq
  have ha : encodeDFA a ++ [] = encodeDFA b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeDFA a b [] [] ha).1

def ShuffleReverseNonemptyLang (x : List Bool) : Prop :=
  ∃ A : DFA, validDFA A = true ∧ encodeDFA A = x ∧ DFAHasShuffleReverse A

/--
**TC1248 (`arXiv:2302.06248v1`, Problem 3):**
Is it decidable for regular languages `R` whether `R` contains an element of `w ⊔ w^r` for some
word `w`?
-/
def RegularShuffleWithReverseDecidable : Prop :=
  DecidesLanguage ShuffleReverseNonemptyLang

/-! ### Non-Vacuity Sanity Witnesses -/

theorem isShuffle_length {α : Type} {u v z : List α} (h : IsShuffle u v z) :
    z.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | left _ _ ih =>
      rw [List.length_cons, List.length_cons, ih]
      omega
  | right _ _ ih =>
      rw [List.length_cons, List.length_cons, ih]
      omega

private def dfaAcceptEps : DFA :=
  { numStates := 2
    alphabetSize := 1
    init := 0
    accept := [true, false]
    trans := [[1], [1]] }

/-- Sanity witness 1 (YES, empty word): a 2-state DFA accepting `{ε}` contains `[] ∈ [] ⊔ []^r`. -/
theorem tc1248_sanity_empty_word :
    validDFA dfaAcceptEps = true ∧ DFAHasShuffleReverse dfaAcceptEps := by
  refine ⟨rfl, [], [], IsShuffle.nil, ?_, rfl⟩
  intro a ha
  cases ha

private def dfaAccept0101 : DFA :=
  { numStates := 6
    alphabetSize := 2
    init := 0
    accept := [false, false, false, false, true, false]
    trans :=
      [ [1, 5]
      , [5, 2]
      , [3, 5]
      , [5, 4]
      , [5, 5]
      , [5, 5] ] }

/-- Sanity witness 2 (YES, nonempty non-palindrome word): `[0, 1, 0, 1] ∈ [0, 1] ⊔ [1, 0]`. -/
theorem tc1248_sanity_nonempty_nonpalindrome :
    validDFA dfaAccept0101 = true ∧ DFAHasShuffleReverse dfaAccept0101 := by
  refine ⟨rfl, [0, 1], [0, 1, 0, 1],
    IsShuffle.left 0 (IsShuffle.right 1 (IsShuffle.right 0 (IsShuffle.left 1 IsShuffle.nil))),
    ?_, rfl⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide

private def dfaOddLen : DFA :=
  { numStates := 2
    alphabetSize := 1
    init := 0
    accept := [false, true]
    trans := [[1], [0]] }

private theorem foldl_odd (z : List Nat) (hz : inSigmaStar 1 z) (q : Nat) (hq : q < 2) :
    z.foldl (stepDFA dfaOddLen) q = (q + z.length) % 2 := by
  induction z generalizing q with
  | nil =>
      dsimp only [List.foldl]
      rw [List.length_nil]
      omega
  | cons a zs ih =>
      have ha1 : a < 1 := hz a (by simp)
      have ha0 : a = 0 := by omega
      have hzs : inSigmaStar 1 zs := by
        intro b hb
        exact hz b (by simp only [List.mem_cons]; exact Or.inr hb)
      have hstep : stepDFA dfaOddLen q a = (q + 1) % 2 := by
        rw [ha0]
        have hqcases : q = 0 ∨ q = 1 := by omega
        rcases hqcases with rfl | rfl <;> rfl
      dsimp only [List.foldl]
      rw [hstep, ih hzs ((q + 1) % 2) (by omega), List.length_cons]
      omega

/-- Sanity witness 3 (NO): a DFA accepting only odd-length unary words cannot intersect `w ⊔ w^r`. -/
theorem tc1248_sanity_odd_length_no :
    validDFA dfaOddLen = true ∧ ¬ DFAHasShuffleReverse dfaOddLen := by
  refine ⟨rfl, ?_⟩
  rintro ⟨w, z, hshuf, hsig, hacc⟩
  have hlen : z.length = w.length + w.reverse.length := isShuffle_length hshuf
  rw [List.length_reverse] at hlen
  have hrun : runDFA dfaOddLen z = (0 + z.length) % 2 := foldl_odd z hsig 0 (by omega)
  rw [hrun, hlen] at hacc
  have hmod0 : (0 + (w.length + w.length)) % 2 = 0 := by omega
  rw [hmod0] at hacc
  exact absurd hacc (by decide)

end DriveCurated.Batch247.TC1248
