/-
  Open Problem: SE1044 (Batch251)
  Title: Decidability of the Existential Visibly Pushdown Language Membership Problem in Free Groups
  Source: Laura Ciobanu and Daniel Turaev, "Visibly Pushdown Languages in Groups",
          DLT 2026 / arXiv:2604.22375v1, Section 4, Question 3.
-/

namespace DriveCurated.Batch251.SE1044

/-! ## Prefix-free binary encodings and verified injectivity -/

def PrefixInj {α : Type} (f : α → List Bool) : Prop :=
  ∀ x1 x2 s1 s2, f x1 ++ s1 = f x2 ++ s2 → x1 = x2 ∧ s1 = s2

theorem prefixInj_inj {α : Type} {f : α → List Bool} (hf : PrefixInj f)
    {x1 x2 : α} (h : f x1 = f x2) : x1 = x2 := by
  have h0 : f x1 ++ [] = f x2 ++ [] := by simpa using h
  exact (hf x1 x2 [] [] h0).1

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro x1 x2 s1 s2 h
  cases x1 <;> cases x2 <;> simp [encodeBoolPF] at h
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩

def encodeNatAux : Nat → Nat → List Bool
  | 0, _ => [false]
  | _, 0 => [false]
  | fuel + 1, n + 1 =>
    true :: decide ((n + 1) % 2 = 1) :: encodeNatAux fuel ((n + 1) / 2)

def encodeNatPF (n : Nat) : List Bool :=
  encodeNatAux (n + 1) n

private theorem mod2_cases (k : Nat) : k % 2 = 0 ∨ k % 2 = 1 := by
  omega

private theorem prefixInj_encodeNatAux :
    ∀ f1 f2 n1 n2 s1 s2,
      n1 < f1 → n2 < f2 →
      encodeNatAux f1 n1 ++ s1 = encodeNatAux f2 n2 ++ s2 →
      n1 = n2 ∧ s1 = s2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n1 _ _ _ hn1 _ _
    omega
  | succ f1 ih =>
    intro f2 n1 n2 s1 s2 hn1 hn2 h
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases n1 with
      | zero =>
        cases n2 with
        | zero =>
          simp [encodeNatAux] at h
          exact ⟨rfl, h⟩
        | succ n2 =>
          simp [encodeNatAux] at h
      | succ n1 =>
        cases n2 with
        | zero =>
          simp [encodeNatAux] at h
        | succ n2 =>
          dsimp [encodeNatAux] at h
          injection h with _ h1
          injection h1 with hb htail
          have hsub := ih f2 ((n1 + 1) / 2) ((n2 + 1) / 2) s1 s2 (by omega) (by omega) htail
          have hm1 : (n1 + 1) % 2 = 0 ∨ (n1 + 1) % 2 = 1 := mod2_cases (n1 + 1)
          have hm2 : (n2 + 1) % 2 = 0 ∨ (n2 + 1) % 2 = 1 := mod2_cases (n2 + 1)
          have hmod : (n1 + 1) % 2 = (n2 + 1) % 2 := by
            cases hm1 with
            | inl h01 =>
              cases hm2 with
              | inl h02 => omega
              | inr h12 => simp [h01, h12] at hb
            | inr h11 =>
              cases hm2 with
              | inl h02 => simp [h11, h02] at hb
              | inr h12 => omega
          exact ⟨by omega, hsub.2⟩

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro n1 n2 s1 s2 h
  exact prefixInj_encodeNatAux (n1 + 1) (n2 + 1) n1 n2 s1 s2 (Nat.lt_succ_self n1) (Nat.lt_succ_self n2) h

def encodePairPF {α β : Type} (f : α → List Bool) (g : β → List Bool) (p : α × β) : List Bool :=
  f p.1 ++ g p.2

theorem prefixInj_encodePairPF {α β : Type} {f : α → List Bool} {g : β → List Bool}
    (hf : PrefixInj f) (hg : PrefixInj g) : PrefixInj (encodePairPF f g) := by
  intro p1 p2 s1 s2 h
  cases p1 with
  | mk a1 b1 =>
    cases p2 with
    | mk a2 b2 =>
      dsimp [encodePairPF] at h
      rw [List.append_assoc, List.append_assoc] at h
      have h1 := hf a1 a2 (g b1 ++ s1) (g b2 ++ s2) h
      have h2 := hg b1 b2 s1 s2 h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

def encodeListPF {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (f x ++ encodeListPF f xs)

theorem prefixInj_encodeListPF {α : Type} {f : α → List Bool} (hf : PrefixInj f) :
    PrefixInj (encodeListPF f) := by
  intro xs1
  induction xs1 with
  | nil =>
    intro xs2 s1 s2 h
    cases xs2 with
    | nil =>
      simp [encodeListPF] at h
      exact ⟨rfl, h⟩
    | cons _ _ =>
      simp [encodeListPF] at h
  | cons x1 xs1 ih =>
    intro xs2 s1 s2 h
    cases xs2 with
    | nil =>
      simp [encodeListPF] at h
    | cons x2 xs2 =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      have hfst := hf x1 x2 (encodeListPF f xs1 ++ s1) (encodeListPF f xs2 ++ s2) h1
      have hrest := ih xs2 s1 s2 hfst.2
      exact ⟨by rw [hfst.1, hrest.1], hrest.2⟩

def encodeFinPF (m : Nat) (x : Fin m) : List Bool := encodeNatPF x.1

theorem prefixInj_encodeFinPF (m : Nat) : PrefixInj (encodeFinPF m) := by
  intro x1 x2 s1 s2 h
  have h1 := prefixInj_encodeNatPF x1.1 x2.1 s1 s2 h
  exact ⟨Fin.ext h1.1, h1.2⟩

/-! ## Total deterministic Turing machine model -/

abbrev Cell := Option Bool

inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq

structure Tape where
  leftRev : List Cell
  head    : Cell
  right   : List Cell

def Tape.init (inp : List Bool) : Tape :=
  match inp with
  | [] => { leftRev := [], head := none, right := [] }
  | b :: bs => { leftRev := [], head := some b, right := bs.map some }

def Tape.move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
    match t.leftRev with
    | [] => { leftRev := [], head := none, right := t.head :: t.right }
    | c :: cs => { leftRev := cs, head := c, right := t.head :: t.right }
  | .right =>
    match t.right with
    | [] => { leftRev := t.head :: t.leftRev, head := none, right := [] }
    | c :: cs => { leftRev := t.head :: t.leftRev, head := c, right := cs }

def Tape.writeMove (c : Cell) (d : Dir) (t : Tape) : Tape :=
  Tape.move d { leftRev := t.leftRev, head := c, right := t.right }

inductive DetAction (q : Nat) where
  | cont : Fin (q + 1) → Cell → Dir → DetAction q
  | halt : Bool → DetAction q

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDetAux {q : Nat} (M : DetTM q) : Nat → Fin (q + 1) → Tape → Option Bool
  | 0, _, _ => none
  | budget + 1, state, tape =>
    match M.step state tape.head with
    | .halt out => some out
    | .cont nextState writeCell dir =>
      runDetAux M budget nextState (Tape.writeMove writeCell dir tape)

def runDetSteps {q : Nat} (M : DetTM q) (inp : List Bool) (steps : Nat) : Option Bool :=
  runDetAux M steps 0 (Tape.init inp)

/-! ## Free groups, generating sets, and VPA membership -/

/-- A letter in the canonical basis X ∪ X^{-1} of the free group F_r (`false` = positive, `true` = inverse). -/
abbrev FreeLetter (r : Nat) := Fin r × Bool

def reduceCons {r : Nat} (x : FreeLetter r) (acc : List (FreeLetter r)) : List (FreeLetter r) :=
  match acc with
  | [] => [x]
  | y :: rest =>
    if x.1 == y.1 && x.2 != y.2 then rest
    else x :: y :: rest

/-- Canonical free reduction of a word in (X ∪ X^{-1})^*. -/
def freelyReduce {r : Nat} (w : List (FreeLetter r)) : List (FreeLetter r) :=
  w.foldr reduceCons []

/-- Homomorphic evaluation π : Σ^* → F_r defined by generator images `genImg : Fin sigSize → List (FreeLetter r)`. -/
def evalGen {r sigSize : Nat} (genImg : Fin sigSize → List (FreeLetter r)) :
    List (Fin sigSize) → List (FreeLetter r)
  | [] => []
  | a :: rest => genImg a ++ evalGen genImg rest

/-- `genImg` generates F_r as a monoid (every reduced element of F_r has a preimage in Σ^*). -/
def GeneratesFreeGroup {r sigSize : Nat} (genImg : Fin sigSize → List (FreeLetter r)) : Prop :=
  ∀ w : List (FreeLetter r), ∃ u : List (Fin sigSize),
    freelyReduce (evalGen genImg u) = freelyReduce w

/-- Visibly pushdown partition of an alphabet Σ = Σ_call ⊔ Σ_ret ⊔ Σ_int. -/
inductive VPAKind where
  | call
  | ret
  | internal
  deriving DecidableEq

/-- Concrete finite representation of a deterministic visibly pushdown automaton over `Fin sigSize`. -/
structure VPA (sigSize : Nat) where
  statesSucc : Nat
  stackSucc  : Nat
  callNext   : List Nat
  callPush   : List Nat
  retNext    : List Nat
  intNext    : List Nat
  accept     : List Bool
  deriving DecidableEq

def listGetD {α : Type} (xs : List α) (idx : Nat) (dft : α) : α :=
  match xs, idx with
  | [], _ => dft
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n dft

def vpaStep {sigSize : Nat} (A : VPA sigSize) (part : Fin sigSize → VPAKind)
    (state : Nat) (stack : List Nat) (a : Fin sigSize) : Nat × List Nat :=
  let numQ := A.statesSucc + 1
  let numG := A.stackSucc + 1
  let idx := state * sigSize + a.1
  match part a with
  | .call =>
    let q' := listGetD A.callNext idx 0 % numQ
    let g  := listGetD A.callPush idx 0 % numG
    (q', g :: stack)
  | .ret =>
    match stack with
    | [] =>
      let ridx := idx * (numG + 1) + numG
      let q' := listGetD A.retNext ridx 0 % numQ
      (q', [])
    | top :: rest =>
      let ridx := idx * (numG + 1) + (top % numG)
      let q' := listGetD A.retNext ridx 0 % numQ
      (q', rest)
  | .internal =>
    let q' := listGetD A.intNext idx 0 % numQ
    (q', stack)

def vpaRun {sigSize : Nat} (A : VPA sigSize) (part : Fin sigSize → VPAKind)
    (state : Nat) (stack : List Nat) : List (Fin sigSize) → Nat
  | [] => state
  | a :: rest =>
    let (q', st') := vpaStep A part state stack a
    vpaRun A part q' st' rest

def vpaAccepts {sigSize : Nat} (A : VPA sigSize) (part : Fin sigSize → VPAKind)
    (w : List (Fin sigSize)) : Bool :=
  let qf := vpaRun A part 0 [] w
  listGetD A.accept qf false

/-- Existential VPL membership in (F_r, Σ): π(w) ∈ π(L(A)). -/
def VPLExistsMember {r sigSize : Nat} (genImg : Fin sigSize → List (FreeLetter r))
    (part : Fin sigSize → VPAKind) (A : VPA sigSize) (w : List (Fin sigSize)) : Prop :=
  ∃ u : List (Fin sigSize),
    vpaAccepts A part u = true ∧
    freelyReduce (evalGen genImg u) = freelyReduce (evalGen genImg w)

/-! ## Prefix-free injective encoding of query instances (A, w) -/

def encodeVPA {sigSize : Nat} (A : VPA sigSize) : List Bool :=
  encodeNatPF A.statesSucc ++
  encodeNatPF A.stackSucc ++
  encodeListPF encodeNatPF A.callNext ++
  encodeListPF encodeNatPF A.callPush ++
  encodeListPF encodeNatPF A.retNext ++
  encodeListPF encodeNatPF A.intNext ++
  encodeListPF encodeBoolPF A.accept

theorem prefixInj_encodeVPA {sigSize : Nat} : PrefixInj (@encodeVPA sigSize) := by
  intro A1 A2 s1 s2 h
  dsimp [encodeVPA] at h
  simp only [List.append_assoc] at h
  let ⟨h1, r1⟩ := prefixInj_encodeNatPF A1.statesSucc A2.statesSucc _ _ h
  let ⟨h2, r2⟩ := prefixInj_encodeNatPF A1.stackSucc A2.stackSucc _ _ r1
  let ⟨h3, r3⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF A1.callNext A2.callNext _ _ r2
  let ⟨h4, r4⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF A1.callPush A2.callPush _ _ r3
  let ⟨h5, r5⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF A1.retNext A2.retNext _ _ r4
  let ⟨h6, r6⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF A1.intNext A2.intNext _ _ r5
  let ⟨h7, hs⟩ := prefixInj_encodeListPF prefixInj_encodeBoolPF A1.accept A2.accept s1 s2 r6
  cases A1; cases A2
  dsimp at h1 h2 h3 h4 h5 h6 h7
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  exact ⟨rfl, hs⟩

def encodeVPLQuery {sigSize : Nat} (A : VPA sigSize) (w : List (Fin sigSize)) : List Bool :=
  encodePairPF encodeVPA (encodeListPF (encodeFinPF sigSize)) (A, w)

theorem encodeVPLQuery_injective {sigSize : Nat} {A1 A2 : VPA sigSize}
    {w1 w2 : List (Fin sigSize)}
    (h : encodeVPLQuery A1 w1 = encodeVPLQuery A2 w2) : A1 = A2 ∧ w1 = w2 := by
  have hpi := prefixInj_encodePairPF (@prefixInj_encodeVPA sigSize)
    (prefixInj_encodeListPF (prefixInj_encodeFinPF sigSize))
  have hpair := prefixInj_inj hpi h
  injection hpair with hA hw
  exact ⟨hA, hw⟩

/-! ## Open Problem Statement -/

/--
Question 3 of Ciobanu and Turaev (DLT 2026 / arXiv:2604.22375v1):
For every free group F_r, every generating set Σ of F_r given by generator images,
and every partition of Σ into a visibly pushdown alphabet, is the VPL^∃ membership
problem for (F_r, Σ) decidable by a total deterministic Turing machine?
-/
def VPLExistsFreeGroupDecidable : Prop :=
  ∀ (r sigSize : Nat) (genImg : Fin sigSize → List (FreeLetter r))
    (part : Fin sigSize → VPAKind),
    GeneratesFreeGroup genImg →
    ∃ (q : Nat) (M : DetTM q),
      ∀ (A : VPA sigSize) (w : List (Fin sigSize)),
        ∃ steps b,
          runDetSteps M (encodeVPLQuery A w) steps = some b ∧
          (b = true ↔ VPLExistsMember genImg part A w)

/-! ## Non-vacuity and sanity theorems -/

private def stdGenF1 : Fin 2 → List (FreeLetter 1)
  | ⟨0, _⟩ => [(⟨0, by omega⟩, false)]
  | ⟨1, _⟩ => [(⟨0, by omega⟩, true)]

private def stdPartF1 : Fin 2 → VPAKind
  | ⟨0, _⟩ => .call
  | ⟨1, _⟩ => .ret

private def matchedVPA : VPA 2 where
  statesSucc := 1
  stackSucc  := 0
  callNext   := [0, 0, 1, 1]
  callPush   := [0, 0, 0, 0]
  retNext    := [0, 1, 0, 1, 0, 1, 1, 1]
  intNext    := []
  accept     := [true, false]

theorem sanity_free_reduce_cancel :
    freelyReduce ([(⟨0, by omega⟩, false), (⟨0, by omega⟩, true)] : List (FreeLetter 1)) = [] := by
  rfl

theorem sanity_matchedVPA_accepts_aaInv :
    vpaAccepts matchedVPA stdPartF1 [⟨0, by omega⟩, ⟨1, by omega⟩] = true := by
  rfl

theorem sanity_matchedVPA_rejects_unmatched_ret :
    vpaAccepts matchedVPA stdPartF1 [⟨1, by omega⟩] = false := by
  rfl

private def stdPreimage1 : List (FreeLetter 1) → List (Fin 2)
  | [] => []
  | (_, false) :: rest => ⟨0, by omega⟩ :: stdPreimage1 rest
  | (_, true)  :: rest => ⟨1, by omega⟩ :: stdPreimage1 rest

private theorem evalGen_stdGenF1 (w : List (FreeLetter 1)) :
    evalGen stdGenF1 (stdPreimage1 w) = w := by
  induction w with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | mk i b =>
      have hi : i.1 = 0 := by omega
      have hfin : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hfin]
      cases b <;> simp [stdPreimage1, evalGen, stdGenF1, ih]

theorem sanity_stdGenF1_generates : GeneratesFreeGroup stdGenF1 := by
  intro w
  exact ⟨stdPreimage1 w, by rw [evalGen_stdGenF1]⟩

end DriveCurated.Batch251.SE1044
