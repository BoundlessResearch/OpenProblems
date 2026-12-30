/-!
# SE1028: Decidability of Zero Isolation for Polynomially Ambiguous Weighted Automata Over Q≥0

Open problem (Section 1) from:
Wojciech Czerwiński, Engel Lefaucheux, Filip Mazowiecki, David Purser, and Markus A. Whiteland,
"The boundedness and zero isolation problems for weighted automata over nonnegative rationals",
LICS 2022 / arXiv:2205.13516v1.

Is the zero isolation problem (`∃ c > 0, ∀ w ∈ Σ*, W(w) ≥ c`) decidable for polynomially
ambiguous weighted automata over the semiring `Q≥0(+, ·)`?
-/

namespace DriveCurated.Batch245.SE1028

/-- Head movement direction for a one-tape Turing machine. -/
inductive Dir where
  | left
  | right
  deriving DecidableEq, Repr

/-- Transition action of a one-tape Turing machine with `q + 1` states. -/
inductive Step (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Bool) (dir : Dir)
  deriving DecidableEq, Repr

/-- Deterministic one-tape Turing machine transition table. -/
abbrev Table (q : Nat) := Fin (q + 1) → Bool → Step q

/-- Bi-infinite Boolean Turing machine tape (`left` stored head-closest-first). -/
structure Tape where
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def initTape (x : List Bool) : Tape :=
  { left := [], right := x }

def headSym (t : Tape) : Bool :=
  match t.right with
  | [] => false
  | b :: _ => b

def move (t : Tape) (write : Bool) : Dir → Tape
  | .left =>
    let rest := match t.right with | [] => [] | _ :: tl => tl
    match t.left with
    | [] => { left := [], right := false :: write :: rest }
    | l :: ls => { left := ls, right := l :: write :: rest }
  | .right =>
    let rest := match t.right with | [] => [] | _ :: tl => tl
    { left := write :: t.left, right := rest }

/-- Bounded-fuel deterministic one-tape Turing machine execution. -/
def runDetOpt {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, state, tape =>
    match m state (headSym tape) with
    | .accept => some true
    | .reject => some false
    | .step next write dir => runDetOpt m fuel next (move tape write dir)

/-- Promise decidability: deterministic one-tape Turing machine halting with a definite verdict
    on every input satisfying `Promise`, accepting iff `L x`. -/
def TotalDecidableOn (Promise L : List Bool → Prop) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x : List Bool, Promise x →
    ∃ (steps : Nat) (b : Bool),
      runDetOpt m steps 0 (initTape x) = some b ∧ (b = true ↔ L x)

/-- Exact nonnegative rational number `num / (denPos + 1)` in `Q≥0`. -/
structure NNRat where
  num : Nat
  denPos : Nat
  deriving Repr, DecidableEq

def NNRat.zero : NNRat := { num := 0, denPos := 0 }
def NNRat.one : NNRat := { num := 1, denPos := 0 }
def NNRat.den (q : NNRat) : Nat := q.denPos + 1

def NNRat.add (a b : NNRat) : NNRat :=
  { num := a.num * b.den + b.num * a.den
    denPos := a.den * b.den - 1 }

def NNRat.mul (a b : NNRat) : NNRat :=
  { num := a.num * b.num
    denPos := a.den * b.den - 1 }

def NNRat.le (a b : NNRat) : Prop := a.num * b.den ≤ b.num * a.den
def NNRat.pos (a : NNRat) : Prop := 0 < a.num

def NNRat.sumList (xs : List NNRat) : NNRat :=
  xs.foldl NNRat.add NNRat.zero

/-- Weighted automaton over `Q≥0(+, ·)` with alphabet `Fin alphaSize` and `numStates` states. -/
structure WeightedAutomatonQ where
  alphaSize : Nat
  alphaPos : 0 < alphaSize
  numStates : Nat
  statesPos : 0 < numStates
  initVec : Fin numStates → NNRat
  finalVec : Fin numStates → NNRat
  transMat : Fin alphaSize → Fin numStates → Fin numStates → NNRat

/-- Row-vector multiplication step `v^T · M_a`. -/
def waStep (W : WeightedAutomatonQ) (v : Fin W.numStates → NNRat) (a : Fin W.alphaSize) :
    Fin W.numStates → NNRat :=
  fun q => NNRat.sumList ((List.finRange W.numStates).map (fun p => NNRat.mul (v p) (W.transMat a p q)))

def waRunVec (W : WeightedAutomatonQ) : List (Fin W.alphaSize) → (Fin W.numStates → NNRat)
  | [] => W.initVec
  | a :: rest => rest.foldl (waStep W) (waStep W W.initVec a)

/-- Semantics `W(w) = I^T · M_{w_1} · ... · M_{w_n} · F` in `Q≥0`. -/
def waEval (W : WeightedAutomatonQ) (w : List (Fin W.alphaSize)) : NNRat :=
  let v := waRunVec W w
  NNRat.sumList ((List.finRange W.numStates).map (fun q => NNRat.mul (v q) (W.finalVec q)))

/-- Number of accepting (nonzero-weight) runs of `W` on `w`. -/
def waSupportStep (W : WeightedAutomatonQ) (v : Fin W.numStates → Nat) (a : Fin W.alphaSize) :
    Fin W.numStates → Nat :=
  fun q => (List.finRange W.numStates).foldl
    (fun acc p => acc + v p * (if 0 < (W.transMat a p q).num then 1 else 0)) 0

def waAcceptingRunCount (W : WeightedAutomatonQ) (w : List (Fin W.alphaSize)) : Nat :=
  let initSupp : Fin W.numStates → Nat := fun q => if 0 < (W.initVec q).num then 1 else 0
  let v := w.foldl (waSupportStep W) initSupp
  (List.finRange W.numStates).foldl
    (fun acc q => acc + v q * (if 0 < (W.finalVec q).num then 1 else 0)) 0

/-- Polynomial ambiguity: `∃ C d, ∀ w, |Acc(W, w)| ≤ C · (|w| + 1)^d`. -/
def IsPolyAmbiguousWA (W : WeightedAutomatonQ) : Prop :=
  ∃ C d : Nat, ∀ w : List (Fin W.alphaSize), waAcceptingRunCount W w ≤ C * (w.length + 1) ^ d

/-- Zero isolation: `∃ c ∈ Q_{>0}, ∀ w ∈ Σ*, W(w) ≥ c`. -/
def IsZeroIsolated (W : WeightedAutomatonQ) : Prop :=
  ∃ c : NNRat, NNRat.pos c ∧ ∀ w : List (Fin W.alphaSize), NNRat.le c (waEval W w)

/-!
### Concrete Self-Delimiting Binary Encoding and Parser
-/

private def finEmpty {α : Type} (i : Fin 0) : α := nomatch i

private def finCons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def encodeNat (n : Nat) : List Bool :=
  List.replicate n true ++ [false]

def decodeNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decodeNat rest with
    | none => none
    | some (n, rem) => some (n + 1, rem)

theorem decodeNat_encodeNat (n : Nat) (sfx : List Bool) :
    decodeNat (encodeNat n ++ sfx) = some (n, sfx) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change decodeNat (true :: (encodeNat k ++ sfx)) = some (k + 1, sfx)
    dsimp [decodeNat]
    rw [ih]

def encNNRat (q : NNRat) : List Bool :=
  encodeNat q.num ++ encodeNat q.denPos

def decodeNNRat (bs : List Bool) : Option (NNRat × List Bool) :=
  match decodeNat bs with
  | none => none
  | some (num, bs1) =>
    match decodeNat bs1 with
    | none => none
    | some (denPos, bs2) => some ({ num := num, denPos := denPos }, bs2)

theorem decodeNNRat_encNNRat (q : NNRat) (sfx : List Bool) :
    decodeNNRat (encNNRat q ++ sfx) = some (q, sfx) := by
  unfold decodeNNRat encNNRat
  rw [List.append_assoc, decodeNat_encodeNat]
  dsimp
  rw [decodeNat_encodeNat]

def encVec {α : Type} (enc : α → List Bool) : (n : Nat) → (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f =>
    enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encVec enc n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def decodeVec {α : Type} (dec : List Bool → Option (α × List Bool)) :
    (n : Nat) → List Bool → Option ((Fin n → α) × List Bool)
  | 0, bs => some (finEmpty, bs)
  | n + 1, bs =>
    match dec bs with
    | none => none
    | some (a, bs1) =>
      match decodeVec dec n bs1 with
      | none => none
      | some (f, bs2) => some (finCons a f, bs2)

theorem decodeVec_encVec {α : Type} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool))
    (hround : ∀ x sfx, dec (enc x ++ sfx) = some (x, sfx)) :
    ∀ (n : Nat) (f : Fin n → α) (sfx : List Bool),
      decodeVec dec n (encVec enc n f ++ sfx) = some (f, sfx) := by
  intro n
  induction n with
  | zero =>
    intro f sfx
    change some (finEmpty, sfx) = some (f, sfx)
    exact congrArg (fun g => some (g, sfx)) (by funext i; exact nomatch i)
  | succ n ih =>
    intro f sfx
    dsimp [encVec, decodeVec]
    rw [List.append_assoc, hround]
    dsimp
    rw [ih]
    dsimp
    exact congrArg (fun g => some (g, sfx)) (by
      funext i
      rcases i with ⟨_ | k, hk⟩
      · rfl
      · rfl)

def encodeWA (W : WeightedAutomatonQ) : List Bool :=
  encodeNat W.alphaSize ++
    encodeNat W.numStates ++
    encVec encNNRat W.numStates W.initVec ++
    encVec encNNRat W.numStates W.finalVec ++
    encVec (encVec (encVec encNNRat W.numStates) W.numStates) W.alphaSize W.transMat

def decodeWA (bs : List Bool) : Option WeightedAutomatonQ :=
  match decodeNat bs with
  | none => none
  | some (aSz, bs1) =>
    if ha : 0 < aSz then
      match decodeNat bs1 with
      | none => none
      | some (nSt, bs2) =>
        if hn : 0 < nSt then
          match decodeVec decodeNNRat nSt bs2 with
          | none => none
          | some (initV, bs3) =>
            match decodeVec decodeNNRat nSt bs3 with
            | none => none
            | some (finalV, bs4) =>
              match decodeVec (decodeVec (decodeVec decodeNNRat nSt) nSt) aSz bs4 with
              | none => none
              | some (tMat, bs5) =>
                match bs5 with
                | [] =>
                  some
                    { alphaSize := aSz
                      alphaPos := ha
                      numStates := nSt
                      statesPos := hn
                      initVec := initV
                      finalVec := finalV
                      transMat := tMat }
                | _ :: _ => none
        else none
    else none

theorem decodeWA_encode (W : WeightedAutomatonQ) : decodeWA (encodeWA W) = some W := by
  unfold decodeWA encodeWA
  have hv := decodeVec_encVec encNNRat decodeNNRat decodeNNRat_encNNRat
  have hm1 := decodeVec_encVec (encVec encNNRat W.numStates)
    (decodeVec decodeNNRat W.numStates) (hv W.numStates)
  have hm2 := decodeVec_encVec (encVec (encVec encNNRat W.numStates) W.numStates)
    (decodeVec (decodeVec decodeNNRat W.numStates) W.numStates) (hm1 W.numStates)
  simp only [List.append_assoc]
  rw [decodeNat_encodeNat]; dsimp
  split
  · rename_i ha
    rw [decodeNat_encodeNat]; dsimp
    split
    · rename_i hn
      rw [hv]; dsimp
      rw [hv]; dsimp
      rw [← List.append_nil (encVec (encVec (encVec encNNRat W.numStates) W.numStates) W.alphaSize W.transMat)]
      rw [hm2 W.alphaSize W.transMat []]
    · rename_i hnot; exact False.elim (hnot W.statesPos)
  · rename_i hnot; exact False.elim (hnot W.alphaPos)

/-- **SE1028 Open Problem** (Czerwiński, Lefaucheux, Mazowiecki, Purser & Whiteland, LICS 2022):
    Is the zero isolation problem decidable for polynomially ambiguous weighted automata
    over `Q≥0(+, ·)`? -/
def SE1028_PolyAmbWAZeroIsolationDecidable : Prop :=
  TotalDecidableOn
    (fun w => ∃ W : WeightedAutomatonQ, decodeWA w = some W ∧ IsPolyAmbiguousWA W)
    (fun w => ∃ W : WeightedAutomatonQ, decodeWA w = some W ∧ IsZeroIsolated W)

private abbrev sanityWA : WeightedAutomatonQ :=
  { alphaSize := 1
    alphaPos := by omega
    numStates := 1
    statesPos := by omega
    initVec := fun _ => NNRat.one
    finalVec := fun _ => NNRat.one
    transMat := fun _ _ _ => NNRat.one }

/-- Non-vacuity sanity witness: a 1-state automaton assigning weight `1` to every word is
    polynomially ambiguous (1 run per word) and zero-isolated with `c = 1`. -/
theorem se1028_sanity_witness :
    ∃ W : WeightedAutomatonQ, IsPolyAmbiguousWA W ∧ IsZeroIsolated W := by
  have hfr : List.finRange 1 = [⟨0, by decide⟩] := by decide
  have hstep : ∀ a, waStep sanityWA (fun _ => NNRat.one) a = (fun _ => NNRat.one) := by
    intro a
    funext _
    dsimp only [waStep, sanityWA]
    rw [hfr]
    rfl
  have hfold : ∀ w : List (Fin 1),
      w.foldl (waStep sanityWA) (fun _ => NNRat.one) = (fun _ => NNRat.one) := by
    intro w
    induction w with
    | nil => rfl
    | cons a tl ih =>
      dsimp [List.foldl]
      rw [hstep a, ih]
  have hsstep : ∀ a, waSupportStep sanityWA (fun _ => 1) a = (fun _ => 1) := by
    intro a
    funext _
    dsimp only [waSupportStep, sanityWA]
    rw [hfr]
    simp [NNRat.one]
  have hsfold : ∀ w : List (Fin 1),
      w.foldl (waSupportStep sanityWA) (fun _ => 1) = (fun _ => 1) := by
    intro w
    induction w with
    | nil => rfl
    | cons a tl ih =>
      dsimp [List.foldl]
      rw [hsstep a, ih]
  refine ⟨sanityWA, ⟨1, 0, ?_⟩, ⟨NNRat.one, Nat.zero_lt_one, ?_⟩⟩
  · intro w
    have hinit : (fun q : Fin sanityWA.numStates => if 0 < (sanityWA.initVec q).num then 1 else 0) =
        (fun _ => 1) := by
      funext _
      simp [NNRat.one]
    change (List.finRange sanityWA.numStates).foldl
      (fun acc q => acc + (w.foldl (waSupportStep sanityWA)
        (fun q0 => if 0 < (sanityWA.initVec q0).num then 1 else 0)) q *
        (if 0 < (sanityWA.finalVec q).num then 1 else 0)) 0 ≤ 1 * (w.length + 1) ^ 0
    rw [hinit, hsfold w]
    dsimp only [sanityWA]
    rw [hfr]
    simp [NNRat.one, Nat.pow_zero]
  · intro w
    have hrun : waRunVec sanityWA w = (fun _ => NNRat.one) := by
      cases w with
      | nil => rfl
      | cons a tl =>
        dsimp [waRunVec]
        change tl.foldl (waStep sanityWA) (waStep sanityWA (fun _ => NNRat.one) a) =
          (fun _ => NNRat.one)
        rw [hstep a, hfold tl]
    dsimp only [waEval]
    rw [hrun]
    dsimp only [sanityWA]
    rw [hfr]
    simp [NNRat.sumList, NNRat.one, NNRat.zero, NNRat.add, NNRat.mul, NNRat.den, NNRat.le]

end DriveCurated.Batch245.SE1028
