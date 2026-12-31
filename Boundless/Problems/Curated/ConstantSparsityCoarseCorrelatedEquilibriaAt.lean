/-!
Open Problem TC1269 (arXiv:2612.12219v1):
In two-player bimatrix games, can coarse correlated equilibria (CCE) of constant sparsity
(mixtures of `k` product distributions) be computed in polynomial time at inverse-polynomial accuracy?

Primary Source:
- Fan Chen, Constantinos Daskalakis, Gabriele Farina, Noah Golowich, and Charalampos Platanos,
  "On the Computation of Sparse Equilibria in Normal-Form Games", arXiv:2612.12219v1 [cs.GT], Dec 2026, Section 7 (Conclusion).
-/

namespace DriveCurated.Batch253.TC1269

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

/-- Deterministic single-tape Turing transducer with write-only binary output tape. -/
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

/-- Two-player normal-form game with rational payoffs `u1[i][j] / denom` and `u2[i][j] / denom` in `[0, 1]`. -/
structure TwoPlayerGame : Type where
  m : Nat
  n : Nat
  denom : Nat
  u1 : List (List Nat)
  u2 : List (List Nat)

def validPayoffMatrix (m n denom : Nat) (rows : List (List Nat)) : Bool :=
  (rows.length == m) &&
  rows.all (fun row => (row.length == n) && row.all (fun v => v <= denom))

def ValidGame (G : TwoPlayerGame) : Prop :=
  0 < G.m ∧ 0 < G.n ∧ 0 < G.denom ∧
  validPayoffMatrix G.m G.n G.denom G.u1 = true ∧
  validPayoffMatrix G.m G.n G.denom G.u2 = true

/-- Product-distribution mixture component `w_t * (p1^{(t)} ⊗ p2^{(t)})`. -/
structure ProdComponent : Type where
  wNum : Nat
  p1 : List Nat
  p2 : List Nat

structure SparseMixture : Type where
  wDenom : Nat
  components : List ProdComponent

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def validComponents (m n : Nat) : List ProdComponent → Bool
  | [] => true
  | c :: cs =>
    (c.p1.length == m) && (0 < listSum c.p1) &&
    (c.p2.length == n) && (0 < listSum c.p2) &&
    validComponents m n cs

def ValidSparseMix (G : TwoPlayerGame) (k : Nat) (mix : SparseMixture) : Prop :=
  mix.components.length ≤ k ∧
  0 < mix.wDenom ∧
  listSum (mix.components.map (fun c => c.wNum)) = mix.wDenom ∧
  validComponents G.m G.n mix.components = true

def compDenom (c : ProdComponent) : Nat := listSum c.p1 * listSum c.p2

def allCompDenom : List ProdComponent → Nat
  | [] => 1
  | c :: cs => compDenom c * allCompDenom cs

def listNthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listNthNat xs k

def listNthList : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => listNthList rs k

def colVec (u : List (List Nat)) (j : Nat) : List Nat :=
  u.map (fun r => listNthNat r j)

def evalMatRow : List Nat → List Nat → Nat
  | x :: xs, v :: vs => x * v + evalMatRow xs vs
  | _, _ => 0

def evalMat (p1 p2 : List Nat) (u : List (List Nat)) : Nat :=
  match p1, u with
  | x :: xs, r :: rs => x * evalMatRow p2 r + evalMat xs p2 rs
  | _, _ => 0

def eqPayoffScaledAux (u : List (List Nat)) (leftProd : Nat) : List ProdComponent → Nat
  | [] => 0
  | c :: cs =>
    let restProd := leftProd * allCompDenom cs
    c.wNum * restProd * evalMat c.p1 c.p2 u + eqPayoffScaledAux u (leftProd * compDenom c) cs

def devPayoff1ScaledAux (u : List (List Nat)) (i' : Nat) (leftProd : Nat) : List ProdComponent → Nat
  | [] => 0
  | c :: cs =>
    let restProd := leftProd * allCompDenom cs
    c.wNum * restProd * listSum c.p1 * evalMatRow c.p2 (listNthList u i')
      + devPayoff1ScaledAux u i' (leftProd * compDenom c) cs

def devPayoff2ScaledAux (u : List (List Nat)) (j' : Nat) (leftProd : Nat) : List ProdComponent → Nat
  | [] => 0
  | c :: cs =>
    let restProd := leftProd * allCompDenom cs
    c.wNum * restProd * listSum c.p2 * evalMatRow c.p1 (colVec u j')
      + devPayoff2ScaledAux u j' (leftProd * compDenom c) cs

/-- Exact `1 / invEps`-approximate CCE condition via cross-multiplied integer arithmetic. -/
def IsInvPolyCCE (G : TwoPlayerGame) (mix : SparseMixture) (invEps : Nat) : Prop :=
  let denomAll := G.denom * mix.wDenom * allCompDenom mix.components
  let eq1 := eqPayoffScaledAux G.u1 1 mix.components
  let eq2 := eqPayoffScaledAux G.u2 1 mix.components
  (∀ i', i' < G.m →
    invEps * devPayoff1ScaledAux G.u1 i' 1 mix.components ≤ invEps * eq1 + denomAll) ∧
  (∀ j', j' < G.n →
    invEps * devPayoff2ScaledAux G.u2 j' 1 mix.components ≤ invEps * eq2 + denomAll)

/-- Prefix-free binary encodings for two-player games and sparse mixtures. -/
def encodeTwoPlayerGamePF (G : TwoPlayerGame) : List Bool :=
  encodeNatPF G.m ++ encodeNatPF G.n ++ encodeNatPF G.denom ++
  encodeListPF (encodeListPF encodeNatPF) G.u1 ++
  encodeListPF (encodeListPF encodeNatPF) G.u2

theorem encodeTwoPlayerGamePF_injective :
    ∀ G1 G2, encodeTwoPlayerGamePF G1 = encodeTwoPlayerGamePF G2 → G1 = G2 := by
  intro G1 G2 h
  cases G1 with | mk m1 n1 d1 u11 u12 =>
  cases G2 with | mk m2 n2 d2 u21 u22 =>
  dsimp [encodeTwoPlayerGamePF] at h
  repeat rw [append_assoc_local] at h
  have rm := prefixInj_encodeNatPF m1 m2 _ _ h
  have rn := prefixInj_encodeNatPF n1 n2 _ _ rm.2
  have rd := prefixInj_encodeNatPF d1 d2 _ _ rn.2
  have ru1 := prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF) u11 u21 _ _ rd.2
  have ru2 := inj_of_prefixInj (prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF)) u12 u22 ru1.2
  have hm := rm.1; have hn := rn.1; have hd := rd.1; have hu1 := ru1.1
  subst hm; subst hn; subst hd; subst hu1; subst ru2
  rfl

def encodeProdComponentPF (c : ProdComponent) : List Bool :=
  encodeNatPF c.wNum ++ encodeListPF encodeNatPF c.p1 ++ encodeListPF encodeNatPF c.p2

theorem prefixInj_encodeProdComponentPF : PrefixInj encodeProdComponentPF := by
  intro c1 c2 r1 r2 h
  cases c1 with | mk w1 p11 p12 =>
  cases c2 with | mk w2 p21 p22 =>
  dsimp [encodeProdComponentPF] at h
  rw [append_assoc_local, append_assoc_local, append_assoc_local, append_assoc_local] at h
  have rw1 := prefixInj_encodeNatPF w1 w2 _ _ h
  have rp1 := prefixInj_encodeListPF prefixInj_encodeNatPF p11 p21 _ _ rw1.2
  have rp2 := prefixInj_encodeListPF prefixInj_encodeNatPF p12 p22 r1 r2 rp1.2
  have hw := rw1.1; have hp1 := rp1.1; have hp2 := rp2.1
  subst hw; subst hp1; subst hp2
  exact ⟨rfl, rp2.2⟩

def encodeSparseMixPF (mix : SparseMixture) : List Bool :=
  encodePairPF encodeNatPF (encodeListPF encodeProdComponentPF) (mix.wDenom, mix.components)

theorem encodeSparseMixPF_injective :
    ∀ m1 m2, encodeSparseMixPF m1 = encodeSparseMixPF m2 → m1 = m2 := by
  intro m1 m2 h
  cases m1; cases m2
  have hm := inj_of_prefixInj
    (prefixInj_encodePairPF prefixInj_encodeNatPF (prefixInj_encodeListPF prefixInj_encodeProdComponentPF))
    _ _ h
  injection hm with h1 h2
  subst h1; subst h2
  rfl

/--
Open Problem TC1269:
Can constant-sparsity approximate CCE (as mixtures of `k` product distributions)
be computed in polynomial time to inverse-polynomial accuracy `1 / N^p` in two-player games?
-/
def TwoPlayerConstSparsityInvPolyCCE : Prop :=
  ∀ p : Nat, 1 ≤ p → ∃ k : Nat, 1 ≤ k ∧ ∃ (tm : DetOutTM) (c d : Nat),
    ∀ G : TwoPlayerGame, ValidGame G →
      let inp := encodeTwoPlayerGamePF G
      ∃ out : List Bool,
        runDetOut tm inp (c * (inp.length ^ d + 1)) = some out ∧
        ∃ mix : SparseMixture,
          out = encodeSparseMixPF mix ∧
          ValidSparseMix G k mix ∧
          IsInvPolyCCE G mix (inp.length ^ p)

-- Non-vacuity sanity checks distinguishing product-distribution sparsity from pure-pair mixtures

def matchingPennies : TwoPlayerGame :=
  { m := 2, n := 2, denom := 1, u1 := [[1, 0], [0, 1]], u2 := [[0, 1], [1, 0]] }

def uniform1SparseMix : SparseMixture :=
  { wDenom := 1, components := [{ wNum := 1, p1 := [1, 1], p2 := [1, 1] }] }

theorem sanity_matchingPennies_1sparse_exact_CCE :
    ValidGame matchingPennies ∧
    ValidSparseMix matchingPennies 1 uniform1SparseMix ∧
    ∀ invEps : Nat, IsInvPolyCCE matchingPennies uniform1SparseMix invEps := by
  refine ⟨⟨by decide, by decide, by decide, rfl, rfl⟩, ⟨by decide, by decide, rfl, rfl⟩, ?_⟩
  intro invEps
  constructor
  · intro i' hi'
    dsimp [matchingPennies] at hi'
    cases i' with
    | zero =>
      dsimp [IsInvPolyCCE, matchingPennies, uniform1SparseMix, eqPayoffScaledAux, devPayoff1ScaledAux,
        evalMat, evalMatRow, listNthList, listNthNat, listSum, allCompDenom, compDenom]
      omega
    | succ i1 =>
      cases i1 with
      | zero =>
        dsimp [IsInvPolyCCE, matchingPennies, uniform1SparseMix, eqPayoffScaledAux, devPayoff1ScaledAux,
          evalMat, evalMatRow, listNthList, listNthNat, listSum, allCompDenom, compDenom]
        omega
      | succ _ => omega
  · intro j' hj'
    dsimp [matchingPennies] at hj'
    cases j' with
    | zero =>
      dsimp [IsInvPolyCCE, matchingPennies, uniform1SparseMix, eqPayoffScaledAux, devPayoff2ScaledAux,
        evalMat, evalMatRow, colVec, List.map, listNthList, listNthNat, listSum, allCompDenom, compDenom]
      omega
    | succ j1 =>
      cases j1 with
      | zero =>
        dsimp [IsInvPolyCCE, matchingPennies, uniform1SparseMix, eqPayoffScaledAux, devPayoff2ScaledAux,
          evalMat, evalMatRow, colVec, List.map, listNthList, listNthNat, listSum, allCompDenom, compDenom]
        omega
      | succ _ => omega

theorem sanity_matchingPennies_purePair_fails :
    let pure00 : SparseMixture :=
      { wDenom := 1, components := [{ wNum := 1, p1 := [1, 0], p2 := [1, 0] }] }
    ¬ IsInvPolyCCE matchingPennies pure00 3 := by
  intro pure00 h
  have hdev := h.2 1 (by decide)
  dsimp [IsInvPolyCCE, matchingPennies, pure00, eqPayoffScaledAux, devPayoff2ScaledAux,
    evalMat, evalMatRow, colVec, List.map, listNthList, listNthNat, listSum, allCompDenom, compDenom] at hdev
  omega

end DriveCurated.Batch253.TC1269
