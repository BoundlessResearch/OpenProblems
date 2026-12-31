/-!
# TC1348 — Parameterized Complexity of Exact Segment Covering (`Disc-Exact-SC`)

Primary source:
  Dan Bergren, Eduard Eiben, Robert Ganian, and Iyad Kanj,
  "On Covering Segments with Unit Intervals",
  37th International Symposium on Theoretical Aspects of Computer Science (STACS 2020),
  LIPIcs Vol. 154, Article 13, pp. 13:1–13:17, Sections 1 & 6 (pp. 13:4, 13:16).
  URL: https://drops.dagstuhl.de/storage/00lipics/lipics-vol154-stacs2020/LIPIcs.STACS.2020.13/LIPIcs.STACS.2020.13.pdf
  Journal version: SIAM J. Discrete Math. 36(2):1201–1231 (2022), Section 6 Question 1.

Verbatim open quote (`LIPIcs.STACS.2020.13`, Section 1, p. 13:4; cf. Section 6 Question 1, p. 13:16):
  "The parameterized complexity of Cont-Exact-SC and Disc-Exact-SC remains open."

Immediately following text (Section 2 heading, p. 13:4):
  "2 Preliminaries
   We assume familiarity with the basic notation and terminology used in graph theory and
   parameterized complexity."

Status confirmation (2020–2026):
  - Bergren, Eiben, Ganian, and Kanj proved `Disc-SC` and `Cont-SC` are `W[1]`-complete
    parameterized by the solution size `k` (Theorem 1(iii)), and proved all four variants are
    `NP`-hard yet `FPT` when all segments have uniform length, while leaving Question 1 on the
    parameterized complexity (`FPT` vs `W[1]`-hard) of `Disc-Exact-SC` and `Cont-Exact-SC` open
    in both STACS 2020 and SIDMA 2022.

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch `Domain6_TheoryCS.lean`: replaces `MachineModel` and unary `encodeNatList` (which
    blew up rational scale denominator `unitLen` exponentially) with standalone `DetTM` /
    `DetOutTM`, `ComputesNat f` (requiring computable FPT parameter dependence `f`), and
    prefix-free binary `encodeDiscExactSC` (proved `PrefixInj` and injective).
  - Represents rational-line segments and candidate unit-interval left endpoints cleared by a
    common positive integer denominator (`unitLen > 0`, unit interval `[x, x + unitLen]`),
    requiring each segment `[left, right]` to have precisely one covered endpoint.
  - Sanity proofs verify `encodeDiscExactSC_injective`, a YES instance (`unitLen = 2`,
    segment `[1, 4]`, candidates `[0, 3]`, `k = 1`), and a NO instance (`unitLen = 1`,
    segment `[0, 1]`, candidate `[0]`, `k = 1`).
-/

namespace DriveCurated.Batch272.TC1348

/-! ### Prefix-Free Binary Encodings -/

theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _ys, _zs => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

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

/-! ### Standalone Deterministic Turing Machine Model and `ComputesNat` -/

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

structure DetTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Sum Bool (Fin numStates × Option Bool × Move)

def runDetTMLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool)) (head : Nat) :
    Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | .inl ans => some ans
    | .inr (q', w, m) => runDetTMLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDetTM (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetTMLoop tm tm.start (inp.map some) 0 fuel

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

def ComputesNat (f : Nat → Nat) : Prop :=
  ∃ tm : DetOutTM, ∀ w : Nat, ∃ k : Nat,
    runDetOut tm (encodeNatPF w) k = some (encodeNatPF (f w))

/-! ### Discrete Exact Segment Covering (`Disc-Exact-SC`) -/

@[reducible]
def InList {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

/-- A closed segment `[left, right]` on the scaled integer line (representing rational endpoints
    cleared of a common positive integer denominator `unitLen`). -/
structure LineSegment : Type where
  left  : Nat
  right : Nat
  le_lr : left ≤ right

@[reducible]
def intervalContains (unitLen x pt : Nat) : Bool :=
  decide (x ≤ pt ∧ pt ≤ x + unitLen)

@[reducible]
def anyCovers (unitLen pt : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => intervalContains unitLen x pt || anyCovers unitLen pt xs

/-- Exact coverage: precisely ONE endpoint of `seg` is contained in at least one chosen unit
    interval `[x, x + unitLen]`, while the other endpoint is uncovered (`LIPIcs.STACS.2020.13`,
    Sec. 2.1). -/
@[reducible]
def ExactlyCoversSeg (unitLen : Nat) (chosen : List Nat) (seg : LineSegment) : Bool :=
  anyCovers unitLen seg.left chosen != anyCovers unitLen seg.right chosen

/-- An instance of `Disc-Exact-SC`: unit-interval length `unitLen > 0`, segments `segs`,
    candidate unit-interval left endpoints `candidates`, and parameter `k`. -/
structure DiscExactSCInstance : Type where
  unitLen    : Nat
  unitPos    : 0 < unitLen
  segs       : List LineSegment
  candidates : List Nat
  k          : Nat

/-- Positive `Disc-Exact-SC` instance: `∃ chosen ⊆ candidates`, `|chosen| ≤ k`, exactly covering
    every segment in `segs`. -/
def IsYesDiscExactSC (inst : DiscExactSCInstance) : Prop :=
  ∃ chosen : List Nat,
    chosen.length ≤ inst.k ∧
    (∀ x, InList x chosen → InList x inst.candidates) ∧
    (∀ seg, InList seg inst.segs → ExactlyCoversSeg inst.unitLen chosen seg = true)

def encodeLineSegment (s : LineSegment) : List Bool :=
  encodeNatPF s.left ++ encodeNatPF s.right

theorem prefixInj_encodeLineSegment : PrefixInj encodeLineSegment := by
  intro a b r1 r2 h
  cases a with | mk la ra hla =>
  cases b with | mk lb rb hlb =>
  dsimp [encodeLineSegment] at h
  rw [append_assoc_local, append_assoc_local] at h
  have rL := prefixInj_encodeNatPF la lb _ _ h
  have rR := prefixInj_encodeNatPF ra rb r1 r2 rL.2
  have hL := rL.1
  have hR := rR.1
  subst hL
  subst hR
  exact ⟨rfl, rR.2⟩

def encodeDiscExactSC (inst : DiscExactSCInstance) : List Bool :=
  encodeNatPF inst.unitLen ++
  (encodeNatPF inst.k ++
   (encodeListPF encodeLineSegment inst.segs ++
    encodeListPF encodeNatPF inst.candidates))

theorem prefixInj_encodeDiscExactSC : PrefixInj encodeDiscExactSC := by
  intro a b r1 r2 h
  cases a with | mk ua upa sa ca ka =>
  cases b with | mk ub upb sb cb kb =>
  dsimp [encodeDiscExactSC] at h
  simp only [append_assoc_local] at h
  have ru := prefixInj_encodeNatPF ua ub _ _ h
  have rk := prefixInj_encodeNatPF ka kb _ _ ru.2
  have rs := prefixInj_encodeListPF prefixInj_encodeLineSegment sa sb _ _ rk.2
  have rc := prefixInj_encodeListPF prefixInj_encodeNatPF ca cb r1 r2 rs.2
  have hu := ru.1
  have hk := rk.1
  have hs := rs.1
  have hca := rc.1
  subst hu
  subst hk
  subst hs
  subst hca
  exact ⟨rfl, rc.2⟩

theorem encodeDiscExactSC_injective :
    ∀ a b : DiscExactSCInstance, encodeDiscExactSC a = encodeDiscExactSC b → a = b :=
  inj_of_prefixInj prefixInj_encodeDiscExactSC

/--
**TC1348 (`LIPIcs.STACS.2020.13`, Section 1, p. 13:4 & Section 6 Question 1, p. 13:16):**
Is `Disc-Exact-SC` fixed-parameter tractable (`FPT`, time `f(k) * |x|^{O(1)}` with computable `f`)
parameterized by the number `k` of chosen covering unit intervals?
-/
def TC1348_DiscExactSC_FPT : Prop :=
  ∃ f : Nat → Nat, ComputesNat f ∧ ∃ (tm : DetTM) (c d : Nat),
    ∀ inst : DiscExactSCInstance,
      let inp := encodeDiscExactSC inst
      ∃ ans : Bool,
        runDetTM tm inp (f inst.k * (inp.length ^ d + 1) + c) = some ans ∧
        (ans = true ↔ IsYesDiscExactSC inst)

/-! ### Non-Vacuity Sanity Witnesses -/

@[reducible]
private def seg01 : LineSegment := { left := 0, right := 1, le_lr := by decide }

@[reducible]
private def seg14 : LineSegment := { left := 1, right := 4, le_lr := by decide }

@[reducible]
private def exYesInst : DiscExactSCInstance where
  unitLen := 2
  unitPos := by decide
  segs := [seg14]
  candidates := [0, 3]
  k := 1

@[reducible]
private def exNoInst : DiscExactSCInstance where
  unitLen := 1
  unitPos := by decide
  segs := [seg01]
  candidates := [0]
  k := 1

private theorem no_exact_cover_of_only_zero :
    ∀ chosen : List Nat,
      (∀ x, InList x chosen → x = 0) →
      ExactlyCoversSeg 1 chosen seg01 = false
  | [], _ => rfl
  | x :: xs, hx => by
      have hx0 : x = 0 := hx x (Or.inl rfl)
      subst hx0
      dsimp only [ExactlyCoversSeg, anyCovers, intervalContains, seg01]
      have h0 : decide (0 ≤ 0 ∧ 0 ≤ 0 + 1) = true := by decide
      have h1 : decide (0 ≤ 1 ∧ 1 ≤ 0 + 1) = true := by decide
      rw [h0, h1]
      rfl

/-- Sanity witness: `[0, 2]` exactly covers `[1, 4]` (covering `1` and missing `4`), whereas no
    sublist of `[0]` can exactly cover `[0, 1]` with unit length `1` (covering both `0` and `1`). -/
theorem tc1348_sanity_witness :
    IsYesDiscExactSC exYesInst ∧ ¬ IsYesDiscExactSC exNoInst := by
  refine ⟨?_, ?_⟩
  · refine ⟨[0], by decide, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | hbad
      · exact Or.inl rfl
      · exact False.elim hbad
    · intro seg hseg
      rcases hseg with rfl | hbad
      · decide
      · exact False.elim hbad
  · intro ⟨chosen, _, hsub, hcov⟩
    have h0 : ∀ x, InList x chosen → x = 0 := by
      intro x hx
      rcases hsub x hx with rfl | hbad
      · rfl
      · exact False.elim hbad
    have hfalse := no_exact_cover_of_only_zero chosen h0
    have htrue := hcov seg01 (Or.inl rfl)
    rw [hfalse] at htrue
    exact Bool.noConfusion htrue

end DriveCurated.Batch272.TC1348
