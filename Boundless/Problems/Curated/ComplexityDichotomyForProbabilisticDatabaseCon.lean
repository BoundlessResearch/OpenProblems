/-!
# DB1106 — Complexity Dichotomy for Independent-Cell Probabilistic Database Consistency

Primary source:
  Amir Gilad, Aviram Imber, and Benny Kimelfeld,
  "The Consistency of Probabilistic Databases with Independent Cells",
  26th International Conference on Database Theory (ICDT 2023),
  LIPIcs Vol. 255, Article 22, pp. 22:1–22:19, Section 7 ("Conclusions", p. 22:17).
  URL: https://drops.dagstuhl.de/storage/00lipics/lipics-vol255-icdt2023/LIPIcs.ICDT.2023.22/LIPIcs.ICDT.2023.22.pdf
  Full version: https://arxiv.org/abs/2212.12104

Verbatim open quote (Section 7, p. 22:17):
  "Within the model, we have not yet completed the classification for the whole class of FD
   sets, where the problem remains open."

Immediately following sentence:
  "Recall that a full classification is known for the most probable database for
   tuple-independent databases [21]."

Status confirmation (2023–2026):
  - Gilad, Imber, and Kimelfeld establish P vs. NP-complete / FP^#P-complete dichotomies for
    single FDs, matching constraints, and arbitrary sets of unary FDs (Theorem 19), while
    explicitly leaving the complexity classification for general (multi-attribute / arbitrary)
    FD sets over Cell-Independent Relations (CIRs) open.

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch `Domain5_DatabasesDMIR.lean`: replaces `MachineModel` (`encodeNatList`, `P`, `NP`,
    `KarpReduces`) with standalone `DetTM` / `DetOutTM`, `InP`, `InNP`, `KarpReduces`, and a
    canonical prefix-free binary encoding `encodeIndepCellTable` (proved injective in
    `encodeIndepCellTable_injective`), and adds `supportNodup` so each cell support represents a
    canonical finite set of domain values.
  - Formalizes Possible Consistency (`Pr_U(F) > 0`, Definition 6(1)), which depends solely on
    the finite nonempty cell supports and is unconditionally in `NP` (`DB1106` Sec. 4.2, p. 22:9).
  - Sanity proofs verify `encodeIndepCellTable_injective`, a consistent 2-row YES table, and an
    inconsistent 2-row NO table under the same schema `{0 -> 1}` with uncertain column `1`.
-/

namespace DriveCurated.Batch272.DB1106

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

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r1 r2 h
  dsimp [encodeBoolPF] at h
  injection h with ha hr
  exact ⟨ha, hr⟩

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

def finListFrom {n : Nat} {α : Type} (f : Fin n → α) : (k : Nat) → k ≤ n → List α
  | 0, _ => []
  | k + 1, hk => f ⟨k, hk⟩ :: finListFrom f k (Nat.le_of_lt hk)

theorem finListFrom_inj {n : Nat} {α : Type} (f1 f2 : Fin n → α) :
    ∀ (k : Nat) (hk1 : k ≤ n) (hk2 : k ≤ n),
      finListFrom f1 k hk1 = finListFrom f2 k hk2 →
      ∀ (j : Nat) (hj : j < k),
        f1 ⟨j, Nat.lt_of_lt_of_le hj hk1⟩ = f2 ⟨j, Nat.lt_of_lt_of_le hj hk2⟩
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk1, hk2, heq, j, hj => by
    dsimp [finListFrom] at heq
    injection heq with hhd htl
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt => exact finListFrom_inj f1 f2 k (Nat.le_of_lt hk1) (Nat.le_of_lt hk2) htl j hlt
    | inr heqj =>
      subst heqj
      exact hhd

/-! ### Standalone Deterministic Turing Machine Model and Complexity Classes -/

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

def InP (L : List Bool → Prop) : Prop :=
  ∃ (tm : DetTM) (c d : Nat), ∀ x : List Bool,
    ∃ b : Bool, runDetTM tm x (c * (x.length ^ d + 1)) = some b ∧ (b = true ↔ L x)

def InNP (L : List Bool → Prop) : Prop :=
  ∃ (tm : DetTM) (c d e f : Nat), ∀ x : List Bool,
    L x ↔ ∃ w : List Bool, w.length ≤ c * (x.length ^ d + 1) ∧
      runDetTM tm (encodePairPF (encodeListPF encodeBoolPF) (encodeListPF encodeBoolPF) (x, w))
        (e * (x.length ^ f + 1)) = some true

def KarpReduces (L1 L2 : List Bool → Prop) : Prop :=
  ∃ (tm : DetOutTM) (c d : Nat), ∀ x : List Bool,
    ∃ y : List Bool, runDetOut tm x (c * (x.length ^ d + 1)) = some y ∧ (L1 x ↔ L2 y)

/-! ### Cell-Independent Probabilistic Databases and Functional Dependencies -/

@[reducible]
def InList {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

@[reducible]
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memNat x ys

@[reducible]
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => (!memNat x xs) && nodupNat xs

/-- A functional dependency `lhs → rhs` over a relation schema of arity `arity`. -/
structure FuncDep (arity : Nat) : Type where
  lhs : List (Fin arity)
  rhs : List (Fin arity)

/-- A relational schema with `arity` attributes, an uncertainty mask (`true` = uncertain cell
    attribute `?A`, `false` = certain attribute `A`), and a finite set of FDs. -/
structure ProbFDSchema : Type where
  arity     : Nat
  uncertain : Fin arity → Bool
  fds       : List (FuncDep arity)

/-- An independent-cells probabilistic relation (CIR) over schema `sch` (`LIPIcs.ICDT.2023.22`,
    Sec. 3–4), represented by its duplicate-free nonempty cell supports (`support r c`). -/
structure IndepCellTable (sch : ProbFDSchema) : Type where
  numRows          : Nat
  support          : Fin numRows → Fin sch.arity → List Nat
  supportNonEmpty  : ∀ r c, 0 < (support r c).length
  certainSingleton : ∀ r c, sch.uncertain c = false → (support r c).length = 1
  supportNodup     : ∀ r c, nodupNat (support r c) = true

/-- A possible world (sample) selects one value from each cell's support. -/
def ValidWorld {sch : ProbFDSchema} (T : IndepCellTable sch)
    (W : Fin T.numRows → Fin sch.arity → Nat) : Prop :=
  ∀ r c, InList (W r c) (T.support r c)

/-- Satisfaction of all FDs in `sch.fds` by a sampled relation `W`. -/
def SatisfiesFDs {sch : ProbFDSchema} {numRows : Nat}
    (W : Fin numRows → Fin sch.arity → Nat) : Prop :=
  ∀ fd, InList fd sch.fds → ∀ r1 r2 : Fin numRows,
    (∀ a, InList a fd.lhs → W r1 a = W r2 a) →
    (∀ b, InList b fd.rhs → W r1 b = W r2 b)

/-- Possible consistency (`Pr_U(F) > 0`, `LIPIcs.ICDT.2023.22`, Definition 6(1)): existence of
    a valid sampled relation satisfying all FDs in `sch.fds`. -/
def HasConsistentWorld {sch : ProbFDSchema} (T : IndepCellTable sch) : Prop :=
  ∃ W : Fin T.numRows → Fin sch.arity → Nat, ValidWorld T W ∧ SatisfiesFDs W

def tableSupports {sch : ProbFDSchema} (T : IndepCellTable sch) : List (List (List Nat)) :=
  finListFrom (fun r =>
    finListFrom (fun c => T.support r c) sch.arity (Nat.le_refl sch.arity))
    T.numRows (Nat.le_refl T.numRows)

def encodeIndepCellTable {sch : ProbFDSchema} (T : IndepCellTable sch) : List Bool :=
  encodeNatPF T.numRows ++
  encodeListPF (encodeListPF (encodeListPF encodeNatPF)) (tableSupports T)

theorem indepCellTable_eq_of_supports {sch : ProbFDSchema} :
    ∀ {na nb : Nat}
      (sa : Fin na → Fin sch.arity → List Nat)
      (sb : Fin nb → Fin sch.arity → List Nat)
      (nea : ∀ r c, 0 < (sa r c).length)
      (neb : ∀ r c, 0 < (sb r c).length)
      (csa : ∀ r c, sch.uncertain c = false → (sa r c).length = 1)
      (csb : ∀ r c, sch.uncertain c = false → (sb r c).length = 1)
      (nda : ∀ r c, nodupNat (sa r c) = true)
      (ndb : ∀ r c, nodupNat (sb r c) = true),
      na = nb →
      tableSupports ⟨na, sa, nea, csa, nda⟩ = tableSupports ⟨nb, sb, neb, csb, ndb⟩ →
      IndepCellTable.mk na sa nea csa nda = IndepCellTable.mk nb sb neb csb ndb
  | n, _, sa, sb, nea, neb, csa, csb, nda, ndb, rfl, htab => by
    have hs : sa = sb := by
      funext r; funext c
      have hRow := finListFrom_inj
        (fun r' => finListFrom (fun c' => sa r' c') sch.arity (Nat.le_refl sch.arity))
        (fun r' => finListFrom (fun c' => sb r' c') sch.arity (Nat.le_refl sch.arity))
        n (Nat.le_refl n) (Nat.le_refl n) htab r.val r.isLt
      exact finListFrom_inj (fun c' => sa r c') (fun c' => sb r c')
        sch.arity (Nat.le_refl sch.arity) (Nat.le_refl sch.arity) hRow c.val c.isLt
    subst hs
    rfl

theorem prefixInj_encodeIndepCellTable {sch : ProbFDSchema} :
    PrefixInj (encodeIndepCellTable (sch := sch)) := by
  intro T1 T2 r1 r2 h
  cases T1 with | mk na sa nea csa nda =>
  cases T2 with | mk nb sb neb csb ndb =>
  dsimp [encodeIndepCellTable] at h
  rw [append_assoc_local, append_assoc_local] at h
  have rn := prefixInj_encodeNatPF na nb _ _ h
  have rtab := prefixInj_encodeListPF
    (prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF))
    _ _ r1 r2 rn.2
  exact ⟨indepCellTable_eq_of_supports sa sb nea neb csa csb nda ndb rn.1 rtab.1, rtab.2⟩

theorem encodeIndepCellTable_injective {sch : ProbFDSchema} :
    ∀ T1 T2 : IndepCellTable sch,
      encodeIndepCellTable T1 = encodeIndepCellTable T2 → T1 = T2 :=
  inj_of_prefixInj prefixInj_encodeIndepCellTable

/-- Data-complexity decision language for Possible Consistency under fixed `(sch, sch.fds)`. -/
def ConsistencyLang (sch : ProbFDSchema) : List Bool → Prop :=
  fun enc => ∃ T : IndepCellTable sch, encodeIndepCellTable T = enc ∧ HasConsistentWorld T

/--
**DB1106 (`LIPIcs.ICDT.2023.22`, Section 7, p. 22:17):**
Does Possible Consistency in the independent-cells probabilistic database model exhibit a
complete `P` vs. `NP`-hard (i.e., `P` vs. `NP`-complete) dichotomy across every relational
schema and arbitrary set of functional dependencies?
-/
def DB1106_IndependentCellsConsistencyDichotomy : Prop :=
  ∀ sch : ProbFDSchema,
    InP (ConsistencyLang sch) ∨
    (∀ L : List Bool → Prop, InNP L → KarpReduces L (ConsistencyLang sch))

/-! ### Non-Vacuity Sanity Witnesses -/

@[reducible] private def c0 : Fin 2 := ⟨0, by decide⟩
@[reducible] private def c1 : Fin 2 := ⟨1, by decide⟩

private theorem fin2_cases (u : Fin 2) : u = c0 ∨ u = c1 := by
  rcases u with ⟨uv, hu⟩
  have h : uv = 0 ∨ uv = 1 := by omega
  rcases h with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

@[reducible]
private def exampleSch : ProbFDSchema where
  arity := 2
  uncertain c := if c.val == 1 then true else false
  fds := [{ lhs := [c0], rhs := [c1] }]

@[reducible]
private def exampleYesTable : IndepCellTable exampleSch where
  numRows := 2
  support r c :=
    if c.val == 0 then [7]
    else if r.val == 0 then [1, 2] else [2, 3]
  supportNonEmpty r c := by
    rcases fin2_cases c with rfl | rfl
    · exact Nat.zero_lt_succ 0
    · rcases fin2_cases r with rfl | rfl <;> exact Nat.zero_lt_succ 1
  certainSingleton r c hc := by
    rcases fin2_cases c with rfl | rfl
    · rfl
    · exact Bool.noConfusion hc
  supportNodup r c := by
    rcases fin2_cases c with rfl | rfl
    · rfl
    · rcases fin2_cases r with rfl | rfl <;> rfl

@[reducible]
private def exampleNoTable : IndepCellTable exampleSch where
  numRows := 2
  support r c :=
    if c.val == 0 then [7]
    else if r.val == 0 then [1] else [2]
  supportNonEmpty r c := by
    rcases fin2_cases c with rfl | rfl
    · exact Nat.zero_lt_succ 0
    · rcases fin2_cases r with rfl | rfl <;> exact Nat.zero_lt_succ 0
  certainSingleton r c hc := by
    rcases fin2_cases c with rfl | rfl
    · rfl
    · exact Bool.noConfusion hc
  supportNodup r c := by
    rcases fin2_cases c with rfl | rfl
    · rfl
    · rcases fin2_cases r with rfl | rfl <;> rfl

/-- Sanity witness: under schema `{0 → ?1}`, a 2-row table with overlapping supports `{1, 2}`
    and `{2, 3}` in column 1 has a consistent world, whereas `{1}` and `{2}` do not. -/
theorem db1106_sanity_witness :
    HasConsistentWorld exampleYesTable ∧ ¬ HasConsistentWorld exampleNoTable := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ c => if c.val == 0 then 7 else 2, ?_, ?_⟩
    · intro r c
      rcases fin2_cases c with rfl | rfl
      · exact Or.inl rfl
      · rcases fin2_cases r with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    · intro fd hfd r1 r2 _
      dsimp only [exampleSch, InList] at hfd
      rcases hfd with rfl | hfalse
      · intro b hb
        dsimp only [InList] at hb
        rcases hb with rfl | hb2
        · rfl
        · exact False.elim hb2
      · exact False.elim hfalse
  · intro ⟨W, hval, hfd⟩
    have h00 := hval c0 c0
    dsimp only [exampleNoTable, InList] at h00
    rcases h00 with hw00 | hbad00
    · have h10 := hval c1 c0
      dsimp only [exampleNoTable, InList] at h10
      rcases h10 with hw10 | hbad10
      · have h01 := hval c0 c1
        dsimp only [exampleNoTable, InList] at h01
        rcases h01 with hw01 | hbad01
        · have h11 := hval c1 c1
          dsimp only [exampleNoTable, InList] at h11
          rcases h11 with hw11 | hbad11
          · have hagree : ∀ a, InList a [c0] → W c0 a = W c1 a := by
              intro a ha
              dsimp only [InList] at ha
              rcases ha with rfl | hbad
              · exact hw00.trans hw10.symm
              · exact False.elim hbad
            have hcol1 := hfd { lhs := [c0], rhs := [c1] } (Or.inl rfl) c0 c1 hagree c1 (Or.inl rfl)
            omega
          · exact False.elim hbad11
        · exact False.elim hbad01
      · exact False.elim hbad10
    · exact False.elim hbad00

end DriveCurated.Batch272.DB1106
