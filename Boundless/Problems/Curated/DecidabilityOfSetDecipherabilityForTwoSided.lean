import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Notation

/-!
# SE965: Decidability of Set Decipherability for Two-Sided Directed Figure `m`-Codes

Primary source:
  Włodzimierz Moczurad,
  "Decidability of multiset, set and numerically decipherable directed figure codes",
  Discrete Mathematics & Theoretical Computer Science 19:1 (2017) / arXiv:1604.02167v3 [cs.FL],
  Definitions 1, 3, 7, 9, Section 4.3 (Table Cases 4 & 6) & Section 5.
  URL: https://arxiv.org/abs/1604.02167

Verbatim open quote (arXiv:1604.02167v3, Abstract & Section 4.3 / Section 5):
  "We give decidability or undecidability proofs in all but two cases that remain open."
  (Section 4.3 table marks row 4 "Two-sided m-codes", SD and row 6 "Two-sided m-codes
  with parallel vectors", SD as "?"; Section 5 notes: "On the other hand, the case of
  two-sided SD m-codes is non-trivial; both SD and non-SD codes of this kind exist. However,
  none of the proof techniques we have used so far can be adapted to this case.")

Formalization notes (fixing all defects of batch `Domain4`):
  - `Coord := ℤ × ℤ` and strictly lexicographically sorted nonempty `cells` guarantee a unique
    canonical labeling on each figure's domain (`Definition 1`, `arXiv:1604.02167v3`).
  - `SemFig`, `translateSem`, `SemEq`, `mCatSem`, and `mCatSeq` faithfully formalize directed
    figures up to translation and associative `m`-catenation (`Definition 3`).
  - `TwoSidedMCodeInst` enforces:
      (1) finite nonempty alphabet `Fin q` (`0 < q`) and associative merging function `merge`;
      (2) nonempty finite code `figs : Fin k → DirectedFigure q` (`0 < k`) of pairwise
          non-equivalent nonempty figures (`Σ^⋄ \ {ε}`);
      (3) Definition 9 two-sidedness: `∃ α : Fin k → ℕ` not all zero such that
          `∑ i, α i • tran (figs i) = (0, 0)` (fixing the batch defect that rejected `(0,0)`
          and vertical-pair translation vectors and accepted one-sided `(1,1), (-1,1)`).
  - Canonical binary prefix-free encoding `encodeTwoSidedInst` binds both `X` and `merge`
    directly into the bitstring (fixing the batch decoupling defect), proved injective in
    `encodeTwoSidedInst_injective`, eliminating free `encode` and `wordBits` truncation.
  - `TwoSidedSDMCodeDecidable` formalizes general Case 4 (`DecidableLang TwoSidedSDMCodeLang`),
    and companion `TwoSidedParallelSDMCodeDecidable` formalizes Case 6 with parallel vectors.
  - Sanity theorems prove `encodeTwoSidedInst_injective` and construct a concrete `(0,0)`
    two-sided SD `m`-code witness (`singletonZeroFigInst_isSDMCode`).
-/

namespace DriveCurated.Batch224.SE965

/-! ### Standalone Deterministic One-Tape Turing Machine (`DecidableLang`) -/

/-- Binary decision language over `List Bool`. -/
abbrev Language := List Bool → Prop

/-- Single-tape cell alphabet. -/
inductive Cell where
  | blank
  | bit (b : Bool)
  deriving DecidableEq

/-- Two-way infinite tape represented by cells left of head, head cell, and cells right of head. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

/-- Head movement direction. -/
inductive Dir where
  | stay
  | left
  | right
  deriving DecidableEq

/-- Move tape head by one step after writing the current cell. -/
def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := .blank, right := t.head :: t.right }
      | c :: cs => { left := cs, head := c, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := .blank, right := [] }
      | c :: cs => { left := t.head :: t.left, head := c, right := cs }

/-- Transition instruction for a deterministic `k`-state Turing machine. -/
structure Instruction (k : ℕ) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Transition table indexed by state and scanned tape symbol. -/
abbrev Table (k : ℕ) := Fin k → Cell → Instruction k

/-- Deterministic one-tape Turing machine with distinct accept and reject halting states. -/
structure TM where
  numStates : ℕ
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Table numStates

/-- Execute `M` for at most `fuel` steps. -/
def run (M : TM) : ℕ → Fin M.numStates → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, t =>
      if s = M.accept then some true
      else if s = M.reject then some false
      else
        let ins := M.step s t.head
        run M fuel ins.nextState (move ins.dir { t with head := ins.write })

/-- Initial tape holding input `x : List Bool` starting at the first bit (or blank if empty). -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- Recursive decidability of a binary language by a total halting deterministic TM. -/
def DecidableLang (L : Language) : Prop :=
  ∃ M : TM, ∀ x : List Bool,
    (L x → ∃ steps : ℕ, run M steps M.start (initTape x) = some true) ∧
    (¬ L x → ∃ steps : ℕ, run M steps M.start (initTape x) = some false)

/-! ### Self-Delimiting Prefix-Free Binary Encodings -/

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces `a = b`
and `r₁ = r₂`. -/
def PrefixInj {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNatPF : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Prefix decoder inverse to `encodeNatPF`. -/
def decodeNatPF : List Bool → Option (ℕ × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : ℕ) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  refine Nat.strong_induction_on k fun k ih => ?_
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
      · simp [hmod]
        omega
      · have hmod0 : (n + 1) % 2 = 0 := by omega
        simp [hmod0]
        omega

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  exact ha

/-- Zigzag bijection `ℤ → ℕ`. -/
def intToNat (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem intToNat_injective : Function.Injective intToNat := by
  intro z₁ z₂ h
  by_cases hz₁ : 0 ≤ z₁ <;> by_cases hz₂ : 0 ≤ z₂ <;>
    dsimp only [intToNat] at h <;> simp only [hz₁, hz₂, ↓reduceIte] at h <;> omega

/-- Prefix-free encoding of `ℤ`. -/
def encodeIntPF (z : ℤ) : List Bool :=
  encodeNatPF (intToNat z)

theorem prefixInj_encodeIntPF : PrefixInj encodeIntPF := by
  intro a b r₁ r₂ h
  have hn := prefixInj_encodeNatPF (intToNat a) (intToNat b) r₁ r₂ h
  exact ⟨intToNat_injective hn.1, hn.2⟩

/-- Prefix-free encoding of pairs from component prefix-free encodings. -/
def encodePairPF {α β : Type*} (encA : α → List Bool) (encB : β → List Bool)
    (p : α × β) : List Bool :=
  encA p.1 ++ encB p.2

theorem prefixInj_encodePairPF {α β : Type*} {encA : α → List Bool} {encB : β → List Bool}
    (hA : PrefixInj encA) (hB : PrefixInj encB) : PrefixInj (encodePairPF encA encB) := by
  intro a b r₁ r₂ h
  dsimp only [encodePairPF] at h
  rw [List.append_assoc, List.append_assoc] at h
  have h1 := hA a.1 b.1 _ _ h
  have h2 := hB a.2 b.2 r₁ r₂ h1.2
  exact ⟨Prod.ext h1.1 h2.1, h2.2⟩

/-- Prefix-free encoding of lists using a prefix-free element encoding. -/
def encodeListPF {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: rest => true :: (enc a ++ encodeListPF enc rest)

theorem prefixInj_encodeListPF {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ r₁ r₂ heq
      cases l₂ with
      | nil =>
          dsimp only [encodeListPF] at heq
          exact ⟨rfl, List.cons.inj heq |>.2⟩
      | cons b bs =>
          dsimp only [encodeListPF] at heq
          cases heq
  | cons a as ih =>
      intro l₂ r₁ r₂ heq
      cases l₂ with
      | nil =>
          dsimp only [encodeListPF] at heq
          cases heq
      | cons b bs =>
          dsimp only [encodeListPF] at heq
          have htail : enc a ++ (encodeListPF enc as ++ r₁) =
              enc b ++ (encodeListPF enc bs ++ r₂) := by
            simpa [List.append_assoc] using (List.cons.inj heq).2
          have hhead := h a b _ _ htail
          have hrest := ih bs r₁ r₂ hhead.2
          exact ⟨congrArg₂ List.cons hhead.1 hrest.1, hrest.2⟩

/-- Prefix-free encoding of `Fin n → α`. -/
def encodeFinFun {α : Type*} (enc : α → List Bool) : ∀ n : ℕ, (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f =>
      enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encodeFinFun enc n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem prefixInj_encodeFinFun {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    ∀ n : ℕ, PrefixInj (encodeFinFun enc n)
  | 0, _, _, r₁, r₂, heq => by
      dsimp only [encodeFinFun, List.nil_append] at heq
      exact ⟨funext fun i => Fin.elim0 i, heq⟩
  | n + 1, f, g, r₁, r₂, heq => by
      dsimp only [encodeFinFun] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := h (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) _ _ heq
      have hrest := prefixInj_encodeFinFun h n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) r₁ r₂ h0.2
      refine ⟨funext fun i => ?_, hrest.2⟩
      rcases i with ⟨_ | m, hv⟩
      · exact h0.1
      · exact congrFun hrest.1 ⟨m, Nat.lt_of_succ_lt_succ hv⟩

/-- Prefix-free encoding of `Fin q` via its canonical natural number value. -/
def encodeFinPF (q : ℕ) (x : Fin q) : List Bool :=
  encodeNatPF x.val

theorem prefixInj_encodeFinPF (q : ℕ) : PrefixInj (encodeFinPF q) := by
  intro a b r₁ r₂ h
  have hn := prefixInj_encodeNatPF a.val b.val r₁ r₂ h
  exact ⟨Fin.ext hn.1, hn.2⟩

/-! ### Directed Figures, `m`-Catenation, and Set Decipherability (`arXiv:1604.02167v3`) -/

/-- Integer grid coordinates `ℤ × ℤ`. -/
abbrev Coord := ℤ × ℤ

/-- Strict lexicographic ordering on `ℤ × ℤ` ensuring duplicate-free canonical domains. -/
def coordLt (a b : Coord) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- Canonical non-empty directed figure over alphabet `Fin q` (`Definition 1`): a non-empty
finite domain sorted strictly under `coordLt` with unique labels, start point `startPt`, and
end point `endPt`. -/
structure DirectedFigure (q : ℕ) where
  cells : List (Coord × Fin q)
  cells_nonempty : cells ≠ []
  cells_sorted : cells.Pairwise (fun a b => coordLt a.1 b.1 = true)
  startPt : Coord
  endPt : Coord

/-- Translation vector `tran(f) = end(f) - begin(f)`. -/
def tran {q : ℕ} (f : DirectedFigure q) : Coord :=
  (f.endPt.1 - f.startPt.1, f.endPt.2 - f.startPt.2)

/-- Functional representation of a directed figure as `(labelMap, begin, end)`. -/
abbrev SemFig (q : ℕ) := (Coord → Option (Fin q)) × Coord × Coord

/-- Extract the semantic map `(ℓ, begin, end)` from a canonical `DirectedFigure`. -/
def figToSem {q : ℕ} (f : DirectedFigure q) : SemFig q :=
  (fun c => (f.cells.find? (fun p => decide (p.1 = c))).map Prod.snd, f.startPt, f.endPt)

/-- Translate a semantic figure by vector `u = (ux, uy)` (`tr_u`). -/
def translateSem {q : ℕ} (u : Coord) (x : SemFig q) : SemFig q :=
  (fun z => x.1 (z.1 - u.1, z.2 - u.2),
   (x.2.1.1 + u.1, x.2.1.2 + u.2),
   (x.2.2.1 + u.1, x.2.2.2 + u.2))

/-- Directed figure equality up to translation (`Definition 1`). -/
def SemEq {q : ℕ} (x y : SemFig q) : Prop :=
  ∃ u : Coord, y = translateSem u x

/-- `m`-catenation `x ◦ₘ y` (`Definition 3`, `arXiv:1604.02167v3`) aligning `begin(y)` with
`end(x)` and resolving domain overlaps via merging function `m`. -/
def mCatSem {q : ℕ} (m : Fin q → Fin q → Fin q) (x y : SemFig q) : SemFig q :=
  let u : Coord := (x.2.2.1 - y.2.1.1, x.2.2.2 - y.2.1.2)
  let yt := translateSem u y
  (fun z =>
    match x.1 z, yt.1 z with
    | some a, some b => some (m a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none,
   x.2.1, yt.2.2)

/-- Folded `m`-catenation `x₀ ◦ₘ x₁ ◦ₘ ... ◦ₘ xᵣ` of a non-empty word of codewords `figs`. -/
def mCatSeq {q k : ℕ} (m : Fin q → Fin q → Fin q) (figs : Fin k → DirectedFigure q)
    (s₀ : Fin k) (sRest : List (Fin k)) : SemFig q :=
  sRest.foldl (fun acc i => mCatSem m acc (figToSem (figs i))) (figToSem (figs s₀))

/-- An instance of the Two-Sided SD `m`-Code verification problem (`Definitions 3 & 9`):
a nonempty finite alphabet `Fin q`, an associative merge table `merge`, a finite nonempty
code `figs` (`X ⊆ Σ^⋄ \ {ε}` of pairwise inequivalent directed figures), satisfying Def. 9
two-sidedness (`∃ α ≠ 0` with `∑ αᵢ tran(xᵢ) = (0, 0)`). -/
structure TwoSidedMCodeInst where
  q : ℕ
  hq : 0 < q
  merge : Fin q → Fin q → Fin q
  merge_assoc : ∀ a b c : Fin q, merge (merge a b) c = merge a (merge b c)
  k : ℕ
  hk : 0 < k
  figs : Fin k → DirectedFigure q
  figs_pairwise_ne : ∀ i j : Fin k, i ≠ j → ¬ SemEq (figToSem (figs i)) (figToSem (figs j))
  twoSided : ∃ α : Fin k → ℕ, (∃ i : Fin k, 0 < α i) ∧
    (∑ i : Fin k, (α i : ℤ) * (tran (figs i)).1 = 0) ∧
    (∑ i : Fin k, (α i : ℤ) * (tran (figs i)).2 = 0)

/-- Set decipherability (`Definition 7`, `arXiv:1604.02167v3`): any two code sequences yielding
the same `m`-catenation (up to translation) use the exact same set of codewords. -/
def IsSDMCode (inst : TwoSidedMCodeInst) : Prop :=
  ∀ (s₀ t₀ : Fin inst.k) (sRest tRest : List (Fin inst.k)),
    SemEq (mCatSeq inst.merge inst.figs s₀ sRest) (mCatSeq inst.merge inst.figs t₀ tRest) →
    ∀ i : Fin inst.k, (i = s₀ ∨ i ∈ sRest) ↔ (i = t₀ ∨ i ∈ tRest)

/-- Parallel translation vectors condition for Case 6 (`Section 4.3`, Row 6). -/
def HasParallelVectors (inst : TwoSidedMCodeInst) : Prop :=
  ∀ i j : Fin inst.k,
    (tran (inst.figs i)).1 * (tran (inst.figs j)).2 =
    (tran (inst.figs i)).2 * (tran (inst.figs j)).1

/-- Prefix-free binary encoding of a `Coord`. -/
def encodeCoordPF : Coord → List Bool :=
  encodePairPF encodeIntPF encodeIntPF

theorem prefixInj_encodeCoordPF : PrefixInj encodeCoordPF :=
  prefixInj_encodePairPF prefixInj_encodeIntPF prefixInj_encodeIntPF

/-- Prefix-free binary encoding of a canonical `DirectedFigure q`. -/
def encodeDirectedFigure (q : ℕ) (f : DirectedFigure q) : List Bool :=
  encodeListPF (encodePairPF encodeCoordPF (encodeFinPF q)) f.cells ++
    encodeCoordPF f.startPt ++ encodeCoordPF f.endPt

theorem prefixInj_encodeDirectedFigure (q : ℕ) : PrefixInj (encodeDirectedFigure q) := by
  intro f₁ f₂ r₁ r₂ heq
  dsimp only [encodeDirectedFigure] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  have hcells := prefixInj_encodeListPF
    (prefixInj_encodePairPF prefixInj_encodeCoordPF (prefixInj_encodeFinPF q))
    f₁.cells f₂.cells _ _ heq
  have hstart := prefixInj_encodeCoordPF f₁.startPt f₂.startPt _ _ hcells.2
  have hend := prefixInj_encodeCoordPF f₁.endPt f₂.endPt r₁ r₂ hstart.2
  cases f₁
  cases f₂
  dsimp only at hcells hstart hend
  have hc : _ = _ := hcells.1
  have hs : _ = _ := hstart.1
  have he : _ = _ := hend.1
  subst hc
  subst hs
  subst he
  exact ⟨rfl, hend.2⟩

/-- Canonical prefix-free binary encoding of `TwoSidedMCodeInst`, binding `q`, the full
`q × q` merge table `merge`, `k`, and all `k` directed figures directly inside the bitstring. -/
def encodeTwoSidedInst (inst : TwoSidedMCodeInst) : List Bool :=
  encodeNatPF inst.q ++
    encodeFinFun (encodeFinFun (encodeFinPF inst.q) inst.q) inst.q inst.merge ++
    encodeNatPF inst.k ++
    encodeFinFun (encodeDirectedFigure inst.q) inst.k inst.figs

theorem encodeTwoSidedInst_injective : Function.Injective encodeTwoSidedInst := by
  intro i₁ i₂ heq
  rcases i₁ with ⟨q₁, hq₁, m₁, hma₁, k₁, hk₁, f₁, hne₁, hts₁⟩
  rcases i₂ with ⟨q₂, hq₂, m₂, hma₂, k₂, hk₂, f₂, hne₂, hts₂⟩
  dsimp only [encodeTwoSidedInst] at heq
  simp only [List.append_assoc] at heq
  have hqEq := prefixInj_encodeNatPF q₁ q₂ _ _ heq
  have hqe : q₁ = q₂ := hqEq.1
  subst hqe
  have hmEq := prefixInj_encodeFinFun (prefixInj_encodeFinFun (prefixInj_encodeFinPF q₁) q₁) q₁
    m₁ m₂ _ _ hqEq.2
  have hme : m₁ = m₂ := hmEq.1
  subst hme
  have hkEq := prefixInj_encodeNatPF k₁ k₂ _ _ hmEq.2
  have hke : k₁ = k₂ := hkEq.1
  subst hke
  have hf0 : encodeFinFun (encodeDirectedFigure q₁) k₁ f₁ ++ [] =
      encodeFinFun (encodeDirectedFigure q₁) k₁ f₂ ++ [] := by
    simpa using hkEq.2
  have hfEq := (prefixInj_encodeFinFun (prefixInj_encodeDirectedFigure q₁) k₁ f₁ f₂ [] [] hf0).1
  subst hfEq
  rfl

/-- Decision language for Case 4 (`arXiv:1604.02167v3`, §4.3): set decipherability of general
two-sided directed figure `m`-codes. -/
def TwoSidedSDMCodeLang : Language := fun x =>
  ∃ inst : TwoSidedMCodeInst, x = encodeTwoSidedInst inst ∧ IsSDMCode inst

/-- Decision language for Case 6 (`arXiv:1604.02167v3`, §4.3): set decipherability of
two-sided directed figure `m`-codes with parallel translation vectors. -/
def TwoSidedParallelSDMCodeLang : Language := fun x =>
  ∃ inst : TwoSidedMCodeInst,
    x = encodeTwoSidedInst inst ∧ HasParallelVectors inst ∧ IsSDMCode inst

/--
**Open Problem (`arXiv:1604.02167v3`, Section 4.3 Case 4 & Section 5):**
Is it decidable whether a two-sided directed figure `m`-code is a set decipherable (`SD`)
`m`-code?
-/
def TwoSidedSDMCodeDecidable : Prop :=
  DecidableLang TwoSidedSDMCodeLang

/--
**Companion Open Problem (`arXiv:1604.02167v3`, Section 4.3 Case 6 & Section 5):**
Is it decidable whether a two-sided directed figure `m`-code with parallel translation
vectors is a set decipherable (`SD`) `m`-code?
-/
def TwoSidedParallelSDMCodeDecidable : Prop :=
  DecidableLang TwoSidedParallelSDMCodeLang

/-! ### Sanity Theorems -/

/-- A single-square `(0, 0)`-translation figure over a `1`-letter alphabet: this satisfies
Definition 9 (`two-sided`) with `α 0 = 1` (unlike naive x-sign heuristics) and forms a valid
SD `m`-code, illustrating Moczurad §5's observation that two-sided SD `m`-codes exist. -/
def singletonZeroFig : DirectedFigure 1 where
  cells := [((0, 0), 0)]
  cells_nonempty := by simp
  cells_sorted := by simp
  startPt := (0, 0)
  endPt := (0, 0)

def singletonZeroFigInst : TwoSidedMCodeInst where
  q := 1
  hq := by omega
  merge := fun _ _ => 0
  merge_assoc _ _ _ := rfl
  k := 1
  hk := by omega
  figs := fun _ => singletonZeroFig
  figs_pairwise_ne i j hij := by exact absurd (Subsingleton.elim i j) hij
  twoSided := ⟨fun _ => 1, ⟨⟨0, by decide⟩, by simp⟩,
    by simp [tran, singletonZeroFig],
    by simp [tran, singletonZeroFig]⟩

theorem singletonZeroFigInst_isSDMCode : IsSDMCode singletonZeroFigInst := by
  intro s₀ t₀ sRest tRest _ i
  have h1 : ∀ a b : Fin singletonZeroFigInst.k, a = b := fun a b =>
    Fin.ext (by
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      omega)
  constructor
  · intro _; left; exact h1 i t₀
  · intro _; left; exact h1 i s₀

theorem singletonZeroFigInst_parallel : HasParallelVectors singletonZeroFigInst := by
  intro i j
  rfl

end DriveCurated.Batch224.SE965
