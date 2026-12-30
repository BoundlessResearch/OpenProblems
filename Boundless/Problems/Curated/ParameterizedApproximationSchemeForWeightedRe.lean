import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# TC1140: Parameterized Approximation Scheme for Weighted Rectangle MWISR

Primary source:
  Jana Cslovjecsek, Michał Pilipczuk, and Karol Węgrzycki,
  "Parameterized Approximation for Maximum Weight Independent Set of Rectangles and Segments",
  ESA 2024 (LIPIcs 308:43), arXiv:2212.01620v1 [cs.DS] (December 3, 2022),
  Abstract & Section 1 (Open Question 1, citing Grandoni, Kratsch, and Wiese, ESA 2019).
  URL: https://arxiv.org/abs/2212.01620

Verbatim open quotes:
  Abstract: "Unfortunately, their algorithm works only in the unweighted setting and they left
  it as an open problem to give a parameterized approximation scheme in the weighted setting."
  Open Question 1 asks whether Maximum Independent Set of Rectangles has a parameterized
  approximation scheme in the weighted setting.

Formalization notes:
  - Standalone deterministic two-tape/output-tape transducer Turing machine (`Instruction`,
    `Table`, `runDTM`) operates on binary bitstrings and emits an output bitstring.
  - `ClosedRect` models closed integer axis-parallel rectangles `[x1, x2] × [y1, y2]` (`x1 ≤ x2`,
    `y1 ≤ y2`) with positive weights (`1 ≤ weight`), matching Section 1 (`R ∩ R' = ∅` means
    boundary contact counts as overlap: `rectsDisjoint`).
  - `encodeMWISRInstance k epsDen rects` uses signed prefix-free binary encoding (`encodeIntPF`
    for coordinates and `encodeNatPF` for positive integers/parameters), proved injective in
    `encodeMWISRInstance_injective`.
  - `decodeSubset` decodes the output tape to a vertex-index subset `S : Finset (Fin rects.length)`.
    `decodeNatListPF_encode` proves round-trip decoding on encoded index lists.
  - `WeightedRectangleMWISRPAS` asks for a deterministic transducer achieving `(1 - 1/epsDen)`
    approximation relative to `opt_k` with cardinality `S.card ≤ k` in PAS running time
    `f k epsDen * (enc.length + 1) ^ (g epsDen)` (exponent `g` depending on `epsDen`).
  - Sanity theorems verify `encodeMWISRInstance_injective`, `decodeNatListPF_encode`,
    `encodeMWISR_distinguishes_signs`, overlap of `[-1, 2] × [0, 2]` with `[-2, 0] × [0, 2]`,
    and disjointness of `[1, 2] × [0, 2]` with `[-2, 0] × [0, 2]`.
-/

namespace DriveCurated.Batch220.TC1140

/-! ### Standalone Deterministic Transducer Turing Machine -/

/-- Work-tape cell alphabet (`none` represents blank). -/
abbrev Cell := Option Bool

/-- Two-way infinite tape represented by cells left of the head and from the head rightward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the symbol currently under the work-tape head (`none` if blank). -/
def readHead (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the head and shift one cell left or right. -/
def moveTape (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else
    let c := match t.left with
      | [] => none
      | a :: _ => a
    ⟨t.left.tail, c :: write :: t.right.tail⟩

/-- Instruction of a deterministic transducer TM with `q + 1` states and a write-only output tape. -/
inductive Instruction (q : ℕ) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool) (emit : Option Bool)

/-- Deterministic transition table reading control state and scanned work-tape cell. -/
abbrev Table (q : ℕ) := Fin (q + 1) → Cell → Instruction q

/-- Execute transducer `M` for at most `fuel` steps, returning emitted output bits on `.accept`. -/
def runDTMOut {q : ℕ} (M : Table q) :
    ℕ → Fin (q + 1) → Tape → List Bool → Option (List Bool)
  | 0, _, _, _ => none
  | fuel + 1, st, work, outRev =>
      match M st (readHead work) with
      | .accept => some outRev.reverse
      | .reject => none
      | .step next write dir emit =>
          let outRev' := match emit with
            | none => outRev
            | some b => b :: outRev
          runDTMOut M fuel next (moveTape work write dir) outRev'

/-- Run `M` from initial state `0`, initial work tape containing `x`, and empty output tape. -/
def runDTM {q : ℕ} (M : Table q) (fuel : ℕ) (x : List Bool) : Option (List Bool) :=
  runDTMOut M fuel 0 ⟨[], x.map some⟩ []

/-! ### Signed Self-Delimiting Binary Encoding and Output Decoding -/

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces `a = b` and `r₁ = r₂`. -/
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
  | zero =>
      simp [encodeNatPF, decodeNatPF]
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

/-- Signed self-delimiting binary encoding of an integer (`false` for non-negative, `true` for negative). -/
def encodeIntPF : ℤ → List Bool
  | Int.ofNat n => false :: encodeNatPF n
  | Int.negSucc n => true :: encodeNatPF n

theorem prefixInj_encodeIntPF : PrefixInj encodeIntPF := by
  intro a b r₁ r₂ heq
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          simp only [encodeIntPF, List.cons_append, List.cons.injEq, true_and] at heq
          have h := prefixInj_encodeNatPF m n r₁ r₂ heq
          exact ⟨congrArg Int.ofNat h.1, h.2⟩
      | negSucc n =>
          simp [encodeIntPF] at heq
  | negSucc m =>
      cases b with
      | ofNat n =>
          simp [encodeIntPF] at heq
      | negSucc n =>
          simp only [encodeIntPF, List.cons_append, List.cons.injEq, true_and] at heq
          have h := prefixInj_encodeNatPF m n r₁ r₂ heq
          exact ⟨congrArg Int.negSucc h.1, h.2⟩

/-- Prefix-free encoding of a list using `false` for `[]` and `true` for `::`. -/
def encodeListPF {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs
  induction xs with
  | nil =>
      intro ys r₁ r₂ heq
      cases ys with
      | nil =>
          simp only [encodeListPF, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at heq
          exact ⟨rfl, heq⟩
      | cons y ys =>
          simp [encodeListPF] at heq
  | cons x xs ih =>
      intro ys r₁ r₂ heq
      cases ys with
      | nil =>
          simp [encodeListPF] at heq
      | cons y ys =>
          simp only [encodeListPF, List.cons_append, List.cons.injEq, true_and] at heq
          rw [List.append_assoc, List.append_assoc] at heq
          have hxy := h x y _ _ heq
          have hxs := ih ys r₁ r₂ hxy.2
          exact ⟨congrArg₂ List.cons hxy.1 hxs.1, hxs.2⟩

/-- Fuel-bounded decoder for `encodeListPF encodeNatPF`. -/
def decodeNatListPFAux : ℕ → List Bool → Option (List ℕ)
  | 0, _ => none
  | _ + 1, [false] => some []
  | fuel + 1, true :: rest =>
      match decodeNatPF rest with
      | some (x, tail) =>
          match decodeNatListPFAux fuel tail with
          | some xs => some (x :: xs)
          | none => none
      | none => none
  | _ + 1, _ => none

/-- Decode a prefix-free binary list of natural numbers from the output tape. -/
def decodeNatListPF (bits : List Bool) : Option (List ℕ) :=
  decodeNatListPFAux (bits.length + 1) bits

theorem length_encodeListPF_gt {α : Type*} (enc : α → List Bool) (xs : List α) :
    xs.length < (encodeListPF enc xs).length := by
  induction xs with
  | nil =>
      simp [encodeListPF]
  | cons x xs ih =>
      simp only [encodeListPF, List.length_cons, List.length_append]
      omega

theorem decodeNatListPFAux_encode (xs : List ℕ) (fuel : ℕ) (hf : xs.length < fuel) :
    decodeNatListPFAux fuel (encodeListPF encodeNatPF xs) = some xs := by
  induction xs generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ m => rfl
  | cons x xs ih =>
      cases fuel with
      | zero => omega
      | succ m =>
          have hlt : xs.length < m := by
            simp only [List.length_cons] at hf
            omega
          have hdec := decodeNatPF_encodeNatPF x (encodeListPF encodeNatPF xs)
          have hrec := ih m hlt
          have hstep : decodeNatListPFAux (m + 1) (encodeListPF encodeNatPF (x :: xs)) =
              match decodeNatPF (encodeNatPF x ++ encodeListPF encodeNatPF xs) with
              | some (y, tail) =>
                  match decodeNatListPFAux m tail with
                  | some ys => some (y :: ys)
                  | none => none
              | none => none := rfl
          rw [hstep, hdec]
          dsimp only
          rw [hrec]

theorem decodeNatListPF_encode (xs : List ℕ) :
    decodeNatListPF (encodeListPF encodeNatPF xs) = some xs :=
  decodeNatListPFAux_encode xs ((encodeListPF encodeNatPF xs).length + 1)
    (Nat.lt_succ_of_lt (length_encodeListPF_gt encodeNatPF xs))

/-- Decode output-tape bits into a subset of valid rectangle indices `Fin n`. -/
def decodeSubset (n : ℕ) (bits : List Bool) : Option (Finset (Fin n)) :=
  match decodeNatListPF bits with
  | none => none
  | some idxs =>
      if idxs.all (fun i => decide (i < n)) then
        some (Finset.univ.filter (fun j : Fin n => j.val ∈ idxs))
      else
        none

/-! ### Closed Axis-Parallel Rectangles and Weighted MWISR PAS (`arXiv:2212.01620` §1) -/

/-- A closed axis-parallel integer rectangle `[x1, x2] × [y1, y2]` with positive integer weight. -/
structure ClosedRect where
  x1 : ℤ
  x2 : ℤ
  y1 : ℤ
  y2 : ℤ
  weight : ℕ
  hx : x1 ≤ x2
  hy : y1 ≤ y2
  hw : 1 ≤ weight

theorem ClosedRect.ext {a b : ClosedRect}
    (hx1 : a.x1 = b.x1) (hx2 : a.x2 = b.x2)
    (hy1 : a.y1 = b.y1) (hy2 : a.y2 = b.y2) (hw : a.weight = b.weight) : a = b := by
  cases a
  cases b
  dsimp only at hx1 hx2 hy1 hy2 hw
  subst hx1
  subst hx2
  subst hy1
  subst hy2
  subst hw
  rfl

/-- Signed prefix-free binary encoding of a `ClosedRect`. -/
def encodeRect (r : ClosedRect) : List Bool :=
  encodeIntPF r.x1 ++ encodeIntPF r.x2 ++ encodeIntPF r.y1 ++ encodeIntPF r.y2 ++
    encodeNatPF r.weight

theorem prefixInj_encodeRect : PrefixInj encodeRect := by
  intro a b r₁ r₂ heq
  dsimp only [encodeRect] at heq
  simp only [List.append_assoc] at heq
  have hx1 := prefixInj_encodeIntPF a.x1 b.x1 _ _ heq
  have hx2 := prefixInj_encodeIntPF a.x2 b.x2 _ _ hx1.2
  have hy1 := prefixInj_encodeIntPF a.y1 b.y1 _ _ hx2.2
  have hy2 := prefixInj_encodeIntPF a.y2 b.y2 _ _ hy1.2
  have hw := prefixInj_encodeNatPF a.weight b.weight r₁ r₂ hy2.2
  exact ⟨ClosedRect.ext hx1.1 hx2.1 hy1.1 hy2.1 hw.1, hw.2⟩

/-- Signed prefix-free binary encoding of `(k, epsDen, rects)`. -/
def encodeMWISRInstance (k epsDen : ℕ) (rects : List ClosedRect) : List Bool :=
  encodeNatPF k ++ encodeNatPF epsDen ++ encodeListPF encodeRect rects

theorem prefixInj_encodeMWISRInstance :
    PrefixInj (fun t : ℕ × ℕ × List ClosedRect => encodeMWISRInstance t.1 t.2.1 t.2.2) := by
  intro p q r₁ r₂ heq
  dsimp only [encodeMWISRInstance] at heq
  simp only [List.append_assoc] at heq
  have hk := prefixInj_encodeNatPF p.1 q.1 _ _ heq
  have heps := prefixInj_encodeNatPF p.2.1 q.2.1 _ _ hk.2
  have hrects := prefixInj_encodeListPF prefixInj_encodeRect p.2.2 q.2.2 r₁ r₂ heps.2
  exact ⟨Prod.ext hk.1 (Prod.ext heps.1 hrects.1), hrects.2⟩

theorem encodeMWISRInstance_injective
    (k₁ eps₁ : ℕ) (rects₁ : List ClosedRect)
    (k₂ eps₂ : ℕ) (rects₂ : List ClosedRect)
    (h : encodeMWISRInstance k₁ eps₁ rects₁ = encodeMWISRInstance k₂ eps₂ rects₂) :
    k₁ = k₂ ∧ eps₁ = eps₂ ∧ rects₁ = rects₂ := by
  have h' : encodeMWISRInstance k₁ eps₁ rects₁ ++ [] =
      encodeMWISRInstance k₂ eps₂ rects₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact h
  have hp := prefixInj_encodeMWISRInstance (k₁, eps₁, rects₁) (k₂, eps₂, rects₂) [] [] h'
  simp only [Prod.mk.injEq] at hp
  exact hp.1

/-- Exact closed-box disjointness in `ℝ²`: `[x1, x2] × [y1, y2]` and `[x1', x2'] × [y1', y2']`
have empty intersection (including boundaries). -/
def rectsDisjoint (r₁ r₂ : ClosedRect) : Prop :=
  r₁.x2 < r₂.x1 ∨ r₂.x2 < r₁.x1 ∨ r₁.y2 < r₂.y1 ∨ r₂.y2 < r₁.y1

/-- A subset `S` of rectangle indices is feasible for cardinality bound `k` iff `|S| ≤ k` and its
rectangles are pairwise disjoint. -/
def IsIndepSubset (rects : List ClosedRect) (k : ℕ) (S : Finset (Fin rects.length)) : Prop :=
  S.card ≤ k ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → rectsDisjoint (rects[i.val]'i.isLt) (rects[j.val]'j.isLt)

/-- Total weight of rectangle index subset `S`. -/
def weightSum (rects : List ClosedRect) (S : Finset (Fin rects.length)) : ℕ :=
  ∑ i ∈ S, (rects[i.val]'i.isLt).weight

/-- Target open question (`arXiv:2212.01620`, Abstract & Section 1 Open Question 1):
Does Weighted MWISR on closed axis-parallel rectangles have a cardinality-respecting
parameterized approximation scheme (time `f(k, ε) · |I|^{g(ε)}`, returning `|S| ≤ k` of weight
at least `(1 - 1/epsDen) · opt_k`)? -/
def WeightedRectangleMWISRPAS : Prop :=
  ∃ (q : ℕ) (M : Table q) (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ),
    ∀ (k epsDen : ℕ) (rects : List ClosedRect),
      1 ≤ k → 2 ≤ epsDen →
      let enc := encodeMWISRInstance k epsDen rects
      let fuel := f k epsDen * (enc.length + 1) ^ (g epsDen)
      ∃ (outBits : List Bool) (S : Finset (Fin rects.length)),
        runDTM M fuel enc = some outBits ∧
        decodeSubset rects.length outBits = some S ∧
        IsIndepSubset rects k S ∧
        ∀ T : Finset (Fin rects.length),
          IsIndepSubset rects k T →
          epsDen * weightSum rects S ≥ (epsDen - 1) * weightSum rects T

/-! ### Sanity Theorems -/

def rectNeg1To2 : ClosedRect := ⟨-1, 2, 0, 2, 10, by omega, by omega, by omega⟩
def rectPos1To2 : ClosedRect := ⟨1, 2, 0, 2, 10, by omega, by omega, by omega⟩
def rectNeg2To0 : ClosedRect := ⟨-2, 0, 0, 2, 10, by omega, by omega, by omega⟩

/-- `[-1, 2] × [0, 2]` and `[-2, 0] × [0, 2]` overlap along `[-1, 0] × [0, 2]` (including `x = 0`). -/
theorem rectNeg1To2_not_disjoint_rectNeg2To0 :
    ¬ rectsDisjoint rectNeg1To2 rectNeg2To0 := by
  intro h
  dsimp only [rectsDisjoint, rectNeg1To2, rectNeg2To0] at h
  omega

/-- `[1, 2] × [0, 2]` and `[-2, 0] × [0, 2]` are closed-disjoint (`0 < 1`). -/
theorem rectPos1To2_disjoint_rectNeg2To0 :
    rectsDisjoint rectPos1To2 rectNeg2To0 := by
  exact Or.inr (Or.inl (by dsimp only [rectNeg2To0, rectPos1To2]; omega))

/-- Signed instance encoding distinguishes `-1` from `+1`. -/
theorem encodeMWISR_distinguishes_signs :
    encodeMWISRInstance 2 3 [rectNeg1To2, rectNeg2To0] ≠
    encodeMWISRInstance 2 3 [rectPos1To2, rectNeg2To0] := by
  intro h
  have hinj := encodeMWISRInstance_injective 2 3 [rectNeg1To2, rectNeg2To0]
    2 3 [rectPos1To2, rectNeg2To0] h
  have hrects := hinj.2.2
  simp only [List.cons.injEq] at hrects
  have hx := congrArg ClosedRect.x1 hrects.1
  dsimp only [rectNeg1To2, rectPos1To2] at hx
  omega

/-- Selecting both `{0, 1}` is valid for `[rectPos1To2, rectNeg2To0]` and invalid for `[rectNeg1To2, rectNeg2To0]`. -/
theorem indep_pos_pair :
    IsIndepSubset [rectPos1To2, rectNeg2To0] 2 Finset.univ := by
  refine ⟨by simp, ?_⟩
  · intro i _ j _ hij
    rcases i with ⟨_ | _ | m, hm⟩ <;> rcases j with ⟨_ | _ | n, hn⟩ <;>
      simp only [List.length_cons, List.length_nil] at hm hn
    · exact absurd rfl hij
    · exact rectPos1To2_disjoint_rectNeg2To0
    · omega
    · refine Or.inl (by change rectNeg2To0.x2 < rectPos1To2.x1; simp [rectNeg2To0, rectPos1To2])
    · exact absurd rfl hij
    · omega
    · omega
    · omega
    · omega

theorem not_indep_neg_pair :
    ¬ IsIndepSubset [rectNeg1To2, rectNeg2To0] 2 Finset.univ := by
  rintro ⟨_, hdisj⟩
  have h01 := hdisj ⟨0, by decide⟩ (Finset.mem_univ _) ⟨1, by decide⟩ (Finset.mem_univ _) (by decide)
  exact rectNeg1To2_not_disjoint_rectNeg2To0 h01

end DriveCurated.Batch220.TC1140
