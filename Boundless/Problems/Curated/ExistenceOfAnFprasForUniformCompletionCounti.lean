/-!
# DB1033 — Approximate Counting (FPRAS) of Uniform Completions over Codd Tables

Primary sources:
  1. Marcelo Arenas, Pablo Barceló, and Mikaël Monet (PODS 2020),
     "Counting Problems over Incomplete Databases",
     arXiv:1912.11064v2 [cs.DB] (March 2020), Section 6.2 & Section 8 ("Conclusions").
     URL: https://arxiv.org/abs/1912.11064
  2. Marcelo Arenas, Pablo Barceló, and Mikaël Monet (ACM TOCL 2021),
     "The Complexity of Counting Problems over Incomplete Databases",
     arXiv:2011.06330v2 [cs.DB] (April 2021), Section 6.2 & Section 8 ("Conclusions").
     URL: https://arxiv.org/abs/2011.06330

Verbatim open quotes:
  - `conclusion.tex` (arXiv:1912.11064 L21-23 / arXiv:2011.06330 L24-27):
    "We also want to study whether the non-existence of FPRAS for $\ucountcompls(q)$ established in
     Proposition~\ref{prp:ucountcompls-Rxy-no-frpas} continues to hold over Codd tables."
  - `approx.tex` (arXiv:1912.11064 L170-171 / arXiv:2011.06330 L153-154):
    "We do not know if this result still holds for Codd tables, or if it is possible to design an
     FPRAS in this setting."

Immediately following sentence (`2011.06330/conclusion.tex` L27-28):
  "We would also like to develop a more thorough understanding of the role of fixed domains in our
   dichotomies."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 247's list-ordering bug (`Domain5_DatabasesDMIR.lean` defined `completion` as an
    ordered `List (Nat × Nat)`, falsely separating distinct orderings/duplicates instead of counting
    distinct *sets* of facts) by canonicalizing completions as strictly sorted, deduplicated lists
    `canonicalFacts` and deduplicating the resulting set-completions (`dedupFactSets`).
  - Faithfully enforces the Codd-table condition (`ValidUniformCodd`): every null ID occurs at most
    once across all argument positions of all facts in the table, and all nulls share a single
    finite non-empty uniform domain `dom`.
  - Formalizes FPRAS existence for the two canonical queries `R(x,x)` and `R(x,y)` from
    Proposition `prp:ucountcompls-Rxy-no-frpas` (`ExistsCoddUniformCompletionFPRAS`) using a
    deterministic polynomial-time output-tape Turing machine `DetOutTM` receiving the prefix-free
    encoded Codd table `encodeCoddTable D`, accuracy parameter `epsDenom ≥ 2` (`ε = 1 / epsDenom`),
    and `randLen` uniform random bits `allBoolLists randLen`, requiring at least `3/4` of random
    seeds to output a `(1 ± 1/epsDenom)`-approximation (`(epsDenom - 1) * exact ≤ approxNum ≤ (epsDenom + 1) * exact`,
    representing rational output `approxNum / epsDenom`).
  - Sanity proofs verify `encodeCoddTable_injective`, `allBoolLists_length`, set-based completion
    counting distinguishing completions from valuations (`db1033_sanity_set_completions`), duplicate
    fact collapsing under valuations (`db1033_sanity_duplicate_collapsing`), and Codd rejection of
    repeated nulls (`db1033_sanity_codd_rejects_dup_null`).
-/

namespace DriveCurated.Batch247.DB1033

/-! ### Standalone Deterministic Output-Tape Turing Machine Model -/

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

inductive DetOutAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir) (emit : Option Bool)
  | halt
  deriving DecidableEq, Repr

structure DetOutTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetOutAction q

def runDetOutSteps {q : Nat} (M : DetOutTM q) (x : List Bool) (steps : Nat) : Option (List Bool) :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) (revOut : List Bool) : Option (List Bool) :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt => some revOut.reverse
        | .step next wr d emit =>
            let revOut' := match emit with | some b => b :: revOut | none => revOut
            loop k' next (t.move wr d) revOut'
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x) []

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

def encodePairPF {α β : Type} (encA : α → List Bool) (encB : β → List Bool) : α × β → List Bool
  | (a, b) => encA a ++ encB b

theorem prefixInj_encodePairPF {α β : Type} {encA : α → List Bool} {encB : β → List Bool}
    (ha : PrefixInj encA) (hb : PrefixInj encB) : PrefixInj (encodePairPF encA encB) := by
  intro p₁ p₂ r₁ r₂ heq
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  dsimp only [encodePairPF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := ha a₁ a₂ _ _ heq
  obtain ⟨rfl, h2⟩ := hb b₁ b₂ r₁ r₂ h1
  exact ⟨rfl, h2⟩

/-! ### Uniform Codd Tables, Canonical Set Completions, and `#Comp_u(q)` -/

inductive Term where
  | const (c : Nat)
  | null (id : Nat)
  deriving DecidableEq, Repr

abbrev FactAtom := Term × Term

structure UniformCoddTable where
  facts : List FactAtom
  dom : List Nat
  deriving DecidableEq, Repr

def collectNulls : List FactAtom → List Nat
  | [] => []
  | (t₁, t₂) :: rest =>
      let r := collectNulls rest
      let r' := match t₂ with | .null i => i :: r | .const _ => r
      match t₁ with | .null i => i :: r' | .const _ => r'

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: ys => (x == y) || memNat x ys

def hasDupNat : List Nat → Bool
  | [] => false
  | x :: xs => memNat x xs || hasDupNat xs

def ValidUniformCodd (D : UniformCoddTable) : Bool :=
  (!D.dom.isEmpty) && (!hasDupNat D.dom) && (!hasDupNat (collectNulls D.facts))

def pairLt (a b : Nat × Nat) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

def insertPair (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if pairLt x y then x :: y :: ys
      else y :: insertPair x ys

def canonicalFacts : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertPair x (canonicalFacts xs)

def lookupVal (val : List (Nat × Nat)) (i : Nat) : Nat :=
  match val with
  | [] => 0
  | (k, v) :: rest => if k == i then v else lookupVal rest i

def applyTerm (val : List (Nat × Nat)) : Term → Nat
  | .const c => c
  | .null i => lookupVal val i

def applyFacts (val : List (Nat × Nat)) : List FactAtom → List (Nat × Nat)
  | [] => []
  | f :: fs => (applyTerm val f.1, applyTerm val f.2) :: applyFacts val fs

def dedupNullIds : List Nat → List Nat
  | [] => []
  | x :: xs =>
      let r := dedupNullIds xs
      if memNat x r then r else x :: r

def flatMapList {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ flatMapList f xs

def allValuations (dom : List Nat) : List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | n :: ns =>
      let tailVals := allValuations dom ns
      flatMapList (fun d => tailVals.map (fun v => (n, d) :: v)) dom

inductive BinaryQuery where
  | rxx
  | rxy
  deriving DecidableEq, Repr

def anyPairDiag : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: rest => (a == b) || anyPairDiag rest

def satQuery (q : BinaryQuery) (S : List (Nat × Nat)) : Bool :=
  match q with
  | .rxx => anyPairDiag S
  | .rxy => !S.isEmpty

def memFactSet (s : List (Nat × Nat)) : List (List (Nat × Nat)) → Bool
  | [] => false
  | t :: ts => (s == t) || memFactSet s ts

def dedupFactSets : List (List (Nat × Nat)) → List (List (Nat × Nat))
  | [] => []
  | s :: ss =>
      let r := dedupFactSets ss
      if memFactSet s r then r else s :: r

def countCoddUniformCompletions (q : BinaryQuery) (D : UniformCoddTable) : Nat :=
  let nulls := dedupNullIds (collectNulls D.facts)
  let vals := allValuations D.dom nulls
  let rawSets := vals.map (fun v => canonicalFacts (applyFacts v D.facts))
  let satSets := rawSets.filter (satQuery q)
  (dedupFactSets satSets).length

/-! ### Prefix-Free Encoding & FPRAS Formulation -/

def encodeTerm : Term → List Bool
  | .const c => false :: encodeNatPF c
  | .null i => true :: encodeNatPF i

theorem prefixInj_encodeTerm : PrefixInj encodeTerm := by
  intro a b r₁ r₂ heq
  cases a with
  | const ca =>
      cases b with
      | const cb =>
          dsimp only [encodeTerm] at heq
          injection heq with _ htail
          obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF ca cb r₁ r₂ htail
          exact ⟨rfl, hr⟩
      | null _ =>
          dsimp only [encodeTerm] at heq
          cases heq
  | null ia =>
      cases b with
      | const _ =>
          dsimp only [encodeTerm] at heq
          cases heq
      | null ib =>
          dsimp only [encodeTerm] at heq
          injection heq with _ htail
          obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF ia ib r₁ r₂ htail
          exact ⟨rfl, hr⟩

def encodeCoddTable (D : UniformCoddTable) : List Bool :=
  encodeListPF (encodePairPF encodeTerm encodeTerm) D.facts ++ encodeListPF encodeNatPF D.dom

theorem prefixInj_encodeCoddTable : PrefixInj encodeCoddTable := by
  intro a b r₁ r₂ heq
  rcases a with ⟨fa, da⟩
  rcases b with ⟨fb, db⟩
  dsimp only [encodeCoddTable] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ :=
    prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeTerm prefixInj_encodeTerm)
      fa fb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF da db r₁ r₂ h1
  exact ⟨rfl, h2⟩

theorem encodeCoddTable_injective : Function.Injective encodeCoddTable := by
  intro a b heq
  have ha : encodeCoddTable a ++ [] = encodeCoddTable b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeCoddTable a b [] [] ha).1

def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      let sub := allBoolLists n
      sub.map (false :: ·) ++ sub.map (true :: ·)

theorem allBoolLists_length (n : Nat) : (allBoolLists n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [allBoolLists]
      rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
      omega

def isGoodFPRASCoin {qNum : Nat} (M : DetOutTM qNum) (D : UniformCoddTable)
    (query : BinaryQuery) (epsDenom steps : Nat) (coins : List Bool) : Bool :=
  match runDetOutSteps M (encodeCoddTable D ++ encodeNatPF epsDenom ++ coins) steps with
  | none => false
  | some out =>
      match decodeNatPF out with
      | some (approxNum, []) =>
          let exact := countCoddUniformCompletions query D
          decide ((epsDenom - 1) * exact ≤ approxNum ∧ approxNum ≤ (epsDenom + 1) * exact)
      | _ => false

def HasUniformCoddFPRAS (query : BinaryQuery) : Prop :=
  ∃ (qNum : Nat) (M : DetOutTM qNum) (c d cr dr : Nat),
    1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cr ∧ 1 ≤ dr ∧
    ∀ (D : UniformCoddTable), ValidUniformCodd D = true →
      ∀ (epsDenom : Nat), 2 ≤ epsDenom →
        let inpLen := (encodeCoddTable D).length + epsDenom + 1
        let steps := c * inpLen ^ d
        let randLen := cr * inpLen ^ dr
        let goodCount :=
          ((allBoolLists randLen).filter
            (isGoodFPRASCoin M D query epsDenom steps)).length
        3 * 2 ^ randLen ≤ 4 * goodCount

/--
**DB1033 (`arXiv:1912.11064v2` / `arXiv:2011.06330v2`, Section 6.2 & Section 8):**
Does there exist an FPRAS for `#Comp_u(q)` on uniform Codd tables for both base patterns
`q = R(x,x)` and `q = R(x,y)` (or does Proposition `prp:ucountcompls-Rxy-no-frpas`'s
non-approximability continue to hold over Codd tables)?
-/
def ExistsCoddUniformCompletionFPRAS : Prop :=
  HasUniformCoddFPRAS .rxx ∧ HasUniformCoddFPRAS .rxy

/-! ### Non-Vacuity Sanity Witnesses -/

private def sampleCodd1 : UniformCoddTable :=
  { facts := [(.null 0, .const 0), (.const 0, .null 1)]
    dom := [0, 1] }

/-- Sanity witness 1: `{R(⊥₀, 0), R(0, ⊥₁)}` over `{0, 1}` is a valid uniform Codd table with
`4` valuations yielding `4` distinct completions satisfying `R(x,y)` and `3` completions
satisfying `R(x,x)` (`{(0,1), (1,0)}` fails `R(x,x)`). -/
theorem db1033_sanity_set_completions :
    ValidUniformCodd sampleCodd1 = true ∧
    countCoddUniformCompletions .rxx sampleCodd1 = 3 ∧
    countCoddUniformCompletions .rxy sampleCodd1 = 4 :=
  ⟨rfl, rfl, rfl⟩

private def sampleCodd2 : UniformCoddTable :=
  { facts := [(.null 0, .null 1), (.const 1, .const 0), (.const 0, .const 1)]
    dom := [0, 1] }

/-- Sanity witness 2: unordered set completion semantics collapses valuations `(0,1)` and `(1,0)`
into existing constants `{R(1,0), R(0,1)}`, giving `3` completions from `4` valuations. -/
theorem db1033_sanity_duplicate_collapsing :
    ValidUniformCodd sampleCodd2 = true ∧
    countCoddUniformCompletions .rxy sampleCodd2 = 3 ∧
    countCoddUniformCompletions .rxx sampleCodd2 = 2 :=
  ⟨rfl, rfl, rfl⟩

private def nonCoddRepeatedNull : UniformCoddTable :=
  { facts := [(.null 0, .null 0)]
    dom := [0, 1] }

/-- Sanity witness 3: `ValidUniformCodd` rejects tables where a null occurs more than once. -/
theorem db1033_sanity_codd_rejects_dup_null :
    ValidUniformCodd nonCoddRepeatedNull = false :=
  rfl

end DriveCurated.Batch247.DB1033
