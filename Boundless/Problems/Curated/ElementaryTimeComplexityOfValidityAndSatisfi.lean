/-!
# SE1040 — Elementary-Time Complexity of Validity and Satisfiability for `ITLe`

Primary source:
  Joseph Boudou, Martín Diéguez, and David Fernández-Duque (2017),
  "A Decidable Intuitionistic Temporal Logic",
  CSL 2017 / arXiv:1704.02847v1 [math.LO] (April 2017), Section 2 & Section 7 ("Conclusion").
  URL: https://arxiv.org/abs/1704.02847

Related open problem on the same source:
  `B248ccf-SE1037` asks for a sound and complete finite schematic axiomatization of `ITLe`
  (`paper.tex` Section 7 L1159); `SE1040` is the distinct computational complexity question
  (`paper.tex` Section 7 L1156–1159) asking whether `ITLe` validity and satisfiability possess
  elementary-time decision procedures.

Verbatim open quote (`paper.tex` Section 7 L1156–1157):
  "Perhaps the most pressing is the complexity of validity and satisfiability: the decision
   procedure we have given is non-elementary, but there seems to be little reason to assume
   that this is optimal."

Immediately following sentence (`paper.tex` L1158–1159):
  "It may be possible to further `trim' the model $\model\Qfin$ to obtain one that is
   elementarily bounded."

Status confirmation:
  - Boudou, Diéguez, Fernández-Duque, and Kremer (2021), "Exploring the Jungle of Intuitionistic
    Temporal Logics", TPLP 21(4):459–492 (`arXiv:1912.12895v2`), and Cabalar, Diéguez,
    Fernández-Duque, Laferrière, and Schaub (`arXiv:2603.14692v1`, March 2026) leave the
    elementary-time complexity of `ITLe` validity and satisfiability open (known bounds lie between
    `PSpace`-hardness and the non-elementary finite-model procedure).

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 249 `Domain4_SoftwarePL.lean`'s dependence on the batch shared machine-model
    module (where `encodeNat` was unary and `encodeITLFormula` lacked an injectivity proof,
    and satisfiability was omitted despite not reducing directly by intuitionistic negation from `ITLeValid`).
  - Matches `B248ccf-SE1037`'s exact `ITLFormula` syntax and expanding-poset `ITLeModel`
    semantics `(W, ≤, S, V)` with forward confluence `w ≤ v → S w ≤ S v` and valuation
    monotonicity (`paper.tex` L224–260).
  - Encodes formulas canonically using binary prefix-free `encodeNatPF` (`encodeITLFormula`, proved
    prefix-injective in `prefixInj_encodeITLFormula`), and defines `InElementary` via a
    standalone deterministic Turing machine (`DetTM`) halting within `tower k (x.length + 2)`
    steps on every input (both YES and NO instances).
  - Sanity proofs verify `encodeITLFormula_injective`, `ITLeValid` / non-classical invalidity of
    excluded middle, and non-classical `ITLeSat` of `¬○p ∧ ¬○¬p` (`1704.02847v1` Lemma 2).
-/

namespace DriveCurated.Batch249.SE1040

/-! ### Standalone Deterministic Turing Machine Model -/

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

/-! ### Prefix-Free Binary Encodings -/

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

/-! ### Syntax, Semantics, and Canonical Binary Encoding of `ITLe` -/

inductive ITLFormula where
  | var : Nat → ITLFormula
  | bot : ITLFormula
  | and : ITLFormula → ITLFormula → ITLFormula
  | or : ITLFormula → ITLFormula → ITLFormula
  | imp : ITLFormula → ITLFormula → ITLFormula
  | next : ITLFormula → ITLFormula
  | eventually : ITLFormula → ITLFormula
  | always : ITLFormula → ITLFormula
  deriving DecidableEq, Repr

def ITLFormula.size : ITLFormula → Nat
  | .var _ => 1
  | .bot => 1
  | .and a b => 1 + a.size + b.size
  | .or a b => 1 + a.size + b.size
  | .imp a b => 1 + a.size + b.size
  | .next a => 1 + a.size
  | .eventually a => 1 + a.size
  | .always a => 1 + a.size

structure ITLeModel where
  W : Type
  nonempty : Nonempty W
  le : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ w u v, le w u → le u v → le w v
  le_antisymm : ∀ w v, le w v → le v w → w = v
  S : W → W
  forward_confluence : ∀ w v, le w v → le (S w) (S v)
  val : W → Nat → Prop
  val_monotone : ∀ w v p, le w v → val w p → val v p

def ITLeModel.iterS (M : ITLeModel) : Nat → M.W → M.W
  | 0, w => w
  | k + 1, w => M.S (M.iterS k w)

def ITLeModel.Sat (M : ITLeModel) (w : M.W) : ITLFormula → Prop
  | .var p => M.val w p
  | .bot => False
  | .and a b => M.Sat w a ∧ M.Sat w b
  | .or a b => M.Sat w a ∨ M.Sat w b
  | .imp a b => ∀ v, M.le w v → M.Sat v a → M.Sat v b
  | .next a => M.Sat (M.S w) a
  | .eventually a => ∃ k : Nat, M.Sat (M.iterS k w) a
  | .always a => ∀ k : Nat, M.Sat (M.iterS k w) a

def ITLeValid (phi : ITLFormula) : Prop :=
  ∀ (M : ITLeModel) (w : M.W), M.Sat w phi

def ITLeSat (phi : ITLFormula) : Prop :=
  ∃ (M : ITLeModel) (w : M.W), M.Sat w phi

def encodeITLFormula : ITLFormula → List Bool
  | .var p => false :: false :: false :: encodeNatPF p
  | .bot => [false, false, true]
  | .and a b => false :: true :: false :: (encodeITLFormula a ++ encodeITLFormula b)
  | .or a b => false :: true :: true :: (encodeITLFormula a ++ encodeITLFormula b)
  | .imp a b => true :: false :: false :: (encodeITLFormula a ++ encodeITLFormula b)
  | .next a => true :: false :: true :: encodeITLFormula a
  | .eventually a => true :: true :: false :: encodeITLFormula a
  | .always a => true :: true :: true :: encodeITLFormula a

def decodeITLFormulaFuel : Nat → List Bool → Option (ITLFormula × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: rest =>
      match decodeNatPF rest with
      | some (p, tail) => some (.var p, tail)
      | none => none
  | _ + 1, false :: false :: true :: rest => some (.bot, rest)
  | fuel + 1, false :: true :: false :: rest =>
      match decodeITLFormulaFuel fuel rest with
      | some (a, tail₁) =>
          match decodeITLFormulaFuel fuel tail₁ with
          | some (b, tail₂) => some (.and a b, tail₂)
          | none => none
      | none => none
  | fuel + 1, false :: true :: true :: rest =>
      match decodeITLFormulaFuel fuel rest with
      | some (a, tail₁) =>
          match decodeITLFormulaFuel fuel tail₁ with
          | some (b, tail₂) => some (.or a b, tail₂)
          | none => none
      | none => none
  | fuel + 1, true :: false :: false :: rest =>
      match decodeITLFormulaFuel fuel rest with
      | some (a, tail₁) =>
          match decodeITLFormulaFuel fuel tail₁ with
          | some (b, tail₂) => some (.imp a b, tail₂)
          | none => none
      | none => none
  | fuel + 1, true :: false :: true :: rest =>
      match decodeITLFormulaFuel fuel rest with
      | some (a, tail) => some (.next a, tail)
      | none => none
  | fuel + 1, true :: true :: false :: rest =>
      match decodeITLFormulaFuel fuel rest with
      | some (a, tail) => some (.eventually a, tail)
      | none => none
  | fuel + 1, true :: true :: true :: rest =>
      match decodeITLFormulaFuel fuel rest with
      | some (a, tail) => some (.always a, tail)
      | none => none
  | _ + 1, _ => none

theorem decodeITLFormulaFuel_encode (phi : ITLFormula) (fuel : Nat) (rest : List Bool)
    (hf : phi.size ≤ fuel) :
    decodeITLFormulaFuel fuel (encodeITLFormula phi ++ rest) = some (phi, rest) := by
  induction phi generalizing fuel rest with
  | var p =>
      cases fuel with
      | zero => dsimp only [ITLFormula.size] at hf; omega
      | succ _ =>
          simp only [encodeITLFormula, List.cons_append, decodeITLFormulaFuel,
            decodeNatPF_encodeNatPF]
  | bot =>
      cases fuel with
      | zero => dsimp only [ITLFormula.size] at hf; omega
      | succ _ => rfl
  | and a b iha ihb =>
      cases fuel with
      | zero => dsimp only [ITLFormula.size] at hf; omega
      | succ f =>
          dsimp only [ITLFormula.size] at hf
          have hfa : a.size ≤ f := by omega
          have hfb : b.size ≤ f := by omega
          simp only [encodeITLFormula, List.cons_append, List.append_assoc, decodeITLFormulaFuel,
            iha f _ hfa, ihb f _ hfb]
  | or a b iha ihb =>
      cases fuel with
      | zero => dsimp only [ITLFormula.size] at hf; omega
      | succ f =>
          dsimp only [ITLFormula.size] at hf
          have hfa : a.size ≤ f := by omega
          have hfb : b.size ≤ f := by omega
          simp only [encodeITLFormula, List.cons_append, List.append_assoc, decodeITLFormulaFuel,
            iha f _ hfa, ihb f _ hfb]
  | imp a b iha ihb =>
      cases fuel with
      | zero => dsimp only [ITLFormula.size] at hf; omega
      | succ f =>
          dsimp only [ITLFormula.size] at hf
          have hfa : a.size ≤ f := by omega
          have hfb : b.size ≤ f := by omega
          simp only [encodeITLFormula, List.cons_append, List.append_assoc, decodeITLFormulaFuel,
            iha f _ hfa, ihb f _ hfb]
  | next a iha =>
      cases fuel with
      | zero => dsimp only [ITLFormula.size] at hf; omega
      | succ f =>
          dsimp only [ITLFormula.size] at hf
          have hfa : a.size ≤ f := by omega
          simp only [encodeITLFormula, List.cons_append, decodeITLFormulaFuel, iha f _ hfa]
  | eventually a iha =>
      cases fuel with
      | zero => dsimp only [ITLFormula.size] at hf; omega
      | succ f =>
          dsimp only [ITLFormula.size] at hf
          have hfa : a.size ≤ f := by omega
          simp only [encodeITLFormula, List.cons_append, decodeITLFormulaFuel, iha f _ hfa]
  | always a iha =>
      cases fuel with
      | zero => dsimp only [ITLFormula.size] at hf; omega
      | succ f =>
          dsimp only [ITLFormula.size] at hf
          have hfa : a.size ≤ f := by omega
          simp only [encodeITLFormula, List.cons_append, decodeITLFormulaFuel, iha f _ hfa]

theorem prefixInj_encodeITLFormula : PrefixInj encodeITLFormula := by
  intro a b r₁ r₂ heq
  let fuel := a.size + b.size
  have ha : a.size ≤ fuel := by omega
  have hb : b.size ≤ fuel := by omega
  have hdec := congrArg (decodeITLFormulaFuel fuel) heq
  rw [decodeITLFormulaFuel_encode a fuel r₁ ha, decodeITLFormulaFuel_encode b fuel r₂ hb] at hdec
  injection hdec with hpair
  injection hpair with hform hrest
  exact ⟨hform, hrest⟩

theorem encodeITLFormula_injective : Function.Injective encodeITLFormula := by
  intro a b heq
  have ha : encodeITLFormula a ++ [] = encodeITLFormula b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeITLFormula a b [] [] ha).1

/-! ### Elementary Complexity Tower and Open Problem Statement -/

def tower : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => 2 ^ tower k n

def InElementary (P : ITLFormula → Prop) : Prop :=
  ∃ (q k : Nat) (M : DetTM q), ∀ phi : ITLFormula,
    let x := encodeITLFormula phi
    ∃ acc : Bool,
      runDetSteps M x (tower k (x.length + 2)) = some acc ∧
      (acc = true ↔ P phi)

/--
**SE1040 (`arXiv:1704.02847v1`, Section 7, "Conclusion"):**
Are the validity and satisfiability problems for `ITLe` decidable in deterministic
elementary time (`DTIME(tower k (n + 2))` for some fixed tower height `k`)?
-/
def ITLeElementaryDecidable : Prop :=
  InElementary ITLeValid ∧ InElementary ITLeSat

/-! ### Non-Vacuity Sanity Witnesses -/

private def boolLe (a b : Bool) : Bool := (!a) || b

private def twoWorldPoset : ITLeModel :=
  { W := Bool
    nonempty := ⟨false⟩
    le := fun a b => boolLe a b = true
    le_refl := fun a => by cases a <;> decide
    le_trans := fun a b c hab hbc => by
      cases a <;> cases b <;> cases c <;>
        first | exact rfl | exact absurd hab (by decide) | exact absurd hbc (by decide)
    le_antisymm := fun a b hab hba => by
      cases a <;> cases b <;>
        first | exact rfl | exact absurd hab (by decide) | exact absurd hba (by decide)
    S := fun b => b
    forward_confluence := fun _ _ h => h
    val := fun b _ => b = true
    val_monotone := fun a b _ hab ha => by
      cases a <;> cases b <;>
        first | exact rfl | exact absurd ha (by decide) | exact absurd hab (by decide) }

inductive ThreeWorld where
  | w | v | u
  deriving DecidableEq, Repr

private def threeLe : ThreeWorld → ThreeWorld → Bool
  | .w, .w => true
  | .v, .v => true
  | .v, .u => true
  | .u, .u => true
  | _, _ => false

private def threeStep : ThreeWorld → ThreeWorld
  | .w => .v
  | .v => .v
  | .u => .u

private def threeWorldLemma2Model : ITLeModel :=
  { W := ThreeWorld
    nonempty := ⟨.w⟩
    le := fun a b => threeLe a b = true
    le_refl := fun a => by cases a <;> rfl
    le_trans := fun a b c hab hbc => by
      cases a <;> cases b <;> cases c <;>
        first | exact rfl | exact absurd hab (by decide) | exact absurd hbc (by decide)
    le_antisymm := fun a b hab hba => by
      cases a <;> cases b <;>
        first | exact rfl | exact absurd hab (by decide) | exact absurd hba (by decide)
    S := threeStep
    forward_confluence := fun a b hab => by
      cases a <;> cases b <;>
        first | exact rfl | exact absurd hab (by decide)
    val := fun x _ => x = .u
    val_monotone := fun a b _ hab ha => by
      cases a <;> cases b <;>
        first | exact rfl | exact absurd ha (by decide) | exact absurd hab (by decide) }

/-- Sanity witness 1: `tower 2 1 = 4`, `p -> p` is valid, and excluded middle fails in `ITLe`. -/
theorem se1040_sanity_validity :
    tower 2 1 = 4 ∧
    ITLeValid (.imp (.var 0) (.var 0)) ∧
    ¬ ITLeValid (.or (.var 0) (.imp (.var 0) .bot)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro M w v _ hv
    exact hv
  · intro hvalid
    have h := hvalid twoWorldPoset false
    dsimp only [ITLeModel.Sat, twoWorldPoset] at h
    rcases h with h1 | h2
    · cases h1
    · exact h2 true rfl rfl

/-- Sanity witness 2 (`1704.02847v1` Lemma 2): `¬○p ∧ ¬○¬p` is satisfiable in `ITLe`
    even though it is classically unsatisfiable. -/
theorem se1040_sanity_nonclassical_sat :
    ITLeSat (.and (.imp (.next (.var 0)) .bot) (.imp (.next (.imp (.var 0) .bot)) .bot)) := by
  refine ⟨threeWorldLemma2Model, .w, ⟨?_, ?_⟩⟩
  · intro x hwx hnext
    cases x with
    | w =>
        dsimp only [ITLeModel.Sat, threeWorldLemma2Model, threeStep] at hnext
        cases hnext
    | v =>
        dsimp only [threeWorldLemma2Model, threeLe] at hwx
        cases hwx
    | u =>
        dsimp only [threeWorldLemma2Model, threeLe] at hwx
        cases hwx
  · intro x hwx hnext
    cases x with
    | w =>
        dsimp only [ITLeModel.Sat, threeWorldLemma2Model, threeStep] at hnext
        exact hnext .u rfl rfl
    | v =>
        dsimp only [threeWorldLemma2Model, threeLe] at hwx
        cases hwx
    | u =>
        dsimp only [threeWorldLemma2Model, threeLe] at hwx
        cases hwx

end DriveCurated.Batch249.SE1040
