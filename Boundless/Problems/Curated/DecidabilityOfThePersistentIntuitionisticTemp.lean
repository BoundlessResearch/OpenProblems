/-!
# SE1109 — Decidability of the Persistent Intuitionistic Temporal Logic `ITLp`

Primary source:
  Joseph Boudou, Martín Diéguez, and David Fernández-Duque,
  "A Decidable Intuitionistic Temporal Logic",
  26th EACSL Annual Conference on Computer Science Logic (CSL 2017),
  LIPIcs Vol. 82, Article 14, pp. 14:1–14:17, Section 3.2 ("Persistent frames", p. 14:7).
  URL: https://drops.dagstuhl.de/storage/00lipics/lipics-vol082-csl2017/LIPIcs.CSL.2017.14/LIPIcs.CSL.2017.14.pdf
  Preprint: https://arxiv.org/abs/1704.02847

Verbatim open quote (Section 3.2, p. 14:7, immediately following Theorem 12):
  "Whether ITLp is decidable remains open."

Immediately following text (heading & Section 4, p. 14:8):
  "4 Combinatorics of intuitionistic models
   In this section we introduce some combinatorial tools we will need in order to prove
   that ITLe has the strong finite model property, and hence is decidable."

Status confirmation (2017–2026):
  - Boudou, Diéguez, Fernández-Duque, and Kremer (TPLP 2021, `arXiv:1912.12895v2`) and
    Cabalar, Diéguez, Fernández-Duque, Laferrière, and Schaub (`arXiv:2603.14692v1`, March 2026)
    prove that `ITLp` does not have the finite model property (Theorem 12) and its consistency
    cannot be reduced to `LTL`, leaving decidability of `ITLp` open in Section 7 ("Future Work").

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch `Domain4_SoftwarePL.lean`: replaces `MachineModel` (`TimeRecognized false` and unary
    `encodeNatList`) with standalone `DetTM` + `TotalHaltingDecides` and prefix-free binary
    `encodeITLFormula` (proved injective in `encodeITLFormula_injective`), and upgrades
    `PersistentFrame` from a preorder to a genuine nonempty poset `(W, ≤)` with `le_antisymm`
    matching CSL 2017 Definition 9 alongside forward and backward confluence.
  - Sanity proofs verify `encodeITLFormula_injective`, validity of the persistence principle
    `(Next p → Next q) → Next (p → q)`, and failure of excluded middle `p ∨ ¬p` in `ITLp`.
-/

namespace DriveCurated.Batch272.SE1109

/-! ### Standalone Deterministic Turing Machine Model -/

abbrev Cell := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left  : List Cell
  head  : Cell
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

/-- Total halting deterministic Turing machine decider. -/
def TotalHaltingDecides (L : List Bool → Prop) : Prop :=
  ∃ (q : Nat) (M : DetTM q), ∀ x : List Bool,
    ∃ (fuel : Nat) (acc : Bool),
      runDetSteps M x fuel = some acc ∧ (acc = true ↔ L x)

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

/-! ### Syntax, Persistent Model Semantics (`ITLp`), and Binary Encoding -/

inductive ITLFormula where
  | var        : Nat → ITLFormula
  | bot        : ITLFormula
  | and        : ITLFormula → ITLFormula → ITLFormula
  | or         : ITLFormula → ITLFormula → ITLFormula
  | imp        : ITLFormula → ITLFormula → ITLFormula
  | next       : ITLFormula → ITLFormula
  | eventually : ITLFormula → ITLFormula
  | always     : ITLFormula → ITLFormula
  deriving DecidableEq, Repr

def ITLFormula.size : ITLFormula → Nat
  | .var _       => 1
  | .bot         => 1
  | .and a b     => 1 + a.size + b.size
  | .or a b      => 1 + a.size + b.size
  | .imp a b     => 1 + a.size + b.size
  | .next a      => 1 + a.size
  | .eventually a => 1 + a.size
  | .always a    => 1 + a.size

/-- Persistent intuitionistic temporal model `(W, ≤, S, V)` (`LIPIcs.CSL.2017.14`, Def. 9):
    `(W, ≤)` is a nonempty poset (`le_refl`, `le_trans`, `le_antisymm`), `S` is both forward
    confluent and backward confluent (`le (S w) u → ∃ v, le w v ∧ S v = u`), and `val` is
    upward monotone under `≤`. -/
structure ITLpModel where
  W                  : Type
  nonempty           : Nonempty W
  le                 : W → W → Prop
  le_refl            : ∀ w, le w w
  le_trans           : ∀ w u v, le w u → le u v → le w v
  le_antisymm        : ∀ w v, le w v → le v w → w = v
  S                  : W → W
  forward_confluent  : ∀ w v, le w v → le (S w) (S v)
  backward_confluent : ∀ w u, le (S w) u → ∃ v, le w v ∧ S v = u
  val                : W → Nat → Prop
  val_monotone       : ∀ w v p, le w v → val w p → val v p

def ITLpModel.iterS (M : ITLpModel) : Nat → M.W → M.W
  | 0, w     => w
  | k + 1, w => M.S (M.iterS k w)

def ITLpModel.Sat (M : ITLpModel) (w : M.W) : ITLFormula → Prop
  | .var p        => M.val w p
  | .bot          => False
  | .and a b      => M.Sat w a ∧ M.Sat w b
  | .or a b       => M.Sat w a ∨ M.Sat w b
  | .imp a b      => ∀ v, M.le w v → M.Sat v a → M.Sat v b
  | .next a       => M.Sat (M.S w) a
  | .eventually a => ∃ k : Nat, M.Sat (M.iterS k w) a
  | .always a     => ∀ k : Nat, M.Sat (M.iterS k w) a

/-- Validity in `ITLp`: truth at every world of every persistent intuitionistic temporal model. -/
def ITLpValid (phi : ITLFormula) : Prop :=
  ∀ (M : ITLpModel) (w : M.W), M.Sat w phi

def encodeITLFormula : ITLFormula → List Bool
  | .var p        => false :: false :: false :: encodeNatPF p
  | .bot          => [false, false, true]
  | .and a b      => false :: true :: false :: (encodeITLFormula a ++ encodeITLFormula b)
  | .or a b       => false :: true :: true :: (encodeITLFormula a ++ encodeITLFormula b)
  | .imp a b      => true :: false :: false :: (encodeITLFormula a ++ encodeITLFormula b)
  | .next a       => true :: false :: true :: encodeITLFormula a
  | .eventually a => true :: true :: false :: encodeITLFormula a
  | .always a     => true :: true :: true :: encodeITLFormula a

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

theorem encodeITLFormula_injective :
    ∀ a b : ITLFormula, encodeITLFormula a = encodeITLFormula b → a = b := by
  intro a b heq
  have ha : encodeITLFormula a ++ [] = encodeITLFormula b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeITLFormula a b [] [] ha).1

/-- Binary decision language of valid `ITLp` formulas. -/
def ITLpValidLang : List Bool → Prop :=
  fun enc => ∃ phi : ITLFormula, enc = encodeITLFormula phi ∧ ITLpValid phi

/--
**SE1109 (`LIPIcs.CSL.2017.14`, Section 3.2, p. 14:7):**
Is the persistent intuitionistic temporal logic `ITLp` decidable by a total halting
deterministic Turing machine?
-/
def SE1109_ITLpDecidable : Prop :=
  TotalHaltingDecides ITLpValidLang

/-! ### Non-Vacuity Sanity Witnesses -/

private def boolLe (a b : Bool) : Bool := (!a) || b

private def twoWorldPersistentPoset : ITLpModel where
  W := Bool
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
  forward_confluent := fun _ _ h => h
  backward_confluent := fun _ u h => ⟨u, h, rfl⟩
  val := fun b _ => b = true
  val_monotone := fun a b _ hab ha => by
    cases a <;> cases b <;>
      first | exact rfl | exact absurd ha (by decide) | exact absurd hab (by decide)

/-- Sanity witness: backward confluence validates `(○p → ○q) → ○(p → q)` in `ITLp`,
    while excluded middle `p ∨ (p → ⊥)` fails on `twoWorldPersistentPoset`. -/
theorem se1109_sanity_witness :
    ITLpValid (.imp (.imp (.next (.var 0)) (.next (.var 1)))
                    (.next (.imp (.var 0) (.var 1)))) ∧
    ¬ ITLpValid (.or (.var 0) (.imp (.var 0) .bot)) := by
  refine ⟨?_, ?_⟩
  · intro M w v _ h_imp u hSu hp
    rcases M.backward_confluent v u hSu with ⟨z, hvz, hSz⟩
    have hpz : M.Sat z (.next (.var 0)) := by
      dsimp only [ITLpModel.Sat]
      rw [hSz]
      exact hp
    have hqz := h_imp z hvz hpz
    dsimp only [ITLpModel.Sat] at hqz ⊢
    rw [← hSz]
    exact hqz
  · intro hvalid
    have h := hvalid twoWorldPersistentPoset false
    dsimp only [ITLpModel.Sat, twoWorldPersistentPoset] at h
    rcases h with h1 | h2
    · cases h1
    · exact h2 true rfl rfl

end DriveCurated.Batch272.SE1109
