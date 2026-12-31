/-!
# SE1108 — Decidability of the Language Equational Theory of `KA{1^-, ∩}`

Primary source:
  Yoshiki Nakamura,
  "Finite Relational Semantics for Language Kleene Algebra with Complement",
  33rd EACSL Annual Conference on Computer Science Logic (CSL 2025),
  LIPIcs Vol. 326, Article 37, pp. 37:1–37:23.
  URL: https://drops.dagstuhl.de/storage/00lipics/lipics-vol326-csl2025/LIPIcs.CSL.2025.37/LIPIcs.CSL.2025.37.pdf
  Full version: https://hal.science/hal-04455882v2/document

Verbatim open quote (Section 7 "Conclusion and Future directions", p. 37:16; cf. Table 1 & Remark 6.11):
  "We leave open the decidability and complexity of the equational theory w.r.t.
   languages for KA{1-, ∩} (cf. Remark 6.11)."
  (where `1-` denotes `1^-`, the complement of the empty-word constant `{ε}`).

Immediately following sentence:
  "A natural interest is to consider variants or fragments of KA{-}, e.g., with
   reverse [3], with tests [29] (by considering guarded strings) or with (anti-)domain [13]."

Status confirmation (2025–2026):
  - Nakamura's extended version (HAL hal-04455882v2) and subsequent 2025–2026 papers on Kleene
    algebra with complement / nominal or relational fragments (arXiv:2411.16397v1,
    arXiv:2504.20415v1, arXiv:2512.22930v3 at FSCD 2026) do not settle the decidability of
    the language equational theory of `KA{1^-, ∩}`.

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Captures exact `KA{1^-, ∩}` syntax (CSL 2025 Sec. 2.1): variables, `0`, `1`, `1^-`, union `+`,
    concatenation `;`, Kleene star `*`, and intersection `∩`.
  - Captures exact language semantics `LANG = ⋃_X LANG_X` (CSL 2025 Sec. 2.2), quantifying over
    all alphabet types `Alpha : Type`, valuations `sigma : Nat → List Alpha → Prop`, and words
    `w : List Alpha`.
  - Encodes term pairs prefix-freely via binary `encodeKATerm` / `encodeKAEq` (proved injective in
    `encodeKAEq_injective`), and defines decidability via a standalone halting deterministic
    Turing machine (`TotalHaltingDecides`).
  - Sanity proofs verify `encodeKAEq_injective`, validity of `(1 ∩ 1^-) = 0` and `(x^* ∩ 1) = 1`,
    and invalidity of `1 = 1^-` and `1^- = 0`.
-/

namespace DriveCurated.Batch272.SE1108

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

/-- Total halting deterministic Turing machine decider: halts on every input string with a
    Boolean verdict matching membership in `L`. -/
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

/-! ### Syntax, Language Semantics (`LANG`), and Binary Encoding of `KA{1^-, ∩}` -/

/-- Terms of `KA{1^-, ∩}`: Kleene algebra extended with intersection (`inter`) and the complement
    of the empty-word constant (`oneComp`, denoting all nonempty words `X^+`). -/
inductive KA1CompInterTerm where
  | zero
  | one
  | oneComp
  | var (idx : Nat)
  | union (s t : KA1CompInterTerm)
  | concat (s t : KA1CompInterTerm)
  | star (s : KA1CompInterTerm)
  | inter (s t : KA1CompInterTerm)
  deriving DecidableEq, Repr

def KA1CompInterTerm.size : KA1CompInterTerm → Nat
  | .zero => 1
  | .one => 1
  | .oneComp => 1
  | .var _ => 1
  | .union s t => 1 + s.size + t.size
  | .concat s t => 1 + s.size + t.size
  | .star s => 1 + s.size
  | .inter s t => 1 + s.size + t.size

/-- Kleene star `L^*` over finite words `List Alpha`. -/
inductive LangStar {Alpha : Type} (L : List Alpha → Prop) : List Alpha → Prop where
  | nil : LangStar L []
  | cons (u v : List Alpha) : L u → LangStar L v → LangStar L (u ++ v)

/-- Standard language semantics in `LANG_Alpha` for `KA{1^-, ∩}` under variable valuation `sigma`. -/
def evalKALang {Alpha : Type} (sigma : Nat → List Alpha → Prop) :
    KA1CompInterTerm → List Alpha → Prop
  | .zero, _ => False
  | .one, w => w = []
  | .oneComp, w => w ≠ []
  | .var i, w => sigma i w
  | .union s t, w => evalKALang sigma s w ∨ evalKALang sigma t w
  | .concat s t, w => ∃ u v, w = u ++ v ∧ evalKALang sigma s u ∧ evalKALang sigma t v
  | .star s, w => LangStar (evalKALang sigma s) w
  | .inter s t, w => evalKALang sigma s w ∧ evalKALang sigma t w

/-- Equational validity `LANG |= s = t` across all alphabets `Alpha` and all valuations `sigma`. -/
def ValidKA1CompInterEq (s t : KA1CompInterTerm) : Prop :=
  ∀ (Alpha : Type) (sigma : Nat → List Alpha → Prop) (w : List Alpha),
    evalKALang sigma s w ↔ evalKALang sigma t w

def encodeKATerm : KA1CompInterTerm → List Bool
  | .var i => false :: false :: false :: encodeNatPF i
  | .zero => [false, false, true]
  | .one => [false, true, false]
  | .oneComp => [false, true, true]
  | .union s t => true :: false :: false :: (encodeKATerm s ++ encodeKATerm t)
  | .concat s t => true :: false :: true :: (encodeKATerm s ++ encodeKATerm t)
  | .star s => true :: true :: false :: encodeKATerm s
  | .inter s t => true :: true :: true :: (encodeKATerm s ++ encodeKATerm t)

def decodeKATermFuel : Nat → List Bool → Option (KA1CompInterTerm × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: rest =>
      match decodeNatPF rest with
      | some (i, tail) => some (.var i, tail)
      | none => none
  | _ + 1, false :: false :: true :: rest => some (.zero, rest)
  | _ + 1, false :: true :: false :: rest => some (.one, rest)
  | _ + 1, false :: true :: true :: rest => some (.oneComp, rest)
  | fuel + 1, true :: false :: false :: rest =>
      match decodeKATermFuel fuel rest with
      | some (s, tail₁) =>
          match decodeKATermFuel fuel tail₁ with
          | some (t, tail₂) => some (.union s t, tail₂)
          | none => none
      | none => none
  | fuel + 1, true :: false :: true :: rest =>
      match decodeKATermFuel fuel rest with
      | some (s, tail₁) =>
          match decodeKATermFuel fuel tail₁ with
          | some (t, tail₂) => some (.concat s t, tail₂)
          | none => none
      | none => none
  | fuel + 1, true :: true :: false :: rest =>
      match decodeKATermFuel fuel rest with
      | some (s, tail) => some (.star s, tail)
      | none => none
  | fuel + 1, true :: true :: true :: rest =>
      match decodeKATermFuel fuel rest with
      | some (s, tail₁) =>
          match decodeKATermFuel fuel tail₁ with
          | some (t, tail₂) => some (.inter s t, tail₂)
          | none => none
      | none => none
  | _ + 1, _ => none

theorem decodeKATermFuel_encode (term : KA1CompInterTerm) (fuel : Nat) (rest : List Bool)
    (hf : term.size ≤ fuel) :
    decodeKATermFuel fuel (encodeKATerm term ++ rest) = some (term, rest) := by
  induction term generalizing fuel rest with
  | var i =>
      cases fuel with
      | zero => dsimp only [KA1CompInterTerm.size] at hf; omega
      | succ _ =>
          simp only [encodeKATerm, List.cons_append, decodeKATermFuel, decodeNatPF_encodeNatPF]
  | zero =>
      cases fuel with
      | zero => dsimp only [KA1CompInterTerm.size] at hf; omega
      | succ _ => rfl
  | one =>
      cases fuel with
      | zero => dsimp only [KA1CompInterTerm.size] at hf; omega
      | succ _ => rfl
  | oneComp =>
      cases fuel with
      | zero => dsimp only [KA1CompInterTerm.size] at hf; omega
      | succ _ => rfl
  | union s t ihs iht =>
      cases fuel with
      | zero => dsimp only [KA1CompInterTerm.size] at hf; omega
      | succ f =>
          dsimp only [KA1CompInterTerm.size] at hf
          have hfs : s.size ≤ f := by omega
          have hft : t.size ≤ f := by omega
          simp only [encodeKATerm, List.cons_append, List.append_assoc, decodeKATermFuel,
            ihs f _ hfs, iht f _ hft]
  | concat s t ihs iht =>
      cases fuel with
      | zero => dsimp only [KA1CompInterTerm.size] at hf; omega
      | succ f =>
          dsimp only [KA1CompInterTerm.size] at hf
          have hfs : s.size ≤ f := by omega
          have hft : t.size ≤ f := by omega
          simp only [encodeKATerm, List.cons_append, List.append_assoc, decodeKATermFuel,
            ihs f _ hfs, iht f _ hft]
  | star s ihs =>
      cases fuel with
      | zero => dsimp only [KA1CompInterTerm.size] at hf; omega
      | succ f =>
          dsimp only [KA1CompInterTerm.size] at hf
          have hfs : s.size ≤ f := by omega
          simp only [encodeKATerm, List.cons_append, decodeKATermFuel, ihs f _ hfs]
  | inter s t ihs iht =>
      cases fuel with
      | zero => dsimp only [KA1CompInterTerm.size] at hf; omega
      | succ f =>
          dsimp only [KA1CompInterTerm.size] at hf
          have hfs : s.size ≤ f := by omega
          have hft : t.size ≤ f := by omega
          simp only [encodeKATerm, List.cons_append, List.append_assoc, decodeKATermFuel,
            ihs f _ hfs, iht f _ hft]

theorem prefixInj_encodeKATerm : PrefixInj encodeKATerm := by
  intro a b r₁ r₂ heq
  let fuel := a.size + b.size
  have ha : a.size ≤ fuel := by omega
  have hb : b.size ≤ fuel := by omega
  have hdec := congrArg (decodeKATermFuel fuel) heq
  rw [decodeKATermFuel_encode a fuel r₁ ha, decodeKATermFuel_encode b fuel r₂ hb] at hdec
  injection hdec with hpair
  injection hpair with hterm hrest
  exact ⟨hterm, hrest⟩

def encodeKAEq (s t : KA1CompInterTerm) : List Bool :=
  encodeKATerm s ++ encodeKATerm t

theorem encodeKAEq_injective :
    ∀ s₁ t₁ s₂ t₂ : KA1CompInterTerm,
      encodeKAEq s₁ t₁ = encodeKAEq s₂ t₂ → s₁ = s₂ ∧ t₁ = t₂ := by
  intro s₁ t₁ s₂ t₂ heq
  have h1 := prefixInj_encodeKATerm s₁ s₂ (encodeKATerm t₁) (encodeKATerm t₂) heq
  have ht : encodeKATerm t₁ ++ [] = encodeKATerm t₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact h1.2
  have h2 := prefixInj_encodeKATerm t₁ t₂ [] [] ht
  exact ⟨h1.1, h2.1⟩

/-- Binary decision language for the language equational theory of `KA{1^-, ∩}`. -/
def KA1CompInterEqLang : List Bool → Prop :=
  fun enc => ∃ s t : KA1CompInterTerm, enc = encodeKAEq s t ∧ ValidKA1CompInterEq s t

/--
**SE1108 (`LIPIcs.CSL.2025.37`, Section 7, p. 37:16):**
Is the equational theory with respect to languages (`LANG`) for `KA{1^-, ∩}` decidable by a
total halting deterministic Turing machine?
-/
def SE1108_KA1CompInterDecidable : Prop :=
  TotalHaltingDecides KA1CompInterEqLang

/-! ### Non-Vacuity Sanity Witnesses -/

theorem se1108_sanity_witness :
    ValidKA1CompInterEq (.inter .one .oneComp) .zero ∧
    ValidKA1CompInterEq (.inter (.star (.var 0)) .one) .one ∧
    ¬ ValidKA1CompInterEq .one .oneComp ∧
    ¬ ValidKA1CompInterEq .oneComp .zero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _
    constructor
    · intro ⟨h1, h2⟩; exact h2 h1
    · intro h; exact False.elim h
  · intro _ _ _
    constructor
    · intro ⟨_, h1⟩; exact h1
    · intro h1
      subst h1
      exact ⟨LangStar.nil, rfl⟩
  · intro h
    have hnil := (h Nat (fun _ _ => False) []).mp rfl
    exact hnil rfl
  · intro h
    have hne := (h Nat (fun _ _ => False) [0]).mp (fun hc => nomatch hc)
    exact hne

end DriveCurated.Batch272.SE1108
