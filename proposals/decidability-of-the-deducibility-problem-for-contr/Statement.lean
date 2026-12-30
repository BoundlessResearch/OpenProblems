/-!
# SE1105 — Decidability of the Deducibility Problem for Contraction-Free Substructural Logic BCI

Primary source:
  Hiromi Tanaka, "Tower-Complete Problems in Contraction-Free Substructural Logics",
  31st EACSL Annual Conference on Computer Science Logic (CSL 2023),
  LIPIcs Vol. 252, Article 34, pp. 34:1-34:19 (`10.4230/LIPIcs.CSL.2023.34` /
  `arXiv:2201.02496v3`), Section 2.1, Table 1, and Section 7 (p. 34:16).

Verbatim open quote (Section 7, p. 34:16):
  "The decidability of deducibility in BCI is a long-standing open problem."

Immediately following sentence (Section 7, p. 34:16):
  "However, one reviewer pointed out that the Ackermann-hardness of deducibility in BCI
   follows from the recent breakthrough by Czerwiński and Orlikowski [9], and Leroux [27],
   who independently proved that the reachability problem for VASSs is Ackermann-hard."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization of the `BCI` deducibility decision
    problem (`Problem (Deducibility in L)` in Section 2.1 of Tanaka 2023): given a finite
    list of non-logical axioms `Φ` and a target implicational formula `F`, determine whether
    the sequent `⊢ F` is provable in `BCI[Φ]` (the `{⊸}`-fragment of intuitionistic linear
    logic `ILL` without weakening or contraction, augmented with initial sequents `⊢ B` for
    each `B ∈ Φ`).
  - Uses a total deterministic single-tape Turing machine decidability predicate
    `DecidesLanguage` (replacing the batch version's uncomputable `TimeRecognized false T`
    bug) and a proved prefix-free injective binary encoding `encodeBCIInstance`.
  - Sanity proofs verify `encodeBCIInstance_injective`, positive derivations for combinator
    `I` (`[] ⊢ p₀ ⊸ p₀`) and modus ponens (`[p₀ ⊸ p₁, p₀] ⊢ p₁`), and an underivability
    proof `¬ BCIDeducible [p₁] p₀` via an atom-parity invariant over `BCI[Φ]`.
-/

namespace DriveCurated.Batch271.SE1105

/-! ## Total Deterministic Single-Tape Turing Machine Model -/

abbrev Language := List Bool → Prop

abbrev Cell := Option Bool

inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq

structure Tape where
  leftRev : List Cell
  head    : Cell
  right   : List Cell

def Tape.init (inp : List Bool) : Tape :=
  match inp with
  | []      => { leftRev := [], head := none,   right := [] }
  | b :: bs => { leftRev := [], head := some b, right := bs.map some }

def Tape.move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
    match t.leftRev with
    | []      => { leftRev := [], head := none, right := t.head :: t.right }
    | c :: cs => { leftRev := cs, head := c,    right := t.head :: t.right }
  | .right =>
    match t.right with
    | []      => { leftRev := t.head :: t.leftRev, head := none, right := [] }
    | c :: cs => { leftRev := t.head :: t.leftRev, head := c,    right := cs }

def Tape.writeMove (c : Cell) (d : Dir) (t : Tape) : Tape :=
  Tape.move d { leftRev := t.leftRev, head := c, right := t.right }

inductive DetAction (q : Nat) where
  | cont : Fin (q + 1) → Cell → Dir → DetAction q
  | halt : Bool → DetAction q

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDetAux {q : Nat} (M : DetTM q) : Nat → Fin (q + 1) → Tape → Option Bool
  | 0, _, _ => none
  | budget + 1, state, tape =>
    match M.step state tape.head with
    | .halt out => some out
    | .cont nextState writeCell dir =>
      runDetAux M budget nextState (Tape.writeMove writeCell dir tape)

def runDetSteps {q : Nat} (M : DetTM q) (inp : List Bool) (steps : Nat) : Option Bool :=
  runDetAux M steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init inp)

def DecidesLanguage (L : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q), ∀ x : List Bool,
    ∃ steps b, runDetSteps M x steps = some b ∧ (b = true ↔ L x)

/-! ## Prefix-Free Binary Encodings and Verified Injectivity -/

def PrefixInj {α : Type} (f : α → List Bool) : Prop :=
  ∀ x1 x2 s1 s2, f x1 ++ s1 = f x2 ++ s2 → x1 = x2 ∧ s1 = s2

theorem prefixInj_inj {α : Type} {f : α → List Bool} (hf : PrefixInj f)
    {x1 x2 : α} (h : f x1 = f x2) : x1 = x2 := by
  have h0 : f x1 ++ [] = f x2 ++ [] := by simpa using h
  exact (hf x1 x2 [] [] h0).1

def encodeNatAux : Nat → Nat → List Bool
  | 0, _ => [false]
  | _, 0 => [false]
  | fuel + 1, n + 1 =>
    true :: decide ((n + 1) % 2 = 1) :: encodeNatAux fuel ((n + 1) / 2)

def encodeNatPF (n : Nat) : List Bool :=
  encodeNatAux (n + 1) n

private theorem mod2_cases (k : Nat) : k % 2 = 0 ∨ k % 2 = 1 := by
  omega

private theorem prefixInj_encodeNatAux :
    ∀ f1 f2 n1 n2 s1 s2,
      n1 < f1 → n2 < f2 →
      encodeNatAux f1 n1 ++ s1 = encodeNatAux f2 n2 ++ s2 →
      n1 = n2 ∧ s1 = s2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n1 _ _ _ hn1 _ _
    omega
  | succ f1 ih =>
    intro f2 n1 n2 s1 s2 hn1 hn2 h
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases n1 with
      | zero =>
        cases n2 with
        | zero =>
          simp [encodeNatAux] at h
          exact ⟨rfl, h⟩
        | succ n2 =>
          simp [encodeNatAux] at h
      | succ n1 =>
        cases n2 with
        | zero =>
          simp [encodeNatAux] at h
        | succ n2 =>
          dsimp [encodeNatAux] at h
          injection h with _ h1
          injection h1 with hb htail
          have hsub := ih f2 ((n1 + 1) / 2) ((n2 + 1) / 2) s1 s2 (by omega) (by omega) htail
          have hm1 : (n1 + 1) % 2 = 0 ∨ (n1 + 1) % 2 = 1 := mod2_cases (n1 + 1)
          have hm2 : (n2 + 1) % 2 = 0 ∨ (n2 + 1) % 2 = 1 := mod2_cases (n2 + 1)
          have hmod : (n1 + 1) % 2 = (n2 + 1) % 2 := by
            cases hm1 with
            | inl h01 =>
              cases hm2 with
              | inl h02 => omega
              | inr h12 => simp [h01, h12] at hb
            | inr h11 =>
              cases hm2 with
              | inl h02 => simp [h11, h02] at hb
              | inr h12 => omega
          exact ⟨by omega, hsub.2⟩

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro n1 n2 s1 s2 h
  exact prefixInj_encodeNatAux (n1 + 1) (n2 + 1) n1 n2 s1 s2
    (Nat.lt_succ_self n1) (Nat.lt_succ_self n2) h

def encodeListPF {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (f x ++ encodeListPF f xs)

theorem prefixInj_encodeListPF {α : Type} {f : α → List Bool} (hf : PrefixInj f) :
    PrefixInj (encodeListPF f) := by
  intro xs1
  induction xs1 with
  | nil =>
    intro xs2 s1 s2 h
    cases xs2 with
    | nil =>
      simp [encodeListPF] at h
      exact ⟨rfl, h⟩
    | cons _ _ =>
      simp [encodeListPF] at h
  | cons x1 xs1 ih =>
    intro xs2 s1 s2 h
    cases xs2 with
    | nil =>
      simp [encodeListPF] at h
    | cons x2 xs2 =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      have hfst := hf x1 x2 (encodeListPF f xs1 ++ s1) (encodeListPF f xs2 ++ s2) h1
      have hrest := ih xs2 s1 s2 hfst.2
      exact ⟨by rw [hfst.1, hrest.1], hrest.2⟩

def encodePairPF {α β : Type} (f : α → List Bool) (g : β → List Bool) (p : α × β) : List Bool :=
  f p.1 ++ g p.2

theorem prefixInj_encodePairPF {α β : Type} {f : α → List Bool} {g : β → List Bool}
    (hf : PrefixInj f) (hg : PrefixInj g) : PrefixInj (encodePairPF f g) := by
  intro p1 p2 s1 s2 h
  cases p1 with
  | mk a1 b1 =>
    cases p2 with
    | mk a2 b2 =>
      dsimp [encodePairPF] at h
      rw [List.append_assoc, List.append_assoc] at h
      have h1 := hf a1 a2 (g b1 ++ s1) (g b2 ++ s2) h
      have h2 := hg b1 b2 s1 s2 h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

/-! ## Sequent Calculus for Deducibility in BCI (`BCI[Φ]`) -/

/-- Purely implicational formulas of BCI logic (`{⊸}`-fragment). -/
inductive BCIForm : Type
  | atom (v : Nat) : BCIForm
  | imp (a b : BCIForm) : BCIForm
  deriving DecidableEq, Repr

/-- Sequent calculus `BCI[Φ]` for the `{⊸}`-fragment of intuitionistic linear logic `ILL`
    (with exchange generated by head-swap and cyclic rotation, and non-logical initial
    sequents `⊢ B` for `B ∈ Φ`, without weakening or contraction). -/
inductive BCISeq (Φ : List BCIForm) : List BCIForm → BCIForm → Prop
  | init (A : BCIForm) : BCISeq Φ [A] A
  | ax {B : BCIForm} : B ∈ Φ → BCISeq Φ [] B
  | cut {Γ Δ : List BCIForm} {A C : BCIForm} :
      BCISeq Φ Γ A → BCISeq Φ (A :: Δ) C → BCISeq Φ (Γ ++ Δ) C
  | impL {Γ Δ : List BCIForm} {A B C : BCIForm} :
      BCISeq Φ Γ A → BCISeq Φ (B :: Δ) C → BCISeq Φ (BCIForm.imp A B :: (Γ ++ Δ)) C
  | impR {Γ : List BCIForm} {A B : BCIForm} :
      BCISeq Φ (A :: Γ) B → BCISeq Φ Γ (BCIForm.imp A B)
  | swap {A B : BCIForm} {Γ : List BCIForm} {C : BCIForm} :
      BCISeq Φ (A :: B :: Γ) C → BCISeq Φ (B :: A :: Γ) C
  | rot {A : BCIForm} {Γ : List BCIForm} {C : BCIForm} :
      BCISeq Φ (A :: Γ) C → BCISeq Φ (Γ ++ [A]) C

/-- Deducibility of formula `F` from non-logical axioms `Φ` in `BCI`: `⊢ F` in `BCI[Φ]`. -/
def BCIDeducible (Φ : List BCIForm) (F : BCIForm) : Prop :=
  BCISeq Φ [] F

def encodeBCIForm : BCIForm → List Bool
  | .atom v => false :: encodeNatPF v
  | .imp a b => true :: (encodeBCIForm a ++ encodeBCIForm b)

theorem prefixInj_encodeBCIForm : PrefixInj encodeBCIForm := by
  intro f1
  induction f1 with
  | atom v1 =>
    intro f2 s1 s2 h
    cases f2 with
    | atom v2 =>
      dsimp [encodeBCIForm] at h
      injection h with _ htail
      have h1 := prefixInj_encodeNatPF v1 v2 s1 s2 htail
      exact ⟨by rw [h1.1], h1.2⟩
    | imp _ _ =>
      simp [encodeBCIForm] at h
  | imp a1 b1 iha ihb =>
    intro f2 s1 s2 h
    cases f2 with
    | atom _ =>
      simp [encodeBCIForm] at h
    | imp a2 b2 =>
      dsimp [encodeBCIForm] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      have ha := iha a2 (encodeBCIForm b1 ++ s1) (encodeBCIForm b2 ++ s2) h1
      have hb := ihb b2 s1 s2 ha.2
      exact ⟨by rw [ha.1, hb.1], hb.2⟩

def encodeBCIInstance (Φ : List BCIForm) (F : BCIForm) : List Bool :=
  encodePairPF (encodeListPF encodeBCIForm) encodeBCIForm (Φ, F)

theorem encodeBCIInstance_injective {Φ1 Φ2 : List BCIForm} {F1 F2 : BCIForm}
    (h : encodeBCIInstance Φ1 F1 = encodeBCIInstance Φ2 F2) :
    Φ1 = Φ2 ∧ F1 = F2 := by
  have hpi := prefixInj_encodePairPF
    (prefixInj_encodeListPF prefixInj_encodeBCIForm) prefixInj_encodeBCIForm
  have hp := prefixInj_inj hpi h
  injection hp with hΦ hF
  exact ⟨hΦ, hF⟩

def BCIDeducibilityLang : Language :=
  fun x => ∃ (Φ : List BCIForm) (F : BCIForm),
    x = encodeBCIInstance Φ F ∧ BCIDeducible Φ F

/--
**Open Problem SE1105 (Tanaka, CSL 2023, Table 1 & Section 7):**
Is the deducibility problem for contraction-free substructural logic `BCI` decidable
by a total deterministic Turing machine?
-/
def SE1105_BCIDeducibilityDecidable : Prop :=
  DecidesLanguage BCIDeducibilityLang

/-! ## Sanity Theorems: Positive Derivations and Linear Atom-Parity Invariant -/

theorem sanity_bci_identity :
    BCIDeducible [] (BCIForm.imp (.atom 0) (.atom 0)) :=
  BCISeq.impR (BCISeq.init (.atom 0))

theorem sanity_bci_modus_ponens :
    BCIDeducible [.imp (.atom 0) (.atom 1), .atom 0] (.atom 1) := by
  have h1 : BCISeq [.imp (.atom 0) (.atom 1), .atom 0] [] (.imp (.atom 0) (.atom 1)) :=
    BCISeq.ax (by simp)
  have h2 : BCISeq [.imp (.atom 0) (.atom 1), .atom 0] [] (.atom 0) :=
    BCISeq.ax (by simp)
  have h3 : BCISeq [.imp (.atom 0) (.atom 1), .atom 0]
      [BCIForm.imp (.atom 0) (.atom 1), .atom 0] (.atom 1) :=
    BCISeq.impL (BCISeq.init (.atom 0)) (BCISeq.init (.atom 1))
  have h4 : BCISeq [.imp (.atom 0) (.atom 1), .atom 0] [.atom 0] (.atom 1) :=
    BCISeq.cut (Γ := []) (Δ := [.atom 0]) h1 h3
  exact BCISeq.cut (Γ := []) (Δ := []) h2 h4

def formParity0 : BCIForm → Bool
  | .atom v => v == 0
  | .imp a b => xor (formParity0 a) (formParity0 b)

def ctxParity0 : List BCIForm → Bool
  | [] => false
  | A :: Γ => xor (formParity0 A) (ctxParity0 Γ)

private theorem bool_xor_false_left (b : Bool) : xor false b = b := by
  cases b <;> rfl

private theorem bool_xor_false_right (b : Bool) : xor b false = b := by
  cases b <;> rfl

private theorem bool_xor_assoc3 (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_impL (pA pB cΔ pC : Bool)
    (h : xor pB cΔ = pC) : xor (xor pA pB) (xor pA cΔ) = pC := by
  cases pA <;> cases pB <;> cases cΔ <;> cases pC <;> simp_all

private theorem bool_xor_impR (pA cΓ pB : Bool)
    (h : xor pA cΓ = pB) : cΓ = xor pA pB := by
  cases pA <;> cases cΓ <;> cases pB <;> simp_all

private theorem bool_xor_swap (pA pB cΓ pC : Bool)
    (h : xor pA (xor pB cΓ) = pC) : xor pB (xor pA cΓ) = pC := by
  cases pA <;> cases pB <;> cases cΓ <;> cases pC <;> simp_all

private theorem bool_xor_rot (pA cΓ pC : Bool)
    (h : xor pA cΓ = pC) : xor cΓ (xor pA false) = pC := by
  cases pA <;> cases cΓ <;> cases pC <;> simp_all

theorem ctxParity0_append (Γ Δ : List BCIForm) :
    ctxParity0 (Γ ++ Δ) = xor (ctxParity0 Γ) (ctxParity0 Δ) := by
  induction Γ with
  | nil =>
    dsimp [ctxParity0]
    exact (bool_xor_false_left (ctxParity0 Δ)).symm
  | cons A Γ ih =>
    dsimp [ctxParity0]
    rw [ih]
    exact (bool_xor_assoc3 (formParity0 A) (ctxParity0 Γ) (ctxParity0 Δ)).symm

theorem bciSeq_parity0 {Φ : List BCIForm} (hΦ : ∀ B ∈ Φ, formParity0 B = false)
    {Γ : List BCIForm} {C : BCIForm} (h : BCISeq Φ Γ C) :
    ctxParity0 Γ = formParity0 C := by
  induction h with
  | init A =>
    dsimp [ctxParity0]
    exact bool_xor_false_right (formParity0 A)
  | ax hB =>
    dsimp [ctxParity0]
    exact (hΦ _ hB).symm
  | cut _ _ ih1 ih2 =>
    rw [ctxParity0_append, ih1]
    exact ih2
  | impL _ _ ih1 ih2 =>
    dsimp [ctxParity0, formParity0]
    dsimp [ctxParity0] at ih2
    rw [ctxParity0_append, ih1]
    exact bool_xor_impL _ _ _ _ ih2
  | impR _ ih =>
    dsimp [formParity0]
    dsimp [ctxParity0] at ih
    exact bool_xor_impR _ _ _ ih
  | swap _ ih =>
    dsimp [ctxParity0] at ih ⊢
    exact bool_xor_swap _ _ _ _ ih
  | rot _ ih =>
    rw [ctxParity0_append]
    dsimp [ctxParity0] at ih ⊢
    exact bool_xor_rot _ _ _ ih

theorem sanity_bci_not_deducible : ¬ BCIDeducible [.atom 1] (.atom 0) := by
  intro h
  have hΦ : ∀ B ∈ ([.atom 1] : List BCIForm), formParity0 B = false := by
    intro B hB
    simp at hB
    rw [hB]
    rfl
  have hp := bciSeq_parity0 hΦ h
  dsimp [ctxParity0, formParity0] at hp
  cases hp

end DriveCurated.Batch271.SE1105
