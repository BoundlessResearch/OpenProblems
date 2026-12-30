/-!
# SE1036 — Decidability of Bisimulation for History-Deterministic VASS

Primary source:
  Wojciech Czerwiński and Łukasz Orlikowski (2025),
  "Language Equivalence is Undecidable in VASS with Restricted Nondeterminism",
  arXiv:2510.21514v1 [cs.FL, cs.LO] (October 2025), Section 2 & Section 4 ("Future research").
  URL: https://arxiv.org/abs/2510.21514

Verbatim open quote (`future.tex` L2–5):
  "On the other hand one can ask about decidability of bisimulation in one of the following cases:
   1. history-deterministic vs history-deterministic
   2. history-deterministic vs non-deterministic"

Immediately following sentence (`future.tex` L7):
  "Bisimulation is known to be undecidable in general \cite{jancar_first, jancar_second} and
   decidable if one of the VASS is deterministic\cite{jancar_first}."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes two serious defects in Batch 248 `Domain4_SoftwarePL.lean`:
    1. Batch `Domain4` placed `IsHistoryDeterministic` inside the recognized language of a total
       halting TM (`TotalHaltingDecides HDvsHDVASSBisimLang`), making the theorem *provably false*
       regardless of whether bisimulation is decidable, because deciding whether a 2-VASS is
       history-deterministic is itself undecidable (Bose, Purser, and Totzke, CONCUR 2023 /
       `arXiv:2305.01981`). Here both cases are modeled faithfully as *promise decidability*
       problems (`PromiseDecides`).
    2. Faithfully models `Bisimilar` as strong LTS bisimulation over the labeled configuration
       transition graph `(Q × ℕ^k, c₀, Step)` per `equivalence.tex` L112–126 and Jančar, while
       `IsHistoryDeterministic` follows the exact history-dependent resolver definition
       `(Q × ℕ^k × δ)* × (Q × ℕ^k) × Σ → δ` for the coverability language `L(V)` (`preliminaries.tex`
       L13–31).
  - Includes concrete prefix-free injective binary encoding (`encodeVASSPair`, proved injective
    in `encodeVASSPair_injective`), a proof `hd_vs_nd_implies_hd_vs_hd`, and verified YES/NO
    non-vacuity sanity witnesses (`se1036_sanity_yes`, `se1036_sanity_no`).
-/

namespace DriveCurated.Batch248.SE1036

/-! ### Standalone Deterministic Turing Machine Model and Promise Decidability -/

abbrev Language := List Bool → Prop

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

def PromiseDecides (P L : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q), ∀ x : List Bool, P x → ∃ steps : Nat,
    (L x → runDetSteps M x steps = some true) ∧
    (¬ L x → runDetSteps M x steps = some false)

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

def encodeIntPF : Int → List Bool
  | Int.ofNat n => false :: encodeNatPF n
  | Int.negSucc n => true :: encodeNatPF n

def decodeIntPF : List Bool → Option (Int × List Bool)
  | false :: rest =>
      match decodeNatPF rest with
      | some (n, tail) => some (Int.ofNat n, tail)
      | none => none
  | true :: rest =>
      match decodeNatPF rest with
      | some (n, tail) => some (Int.negSucc n, tail)
      | none => none
  | [] => none

theorem decodeIntPF_encodeIntPF (z : Int) (rest : List Bool) :
    decodeIntPF (encodeIntPF z ++ rest) = some (z, rest) := by
  cases z with
  | ofNat n =>
      have heq : encodeIntPF (Int.ofNat n) ++ rest = false :: (encodeNatPF n ++ rest) := rfl
      rw [heq, decodeIntPF, decodeNatPF_encodeNatPF]
  | negSucc n =>
      have heq : encodeIntPF (Int.negSucc n) ++ rest = true :: (encodeNatPF n ++ rest) := rfl
      rw [heq, decodeIntPF, decodeNatPF_encodeNatPF]

theorem prefixInj_encodeIntPF : PrefixInj encodeIntPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeIntPF h
  rw [decodeIntPF_encodeIntPF a r₁, decodeIntPF_encodeIntPF b r₂] at ha
  injection ha with hpair
  injection hpair with hz htail
  exact ⟨hz, htail⟩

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

/-! ### Vector Addition Systems with States (`k`-VASS) -/

structure FinalConfig where
  state : Nat
  vec : List Nat
  deriving DecidableEq, Repr

structure VASSTrans where
  src : Nat
  sym : Nat
  eff : List Int
  dst : Nat
  deriving DecidableEq, Repr

structure VASS where
  dim : Nat
  alphaSize : Nat
  numStates : Nat
  initState : Nat
  initCounters : List Nat
  finalConfigs : List FinalConfig
  transitions : List VASSTrans
  deriving DecidableEq, Repr

def allBool : List Bool → Bool
  | [] => true
  | b :: bs => b && allBool bs

def validVASS (V : VASS) : Bool :=
  decide (1 ≤ V.dim) &&
  decide (1 ≤ V.alphaSize) &&
  decide (1 ≤ V.numStates) &&
  decide (V.initState < V.numStates) &&
  decide (V.initCounters.length = V.dim) &&
  allBool (V.finalConfigs.map (fun fc =>
    decide (fc.state < V.numStates) && decide (fc.vec.length = V.dim))) &&
  allBool (V.transitions.map (fun t =>
    decide (t.src < V.numStates) &&
    decide (t.sym < V.alphaSize) &&
    decide (t.eff.length = V.dim) &&
    decide (t.dst < V.numStates)))

abbrev VASSConfig := Nat × List Nat

def ValidConfig (V : VASS) (c : VASSConfig) : Prop :=
  c.1 < V.numStates ∧ c.2.length = V.dim

def applyEff : List Nat → List Int → Option (List Nat)
  | [], [] => some []
  | u :: us, e :: es =>
      let z : Int := (u : Int) + e
      if 0 ≤ z then
        match applyEff us es with
        | some us' => some (z.toNat :: us')
        | none => none
      else none
  | _, _ => none

def applyTrans (c : VASSConfig) (t : VASSTrans) : Option VASSConfig :=
  if c.1 = t.src then
    match applyEff c.2 t.eff with
    | some u' => some (t.dst, u')
    | none => none
  else none

def Step (V : VASS) (c : VASSConfig) (a : Nat) (c' : VASSConfig) : Prop :=
  ValidConfig V c ∧ ValidConfig V c' ∧ a < V.alphaSize ∧
  ∃ t ∈ V.transitions, t.sym = a ∧ applyTrans c t = some c'

inductive Run (V : VASS) : VASSConfig → List Nat → VASSConfig → Prop where
  | nil (c : VASSConfig) : Run V c [] c
  | cons {c₁ c₂ c₃ : VASSConfig} {a : Nat} {w : List Nat} :
      Step V c₁ a c₂ → Run V c₂ w c₃ → Run V c₁ (a :: w) c₃

def listLe : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x ≤ y) && listLe xs ys
  | _, _ => false

def Accepting (V : VASS) (c : VASSConfig) : Prop :=
  ValidConfig V c ∧ ∃ fc ∈ V.finalConfigs, fc.state = c.1 ∧ listLe fc.vec c.2 = true

def InLang (V : VASS) (w : List Nat) : Prop :=
  ∃ c : VASSConfig, Run V (V.initState, V.initCounters) w c ∧ Accepting V c

abbrev Resolver := List (VASSConfig × VASSTrans) → VASSConfig → Nat → VASSTrans

def memTrans (t : VASSTrans) : List VASSTrans → Bool
  | [] => false
  | x :: xs => (t == x) || memTrans t xs

def runWithResolver (V : VASS) (r : Resolver) :
    List (VASSConfig × VASSTrans) → VASSConfig → List Nat → Option VASSConfig
  | _, c, [] => some c
  | hist, c, a :: ws =>
      let t := r hist c a
      if memTrans t V.transitions && (t.sym == a) then
        match applyTrans c t with
        | some c' => runWithResolver V r (hist ++ [(c, t)]) c' ws
        | none => none
      else none

def IsHistoryDeterministic (V : VASS) : Prop :=
  ∃ r : Resolver, ∀ w : List Nat, InLang V w →
    ∃ c : VASSConfig, runWithResolver V r [] (V.initState, V.initCounters) w = some c ∧
      Accepting V c

def Bisimilar (V₁ V₂ : VASS) : Prop :=
  ∃ R : VASSConfig → VASSConfig → Prop,
    R (V₁.initState, V₁.initCounters) (V₂.initState, V₂.initCounters) ∧
    ∀ c₁ c₂, R c₁ c₂ →
      (Accepting V₁ c₁ ↔ Accepting V₂ c₂) ∧
      (∀ a c₁', Step V₁ c₁ a c₁' → ∃ c₂', Step V₂ c₂ a c₂' ∧ R c₁' c₂') ∧
      (∀ a c₂', Step V₂ c₂ a c₂' → ∃ c₁', Step V₁ c₁ a c₁' ∧ R c₁' c₂')

/-! ### Prefix-Free Encoding of VASS Pairs and Injectivity -/

def encodeFinalConfig (fc : FinalConfig) : List Bool :=
  encodeNatPF fc.state ++ encodeListPF encodeNatPF fc.vec

theorem prefixInj_encodeFinalConfig : PrefixInj encodeFinalConfig := by
  intro a b r₁ r₂ heq
  rcases a with ⟨sa, va⟩
  rcases b with ⟨sb, vb⟩
  dsimp only [encodeFinalConfig] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF sa sb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF va vb r₁ r₂ h1
  exact ⟨rfl, h2⟩

def encodeVASSTrans (t : VASSTrans) : List Bool :=
  encodeNatPF t.src ++ encodeNatPF t.sym ++ encodeListPF encodeIntPF t.eff ++ encodeNatPF t.dst

theorem prefixInj_encodeVASSTrans : PrefixInj encodeVASSTrans := by
  intro a b r₁ r₂ heq
  rcases a with ⟨sa, ya, ea, da⟩
  rcases b with ⟨sb, yb, eb, db⟩
  dsimp only [encodeVASSTrans] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF sa sb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF ya yb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeListPF prefixInj_encodeIntPF ea eb _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeNatPF da db r₁ r₂ h3
  exact ⟨rfl, h4⟩

def encodeVASS (V : VASS) : List Bool :=
  encodeNatPF V.dim ++
  encodeNatPF V.alphaSize ++
  encodeNatPF V.numStates ++
  encodeNatPF V.initState ++
  encodeListPF encodeNatPF V.initCounters ++
  encodeListPF encodeFinalConfig V.finalConfigs ++
  encodeListPF encodeVASSTrans V.transitions

theorem prefixInj_encodeVASS : PrefixInj encodeVASS := by
  intro a b r₁ r₂ heq
  rcases a with ⟨da, aa, na, ia, ca, fa, ta⟩
  rcases b with ⟨db, ab, nb, ib, cb, fb, tb⟩
  dsimp only [encodeVASS] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF da db _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF aa ab _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeNatPF na nb _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeNatPF ia ib _ _ h3
  obtain ⟨rfl, h5⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF ca cb _ _ h4
  obtain ⟨rfl, h6⟩ := prefixInj_encodeListPF prefixInj_encodeFinalConfig fa fb _ _ h5
  obtain ⟨rfl, h7⟩ := prefixInj_encodeListPF prefixInj_encodeVASSTrans ta tb r₁ r₂ h6
  exact ⟨rfl, h7⟩

def encodeVASSPair (V₁ V₂ : VASS) : List Bool :=
  encodeVASS V₁ ++ encodeVASS V₂

theorem encodeVASSPair_injective :
    ∀ A₁ A₂ B₁ B₂, encodeVASSPair A₁ A₂ = encodeVASSPair B₁ B₂ → A₁ = B₁ ∧ A₂ = B₂ := by
  intro A₁ A₂ B₁ B₂ heq
  have heq' : encodeVASSPair A₁ A₂ ++ [] = encodeVASSPair B₁ B₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  dsimp only [encodeVASSPair] at heq'
  rw [List.append_assoc, List.append_assoc] at heq'
  obtain ⟨rfl, hrest⟩ := prefixInj_encodeVASS A₁ B₁ _ _ heq'
  obtain ⟨rfl, _⟩ := prefixInj_encodeVASS A₂ B₂ [] [] hrest
  exact ⟨rfl, rfl⟩

/-! ### Promise Decidability Problems (Cases 1 and 2) -/

def CompatibleVASS (V₁ V₂ : VASS) : Prop :=
  validVASS V₁ = true ∧ validVASS V₂ = true ∧ V₁.dim = V₂.dim ∧ V₁.alphaSize = V₂.alphaSize

def HDvsHDPromise : Language :=
  fun x => ∃ V₁ V₂, CompatibleVASS V₁ V₂ ∧ IsHistoryDeterministic V₁ ∧ IsHistoryDeterministic V₂ ∧
    encodeVASSPair V₁ V₂ = x

def HDvsNDPromise : Language :=
  fun x => ∃ V₁ V₂, CompatibleVASS V₁ V₂ ∧ IsHistoryDeterministic V₁ ∧
    encodeVASSPair V₁ V₂ = x

def BisimilarVASSPairLang : Language :=
  fun x => ∃ V₁ V₂, CompatibleVASS V₁ V₂ ∧ encodeVASSPair V₁ V₂ = x ∧ Bisimilar V₁ V₂

def HDvsHDBisimDecidable : Prop :=
  PromiseDecides HDvsHDPromise BisimilarVASSPairLang

def HDvsNDBisimDecidable : Prop :=
  PromiseDecides HDvsNDPromise BisimilarVASSPairLang

/--
**SE1036 (`arXiv:2510.21514v1`, Section 4 "Future research"):**
Is bisimulation decidable for VASS in the two remaining open regimes:
(1) history-deterministic vs. history-deterministic, and
(2) history-deterministic vs. general nondeterministic?
-/
def BisimulationDecidable : Prop :=
  HDvsHDBisimDecidable ∧ HDvsNDBisimDecidable

theorem hd_vs_nd_implies_hd_vs_hd : HDvsNDBisimDecidable → HDvsHDBisimDecidable := by
  intro ⟨q, M, hdec⟩
  refine ⟨q, M, ?_⟩
  intro x ⟨V₁, V₂, hc, h1, _, hx⟩
  exact hdec x ⟨V₁, V₂, hc, h1, hx⟩

/-! ### Non-Vacuity Sanity Witnesses -/

private def loopTrans : VASSTrans := { src := 0, sym := 0, eff := [0], dst := 0 }

private def vLoop : VASS :=
  { dim := 1
    alphaSize := 1
    numStates := 1
    initState := 0
    initCounters := [0]
    finalConfigs := [{ state := 0, vec := [0] }]
    transitions := [loopTrans] }

private def vDead : VASS :=
  { dim := 1
    alphaSize := 1
    numStates := 1
    initState := 0
    initCounters := [0]
    finalConfigs := []
    transitions := [] }

private theorem applyTrans_loopTrans :
    applyTrans (0, [0]) loopTrans = some (0, [0]) := by
  simp [applyTrans, loopTrans, applyEff]

private theorem vLoop_hd : IsHistoryDeterministic vLoop := by
  let r : Resolver := fun _ _ _ => loopTrans
  refine ⟨r, ?_⟩
  intro w ⟨cFin, hrun, _⟩
  have heq : ∀ (w' : List Nat) (hist : List (VASSConfig × VASSTrans)) (cF : VASSConfig),
      Run vLoop (0, [0]) w' cF →
      runWithResolver vLoop r hist (0, [0]) w' = some (0, [0]) := by
    intro w'
    induction w' with
    | nil =>
        intro hist cF _
        rfl
    | cons a ws ih =>
        intro hist cF hr
        match hr with
        | .cons (c₂ := c₂) hstep hrest =>
            have ha0 : a = 0 := by
              rcases hstep with ⟨_, _, ha, _⟩
              dsimp only [vLoop] at ha
              omega
            subst ha0
            have hc2 : c₂ = (0, [0]) := by
              rcases hstep with ⟨_, _, _, t, ht, _, happ⟩
              have ht' : t = loopTrans := by
                dsimp only [vLoop] at ht
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                exact ht
              subst ht'
              change applyTrans (0, [0]) loopTrans = some c₂ at happ
              rw [applyTrans_loopTrans] at happ
              injection happ with hcfg
              exact hcfg.symm
            rw [hc2] at hrest
            have hm : memTrans loopTrans vLoop.transitions = true := by
              dsimp only [memTrans, vLoop]
              rw [beq_self_eq_true, Bool.true_or]
            have hs : (loopTrans.sym == 0) = true := rfl
            change (if memTrans loopTrans vLoop.transitions && (loopTrans.sym == 0) then
              match applyTrans (0, [0]) loopTrans with
              | some c' => runWithResolver vLoop r (hist ++ [((0, [0]), loopTrans)]) c' ws
              | none => none else none) = some (0, [0])
            rw [hm, hs, applyTrans_loopTrans]
            dsimp only
            exact ih (hist ++ [((0, [0]), loopTrans)]) cF hrest
  refine ⟨(0, [0]), heq w [] cFin hrun, ?_⟩
  refine ⟨⟨by decide, rfl⟩, { state := 0, vec := [0] }, ?_, rfl, rfl⟩
  simp [vLoop]

private theorem vDead_hd : IsHistoryDeterministic vDead := by
  refine ⟨fun _ _ _ => loopTrans, ?_⟩
  intro w ⟨_, _, _, fc, hfc, _⟩
  dsimp only [vDead] at hfc
  cases hfc

/-- Sanity witness 1 (YES): `vLoop` is valid, history-deterministic, and bisimilar to itself. -/
theorem se1036_sanity_yes :
    CompatibleVASS vLoop vLoop ∧ IsHistoryDeterministic vLoop ∧ Bisimilar vLoop vLoop := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, vLoop_hd, fun c₁ c₂ => c₁ = c₂, rfl, ?_⟩
  intro c₁ c₂ h
  subst h
  refine ⟨Iff.rfl, ?_, ?_⟩
  · intro a c' hs; exact ⟨c', hs, rfl⟩
  · intro a c' hs; exact ⟨c', hs, rfl⟩

/-- Sanity witness 2 (NO): `vLoop` and `vDead` are both valid and HD, yet NOT bisimilar. -/
theorem se1036_sanity_no :
    CompatibleVASS vLoop vDead ∧ IsHistoryDeterministic vLoop ∧ IsHistoryDeterministic vDead ∧
    ¬ Bisimilar vLoop vDead := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, vLoop_hd, vDead_hd, ?_⟩
  rintro ⟨R, hinit, hstep⟩
  have hsLoop : Step vLoop (0, [0]) 0 (0, [0]) :=
    ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, by decide, loopTrans, by simp [vLoop], rfl, applyTrans_loopTrans⟩
  obtain ⟨c₂', hsDead, _⟩ := (hstep (0, [0]) (0, [0]) hinit).2.1 0 (0, [0]) hsLoop
  rcases hsDead with ⟨_, _, _, t, ht, _⟩
  dsimp only [vDead] at ht
  cases ht

end DriveCurated.Batch248.SE1036
