import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# SE954: EXPSPACE Membership of Structural Liveness for General Petri Nets

Primary source:
  Petr Jančar, Jérôme Leroux, and Jiří Valůšek,
  "Structural Liveness of Conservative Petri Nets",
  FoSSaCS 2025 / Logical Methods in Computer Science Vol. 22, Issue 4 (October 2026), 4:1–4:47,
  arXiv:2503.11590v4 [cs.LO], Abstract, Section 1, and Section 2.
  URL: https://arxiv.org/abs/2503.11590

Verbatim open quote (Abstract):
  "This implies the EXPSPACE-completeness of structural liveness for conservative Petri nets.
  The result also applies to structurally bounded Petri nets, whereas the complexity of the
  general case remains open."

Introduction (Section 1):
  "While structural boundedness is easily shown to be in PTIME (and is thus substantially easier
  than boundedness), structural liveness is only known to be EXPSPACE-hard and decidable [JP19].
  In fact, the decidability result can be strengthened by recent results on the home-space problem
  [JL23, JL24], which readily imply an Ackermannian upper bound for structural liveness as well;
  nevertheless, the large complexity gap still calls for clarification."

Formalization notes:
  - Standalone deterministic one-tape Turing machine (`TM`, `runWithTrace`, `InEXPSPACE`) over
    binary strings `List Bool`. `runWithTrace` tracks the maximum tape footprint
    `t.left.length + 1 + t.right.length` across every visited configuration up to halting;
    `InEXPSPACE` requires halting on every input `x` using at most `2 ^ (c * (x.length + 1) ^ d)`
    tape cells (with no bound on execution steps, separating space from time).
  - `PetriNet`, `Enabled`, `Fires`, `Reachable`, `IsLive`, and `IsStructurallyLive` formalize
    Section 2 (`arXiv:2503.11590v4` §2): a Petri net is structurally live iff there exists an
    initial marking `M₀` such that for every reachable marking `M` and every transition `t`,
    some marking `M'` reachable from `M` enables `t`.
  - `encodePetriNetBin` gives a canonical self-delimiting binary encoding of a Petri net, proved
    injective in `encodePetriNetBin_injective`.
  - Sanity theorems prove `encodePetriNetBin_injective`, structural liveness of a 1-place
    1-transition token-preserving loop (`liveLoopNet_structurallyLive`), non-structural-liveness
    of a 1-place 1-transition token-consuming net (`nonLiveConsumeNet_not_structurallyLive`), and
    `alwaysTrueTM_inEXPSPACE`.
-/

namespace DriveCurated.Batch221.SE954

/-! ### Standalone Deterministic One-Tape Space-Bounded Turing Machine (`InEXPSPACE`) -/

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

/-- Total tape cell footprint of configuration `t`. -/
def tapeLen (t : Tape) : ℕ :=
  t.left.length + 1 + t.right.length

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

/-- Execute `M` for at most `steps` steps, returning `(result, maxTape)` where `result` is
`some true` on accept, `some false` on reject, and `none` on step-budget exhaustion, while
`maxTape` tracks the maximum `tapeLen` across all visited configurations. -/
def runWithTrace (M : TM) : ℕ → Fin M.numStates → Tape → ℕ → Option Bool × ℕ
  | 0, s, t, maxSoFar =>
      let curMax := max maxSoFar (tapeLen t)
      if s = M.accept then (some true, curMax)
      else if s = M.reject then (some false, curMax)
      else (none, curMax)
  | steps + 1, s, t, maxSoFar =>
      let curMax := max maxSoFar (tapeLen t)
      if s = M.accept then (some true, curMax)
      else if s = M.reject then (some false, curMax)
      else
        let ins := M.step s t.head
        runWithTrace M steps ins.nextState (move ins.dir { t with head := ins.write }) curMax

/-- Initial tape holding input `x : List Bool` starting at the first bit (or blank if empty). -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- `L` is decidable in deterministic exponential space (`EXPSPACE`) iff some Turing machine `M`
halts on every input `x` with output matching `L x` while visiting only configurations of tape
footprint at most `2 ^ (c * (x.length + 1) ^ d)`. -/
def InEXPSPACE (L : Language) : Prop :=
  ∃ (M : TM) (c d : ℕ), 1 ≤ c ∧
    ∀ x : List Bool,
      ∃ (steps : ℕ) (b : Bool),
        (runWithTrace M steps M.start (initTape x) 0).1 = some b ∧
        (runWithTrace M steps M.start (initTape x) 0).2 ≤ 2 ^ (c * (x.length + 1) ^ d) ∧
        (b = true ↔ L x)

/-! ### Self-Delimiting Binary Encoding of Petri Nets -/

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces `a = b` and
`r₁ = r₂`. -/
def PrefixInj {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

/-- Self-delimiting binary encoding of a natural number (`0 ↦ [true]`, `n + 1 ↦ [false, lsb] ++ enc((n+1)/2)`). -/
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

/-- Self-delimiting encoding of a fixed-length vector `Fin n → α` from a prefix-injective element
encoding. -/
def encodeVecPF {α : Type*} (enc : α → List Bool) : (n : ℕ) → (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f => enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encodeVecPF enc n (fun i => f i.succ)

theorem prefixInj_encodeVecPF {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    ∀ n : ℕ, PrefixInj (encodeVecPF enc n)
  | 0, f, g, r₁, r₂, heq => by
      simp only [encodeVecPF, List.nil_append] at heq
      exact ⟨funext fun i => i.elim0, heq⟩
  | n + 1, f, g, r₁, r₂, heq => by
      dsimp only [encodeVecPF] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := h (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) _ _ heq
      have htail := prefixInj_encodeVecPF h n (fun i => f i.succ) (fun i => g i.succ) r₁ r₂ h0.2
      refine ⟨funext fun i => ?_, htail.2⟩
      rcases i with ⟨_ | k, hk⟩
      · exact h0.1
      · exact congrFun htail.1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-! ### Petri Nets, Liveness, and Structural Liveness (`arXiv:2503.11590v4` §2) -/

/-- A Petri net with `numPlaces` places and `numTrans` transitions, specified by input arc
multiplicities `pre` and output arc multiplicities `post`. -/
structure PetriNet where
  numPlaces : ℕ
  numTrans : ℕ
  pre : Fin numTrans → Fin numPlaces → ℕ
  post : Fin numTrans → Fin numPlaces → ℕ

/-- A marking of a `d`-place Petri net assigns a nonnegative token count to each place. -/
abbrev Marking (d : ℕ) := Fin d → ℕ

/-- Transition `t` is enabled (fireable) at marking `M` iff `M p ≥ N.pre t p` for every place `p`. -/
def Enabled (N : PetriNet) (M : Marking N.numPlaces) (t : Fin N.numTrans) : Prop :=
  ∀ p : Fin N.numPlaces, N.pre t p ≤ M p

/-- One-step firing relation `M -[t⟩ M'` in `N`: `t` is enabled at `M` and
`M' p = M p - N.pre t p + N.post t p` for every place `p`. -/
def Fires (N : PetriNet) (M : Marking N.numPlaces) (t : Fin N.numTrans)
    (M' : Marking N.numPlaces) : Prop :=
  Enabled N M t ∧ ∀ p : Fin N.numPlaces, M' p = M p - N.pre t p + N.post t p

/-- Reachability relation `M₀ -[*⟩ M` in `N` (reflexive-transitive closure of firing). -/
inductive Reachable (N : PetriNet) :
    Marking N.numPlaces → Marking N.numPlaces → Prop where
  | refl (M : Marking N.numPlaces) : Reachable N M M
  | step {M₁ M₂ M₃ : Marking N.numPlaces} {t : Fin N.numTrans} :
      Reachable N M₁ M₂ → Fires N M₂ t M₃ → Reachable N M₁ M₃

theorem Reachable.trans {N : PetriNet} {M₁ M₂ M₃ : Marking N.numPlaces}
    (h₁₂ : Reachable N M₁ M₂) (h₂₃ : Reachable N M₂ M₃) : Reachable N M₁ M₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | step _ hfire ih => exact Reachable.step ih hfire

/-- A marking `M₀` is live in `N` iff from every marking `M` reachable from `M₀` and every
transition `t`, there exists a marking `M'` reachable from `M` at which `t` is fireable. -/
def IsLive (N : PetriNet) (M₀ : Marking N.numPlaces) : Prop :=
  ∀ M : Marking N.numPlaces, Reachable N M₀ M →
    ∀ t : Fin N.numTrans, ∃ M' : Marking N.numPlaces,
      Reachable N M M' ∧ Enabled N M' t

/-- Petri net `N` is structurally live iff there exists an initial marking `M₀` that is live in `N`. -/
def IsStructurallyLive (N : PetriNet) : Prop :=
  ∃ M₀ : Marking N.numPlaces, IsLive N M₀

/-- Self-delimiting binary encoding of a Petri net `(numPlaces, numTrans, pre, post)`. -/
def encodePetriNetBin (N : PetriNet) : List Bool :=
  encodeNatPF N.numPlaces ++
  (encodeNatPF N.numTrans ++
  (encodeVecPF (encodeVecPF encodeNatPF N.numPlaces) N.numTrans N.pre ++
  encodeVecPF (encodeVecPF encodeNatPF N.numPlaces) N.numTrans N.post))

theorem prefixInj_encodePetriNetBin : PrefixInj encodePetriNetBin := by
  rintro ⟨p₁, t₁, pre₁, post₁⟩ ⟨p₂, t₂, pre₂, post₂⟩ r₁ r₂ heq
  dsimp only [encodePetriNetBin] at heq
  simp only [List.append_assoc] at heq
  have hp := prefixInj_encodeNatPF p₁ p₂ _ _ heq
  rcases hp with ⟨rfl, hp2⟩
  have ht := prefixInj_encodeNatPF t₁ t₂ _ _ hp2
  rcases ht with ⟨rfl, ht2⟩
  have hpre := prefixInj_encodeVecPF (prefixInj_encodeVecPF prefixInj_encodeNatPF p₁) t₁
    pre₁ pre₂ _ _ ht2
  rcases hpre with ⟨rfl, hpre2⟩
  have hpost := prefixInj_encodeVecPF (prefixInj_encodeVecPF prefixInj_encodeNatPF p₁) t₁
    post₁ post₂ r₁ r₂ hpre2
  rcases hpost with ⟨rfl, hr⟩
  exact ⟨rfl, hr⟩

/-- `encodePetriNetBin` is injective on `PetriNet`. -/
theorem encodePetriNetBin_injective : Function.Injective encodePetriNetBin := by
  intro N₁ N₂ heq
  have h' : encodePetriNetBin N₁ ++ [] = encodePetriNetBin N₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodePetriNetBin N₁ N₂ [] [] h').1

/-- Binary decision language for structural liveness of general Petri nets. -/
def PetriStructuralLivenessLang : Language :=
  fun inp => ∃ N : PetriNet, inp = encodePetriNetBin N ∧ IsStructurallyLive N

/--
**Open Problem (Jančar, Leroux, and Valůšek, FoSSaCS 2025 / LMCS 22(4) 2026,
`arXiv:2503.11590v4`, Abstract & §1):**
Does structural liveness for general Petri nets lie in `EXPSPACE`?
-/
def GeneralPetriStructuralLivenessInEXPSPACE : Prop :=
  InEXPSPACE PetriStructuralLivenessLang

/-! ### Sanity Theorems -/

/-- Concrete 1-place, 1-transition conservative net where firing preserves the single token (`1 → 1`). -/
abbrev liveLoopNet : PetriNet where
  numPlaces := 1
  numTrans := 1
  pre _ _ := 1
  post _ _ := 1

private theorem liveLoopNet_reach_preserves {M₁ M₂ : Marking liveLoopNet.numPlaces}
    (h : Reachable liveLoopNet M₁ M₂) : M₁ 0 = 1 → M₂ 0 = 1 := by
  induction h with
  | refl => intro h1; exact h1
  | step _ hfire ih =>
      intro h1
      rcases hfire with ⟨_, hupd⟩
      have hp := hupd 0
      dsimp only [liveLoopNet] at hp
      rw [hp, ih h1]

/-- Sanity check 1: `liveLoopNet` is structurally live from initial marking `M₀ = (1)`. -/
theorem liveLoopNet_structurallyLive : IsStructurallyLive liveLoopNet := by
  refine ⟨fun _ => 1, fun M hreach t => ?_⟩
  have hM : M 0 = 1 := liveLoopNet_reach_preserves hreach rfl
  refine ⟨M, Reachable.refl M, fun p => ?_⟩
  have hp : p = 0 := by ext; have hlt := p.2; dsimp only [liveLoopNet] at hlt ⊢; simp only [Fin.val_zero]; omega
  have ht : t = 0 := by ext; have hlt := t.2; dsimp only [liveLoopNet] at hlt ⊢; simp only [Fin.val_zero]; omega
  rw [hp, ht, hM]

/-- Concrete 1-place, 1-transition net where firing consumes one token (`1 → 0`). -/
abbrev nonLiveConsumeNet : PetriNet where
  numPlaces := 1
  numTrans := 1
  pre _ _ := 1
  post _ _ := 0

private theorem nonLiveConsumeNet_reaches_zero :
    ∀ (k : ℕ) (M : Marking nonLiveConsumeNet.numPlaces), M 0 = k → Reachable nonLiveConsumeNet M (fun _ => 0)
  | 0, M, hM => by
      have heq : M = fun _ => 0 := funext fun p => by
        have hp : p = 0 := by ext; have hlt := p.2; dsimp only [nonLiveConsumeNet] at hlt ⊢; simp only [Fin.val_zero]; omega
        rw [hp, hM]
      subst heq
      exact Reachable.refl _
  | k + 1, M, hM => by
      have hfire : Fires nonLiveConsumeNet M 0 (fun _ => k) := by
        refine ⟨fun p => ?_, fun p => ?_⟩
        · have hp : p = 0 := by ext; have hlt := p.2; dsimp only [nonLiveConsumeNet] at hlt ⊢; simp only [Fin.val_zero]; omega
          rw [hp, hM]
          dsimp only [nonLiveConsumeNet]
          omega
        · have hp : p = 0 := by ext; have hlt := p.2; dsimp only [nonLiveConsumeNet] at hlt ⊢; simp only [Fin.val_zero]; omega
          rw [hp, hM]
          dsimp only [nonLiveConsumeNet]
          omega
      have h1 : Reachable nonLiveConsumeNet M (fun _ => k) :=
        Reachable.step (Reachable.refl M) hfire
      exact h1.trans (nonLiveConsumeNet_reaches_zero k (fun _ => k) rfl)

private theorem nonLiveConsumeNet_zero_stuck_aux {M₀ M' : Marking nonLiveConsumeNet.numPlaces}
    (h : Reachable nonLiveConsumeNet M₀ M') :
    M₀ = (fun _ => 0) → M' = (fun _ => 0) := by
  induction h with
  | refl => intro h0; exact h0
  | step _ hfire ih =>
      intro h0
      rw [ih h0] at hfire
      rcases hfire with ⟨hen, _⟩
      have h0' := hen 0
      dsimp only [nonLiveConsumeNet] at h0'
      omega

private theorem nonLiveConsumeNet_zero_stuck {M' : Marking nonLiveConsumeNet.numPlaces}
    (h : Reachable nonLiveConsumeNet (fun _ => 0) M') : M' = fun _ => 0 :=
  nonLiveConsumeNet_zero_stuck_aux h rfl

/-- Sanity check 2: `nonLiveConsumeNet` is not structurally live for any initial marking. -/
theorem nonLiveConsumeNet_not_structurallyLive : ¬ IsStructurallyLive nonLiveConsumeNet := by
  rintro ⟨M₀, hlive⟩
  have hzero : Reachable nonLiveConsumeNet M₀ (fun _ => 0) :=
    nonLiveConsumeNet_reaches_zero (M₀ 0) M₀ rfl
  rcases hlive (fun _ => 0) hzero 0 with ⟨M', hreach', hen'⟩
  have hM' := nonLiveConsumeNet_zero_stuck hreach'
  rw [hM'] at hen'
  have h0 := hen' 0
  dsimp only [nonLiveConsumeNet] at h0
  omega

private theorem nat_succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
      have ih := nat_succ_le_two_pow n
      have hpow : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 := rfl
      omega

/-- Sanity check 3: the universal binary language is in `InEXPSPACE` via an immediate-halting `TM`. -/
theorem alwaysTrue_inEXPSPACE : InEXPSPACE (fun _ : List Bool => True) := by
  let M : TM :=
    { numStates := 2
      start := 0
      accept := 0
      reject := 1
      accept_ne_reject := by decide
      step := fun _ c => ⟨0, c, .stay⟩ }
  refine ⟨M, 1, 1, by omega, fun x => ?_⟩
  refine ⟨0, true, by simp [runWithTrace, M], ?_, by simp⟩
  have hlen : tapeLen (initTape x) ≤ x.length + 1 := by
    cases x with
    | nil => simp [initTape, tapeLen]
    | cons b bs => simp [initTape, tapeLen]; omega
  have hpow : x.length + 1 ≤ 2 ^ (1 * (x.length + 1) ^ 1) := by
    simpa using nat_succ_le_two_pow x.length
  have htrace : (runWithTrace M 0 M.start (initTape x) 0).2 = tapeLen (initTape x) := by
    simp [runWithTrace, M]
  rw [htrace]
  exact Nat.le_trans hlen hpow

end DriveCurated.Batch221.SE954
