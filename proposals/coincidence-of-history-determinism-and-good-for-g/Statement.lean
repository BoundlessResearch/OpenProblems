/-!
Open Problem TC1290 (`arXiv:2105.02611v5` / LMCS 20:1 (2024), Section 9 Conclusions):
Do history-determinism and good-for-gameness (compositionality with all, potentially
infinitely branching, arenas) coincide for parity pushdown automata over infinite words?

Primary Source:
- Shibashis Guha, Ismaël Jecker, Karoliina Lehtinen, and Martin Zimmermann,
  "A Bit of Nondeterminism Makes Pushdown Automata Expressive and Succinct",
  arXiv:2105.02611v5 [cs.FL], Jan 2024 (Log. Methods Comput. Sci. 20(1), 2024),
  Sections 2, 8, and 9.
- Background on `omega`-GFG-PDA: Karoliina Lehtinen and Martin Zimmermann,
  "Good-for-games omega-Pushdown Automata", arXiv:2001.04392v7 / LMCS 18(1), 2022/2023.
-/

namespace DriveCurated.Batch258.TC1290

/-- Stack operation of a pushdown automaton: empty stack `[]` represents the dedicated
    bottom symbol `bot`, which cannot be popped or overwritten (`definitions.tex`). -/
inductive StackOp (stackSize : Nat) : Type where
  | pop : StackOp stackSize
  | stay : StackOp stackSize
  | push : Fin stackSize → StackOp stackSize
  deriving DecidableEq

/-- Nondeterministic parity pushdown automaton over infinite words (`omega`-PDA),
    supporting both `epsilon`-transitions (`none`) and letter transitions (`some a`). -/
structure OmegaPDA (alphaSize : Nat) : Type where
  numStates : Nat
  numStates_pos : 0 < numStates
  stackSize : Nat
  stackSize_pos : 0 < stackSize
  initState : Fin numStates
  /-- Transition relation: `(q, topSym, lbl, q', op)` where `topSym = none` denotes `bot`,
      and `lbl = none` denotes an `epsilon`-transition. -/
  trans : Fin numStates → Option (Fin stackSize) → Option (Fin alphaSize) →
    Fin numStates → StackOp stackSize → Prop
  bot_no_pop : ∀ q q' lbl op, trans q none lbl q' op → op ≠ .pop
  priority : Fin numStates → Nat
  maxPrio : Nat
  prio_le : ∀ q, priority q ≤ maxPrio

def applyStackOp {stackSize : Nat} :
    List (Fin stackSize) → StackOp stackSize → List (Fin stackSize)
  | [], .pop => []
  | _ :: rest, .pop => rest
  | stk, .stay => stk
  | stk, .push g => g :: stk

/-- A single round move resolving nondeterminism for one input letter: a finite sequence
    of `epsilon`-transitions (`epsSeq`) followed by one `a`-transition `(finalState, finalOp)`. -/
structure RoundMove {alphaSize : Nat} (A : OmegaPDA alphaSize) : Type where
  epsSeq : List (Fin A.numStates × StackOp A.stackSize)
  finalState : Fin A.numStates
  finalOp : StackOp A.stackSize

def validEpsSeq {alphaSize : Nat} (A : OmegaPDA alphaSize) :
    Fin A.numStates → List (Fin A.stackSize) →
    List (Fin A.numStates × StackOp A.stackSize) → Prop
  | _, _, [] => True
  | q, stk, (q1, op1) :: rest =>
    A.trans q stk.head? none q1 op1 ∧
    validEpsSeq A q1 (applyStackOp stk op1) rest

def execEpsSeq {alphaSize : Nat} (A : OmegaPDA alphaSize) :
    Fin A.numStates → List (Fin A.stackSize) → Nat →
    List (Fin A.numStates × StackOp A.stackSize) →
    Fin A.numStates × List (Fin A.stackSize) × Nat
  | q, stk, pMax, [] => (q, stk, pMax)
  | _, stk, pMax, (q1, op1) :: rest =>
    execEpsSeq A q1 (applyStackOp stk op1) (max pMax (A.priority q1)) rest

def validRoundMove {alphaSize : Nat} (A : OmegaPDA alphaSize)
    (q : Fin A.numStates) (stk : List (Fin A.stackSize)) (a : Fin alphaSize)
    (mv : RoundMove A) : Prop :=
  validEpsSeq A q stk mv.epsSeq ∧
  let mid := execEpsSeq A q stk (A.priority q) mv.epsSeq
  A.trans mid.1 mid.2.1.head? (some a) mv.finalState mv.finalOp

def applyRoundMove {alphaSize : Nat} (A : OmegaPDA alphaSize)
    (q : Fin A.numStates) (stk : List (Fin A.stackSize))
    (mv : RoundMove A) : Fin A.numStates × List (Fin A.stackSize) × Nat :=
  let mid := execEpsSeq A q stk (A.priority q) mv.epsSeq
  (mv.finalState, applyStackOp mid.2.1 mv.finalOp, max mid.2.2 (A.priority mv.finalState))

/-- Parity acceptance on an infinite sequence of round-max priorities:
    the highest priority occurring infinitely often is even. -/
def ParityAccepting (prios : Nat → Nat) : Prop :=
  ∃ p : Nat, p % 2 = 0 ∧
    (∀ m, ∃ i ≥ m, prios i = p) ∧
    (∃ m0, ∀ i ≥ m0, prios i ≤ p)

/-- Infinite accepting run of `A` on `w : Nat -> Fin alphaSize` as a sequence of
    valid per-letter `epsilon^* a` round moves satisfying the parity condition. -/
def AcceptsMoves {alphaSize : Nat} (A : OmegaPDA alphaSize) (w : Nat → Fin alphaSize)
    (moves : Nat → RoundMove A) : Prop :=
  ∃ (qs : Nat → Fin A.numStates) (stks : Nat → List (Fin A.stackSize)) (pMax : Nat → Nat),
    qs 0 = A.initState ∧
    stks 0 = [] ∧
    (∀ i : Nat,
      validRoundMove A (qs i) (stks i) (w i) (moves i) ∧
      (qs (i + 1), stks (i + 1), pMax i) = applyRoundMove A (qs i) (stks i) (moves i)) ∧
    ParityAccepting pMax

def OmegaPDALang {alphaSize : Nat} (A : OmegaPDA alphaSize) (w : Nat → Fin alphaSize) : Prop :=
  ∃ moves : Nat → RoundMove A, AcceptsMoves A w moves

/-- Deterministic execution of a history-based resolver `res` (taking the run prefix of
    transitions + next input letter, matching `arXiv:2001.04392` / `arXiv:2105.02611`). -/
def buildResolvedPrefix {alphaSize : Nat} (A : OmegaPDA alphaSize)
    (res : List (RoundMove A) → Fin alphaSize → RoundMove A)
    (w : Nat → Fin alphaSize) :
    Nat → Fin A.numStates × List (Fin A.stackSize) × List (RoundMove A) × Nat
  | 0 => (A.initState, [], [], 0)
  | n + 1 =>
    let (q, stk, hist, _) := buildResolvedPrefix A res w n
    let mv := res hist (w n)
    let (q', stk', p) := applyRoundMove A q stk mv
    (q', stk', hist ++ [mv], p)

/-- History-determinism for `omega`-PDA: there exists a resolver mapping the transition
    history and next input letter to a valid `epsilon^* a` round move such that the
    induced infinite run is valid and accepting on every `w in OmegaPDALang A`. -/
def IsHistoryDeterministic {alphaSize : Nat} (A : OmegaPDA alphaSize) : Prop :=
  ∃ res : List (RoundMove A) → Fin alphaSize → RoundMove A,
    ∀ w : Nat → Fin alphaSize, OmegaPDALang A w →
      (∀ i : Nat,
        let st := buildResolvedPrefix A res w i
        validRoundMove A st.1 st.2.1 (w i) (res st.2.2.1 (w i))) ∧
      ParityAccepting (fun i => (buildResolvedPrefix A res w (i + 1)).2.2.2)

/-- Possibly infinite and infinitely branching game arena (`arXiv:2105.02611v5`, Section 8),
    with no dead ends so every maximal play is an infinite word over `Fin alphaSize`. -/
structure Arena (alphaSize : Nat) (V : Type) : Type where
  initPos : V
  isEve : V → Bool
  edge : V → Fin alphaSize → V → Prop
  no_dead_end : ∀ v : V, ∃ a v', edge v a v'

def LegalEveStrat {alphaSize : Nat} {V : Type} (G : Arena alphaSize V)
    (strat : List (V × Fin alphaSize) → V → Fin alphaSize × V) : Prop :=
  ∀ (pref : List (V × Fin alphaSize)) (v : V),
    G.isEve v = true → G.edge v (strat pref v).1 (strat pref v).2

def playPrefix {alphaSize : Nat} {V : Type} (play : Nat → V) (lbls : Nat → Fin alphaSize) :
    Nat → List (V × Fin alphaSize)
  | 0 => []
  | i + 1 => playPrefix play lbls i ++ [(play i, lbls i)]

/-- Eve wins the arena game `(G, Win)` using a legal move strategy. -/
def EveWinsArena {alphaSize : Nat} {V : Type} (G : Arena alphaSize V)
    (Win : (Nat → Fin alphaSize) → Prop) : Prop :=
  ∃ strat : List (V × Fin alphaSize) → V → Fin alphaSize × V,
    LegalEveStrat G strat ∧
    ∀ (play : Nat → V) (lbls : Nat → Fin alphaSize),
      play 0 = G.initPos →
      (∀ i, G.edge (play i) (lbls i) (play (i + 1))) →
      (∀ i, G.isEve (play i) = true →
        strat (playPrefix play lbls i) (play i) = (lbls i, play (i + 1))) →
      Win lbls

/-- Deterministic product automaton simulation along arena play `lbls`. -/
def buildProdState {alphaSize : Nat} (A : OmegaPDA alphaSize)
    (stratAut : List (RoundMove A) → Fin alphaSize → RoundMove A)
    (lbls : Nat → Fin alphaSize) :
    Nat → Fin A.numStates × List (Fin A.stackSize) × List (RoundMove A) × Nat
  | 0 => (A.initState, [], [], 0)
  | n + 1 =>
    let (q, stk, hist, _) := buildProdState A stratAut lbls n
    let mv := stratAut hist (lbls n)
    let (q', stk', p) := applyRoundMove A q stk mv
    (q', stk', hist ++ [mv], p)

/-- Eve wins the product game `G x A`: she plays legally in `G` and resolves `A`'s
    nondeterminism on-the-fly along every consistent play to produce an accepting run of `A`. -/
def EveWinsProduct {alphaSize : Nat} {V : Type} (G : Arena alphaSize V)
    (A : OmegaPDA alphaSize) : Prop :=
  ∃ (stratPos : List (V × Fin alphaSize) → V → Fin alphaSize × V)
    (stratAut : List (RoundMove A) → Fin alphaSize → RoundMove A),
    LegalEveStrat G stratPos ∧
    ∀ (play : Nat → V) (lbls : Nat → Fin alphaSize),
      play 0 = G.initPos →
      (∀ i, G.edge (play i) (lbls i) (play (i + 1))) →
      (∀ i, G.isEve (play i) = true →
        stratPos (playPrefix play lbls i) (play i) = (lbls i, play (i + 1))) →
      (∀ i : Nat,
        let st := buildProdState A stratAut lbls i
        validRoundMove A st.1 st.2.1 (lbls i) (stratAut st.2.2.1 (lbls i))) ∧
      ParityAccepting (fun i => (buildProdState A stratAut lbls (i + 1)).2.2.2)

/-- Good-for-gameness (compositionality) over arbitrary arenas (`arXiv:2105.02611v5`,
    Section 8 Definition and Section 9 Open Problem): composition with `A` preserves
    Eve's winning status across all (finitely or infinitely branching) `Sigma`-arenas. -/
def IsGoodForGames {alphaSize : Nat} (A : OmegaPDA alphaSize) : Prop :=
  ∀ (V : Type) (G : Arena alphaSize V),
    EveWinsArena G (OmegaPDALang A) ↔ EveWinsProduct G A

/--
Open Problem TC1290 (`arXiv:2105.02611v5`, Section 9 Conclusions):
Do history-determinism and good-for-gameness coincide for pushdown automata over
infinite words (`omega`-PDAs)?
-/
def TC1290_OmegaPDAHDCoincidesGFG : Prop :=
  ∀ (alphaSize : Nat) (A : OmegaPDA alphaSize),
    IsHistoryDeterministic A ↔ IsGoodForGames A

-- =========================================================================
-- Non-Vacuity Witness: Deterministic Universal 1-State `omega`-PDA
-- =========================================================================

private def univDetPDA : OmegaPDA 1 :=
  { numStates := 1
  , numStates_pos := Nat.zero_lt_one
  , stackSize := 1
  , stackSize_pos := Nat.zero_lt_one
  , initState := 0
  , trans := fun _ _ lbl _ op => lbl = some 0 ∧ op = .stay
  , bot_no_pop := fun _ _ _ op ⟨_, hop⟩ hpop => (by rw [hop] at hpop; cases hpop)
  , priority := fun _ => 0
  , maxPrio := 0
  , prio_le := fun _ => Nat.le_refl 0 }

private def stayMove : RoundMove univDetPDA :=
  { epsSeq := [], finalState := ⟨0, univDetPDA.numStates_pos⟩, finalOp := .stay }

private theorem fin1_eq (x y : Fin 1) : x = y := by
  rcases x with ⟨a, ha⟩
  rcases y with ⟨b, hb⟩
  have : a = b := by omega
  subst this
  rfl

theorem tc1290_sanity_univ_hd_and_gfg :
    IsHistoryDeterministic univDetPDA ∧ IsGoodForGames univDetPDA := by
  refine ⟨⟨fun _ _ => stayMove, fun w _ => ⟨fun i => ?_, ?_⟩⟩, fun _ G => ⟨?_, ?_⟩⟩
  · exact ⟨trivial, congrArg some (fin1_eq (w i) 0), rfl⟩
  · exact ⟨0, rfl, fun m => ⟨m, Nat.le_refl m, rfl⟩, ⟨0, fun _ _ => Nat.le_refl 0⟩⟩
  · rintro ⟨strat, hleg, _⟩
    refine ⟨strat, fun _ _ => stayMove, hleg, fun _ lbls _ _ _ => ⟨fun i => ?_, ?_⟩⟩
    · exact ⟨trivial, congrArg some (fin1_eq (lbls i) 0), rfl⟩
    · exact ⟨0, rfl, fun m => ⟨m, Nat.le_refl m, rfl⟩, ⟨0, fun _ _ => Nat.le_refl 0⟩⟩
  · rintro ⟨stratPos, stratAut, hleg, hprod⟩
    refine ⟨stratPos, hleg, fun play lbls h0 hedge hcons => ?_⟩
    have hp := hprod play lbls h0 hedge hcons
    refine ⟨fun i => stratAut (buildProdState univDetPDA stratAut lbls i).2.2.1 (lbls i),
      fun i => (buildProdState univDetPDA stratAut lbls i).1,
      fun i => (buildProdState univDetPDA stratAut lbls i).2.1,
      fun i => (buildProdState univDetPDA stratAut lbls (i + 1)).2.2.2,
      rfl, rfl, fun i => ⟨hp.1 i, rfl⟩, hp.2⟩

end DriveCurated.Batch258.TC1290
