/-!
# SE1043 — Undecidability of Regularity of the Winning-Position Language for Strongly Terminating String-Rewriting Games

Primary source:
  Eric Duchêne, Victor Marsault, Aline Parreau, and Michel Rigo (2020),
  "Taking-and-merging games as rewrite games",
  Discrete Mathematics & Theoretical Computer Science, vol. 22, no. 4 (dmtcs:5200) /
  arXiv:1902.07011v4 [cs.FL, cs.DM] (September 2020), Section 5.4 ("Undecidability of
  intersecting the winning positions with a regular language", Problem 34 and Conjecture 35).
  URL: https://arxiv.org/abs/1902.07011

Verbatim open quote (`Rewrite_games_final.tex` Section 5.4, L1214–1220):
  Problem 34: "Given a strongly terminating game~$\mathcal{G}$, decide whether the winning
   positions of~$\mathcal{G}$ form a regular language."
  Conjecture 35: "Problem \ref{prob:winn-posi-regu} is undecidable."

Immediately following sentence (`Rewrite_games_final.tex` Section 6, L1224):
  "Rewrite games open the door to a large field of new interesting questions, as it generalizes
   a large set of combinatorial games."

Context (`Rewrite_games_final.tex` Section 5, Definition 29 L846–849 & Theorem `wpwr-unde` L862–864):
  - A string-rewriting game $\mathcal{G} = (\Sigma, R)$ is *strongly terminating* if every rule
    $u \to v \in R$ strictly reduces word length ($|u| > |v|$).
  - Duchêne et al. prove (`Theorem 32` / `wpwr-unde`) that deciding whether the winning positions
    $\mathrm{Win}(\mathcal{G})$ intersect a given star-free regular language $L$ is already
    undecidable (by reducing from halting on the empty word of a deterministic Turing machine),
    and conjecture (`Conjecture 35`) that deciding whether $\mathrm{Win}(\mathcal{G})$ itself is
    regular (`Problem 34`) is also undecidable.

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 250 `Domain4_SoftwarePL.lean`'s dependency on `CuratedFormal10Batch250D4D6.Common.MachineModel`
    (which targets Lean `4.37.0-rc1`) and its unproved unary `MachineModel.encodeNat` encoding.
  - Uses a standalone deterministic Turing machine (`DetTM`) and total halting decidability
    (`TotalHaltingDecides`), prefix-free binary encodings (`encodeNatPF`, `encodeListPF`,
    `encodeRewriteRule`, `encodeRewriteGame` with proved `encodeRewriteGame_injective`),
    length-bounded winning-position evaluation (`IsWinningPosFuel` / `IsWinningPos` proved
    equivalent to the impartial-game N-position recurrence in `isWinningPos_iff`), finite-state
    DFA regularity (`IsRegularWordLang`), and verified non-vacuity sanity witness
    `se1043_sanity_witness` (`{0 -> eps}` over unary alphabet `{0}` has regular winning set
    consisting of odd-length words).
-/

namespace DriveCurated.Batch250.SE1043

/-! ### Standalone Deterministic Turing Machine Model and Total Decidability -/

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

/-- Total halting deterministic Turing machine decider: halts with a Boolean verdict on every
    input bitstring in finite steps, accepting iff `L x`. -/
def TotalHaltingDecides (L : Language) : Prop :=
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

/-! ### Strongly Terminating String-Rewriting Games and Winning Positions -/

structure RewriteRule where
  lhs : List Nat
  rhs : List Nat
  deriving DecidableEq, Repr

structure RewriteGame where
  alpha : Nat
  rules : List RewriteRule
  deriving DecidableEq, Repr

def allLt (bound : Nat) : List Nat → Bool
  | [] => true
  | a :: rest => decide (a < bound) && allLt bound rest

def validRule (alpha : Nat) (r : RewriteRule) : Bool :=
  allLt alpha r.lhs && allLt alpha r.rhs && decide (r.rhs.length < r.lhs.length)

def allValidRules (alpha : Nat) : List RewriteRule → Bool
  | [] => true
  | r :: rest => validRule alpha r && allValidRules alpha rest

/-- A string-rewriting game `G` is strongly terminating (`1902.07011v4` Definition 29) if
    its alphabet `{0, ..., G.alpha - 1}` is nonempty and every rewrite rule `lhs -> rhs` has
    symbols in `{0, ..., G.alpha - 1}` and strictly decreases word length (`rhs.length < lhs.length`). -/
def validStronglyTerminatingGame (G : RewriteGame) : Bool :=
  decide (1 ≤ G.alpha) && allValidRules G.alpha G.rules

def InRuleList (r : RewriteRule) : List RewriteRule → Prop
  | [] => False
  | x :: xs => r = x ∨ InRuleList r xs

/-- Single move `w -> w'` in `G`: replaces some factor `r.lhs` by `r.rhs`. -/
def RewriteStep (G : RewriteGame) (w w' : List Nat) : Prop :=
  ∃ (r : RewriteRule) (p s : List Nat),
    InRuleList r G.rules ∧ w = p ++ r.lhs ++ s ∧ w' = p ++ r.rhs ++ s

theorem allLt_append_iff (b : Nat) (xs ys : List Nat) :
    allLt b (xs ++ ys) = true ↔ allLt b xs = true ∧ allLt b ys = true := by
  induction xs with
  | nil =>
      dsimp only [List.nil_append, allLt]
      exact ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩
  | cons x xs ih =>
      dsimp only [List.cons_append, allLt]
      constructor
      · intro h
        rw [Bool.and_eq_true] at h
        obtain ⟨hx, hrest⟩ := h
        obtain ⟨h1, h2⟩ := ih.mp hrest
        exact ⟨by rw [Bool.and_eq_true]; exact ⟨hx, h1⟩, h2⟩
      · rintro ⟨h1, h2⟩
        rw [Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, ih.mpr ⟨h1.2, h2⟩⟩

theorem validRule_spec {alpha : Nat} {r : RewriteRule} (h : validRule alpha r = true) :
    allLt alpha r.lhs = true ∧ allLt alpha r.rhs = true ∧ r.rhs.length < r.lhs.length := by
  dsimp only [validRule] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, of_decide_eq_true h.2⟩

theorem allValidRules_spec {alpha : Nat} {rs : List RewriteRule} {r : RewriteRule}
    (h : allValidRules alpha rs = true) (hm : InRuleList r rs) :
    validRule alpha r = true := by
  induction rs with
  | nil => exact False.elim hm
  | cons x xs ih =>
      dsimp only [allValidRules] at h
      cases hx : validRule alpha x <;> rw [hx] at h
      · cases h
      · dsimp only [InRuleList] at hm
        rcases hm with rfl | hm'
        · exact hx
        · exact ih h hm'

theorem validStronglyTerminatingGame_spec {G : RewriteGame}
    (h : validStronglyTerminatingGame G = true) :
    1 ≤ G.alpha ∧ ∀ r : RewriteRule, InRuleList r G.rules → validRule G.alpha r = true := by
  dsimp only [validStronglyTerminatingGame] at h
  cases h1 : decide (1 ≤ G.alpha) <;> rw [h1] at h
  · cases h
  · cases h2 : allValidRules G.alpha G.rules <;> rw [h2] at h
    · cases h
    · exact ⟨of_decide_eq_true h1, fun r hr => allValidRules_spec h2 hr⟩

theorem rewriteStep_length_lt {G : RewriteGame}
    (hG : validStronglyTerminatingGame G = true)
    {w w' : List Nat} (hstep : RewriteStep G w w') :
    w'.length < w.length := by
  rcases hstep with ⟨r, p, s, hr, hw, hw'⟩
  have hvr := (validStronglyTerminatingGame_spec hG).2 r hr
  have hlt := (validRule_spec hvr).2.2
  subst hw
  subst hw'
  rw [List.length_append, List.length_append, List.length_append, List.length_append]
  omega

/-- Fuel-indexed impartial-game winning position predicate (N-position): `w` is winning in at
    most `fuel` moves iff some rewrite move `w -> w'` leads to a losing position in `fuel - 1`. -/
def IsWinningPosFuel (G : RewriteGame) : Nat → List Nat → Prop
  | 0, _ => False
  | fuel + 1, w =>
      ∃ w' : List Nat, RewriteStep G w w' ∧ ¬ IsWinningPosFuel G fuel w'

/-- Winning position predicate (`IsWinningPos G w`): for a strongly terminating game, every
    move strictly decreases length, so fuel `w.length` suffices. -/
def IsWinningPos (G : RewriteGame) (w : List Nat) : Prop :=
  IsWinningPosFuel G w.length w

theorem isWinningPosFuel_succ_iff {G : RewriteGame}
    (hG : validStronglyTerminatingGame G = true) :
    ∀ (k : Nat) (w : List Nat), w.length ≤ k →
      (IsWinningPosFuel G (k + 1) w ↔ IsWinningPosFuel G k w) := by
  intro k
  induction k with
  | zero =>
      intro w hw
      dsimp only [IsWinningPosFuel]
      constructor
      · rintro ⟨w', hstep, _⟩
        have hlt := rewriteStep_length_lt hG hstep
        omega
      · intro hf
        exact False.elim hf
  | succ k ih =>
      intro w hw
      dsimp only [IsWinningPosFuel]
      constructor
      · rintro ⟨w', hstep, hnot⟩
        have hlt := rewriteStep_length_lt hG hstep
        have hwk : w'.length ≤ k := by omega
        exact ⟨w', hstep, fun hwin => hnot ((ih w' hwk).mpr hwin)⟩
      · rintro ⟨w', hstep, hnot⟩
        have hlt := rewriteStep_length_lt hG hstep
        have hwk : w'.length ≤ k := by omega
        exact ⟨w', hstep, fun hwin => hnot ((ih w' hwk).mp hwin)⟩

theorem isWinningPosFuel_add_iff {G : RewriteGame}
    (hG : validStronglyTerminatingGame G = true)
    (d : Nat) :
    ∀ (m : Nat) (w : List Nat), w.length ≤ m →
      (IsWinningPosFuel G (m + d) w ↔ IsWinningPosFuel G m w) := by
  induction d with
  | zero => intro m w _; exact Iff.rfl
  | succ d ih =>
      intro m w hm
      have hstep : IsWinningPosFuel G (m + d + 1) w ↔ IsWinningPosFuel G (m + d) w :=
        isWinningPosFuel_succ_iff hG (m + d) w (by omega)
      have hprev := ih m w hm
      exact Iff.trans hstep hprev

theorem isWinningPosFuel_eq_of_le {G : RewriteGame}
    (hG : validStronglyTerminatingGame G = true)
    {k : Nat} {w : List Nat} (hk : w.length ≤ k) :
    IsWinningPosFuel G k w ↔ IsWinningPos G w := by
  have heq : w.length + (k - w.length) = k := by omega
  rw [← heq]
  exact isWinningPosFuel_add_iff hG (k - w.length) w.length w (by omega)

/-- Exact impartial-game recurrence for `IsWinningPos` on strongly terminating games. -/
theorem isWinningPos_iff {G : RewriteGame}
    (hG : validStronglyTerminatingGame G = true) (w : List Nat) :
    IsWinningPos G w ↔
      ∃ w' : List Nat, RewriteStep G w w' ∧ ¬ IsWinningPos G w' := by
  cases hlen : w.length with
  | zero =>
      have h0 : IsWinningPos G w = IsWinningPosFuel G 0 w := by
        dsimp only [IsWinningPos]
        rw [hlen]
      rw [h0]
      dsimp only [IsWinningPosFuel]
      constructor
      · intro hf; exact False.elim hf
      · rintro ⟨w', hstep, _⟩
        have hlt := rewriteStep_length_lt hG hstep
        omega
  | succ m =>
      have hm : IsWinningPos G w = IsWinningPosFuel G (m + 1) w := by
        dsimp only [IsWinningPos]
        rw [hlen]
      rw [hm]
      dsimp only [IsWinningPosFuel]
      constructor
      · rintro ⟨w', hstep, hnot⟩
        have hlt := rewriteStep_length_lt hG hstep
        have hwk : w'.length ≤ m := by omega
        exact ⟨w', hstep, fun hwin => hnot ((isWinningPosFuel_eq_of_le hG hwk).mpr hwin)⟩
      · rintro ⟨w', hstep, hnot⟩
        have hlt := rewriteStep_length_lt hG hstep
        have hwk : w'.length ≤ m := by omega
        exact ⟨w', hstep, fun hwin => hnot ((isWinningPosFuel_eq_of_le hG hwk).mp hwin)⟩

/-! ### Finite Deterministic Automata and Regular Word Languages -/

structure FiniteWordDFA where
  numStates : Nat
  statesPos : 1 ≤ numStates
  start : Nat
  startLt : start < numStates
  accept : Nat → Bool
  step : Nat → Nat → Nat
  stepLt : ∀ q a : Nat, q < numStates → step q a < numStates

def runWordDFA (D : FiniteWordDFA) : Nat → List Nat → Nat
  | q, [] => q
  | q, a :: rest => runWordDFA D (D.step q a) rest

/-- A language `L` over `{0, ..., alpha - 1}` is regular iff some finite DFA recognizes
    `L` on all valid words `w ∈ {0, ..., alpha - 1}^*`. -/
def IsRegularWordLang (alpha : Nat) (L : List Nat → Prop) : Prop :=
  ∃ D : FiniteWordDFA, ∀ w : List Nat,
    allLt alpha w = true → (L w ↔ D.accept (runWordDFA D D.start w) = true)

/-! ### Prefix-Free Encoding of Rewrite Games and Open Conjecture -/

def encodeRewriteRule (r : RewriteRule) : List Bool :=
  encodeListPF encodeNatPF r.lhs ++ encodeListPF encodeNatPF r.rhs

theorem prefixInj_encodeRewriteRule : PrefixInj encodeRewriteRule := by
  intro a b r₁ r₂ heq
  rcases a with ⟨la, ra⟩
  rcases b with ⟨lb, rb⟩
  dsimp only [encodeRewriteRule] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF la lb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeListPF prefixInj_encodeNatPF ra rb r₁ r₂ h1
  exact ⟨rfl, h2⟩

def encodeRewriteGame (G : RewriteGame) : List Bool :=
  encodeNatPF G.alpha ++ encodeListPF encodeRewriteRule G.rules

theorem prefixInj_encodeRewriteGame : PrefixInj encodeRewriteGame := by
  intro a b r₁ r₂ heq
  rcases a with ⟨aa, ra⟩
  rcases b with ⟨ab, rb⟩
  dsimp only [encodeRewriteGame] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF aa ab _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeListPF prefixInj_encodeRewriteRule ra rb r₁ r₂ h1
  exact ⟨rfl, h2⟩

theorem encodeRewriteGame_injective : Function.Injective encodeRewriteGame := by
  intro a b heq
  have ha : encodeRewriteGame a ++ [] = encodeRewriteGame b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeRewriteGame a b [] [] ha).1

/-- Decision language of Problem 34 (Duchêne, Marsault, Parreau, and Rigo, DMTCS 2020 /
    `arXiv:1902.07011v4`, Section 5.4): encodings of strongly terminating string-rewriting
    games whose winning-position set is regular. -/
def RegularWinningPositionsLang : Language :=
  fun x => ∃ G : RewriteGame,
    validStronglyTerminatingGame G = true ∧
    x = encodeRewriteGame G ∧
    IsRegularWordLang G.alpha (IsWinningPos G)

/--
**SE1043 (`arXiv:1902.07011v4`, Section 5.4, Problem 34 & Conjecture 35):**
No total halting deterministic Turing machine decides whether the winning-position language
of a strongly terminating string-rewriting game is regular.
-/
def SE1043_OpenConjecture : Prop :=
  ¬ TotalHaltingDecides RegularWinningPositionsLang

/-! ### Non-Vacuity Sanity Witness -/

/-- Sanity witness: the single-rule strongly terminating game `{0 -> eps}` over unary
    alphabet `{0}` has winning positions equal to odd-length words, recognized by an
    explicit 2-state parity DFA. -/
theorem se1043_sanity_witness :
    ∃ G : RewriteGame,
      validStronglyTerminatingGame G = true ∧
      IsRegularWordLang G.alpha (IsWinningPos G) := by
  let r0 : RewriteRule := { lhs := [0], rhs := [] }
  let G0 : RewriteGame := { alpha := 1, rules := [r0] }
  have hG0 : validStronglyTerminatingGame G0 = true := rfl
  have hodd_aux : ∀ (n : Nat) (w : List Nat),
      w.length = n → allLt 1 w = true →
      (IsWinningPos G0 w ↔ w.length % 2 = 1) := by
    intro n
    refine Nat.strongRecOn
      (motive := fun n => ∀ w : List Nat,
        w.length = n → allLt 1 w = true → (IsWinningPos G0 w ↔ w.length % 2 = 1)) n ?_
    intro n ih w hn hall
    rw [isWinningPos_iff hG0 w]
    constructor
    · rintro ⟨w', hstep, hnot⟩
      rcases hstep with ⟨r, p, s, hr, hw, hw'⟩
      dsimp only [G0, InRuleList] at hr
      have hr0 : r = r0 := by
        cases hr with
        | inl h => exact h
        | inr h => exact False.elim h
      subst hr0
      have hl1 : r0.lhs.length = 1 := rfl
      have hl2 : r0.rhs.length = 0 := rfl
      have hlen : w'.length + 1 = w.length := by
        subst hw
        subst hw'
        rw [List.length_append, List.length_append, List.length_append, List.length_append,
          hl1, hl2]
        omega
      have hall_w : allLt 1 (p ++ r0.lhs ++ s) = true := by
        rw [← hw]
        exact hall
      have hsplit1 := (allLt_append_iff 1 (p ++ r0.lhs) s).mp hall_w
      have hsplit2 := (allLt_append_iff 1 p r0.lhs).mp hsplit1.1
      have hall_w' : allLt 1 w' = true := by
        rw [hw']
        have hps : allLt 1 (p ++ r0.rhs) = true :=
          (allLt_append_iff 1 p r0.rhs).mpr ⟨hsplit2.1, rfl⟩
        exact (allLt_append_iff 1 (p ++ r0.rhs) s).mpr ⟨hps, hsplit1.2⟩
      have hih := ih w'.length (by omega) w' rfl hall_w'
      have hw'even : ¬ (w'.length % 2 = 1) := fun h => hnot (hih.mpr h)
      omega
    · intro hmod
      cases w with
      | nil =>
          have hl0 : ([] : List Nat).length = 0 := rfl
          rw [hl0] at hmod
          omega
      | cons a rest =>
          dsimp only [allLt] at hall
          cases ha : decide (a < 1) <;> rw [ha] at hall
          · cases hall
          · have ha0 : a = 0 := by
              have hlt := of_decide_eq_true ha
              omega
            subst ha0
            have hstep : RewriteStep G0 (0 :: rest) rest :=
              ⟨r0, [], rest, Or.inl rfl, rfl, rfl⟩
            refine ⟨rest, hstep, ?_⟩
            have hl_cons : (0 :: rest).length = rest.length + 1 := rfl
            rw [hl_cons] at hn hmod
            have hih := ih rest.length (by omega) rest rfl hall
            intro hwin
            have hrmod := hih.mp hwin
            omega
  let D0 : FiniteWordDFA :=
    { numStates := 2
      statesPos := by decide
      start := 0
      startLt := by decide
      accept := fun q => q == 1
      step := fun q _ => match q with | 0 => 1 | _ => 0
      stepLt := by
        intro q _ _
        cases q with
        | zero => show (1 : Nat) < 2; omega
        | succ _ => show (0 : Nat) < 2; omega }
  have hdfa : ∀ (w : List Nat) (q : Nat), q < 2 →
      runWordDFA D0 q w = (q + w.length) % 2 := by
    intro w
    induction w with
    | nil =>
        intro q hq
        have hnil : runWordDFA D0 q [] = q := rfl
        have hl0 : ([] : List Nat).length = 0 := rfl
        rw [hnil, hl0]
        omega
    | cons a rest ih =>
        intro q hq
        have hcons : runWordDFA D0 q (a :: rest) = runWordDFA D0 (D0.step q a) rest := rfl
        have hl_cons : (a :: rest).length = rest.length + 1 := rfl
        have hstep_lt : D0.step q a < 2 := D0.stepLt q a hq
        rw [hcons, hl_cons, ih (D0.step q a) hstep_lt]
        cases q with
        | zero =>
            have hs0 : D0.step 0 a = 1 := rfl
            rw [hs0]
            omega
        | succ q' =>
            have hq0 : q' = 0 := by omega
            subst hq0
            have hs1 : D0.step 1 a = 0 := rfl
            rw [hs1]
            omega
  refine ⟨G0, hG0, D0, ?_⟩
  intro w hw
  rw [hodd_aux w.length w rfl hw]
  have hval : runWordDFA D0 0 w = (0 + w.length) % 2 := hdfa w D0.start D0.startLt
  change w.length % 2 = 1 ↔ (runWordDFA D0 0 w == 1) = true
  rw [hval, beq_iff_eq]
  constructor <;> intro <;> omega

end DriveCurated.Batch250.SE1043
