/-!
Open Problem SE1063 (`arXiv:2612.09554v1`, Section 9 Conclusion):
For every fixed number of counter places `k`, is the membership problem for
unrestricted `k`-Petri net controlled grammars (`k`-PNCGs) without erasing and
cyclic rules solvable in deterministic polynomial time (uniformly in the
grammar and input word)?

Primary Source:
- Sherzod Turaev, Nor Haniza Sarmin, and Wan Heng Fong,
  "Petri Net Controlled Grammars Revisited: Decidability, Complexity, and
  Pushdown Vector Addition Systems",
  arXiv:2612.09554v1 [cs.FL], Dec 2026, Definition 2.5 (`def:kPN`), Section 6,
  and Section 9 (Conclusion).
-/

namespace DriveCurated.Batch257.SE1063

/-- Prefix-free property for binary encodings. -/
def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2 : _, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

private theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private theorem lt_two_pow_succ : ∀ n : Nat, n < 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    have h := lt_two_pow_succ n
    change n + 1 < (2 ^ (n + 1)) * 2
    omega

private theorem bitsToNat_natToBitsAux :
    ∀ (k n : Nat), n < 2 ^ k → bitsToNat (natToBitsAux k n) = n
  | 0, n, hn => by
    change n < 1 at hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | _ + 1, 0, _ => rfl
  | k + 1, m + 1, hn => by
    have hdiv : (m + 1) / 2 < 2 ^ k := by
      change m + 1 < (2 ^ k) * 2 at hn
      omega
    have ih := bitsToNat_natToBitsAux k ((m + 1) / 2) hdiv
    simp only [natToBitsAux, bitsToNat]
    rw [ih]
    by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

private theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n :=
  bitsToNat_natToBitsAux (n + 1) n (lt_two_pow_succ n)

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

private theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro bs1
  induction bs1 with
  | nil =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have eq1 := res.1
      subst hb; subst eq1
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

def encodeOptionPF {α : Type} (ea : α → List Bool) : Option α → List Bool
  | none => [false]
  | some a => true :: ea a

theorem prefixInj_encodeOptionPF {α : Type} {ea : α → List Bool} (ha : PrefixInj ea) :
    PrefixInj (encodeOptionPF ea) := by
  intro a b r1 r2 h
  cases a with
  | none =>
    cases b with
    | none =>
      dsimp [encodeOptionPF] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | some _ =>
      dsimp [encodeOptionPF] at h
      cases h
  | some xa =>
    cases b with
    | none =>
      dsimp [encodeOptionPF] at h
      cases h
    | some xb =>
      dsimp [encodeOptionPF] at h
      injection h with _ h1
      have rx := ha xa xb r1 r2 h1
      rw [rx.1]
      exact ⟨rfl, rx.2⟩

def encodePairPF {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool
  | (a, b) => ea a ++ eb b

theorem prefixInj_encodePairPF {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : PrefixInj ea) (hb : PrefixInj eb) : PrefixInj (encodePairPF ea eb) := by
  intro p1 p2 r1 r2 h
  cases p1 with | mk a1 b1 =>
  cases p2 with | mk a2 b2 =>
  dsimp [encodePairPF] at h
  rw [append_assoc_local, append_assoc_local] at h
  have ra := ha a1 a2 (eb b1 ++ r1) (eb b2 ++ r2) h
  have rb := hb b1 b2 r1 r2 ra.2
  cases ra.1; cases rb.1
  exact ⟨rfl, rb.2⟩

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

theorem prefixInj_encodeListPF {α : Type} {ea : α → List Bool}
    (ha : PrefixInj ea) : PrefixInj (encodeListPF ea) := by
  intro xs
  induction xs with
  | nil =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [encodeListPF] at h
      cases h
  | cons x xs ih =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      cases h
    | cons y ys =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [append_assoc_local, append_assoc_local] at h1
      have rx := ha x y (encodeListPF ea xs ++ r1) (encodeListPF ea ys ++ r2) h1
      have rxs := ih ys r1 r2 rx.2
      cases rx.1; cases rxs.1
      exact ⟨rfl, rxs.2⟩

/-- Deterministic single-tape Turing transducer. -/
inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

/-- Grammar symbols: nonterminals `N_0, ..., N_{numNT - 1}` and terminals `a_0, ..., a_{numTerm - 1}`. -/
inductive Symbol : Type
  | nonterm (nt : Nat)
  | term (a : Nat)
  deriving DecidableEq

/-- A production rule paired with its counter arcs in the `k`-Petri net (`def:kPN`):
    `consume = some j` removes 1 token from counter `q_j` (`T_2^j`), and
    `produce = some i` adds 1 token to counter `q_i` (`T_1^i`), all arcs of weight 1. -/
structure KPNCGRule : Type where
  lhs : Nat
  rhs : List Symbol
  consume : Option Nat
  produce : Option Nat
  deriving DecidableEq

/-- Membership instance `(G, N_k, w)` for a `k`-Petri net controlled grammar. -/
structure KPNCGInst : Type where
  numNT : Nat
  numTerm : Nat
  startNT : Nat
  numCounters : Nat
  rules : List KPNCGRule
  targetWord : List Nat
  deriving DecidableEq

def encodeSymbolPF : Symbol → List Bool
  | .nonterm nt => false :: encodeNatPF nt
  | .term a => true :: encodeNatPF a

theorem prefixInj_encodeSymbolPF : PrefixInj encodeSymbolPF := by
  intro a b r1 r2 h
  cases a with
  | nonterm na =>
    cases b with
    | nonterm nb =>
      dsimp [encodeSymbolPF] at h
      injection h with _ h1
      have res := prefixInj_encodeNatPF na nb r1 r2 h1
      rw [res.1]
      exact ⟨rfl, res.2⟩
    | term _ =>
      dsimp [encodeSymbolPF] at h
      cases h
  | term ta =>
    cases b with
    | nonterm _ =>
      dsimp [encodeSymbolPF] at h
      cases h
    | term tb =>
      dsimp [encodeSymbolPF] at h
      injection h with _ h1
      have res := prefixInj_encodeNatPF ta tb r1 r2 h1
      rw [res.1]
      exact ⟨rfl, res.2⟩

def encodeRuleRaw : KPNCGRule → Nat × (List Symbol × (Option Nat × Option Nat))
  | r => (r.lhs, (r.rhs, (r.consume, r.produce)))

def encodeRulePF (r : KPNCGRule) : List Bool :=
  encodePairPF encodeNatPF
    (encodePairPF (encodeListPF encodeSymbolPF)
      (encodePairPF (encodeOptionPF encodeNatPF) (encodeOptionPF encodeNatPF)))
    (encodeRuleRaw r)

theorem prefixInj_encodeRulePF : PrefixInj encodeRulePF := by
  intro a b r1 r2 h
  have hp :=
    (prefixInj_encodePairPF prefixInj_encodeNatPF
      (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeSymbolPF)
        (prefixInj_encodePairPF (prefixInj_encodeOptionPF prefixInj_encodeNatPF)
          (prefixInj_encodeOptionPF prefixInj_encodeNatPF))))
      (encodeRuleRaw a) (encodeRuleRaw b) r1 r2 h
  cases a; cases b
  dsimp [encodeRuleRaw] at hp
  injection hp.1 with hl hrest1
  injection hrest1 with hr hrest2
  injection hrest2 with hc hp2
  subst hl; subst hr; subst hc; subst hp2
  exact ⟨rfl, hp.2⟩

def encodeInstRaw : KPNCGInst → (Nat × Nat) × ((Nat × Nat) × (List KPNCGRule × List Nat))
  | inst => ((inst.numNT, inst.numTerm), ((inst.startNT, inst.numCounters), (inst.rules, inst.targetWord)))

def encodeInstPF (inst : KPNCGInst) : List Bool :=
  encodePairPF
    (encodePairPF encodeNatPF encodeNatPF)
    (encodePairPF
      (encodePairPF encodeNatPF encodeNatPF)
      (encodePairPF (encodeListPF encodeRulePF) (encodeListPF encodeNatPF)))
    (encodeInstRaw inst)

theorem prefixInj_encodeInstPF : PrefixInj encodeInstPF := by
  intro a b r1 r2 h
  have hp :=
    (prefixInj_encodePairPF
      (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
      (prefixInj_encodePairPF
        (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
        (prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeRulePF)
          (prefixInj_encodeListPF prefixInj_encodeNatPF))))
      (encodeInstRaw a) (encodeInstRaw b) r1 r2 h
  cases a; cases b
  dsimp [encodeInstRaw] at hp
  have h1 := congrArg (fun p => p.1.1) hp.1
  have h2 := congrArg (fun p => p.1.2) hp.1
  have h3 := congrArg (fun p => p.2.1.1) hp.1
  have h4 := congrArg (fun p => p.2.1.2) hp.1
  have h5 := congrArg (fun p => p.2.2.1) hp.1
  have h6 := congrArg (fun p => p.2.2.2) hp.1
  dsimp at h1 h2 h3 h4 h5 h6
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  exact ⟨rfl, hp.2⟩

def validSymbol (numNT numTerm : Nat) : Symbol → Bool
  | .nonterm nt => decide (nt < numNT)
  | .term a => decide (a < numTerm)

def validOptBound (k : Nat) : Option Nat → Bool
  | none => true
  | some c => decide (c < k)

/-- Counter hierarchy condition of `def:kPN` (`T_1^i ∩ T_2^j = ∅` for `i < j`):
    no transition may simultaneously add to counter `q_i` and consume from `q_j` with `i < j`. -/
def validCounterOrder : Option Nat → Option Nat → Bool
  | some i, some j => decide (j ≤ i)
  | _, _ => true

def validKPNCGRule (numNT numTerm k : Nat) (r : KPNCGRule) : Bool :=
  decide (r.lhs < numNT) &&
  decide (r.rhs ≠ []) &&
  r.rhs.all (validSymbol numNT numTerm) &&
  validOptBound k r.consume &&
  validOptBound k r.produce &&
  validCounterOrder r.produce r.consume

/-- Single-step unit derivation `A → B` via a chain rule `A → [nonterm B]`. -/
def UnitStep (rules : List KPNCGRule) (a b : Nat) : Prop :=
  ∃ r : KPNCGRule, r ∈ rules ∧ r.lhs = a ∧ r.rhs = [.nonterm b]

/-- Nonempty chain of unit derivations `A ⇒⁺ B`. -/
inductive UnitPlus (rules : List KPNCGRule) : Nat → Nat → Prop where
  | single (a b : Nat) : UnitStep rules a b → UnitPlus rules a b
  | step (a b c : Nat) : UnitStep rules a b → UnitPlus rules b c → UnitPlus rules a c

/-- A non-erasing grammar has no cyclic derivations `A ⇒⁺ A` iff `UnitPlus` is irreflexive. -/
def CycleFree (inst : KPNCGInst) : Prop :=
  ∀ a : Nat, a < inst.numNT → ¬ UnitPlus inst.rules a a

def ValidKPNCGInst (k : Nat) (inst : KPNCGInst) : Prop :=
  inst.numCounters = k ∧
  1 ≤ inst.numNT ∧
  inst.startNT < inst.numNT ∧
  inst.rules.all (validKPNCGRule inst.numNT inst.numTerm k) = true ∧
  (∀ i : Nat, i < k →
    inst.rules.any (fun r => decide (r.produce = some i)) =
    inst.rules.any (fun r => decide (r.consume = some i))) ∧
  inst.targetWord.all (fun c => decide (c < inst.numTerm)) = true ∧
  CycleFree inst

/-- One unrestricted `k`-PNCG derivation step rewriting any nonterminal occurrence in `sf`
    using rule `r` while firing its Petri-net transition on counter marking `m`. -/
def KPNCGStep (rules : List KPNCGRule)
    (sf : List Symbol) (m : Nat → Nat)
    (sf' : List Symbol) (m' : Nat → Nat) : Prop :=
  ∃ (r : KPNCGRule) (pre post : List Symbol),
    r ∈ rules ∧
    sf = pre ++ [.nonterm r.lhs] ++ post ∧
    sf' = pre ++ r.rhs ++ post ∧
    (match r.consume with | none => True | some j => 1 ≤ m j) ∧
    (let m1 := match r.consume with
      | none => m
      | some j => fun q => if q = j then m q - 1 else m q
     let m2 := match r.produce with
      | none => m1
      | some i => fun q => if q = i then m1 q + 1 else m1 q
     m' = m2)

/-- Zero-or-more-step unrestricted `k`-PNCG derivation `(sf, m) ⇒* (sf', m')`. -/
inductive KPNCGReach (rules : List KPNCGRule) :
    List Symbol → (Nat → Nat) → List Symbol → (Nat → Nat) → Prop where
  | refl (sf : List Symbol) (m : Nat → Nat) :
      KPNCGReach rules sf m sf m
  | step (sf1 : List Symbol) (m1 : Nat → Nat)
      (sf2 : List Symbol) (m2 : Nat → Nat)
      (sf3 : List Symbol) (m3 : Nat → Nat) :
      KPNCGStep rules sf1 m1 sf2 m2 →
      KPNCGReach rules sf2 m2 sf3 m3 →
      KPNCGReach rules sf1 m1 sf3 m3

/-- Membership in `L(G, N_k)`: derivation from `(S, 0)` to `(w, 0)`. -/
def InKPNCGLang (inst : KPNCGInst) : Prop :=
  KPNCGReach inst.rules [.nonterm inst.startNT] (fun _ => 0)
    (inst.targetWord.map .term) (fun _ => 0)

/--
Open Problem SE1063 (`arXiv:2612.09554v1`, Section 9 Conclusion):
For every fixed number of additional counter places `k`, is the membership problem
for unrestricted `k`-Petri net controlled grammars without erasing and cyclic rules
decidable in deterministic polynomial time (uniformly in the grammar and word)?
-/
def SE1063_FixedPlaceKPNCGUnrestrictedMembershipInP : Prop :=
  ∀ k : Nat, ∃ (tm : DetOutTM) (c d : Nat), 1 ≤ c ∧
    ∀ inst : KPNCGInst, ValidKPNCGInst k inst →
      ∃ b : Bool,
        runDetOut tm (encodeInstPF inst) (c * ((encodeInstPF inst).length + 2) ^ d) = some [b] ∧
        (b = true ↔ InKPNCGLang inst)

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

/-- `1`-PNCG generating `{ a^n b^n c^n | n ≥ 1 }` (non-context-free). -/
private def anbncnRules : List KPNCGRule :=
  [ ⟨0, [.nonterm 1, .nonterm 2], none, none⟩       -- S → A B
  , ⟨1, [.term 0, .nonterm 1, .term 1], none, some 0⟩ -- A → a A b  (+q0)
  , ⟨1, [.term 0, .term 1], none, some 0⟩             -- A → a b    (+q0)
  , ⟨2, [.term 2, .nonterm 2], some 0, none⟩          -- B → c B    (-q0)
  , ⟨2, [.term 2], some 0, none⟩                      -- B → c      (-q0)
  ]

private def instABC : KPNCGInst :=
  ⟨3, 3, 0, 1, anbncnRules, [0, 1, 2]⟩

private def instAB : KPNCGInst :=
  ⟨3, 3, 0, 1, anbncnRules, [0, 1]⟩

private theorem anbncn_no_unit_step : ∀ a b : Nat, ¬ UnitStep anbncnRules a b := by
  intro a b ⟨r, hr, _, hrhs⟩
  cases hr with
  | head => cases hrhs
  | tail _ h1 =>
    cases h1 with
    | head => cases hrhs
    | tail _ h2 =>
      cases h2 with
      | head => cases hrhs
      | tail _ h3 =>
        cases h3 with
        | head => cases hrhs
        | tail _ h4 =>
          cases h4 with
          | head => cases hrhs
          | tail _ h5 => cases h5

private theorem anbncn_cycle_free (numNT : Nat) : ∀ a : Nat, a < numNT → ¬ UnitPlus anbncnRules a a := by
  intro a _ h
  cases h with
  | single _ _ hs => exact anbncn_no_unit_step _ _ hs
  | step _ _ _ hs _ => exact anbncn_no_unit_step _ _ hs

theorem se1063_sanity_valid_abc : ValidKPNCGInst 1 instABC := by
  refine ⟨rfl, by decide, by decide, rfl, ?_, rfl, anbncn_cycle_free 3⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  rfl

theorem se1063_sanity_abc_in_lang : InKPNCGLang instABC := by
  let r0 : KPNCGRule := ⟨0, [.nonterm 1, .nonterm 2], none, none⟩
  let r2 : KPNCGRule := ⟨1, [.term 0, .term 1], none, some 0⟩
  let r4 : KPNCGRule := ⟨2, [.term 2], some 0, none⟩
  let m1 : Nat → Nat := fun q => if q = 0 then (0 : Nat) + 1 else 0
  let m2 : Nat → Nat := fun q => if q = 0 then m1 q - 1 else m1 q
  have hr0 : r0 ∈ anbncnRules := List.Mem.head _
  have hr2 : r2 ∈ anbncnRules := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hr4 : r4 ∈ anbncnRules :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have s1 : KPNCGStep anbncnRules [.nonterm 0] (fun _ => 0) [.nonterm 1, .nonterm 2] (fun _ => 0) :=
    ⟨r0, [], [], hr0, rfl, rfl, trivial, rfl⟩
  have s2 : KPNCGStep anbncnRules [.nonterm 1, .nonterm 2] (fun _ => 0)
      [.term 0, .term 1, .nonterm 2] m1 :=
    ⟨r2, [], [.nonterm 2], hr2, rfl, rfl, trivial, rfl⟩
  have hm1 : 1 ≤ m1 0 := by dsimp [m1]; omega
  have hm2 : m2 = (fun _ => 0) := by
    funext q
    by_cases hq : q = 0 <;> simp [m2, m1, hq]
  have s3 : KPNCGStep anbncnRules [.term 0, .term 1, .nonterm 2] m1
      [.term 0, .term 1, .term 2] (fun _ => 0) := by
    refine ⟨r4, [.term 0, .term 1], [], hr4, rfl, rfl, hm1, ?_⟩
    exact hm2.symm
  exact KPNCGReach.step _ _ _ _ _ _ s1
    (KPNCGReach.step _ _ _ _ _ _ s2
      (KPNCGReach.step _ _ _ _ _ _ s3
        (KPNCGReach.refl _ _)))

private def is02 : Symbol → Bool
  | .nonterm 0 => true
  | .nonterm 2 => true
  | .term 2 => true
  | _ => false

private def has02 : List Symbol → Prop
  | [] => False
  | x :: xs => is02 x = true ∨ has02 xs

private theorem has02_append_left (pre post : List Symbol) :
    has02 pre → has02 (pre ++ post) := by
  induction pre with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    rcases h with hx | hxs
    · exact Or.inl hx
    · exact Or.inr (ih hxs)

private theorem has02_append_right (pre post : List Symbol) :
    has02 post → has02 (pre ++ post) := by
  induction pre with
  | nil => exact id
  | cons _ xs ih => intro h; exact Or.inr (ih h)

private theorem has02_split (pre : List Symbol) (sym : Symbol) (post : List Symbol)
    (hsym : is02 sym = false) :
    has02 ((pre ++ [sym]) ++ post) → has02 pre ∨ has02 post := by
  induction pre with
  | nil =>
    intro h
    dsimp [has02] at h
    rcases h with hx | hpost
    · rw [hsym] at hx
      cases hx
    · exact Or.inr hpost
  | cons x xs ih =>
    intro h
    dsimp [has02] at h
    rcases h with hx | hrest
    · exact Or.inl (Or.inl hx)
    · rcases ih hrest with hpre | hpost
      · exact Or.inl (Or.inr hpre)
      · exact Or.inr hpost

private theorem step_preserves_has02 {sf sf' : List Symbol} {m m' : Nat → Nat}
    (hs : KPNCGStep anbncnRules sf m sf' m')
    (h : has02 sf) : has02 sf' := by
  rcases hs with ⟨r, pre, post, hr, rfl, rfl, _, _⟩
  cases hr with
  | head =>
    exact has02_append_left (pre ++ [.nonterm 1, .nonterm 2]) post
      (has02_append_right pre [.nonterm 1, .nonterm 2] (Or.inr (Or.inl rfl)))
  | tail _ hr1 =>
    cases hr1 with
    | head =>
      rcases has02_split pre (.nonterm 1) post rfl h with hpre | hpost
      · exact has02_append_left (pre ++ [.term 0, .nonterm 1, .term 1]) post
          (has02_append_left pre [.term 0, .nonterm 1, .term 1] hpre)
      · exact has02_append_right (pre ++ [.term 0, .nonterm 1, .term 1]) post hpost
    | tail _ hr2 =>
      cases hr2 with
      | head =>
        rcases has02_split pre (.nonterm 1) post rfl h with hpre | hpost
        · exact has02_append_left (pre ++ [.term 0, .term 1]) post
            (has02_append_left pre [.term 0, .term 1] hpre)
        · exact has02_append_right (pre ++ [.term 0, .term 1]) post hpost
      | tail _ hr3 =>
        cases hr3 with
        | head =>
          exact has02_append_left (pre ++ [.term 2, .nonterm 2]) post
            (has02_append_right pre [.term 2, .nonterm 2] (Or.inl rfl))
        | tail _ hr4 =>
          cases hr4 with
          | head =>
            exact has02_append_left (pre ++ [.term 2]) post
              (has02_append_right pre [.term 2] (Or.inl rfl))
          | tail _ hr5 => cases hr5

private theorem reach_preserves_has02 {sf sf' : List Symbol} {m m' : Nat → Nat}
    (hr : KPNCGReach anbncnRules sf m sf' m') :
    has02 sf → has02 sf' := by
  induction hr with
  | refl _ _ => exact id
  | step _ _ _ _ _ _ hs _ ih => exact fun h => ih (step_preserves_has02 hs h)

theorem se1063_sanity_ab_not_in_lang : ¬ InKPNCGLang instAB := by
  intro h
  have h1 := reach_preserves_has02 h (Or.inl rfl)
  dsimp [instAB, has02, is02] at h1
  rcases h1 with ha | h1
  · cases ha
  · rcases h1 with hb | h1
    · cases hb
    · cases h1

/-- Two-cycle grammar `A → B, B → A` is properly rejected by `CycleFree`. -/
private def cyc2Inst : KPNCGInst :=
  ⟨2, 1, 0, 0,
    [ ⟨0, [.nonterm 1], none, none⟩
    , ⟨1, [.nonterm 0], none, none⟩ ],
    [0]⟩

theorem se1063_sanity_two_cycle_rejected : ¬ ValidKPNCGInst 0 cyc2Inst := by
  intro ⟨_, _, _, _, _, _, hcf⟩
  have h01 : UnitStep cyc2Inst.rules 0 1 :=
    ⟨⟨0, [.nonterm 1], none, none⟩, List.Mem.head _, rfl, rfl⟩
  have h10 : UnitStep cyc2Inst.rules 1 0 :=
    ⟨⟨1, [.nonterm 0], none, none⟩, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
  exact hcf 0 (by decide) (UnitPlus.step 0 1 0 h01 (UnitPlus.single 1 0 h10))

end DriveCurated.Batch257.SE1063
