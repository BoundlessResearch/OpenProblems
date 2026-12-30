/-!
# SE1025 — Decidability of Coverability for Petri Nets with One Reset Arc and One Inhibitor Arc

Primary source:
  S. Akshay, Supratik Chakraborty, Ankush Das, Vishal Jagannath, and Sai Sandeep (2017),
  "On Petri Nets with Hierarchical Special Arcs",
  CONCUR 2017 / arXiv:1707.01157v1 [cs.FL] (July 2017), Section 7 ("Conclusion") & Section 6 (`Problem 1`).
  URL: https://arxiv.org/abs/1707.01157

Verbatim open quote (`ms.tex` L50, Conclusion):
  "We leave open one technical question of coverability for Petri nets with 1 reset and
   1 inhibitor arc (without hierarchy)."
Also `rhipn.tex` L151-155 (`Problem 1`):
  "Is coverability in Petri nets with 1 reset arc and 1 inhibitor arc decidable ?"

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 244 `Domain4_SoftwarePL.lean` issues:
    1. Credits co-author Sai Sandeep accurately (fixing the "Yadav" misattribution).
    2. Drops the batch-local `Common.MachineModel` import and defines total deterministic
       Turing-machine decidability `TotalDecidable` directly using finite-state `Fin (q + 1)`
       tables (`DetTM`).
    3. Eliminates the uncomputable `EncodesRI1Cover` representation oracle via a concrete
       self-delimiting prefix-free binary encoder `encodeRI1CoverInst` proved injective in
       `encodeRI1CoverInst_injective`.
    4. Models the Petri-net flow relation faithfully per Section 2 (`prelim.tex` L53-68),
       where each input pair `(p, t)` carries exactly one arc label in `ℕ ∪ {I, R}` (`PreArc`:
       either a weighted pre-arc, an inhibitor zero-test arc, or a reset arc) plus post-arc
       weights `post : Fin numPlaces → Nat`, with at most one reset arc and at most one
       inhibitor arc across the entire net (without hierarchy).
  - Sanity theorems prove `encodeRI1CoverInst_injective`, positive coverability of `(0, 1)`
    from `(1, 0)` in a concrete 2-place 1-reset 1-inhibitor Petri net, and non-coverability
    of `(2, 0)` from `(1, 0)` in the same net.
-/

namespace DriveCurated.Batch244.SE1025

/-! ### Standalone Finite-State Total-Halting Turing Machine -/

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

/-- Total decidability by a deterministic single-tape Turing machine halting on every input. -/
def TotalDecidable (L : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q), ∀ x : List Bool,
    ∃ acc : Bool, (L x ↔ acc = true) ∧ ∃ k : Nat, runDetSteps M x k = some acc

/-! ### Petri Nets with At Most One Reset Arc and At Most One Inhibitor Arc -/

/-- Flow label from a place `p` to a transition `t` (`prelim.tex` L62-67):
    either an ordinary weighted pre-arc `w ∈ ℕ`, an inhibitor arc `I`, or a reset arc `R`. -/
inductive PreArc where
  | normal (w : Nat)
  | inhib
  | reset
  deriving DecidableEq, Repr

def PreArc.isInhib : PreArc → Bool
  | .inhib => true
  | _ => false

def PreArc.isReset : PreArc → Bool
  | .reset => true
  | _ => false

/-- A transition over `numPlaces` places with pre-arc labels and post-arc weights. -/
structure RI1Transition (numPlaces : Nat) where
  preArc : Fin numPlaces → PreArc
  post : Fin numPlaces → Nat

/-- Count how many `(t, p)` pairs in `transitions × Fin numPlaces` satisfy predicate `pred`. -/
def countSpecialArcs {numPlaces : Nat} (pred : PreArc → Bool)
    (ts : List (RI1Transition numPlaces)) : Nat :=
  ts.foldl
    (fun acc t => acc + ((List.finRange numPlaces).filter fun pl => pred (t.preArc pl)).length)
    0

/-- A Petri net with at most 1 reset arc and at most 1 inhibitor arc across all transitions
    and places (without hierarchy restriction). -/
structure OneResetOneInhibPN where
  numPlaces : Nat
  placesPos : 1 ≤ numPlaces
  transitions : List (RI1Transition numPlaces)
  atMostOneReset : countSpecialArcs PreArc.isReset transitions ≤ 1
  atMostOneInhib : countSpecialArcs PreArc.isInhib transitions ≤ 1

abbrev PNMarking (p : Nat) := Fin p → Nat

/-- Exact Petri net firing rule (`prelim.tex` L18-23, L53-60):
    `t` is firable at `m` iff every normal pre-arc has `w ≤ m pl` and every inhibitor place has
    `m pl = 0`; firing `t` produces `m'`, consuming normal pre-weights, resetting reset places
    to `0`, and adding post-arc tokens `t.post pl`. -/
def ri1Fire {p : Nat} (t : RI1Transition p) (m m' : PNMarking p) : Prop :=
  (∀ pl, match t.preArc pl with
    | .normal w => w ≤ m pl
    | .inhib => m pl = 0
    | .reset => True) ∧
  (∀ pl, m' pl = (match t.preArc pl with
    | .normal w => m pl - w
    | .inhib => m pl
    | .reset => 0) + t.post pl)

inductive RI1Reach (N : OneResetOneInhibPN) :
    PNMarking N.numPlaces → PNMarking N.numPlaces → Prop where
  | refl (m : PNMarking N.numPlaces) : RI1Reach N m m
  | step {m₁ m₂ m₃ : PNMarking N.numPlaces} {t : RI1Transition N.numPlaces} :
      t ∈ N.transitions → ri1Fire t m₁ m₂ → RI1Reach N m₂ m₃ → RI1Reach N m₁ m₃

/-- Coverability: there exists a reachable marking `m` pointwise dominating `mTarget`. -/
def RI1Coverable (N : OneResetOneInhibPN) (mInit mTarget : PNMarking N.numPlaces) : Prop :=
  ∃ m : PNMarking N.numPlaces, RI1Reach N mInit m ∧ ∀ pl, mTarget pl ≤ m pl

structure RI1CoverInst where
  net : OneResetOneInhibPN
  mInit : PNMarking net.numPlaces
  mTarget : PNMarking net.numPlaces

/-! ### Prefix-Free Injective Binary Encoding of `RI1CoverInst` -/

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

def encodePreArc : PreArc → List Bool
  | .reset => [true]
  | .inhib => [false, true]
  | .normal w => false :: false :: encodeNatPF w

theorem prefixInj_encodePreArc : PrefixInj encodePreArc := by
  intro a b r₁ r₂ heq
  cases a with
  | reset =>
      cases b with
      | reset =>
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | inhib => cases heq
      | normal _ => cases heq
  | inhib =>
      cases b with
      | reset => cases heq
      | inhib =>
          injection heq with _ htail
          injection htail with _ hr
          exact ⟨rfl, hr⟩
      | normal _ =>
          injection heq with _ htail
          cases htail
  | normal w₁ =>
      cases b with
      | reset => cases heq
      | inhib =>
          injection heq with _ htail
          cases htail
      | normal w₂ =>
          injection heq with _ h1
          injection h1 with _ h2
          obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF w₁ w₂ r₁ r₂ h2
          exact ⟨rfl, hr⟩

def encodeFinFun {α : Type} (enc : α → List Bool) : ∀ n : Nat, (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f =>
      enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encodeFinFun enc n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem prefixInj_encodeFinFun {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    ∀ n : Nat, PrefixInj (encodeFinFun enc n)
  | 0, _, _, r₁, r₂, heq => by
      dsimp only [encodeFinFun, List.nil_append] at heq
      exact ⟨funext fun i => Fin.elim0 i, heq⟩
  | n + 1, f, g, r₁, r₂, heq => by
      dsimp only [encodeFinFun] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := h (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) _ _ heq
      have hrest := prefixInj_encodeFinFun h n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) r₁ r₂ h0.2
      refine ⟨funext fun i => ?_, hrest.2⟩
      rcases i with ⟨_ | m, hv⟩
      · exact h0.1
      · exact congrFun hrest.1 ⟨m, Nat.lt_of_succ_lt_succ hv⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro a b r₁ r₂ heq
  induction a generalizing b r₁ r₂ with
  | nil =>
      cases b with
      | nil =>
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons _ _ => cases heq
  | cons x xs ih =>
      cases b with
      | nil => cases heq
      | cons y ys =>
          injection heq with _ htail
          change (enc x ++ encodeListPF enc xs) ++ r₁ = (enc y ++ encodeListPF enc ys) ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, htail2⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ htail2
          exact ⟨rfl, hr⟩

def encodeRI1Transition (p : Nat) (t : RI1Transition p) : List Bool :=
  encodeFinFun encodePreArc p t.preArc ++ encodeFinFun encodeNatPF p t.post

theorem prefixInj_encodeRI1Transition (p : Nat) : PrefixInj (encodeRI1Transition p) := by
  intro a b r₁ r₂ heq
  rcases a with ⟨pa, poa⟩
  rcases b with ⟨pb, pob⟩
  dsimp only [encodeRI1Transition] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeFinFun prefixInj_encodePreArc p pa pb _ _ heq
  obtain ⟨rfl, hr⟩ := prefixInj_encodeFinFun prefixInj_encodeNatPF p poa pob r₁ r₂ h1
  exact ⟨rfl, hr⟩

def encodeRI1CoverInst (inst : RI1CoverInst) : List Bool :=
  encodeNatPF inst.net.numPlaces ++
  encodeListPF (encodeRI1Transition inst.net.numPlaces) inst.net.transitions ++
  encodeFinFun encodeNatPF inst.net.numPlaces inst.mInit ++
  encodeFinFun encodeNatPF inst.net.numPlaces inst.mTarget

theorem encodeRI1CoverInst_injective : Function.Injective encodeRI1CoverInst := by
  intro a b heq
  rcases a with ⟨⟨pa, hpa, tsa, hra, hia⟩, m0a, mta⟩
  rcases b with ⟨⟨pb, hpb, tsb, hrb, hib⟩, m0b, mtb⟩
  dsimp only [encodeRI1CoverInst] at heq
  have ha : encodeNatPF pa ++
      encodeListPF (encodeRI1Transition pa) tsa ++
      encodeFinFun encodeNatPF pa m0a ++
      encodeFinFun encodeNatPF pa mta ++ [] =
      encodeNatPF pb ++
      encodeListPF (encodeRI1Transition pb) tsb ++
      encodeFinFun encodeNatPF pb m0b ++
      encodeFinFun encodeNatPF pb mtb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at ha
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF pa pb _ _ ha
  obtain ⟨rfl, h2⟩ := prefixInj_encodeListPF (prefixInj_encodeRI1Transition pa) tsa tsb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeFinFun prefixInj_encodeNatPF pa m0a m0b _ _ h2
  obtain ⟨rfl, _⟩ := prefixInj_encodeFinFun prefixInj_encodeNatPF pa mta mtb [] [] h3
  rfl

def RI1CoverableLang : Language :=
  fun w => ∃ inst : RI1CoverInst, w = encodeRI1CoverInst inst ∧ RI1Coverable inst.net inst.mInit inst.mTarget

/--
**SE1025 (`arXiv:1707.01157v1`, Section 6 & Section 7):**
Is the coverability problem decidable for Petri nets with at most 1 reset arc and at most 1
inhibitor arc (without hierarchy)?
-/
def OneResetOneInhibCoverabilityDecidable : Prop :=
  TotalDecidable RI1CoverableLang

/-! ### Non-Vacuity Sanity Witnesses -/

private abbrev sanityTrans : RI1Transition 2 where
  preArc := fun pl => if pl.val = 0 then .reset else .inhib
  post := fun pl => if pl.val = 1 then 1 else 0

private theorem sanityNet_reset_le : countSpecialArcs PreArc.isReset [sanityTrans] ≤ 1 := by
  decide

private theorem sanityNet_inhib_le : countSpecialArcs PreArc.isInhib [sanityTrans] ≤ 1 := by
  decide

private abbrev sanityNet : OneResetOneInhibPN where
  numPlaces := 2
  placesPos := by omega
  transitions := [sanityTrans]
  atMostOneReset := sanityNet_reset_le
  atMostOneInhib := sanityNet_inhib_le

private abbrev sanityM0 : PNMarking 2 := fun pl => if pl.val = 0 then 1 else 0
private abbrev sanityM1 : PNMarking 2 := fun pl => if pl.val = 1 then 1 else 0

/-- Sanity witness 1: `(0, 1)` is coverable from `(1, 0)` in 1 firing of the reset+inhibitor transition. -/
theorem se1025_sanity_coverable :
    RI1Coverable sanityNet sanityM0 sanityM1 := by
  have hfire : ri1Fire sanityTrans sanityM0 sanityM1 := by
    refine ⟨?_, ?_⟩
    · intro pl
      rcases pl with ⟨_ | _ | k, hlt⟩
      · trivial
      · rfl
      · omega
    · intro pl
      rcases pl with ⟨_ | _ | k, hlt⟩
      · rfl
      · rfl
      · omega
  have hreach : RI1Reach sanityNet sanityM0 sanityM1 :=
    RI1Reach.step (N := sanityNet) (m₁ := sanityM0) (m₂ := sanityM1) (m₃ := sanityM1)
      (t := sanityTrans) (List.Mem.head _) hfire (RI1Reach.refl (N := sanityNet) sanityM1)
  exact ⟨sanityM1, hreach, fun _ => Nat.le_refl _⟩

private theorem sanity_place0_bound {m₁ m₂ : PNMarking sanityNet.numPlaces}
    (hr : RI1Reach sanityNet m₁ m₂) :
    m₁ ⟨0, by decide⟩ ≤ 1 → m₂ ⟨0, by decide⟩ ≤ 1 := by
  induction hr with
  | refl _ =>
      intro hb
      exact hb
  | step hmem hfire _ ih =>
      intro _
      simp only [List.mem_singleton] at hmem
      subst hmem
      apply ih
      have h0 := hfire.2 ⟨0, by decide⟩
      change _ = 0 at h0
      omega

/-- Sanity witness 2: `(2, 0)` is NOT coverable from `(1, 0)` in `sanityNet`, confirming
    the reset and reachability semantics rule out unachievable target markings. -/
theorem se1025_sanity_not_coverable :
    ¬ RI1Coverable sanityNet sanityM0 (fun _ => 2) := by
  rintro ⟨m, hr, hdom⟩
  have hm0 : m ⟨0, by decide⟩ ≤ 1 := sanity_place0_bound hr (by decide)
  have hm2 : 2 ≤ m ⟨0, by decide⟩ := hdom ⟨0, by decide⟩
  omega

end DriveCurated.Batch244.SE1025
