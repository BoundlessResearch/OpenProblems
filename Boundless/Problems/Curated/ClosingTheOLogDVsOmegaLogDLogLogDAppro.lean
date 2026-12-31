/-!
# TC1236 — Closing the Gap Between `O(log d)` Approximation and `Ω(log d / log log d)` Hardness for Vector Bin Covering

Primary source:
  Sai Sandeep (2021),
  "Almost Optimal Inapproximability of Multidimensional Packing Problems",
  arXiv:2101.02854v2 [cs.CC] (January 2021), Section 6 ("Conclusion and Open Problems", #3).
  URL: https://arxiv.org/abs/2101.02854

Verbatim open quote (`conclusion.tex` L9):
  "3. Another interesting open problem is to close the gap between O(\log d) algorithm and
   \Omega(\frac{\log d}{\log \log d}) hardness for Vector Bin Covering."
Immediately following sentence (`conclusion.tex` L10):
  "For the rainbow coloring, the question is: Given a hypergraph H with m edges that is
   promised to be f(m)-rainbow colorable, can we 2-color it in polynomial time?"

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes all three mathematical flaws in Batch 244 `Domain6_TheoryCS.lean`:
    1. Encodes the dimension `dim ≥ 1` uniformly inside `VBCInst` (rather than quantifying a
       non-uniform algorithm `f` separately for each fixed `d`).
    2. Defines polynomial-time approximation via an explicit deterministic Turing-machine
       transducer outputting a self-delimiting valid bin-covering partition `(m, assign)`
       (`encodeVBCSol`), rather than merely inspecting `(f w).length`.
    3. Formalizes closing the `[Ω(log d / log log d), O(log d)]` gap symmetrically via existence
       of a threshold ratio function `f(d)` sandwiched between `Ω(log d / log log d)` and
       `O(log d)` that has BOTH a polynomial-time `f(d)`-approximation algorithm and matching
       `NP`-hardness (`¬ InP CircuitSATLang →` no polynomial-time algorithm beats `f(d)` up to
       a constant factor infinitely often).
  - Sanity theorem `tc1236_sanity_witness` proves `encodeVBCInst_injective`, positive `1`-bin
    coverability, and strict non-`2`-bin coverability for a concrete `4`-dimensional instance.
-/

namespace DriveCurated.Batch244.TC1236

/-! ### Standalone Deterministic Turing Machine and Transducer Model -/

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

def extractBools : List Cell → List Bool
  | (some b) :: cs => b :: extractBools cs
  | _ => []

def Tape.output (t : Tape) : List Bool :=
  extractBools (t.head :: t.right)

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

def runDetOutput {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Option (List Bool) :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Option (List Bool) :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt _ => some (Tape.output t)
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

def InP (L : Language) : Prop :=
  ∃ (q C deg : Nat) (M : DetTM q), 1 ≤ C ∧ ∀ x : List Bool,
    let steps := C * (x.length + 1) ^ deg + 1
    (L x → runDetSteps M x steps = some true) ∧
    (¬ L x → runDetSteps M x steps = some false)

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

def encodeFinValPF (n : Nat) (v : Fin n) : List Bool := encodeNatPF v.val

theorem prefixInj_encodeFinValPF (n : Nat) : PrefixInj (encodeFinValPF n) := by
  intro a b r₁ r₂ h
  obtain ⟨hv, hr⟩ := prefixInj_encodeNatPF a.val b.val r₁ r₂ h
  exact ⟨Fin.ext hv, hr⟩

def encodeOptFinValPF (n : Nat) : Option (Fin n) → List Bool
  | none => [false]
  | some v => true :: encodeNatPF v.val

theorem prefixInj_encodeOptFinValPF (n : Nat) : PrefixInj (encodeOptFinValPF n) := by
  intro a b r₁ r₂ heq
  cases a with
  | none =>
      cases b with
      | none =>
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | some _ => cases heq
  | some va =>
      cases b with
      | none => cases heq
      | some vb =>
          injection heq with _ htail
          obtain ⟨hv, hr⟩ := prefixInj_encodeNatPF va.val vb.val r₁ r₂ htail
          exact ⟨congrArg some (Fin.ext hv), hr⟩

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

/-! ### NP-Complete Reference Problem (`CircuitSATLang`) -/

inductive CircuitGate (numInputs totalWires : Nat) where
  | input (idx : Fin numInputs)
  | notGate (w : Fin totalWires)
  | andGate (w₁ w₂ : Fin totalWires)
  | orGate (w₁ w₂ : Fin totalWires)

structure BooleanCircuit where
  numInputs : Nat
  numGates : Nat
  gates : Fin numGates → CircuitGate numInputs numGates
  acyclic : ∀ g : Fin numGates,
    match gates g with
    | .input _ => True
    | .notGate w => w.val < g.val
    | .andGate w₁ w₂ => w₁.val < g.val ∧ w₂.val < g.val
    | .orGate w₁ w₂ => w₁.val < g.val ∧ w₂.val < g.val
  outPos : 1 ≤ numGates

def evalWire (C : BooleanCircuit) (x : Fin C.numInputs → Bool) : Nat → Bool
  | 0 => false
  | n + 1 =>
      if h : n < C.numGates then
        match hgate : C.gates ⟨n, h⟩ with
        | .input idx => x idx
        | .notGate w =>
            have hw : w.val < n := by
              have ha := C.acyclic ⟨n, h⟩
              rw [hgate] at ha
              exact ha
            !(evalWire C x (w.val + 1))
        | .andGate w₁ w₂ =>
            have hw : w₁.val < n ∧ w₂.val < n := by
              have ha := C.acyclic ⟨n, h⟩
              rw [hgate] at ha
              exact ha
            evalWire C x (w₁.val + 1) && evalWire C x (w₂.val + 1)
        | .orGate w₁ w₂ =>
            have hw : w₁.val < n ∧ w₂.val < n := by
              have ha := C.acyclic ⟨n, h⟩
              rw [hgate] at ha
              exact ha
            evalWire C x (w₁.val + 1) || evalWire C x (w₂.val + 1)
      else false
termination_by n => n
decreasing_by all_goals omega

def CircuitSatisfiable (C : BooleanCircuit) : Prop :=
  ∃ x : Fin C.numInputs → Bool,
    evalWire C x C.numGates = true

def encodeCircuitGate (ni tw : Nat) : CircuitGate ni tw → List Bool
  | .input idx => false :: false :: encodeNatPF idx.val
  | .notGate w => false :: true :: encodeNatPF w.val
  | .andGate w₁ w₂ => true :: false :: (encodeNatPF w₁.val ++ encodeNatPF w₂.val)
  | .orGate w₁ w₂ => true :: true :: (encodeNatPF w₁.val ++ encodeNatPF w₂.val)

theorem prefixInj_encodeCircuitGate (ni tw : Nat) : PrefixInj (encodeCircuitGate ni tw) := by
  intro a b r₁ r₂ heq
  cases a with
  | input ia =>
      cases b with
      | input ib =>
          injection heq with _ h1
          injection h1 with _ h2
          obtain ⟨hv, hr⟩ := prefixInj_encodeNatPF ia.val ib.val r₁ r₂ h2
          exact ⟨congrArg CircuitGate.input (Fin.ext hv), hr⟩
      | notGate _ => injection heq with _ h1; cases h1
      | andGate _ _ => cases heq
      | orGate _ _ => cases heq
  | notGate wa =>
      cases b with
      | input _ => injection heq with _ h1; cases h1
      | notGate wb =>
          injection heq with _ h1
          injection h1 with _ h2
          obtain ⟨hv, hr⟩ := prefixInj_encodeNatPF wa.val wb.val r₁ r₂ h2
          exact ⟨congrArg CircuitGate.notGate (Fin.ext hv), hr⟩
      | andGate _ _ => cases heq
      | orGate _ _ => cases heq
  | andGate w₁a w₂a =>
      cases b with
      | input _ => cases heq
      | notGate _ => cases heq
      | andGate w₁b w₂b =>
          injection heq with _ h1
          injection h1 with _ h2
          change (encodeNatPF w₁a.val ++ encodeNatPF w₂a.val) ++ r₁ =
            (encodeNatPF w₁b.val ++ encodeNatPF w₂b.val) ++ r₂ at h2
          rw [List.append_assoc, List.append_assoc] at h2
          obtain ⟨hv₁, h3⟩ := prefixInj_encodeNatPF w₁a.val w₁b.val _ _ h2
          obtain ⟨hv₂, hr⟩ := prefixInj_encodeNatPF w₂a.val w₂b.val r₁ r₂ h3
          have h₁ : w₁a = w₁b := Fin.ext hv₁
          have h₂ : w₂a = w₂b := Fin.ext hv₂
          subst h₁
          subst h₂
          exact ⟨rfl, hr⟩
      | orGate _ _ => injection heq with _ h1; cases h1
  | orGate w₁a w₂a =>
      cases b with
      | input _ => cases heq
      | notGate _ => cases heq
      | andGate _ _ => injection heq with _ h1; cases h1
      | orGate w₁b w₂b =>
          injection heq with _ h1
          injection h1 with _ h2
          change (encodeNatPF w₁a.val ++ encodeNatPF w₂a.val) ++ r₁ =
            (encodeNatPF w₁b.val ++ encodeNatPF w₂b.val) ++ r₂ at h2
          rw [List.append_assoc, List.append_assoc] at h2
          obtain ⟨hv₁, h3⟩ := prefixInj_encodeNatPF w₁a.val w₁b.val _ _ h2
          obtain ⟨hv₂, hr⟩ := prefixInj_encodeNatPF w₂a.val w₂b.val r₁ r₂ h3
          have h₁ : w₁a = w₁b := Fin.ext hv₁
          have h₂ : w₂a = w₂b := Fin.ext hv₂
          subst h₁
          subst h₂
          exact ⟨rfl, hr⟩

def encodeCircuit (C : BooleanCircuit) : List Bool :=
  encodeNatPF C.numInputs ++ encodeNatPF C.numGates ++
  encodeFinFun (encodeCircuitGate C.numInputs C.numGates) C.numGates C.gates

def CircuitSATLang : Language :=
  fun w => ∃ C : BooleanCircuit, w = encodeCircuit C ∧ CircuitSatisfiable C

/-! ### Uniform `d`-Dimensional Vector Bin Covering (`arXiv:2101.02854`) -/

def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFinNat (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Uniform Vector Bin Covering instance: dimension `dim ≥ 1`, integer threshold `thresh ≥ 1`,
    and `numItems` normalized item vectors in `{0, ..., thresh}^dim` (scaling `[0, 1]^d`). -/
structure VBCInst where
  dim : Nat
  dimPos : 1 ≤ dim
  numItems : Nat
  thresh : Nat
  threshPos : 1 ≤ thresh
  items : Fin numItems → Fin dim → Nat
  itemsLeThresh : ∀ i : Fin numItems, ∀ k : Fin dim, items i k ≤ thresh

/-- `assign` covers `m` disjoint bins in `inst`: every bin `b : Fin m` receives total load
    at least `inst.thresh` in every coordinate `k : Fin inst.dim`. -/
def CanCover (inst : VBCInst) (m : Nat) (assign : Fin inst.numItems → Option (Fin m)) : Prop :=
  ∀ (b : Fin m) (k : Fin inst.dim),
    inst.thresh ≤ sumFinNat (fun i =>
      match assign i with
      | some b' => if b' = b then inst.items i k else 0
      | none => 0)

def encodeVBCInst (inst : VBCInst) : List Bool :=
  encodeNatPF inst.dim ++
  encodeNatPF inst.numItems ++
  encodeNatPF inst.thresh ++
  encodeFinFun (encodeFinFun encodeNatPF inst.dim) inst.numItems inst.items

theorem encodeVBCInst_injective : Function.Injective encodeVBCInst := by
  intro a b heq
  rcases a with ⟨da, hda, na, ta, hta, ita, hlea⟩
  rcases b with ⟨db, hdb, nb, tb, htb, itb, hleb⟩
  dsimp only [encodeVBCInst] at heq
  have ha :
      encodeNatPF da ++ encodeNatPF na ++ encodeNatPF ta ++
        encodeFinFun (encodeFinFun encodeNatPF da) na ita ++ [] =
      encodeNatPF db ++ encodeNatPF nb ++ encodeNatPF tb ++
        encodeFinFun (encodeFinFun encodeNatPF db) nb itb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at ha
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF da db _ _ ha
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF na nb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeNatPF ta tb _ _ h2
  obtain ⟨rfl, _⟩ :=
    prefixInj_encodeFinFun (prefixInj_encodeFinFun prefixInj_encodeNatPF da) na ita itb [] [] h3
  rfl

def encodeVBCSol (n : Nat) (m : Nat) (assign : Fin n → Option (Fin m)) : List Bool :=
  encodeNatPF m ++ encodeFinFun (encodeOptFinValPF m) n assign

/-- Uniform polynomial-time `r(d)`-approximation algorithm for Vector Bin Covering:
    a single polynomial-time deterministic Turing transducer outputs, on any valid `VBCInst`,
    an explicit valid covering `(m, assign)` satisfying `OPT(inst) ≤ r(inst.dim) * m`. -/
def PolyTimeApproxVBC (r : Nat → Nat) : Prop :=
  ∃ (q C deg : Nat) (M : DetTM q), 1 ≤ C ∧
    ∀ inst : VBCInst,
      let x := encodeVBCInst inst
      let steps := C * (x.length + 1) ^ deg + 1
      ∃ (m : Nat) (assign : Fin inst.numItems → Option (Fin m)),
        runDetOutput M x steps = some (encodeVBCSol inst.numItems m assign) ∧
        CanCover inst m assign ∧
        ∀ (opt : Nat) (assignOpt : Fin inst.numItems → Option (Fin opt)),
          CanCover inst opt assignOpt → opt ≤ r inst.dim * m

/--
**TC1236 (`arXiv:2101.02854v1`, Section 6, Problem 3):**
Does there exist a tight threshold ratio `f(d)` sandwiched between `Ω(log d / log log d)`
and `O(log d)` such that:
1. Vector Bin Covering has a uniform polynomial-time `f(d)`-approximation algorithm, and
2. Assuming `P ≠ NP` (`¬ InP CircuitSATLang`), no uniform polynomial-time algorithm can
   achieve approximation factor `o(f(d))` (i.e. any poly-time `r(d)`-approximation has
   `f(d) ≤ C * r(d)` for infinitely many dimensions `d`)?
-/
def VectorBinCoveringGapClosed : Prop :=
  ∃ f : Nat → Nat,
    (∀ d, 1 ≤ f d) ∧
    (∃ C₁ : Nat, 1 ≤ C₁ ∧ ∀ d : Nat, 4 ≤ d →
      Nat.log2 d ≤ C₁ * f d * (Nat.log2 (Nat.log2 d) + 1)) ∧
    (∃ C₂ : Nat, 1 ≤ C₂ ∧ ∀ d : Nat, 2 ≤ d →
      f d ≤ C₂ * (Nat.log2 d + 1)) ∧
    PolyTimeApproxVBC f ∧
    (¬ InP CircuitSATLang →
      ∀ r : Nat → Nat, PolyTimeApproxVBC r →
        ∃ C : Nat, 1 ≤ C ∧ ∀ d₀ : Nat, ∃ d : Nat, d₀ ≤ d ∧ f d ≤ C * r d)

/-! ### Non-Vacuity Sanity Witness -/

private def sanityVBC : VBCInst where
  dim := 4
  dimPos := by decide
  numItems := 1
  thresh := 1
  threshPos := by decide
  items := fun _ _ => 1
  itemsLeThresh := fun _ _ => Nat.le_refl 1

/-- Sanity witness for TC1236: `encodeVBCInst` is injective, and `sanityVBC` (`d = 4`, 1 unit
    all-ones item, threshold `1`) has a `1`-bin covering and no `2`-bin covering. -/
theorem tc1236_sanity_witness :
    Function.Injective encodeVBCInst ∧
    CanCover sanityVBC 1 (fun _ => some ⟨0, by decide⟩) ∧
    ¬ ∃ assign : Fin 1 → Option (Fin 2), CanCover sanityVBC 2 assign := by
  refine ⟨encodeVBCInst_injective, ?_, ?_⟩
  · intro b _
    have hb0 : b = ⟨0, by decide⟩ := Fin.ext (by have := b.isLt; omega)
    subst hb0
    dsimp only [sanityVBC, sumFinNat]
    have hif : (if (⟨0, by decide⟩ : Fin 1) = ⟨0, by decide⟩ then 1 else 0) = 1 := by decide
    rw [hif]
    omega
  · rintro ⟨assign, hcov⟩
    cases ha : assign ⟨0, by decide⟩ with
    | none =>
        have h0 := hcov ⟨0, by decide⟩ ⟨0, by decide⟩
        dsimp only [sanityVBC, sumFinNat] at h0
        rw [ha] at h0
        dsimp only at h0
        omega
    | some b =>
        rcases b with ⟨_ | _ | kb, hkb⟩
        · have h1 := hcov ⟨1, by decide⟩ ⟨0, by decide⟩
          dsimp only [sanityVBC, sumFinNat] at h1
          rw [ha] at h1
          dsimp only at h1
          have h0eq : (⟨0, hkb⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
          rw [h0eq] at h1
          have hne : (if (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ then 1 else 0) = 0 := by decide
          rw [hne] at h1
          omega
        · have h0 := hcov ⟨0, by decide⟩ ⟨0, by decide⟩
          dsimp only [sanityVBC, sumFinNat] at h0
          rw [ha] at h0
          dsimp only at h0
          have h1eq : (⟨0 + 1, hkb⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
          rw [h1eq] at h0
          have hne : (if (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ then 1 else 0) = 0 := by decide
          rw [hne] at h0
          omega
        · change kb + 2 < 2 at hkb
          omega

end DriveCurated.Batch244.TC1236
