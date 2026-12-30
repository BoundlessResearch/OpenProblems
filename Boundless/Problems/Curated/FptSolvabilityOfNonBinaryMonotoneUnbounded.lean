/-!
# SE969: FPT Solvability of Non-Binary Monotone Unbounded-Domain CSPs With the Connector Property

Primary source:
  Peter Jonsson, Victor Lagerkvist, Jorke M. de Vlas, and Magnus Wahlström,
  "Going Beyond Twin-width? CSPs with Unbounded Domain and Few Variables",
  ICALP 2026 (LIPIcs Vol. 374, Art. 120) / arXiv:2508.16389v1 [cs.DS] (22 Aug 2025),
  Abstract, Conjecture 1.9, Section 6.2 (Def. 6.11), Section 7.3 (Lemma 7.9) & Section 8.
  URL: https://arxiv.org/abs/2508.16389

Verbatim open quote (arXiv:2508.16389v1, Abstract & Conjecture 1.9):
  "For non-binary languages, where twin-width does not apply, the polymorphism coincides with
  a notion of bounded projected grid-rank; however, we leave the FPT question for this case open."
  (Conjecture 1.9: "Monotone-CSP(Γ) is FPT if and only if Γ has the connector property.")

Formalization notes:
  - Re-formalized from scratch against arXiv:2508.16389v1, fixing two fatal bugs in Batch 226
    `Domain4_SoftwarePL.lean`:
    1. `HasBoundedProjectedGridRank` in Batch 226 was vacuously true for EVERY finite language
       `Γ` over `Fin d` (by taking `g = d`) and did not represent projected grid-rank of the
       infinite fgpp-closure. We replace it with the paper's exact, finite, elementary
       **connector ordered polymorphism property** (`HasConnectorProperty`, Def. 6.11), which
       Lemma 7.9 proves is equivalent to bounded projected grid-rank of `⟨Γ⟩^{Mo ∪ Mo'}_{fgpp}`.
    2. `encodeMonotoneUdCSP` in Batch 226 omitted `inst.constraints` completely (making the
       FPT claim provably false). We provide a full prefix-free injective binary encoding of
       `numVars`, unary `domSize` (matching Def. 3.2), and every constraint's relation index,
       variable scope, and complete monotone map table.
  - Self-contained deterministic 1-tape Turing machine model (`DetTM`) for FPT decidability
    in time `f(k) * (|enc| + 1)^c` parameterized by `k = inst.numVars`.
  - Sanity theorems prove (1) empty-constraints satisfiability, and (2) that the canonical
    non-binary open test case `R_{1/3} = {001, 010, 100}` (Section 8) satisfies
    `HasConnectorProperty`.
-/

namespace DriveCurated.Batch226.SE969

/-! ### Self-Contained Deterministic One-Tape Turing Machine Model -/

/-- Transition table entry: `(nextState, writeSymbol, moveRight)`. -/
structure TMTrans (q : Nat) where
  nextState : Fin q
  writeSym : Option Bool
  moveRight : Bool

/-- A deterministic one-tape Turing machine with `q` states, initial state `0`,
    and designated accepting state set `accept`. -/
structure DetTM where
  numStates : Nat
  statesPos : 1 ≤ numStates
  accept : Fin numStates → Bool
  step : Fin numStates → Option Bool → Option (TMTrans numStates)

/-- Execute a `DetTM` for at most `fuel` steps starting at head position `0` in state `0`. -/
def DetTM.runAux (M : DetTM) : Nat → Fin M.numStates → Int → (Int → Option Bool) → Bool
  | 0, st, _, _ => M.accept st
  | fuel + 1, st, head, tape =>
    match M.step st (tape head) with
    | none => M.accept st
    | some tr =>
      let tape' : Int → Option Bool := fun i => if i = head then tr.writeSym else tape i
      let head' : Int := if tr.moveRight then head + 1 else head - 1
      M.runAux fuel tr.nextState head' tape'

/-- Initialize tape with Boolean input `bs` at cells `0, 1, ..., bs.length - 1` and `none` elsewhere. -/
def initTape (bs : List Bool) : Int → Option Bool :=
  fun i =>
    if h : 0 ≤ i ∧ i.toNat < bs.length then
      some (bs[i.toNat]'h.2)
    else
      none

/-- Run `M` on Boolean input `bs` for at most `steps` steps. -/
def DetTM.run (M : DetTM) (steps : Nat) (bs : List Bool) : Bool :=
  M.runAux steps ⟨0, M.statesPos⟩ 0 (initTape bs)

/-! ### Prefix-Free Binary Encoding Helpers -/

/-- Binary digits of `n` (LSB first, terminating by `Nat.div_lt_self`). -/
def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let m := n + 1
    (m % 2 == 1) :: natToBits (m / 2)
termination_by n => n

/-- Self-delimiting (doubled-bit + `01` terminator) binary encoding of a natural number. -/
def encodeNatBin (n : Nat) : List Bool :=
  (natToBits n).flatMap (fun b => [b, b]) ++ [false, true]

/-- Unary encoding of a natural number (`n` copies of `true` followed by `false`). -/
def encodeNatUnary (n : Nat) : List Bool :=
  List.replicate n true ++ [false]

/-- Self-delimiting encoding of a list of natural numbers. -/
def encodeNatList (xs : List Nat) : List Bool :=
  encodeNatBin xs.length ++ xs.flatMap encodeNatBin

/-! ### Monotone Unbounded-Domain CSPs and the Connector Property (`arXiv:2508.16389v1`) -/

/-- A finite-domain constraint relation of arity `r` over ordered base domain `Fin d`. -/
structure BaseRelation (d r : Nat) where
  tuples : List (Fin r → Fin d)

/-- A finite non-binary constraint language over ordered base domain `Fin d`
    (at least one relation has arity `r ≥ 3`). -/
structure FiniteConstraintLang (d : Nat) where
  arities : List Nat
  rels : (i : Fin arities.length) → BaseRelation d (arities.get i)
  hasNonBinary : ∃ i : Fin arities.length, arities.get i ≥ 3

/-- A monotone unary map `m : Fin D → Fin d` respecting the natural linear order. -/
structure MonotoneMap (D d : Nat) where
  fn : Fin D → Fin d
  mono : ∀ x y : Fin D, x.val ≤ y.val → (fn x).val ≤ (fn y).val

/-- An instance of `udCSP(Γ, Mo) = Monotone-CSP(Γ)` with `numVars` variables over domain
    `Fin domSize` (`domSize ≥ 1`, given in unary per Def. 3.2). -/
structure MonotoneUdCSPInstance {d : Nat} (Gamma : FiniteConstraintLang d) where
  numVars : Nat
  domSize : Nat
  domPos : domSize ≥ 1
  constraints : List (Sigma fun (i : Fin Gamma.arities.length) =>
    (Fin (Gamma.arities.get i) → Fin numVars × MonotoneMap domSize d))

/-- Satisfiability of a monotone unbounded-domain CSP instance. -/
def MonotoneUdCSPInstance.IsSatisfiable {d : Nat} {Gamma : FiniteConstraintLang d}
    (inst : MonotoneUdCSPInstance Gamma) : Prop :=
  ∃ val : Fin inst.numVars → Fin inst.domSize,
    ∀ c ∈ inst.constraints,
      let idx := c.1
      let scope := c.2
      ∃ t ∈ (Gamma.rels idx).tuples,
        ∀ j : Fin (Gamma.arities.get idx),
          (scope j).2.fn (val (scope j).1) = t j

/-- A map `h : Fin 3 → Fin d` is monotone or anti-monotone (`Mo ∪ Mo'`). -/
def IsMonoOrAntiMono {d : Nat} (h : Fin 3 → Fin d) : Prop :=
  ((h ⟨0, by decide⟩).val ≤ (h ⟨1, by decide⟩).val ∧ (h ⟨1, by decide⟩).val ≤ (h ⟨2, by decide⟩).val) ∨
  ((h ⟨2, by decide⟩).val ≤ (h ⟨1, by decide⟩).val ∧ (h ⟨1, by decide⟩).val ≤ (h ⟨0, by decide⟩).val)

/-- Coordinate-wise applicability of the 5-ary connector ordered polymorphism pattern `con`
    (`con(0,0,1,2,2) = 0`, `con(0,2,1,0,2) = 1`) via a monotone or anti-monotone map
    `h : Fin 3 → Fin d` (`arXiv:2508.16389v1`, Defs. 3.17 & 6.11). -/
def MatchesConnectorCoord {d : Nat} (a1 a2 a3 a4 a5 out : Fin d) : Prop :=
  ∃ h : Fin 3 → Fin d, IsMonoOrAntiMono h ∧
    let v0 := h ⟨0, by decide⟩
    let v1 := h ⟨1, by decide⟩
    let v2 := h ⟨2, by decide⟩
    ((a1 = v0 ∧ a2 = v0 ∧ a3 = v1 ∧ a4 = v2 ∧ a5 = v2 ∧ out = v0) ∨
     (a1 = v0 ∧ a2 = v2 ∧ a3 = v1 ∧ a4 = v0 ∧ a5 = v2 ∧ out = v1))

/-- A relation `R ⊆ (Fin d)^r` is `(Mo ∪ Mo')`-preserved by the connector polymorphism `con`. -/
def RelationHasConnector {d r : Nat} (R : BaseRelation d r) : Prop :=
  ∀ (u1 u2 u3 u4 u5 : Fin r → Fin d) (u0 : Fin r → Fin d),
    u1 ∈ R.tuples → u2 ∈ R.tuples → u3 ∈ R.tuples → u4 ∈ R.tuples → u5 ∈ R.tuples →
    (∀ j : Fin r, MatchesConnectorCoord (u1 j) (u2 j) (u3 j) (u4 j) (u5 j) (u0 j)) →
    u0 ∈ R.tuples

/-- A finite constraint language `Γ` has the connector property (`arXiv:2508.16389v1`,
    Def. 6.11; equivalent by Lemma 7.9 to bounded projected grid-rank of `⟨Γ⟩^{Mo ∪ Mo'}_{fgpp}`). -/
def HasConnectorProperty {d : Nat} (Gamma : FiniteConstraintLang d) : Prop :=
  ∀ i : Fin Gamma.arities.length, RelationHasConnector (Gamma.rels i)

/-- Full injective prefix-free encoding of a `MonotoneUdCSPInstance`, with `domSize` in unary
    (Def. 3.2) and every constraint's relation index, variable scope, and monotone map table
    explicitly serialized. -/
def encodeMonotoneUdCSP {d : Nat} (Gamma : FiniteConstraintLang d)
    (inst : MonotoneUdCSPInstance Gamma) : List Bool :=
  encodeNatBin inst.numVars ++
  encodeNatUnary inst.domSize ++
  encodeNatBin inst.constraints.length ++
  inst.constraints.flatMap (fun c =>
    let r := Gamma.arities.get c.1
    encodeNatBin c.1.val ++
    (List.finRange r).flatMap (fun j =>
      let (v, m) := c.2 j
      encodeNatBin v.val ++
      encodeNatList ((List.finRange inst.domSize).map (fun x => (m.fn x).val))))

/-- Fixed-parameter tractable decidability on a deterministic one-tape Turing machine:
    running time `f(k) * (|enc| + 1)^c` where `k = param x`. -/
def IsFPTDecidable {α : Type} (encode : α → List Bool) (param : α → Nat) (P : α → Prop) : Prop :=
  ∃ (M : DetTM) (c : Nat) (f : Nat → Nat),
    ∀ x : α,
      let bs := encode x
      P x ↔ M.run (f (param x) * (bs.length + 1) ^ c) bs = true

/-- **SE969 (Jonsson, Lagerkvist, de Vlas & Wahlström 2025/ICALP 2026, Conjecture 1.9)**:
    For every finite non-binary constraint language `Γ` over a finite ordered domain `Fin d`
    having the connector property (equivalently, bounded projected grid-rank of its fgpp-closure),
    `udCSP(Γ, Mo)` parameterized by the number of variables `k` is fixed-parameter tractable. -/
def NonBinaryMonotoneUdCSPFPT : Prop :=
  ∀ (d : Nat), d ≥ 2 →
    ∀ (Gamma : FiniteConstraintLang d),
      HasConnectorProperty Gamma →
      IsFPTDecidable (encodeMonotoneUdCSP Gamma) (fun inst => inst.numVars)
        MonotoneUdCSPInstance.IsSatisfiable

/-! ### Sanity Theorems -/

/-- Sanity theorem 1: A 1-variable, 0-constraint instance over any non-binary language is satisfiable. -/
theorem sanity_empty_constraints_sat :
    let Gamma : FiniteConstraintLang 2 := {
      arities := [3]
      rels := fun _ => ⟨[]⟩
      hasNonBinary := ⟨⟨0, by decide⟩, by decide⟩
    }
    let inst : MonotoneUdCSPInstance Gamma := {
      numVars := 1
      domSize := 1
      domPos := by decide
      constraints := []
    }
    inst.IsSatisfiable := by
  refine ⟨fun _ => ⟨0, by decide⟩, ?_⟩
  intro c hc
  cases hc

/-- Sanity theorem 2: The 1-in-3 SAT relation `R_{1/3} = {001, 010, 100}` over `Fin 2`
    (explicitly highlighted in Section 8 of `arXiv:2508.16389v1` as the canonical open
    non-binary language) satisfies `RelationHasConnector`. -/
def rel1in3 : BaseRelation 2 3 where
  tuples := [
    fun j => if j.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩,
    fun j => if j.val = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩,
    fun j => if j.val = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  ]

private theorem connector_coord_bool (a1 a2 a3 a4 a5 out : Fin 2)
    (h : MatchesConnectorCoord a1 a2 a3 a4 a5 out) :
    (a1 = a2 ∧ a4 = a5 ∧ out = a1 ∧ (a3 = a1 ∨ a3 = a4)) ∨
    (a1 = a4 ∧ a2 = a5 ∧ out = a3 ∧ (a3 = a1 ∨ a3 = a2)) := by
  rcases h with ⟨f, hmono, hpat⟩
  have h012 : f ⟨1, by decide⟩ = f ⟨0, by decide⟩ ∨ f ⟨1, by decide⟩ = f ⟨2, by decide⟩ := by
    have hf0 := (f ⟨0, by decide⟩).isLt
    have hf1 := (f ⟨1, by decide⟩).isLt
    have hf2 := (f ⟨2, by decide⟩).isLt
    rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (by_cases he : (f ⟨1, by decide⟩).val = (f ⟨0, by decide⟩).val
       · left; exact Fin.ext he
       · right; exact Fin.ext (by omega))
  rcases hpat with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl, h012⟩
  · exact Or.inr ⟨rfl, rfl, rfl, h012⟩

theorem sanity_R1in3_hasConnector : RelationHasConnector rel1in3 := by
  intro u1 u2 u3 u4 u5 u0 hu1 hu2 hu3 hu4 hu5 hmatch
  have hsum : ∀ u : Fin 3 → Fin 2, u ∈ rel1in3.tuples →
      (u ⟨0, by decide⟩).val + (u ⟨1, by decide⟩).val + (u ⟨2, by decide⟩).val = 1 := by
    intro u hu
    simp only [rel1in3, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> decide
  have s1 := hsum u1 hu1
  have s2 := hsum u2 hu2
  have s3 := hsum u3 hu3
  have s4 := hsum u4 hu4
  have s5 := hsum u5 hu5
  have h0 := connector_coord_bool _ _ _ _ _ _ (hmatch ⟨0, by decide⟩)
  have h1 := connector_coord_bool _ _ _ _ _ _ (hmatch ⟨1, by decide⟩)
  have h2 := connector_coord_bool _ _ _ _ _ _ (hmatch ⟨2, by decide⟩)
  have hlt0 := (u0 ⟨0, by decide⟩).isLt
  have hlt1 := (u0 ⟨1, by decide⟩).isLt
  have hlt2 := (u0 ⟨2, by decide⟩).isLt
  have h0_val : ((u1 ⟨0, by decide⟩).val = (u2 ⟨0, by decide⟩).val ∧
      (u4 ⟨0, by decide⟩).val = (u5 ⟨0, by decide⟩).val ∧
      (u0 ⟨0, by decide⟩).val = (u1 ⟨0, by decide⟩).val ∧
      ((u3 ⟨0, by decide⟩).val = (u1 ⟨0, by decide⟩).val ∨ (u3 ⟨0, by decide⟩).val = (u4 ⟨0, by decide⟩).val)) ∨
    ((u1 ⟨0, by decide⟩).val = (u4 ⟨0, by decide⟩).val ∧
      (u2 ⟨0, by decide⟩).val = (u5 ⟨0, by decide⟩).val ∧
      (u0 ⟨0, by decide⟩).val = (u3 ⟨0, by decide⟩).val ∧
      ((u3 ⟨0, by decide⟩).val = (u1 ⟨0, by decide⟩).val ∨ (u3 ⟨0, by decide⟩).val = (u2 ⟨0, by decide⟩).val)) := by
    rcases h0 with ⟨a, b, c, d | d⟩ | ⟨a, b, c, d | d⟩
    · left; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inl (congrArg Fin.val d)⟩
    · left; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inr (congrArg Fin.val d)⟩
    · right; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inl (congrArg Fin.val d)⟩
    · right; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inr (congrArg Fin.val d)⟩
  have h1_val : ((u1 ⟨1, by decide⟩).val = (u2 ⟨1, by decide⟩).val ∧
      (u4 ⟨1, by decide⟩).val = (u5 ⟨1, by decide⟩).val ∧
      (u0 ⟨1, by decide⟩).val = (u1 ⟨1, by decide⟩).val ∧
      ((u3 ⟨1, by decide⟩).val = (u1 ⟨1, by decide⟩).val ∨ (u3 ⟨1, by decide⟩).val = (u4 ⟨1, by decide⟩).val)) ∨
    ((u1 ⟨1, by decide⟩).val = (u4 ⟨1, by decide⟩).val ∧
      (u2 ⟨1, by decide⟩).val = (u5 ⟨1, by decide⟩).val ∧
      (u0 ⟨1, by decide⟩).val = (u3 ⟨1, by decide⟩).val ∧
      ((u3 ⟨1, by decide⟩).val = (u1 ⟨1, by decide⟩).val ∨ (u3 ⟨1, by decide⟩).val = (u2 ⟨1, by decide⟩).val)) := by
    rcases h1 with ⟨a, b, c, d | d⟩ | ⟨a, b, c, d | d⟩
    · left; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inl (congrArg Fin.val d)⟩
    · left; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inr (congrArg Fin.val d)⟩
    · right; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inl (congrArg Fin.val d)⟩
    · right; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inr (congrArg Fin.val d)⟩
  have h2_val : ((u1 ⟨2, by decide⟩).val = (u2 ⟨2, by decide⟩).val ∧
      (u4 ⟨2, by decide⟩).val = (u5 ⟨2, by decide⟩).val ∧
      (u0 ⟨2, by decide⟩).val = (u1 ⟨2, by decide⟩).val ∧
      ((u3 ⟨2, by decide⟩).val = (u1 ⟨2, by decide⟩).val ∨ (u3 ⟨2, by decide⟩).val = (u4 ⟨2, by decide⟩).val)) ∨
    ((u1 ⟨2, by decide⟩).val = (u4 ⟨2, by decide⟩).val ∧
      (u2 ⟨2, by decide⟩).val = (u5 ⟨2, by decide⟩).val ∧
      (u0 ⟨2, by decide⟩).val = (u3 ⟨2, by decide⟩).val ∧
      ((u3 ⟨2, by decide⟩).val = (u1 ⟨2, by decide⟩).val ∨ (u3 ⟨2, by decide⟩).val = (u2 ⟨2, by decide⟩).val)) := by
    rcases h2 with ⟨a, b, c, d | d⟩ | ⟨a, b, c, d | d⟩
    · left; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inl (congrArg Fin.val d)⟩
    · left; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inr (congrArg Fin.val d)⟩
    · right; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inl (congrArg Fin.val d)⟩
    · right; exact ⟨congrArg Fin.val a, congrArg Fin.val b, congrArg Fin.val c, Or.inr (congrArg Fin.val d)⟩
  have hu0sum : (u0 ⟨0, by decide⟩).val + (u0 ⟨1, by decide⟩).val + (u0 ⟨2, by decide⟩).val = 1 := by
    omega
  simp only [rel1in3, List.mem_cons, List.not_mem_nil, or_false]
  by_cases c0 : (u0 ⟨0, by decide⟩).val = 1
  · left; funext j; match j with
    | ⟨0, _⟩ => exact Fin.ext c0
    | ⟨1, _⟩ => exact Fin.ext (show (u0 ⟨1, by decide⟩).val = 0 by omega)
    | ⟨2, _⟩ => exact Fin.ext (show (u0 ⟨2, by decide⟩).val = 0 by omega)
  · by_cases c1 : (u0 ⟨1, by decide⟩).val = 1
    · right; left; funext j; match j with
      | ⟨0, _⟩ => exact Fin.ext (show (u0 ⟨0, by decide⟩).val = 0 by omega)
      | ⟨1, _⟩ => exact Fin.ext c1
      | ⟨2, _⟩ => exact Fin.ext (show (u0 ⟨2, by decide⟩).val = 0 by omega)
    · right; right; funext j; match j with
      | ⟨0, _⟩ => exact Fin.ext (show (u0 ⟨0, by decide⟩).val = 0 by omega)
      | ⟨1, _⟩ => exact Fin.ext (show (u0 ⟨1, by decide⟩).val = 0 by omega)
      | ⟨2, _⟩ => exact Fin.ext (show (u0 ⟨2, by decide⟩).val = 1 by omega)

end DriveCurated.Batch226.SE969
