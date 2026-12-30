/-!
# DB1028 — Polynomial-Time Global Categoricity ($g$-Categoricity) for Single-Relation Non-Single-FD Schemas

Primary source:
  Benny Kimelfeld, Ester Livshits, and Liat Peterfreund (2016 / ICDT 2017),
  "Unambiguous Prioritized Repairing of Databases" (ICDT 2017: "Detecting Ambiguity in Prioritized Database Repairing"),
  arXiv:1603.01820v1 [cs.DB] (March 2016), Section 8 ("Concluding Remarks").
  URL: https://arxiv.org/abs/1603.01820

Verbatim open quote (`main.tex` L1927-1931):
  "We have left open the question of whether there exists a schema with a single relation and a set
   of FDs, not equivalent to a single FD, such that g-categoricity is solvable in polynomial time."

Immediately following sentence (`main.tex` L1931-1936):
  "Beyond that, for both p-categoricity and g-categoricity it is important to detect islands of
   tractability based on properties of the data and/or the priority relation (as schema constraints do
   not get us far in terms of efficient algorithms, at least by our dichotomy for p-repairs),
   beyond transitivity in the case of g-categoricity (Corollary~\ref{cor:g-categoricity-transitive-ptime})."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Defines a single-relation relational schema `(arity, Δ)` with `arity ≥ 1` and a finite list of
    functional dependencies `X → Y`, together with `NotEquivToSingleFD` (no single FD `X₀ → Y₀`
    has the exact same set of satisfying finite instances).
  - Formalizes Staworko-Chomicki-Marcinkowski / Kimelfeld-Livshits-Peterfreund prioritized repairing:
    a priority relation `prio` over `D.facts` must be both **acyclic** (`AcyclicPrio D.prio`) and
    restricted to **conflict-graph neighbors** (`f ≠ g` and `{f, g}` violates at least one FD in `Δ`).
  - Formalizes global improvement (`GlobalImprovement`), globally optimal repairs (`IsGRepair`),
    and $g$-categoricity (`IsGCategoric`, existence of a unique $g$-repair up to set equality).
  - Eliminates Batch 246 `MachineModel` and representation assumptions via a concrete prefix-free
    injective binary encoder `encodePrioritizingInst` (`encodePrioritizingInst_injective`) and an
    explicit deterministic single-tape Turing machine polynomial-time predicate `InP`.
  - Sanity proofs verify `encodePrioritizingInst_injective`, non-single-FD equivalence of the schema
    `{A → B, B → A}` on arity `2` (`db1028_sanity_non_single_fd`), a YES instance of $g$-categoricity
    (`db1028_sanity_gcat_yes`), and a NO instance with two distinct $g$-repairs (`db1028_sanity_gcat_no`).
-/

namespace DriveCurated.Batch246.DB1028

/-! ### Standalone Deterministic Finite-State Turing Machine Model -/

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

def TimeBoundRecognized (bound : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q), ∀ x : List Bool,
    let steps := bound x.length + 1
    (L x → runDetSteps M x steps = some true) ∧
    (¬ L x → runDetSteps M x steps = some false)

def InP (L : Language) : Prop :=
  ∃ C d : Nat, TimeBoundRecognized (fun n => C * (n + 1) ^ d) L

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

def encodePairPF {α β : Type} (encA : α → List Bool) (encB : β → List Bool) : α × β → List Bool
  | (a, b) => encA a ++ encB b

theorem prefixInj_encodePairPF {α β : Type} {encA : α → List Bool} {encB : β → List Bool}
    (ha : PrefixInj encA) (hb : PrefixInj encB) : PrefixInj (encodePairPF encA encB) := by
  intro p₁ p₂ r₁ r₂ heq
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  dsimp only [encodePairPF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := ha a₁ a₂ _ _ heq
  obtain ⟨rfl, h2⟩ := hb b₁ b₂ r₁ r₂ h1
  exact ⟨rfl, h2⟩

/-! ### Single-Relation Functional Dependency Schemas & Prioritized Repairing -/

abbrev Fact := List Nat

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

structure FD where
  lhs : List Nat
  rhs : List Nat
  deriving DecidableEq, Repr

def ValidFD (arity : Nat) (d : FD) : Prop :=
  (∀ a ∈ d.lhs, a < arity) ∧ (∀ b ∈ d.rhs, b < arity)

def SatisfiesFD (d : FD) (I : List Fact) : Prop :=
  ∀ t₁ ∈ I, ∀ t₂ ∈ I,
    (∀ a ∈ d.lhs, nthNat t₁ a = nthNat t₂ a) →
    (∀ b ∈ d.rhs, nthNat t₁ b = nthNat t₂ b)

def SatisfiesFDs (Δ : List FD) (I : List Fact) : Prop :=
  ∀ d ∈ Δ, SatisfiesFD d I

def ValidSchema (arity : Nat) (Δ : List FD) : Prop :=
  1 ≤ arity ∧ ∀ d ∈ Δ, ValidFD arity d

/-- `Δ` is equivalent to a single FD `d₀` iff they have the same consistent `arity`-ary instances. -/
def EquivToSingleFD (arity : Nat) (Δ : List FD) : Prop :=
  ∃ d₀ : FD, ValidFD arity d₀ ∧
    ∀ I : List Fact, (∀ t ∈ I, t.length = arity) → (SatisfiesFDs Δ I ↔ SatisfiesFD d₀ I)

def NotEquivToSingleFD (arity : Nat) (Δ : List FD) : Prop :=
  ¬ EquivToSingleFD arity Δ

structure PrioritizingInst where
  facts : List Fact
  prio : List (Fact × Fact)
  deriving DecidableEq, Repr

inductive PrioPlus (prio : List (Fact × Fact)) : Fact → Fact → Prop where
  | step {a b : Fact} : (a, b) ∈ prio → PrioPlus prio a b
  | trans {a b c : Fact} : PrioPlus prio a b → PrioPlus prio b c → PrioPlus prio a c

/-- Priority relation `prio` has no directed cycle `f₁ ≻ ... ≻ f_k ≻ f₁`. -/
def AcyclicPrio (prio : List (Fact × Fact)) : Prop :=
  ∀ f : Fact, ¬ PrioPlus prio f f

/-- Two distinct facts are neighbors in the conflict graph iff `{f, g}` violates at least one FD. -/
def ConflictNeighbor (Δ : List FD) (f g : Fact) : Prop :=
  f ≠ g ∧ ¬ SatisfiesFDs Δ [f, g]

def ValidPrioritizingInst (arity : Nat) (Δ : List FD) (D : PrioritizingInst) : Prop :=
  D.facts.Nodup ∧
  D.prio.Nodup ∧
  (∀ f ∈ D.facts, f.length = arity) ∧
  (∀ e ∈ D.prio, e.1 ∈ D.facts ∧ e.2 ∈ D.facts ∧ ConflictNeighbor Δ e.1 e.2) ∧
  AcyclicPrio D.prio

def FactSubset (J I : List Fact) : Prop :=
  ∀ f : Fact, f ∈ J → f ∈ I

def FactSetEq (J₁ J₂ : List Fact) : Prop :=
  ∀ f : Fact, f ∈ J₁ ↔ f ∈ J₂

/-- `J'` is a global improvement of `J` iff `J' ≠ J` and every fact in `J \ J'` is dominated by
    some fact in `J' \ J` under `prio` (including `J ⊂ J'`). -/
def GlobalImprovement (prio : List (Fact × Fact)) (J' J : List Fact) : Prop :=
  (∃ g : Fact, g ∈ J' ∧ g ∉ J) ∧
  ∀ f : Fact, f ∈ J → f ∉ J' → ∃ g : Fact, g ∈ J' ∧ g ∉ J ∧ (g, f) ∈ prio

def IsGRepair (Δ : List FD) (D : PrioritizingInst) (J : List Fact) : Prop :=
  FactSubset J D.facts ∧
  J.Nodup ∧
  SatisfiesFDs Δ J ∧
  ¬ ∃ J' : List Fact,
      FactSubset J' D.facts ∧ J'.Nodup ∧ SatisfiesFDs Δ J' ∧ GlobalImprovement D.prio J' J

def IsGCategoric (Δ : List FD) (D : PrioritizingInst) : Prop :=
  ∃ J : List Fact, IsGRepair Δ D J ∧ ∀ J' : List Fact, IsGRepair Δ D J' → FactSetEq J' J

/-! ### Encoding & Open Problem Statement -/

def encodeFactPF : Fact → List Bool :=
  encodeListPF encodeNatPF

theorem prefixInj_encodeFactPF : PrefixInj encodeFactPF :=
  prefixInj_encodeListPF prefixInj_encodeNatPF

def encodePrioritizingInst (D : PrioritizingInst) : List Bool :=
  encodeListPF encodeFactPF D.facts ++ encodeListPF (encodePairPF encodeFactPF encodeFactPF) D.prio

theorem encodePrioritizingInst_injective : Function.Injective encodePrioritizingInst := by
  intro a b heq
  rcases a with ⟨fa, pa⟩
  rcases b with ⟨fb, pb⟩
  dsimp only [encodePrioritizingInst] at heq
  have ha : encodeListPF encodeFactPF fa ++
      encodeListPF (encodePairPF encodeFactPF encodeFactPF) pa ++ [] =
      encodeListPF encodeFactPF fb ++
      encodeListPF (encodePairPF encodeFactPF encodeFactPF) pb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeListPF prefixInj_encodeFactPF fa fb _ _ ha
  obtain ⟨rfl, _⟩ :=
    prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeFactPF prefixInj_encodeFactPF)
      pa pb [] [] h1
  rfl

def GCatLang (arity : Nat) (Δ : List FD) : Language :=
  fun w =>
    ∃ D : PrioritizingInst,
      w = encodePrioritizingInst D ∧ ValidPrioritizingInst arity Δ D ∧ IsGCategoric Δ D

/--
**DB1028 (`arXiv:1603.01820v1`, Section 8):**
Does there exist a single-relation schema `(arity, Δ)` with `Δ` not equivalent to a single FD
such that `g-categoricity⟨S⟩` is solvable in polynomial time?
-/
def ExistsNonSingleFDWithPTimeGCat : Prop :=
  ∃ (arity : Nat) (Δ : List FD),
    ValidSchema arity Δ ∧ NotEquivToSingleFD arity Δ ∧ InP (GCatLang arity Δ)

/-! ### Non-Vacuity Sanity Witnesses -/

def twoFDDelta : List FD :=
  [{ lhs := [0], rhs := [1] }, { lhs := [1], rhs := [0] }]

theorem db1028_sanity_valid_schema : ValidSchema 2 twoFDDelta := by
  refine ⟨by decide, ?_⟩
  intro d hd
  simp only [twoFDDelta, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact ⟨fun a ha => by simp at ha; omega, fun b hb => by simp at hb; omega⟩

theorem db1028_sanity_non_single_fd : NotEquivToSingleFD 2 twoFDDelta := by
  rintro ⟨d₀, hd₀valid, heq⟩
  have hl1 : ∀ a ∈ d₀.lhs, a = 0 ∨ a = 1 := by
    intro a ha
    have hlt := hd₀valid.1 a ha
    omega
  have hnotSatI1 : ¬ SatisfiesFDs twoFDDelta [[0, 0], [0, 1]] := by
    intro hsat
    have h01 := hsat { lhs := [0], rhs := [1] } (by simp [twoFDDelta])
      [0, 0] (by simp) [0, 1] (by simp)
      (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; rfl)
      1 (by simp)
    simp [nthNat] at h01
  have hnotSatI2 : ¬ SatisfiesFDs twoFDDelta [[0, 0], [1, 0]] := by
    intro hsat
    have h10 := hsat { lhs := [1], rhs := [0] } (by simp [twoFDDelta])
      [0, 0] (by simp) [1, 0] (by simp)
      (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; rfl)
      0 (by simp)
    simp [nthNat] at h10
  have hI1 : ¬ SatisfiesFD d₀ [[0, 0], [0, 1]] := by
    intro hd
    exact hnotSatI1 ((heq [[0, 0], [0, 1]] (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> rfl)).mpr hd)
  have hI2 : ¬ SatisfiesFD d₀ [[0, 0], [1, 0]] := by
    intro hd
    exact hnotSatI2 ((heq [[0, 0], [1, 0]] (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> rfl)).mpr hd)
  have h1notin : 1 ∉ d₀.lhs := by
    intro h1mem
    apply hI1
    intro t₁ ht₁ t₂ ht₂ hagree
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
    have h1 := hagree 1 h1mem
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · intro _ _; rfl
    · simp [nthNat] at h1
    · simp [nthNat] at h1
    · intro _ _; rfl
  have h0notin : 0 ∉ d₀.lhs := by
    intro h0mem
    apply hI2
    intro t₁ ht₁ t₂ ht₂ hagree
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
    have h0 := hagree 0 h0mem
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · intro _ _; rfl
    · simp [nthNat] at h0
    · simp [nthNat] at h0
    · intro _ _; rfl
  have hlEmpty : d₀.lhs = [] := by
    cases h : d₀.lhs with
    | nil => rfl
    | cons a _ =>
        have ha : a ∈ d₀.lhs := by rw [h]; simp
        rcases hl1 a ha with rfl | rfl
        · exact False.elim (h0notin ha)
        · exact False.elim (h1notin ha)
  have hr0 : 0 ∈ d₀.rhs := by
    apply Classical.byContradiction
    intro h0r
    apply hI2
    intro t₁ ht₁ t₂ ht₂ _ b hb
    have hbLt := hd₀valid.2 b hb
    have hb1 : b = 1 := by
      rcases (by omega : b = 0 ∨ b = 1) with rfl | hb1
      · exact False.elim (h0r hb)
      · exact hb1
    subst hb1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> rfl
  have hsatI3 : SatisfiesFDs twoFDDelta [[0, 0], [1, 1]] := by
    intro d hd t₁ ht₁ t₂ ht₂ hagree b hb
    simp only [twoFDDelta, List.mem_cons, List.not_mem_nil, or_false] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
    rcases hd with rfl | rfl
    · have ha := hagree 0 (by simp)
      have hb1 : b = 1 := by simp at hb; exact hb
      subst hb1
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> simp [nthNat] at ha ⊢
    · have ha := hagree 1 (by simp)
      have hb0 : b = 0 := by simp at hb; exact hb
      subst hb0
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> simp [nthNat] at ha ⊢
  have hdI3 := (heq [[0, 0], [1, 1]] (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> rfl)).mp hsatI3
  have hcontra := hdI3 [0, 0] (by simp) [1, 1] (by simp)
    (fun a ha => by rw [hlEmpty] at ha; cases ha) 0 hr0
  simp [nthNat] at hcontra

private theorem twoFactNodup : ([[0, 0], [0, 1]] : List Fact).Nodup := by
  refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
  simp only [List.mem_singleton] at hy
  subst hy
  decide

private theorem singletonNodup (x : Fact) : [x].Nodup :=
  List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil

private theorem singletonPairNodup (x : Fact × Fact) : [x].Nodup :=
  List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil

private theorem satFDs_singleton (x : Fact) : SatisfiesFDs twoFDDelta [x] := by
  intro d _ t₁ ht₁ t₂ ht₂ _ b _
  simp only [List.mem_singleton] at ht₁ ht₂
  subst ht₁
  subst ht₂
  rfl

private theorem conflict_00_01 : ConflictNeighbor twoFDDelta [0, 0] [0, 1] := by
  refine ⟨by decide, fun hsat => ?_⟩
  have h01 := hsat { lhs := [0], rhs := [1] } (by simp [twoFDDelta])
    [0, 0] (by simp) [0, 1] (by simp)
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; rfl)
    1 (by simp)
  simp [nthNat] at h01

private theorem prioPlus_single_edge {a b : Fact} (hab : a ≠ b) :
    ∀ x y : Fact, PrioPlus [(a, b)] x y → x = a ∧ y = b := by
  intro x y hp
  induction hp with
  | step e =>
      simp only [List.mem_singleton] at e
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  | trans _ _ ih₁ ih₂ =>
      exact False.elim (hab (ih₂.1.symm.trans ih₁.2))

private theorem not_prioPlus_nil : ∀ x y : Fact, PrioPlus [] x y → False := by
  intro x y hp
  induction hp with
  | step h => cases h
  | trans _ _ ih₁ _ => exact ih₁

private theorem not_both_in_consistent (J : List Fact) (hJ : SatisfiesFDs twoFDDelta J) :
    [0, 0] ∈ J → [0, 1] ∉ J := by
  intro h00 h01
  have h := hJ { lhs := [0], rhs := [1] } (by simp [twoFDDelta])
    [0, 0] h00 [0, 1] h01
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; rfl)
    1 (by simp)
  simp [nthNat] at h

/-- Sanity witness (YES): prioritizing `([0, 0] ≻ [0, 1])` makes `[[0, 0]]` the unique `g`-repair. -/
theorem db1028_sanity_gcat_yes :
    let D : PrioritizingInst := { facts := [[0, 0], [0, 1]], prio := [([0, 0], [0, 1])] }
    ValidPrioritizingInst 2 twoFDDelta D ∧ IsGCategoric twoFDDelta D := by
  let D : PrioritizingInst := { facts := [[0, 0], [0, 1]], prio := [([0, 0], [0, 1])] }
  refine ⟨⟨twoFactNodup, singletonPairNodup _, ?_, ?_, ?_⟩, ⟨[[0, 0]], ?_, ?_⟩⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> rfl
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨by simp, by simp, conflict_00_01⟩
  · intro f hf
    have heq := prioPlus_single_edge (by decide : ([0, 0] : Fact) ≠ [0, 1]) f f hf
    exact absurd (heq.1.symm.trans heq.2) (by decide)
  · refine ⟨fun f hf => by simp at hf; subst hf; simp, singletonNodup _, satFDs_singleton _, ?_⟩
    rintro ⟨J', hJ'sub, _, hJ'sat, ⟨g, hgJ', hgNot⟩, himp⟩
    have hgMem : g = [0, 1] := by
      have hgD := hJ'sub g hgJ'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgD
      rcases hgD with rfl | rfl
      · exact False.elim (hgNot (by simp))
      · rfl
    subst hgMem
    have h00Not : [0, 0] ∉ J' := fun h00 => not_both_in_consistent J' hJ'sat h00 hgJ'
    obtain ⟨g₂, _, hg₂Not, hmem⟩ := himp [0, 0] (by simp) h00Not
    simp only [List.mem_singleton] at hmem
    have hg₂eq : g₂ = [0, 0] := congrArg Prod.fst hmem
    subst hg₂eq
    exact hg₂Not (by simp)
  · intro J' ⟨hJ'sub, _, hJ'sat, hJ'noImp⟩
    have h00in : [0, 0] ∈ J' := by
      apply Classical.byContradiction
      intro h00not
      apply hJ'noImp
      refine ⟨[[0, 0]], fun f hf => by simp at hf; subst hf; simp, singletonNodup _, satFDs_singleton _, ?_⟩
      refine ⟨⟨[0, 0], by simp, h00not⟩, ?_⟩
      intro f hfJ' hfNot
      have hfD := hJ'sub f hfJ'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfD
      rcases hfD with rfl | rfl
      · exact False.elim (hfNot (by simp))
      · exact ⟨[0, 0], by simp, h00not, by simp⟩
    have h01notin : [0, 1] ∉ J' := not_both_in_consistent J' hJ'sat h00in
    intro f
    constructor
    · intro hf
      have hfD := hJ'sub f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfD
      rcases hfD with rfl | rfl
      · simp
      · exact False.elim (h01notin hf)
    · intro hf
      simp only [List.mem_singleton] at hf
      subst hf
      exact h00in

/-- Sanity witness (NO): with empty priority relation, both `[[0, 0]]` and `[[0, 1]]` are `g`-repairs. -/
theorem db1028_sanity_gcat_no :
    let D : PrioritizingInst := { facts := [[0, 0], [0, 1]], prio := [] }
    ValidPrioritizingInst 2 twoFDDelta D ∧ ¬ IsGCategoric twoFDDelta D := by
  let D : PrioritizingInst := { facts := [[0, 0], [0, 1]], prio := [] }
  have hrep00 : IsGRepair twoFDDelta D [[0, 0]] := by
    refine ⟨fun f hf => by simp at hf; subst hf; simp [D], singletonNodup _, satFDs_singleton _, ?_⟩
    rintro ⟨J', hJ'sub, _, hJ'sat, ⟨g, hgJ', hgNot⟩, himp⟩
    have hgD := hJ'sub g hgJ'
    simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hgD
    rcases hgD with rfl | rfl
    · exact hgNot (by simp)
    · have h00Not : [0, 0] ∉ J' := fun h00 => not_both_in_consistent J' hJ'sat h00 hgJ'
      obtain ⟨_, _, _, hmem⟩ := himp [0, 0] (by simp) h00Not
      cases hmem
  have hrep01 : IsGRepair twoFDDelta D [[0, 1]] := by
    refine ⟨fun f hf => by simp at hf; subst hf; simp [D], singletonNodup _, satFDs_singleton _, ?_⟩
    rintro ⟨J', hJ'sub, _, hJ'sat, ⟨g, hgJ', hgNot⟩, himp⟩
    have hgD := hJ'sub g hgJ'
    simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hgD
    rcases hgD with rfl | rfl
    · have h01Not : [0, 1] ∉ J' := fun h01 => not_both_in_consistent J' hJ'sat hgJ' h01
      obtain ⟨_, _, _, hmem⟩ := himp [0, 1] (by simp) h01Not
      cases hmem
    · exact hgNot (by simp)
  refine ⟨⟨twoFactNodup, List.Pairwise.nil, ?_, ?_, ?_⟩, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> rfl
  · intro _ he; cases he
  · intro f hp
    exact not_prioPlus_nil f f hp
  · rintro ⟨J, _, huniq⟩
    have h00 := (huniq [[0, 0]] hrep00 [0, 0]).mp (by simp)
    have h01 := (huniq [[0, 1]] hrep01 [0, 0]).mpr h00
    simp at h01

end DriveCurated.Batch246.DB1028
