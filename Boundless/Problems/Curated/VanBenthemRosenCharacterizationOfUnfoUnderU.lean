/-!
Open Problem DB1060 (`arXiv:1309.2069v2`, Section 3.2):
Is the unary-negation fragment of first-order logic (`UNFO`) equal to the
`UN`-bisimulation-invariant fragment of first-order logic (`FO`) on finite
structures (for formulas with at most one free variable)?

Primary Source:
- Luc Segoufin and Balder ten Cate,
  "Unary negation",
  arXiv:1309.2069v2 [cs.LO], Sep 2013 (STACS 2011 / LMCS 2013), Section 2.1 and Section 3.
-/

namespace DriveCurated.Batch256.DB1060

/-- Helper functions on natural-number lists. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || memNat x ys

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if memNat x xs then dedupNat xs else x :: dedupNat xs

def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then eraseNat x ys else y :: eraseNat x ys

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

/-- Relational schema specified by predicate arities, and finite structures over `[0, domSize)`. -/
abbrev RelSchema := List Nat

structure FinStruct : Type where
  domSize : Nat
  relHolds : Nat → List Nat → Bool

def ValidSchema (S : RelSchema) : Bool :=
  S.all (fun ar => decide (1 ≤ ar))

/-- Finite nonempty relational structures (`dom(M) = {0, ..., domSize - 1}`). -/
def ValidFinStruct (M : FinStruct) : Bool :=
  decide (1 ≤ M.domSize)

/-- Substructure homomorphism from induced finite substructure `M|X` to `N`
    (`arXiv:1309.2069v2`, Definition 3.1). -/
def IsPartialHomOn (S : RelSchema) (M N : FinStruct) (X : List Nat) (h : Nat → Nat) : Prop :=
  (∀ x : Nat, x ∈ X → h x < N.domSize) ∧
  (∀ r : Nat, r < S.length → ∀ tuple : List Nat,
    tuple.length = nthNat S r →
    (∀ x : Nat, x ∈ tuple → x ∈ X) →
    M.relHolds r tuple = true →
    N.relHolds r (tuple.map h) = true)

/-- Back-and-forth `UN`-bisimulation between finite relational structures (`Definition 3.1`):
    Abelard picks any finite subset `X ⊆ dom(M)` (resp. `dom(N)`) and Eloise replies
    with a substructure homomorphism `h : M|X → N` preserving the current pair `(a, b)`
    and keeping all pairs `(x, h x)` inside `Z`. -/
def IsUNBisimulation (S : RelSchema) (M N : FinStruct) (Z : Nat → Nat → Prop) : Prop :=
  (∀ a b : Nat, Z a b → a < M.domSize ∧ b < N.domSize) ∧
  (∀ a b : Nat, Z a b →
    ∀ X : List Nat, (∀ x : Nat, x ∈ X → x < M.domSize) →
      ∃ h : Nat → Nat,
        IsPartialHomOn S M N X h ∧
        (a ∈ X → h a = b) ∧
        (∀ x : Nat, x ∈ X → Z x (h x))) ∧
  (∀ a b : Nat, Z a b →
    ∀ Y : List Nat, (∀ y : Nat, y ∈ Y → y < N.domSize) →
      ∃ g : Nat → Nat,
        IsPartialHomOn S N M Y g ∧
        (b ∈ Y → g b = a) ∧
        (∀ y : Nat, y ∈ Y → Z (g y) y))

def UNBisimilar (S : RelSchema) (M : FinStruct) (a : Nat) (N : FinStruct) (b : Nat) : Prop :=
  ∃ Z : Nat → Nat → Prop, IsUNBisimulation S M N Z ∧ Z a b

/-- First-order formulas with equality over a relational schema `S`. -/
inductive FOFormula : Type
  | atom (r : Nat) (args : List Nat)
  | eq (x y : Nat)
  | neg (φ : FOFormula)
  | and (φ ψ : FOFormula)
  | or (φ ψ : FOFormula)
  | ex (x : Nat) (φ : FOFormula)
  deriving DecidableEq

def freeVars : FOFormula → List Nat
  | .atom _ args => dedupNat args
  | .eq x y => dedupNat [x, y]
  | .neg φ => freeVars φ
  | .and φ ψ => dedupNat (freeVars φ ++ freeVars ψ)
  | .or φ ψ => dedupNat (freeVars φ ++ freeVars ψ)
  | .ex x φ => eraseNat x (freeVars φ)

def ValidFO (S : RelSchema) : FOFormula → Bool
  | .atom r args => decide (r < S.length) && decide (args.length = nthNat S r)
  | .eq _ _ => true
  | .neg φ => ValidFO S φ
  | .and φ ψ => ValidFO S φ && ValidFO S ψ
  | .or φ ψ => ValidFO S φ && ValidFO S ψ
  | .ex _ φ => ValidFO S φ

/-- Unary-negation fragment `UNFO`: negation may only be applied to subformulas
    with at most one free variable (`arXiv:1309.2069v2`, Section 2.1). -/
def IsUNFO : FOFormula → Bool
  | .atom _ _ => true
  | .eq _ _ => true
  | .neg φ => decide ((freeVars φ).length ≤ 1) && IsUNFO φ
  | .and φ ψ => IsUNFO φ && IsUNFO ψ
  | .or φ ψ => IsUNFO φ && IsUNFO ψ
  | .ex _ φ => IsUNFO φ

/-- Formulas with at most one free variable (w.l.o.g. variable `0`). -/
def AtMostOneFreeVar0 (φ : FOFormula) : Bool :=
  (freeVars φ).all (fun v => decide (v = 0))

def evalFO (M : FinStruct) (env : Nat → Nat) : FOFormula → Prop
  | .atom r args => M.relHolds r (args.map env) = true
  | .eq x y => env x = env y
  | .neg φ => ¬ evalFO M env φ
  | .and φ ψ => evalFO M env φ ∧ evalFO M env ψ
  | .or φ ψ => evalFO M env φ ∨ evalFO M env ψ
  | .ex x φ => ∃ d : Nat, d < M.domSize ∧ evalFO M (fun v => if v = x then d else env v) φ

/-- Invariance under `≈_UN` on finite pointed `S`-structures for `φ(x)`. -/
def IsUNBisimInvariantOnFinite (S : RelSchema) (φ : FOFormula) : Prop :=
  ∀ (M N : FinStruct) (a b : Nat),
    ValidFinStruct M = true → ValidFinStruct N = true →
    UNBisimilar S M a N b →
    (evalFO M (fun _ => a) φ ↔ evalFO N (fun _ => b) φ)

def EquivOnFinitePointed (_S : RelSchema) (φ ψ : FOFormula) : Prop :=
  ∀ (M : FinStruct) (a : Nat),
    ValidFinStruct M = true → a < M.domSize →
    (evalFO M (fun _ => a) φ ↔ evalFO M (fun _ => a) ψ)

/--
Open Problem DB1060 (`arXiv:1309.2069v2`, Section 3.2):
Is every first-order formula `φ(x)` (with at most one free variable) that is
invariant under `UN`-bisimulation on finite structures equivalent on all finite
structures to a formula in the unary-negation fragment `UNFO`?
-/
def DB1060_UNFOCharacterizationOnFinite : Prop :=
  ∀ (S : RelSchema) (φ : FOFormula),
    ValidSchema S = true → ValidFO S φ = true → AtMostOneFreeVar0 φ = true →
    IsUNBisimInvariantOnFinite S φ →
    ∃ ψ : FOFormula,
      ValidFO S ψ = true ∧ IsUNFO ψ = true ∧ AtMostOneFreeVar0 ψ = true ∧
      EquivOnFinitePointed S φ ψ

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

theorem db1060_sanity_reject_binary_neg :
    IsUNFO (.neg (.eq 0 1)) = false := by
  rfl

theorem db1060_sanity_accept_unary_neg :
    IsUNFO (.neg (.ex 1 (.atom 0 [0, 1]))) = true ∧
    AtMostOneFreeVar0 (.neg (.ex 1 (.atom 0 [0, 1]))) = true := by
  exact ⟨rfl, rfl⟩

private def selfLoopStruct : FinStruct :=
  { domSize := 1, relHolds := fun r t => decide (r = 0 && t = [0, 0]) }

private def clique2ReflStruct : FinStruct :=
  { domSize := 2
  , relHolds := fun r t =>
      match t with
      | [x, y] => decide (r = 0 && x < 2 && y < 2)
      | _ => false
  }

theorem db1060_sanity_unbisim_partial_hom :
    UNBisimilar [2] selfLoopStruct 0 clique2ReflStruct 0 := by
  refine ⟨fun a b => a < 1 ∧ b < 2, ?_, ⟨by decide, by decide⟩⟩
  refine ⟨fun a b h => h, ?_, ?_⟩
  · intro a b hab X hX
    refine ⟨fun _ => b, ⟨fun _ _ => hab.2, ?_⟩, fun _ => rfl, fun x hx => ⟨hX x hx, hab.2⟩⟩
    intro r hr tuple htlen _ _
    have hr0 : r = 0 := by
      change r < 1 at hr
      omega
    subst hr0
    dsimp [nthNat] at htlen
    rcases tuple with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at htlen
    simp [clique2ReflStruct, hab.2]
  · intro a b hab Y hY
    refine ⟨fun _ => 0, ⟨fun _ _ => Nat.zero_lt_one, ?_⟩, ?_,
      fun y hy => ⟨Nat.zero_lt_one, hY y hy⟩⟩
    · intro r hr tuple htlen _ _
      have hr0 : r = 0 := by
        change r < 1 at hr
        omega
      subst hr0
      dsimp [nthNat] at htlen
      rcases tuple with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at htlen
      rfl
    · intro _
      dsimp only
      have ha1 : a < 1 := hab.1
      omega

end DriveCurated.Batch256.DB1060
