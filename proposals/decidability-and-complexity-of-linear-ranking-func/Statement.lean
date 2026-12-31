import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SE1020 — Decidability and Complexity of Linear Ranking Functions for Rational SLC Loops with Polyhedral Initial States

Primary source:
  Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2026),
  "Termination Analysis of Linear-Constraint Programs",
  Foundations and Trends in Programming Languages 10(1-2):1-145,
  arXiv:2509.06752v3 [cs.LO] (July 2026), Chapter 4, Section 4.1.1, Open Problem 3.
  URL: https://arxiv.org/abs/2509.06752

Verbatim open question (`survey.tex` L5401-5405):
  "Is it decidable whether a given rational SLC loop T has an LRF wrt to a polyhedral set
   of initial states S_0 and, if yes, what is the complexity of this problem?"
Immediately following sentence (`survey.tex` L5405-5414):
  "Ben-Amram (2014) provides a lower bound on the hardness of this problem.
   Theorem: Deciding if a given rational SLC T has an LRF wrt a polyhedral set of initial
   states S_0 is PSPACE-hard (even if we know that the loop is terminating)."

Formalization notes:
  - Standalone Lean 4 `v4.36.0` + Mathlib formalization over Mathlib `ℚ` (no local batch imports).
  - Credits all four authors accurately (Ben-Amram, Genaim, Ouaknine, Worrell).
  - Defines rational affine transition constraints `⟨a, x⟩ + ⟨a', x'⟩ + c ≥ 0` and initial
    polyhedron constraints `⟨b, x⟩ + d ≥ 0` with cleared integer coefficients (without loss of
    generality over `ℚ`), inductive reachable states `ReachableFromInit`, and existence of an
    affine linear ranking function `ρ(x) = ⟨λ, x⟩ + λ₀` satisfying `ρ(x) ≥ 0` and
    `ρ(x) - ρ(x') ≥ 1` on all transitions `(x, x') ∈ T` with `x ∈ reach(T, S_0)`.
  - Uses a concrete self-delimiting binary encoding `encodeInitSLCLoop` proved injective in
    `encodeInitSLCLoop_injective`, together with an explicit total deterministic Turing machine
    decider `TotalDecidable` (no free uncomputable representation oracle).
  - Sanity theorem `se1020_sanity_example` verifies `Example ex:slc:init:0` (`survey.tex`
    L5179-5194): `T = {x ≥ 0, x' ≤ x - y, y' ≥ y + 1}` has an LRF wrt `S_0 = {y = 1}`,
    whereas it has no LRF when `S_0 = ℚ²` (`init = []`).
-/

namespace DriveCurated.Batch243.SE1020

/-! ### Standalone Total Turing Decidability -/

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

/-! ### Rational SLC Loops with Polyhedral Initial States and LRFs -/

def dotIntRat : (n : Nat) → (Fin n → Int) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, a, x => (a 0 : ℚ) * x 0 + dotIntRat _ (fun i => a i.succ) (fun i => x i.succ)

private theorem dotIntRat_two (a : Fin 2 → Int) (x : Fin 2 → ℚ) :
    dotIntRat 2 a x = (a 0 : ℚ) * x 0 + (a 1 : ℚ) * x 1 := by
  change (a 0 : ℚ) * x 0 + ((a 1 : ℚ) * x 1 + 0) = (a 0 : ℚ) * x 0 + (a 1 : ℚ) * x 1
  ring

def dotRat : (n : Nat) → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, a, x => a 0 * x 0 + dotRat _ (fun i => a i.succ) (fun i => x i.succ)

private theorem dotRat_two (a x : Fin 2 → ℚ) :
    dotRat 2 a x = a 0 * x 0 + a 1 * x 1 := by
  change a 0 * x 0 + (a 1 * x 1 + 0) = a 0 * x 0 + a 1 * x 1
  ring

/-- Transition inequality `⟨coeffX, x⟩ + ⟨coeffX', x'⟩ + const ≥ 0` over `ℚ^(2n)`.
Integer coefficients are without loss of generality over `ℚ` after clearing positive denominators. -/
structure TransConstraint (n : Nat) where
  coeffX : Fin n → Int
  coeffX' : Fin n → Int
  const : Int

def TransConstraint.holds {n : Nat} (c : TransConstraint n) (x x' : Fin n → ℚ) : Prop :=
  0 ≤ dotIntRat n c.coeffX x + dotIntRat n c.coeffX' x' + (c.const : ℚ)

/-- State inequality `⟨coeff, x⟩ + const ≥ 0` over `ℚ^n`. -/
structure InitConstraint (n : Nat) where
  coeff : Fin n → Int
  const : Int

def InitConstraint.holds {n : Nat} (c : InitConstraint n) (x : Fin n → ℚ) : Prop :=
  0 ≤ dotIntRat n c.coeff x + (c.const : ℚ)

abbrev RatSLCLoop (n : Nat) := List (TransConstraint n)
abbrev RatPolyhedron (n : Nat) := List (InitConstraint n)

/-- A rational single-path linear-constraint (SLC) loop together with a polyhedral initial set `S_0`. -/
structure RatInitSLCLoop where
  numVars : Nat
  varsPos : 1 ≤ numVars
  loop : RatSLCLoop numVars
  init : RatPolyhedron numVars

def inLoop {n : Nat} (T : RatSLCLoop n) (x x' : Fin n → ℚ) : Prop :=
  ∀ c ∈ T, c.holds x x'

def inInit {n : Nat} (S0 : RatPolyhedron n) (x : Fin n → ℚ) : Prop :=
  ∀ c ∈ S0, c.holds x

/-- States reachable from initial polyhedron `S_0` along transitions of `T`. -/
inductive ReachableFromInit {n : Nat} (T : RatSLCLoop n) (S0 : RatPolyhedron n) :
    (Fin n → ℚ) → Prop where
  | init (x : Fin n → ℚ) : inInit S0 x → ReachableFromInit T S0 x
  | step {x x' : Fin n → ℚ} :
      ReachableFromInit T S0 x → inLoop T x x' → ReachableFromInit T S0 x'

/-- Affine linear function `ρ(x) = ⟨coeff, x⟩ + const` over `ℚ^n`. -/
structure AffineExpr (n : Nat) where
  coeff : Fin n → ℚ
  const : ℚ

def AffineExpr.eval {n : Nat} (f : AffineExpr n) (x : Fin n → ℚ) : ℚ :=
  dotRat n f.coeff x + f.const

/-- `T` has a linear ranking function (LRF) with respect to initial states `S_0` iff there exists
an affine linear function `ρ : ℚ^n → ℚ` such that `ρ(x) ≥ 0` and `ρ(x) - ρ(x') ≥ 1` hold on
every transition `(x, x') ∈ T` starting from a state `x ∈ reach(T, S_0)`. -/
def HasLRFWrtInit {n : Nat} (T : RatSLCLoop n) (S0 : RatPolyhedron n) : Prop :=
  ∃ f : AffineExpr n, ∀ x x' : Fin n → ℚ,
    ReachableFromInit T S0 x → inLoop T x x' →
      0 ≤ f.eval x ∧ 1 ≤ f.eval x - f.eval x'

/-! ### Self-Delimiting Prefix-Free Encoding -/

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
  | .ofNat n => false :: encodeNatPF n
  | .negSucc n => true :: encodeNatPF n

theorem prefixInj_encodeIntPF : PrefixInj encodeIntPF := by
  intro a b r₁ r₂ heq
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          injection heq with _ htail
          obtain ⟨rfl, rfl⟩ := prefixInj_encodeNatPF m n r₁ r₂ htail
          exact ⟨rfl, rfl⟩
      | negSucc _ => cases heq
  | negSucc m =>
      cases b with
      | ofNat _ => cases heq
      | negSucc n =>
          injection heq with _ htail
          obtain ⟨rfl, rfl⟩ := prefixInj_encodeNatPF m n r₁ r₂ htail
          exact ⟨rfl, rfl⟩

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
          injection heq with _ htail
          exact ⟨rfl, htail⟩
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

def encodeTransConstraint {n : Nat} (c : TransConstraint n) : List Bool :=
  encodeFinFun encodeIntPF n c.coeffX ++
  encodeFinFun encodeIntPF n c.coeffX' ++
  encodeIntPF c.const

theorem prefixInj_encodeTransConstraint (n : Nat) :
    PrefixInj (encodeTransConstraint (n := n)) := by
  intro a b r₁ r₂ heq
  rcases a with ⟨ax, ax', ac⟩
  rcases b with ⟨bx, bx', bc⟩
  dsimp only [encodeTransConstraint] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeFinFun prefixInj_encodeIntPF n ax bx _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeFinFun prefixInj_encodeIntPF n ax' bx' _ _ h1
  obtain ⟨rfl, hr⟩ := prefixInj_encodeIntPF ac bc r₁ r₂ h2
  exact ⟨rfl, hr⟩

def encodeInitConstraint {n : Nat} (c : InitConstraint n) : List Bool :=
  encodeFinFun encodeIntPF n c.coeff ++ encodeIntPF c.const

theorem prefixInj_encodeInitConstraint (n : Nat) :
    PrefixInj (encodeInitConstraint (n := n)) := by
  intro a b r₁ r₂ heq
  rcases a with ⟨ac, ak⟩
  rcases b with ⟨bc, bk⟩
  dsimp only [encodeInitConstraint] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeFinFun prefixInj_encodeIntPF n ac bc _ _ heq
  obtain ⟨rfl, hr⟩ := prefixInj_encodeIntPF ak bk r₁ r₂ h1
  exact ⟨rfl, hr⟩

/-- Concrete self-delimiting binary encoding of `(T, S_0)`. -/
def encodeInitSLCLoop (inst : RatInitSLCLoop) : List Bool :=
  encodeNatPF inst.numVars ++
  encodeListPF encodeTransConstraint inst.loop ++
  encodeListPF encodeInitConstraint inst.init

theorem encodeInitSLCLoop_injective :
    ∀ a b : RatInitSLCLoop, encodeInitSLCLoop a = encodeInitSLCLoop b → a = b := by
  intro a b heq
  rcases a with ⟨na, hna, la, ia⟩
  rcases b with ⟨nb, hnb, lb, ib⟩
  dsimp only [encodeInitSLCLoop] at heq
  have ha : encodeNatPF na ++ encodeListPF encodeTransConstraint la ++
      encodeListPF encodeInitConstraint ia ++ [] =
      encodeNatPF nb ++ encodeListPF encodeTransConstraint lb ++
      encodeListPF encodeInitConstraint ib ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ha
  obtain ⟨hn, h1⟩ := prefixInj_encodeNatPF na nb _ _ ha
  subst hn
  have h1' : encodeListPF (encodeTransConstraint (n := na)) la ++
      (encodeListPF (encodeInitConstraint (n := na)) ia ++ []) =
      encodeListPF (encodeTransConstraint (n := na)) lb ++
      (encodeListPF (encodeInitConstraint (n := na)) ib ++ []) := h1
  obtain ⟨hl, h2⟩ :=
    prefixInj_encodeListPF (prefixInj_encodeTransConstraint na) la lb _ _ h1'
  subst hl
  have h2' : encodeListPF (encodeInitConstraint (n := na)) ia ++ [] =
      encodeListPF (encodeInitConstraint (n := na)) ib ++ [] := h2
  obtain ⟨hi, _⟩ :=
    prefixInj_encodeListPF (prefixInj_encodeInitConstraint na) ia ib [] [] h2'
  subst hi
  rfl

/-! ### Open Problem Statement (`arXiv:2509.06752v3`, Chapter 4, §4.1.1, Open Problem 3) -/

/-- Binary language of rational SLC loops `T` that have an LRF with respect to a given
polyhedral initial set `S_0`. -/
def SLCLRFWrtPolyhedralInitLang : Language :=
  fun w => ∃ inst : RatInitSLCLoop,
    w = encodeInitSLCLoop inst ∧ HasLRFWrtInit inst.loop inst.init

/--
**SE1020 (`arXiv:2509.06752v3`, Ch. 4, §4.1.1, Open Problem 3):**
Is it decidable whether a given rational SLC loop `T` has a linear ranking function with
respect to a polyhedral set of initial states `S_0`?
-/
def SLCLRFWrtPolyhedralInitDecidable : Prop :=
  TotalDecidable SLCLRFWrtPolyhedralInitLang

/-! ### Non-Vacuity Sanity Witness (`survey.tex`, Example `ex:slc:init:0`) -/

private def exGuard : TransConstraint 2 :=
  { coeffX := fun i => if i.val == 0 then 1 else 0
    coeffX' := fun _ => 0
    const := 0 }

private def exDec : TransConstraint 2 :=
  { coeffX := fun i => if i.val == 0 then 1 else -1
    coeffX' := fun i => if i.val == 0 then -1 else 0
    const := 0 }

private def exInc : TransConstraint 2 :=
  { coeffX := fun i => if i.val == 0 then 0 else -1
    coeffX' := fun i => if i.val == 0 then 0 else 1
    const := -1 }

private def exLoop : RatSLCLoop 2 := [exGuard, exDec, exInc]

private def exInitLo : InitConstraint 2 :=
  { coeff := fun i => if i.val == 0 then 0 else 1, const := -1 }

private def exInitHi : InitConstraint 2 :=
  { coeff := fun i => if i.val == 0 then 0 else -1, const := 1 }

private def exInit : RatPolyhedron 2 := [exInitLo, exInitHi]

private theorem fin2_zero_eq : ((0 : Fin 2).val == 0) = true := by decide
private theorem fin2_one_eq : ((1 : Fin 2).val == 0) = false := by decide

private theorem exReach_y_ge_one (s : Fin 2 → ℚ)
    (hreach : ReachableFromInit exLoop exInit s) : 1 ≤ s 1 := by
  induction hreach with
  | init x hx =>
      have hlo := hx exInitLo (by simp [exInit])
      simp only [InitConstraint.holds, exInitLo, dotIntRat_two,
        fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte] at hlo
      push_cast at hlo
      linarith
  | step _ hstep ih =>
      have hinc := hstep exInc (by simp [exLoop])
      simp only [TransConstraint.holds, exInc, dotIntRat_two,
        fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte] at hinc
      push_cast at hinc
      linarith

/-- Sanity witness (`Example ex:slc:init:0`, `survey.tex` L5179-5194):
`T = {x ≥ 0, x' ≤ x - y, y' ≥ y + 1}` has the LRF `ρ(x, y) = x` with respect to
`S_0 = {y = 1}`, whereas without initial constraints (`S_0 = ℚ²`) it has no LRF. -/
theorem se1020_sanity_example :
    HasLRFWrtInit exLoop exInit ∧ ¬ HasLRFWrtInit exLoop [] := by
  constructor
  · refine ⟨⟨fun i => if i.val == 0 then 1 else 0, 0⟩, fun x x' hreach hstep => ?_⟩
    have hy : 1 ≤ x 1 := exReach_y_ge_one x hreach
    have hg := hstep exGuard (by simp [exLoop])
    have hd := hstep exDec (by simp [exLoop])
    simp only [TransConstraint.holds, exGuard, exDec, dotIntRat_two,
      fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte] at hg hd
    push_cast at hg hd
    simp only [AffineExpr.eval, dotRat_two,
      fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith
  · rintro ⟨f, hf⟩
    let a : ℚ := f.coeff 0
    let b : ℚ := f.coeff 1
    let c : ℚ := f.const
    have hreachAll : ∀ u : Fin 2 → ℚ, ReachableFromInit exLoop [] u := fun u =>
      ReachableFromInit.init u (fun _ hm => nomatch hm)
    let u0 : Fin 2 → ℚ := fun _ => 0
    let v0 : Fin 2 → ℚ := fun i => if i.val == 0 then 0 else 1
    have hstep0 : inLoop exLoop u0 v0 := by
      intro tc hmem
      simp only [exLoop, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;>
        · simp only [TransConstraint.holds, exGuard, exDec, exInc, dotIntRat_two, u0, v0,
            fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte]
          norm_num
    have hf0 := hf u0 v0 (hreachAll u0) hstep0
    simp only [AffineExpr.eval, dotRat_two, u0, v0,
      fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte] at hf0
    have hc0 : 0 ≤ c := by dsimp [c]; linarith
    have hb1 : b ≤ -1 := by dsimp [b]; linarith
    by_cases ha : a ≤ 0
    · let k : ℚ := c + 1
      let u1 : Fin 2 → ℚ := fun _ => k
      let v1 : Fin 2 → ℚ := fun i => if i.val == 0 then 0 else k + 1
      have hstep1 : inLoop exLoop u1 v1 := by
        intro tc hmem
        simp only [exLoop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;>
          · simp only [TransConstraint.holds, exGuard, exDec, exInc, dotIntRat_two, u1, v1,
              fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte]
            push_cast
            dsimp [k]
            linarith
      have hf1 := hf u1 v1 (hreachAll u1) hstep1
      simp only [AffineExpr.eval, dotRat_two, u1, v1,
        fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte] at hf1
      have hak : a * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (by dsimp [k]; linarith)
      have hbk : (b + 1) * k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [k]; linarith)
      have hrew : f.coeff 0 * k + f.coeff 1 * k + f.const = a * k + (b + 1) * k - 1 := by
        dsimp [a, b, c, k]
        ring
      linarith
    · have hap : 0 < a := by linarith
      have hane : a ≠ 0 := ne_of_gt hap
      let k : ℚ := (2 - b) * a⁻¹
      let u2 : Fin 2 → ℚ := fun i => if i.val == 0 then 0 else -k
      let v2 : Fin 2 → ℚ := fun i => if i.val == 0 then k else 1 - k
      have hstep2 : inLoop exLoop u2 v2 := by
        intro tc hmem
        simp only [exLoop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;>
          · simp only [TransConstraint.holds, exGuard, exDec, exInc, dotIntRat_two, u2, v2,
              fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte]
            push_cast
            linarith
      have hf2 := hf u2 v2 (hreachAll u2) hstep2
      simp only [AffineExpr.eval, dotRat_two, u2, v2,
        fin2_zero_eq, fin2_one_eq, Bool.false_eq_true, ↓reduceIte] at hf2
      have hak : a * k = 2 - b := by
        calc
          a * k = (2 - b) * (a * a⁻¹) := by dsimp [k]; ring
          _ = (2 - b) * 1 := by rw [mul_inv_cancel₀ hane]
          _ = 2 - b := by ring
      have hdiff : f.coeff 0 * 0 + f.coeff 1 * (-k) + f.const -
          (f.coeff 0 * k + f.coeff 1 * (1 - k) + f.const) = -(a * k) - b := by
        dsimp [a, b]
        ring
      linarith

end DriveCurated.Batch243.SE1020
