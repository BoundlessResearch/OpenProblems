import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# SE1017 — Decidability of Piecewise Linear and Lexicographic Ranking Function Synthesis for MLC Loops

Primary source:
  Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2026),
  "Termination Analysis of Linear-Constraint Programs",
  Foundations and Trends in Programming Languages 10(1-2):1-145,
  arXiv:2509.06752v3 [cs.LO] (July 2026), Chapter 9, Section 9.1 ("Monotonicity Constraints
  and Ranking Functions").
  URL: https://arxiv.org/abs/2509.06752

Verbatim open quote (`survey.tex` L9527-9533):
  "Is it decidable whether a general CFG (or, for simplicity, an MLC loop) has a piecewise LRF?
   A piecewise LLRF? (Here we should allow LLRF positions to include arbitrary linear expressions
   in the program variables; and similarly for the conditions defining the pieces)."

Follow-up context:
  - Toghrul Karimov, Joël Ouaknine, and James Worrell (2026), "Termination is Decidable for
    Linear Constraint Loops over the Reals", arXiv:2612.11770v1, explicitly excludes rational and
    integer loops and does not address piecewise LRF or LLRF synthesis for MLC loops.

Formalization notes:
  - Standalone Lean 4 `v4.36.0` + Mathlib formalization over `ℚ^n` (not custom `RatQ`).
  - Eliminates Batch 242 `Domain4_SoftwarePL.lean` issues:
    1. Supports both non-strict (`≥ 0`) and strict (`> 0`) linear constraints in loop paths
       and piece guards (`strict : Bool`).
    2. Defines `PiecewiseAffine` / `PiecewiseLex` deterministically as an ordered guard cascade
       (first matching polyhedral region wins, defaulting to a base affine expression), avoiding
       non-deterministic evaluation when guard regions overlap.
    3. Formalizes both piecewise LRFs (`HasPiecewiseLRF`) and piecewise LLRFs (`HasPiecewiseLLRF`
       following `survey.tex` Definition `def:llrf`: `f_k(x) ≥ 0`, `∀ j < k, f_j(x) ≥ f_j(x')`,
       `f_k(x) - f_k(x') ≥ 1`).
    4. Uses a concrete prefix-free injective encoder `encodeMLCLoop` (`encodeMLCLoop_injective`)
       and finite-state (`Fin (q + 1)`) total halting Turing machines (`TotalDecidable`) without
       an uncomputable `EncodesMLCLoop` parameter.
  - Sanity theorems prove `encodeMLCLoop_injective`, `se1017_sanity_witness` (1-variable
    decrementing loop `x ≥ 0 ∧ x' ≤ x - 1` admits a 1-piece LRF `f(x) = x`), and
    `hasPiecewiseLLRF_of_hasPiecewiseLRF`.
-/

namespace DriveCurated.Batch242.SE1017

/-! ### Standalone Finite-State Total-Halting Turing Machine -/

abbrev Language := List Bool → Prop

abbrev Cell := Option Bool

structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

inductive Dir where
  | stay
  | left
  | right
  deriving DecidableEq

def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := none, right := t.head :: t.right }
      | c :: cs => { left := cs, head := c, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := none, right := [] }
      | c :: cs => { left := t.head :: t.left, head := c, right := cs }

inductive Instruction (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (dir : Dir)

abbrev Table (q : Nat) := Fin (q + 1) → Cell → Instruction q

def run {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, t =>
      match m s t.head with
      | .accept => some true
      | .reject => some false
      | .step next write dir => run m fuel next (move dir { t with head := write })

def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

/-- A language is Turing-decidable if a deterministic finite-state (`Fin (q + 1)`) one-tape
    Turing machine halts in finite time on every input `x`, accepting iff `L x`. -/
def TotalDecidable (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x : List Bool,
    ∃ fuel : Nat,
      (L x → run m fuel ⟨0, Nat.zero_lt_succ q⟩ (initTape x) = some true) ∧
      (¬ L x → run m fuel ⟨0, Nat.zero_lt_succ q⟩ (initTape x) = some false)

/-! ### Rational Multi-Path Linear-Constraint (MLC) Loops and Piecewise LRFs / LLRFs -/

/-- Standard inner product `⟨a, x⟩` between an integer vector `a` and rational state `x ∈ ℚ^n`. -/
def dotIntRat : (n : Nat) → (Fin n → Int) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, a, x => (a 0 : ℚ) * x 0 + dotIntRat _ (fun i => a i.succ) (fun i => x i.succ)

private lemma dotIntRat_one (a : Fin 1 → Int) (x : Fin 1 → ℚ) :
    dotIntRat 1 a x = (a 0 : ℚ) * x 0 := by
  change (a 0 : ℚ) * x 0 + 0 = (a 0 : ℚ) * x 0
  linarith

/-- Standard inner product `⟨a, x⟩` on `ℚ^n`. -/
def dotRat : (n : Nat) → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, a, x => a 0 * x 0 + dotRat _ (fun i => a i.succ) (fun i => x i.succ)

private lemma dotRat_one (a x : Fin 1 → ℚ) : dotRat 1 a x = a 0 * x 0 := by
  change a 0 * x 0 + 0 = a 0 * x 0
  linarith

/-- A rational transition constraint `⟨a, x⟩ + ⟨a', x'⟩ + c ≥ 0` (or `> 0` if `strict = true`)
    with denominators cleared to integers without loss of generality over `ℚ^n`. -/
structure TransConstraint (n : Nat) where
  coeffX : Fin n → Int
  coeffX' : Fin n → Int
  const : Int
  strict : Bool

def TransConstraint.holds {n : Nat} (c : TransConstraint n) (x x' : Fin n → ℚ) : Prop :=
  let lhs := dotIntRat n c.coeffX x + dotIntRat n c.coeffX' x' + (c.const : ℚ)
  if c.strict then 0 < lhs else 0 ≤ lhs

/-- A rational multi-path linear-constraint (MLC) loop with `numVars ≥ 1` variables
    and a nonempty finite list of conjunctive transition paths. -/
structure RatMLCLoop where
  numVars : Nat
  varsPos : 1 ≤ numVars
  paths : List (List (TransConstraint numVars))
  pathsNonempty : paths ≠ []

/-- Transition step relation `(x, x') ∈ T_1 ∪ ⋯ ∪ T_k` of an MLC loop over `ℚ^n`. -/
def RatMLCLoop.step (loop : RatMLCLoop) (x x' : Fin loop.numVars → ℚ) : Prop :=
  ∃ path ∈ loop.paths, ∀ c ∈ path, c.holds x x'

/-- Rational linear state guard `⟨a, x⟩ + c ≥ 0` (or `> 0` if `strict = true`). -/
structure RatStateGuard (n : Nat) where
  coeff : Fin n → ℚ
  const : ℚ
  strict : Bool

def RatStateGuard.holds {n : Nat} (g : RatStateGuard n) (x : Fin n → ℚ) : Prop :=
  let lhs := dotRat n g.coeff x + g.const
  if g.strict then 0 < lhs else 0 ≤ lhs

/-- Rational affine expression `⟨a, x⟩ + c`. -/
structure AffineExpr (n : Nat) where
  coeff : Fin n → ℚ
  const : ℚ

def AffineExpr.eval {n : Nat} (e : AffineExpr n) (x : Fin n → ℚ) : ℚ :=
  dotRat n e.coeff x + e.const

/-- Ordered piecewise-affine vector function `ℚ^n → ℚ^d`: the first branch whose
    polyhedral guard conjunction holds determines the value, with `defaultExpr` outside
    explicit branches (equivalently representing any finite polyhedral partition). -/
structure PiecewiseLexFun (n d : Nat) where
  branches : List (List (RatStateGuard n) × (Fin d → AffineExpr n))
  defaultExpr : Fin d → AffineExpr n

section ClassicalEval
open Classical

noncomputable def evalBranches {n d : Nat} :
    List (List (RatStateGuard n) × (Fin d → AffineExpr n)) →
    (Fin d → AffineExpr n) → (Fin n → ℚ) → Fin d → ℚ
  | [], dflt, x, i => (dflt i).eval x
  | (gs, expr) :: rest, dflt, x, i =>
      if ∀ g ∈ gs, g.holds x then (expr i).eval x else evalBranches rest dflt x i

noncomputable def PiecewiseLexFun.eval {n d : Nat} (f : PiecewiseLexFun n d)
    (x : Fin n → ℚ) : Fin d → ℚ :=
  evalBranches f.branches f.defaultExpr x

end ClassicalEval

/-- Existence of a piecewise linear ranking function (`piecewise LRF`, `d = 1`) for `loop`:
    `f(x) ≥ 0` and `f(x) - f(x') ≥ 1` on every valid transition `(x, x')` of `loop`. -/
def HasPiecewiseLRF (loop : RatMLCLoop) : Prop :=
  ∃ f : PiecewiseLexFun loop.numVars 1,
    ∀ x x' : Fin loop.numVars → ℚ,
      loop.step x x' →
      let z : Fin 1 := ⟨0, by omega⟩
      0 ≤ f.eval x z ∧ 1 ≤ f.eval x z - f.eval x' z

/-- Existence of a piecewise lexicographic-linear ranking function (`piecewise LLRF`,
    `survey.tex` Definition `def:llrf`) of some finite depth `d ≥ 1` for `loop`. -/
def HasPiecewiseLLRF (loop : RatMLCLoop) : Prop :=
  ∃ (d : Nat) (_ : 1 ≤ d) (f : PiecewiseLexFun loop.numVars d),
    ∀ x x' : Fin loop.numVars → ℚ,
      loop.step x x' →
      ∃ k : Fin d,
        0 ≤ f.eval x k ∧
        (∀ j : Fin d, j.val < k.val → f.eval x' j ≤ f.eval x j) ∧
        1 ≤ f.eval x k - f.eval x' k

/-! ### Prefix-Free Injective Binary Encoding of Rational MLC Loops -/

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
  refine Nat.strong_induction_on k fun k ih => ?_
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
      · simp [hmod]
        omega
      · have hmod0 : (n + 1) % 2 = 0 := by omega
        simp [hmod0]
        omega

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ h
  injection h with hb hr
  exact ⟨hb, hr⟩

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
  encodeIntPF c.const ++
  encodeBoolPF c.strict

theorem prefixInj_encodeTransConstraint (n : Nat) :
    PrefixInj (encodeTransConstraint (n := n)) := by
  intro a b r₁ r₂ heq
  rcases a with ⟨ax, ax', ac, as⟩
  rcases b with ⟨bx, bx', bc, bs⟩
  dsimp only [encodeTransConstraint] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeFinFun prefixInj_encodeIntPF n ax bx _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeFinFun prefixInj_encodeIntPF n ax' bx' _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeIntPF ac bc _ _ h2
  obtain ⟨rfl, hr⟩ := prefixInj_encodeBoolPF as bs r₁ r₂ h3
  exact ⟨rfl, hr⟩

/-- Concrete self-delimiting binary encoding of a rational MLC loop. -/
def encodeMLCLoop (loop : RatMLCLoop) : List Bool :=
  encodeNatPF loop.numVars ++ encodeListPF (encodeListPF encodeTransConstraint) loop.paths

theorem encodeMLCLoop_injective : ∀ a b : RatMLCLoop, encodeMLCLoop a = encodeMLCLoop b → a = b := by
  intro a b heq
  rcases a with ⟨na, hna, pa, hpa⟩
  rcases b with ⟨nb, hnb, pb, hpb⟩
  dsimp only [encodeMLCLoop] at heq
  have ha : encodeNatPF na ++ encodeListPF (encodeListPF encodeTransConstraint) pa ++ [] =
      encodeNatPF nb ++ encodeListPF (encodeListPF encodeTransConstraint) pb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc] at ha
  obtain ⟨hn, hp⟩ := prefixInj_encodeNatPF na nb _ _ ha
  subst hn
  have hp0 : encodeListPF (encodeListPF (encodeTransConstraint (n := na))) pa ++ [] =
      encodeListPF (encodeListPF (encodeTransConstraint (n := na))) pb ++ [] := hp
  obtain ⟨hpeq, _⟩ :=
    prefixInj_encodeListPF (prefixInj_encodeListPF (prefixInj_encodeTransConstraint na))
      pa pb [] [] hp0
  subst hpeq
  rfl

/-! ### Open Problem Statement (`arXiv:2509.06752v3`, Chapter 9, §9.1) -/

def PiecewiseLRFLang : Language :=
  fun w => ∃ loop : RatMLCLoop, w = encodeMLCLoop loop ∧ HasPiecewiseLRF loop

def PiecewiseLLRFLang : Language :=
  fun w => ∃ loop : RatMLCLoop, w = encodeMLCLoop loop ∧ HasPiecewiseLLRF loop

/--
**SE1017 (`arXiv:2509.06752v3`, Ch. 9, §9.1):**
Is it decidable whether an arbitrary rational MLC loop admits a piecewise linear ranking
function (`PiecewiseLRF`), and is it decidable whether it admits a piecewise
lexicographic-linear ranking function (`PiecewiseLLRF`)?
-/
def PiecewiseLRFAndLLRFDecidable : Prop :=
  TotalDecidable PiecewiseLRFLang ∧ TotalDecidable PiecewiseLLRFLang

/-! ### Sanity Theorems -/

/-- Every piecewise LRF directly gives a depth-1 piecewise LLRF. -/
theorem hasPiecewiseLLRF_of_hasPiecewiseLRF {loop : RatMLCLoop} (h : HasPiecewiseLRF loop) :
    HasPiecewiseLLRF loop := by
  rcases h with ⟨f, hf⟩
  refine ⟨1, by omega, f, fun x x' hstep => ?_⟩
  obtain ⟨hnn, hdec⟩ := hf x x' hstep
  refine ⟨⟨0, by omega⟩, hnn, fun j hj => ?_, hdec⟩
  omega

/-- Sanity witness: the 1-variable decrementing MLC loop `{x ≥ 0, x' ≤ x - 1}` admits
    both a piecewise LRF `f(x) = x` and a piecewise LLRF. -/
theorem se1017_sanity_witness :
    ∃ loop : RatMLCLoop, HasPiecewiseLRF loop ∧ HasPiecewiseLLRF loop := by
  let c0 : TransConstraint 1 :=
    { coeffX := fun _ => 1, coeffX' := fun _ => 0, const := 0, strict := false }
  let c1 : TransConstraint 1 :=
    { coeffX := fun _ => 1, coeffX' := fun _ => -1, const := -1, strict := false }
  let loop : RatMLCLoop :=
    { numVars := 1
      varsPos := by omega
      paths := [[c0, c1]]
      pathsNonempty := by simp }
  let idExpr : AffineExpr 1 := { coeff := fun _ => 1, const := 0 }
  let f : PiecewiseLexFun 1 1 := { branches := [], defaultExpr := fun _ => idExpr }
  have hlrf : HasPiecewiseLRF loop := by
    refine ⟨f, fun x x' hstep => ?_⟩
    rcases hstep with ⟨path, hpath, hsat⟩
    simp only [loop, List.mem_cons, List.not_mem_nil, or_false] at hpath
    subst hpath
    have hc0 := hsat c0 (by simp)
    have hc1 := hsat c1 (by simp)
    simp only [TransConstraint.holds, loop, c0, c1, Bool.false_eq_true, ↓reduceIte,
      dotIntRat_one] at hc0 hc1
    push_cast at hc0 hc1
    have hev : ∀ y : Fin 1 → ℚ, f.eval y ⟨0, by omega⟩ = y 0 := by
      intro y
      change dotRat 1 (fun _ => 1) y + 0 = y 0
      rw [dotRat_one]
      linarith
    dsimp only
    rw [hev x, hev x']
    constructor <;> linarith
  exact ⟨loop, hlrf, hasPiecewiseLLRF_of_hasPiecewiseLRF hlrf⟩

end DriveCurated.Batch242.SE1017
