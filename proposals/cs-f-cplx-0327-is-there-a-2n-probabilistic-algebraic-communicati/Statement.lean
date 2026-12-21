/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B129db-TC777): can one prove a
2n lower bound on the bounded-error probabilistic algebraic communication complexity of the real
inner-product threshold S(IP_n) over ℝ and the complex inner-product variety V(IP_n) over ℂ?

Source: Manon Blanc, Prateek Dwivedi, Magnus Rahbek Dalgaard Hansen, Nutan Limaye and Meena
Mahajan, "Tight Lower Bounds for Algebraic Communication and Applications" (arXiv:2609.17082v2),
Sections 1.3 and 2.2. For both S(IP_n) over ℝ and V(IP_n) over ℂ they prove a lower bound of
2n - 4 and ask whether a lower bound of 2n can be proved ("Can we prove a lower bound of 2n for
these problems?"). This is a narrow +4 additive gap; only 2n - 4 is currently proved.

What `Goal` states: for every n ≥ 3, every bounded-error (error ≤ 1/3) finite-support probabilistic
algebraic communication protocol recognizing S(IP_n) over ℝ, and every such protocol recognizing
V(IP_n) over ℂ, has cost at least 2n.

Modelling choices (Section 2.2, Definitions 2.8 and 2.9): the cost of a deterministic protocol is its depth = the maximum
number of internal nodes on a root-to-leaf path; messages are arbitrary (unbounded-degree)
polynomials of one party's n-vector appended to the transcript; the referee branches 3-way on the
sign (< 0, = 0, > 0) of a testing polynomial over ℝ, and 2-way on (= 0, ≠ 0) over ℂ (complex numbers
as pairs of reals); a probabilistic protocol is a finite-support distribution over deterministic
protocols with positive weights summing to 1, and its cost is the maximum depth in its support.
S(IP_n) = {(X,Y) : ∑ X_i Y_i ≤ 0}; V(IP_n) = {(X,Y) : ∑ X_i Y_i = 0}.
-/
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.AlgebraicCommunicationInnerProduct

/-- Constructive multivariate polynomial AST over coefficient type `F` in `k` variables. -/
inductive AlgPoly (F : Type) (k : Nat) where
  | const (c : F)
  | var (i : Fin k)
  | add (p q : AlgPoly F k)
  | mul (p q : AlgPoly F k)

/-- Complex numbers represented explicitly as pairs of reals `(re, im)`. -/
abbrev ComplexPair := ℝ × ℝ

/-- Addition on `ComplexPair`. -/
noncomputable def cAdd (z w : ComplexPair) : ComplexPair :=
  (z.1 + w.1, z.2 + w.2)

/-- Multiplication on `ComplexPair`. -/
noncomputable def cMul (z w : ComplexPair) : ComplexPair :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Sum of a list of `ComplexPair` values. -/
noncomputable def cSum : List ComplexPair → ComplexPair
  | [] => (0, 0)
  | z :: zs => cAdd z (cSum zs)

/-- Evaluate a real multivariate polynomial AST at `x : Fin k → ℝ`. -/
noncomputable def evalPolyR {k : Nat} : AlgPoly ℝ k → (Fin k → ℝ) → ℝ
  | .const c, _ => c
  | .var i, x => x i
  | .add p q, x => evalPolyR p x + evalPolyR q x
  | .mul p q, x => evalPolyR p x * evalPolyR q x

/-- Evaluate a complex multivariate polynomial AST at `z : Fin k → ComplexPair`. -/
noncomputable def evalPolyC {k : Nat} : AlgPoly ComplexPair k → (Fin k → ComplexPair) → ComplexPair
  | .const c, _ => c
  | .var i, z => z i
  | .add p q, z => cAdd (evalPolyC p z) (evalPolyC q z)
  | .mul p q, z => cMul (evalPolyC p z) (evalPolyC q z)

/-- Append one value `v` to a transcript `h : Fin r → F` to form `Fin (r + 1) → F`. -/
def snocVec {F : Type} {r : Nat} (h : Fin r → F) (v : F) : Fin (r + 1) → F :=
  fun i =>
    if hlt : i.val < r then h ⟨i.val, hlt⟩ else v

/-- Deterministic algebraic set-recognition protocol tree over `ℝ` (Section 2.2, Definition 2.8): at level `r`,
    Alice (`fromAlice = true`) or Bob broadcasts a polynomial message of their own `n`-vector, and
    the referee branches 3-way on the sign of a testing polynomial over the transcript. -/
inductive AlgProtoR (n : Nat) : Nat → Type where
  | leaf {r : Nat} (accept : Bool) : AlgProtoR n r
  | node {r : Nat} (fromAlice : Bool) (msg : AlgPoly ℝ n) (test : AlgPoly ℝ (r + 1))
      (lt eq gt : AlgProtoR n (r + 1)) : AlgProtoR n r

/-- Deterministic algebraic set-recognition protocol tree over `ℂ` (Section 2.2, Definition 2.8): branches 2-way
    on `= 0` vs `≠ 0`. -/
inductive AlgProtoC (n : Nat) : Nat → Type where
  | leaf {r : Nat} (accept : Bool) : AlgProtoC n r
  | node {r : Nat} (fromAlice : Bool) (msg : AlgPoly ComplexPair n)
      (test : AlgPoly ComplexPair (r + 1))
      (eq neq : AlgProtoC n (r + 1)) : AlgProtoC n r

/-- Cost (depth = maximum number of internal nodes on a root-to-leaf path) over `ℝ`. -/
def protoCostR {n r : Nat} : AlgProtoR n r → Nat
  | .leaf _ => 0
  | .node _ _ _ lt eq gt => 1 + max (protoCostR lt) (max (protoCostR eq) (protoCostR gt))

/-- Cost (depth = maximum number of internal nodes on a root-to-leaf path) over `ℂ`. -/
def protoCostC {n r : Nat} : AlgProtoC n r → Nat
  | .leaf _ => 0
  | .node _ _ _ eq neq => 1 + max (protoCostC eq) (protoCostC neq)

section AlgebraicEval
open Classical

/-- Execute a deterministic real algebraic protocol on `(X, Y)` from transcript `h`. -/
noncomputable def runProtoR {n r : Nat} :
    AlgProtoR n r → (Fin n → ℝ) → (Fin n → ℝ) → (Fin r → ℝ) → Bool
  | .leaf acc, _, _, _ => acc
  | .node fromAlice msg test lt eq gt, X, Y, h =>
    let mVal := if fromAlice then evalPolyR msg X else evalPolyR msg Y
    let h' := snocVec h mVal
    let tVal := evalPolyR test h'
    if tVal < 0 then runProtoR lt X Y h'
    else if tVal = 0 then runProtoR eq X Y h'
    else runProtoR gt X Y h'

/-- Execute a deterministic complex algebraic protocol on `(X, Y)` from transcript `h`. -/
noncomputable def runProtoC {n r : Nat} :
    AlgProtoC n r → (Fin n → ComplexPair) → (Fin n → ComplexPair) → (Fin r → ComplexPair) → Bool
  | .leaf acc, _, _, _ => acc
  | .node fromAlice msg test eq neq, X, Y, h =>
    let mVal := if fromAlice then evalPolyC msg X else evalPolyC msg Y
    let h' := snocVec h mVal
    let tVal := evalPolyC test h'
    if tVal = (0, 0) then runProtoC eq X Y h'
    else runProtoC neq X Y h'

/-- Acceptance probability of a finite-support probabilistic real algebraic protocol. -/
noncomputable def acceptProbR {n : Nat} (dist : List (ℝ × AlgProtoR n 0))
    (X Y : Fin n → ℝ) : ℝ :=
  ((dist.filter fun p => runProtoR p.2 X Y Fin.elim0).map Prod.fst).sum

/-- Acceptance probability of a finite-support probabilistic complex algebraic protocol. -/
noncomputable def acceptProbC {n : Nat} (dist : List (ℝ × AlgProtoC n 0))
    (X Y : Fin n → ComplexPair) : ℝ :=
  ((dist.filter fun p => runProtoC p.2 X Y Fin.elim0).map Prod.fst).sum

end AlgebraicEval

/-- Maximum depth across all deterministic protocols in the support of a real distribution. -/
def maxCostR {n : Nat} (dist : List (ℝ × AlgProtoR n 0)) : Nat :=
  (dist.map fun p => protoCostR p.2).foldl max 0

/-- Maximum depth across all deterministic protocols in the support of a complex distribution. -/
def maxCostC {n : Nat} (dist : List (ℝ × AlgProtoC n 0)) : Nat :=
  (dist.map fun p => protoCostC p.2).foldl max 0

/-- A finite-support probabilistic real algebraic protocol recognizing `S` with error ≤ 1/3. -/
def IsValidProbProtoR (n : Nat) (dist : List (ℝ × AlgProtoR n 0))
    (S : (Fin n → ℝ) → (Fin n → ℝ) → Prop) : Prop :=
  (∀ p ∈ dist, (0 : ℝ) < p.1) ∧
  (dist.map Prod.fst).sum = (1 : ℝ) ∧
  ∀ X Y : Fin n → ℝ,
    (S X Y → (2 : ℝ) ≤ 3 * acceptProbR dist X Y) ∧
    (¬ S X Y → 3 * acceptProbR dist X Y ≤ (1 : ℝ))

/-- A finite-support probabilistic complex algebraic protocol recognizing `S` with error ≤ 1/3. -/
def IsValidProbProtoC (n : Nat) (dist : List (ℝ × AlgProtoC n 0))
    (S : (Fin n → ComplexPair) → (Fin n → ComplexPair) → Prop) : Prop :=
  (∀ p ∈ dist, (0 : ℝ) < p.1) ∧
  (dist.map Prod.fst).sum = (1 : ℝ) ∧
  ∀ X Y : Fin n → ComplexPair,
    (S X Y → (2 : ℝ) ≤ 3 * acceptProbC dist X Y) ∧
    (¬ S X Y → 3 * acceptProbC dist X Y ≤ (1 : ℝ))

/-- Real inner-product threshold set `S(IP_n) = {(X, Y) ∈ ℝ^n × ℝ^n | ∑ X_i Y_i ≤ 0}`. -/
def RealIPThreshold (n : Nat) (X Y : Fin n → ℝ) : Prop :=
  ((List.finRange n).map fun i => X i * Y i).sum ≤ (0 : ℝ)

/-- Complex inner-product variety `V(IP_n) = {(X, Y) ∈ ℂ^n × ℂ^n | ∑ X_i Y_i = 0}`. -/
def ComplexIPVariety (n : Nat) (X Y : Fin n → ComplexPair) : Prop :=
  cSum ((List.finRange n).map fun i => cMul (X i) (Y i)) = ((0 : ℝ), (0 : ℝ))

/-- TC777: for every n ≥ 3, is the bounded-error probabilistic algebraic communication complexity of
    both S(IP_n) over ℝ and V(IP_n) over ℂ at least 2n? (Only 2n - 4 is currently proved.) -/
def Goal : Prop :=
  ∀ n : Nat, 3 ≤ n →
    (∀ dist : List (ℝ × AlgProtoR n 0),
      IsValidProbProtoR n dist (RealIPThreshold n) → 2 * n ≤ maxCostR dist) ∧
    (∀ dist : List (ℝ × AlgProtoC n 0),
      IsValidProbProtoC n dist (ComplexIPVariety n) → 2 * n ≤ maxCostC dist)

end Boundless.Problems.Curated.AlgebraicCommunicationInnerProduct
