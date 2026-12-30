import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# SE1010 — Sufficiency of Polyhedral Invariants for Linear Ranking Functions of SLC Loops

Source: Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2026),
"Termination Analysis of Linear-Constraint Programs"
Foundations and Trends in Programming Languages 10(1-2):1-145 (arXiv:2509.06752v3),
Chapter 4, Section 4.1.1, Open Problem 4.

Verbatim quote:
  "Are polyhedral invariants sufficient for deciding if an LRF exists for a given SLC
  loop T w.r.t. a polyhedral set of initial states S_0? That is, does T_{S_0} have an LRF
  if and only if there exists a polyhedral invariant I(x) such that T(x, x') /\ I(x) has
  an LRF?"
-/

namespace DriveCurated.Batch239.SE1010

/-- Standard inner product `⟨a, x⟩` on `ℚ^n`. -/
def dotVec : (n : Nat) → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, a, x => a 0 * x 0 + dotVec _ (fun i => a i.succ) (fun i => x i.succ)

private lemma dotVec_one (a x : Fin 1 → ℚ) : dotVec 1 a x = a 0 * x 0 := by
  change a 0 * x 0 + 0 = a 0 * x 0
  linarith

/-- A rational state-space half-space `⟨a, x⟩ + c ≥ 0` over `ℚ^n`. -/
structure RatStateConstraint (n : Nat) where
  coeff : Fin n → ℚ
  const : ℚ

/-- Evaluation of a rational state constraint at `x ∈ ℚ^n`. -/
def RatStateConstraint.holds {n : Nat} (c : RatStateConstraint n) (x : Fin n → ℚ) : Prop :=
  0 ≤ dotVec n c.coeff x + c.const

/-- A rational convex polyhedron in `ℚ^n` given by finitely many linear inequalities. -/
abbrev RatStatePoly (n : Nat) := List (RatStateConstraint n)

/-- Membership of `x` in rational state polyhedron `P ⊆ ℚ^n`. -/
def memStatePoly {n : Nat} (P : RatStatePoly n) (x : Fin n → ℚ) : Prop :=
  ∀ c ∈ P, c.holds x

/-- A rational transition inequality `⟨a, x⟩ + ⟨a', x'⟩ + c ≥ 0` over `ℚ^n × ℚ^n`. -/
structure RatTransConstraint (n : Nat) where
  coeffX : Fin n → ℚ
  coeffX' : Fin n → ℚ
  const : ℚ

/-- Evaluation of a rational transition constraint at `(x, x')`. -/
def RatTransConstraint.holds {n : Nat} (c : RatTransConstraint n)
    (x x' : Fin n → ℚ) : Prop :=
  0 ≤ dotVec n c.coeffX x + dotVec n c.coeffX' x' + c.const

/-- A rational single-path linear-constraint (SLC) loop `T ⊆ ℚ^(2n)`. -/
abbrev RatLoop (n : Nat) := List (RatTransConstraint n)

/-- Membership of transition `(x, x')` in SLC loop `T`. -/
def memLoop {n : Nat} (T : RatLoop n) (x x' : Fin n → ℚ) : Prop :=
  ∀ c ∈ T, c.holds x x'

/-- Reachable states `reach(T, S_0)` starting from initial polyhedron `S_0`. -/
inductive Reach {n : Nat} (T : RatLoop n) (S0 : RatStatePoly n) : (Fin n → ℚ) → Prop where
  | init {x : Fin n → ℚ} : memStatePoly S0 x → Reach T S0 x
  | step {x x' : Fin n → ℚ} : Reach T S0 x → memLoop T x x' → Reach T S0 x'

/-- Restricted transition relation `T_{S_0}` consisting of transitions `(x, x') ∈ T`
whose pre-state `x` is reachable from `S_0`. -/
def TransRestricted {n : Nat} (T : RatLoop n) (S0 : RatStatePoly n)
    (x x' : Fin n → ℚ) : Prop :=
  Reach T S0 x ∧ memLoop T x x'

/-- Conjoined transition relation `T(x, x') ∧ I(x)` for a state polyhedron `I`. -/
def AndStatePoly {n : Nat} (T : RatLoop n) (I : RatStatePoly n)
    (x x' : Fin n → ℚ) : Prop :=
  memStatePoly I x ∧ memLoop T x x'

/-- An affine function `ρ(x) = ⟨c, x⟩ + c₀` is a linear ranking function (LRF) for
transition relation `R` iff `ρ(x) ≥ 0` and `ρ(x) - ρ(x') ≥ 1` on every `(x, x') ∈ R`. -/
def IsLinearRankingFunction {n : Nat} (R : (Fin n → ℚ) → (Fin n → ℚ) → Prop)
    (c : Fin n → ℚ) (c0 : ℚ) : Prop :=
  ∀ x x' : Fin n → ℚ, R x x' →
    0 ≤ dotVec n c x + c0 ∧
    1 ≤ (dotVec n c x + c0) - (dotVec n c x' + c0)

/-- Existence of a linear ranking function for transition relation `R`. -/
def HasLRF {n : Nat} (R : (Fin n → ℚ) → (Fin n → ℚ) → Prop) : Prop :=
  ∃ (c : Fin n → ℚ) (c0 : ℚ), IsLinearRankingFunction R c c0

/-- `I ⊆ ℚ^n` is an inductive polyhedral invariant for `T` w.r.t. `S_0` iff
`S_0 ⊆ I` and `I` is closed under transitions of `T`. -/
def IsInductivePolyInv {n : Nat} (T : RatLoop n) (S0 I : RatStatePoly n) : Prop :=
  (∀ x : Fin n → ℚ, memStatePoly S0 x → memStatePoly I x) ∧
  (∀ x x' : Fin n → ℚ, memStatePoly I x → memLoop T x x' → memStatePoly I x')

/-- Soundness helper: every inductive polyhedral invariant overapproximates `reach(T, S_0)`. -/
theorem inductiveInv_contains_reach {n : Nat} (T : RatLoop n) (S0 I : RatStatePoly n)
    (hInv : IsInductivePolyInv T S0 I) :
    ∀ x : Fin n → ℚ, Reach T S0 x → memStatePoly I x := by
  intro x hreach
  induction hreach with
  | init h0 => exact hInv.1 _ h0
  | step _ ht ih => exact hInv.2 _ _ ih ht

/-- Soundness direction (`←`): if an inductive polyhedral invariant `I` gives an LRF for
`T ∧ I`, then `T_{S_0}` has an LRF. -/
theorem hasLRF_andStatePoly_implies_restricted {n : Nat} (T : RatLoop n)
    (S0 I : RatStatePoly n) (hInv : IsInductivePolyInv T S0 I)
    (hLRF : HasLRF (AndStatePoly T I)) :
    HasLRF (TransRestricted T S0) := by
  rcases hLRF with ⟨c, c0, hfun⟩
  refine ⟨c, c0, fun x x' ⟨hreach, hloop⟩ => ?_⟩
  exact hfun x x' ⟨inductiveInv_contains_reach T S0 I hInv x hreach, hloop⟩

/--
**Open Problem 4 (Ben-Amram, Genaim, Ouaknine, and Worrell, `arXiv:2509.06752v3`, Section 4.1.1):**
Are polyhedral invariants sufficient to characterize when `T_{S_0}` admits an LRF, i.e.,
does `T_{S_0}` have an LRF iff there exists a polyhedral invariant `I` such that
`T(x, x') ∧ I(x)` has an LRF?
-/
def PolyhedralInvariantsSufficientForLRF : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (T : RatLoop n) (S0 : RatStatePoly n),
    HasLRF (TransRestricted T S0) ↔
      ∃ I : RatStatePoly n, IsInductivePolyInv T S0 I ∧ HasLRF (AndStatePoly T I)

private def witnessS0 : RatStatePoly 1 :=
  [ ⟨fun _ => 1, 0⟩ ]

private def witnessT : RatLoop 1 :=
  [ ⟨fun _ => 1, fun _ => 0, -1⟩
  , ⟨fun _ => 0, fun _ => 1, 0⟩
  , ⟨fun _ => 1, fun _ => -1, -1⟩ ]

/-- Sanity witness for SE1010: the 1D SLC loop `T = {x ≥ 1, x' ≥ 0, x - x' ≥ 1}` with
initial polyhedron `S_0 = {x ≥ 0}` admits the inductive polyhedral invariant `I = {x ≥ 0}`
and LRF `ρ(x) = x` on both `T ∧ I` and `T_{S_0}`. -/
theorem se1010_sanity_witness :
    IsInductivePolyInv witnessT witnessS0 witnessS0 ∧
    HasLRF (AndStatePoly witnessT witnessS0) ∧
    HasLRF (TransRestricted witnessT witnessS0) := by
  have hInv : IsInductivePolyInv witnessT witnessS0 witnessS0 := by
    constructor
    · intro x hx
      exact hx
    · intro x x' _ ht c hc
      simp only [witnessS0, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have h2 := ht ⟨fun _ => 0, fun _ => 1, 0⟩ (by simp [witnessT])
      simp only [RatTransConstraint.holds, dotVec_one] at h2
      simp only [RatStateConstraint.holds, dotVec_one]
      linarith
  have hLRF_I : HasLRF (AndStatePoly witnessT witnessS0) := by
    refine ⟨fun _ => 1, 0, fun x x' ⟨_, ht⟩ => ?_⟩
    have h1 := ht ⟨fun _ => 1, fun _ => 0, -1⟩ (by simp [witnessT])
    have h3 := ht ⟨fun _ => 1, fun _ => -1, -1⟩ (by simp [witnessT])
    simp only [RatTransConstraint.holds, dotVec_one] at h1 h3
    simp only [dotVec_one]
    constructor <;> linarith
  exact ⟨hInv, hLRF_I, hasLRF_andStatePoly_implies_restricted witnessT witnessS0 witnessS0 hInv hLRF_I⟩

end DriveCurated.Batch239.SE1010
