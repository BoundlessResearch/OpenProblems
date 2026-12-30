import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SE1005 — Completeness of the Ben-Amram et al. (2019) Algorithm for Monotone Polyhedral Recurrent Sets

Source: Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2025),
"Termination Analysis of Linear-Constraint Programs"
(arXiv:2509.06752v3), Section 6.2, Open Problem 13.

Verbatim quote:
  "OPEN PROBLEM 13. Does the algorithm of Ben-Amram et al. (2019) always find a
  monotone polyhedral recurrent set of transitions for a rational loop Q, if one
  exists?"
-/

namespace DriveCurated.Batch238.SE1005

/-- Standard inner product on `ℚ^n`. -/
def dotVec : (n : Nat) → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, a, b => a 0 * b 0 + dotVec _ (fun i => a i.succ) (fun i => b i.succ)

/-- A rational affine inequality `⟨a, x⟩ + ⟨a', x'⟩ + c ≥ 0` over transition pairs `(x, x')`. -/
structure RatTransConstraint (n : Nat) where
  coeffX : Fin n → ℚ
  coeffX' : Fin n → ℚ
  const : ℚ

/-- Evaluation of a rational transition constraint at `(x, x')`. -/
def RatTransConstraint.holds {n : Nat} (c : RatTransConstraint n)
    (x x' : Fin n → ℚ) : Prop :=
  0 ≤ dotVec n c.coeffX x + dotVec n c.coeffX' x' + c.const

/-- A rational polyhedron in `ℚ^(2n)` represented by finitely many half-space constraints. -/
abbrev RatPoly2 (n : Nat) := List (RatTransConstraint n)

/-- A rational single-path linear constraint (SLC) loop `Q ⊆ ℚ^(2n)`. -/
abbrev RatLoop (n : Nat) := RatPoly2 n

/-- Membership of transition `(x, x')` in rational polyhedron `P`. -/
def memPoly {n : Nat} (P : RatPoly2 n) (x x' : Fin n → ℚ) : Prop :=
  ∀ c ∈ P, c.holds x x'

/-- `G ⊆ ℚ^(2n)` is a monotone polyhedral recurrent set of transitions for loop `Q` iff:
1. `G` is nonempty;
2. `G ⊆ Q`;
3. `proj_{x'}(G) ⊆ proj_x(G)` (every post-state of `G` has an outgoing transition in `G`);
4. Every valid affine half-space `(a, b) ∈ (proj_x(G))^\#` is non-decreasing along `G`. -/
def IsMonotonePolyRecurrent {n : Nat} (Q : RatLoop n) (G : RatPoly2 n) : Prop :=
  (∃ x x', memPoly G x x') ∧
  (∀ x x', memPoly G x x' → memPoly Q x x') ∧
  (∀ x x', memPoly G x x' → ∃ x'', memPoly G x' x'') ∧
  (∀ (a : Fin n → ℚ) (b : ℚ),
    (∀ y y', memPoly G y y' → 0 ≤ dotVec n a y + b) →
    ∀ x x', memPoly G x x' → dotVec n a x ≤ dotVec n a x')

/-- One iteration of Ben-Amram et al.'s (2019) operator `F` on transition relation `S`:
restricts `S` by all monotonicity inequalities `⟨a, x⟩ ≤ ⟨a, x'⟩` induced by half-spaces
`(a, b) ∈ (proj_x(S))^\#`. -/
def benAmramStep {n : Nat} (S : (Fin n → ℚ) → (Fin n → ℚ) → Prop)
    (x x' : Fin n → ℚ) : Prop :=
  S x x' ∧
  ∀ (a : Fin n → ℚ) (b : ℚ),
    (∀ y y', S y y' → 0 ≤ dotVec n a y + b) →
    dotVec n a x ≤ dotVec n a x'

/-- Repeated iteration of Ben-Amram et al.'s operator starting from `S_0 = Q`. -/
def benAmramIter {n : Nat} (Q : RatLoop n) :
    Nat → (Fin n → ℚ) → (Fin n → ℚ) → Prop
  | 0 => memPoly Q
  | k + 1 => benAmramStep (benAmramIter Q k)

/-- The algorithm of Ben-Amram et al. (2019) finds a monotone polyhedral recurrent set
of transitions for `Q` iff iterating `F` from `Q` stabilizes at a nonempty fixed point. -/
def BenAmramFindsRecurrentSet {n : Nat} (Q : RatLoop n) : Prop :=
  ∃ k : Nat,
    (∃ x x', benAmramIter Q k x x') ∧
    (∀ x x', benAmramStep (benAmramIter Q k) x x' ↔ benAmramIter Q k x x')

/--
**Open Problem 13 (Ben-Amram, Doménech, Genaim 2025):**
Does the algorithm of Ben-Amram et al. (2019) always find a monotone polyhedral
recurrent set of transitions for any rational SLC loop `Q`, whenever one exists?
-/
def BenAmramAlgorithmCompleteness : Prop :=
  ∀ (n : Nat) (Q : RatLoop n),
    (∃ G : RatPoly2 n, IsMonotonePolyRecurrent Q G) →
    BenAmramFindsRecurrentSet Q

private def witnessLoop : RatLoop 1 :=
  [ ⟨fun _ => 1, fun _ => 0, 0⟩
  , ⟨fun _ => -1, fun _ => 1, 0⟩ ]

private theorem witness_mem_iff (x x' : Fin 1 → ℚ) :
    memPoly witnessLoop x x' ↔ (0 ≤ x 0 ∧ x 0 ≤ x' 0) := by
  constructor
  · intro h
    have h1 := h ⟨fun _ => 1, fun _ => 0, 0⟩ (by simp [witnessLoop])
    have h2 := h ⟨fun _ => -1, fun _ => 1, 0⟩ (by simp [witnessLoop])
    simp only [RatTransConstraint.holds, dotVec] at h1 h2
    constructor <;> linarith
  · rintro ⟨hx, hxx'⟩ c hc
    simp only [witnessLoop, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [RatTransConstraint.holds, dotVec]
      linarith
    · simp only [RatTransConstraint.holds, dotVec]
      linarith

private theorem witness_mono (a : Fin 1 → ℚ) (b : ℚ)
    (hpol : ∀ y y', memPoly witnessLoop y y' → 0 ≤ dotVec 1 a y + b) :
    ∀ x x', memPoly witnessLoop x x' → dotVec 1 a x ≤ dotVec 1 a x' := by
  have h00 : memPoly witnessLoop (fun _ => 0) (fun _ => 0) :=
    (witness_mem_iff _ _).mpr ⟨le_refl 0, le_refl 0⟩
  have hb0 : 0 ≤ b := by
    have h := hpol (fun _ => 0) (fun _ => 0) h00
    simp only [dotVec, mul_zero, add_zero, zero_add] at h
    exact h
  have ha0 : 0 ≤ a 0 := by
    by_cases ha : 0 ≤ a 0
    · exact ha
    · exfalso
      have hneg : 0 < -a 0 := by linarith
      have hinv : 0 < 1 / (-a 0) := one_div_pos.mpr hneg
      have hb1 : 0 ≤ b + 1 := by linarith
      let t : ℚ := (b + 1) * (1 / (-a 0))
      have ht0 : 0 ≤ t := mul_nonneg hb1 (le_of_lt hinv)
      have hmemt : memPoly witnessLoop (fun _ => t) (fun _ => t) :=
        (witness_mem_iff _ _).mpr ⟨ht0, le_refl t⟩
      have hval := hpol (fun _ => t) (fun _ => t) hmemt
      have hne : -a 0 ≠ 0 := ne_of_gt hneg
      have hcalc : dotVec 1 a (fun _ => t) + b = -1 := by
        simp only [dotVec, add_zero]
        dsimp [t]
        rw [one_div]
        calc
          a 0 * ((b + 1) * (-a 0)⁻¹) + b =
              -(b + 1) * ((-a 0) * (-a 0)⁻¹) + b := by ring
          _ = -(b + 1) * 1 + b := by rw [mul_inv_cancel₀ hne]
          _ = -1 := by ring
      linarith
  intro x x' hmem
  have hx := (witness_mem_iff x x').mp hmem
  simp only [dotVec, add_zero]
  exact mul_le_mul_of_nonneg_left hx.2 ha0

/-- Sanity check: `witnessLoop` (`x ≥ 0 ∧ x' ≥ x`) is its own monotone polyhedral
recurrent set of transitions and stabilizes immediately at `k = 0`. -/
theorem se1005_sanity_witness :
    ∃ Q : RatLoop 1, IsMonotonePolyRecurrent Q Q ∧ BenAmramFindsRecurrentSet Q := by
  refine ⟨witnessLoop, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, witness_mono⟩
    · exact ⟨fun _ => 0, fun _ => 0, (witness_mem_iff _ _).mpr ⟨le_refl 0, le_refl 0⟩⟩
    · exact fun _ _ h => h
    · intro x x' hmem
      have hx := (witness_mem_iff x x').mp hmem
      exact ⟨x', (witness_mem_iff x' x').mpr ⟨by linarith, le_refl _⟩⟩
  · refine ⟨0, ?_, ?_⟩
    · exact ⟨fun _ => 0, fun _ => 0, (witness_mem_iff _ _).mpr ⟨le_refl 0, le_refl 0⟩⟩
    · intro x x'
      constructor
      · intro h
        exact h.1
      · intro h
        exact ⟨h, fun a b hpol => witness_mono a b hpol x x' h⟩

end DriveCurated.Batch238.SE1005
