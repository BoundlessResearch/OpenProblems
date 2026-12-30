import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.NatAbs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Fox's Trapezoidal Conjecture for Alternating Links

Formalizes Fox's trapezoidal conjecture (R. H. Fox, 1962), as featured in
Karola Mészáros, Melissa Sherman-Bennett, and Alexander Vidinas,
*A dimer view on Fox's trapezoidal conjecture* (`arXiv:2512.02314v5`, Conjecture 1.1).

The Alexander polynomial $\Delta_L(t)$ of any alternating link $L$ is represented
combinatorially via Kauffman's formal state model on a connected planar (genus-0)
oriented 4-regular link diagram `LinkDiagram` (`C ≥ 1` crossings, `E = 2 * C` edges,
`F = C + 2` faces via Euler's formula `C + F = E + 2`).
In Kauffman's state model, each choice of distinguished edge `dist : Fin L.E` marks
its two adjacent faces; a valid Kauffman state chooses one of the `4` local corners
at every crossing so as to bijectively label the `C = F - 2` unmarked faces.
Each corner carries Conway-symmetrized weight `± t^{±1/2}` or `1` (represented by
integer half-exponent `2 * (power of t)` and integer sign `±1`), yielding the
coefficients `alexCoeffHalf L dist m` of $t^{m/2}$ in $\Delta_L(t)$.

Fox's trapezoidal conjecture asserts that for every connected alternating link
diagram `L`, the coefficients of $\Delta_L(t)$ lie on a contiguous progression
$m_0, m_0 + 2, \dots, m_0 + 2n$ of half-integer multiples (step `1` in $t$),
are strictly nonzero with strictly alternating signs, and have magnitudes
$|a_0| < \cdots < |a_j| = \cdots = |a_k| > \cdots > |a_n|$ forming a trapezoid.
-/

namespace DriveCurated.Batch201.FM599

/-- The crossing incident to dart `(e, b)`: target `dst e` when `b = true` (incoming),
and source `src e` when `b = false` (outgoing). -/
def dartVert {C E : ℕ} (src dst : Fin E → Fin C) (d : Fin E × Bool) : Fin C :=
  if d.2 then dst d.1 else src d.1

/-- Face-boundary walk permutation `α ∘ σ` on darts, where `α(e, b) = (e, !b)`
swaps the two half-edges of edge `e`. Under `faceStep σ`, `face d` labels the corner
immediately counter-clockwise after `d` (between `d` and `σ d`). -/
def faceStep {E : ℕ} (σ : Equiv.Perm (Fin E × Bool)) (d : Fin E × Bool) : Fin E × Bool :=
  ((σ d).1, !(σ d).2)

/-- Undirected edge adjacency on crossings `Fin C`. -/
def edgeAdj {C E : ℕ} (src dst : Fin E → Fin C) (u v : Fin C) : Prop :=
  ∃ e : Fin E, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

/-- A connected planar (genus-0) oriented 4-regular link projection diagram
with `C ≥ 1` crossings, `E = 2 * C` directed edges, `F` faces (`C + F = E + 2`),
counter-clockwise cyclic crossing rotation `σ`, face assignment `face`, base
incoming dart `crossBase c` ordering the four darts around crossing `c` as
`(in, in, out, out)`, and over/under strand selector `overFirst c`. -/
structure LinkDiagram where
  C : ℕ
  E : ℕ
  F : ℕ
  hC : 1 ≤ C
  hE : E = 2 * C
  src : Fin E → Fin C
  dst : Fin E → Fin C
  σ : Equiv.Perm (Fin E × Bool)
  face : Fin E × Bool → Fin F
  crossBase : Fin C → Fin E × Bool
  overFirst : Fin C → Bool
  σ_preserves_vert : ∀ d : Fin E × Bool, dartVert src dst (σ d) = dartVert src dst d
  σ_orbit_vert : ∀ d₁ d₂ : Fin E × Bool,
    dartVert src dst d₁ = dartVert src dst d₂ → ∃ n : ℕ, ((⇑σ)^[n]) d₁ = d₂
  base_vert : ∀ c : Fin C, dartVert src dst (crossBase c) = c
  base_order_four : ∀ c : Fin C, ((⇑σ)^[4]) (crossBase c) = crossBase c
  base_in_zero : ∀ c : Fin C, (crossBase c).2 = true
  base_in_one : ∀ c : Fin C, (σ (crossBase c)).2 = true
  base_out_two : ∀ c : Fin C, ((⇑σ)^[2] (crossBase c)).2 = false
  base_out_three : ∀ c : Fin C, ((⇑σ)^[3] (crossBase c)).2 = false
  face_surj : Function.Surjective face
  face_step_invariant : ∀ d : Fin E × Bool, face (faceStep σ d) = face d
  face_orbit : ∀ d₁ d₂ : Fin E × Bool,
    face d₁ = face d₂ → ∃ n : ℕ, ((faceStep σ)^[n]) d₁ = d₂
  connected : ∀ u v : Fin C, Relation.ReflTransGen (edgeAdj src dst) u v
  euler : C + F = E + 2

/-- Returns `true` iff dart `d` belongs to the over-crossing strand at its crossing.
At crossing `c`, the first strand links `crossBase c` (in) to `(⇑σ)^[2] (crossBase c)`
(out), and the second links `σ (crossBase c)` (in) to `(⇑σ)^[3] (crossBase c)` (out). -/
def dartIsOver (L : LinkDiagram) (d : Fin L.E × Bool) : Bool :=
  let c := dartVert L.src L.dst d
  if d = L.crossBase c ∨ d = (⇑L.σ)^[2] (L.crossBase c) then
    L.overFirst c
  else
    !(L.overFirst c)

/-- A link diagram is *alternating* if every edge runs between an overcrossing half-edge
and an undercrossing half-edge. -/
def IsAlternating (L : LinkDiagram) : Prop :=
  ∀ e : Fin L.E, dartIsOver L (e, false) ≠ dartIsOver L (e, true)

/-- Face in corner `k : Fin 4` (between `(⇑σ)^[k] (crossBase c)` and
`(⇑σ)^[k + 1] (crossBase c)`) around crossing `c`. -/
def cornerFace (L : LinkDiagram) (c : Fin L.C) (k : Fin 4) : Fin L.F :=
  L.face ((⇑L.σ)^[k.val] (L.crossBase c))

/-- Doubled exponent `2 * (power of t)` attached to corner `k : Fin 4` in Kauffman's
Conway-symmetrized Alexander state sum. -/
def cornerExp2 (overFirst : Bool) (k : Fin 4) : ℤ :=
  if k = 0 then (if overFirst then 1 else -1)
  else if k = 2 then (if overFirst then -1 else 1)
  else 0

/-- Sign contribution (`±1`) attached to corner `k : Fin 4` in Kauffman's state sum. -/
def cornerSign (k : Fin 4) : ℤ :=
  if k = 2 then -1 else 1

/-- Total doubled exponent of `t` for a corner assignment `S : Fin L.C → Fin 4`. -/
def stateExp2 (L : LinkDiagram) (S : Fin L.C → Fin 4) : ℤ :=
  ∑ c : Fin L.C, cornerExp2 (L.overFirst c) (S c)

/-- Total sign `∏ c, cornerSign (S c) ∈ {-1, 1}` of a corner assignment `S`. -/
def stateSign (L : LinkDiagram) (S : Fin L.C → Fin 4) : ℤ :=
  ∏ c : Fin L.C, cornerSign (S c)

/-- `S : Fin L.C → Fin 4` is a valid Kauffman state with respect to the distinguished
edge `dist : Fin L.E` if every crossing chooses an unmarked face (distinct from the
two faces adjacent to `dist`) and no two crossings choose the same face. -/
def IsKauffmanState (L : LinkDiagram) (dist : Fin L.E) (S : Fin L.C → Fin 4) : Prop :=
  (∀ c : Fin L.C, cornerFace L c (S c) ≠ L.face (dist, false)) ∧
  (∀ c : Fin L.C, cornerFace L c (S c) ≠ L.face (dist, true)) ∧
  Function.Injective (fun c => cornerFace L c (S c))

/-- Coefficient of `t^(m / 2)` in the Kauffman state-sum Alexander polynomial `Δ_L(t)`
computed relative to distinguished edge `dist`. -/
noncomputable def alexCoeffHalf (L : LinkDiagram) (dist : Fin L.E) (m : ℤ) : ℤ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin L.C → Fin 4)).filter
      (fun S => IsKauffmanState L dist S ∧ stateExp2 L S = m),
    stateSign L S

/-- A finite integer sequence `c 0, c 1, ..., c n` is *trapezoidal* (in Fox's sense)
if all terms are nonzero with strictly alternating signs (`c i * c (i + 1) < 0`),
and the absolute values `(c i).natAbs` strictly increase on `[0, j]`, remain constant
on `[j, k]`, and strictly decrease on `[k, n]`. -/
def IsTrapezoidalCoeffs (n : ℕ) (c : ℕ → ℤ) : Prop :=
  (∀ i : ℕ, i ≤ n → c i ≠ 0) ∧
  (∀ i : ℕ, i < n → c i * c (i + 1) < 0) ∧
  ∃ j k : ℕ, j ≤ k ∧ k ≤ n ∧
    (∀ i : ℕ, i < j → (c i).natAbs < (c (i + 1)).natAbs) ∧
    (∀ i : ℕ, j ≤ i → i ≤ k → (c i).natAbs = (c j).natAbs) ∧
    (∀ i : ℕ, k ≤ i → i < n → (c (i + 1)).natAbs < (c i).natAbs)

/-- Fox's trapezoidal conjecture (`arXiv:2512.02314v5`, Section 1, Conjecture 1.1; Fox 1962):
for every connected alternating planar link diagram `L` and every distinguished edge `dist`,
the nonzero coefficients of its Alexander polynomial `Δ_L(t)` occur on a contiguous
progression `m₀, m₀ + 2, ..., m₀ + 2 * n` of half-integer exponents and form a
strictly alternating-sign trapezoidal sequence. -/
def FoxTrapezoidalConjecture : Prop :=
  ∀ (L : LinkDiagram), IsAlternating L → ∀ (dist : Fin L.E),
    ∃ (m₀ : ℤ) (n : ℕ),
      (∀ m : ℤ, alexCoeffHalf L dist m ≠ 0 → ∃ i : ℕ, i ≤ n ∧ m = m₀ + 2 * (i : ℤ)) ∧
      IsTrapezoidalCoeffs n (fun i => alexCoeffHalf L dist (m₀ + 2 * (i : ℤ)))

/-! ### Non-vacuity sanity example: the positive Hopf link (`C = 2`, `E = 4`, `F = 4`) -/

private def hopfSrc (e : Fin 4) : Fin 2 :=
  match e.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 1

private def hopfDst (e : Fin 4) : Fin 2 :=
  match e.val with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | _ => 0

private def hopfSigmaFun (d : Fin 4 × Bool) : Fin 4 × Bool :=
  match d.1.val, d.2 with
  | 1, true  => (3, true)
  | 3, true  => (0, false)
  | 0, false => (2, false)
  | 2, false => (1, true)
  | 2, true  => (0, true)
  | 0, true  => (3, false)
  | 3, false => (1, false)
  | _, _     => (2, true)

private def hopfSigmaInv (d : Fin 4 × Bool) : Fin 4 × Bool :=
  match d.1.val, d.2 with
  | 3, true  => (1, true)
  | 0, false => (3, true)
  | 2, false => (0, false)
  | 1, true  => (2, false)
  | 0, true  => (2, true)
  | 3, false => (0, true)
  | 1, false => (3, false)
  | _, _     => (1, false)

private def hopfSigma : Equiv.Perm (Fin 4 × Bool) where
  toFun := hopfSigmaFun
  invFun := hopfSigmaInv
  left_inv d := by revert d; decide
  right_inv d := by revert d; decide

private def hopfFace (d : Fin 4 × Bool) : Fin 4 :=
  match d.1.val, d.2 with
  | 0, false => 0
  | 2, true  => 0
  | 0, true  => 1
  | 3, true  => 1
  | 1, false => 2
  | 2, false => 2
  | _, _     => 3

private def hopfCrossBase (c : Fin 2) : Fin 4 × Bool :=
  match c.val with
  | 0 => (1, true)
  | _ => (2, true)

/-- Standard 2-crossing alternating diagram of the positive Hopf link. -/
def hopfLink : LinkDiagram where
  C := 2
  E := 4
  F := 4
  hC := by decide
  hE := rfl
  src := hopfSrc
  dst := hopfDst
  σ := hopfSigma
  face := hopfFace
  crossBase := hopfCrossBase
  overFirst := fun _ => true
  σ_preserves_vert := by decide
  σ_orbit_vert := by
    have h : ∀ d₁ d₂ : Fin 4 × Bool,
        dartVert hopfSrc hopfDst d₁ = dartVert hopfSrc hopfDst d₂ →
        ∃ n : Fin 4, ((⇑hopfSigma)^[n.val]) d₁ = d₂ := by decide
    intro d₁ d₂ hd
    obtain ⟨n, hn⟩ := h d₁ d₂ hd
    exact ⟨n.val, hn⟩
  base_vert := by decide
  base_order_four := by decide
  base_in_zero := by decide
  base_in_one := by decide
  base_out_two := by decide
  base_out_three := by decide
  face_surj := by
    have h : ∀ f : Fin 4, ∃ d : Fin 4 × Bool, hopfFace d = f := by decide
    exact h
  face_step_invariant := by decide
  face_orbit := by
    have h : ∀ d₁ d₂ : Fin 4 × Bool,
        hopfFace d₁ = hopfFace d₂ →
        ∃ n : Fin 2, ((faceStep hopfSigma)^[n.val]) d₁ = d₂ := by decide
    intro d₁ d₂ hd
    obtain ⟨n, hn⟩ := h d₁ d₂ hd
    exact ⟨n.val, hn⟩
  connected := by
    intro u v
    have hu : u = 0 ∨ u = 1 := by revert u; decide
    have hv : v = 0 ∨ v = 1 := by revert v; decide
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
  euler := rfl

/-- Sanity check: `hopfLink` is alternating. -/
theorem hopfLink_isAlternating : IsAlternating hopfLink := by
  unfold IsAlternating
  decide

private def hopfState1 (c : Fin 2) : Fin 4 :=
  if c = 0 then 0 else 3

private def hopfState2 (c : Fin 2) : Fin 4 :=
  if c = 0 then 3 else 2

/-- Sanity check: `hopfState1` is a valid Kauffman state contributing `+t^(1/2)` at `dist = 0`. -/
theorem hopfLink_state1_valid :
    IsKauffmanState hopfLink ⟨0, by decide⟩ hopfState1 ∧
    stateExp2 hopfLink hopfState1 = 1 ∧
    stateSign hopfLink hopfState1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsKauffmanState
    refine ⟨?_, ?_, ?_⟩
    · decide
    · decide
    · intro c₁ c₂ h
      revert c₁ c₂ h
      decide
  · dsimp only [stateExp2, hopfLink]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  · dsimp only [stateSign, hopfLink]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
    decide

/-- Sanity check: `hopfState2` is a valid Kauffman state contributing `-t^(-1/2)` at `dist = 0`. -/
theorem hopfLink_state2_valid :
    IsKauffmanState hopfLink ⟨0, by decide⟩ hopfState2 ∧
    stateExp2 hopfLink hopfState2 = -1 ∧
    stateSign hopfLink hopfState2 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsKauffmanState
    refine ⟨?_, ?_, ?_⟩
    · decide
    · decide
    · intro c₁ c₂ h
      revert c₁ c₂ h
      decide
  · dsimp only [stateExp2, hopfLink]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  · dsimp only [stateSign, hopfLink]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
    decide

end DriveCurated.Batch201.FM599
