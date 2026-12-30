import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Real.Sqrt

/-!
# AS1580: Parity-Collision Characterization of Uniform Average Mixing for Quantum Walks on Paths

## Primary Source
Shourya Viren,
"Uniform average mixing on paths: the first unresolved cases and a computer-assisted classification,"
arXiv:2612.12347v1 (Dec 8, 2026), Section 1.3, Conjecture 1.5 (building on Baptista, Coutinho,
and Marques [1] and Kang [10]).

## Mathematical Context & Open Gap
For an integer $q \ge 3$, consider the continuous-time quantum walk $U(t) = e^{itA}$ on the path
graph $P_{q-1}$ on $N = q - 1$ vertices, whose adjacency eigenvalues and orthonormal eigenvectors are
$$\theta_r = 2\cos\!\left(\frac{r\pi}{q}\right), \qquad
  v_r(k) = \sqrt{\frac{2}{q}}\sin\!\left(\frac{rk\pi}{q}\right), \qquad 1 \le r, k \le q - 1.$$
The mixing matrix $M(t)_{kl} = |U(t)_{kl}|^2$ gives the transition probability from vertex $k$ to
vertex $l$ at time $t$. The path $P_{q-1}$ has *uniform average mixing* (UAM) if there exists a
Borel probability measure $\mu$ on $\mathbb{R}$ such that
$$\widehat{M}[\mu]_{kl} = \int_{\mathbb{R}} M(t)_{kl}\,d\mu(t) = \frac{1}{q-1}
  \qquad \forall\, 1 \le k, l \le q - 1.$$
A *parity collision* occurs at modulus $q$ if two distinct ordered pairs $(r_1, s_1)$ and
$(r_2, s_2)$ with $1 \le r_i < s_i \le q - 1$ share the same Bohr frequency
$\theta_{r_1} - \theta_{s_1} = \theta_{r_2} - \theta_{s_2}$ while $s_1 - r_1$ and $s_2 - r_2$
have opposite parities. Kang [10] proved that a parity collision obstructs UAM, and that UAM holds
whenever $q$ is a prime, twice a prime, or a power of two. Viren (Dec 2026) resolved all undecided
moduli up to $q = 64$ (classifying $P_n$ for $2 \le n \le 63$) via finite certificates, leaving
Conjecture 1.5—that parity collisions are the sole obstruction for all $q \ge 3$—open.

## Constructive Formalization & Audit
- Spectral data `pathEigenvalue`, `pathEigenvector`, `pathSpectralProj`, quantum walk amplitudes
  `pathWalkAmp`, and mixing probabilities `pathMixingProb` are defined constructively from exact
  trigonometric and exponential formulas (zero-indexed on `Fin (q - 1)`).
- Uniform average mixing `HasUniformAverageMixing` is formalized directly over Borel probability
  measures `mu : MeasureTheory.Measure ℝ` (`MeasureTheory.IsProbabilityMeasure mu`) using Bochner
  integration.
- `HasParityCollision` matches Definition 3.1 of Viren (2026) verbatim.
- Degenerate cases (`q < 3`) are excluded by `3 ≤ q`.
- Five proved sanity theorems verify non-negativity, time-reversal symmetry `M(-t) = M(t)`, strict
  monotonicity of path eigenvalues (positive Bohr frequencies), absence of parity collisions at
  `q = 3`, and Example 3.2 of Viren (2026): an explicit parity collision at `q = 12` via pairs
  `(1, 3)` and `(5, 6)`.
-/

namespace AI4S.AS1580

/-- The $r$-th eigenvalue $\theta_{r+1} = 2\cos((r+1)\pi/q)$ of the path graph $P_{q-1}$
(0-indexed by `r : Fin (q - 1)`). -/
noncomputable def pathEigenvalue (q : ℕ) (r : Fin (q - 1)) : ℝ :=
  2 * Real.cos (((r.val + 1 : ℕ) : ℝ) * Real.pi / (q : ℝ))

/-- The $k$-th entry of the $r$-th orthonormal eigenvector $v_{r+1}(k+1)$ of $P_{q-1}$. -/
noncomputable def pathEigenvector (q : ℕ) (r k : Fin (q - 1)) : ℝ :=
  Real.sqrt (2 / (q : ℝ)) *
    Real.sin (((r.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) * Real.pi / (q : ℝ))

/-- Entry $(k, l)$ of the rank-1 spectral projector $E_{r+1} = v_{r+1} v_{r+1}^\mathsf{T}$. -/
noncomputable def pathSpectralProj (q : ℕ) (r k l : Fin (q - 1)) : ℝ :=
  pathEigenvector q r k * pathEigenvector q r l

/-- Transition amplitude $U(t)_{kl} = \sum_{r} e^{it\theta_r} E_r(k, l)$ of the continuous-time
quantum walk $U(t) = e^{itA}$ on $P_{q-1}$. -/
noncomputable def pathWalkAmp (q : ℕ) (t : ℝ) (k l : Fin (q - 1)) : ℂ :=
  ∑ r : Fin (q - 1),
    Complex.exp (Complex.I * (t : ℂ) * (pathEigenvalue q r : ℂ)) * (pathSpectralProj q r k l : ℂ)

/-- Entry $(k, l)$ of the mixing matrix $M(t) = U(t) \circ \overline{U(t)}$ on $P_{q-1}$. -/
noncomputable def pathMixingProb (q : ℕ) (t : ℝ) (k l : Fin (q - 1)) : ℝ :=
  Complex.normSq (pathWalkAmp q t k l)

/-- $P_{q-1}$ has uniform average mixing (UAM) iff there exists a Borel probability measure $\mu$
on $\mathbb{R}$ whose averaged mixing matrix equals $\frac{1}{q-1} J$. -/
def HasUniformAverageMixing (q : ℕ) : Prop :=
  ∃ (mu : MeasureTheory.Measure ℝ),
    MeasureTheory.IsProbabilityMeasure mu ∧
    ∀ (k l : Fin (q - 1)), ∫ t, pathMixingProb q t k l ∂mu = 1 / ((q - 1 : ℕ) : ℝ)

/-- Definition 3.1 (Viren 2026): modulus $q$ has a parity collision iff two ordered pairs
$(r_1, s_1)$ and $(r_2, s_2)$ with $r_i < s_i$ share the same Bohr frequency
$\theta_{r_1} - \theta_{s_1} = \theta_{r_2} - \theta_{s_2}$ while $s_1 - r_1$ and $s_2 - r_2$
have opposite parities. -/
def HasParityCollision (q : ℕ) : Prop :=
  ∃ (r1 s1 r2 s2 : Fin (q - 1)),
    r1 < s1 ∧ r2 < s2 ∧
    pathEigenvalue q r1 - pathEigenvalue q s1 = pathEigenvalue q r2 - pathEigenvalue q s2 ∧
    (s1.val - r1.val) % 2 ≠ (s2.val - r2.val) % 2

/-- **Conjecture 1.5 (Viren 2026)**: For every integer $q \ge 3$, the path graph $P_{q-1}$ has
uniform average mixing if and only if no parity collision occurs among its Bohr frequencies. -/
def AS1580_uam_parity_collision_conjecture : Prop :=
  ∀ (q : ℕ), 3 ≤ q → (HasUniformAverageMixing q ↔ ¬ HasParityCollision q)

/-- Sanity check 1: Every mixing probability $M(t)_{kl}$ is non-negative. -/
theorem pathMixingProb_nonneg (q : ℕ) (t : ℝ) (k l : Fin (q - 1)) :
    0 ≤ pathMixingProb q t k l :=
  Complex.normSq_nonneg _

/-- Sanity check 2: Time-reversal symmetry $M(-t)_{kl} = M(t)_{kl}$. -/
theorem pathMixingProb_even (q : ℕ) (t : ℝ) (k l : Fin (q - 1)) :
    pathMixingProb q (-t) k l = pathMixingProb q t k l := by
  unfold pathMixingProb
  rw [← Complex.normSq_conj (pathWalkAmp q t k l)]
  have hwalk : pathWalkAmp q (-t) k l = (starRingEnd ℂ) (pathWalkAmp q t k l) := by
    unfold pathWalkAmp
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf
  rw [hwalk]

/-- Sanity check 3: Path eigenvalues are strictly decreasing, so every Bohr frequency
$\Delta_{rs} = \theta_r - \theta_s$ for $r < s$ is strictly positive. -/
theorem pathEigenvalue_strictAnti {q : ℕ} (hq : 3 ≤ q) {r1 r2 : Fin (q - 1)} (h : r1 < r2) :
    pathEigenvalue q r2 < pathEigenvalue q r1 := by
  unfold pathEigenvalue
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_mem : (((r1.val + 1 : ℕ) : ℝ) * Real.pi / (q : ℝ)) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hq_pos]
      have : ((r1.val + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show r1.val + 1 ≤ q by omega)
      nlinarith [Real.pi_pos]
  have hr2_mem : (((r2.val + 1 : ℕ) : ℝ) * Real.pi / (q : ℝ)) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hq_pos]
      have : ((r2.val + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show r2.val + 1 ≤ q by omega)
      nlinarith [Real.pi_pos]
  have hlt : (((r1.val + 1 : ℕ) : ℝ) * Real.pi / (q : ℝ)) <
      (((r2.val + 1 : ℕ) : ℝ) * Real.pi / (q : ℝ)) := by
    apply div_lt_div_of_pos_right _ hq_pos
    have : ((r1.val + 1 : ℕ) : ℝ) < ((r2.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show r1.val + 1 < r2.val + 1 by exact Nat.add_lt_add_right h 1)
    exact mul_lt_mul_of_pos_right this Real.pi_pos
  have hcos := Real.strictAntiOn_cos hr1_mem hr2_mem hlt
  linarith

/-- Sanity check 4: Modulus $q = 3$ ($P_2$) has no parity collision. -/
theorem not_hasParityCollision_3 : ¬ HasParityCollision 3 := by
  rintro ⟨r1, s1, r2, s2, h1, h2, _, hpar⟩
  have : r1.val = 0 ∧ s1.val = 1 := by omega
  have : r2.val = 0 ∧ s2.val = 1 := by omega
  omega

/-- Sanity check 5 (Example 3.2 of Viren 2026): Modulus $q = 12$ ($P_{11}$) exhibits an explicit
parity collision between 1-indexed pairs $(1, 3)$ and $(5, 6)$, confirming `HasParityCollision`
is non-vacuous and matches the primary source's smallest collision example. -/
theorem hasParityCollision_12 : HasParityCollision 12 := by
  refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩,
    by decide, by decide, ?_, by decide⟩
  unfold pathEigenvalue
  simp only [Nat.cast_ofNat]
  have h6 : ((5 + 1 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 2 := by push_cast; ring
  have h3 : ((2 + 1 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 4 := by push_cast; ring
  have h1 : ((0 + 1 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 12 := by push_cast; ring
  have h5 : ((4 + 1 : ℕ) : ℝ) * Real.pi / 12 = 5 * Real.pi / 12 := by push_cast; ring
  rw [h1, h3, h5, h6, Real.cos_pi_div_two]
  have hsub := Real.cos_sub_cos (Real.pi / 12) (5 * Real.pi / 12)
  have ha : (Real.pi / 12 + 5 * Real.pi / 12) / 2 = Real.pi / 4 := by ring
  have hb : (Real.pi / 12 - 5 * Real.pi / 12) / 2 = -(Real.pi / 6) := by ring
  rw [ha, hb, Real.sin_neg, Real.sin_pi_div_six, Real.sin_pi_div_four] at hsub
  rw [Real.cos_pi_div_four]
  linarith

end AI4S.AS1580
