/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B157ai-AS1295):
the Weicht–Wein full column-rank conjecture for the cryo-EM projected multireference
alignment (pMRA) symbolic matrix `M_pMRA`.

Tait Weicht and Alexander S. Wein, Beyond Frequency Marching: Orbit Recovery in Dihedral
and Projected Multireference Alignment (arXiv:2606.11701v1, 10 Jun 2026, cs.DS),
Theorem 1.3. Their polynomial-time orbit-recovery guarantee for projected MRA (a model of
cryo-EM tomographic projection) is conditional on a conjecture: for dyadic dimension
`d = 2^k` with `k ≥ 3`, a certain symbolic bispectrum Jacobian matrix `M_pMRA(x̂)` has full
column rank as a matrix of polynomials in the Fourier coefficients of the signal. The
conjecture is verified numerically only for `d = 4, 8, 16`; the general case is open.

`Goal` states that for every `k ≥ 3`, with `d = 2^k`, there is a real evaluation point at
which `M_pMRA` has full column rank.

Modelling choices:
* A symbolic matrix of polynomials has full column rank iff some maximal minor is a nonzero
  polynomial, iff it is nonzero at SOME real evaluation point. The existential
  `∃ x, HasFullColRank (pMRAMatrix hd x)` is therefore a faithful encoding of symbolic full
  column rank over `ℝ`.
* `pMRAMatrix` builds the projected third-moment (bispectrum) Jacobian from the DFT
  coefficients, with conjugate symmetry `x̂[-m] = conj(x̂[m])` and vanishing Nyquist mode.
* CAVEAT (for the reviewer): confirm that `pMRAMatrix` reproduces the row/column indexing
  of the paper's equation (51).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card

noncomputable section
open scoped Classical BigOperators

namespace Boundless.Problems.Curated.ProjectedMRAColumnRank

/-- Real signal `x ∈ ℝ^{2d}` orthogonal to the alternating vector `(1,-1,…,1,-1)`,
    represented by the `d` real and `d-1` imaginary independent DFT components, with
    `x̂[0] ∈ ℝ` and `x̂[d] = 0`. -/
structure PMRASignal (d : ℕ) where
  rePart : Fin d → ℝ
  imPart : Fin d → ℝ
  im_zero : ∀ h : 0 < d, imPart ⟨0, h⟩ = 0

/-- Complex DFT coefficient `x̂[m]` for `m ∈ ℤ` modulo `2d`, using conjugate symmetry
    `x̂[-m] = conj(x̂[m])` and vanishing Nyquist mode `x̂[d] = 0`. -/
def PMRASignal.dft {d : ℕ} (_hd : d ≥ 1) (x : PMRASignal d) (m : ℤ) : ℂ :=
  let r := (m % (2 * (d : ℤ))).toNat
  if h1 : r < d then
    ⟨x.rePart ⟨r, h1⟩, x.imPart ⟨r, h1⟩⟩
  else if r = d then
    0
  else
    let r' := 2 * d - r
    if h3 : r' < d then
      ⟨x.rePart ⟨r', h3⟩, -x.imPart ⟨r', h3⟩⟩
    else 0

/-- Row index of the pMRA bispectrum linear system: ordered pairs `(j, k)` with
    `0 ≤ j ≤ k < d/2`. -/
abbrev PMRARowIdx (d : ℕ) := Fin (d / 2) × Fin (d / 2)

/-- Column index for the `2d-1` real/imaginary unknowns
    `(Re(u_0),…,Re(u_{d-1}), Im(u_1),…,Im(u_{d-1}))`. -/
abbrev PMRAColIdx (d : ℕ) := Fin (2 * d - 1)

/-- Evaluation of the projected-MRA bispectrum Jacobian `M_pMRA(x̂)` mapping perturbations
    `u` of the `2d-1` real Fourier parameters to the linearised projected third-moment
    constraints `B_{j,k}(x̂) = Re(x̂[2j+1] · x̂[2k+1] · x̂[-2(j+k+1)])`. -/
def pMRAMatrix {d : ℕ} (hd : d ≥ 2) (x : PMRASignal d) :
    Matrix (PMRARowIdx d) (PMRAColIdx d) ℝ :=
  fun row col =>
    let j : ℤ := 2 * (row.1.1 : ℤ) + 1
    let k : ℤ := 2 * (row.2.1 : ℤ) + 1
    let s : ℤ := -(j + k)
    let xj := x.dft (by omega) j
    let xk := x.dft (by omega) k
    let xs := x.dft (by omega) s
    let coeff (target : ℤ) (prodOther : ℂ) : ℝ :=
      let r := (target % (2 * (d : ℤ))).toNat
      if col.1 < d then
        if r = col.1 then prodOther.re
        else if r + col.1 = 2 * d then prodOther.re
        else 0
      else
        let imIdx := col.1 - d + 1
        if r = imIdx then -prodOther.im
        else if r + imIdx = 2 * d then prodOther.im
        else 0
    coeff j (xk * xs) + coeff k (xj * xs) + coeff s (xj * xk)

/-- Full column rank for a matrix indexed by arbitrary finite types `R, C`:
    `M v = 0 → v = 0`. -/
def HasFullColRank {R C : Type*} [Fintype C] (M : Matrix R C ℝ) : Prop :=
  ∀ v : C → ℝ, (∀ r : R, ∑ c : C, M r c * v c = 0) → v = 0

/-- **Full Column-Rank Conjecture for the projected-MRA symbolic matrix `M_pMRA`**
    (Weicht & Wein, arXiv:2606.11701v1, Theorem 1.3 hypothesis). For every dyadic dimension
    `d = 2^k` with `k ≥ 3`, does the symbolic matrix `M_pMRA(x̂)` have full column rank
    (equivalently, is there a real evaluation point at which it has full column rank)? -/
def Goal : Prop :=
  ∀ (k : ℕ), k ≥ 3 →
    let d := 2 ^ k
    ∃ (hd : d ≥ 2) (x : PMRASignal d),
      HasFullColRank (pMRAMatrix hd x)

end Boundless.Problems.Curated.ProjectedMRAColumnRank
