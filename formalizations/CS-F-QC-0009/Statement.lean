import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# CS-F-QC-0009: Can degenerate quantum codes beat the quantum Hamming bound?

The quantum Hamming bound states that every nondegenerate `[[n, k]]_q` quantum
error-correcting code on `n` qudits of local dimension `q ≥ 2` encoding `q^k` dimensions
(`k ≥ 1`) and correcting `t ≥ 1` arbitrary qudit errors satisfies
`q^k * ∑_{j=0}^t C(n, j) * (q^2 - 1)^j ≤ q^n`.
Using the exact Knill–Laflamme error-correction characterization on `H = (ℂ^q)^{⊗ n}`,
this problem asks whether there exists a (necessarily degenerate) quantum code with
`q ≥ 2`, `n ≥ 1`, `k ≥ 1`, `t ≥ 1` whose parameters violate the quantum Hamming bound.

References:
- E. Knill and R. Laflamme, "Theory of quantum error-correcting codes",
  Phys. Rev. A 55(2):900–911, 1997.
- P. Sarvepalli and A. Klappenecker, "Degenerate quantum codes and the quantum Hamming
  bound", Phys. Rev. A 81(3):032318, 2010 (arXiv:0812.2674).
- A. Nemec and T. Tansuwannont, "Hamming-like bound for degenerate stabilizer codes",
  arXiv:2306.00048 (2023).
-/

namespace Boundless.Curated.CS_F_QC_0009

/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_x conj(ψ x) * φ x` on `(ℂ^q)^{⊗ n}`. -/
def innerProd {n q : Nat} (ψ φ : (Fin n → Fin q) → ℂ) : ℂ :=
  ∑ x : Fin n → Fin q, star (ψ x) * φ x

/-- `code : Fin K → ((Fin n → Fin q) → ℂ)` is an orthonormal basis of a `K`-dimensional
quantum code subspace in `(ℂ^q)^{⊗ n}`. -/
def IsOrthonormalCode {n q K : Nat} (code : Fin K → ((Fin n → Fin q) → ℂ)) : Prop :=
  ∀ a b : Fin K, innerProd (code a) (code b) = if a = b then 1 else 0

/-- Lift a local linear operator `M` acting on the qudits in `S : Finset (Fin n)` to the
full `n`-qudit Hilbert space `(ℂ^q)^{⊗ n}` by tensoring with the identity outside `S`. -/
noncomputable def liftOp {n q : Nat} (S : Finset (Fin n))
    (M : Matrix (S → Fin q) (S → Fin q) ℂ) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
  fun x y =>
    if ∀ i : Fin n, i ∉ S → x i = y i then
      M (fun i => x i.1) (fun i => y i.1)
    else 0

/-- Exact Knill–Laflamme condition for correcting `t` arbitrary qudit errors: for every
subset `S` of at most `2 * t` qudits and every local operator `M` supported on `S`, the
compression `P (liftOp S M) P` to the code subspace is a scalar multiple of `P`. -/
def CorrectsTErrors {n q K : Nat} (code : Fin K → ((Fin n → Fin q) → ℂ)) (t : Nat) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 2 * t →
    ∀ M : Matrix (S → Fin q) (S → Fin q) ℂ,
      ∃ c : ℂ, ∀ a b : Fin K,
        innerProd (code a) ((liftOp S M).mulVec (code b)) = if a = b then c else 0

/-- **CS-F-QC-0009 (Quantum Hamming bound for degenerate codes)**: Does there exist a
quantum error-correcting code on `n ≥ 1` qudits of local dimension `q ≥ 2`, encoding `q^k`
dimensions (`k ≥ 1`) and correcting `t ≥ 1` arbitrary errors (via the exact Knill–Laflamme
conditions), that strictly violates the quantum Hamming bound
`q^k * ∑_{j=0}^t C(n, j) * (q^2 - 1)^j ≤ q^n`? -/
def OpenProblem : Prop :=
  ∃ (n k t q : Nat),
    2 ≤ q ∧ 1 ≤ n ∧ 1 ≤ k ∧ 1 ≤ t ∧
    (∃ code : Fin (q ^ k) → ((Fin n → Fin q) → ℂ),
      IsOrthonormalCode code ∧ CorrectsTErrors code t) ∧
    q ^ n < q ^ k * ∑ j ∈ Finset.range (t + 1), Nat.choose n j * (q ^ 2 - 1) ^ j

end Boundless.Curated.CS_F_QC_0009
