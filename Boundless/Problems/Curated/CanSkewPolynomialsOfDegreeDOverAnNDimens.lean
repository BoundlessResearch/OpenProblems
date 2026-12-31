/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B154ai-AS1267): the
Caruso–Le Borgne conjecture on the complexity of multiplying low-degree skew polynomials.

Question (Caruso–Le Borgne, ISSAC 2017; stated as Conjecture 1 of Ye, Cao and Qiu, "Complexity of
Low-Degree Skew Polynomial Multiplication over Finite Fields", arXiv:2607.00476): for every
`⟨σ⟩`-Galois algebra `A/K` of dimension `n` and every `d ≥ 1`, is the bilinear/arithmetic complexity
of multiplying two skew polynomials of degree `≤ d` in `A[x; σ]` equal to
`Õ(d n min(d, n)^{ω_K − 2})`? Known for `d ≥ n` (Caruso–Le Borgne), for split algebras `(K^n, shift)`
(Chen–Ye) and for `F_{q^n}/F_q` (arXiv:2607.00476); open for general Galois algebras with `d < n`.

What `Goal` states: for every field `K` and every achievable matrix-multiplication exponent `ω`
over `K`, there are `C > 0` and `k` such that for all `n, d ≥ 1` and every `n`-dimensional
`⟨σ⟩`-Galois algebra `G/K`, the least length of a straight-line program computing the product
(in some `K`-coordinates of `G`) is at most `C d n min(d, n)^{ω−2} (log(dn + 2))^k`.

Caveats and formalisation choices:
* Model of computation: division-free straight-line programs over `K` with constants, inputs and
  outputs in `K`-coordinates; cost = number of operations (constants, `+`, `−`, `×`, scalar `·`).
  Over infinite `K` this equals the usual arithmetic complexity up to constants (Strassen's
  division elimination); over finite `K` the source's `C_K` may allow divisions.
* `ω` achievable means `2 ≤ ω` and `m × m` matrix multiplication costs `O(m^ω)` in the same model.
* A `⟨σ⟩`-Galois algebra is a commutative `K`-algebra of dimension `n` with nondegenerate trace
  form (étale) and a `K`-algebra automorphism `σ` of exact order `n` with fixed algebra `K`.
* The soft-O is a uniform polylog factor `(log(dn + 2))^k`; the coordinate system is minimised over.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open BigOperators

namespace Boundless.Problems.Curated.SkewPolyMulCarusoLeBorgne

/-- Instructions of a division-free straight-line program over `K`. -/
inductive SLPOp (K : Type*) where
  | const (c : K)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | smul (c : K) (i : ℕ)

/-- One instruction, evaluated against the values computed so far. -/
def evalStep {K : Type*} [Field K] (vals : List K) : SLPOp K → K
  | .const c => c
  | .add i j => vals.getD i 0 + vals.getD j 0
  | .sub i j => vals.getD i 0 - vals.getD j 0
  | .mul i j => vals.getD i 0 * vals.getD j 0
  | .smul c i => c * vals.getD i 0

/-- All values computed by a program on input `inp` (inputs first). -/
def evalOps {K : Type*} [Field K] {m : ℕ} (inp : Fin m → K) (ops : List (SLPOp K)) : List K :=
  ops.foldl (fun vals op => vals ++ [evalStep vals op]) (List.ofFn inp)

/-- A straight-line program with `m` inputs and `p` designated outputs. -/
structure SLP (K : Type*) (m p : ℕ) where
  ops : List (SLPOp K)
  outIdx : Fin p → ℕ

/-- Output vector of a program. -/
def SLP.eval {K : Type*} [Field K] {m p : ℕ} (prog : SLP K m p) (inp : Fin m → K) : Fin p → K :=
  fun j => (evalOps inp prog.ops).getD (prog.outIdx j) 0

/-- Flatten a pair of `m × m` matrices into `m*m + m*m` scalars (row-major). -/
def encodeMatPair {K : Type*} {m : ℕ} (M N : Matrix (Fin m) (Fin m) K) :
    Fin (m * m + m * m) → K :=
  fun k => Fin.append (fun r : Fin (m * m) => M (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
    (fun r : Fin (m * m) => N (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) k

/-- Read an `m × m` matrix from `m*m` scalars (row-major). -/
def decodeMat {K : Type*} {m : ℕ} (v : Fin (m * m) → K) : Matrix (Fin m) (Fin m) K :=
  fun i j => v (finProdFinEquiv (i, j))

/-- Least program length computing `m × m` matrix multiplication over `K`. -/
noncomputable def matMulComplexity (K : Type*) [Field K] (m : ℕ) : ℕ :=
  sInf {cost : ℕ | ∃ prog : SLP K (m * m + m * m) (m * m), prog.ops.length = cost ∧
    ∀ M N : Matrix (Fin m) (Fin m) K, decodeMat (prog.eval (encodeMatPair M N)) = M * N}

/-- `ω` is an achievable matrix-multiplication exponent over `K`. -/
def IsMatMulExponent (K : Type*) [Field K] (ω : ℝ) : Prop :=
  2 ≤ ω ∧ ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (matMulComplexity K m : ℝ) ≤ C * (m : ℝ) ^ ω

/-- Trace of multiplication by `a`, computed in coordinates `coord`. -/
def algTrace {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (coord : A ≃ₗ[K] (Fin n → K)) (a : A) : K :=
  ∑ i : Fin n, coord (a * coord.symm (Pi.single i 1)) i

/-- An `n`-dimensional `⟨σ⟩`-Galois algebra over `K`. -/
structure GaloisAlgebra (K : Type) [Field K] (n : ℕ) where
  carrier : Type
  commRing : CommRing carrier
  algebraK : Algebra K carrier
  dim : Nonempty (carrier ≃ₗ[K] (Fin n → K))
  etale : ∀ coord : carrier ≃ₗ[K] (Fin n → K), ∀ a : carrier,
    (∀ b : carrier, algTrace coord (a * b) = 0) → a = 0
  σ : carrier ≃ₐ[K] carrier
  pow_n : Nat.iterate (fun x => σ x) n = id
  order_min : ∀ m : ℕ, 0 < m → m < n → Nat.iterate (fun x => σ x) m ≠ id
  fixed : ∀ a : carrier, σ a = a ↔ ∃ c : K, a = algebraMap K carrier c

instance instCommRingCarrier {K : Type} [Field K] {n : ℕ} (G : GaloisAlgebra K n) : CommRing G.carrier :=
  G.commRing

instance instAlgebraCarrier {K : Type} [Field K] {n : ℕ} (G : GaloisAlgebra K n) : Algebra K G.carrier :=
  G.algebraK

/-- Coefficient `k` of the product in `G[x; σ]` (`x b = σ(b) x`): `∑_{i+j=k} f_i σ^i(g_j)`. -/
def skewMulCoeff {K : Type} [Field K] {n : ℕ} (G : GaloisAlgebra K n) (d : ℕ)
    (f g : Fin (d + 1) → G.carrier) (k : Fin (2 * d + 1)) : G.carrier :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
    if i.val + j.val = k.val then f i * Nat.iterate (fun x => G.σ x) i.val (g j) else 0

/-- Coordinates of two degree-`≤ d` skew polynomials. -/
def encodeSkewPair {K : Type} [Field K] {n : ℕ} (G : GaloisAlgebra K n) (d : ℕ)
    (coord : G.carrier ≃ₗ[K] (Fin n → K)) (f g : Fin (d + 1) → G.carrier) :
    Fin ((d + 1) * n + (d + 1) * n) → K :=
  Fin.append (fun r : Fin ((d + 1) * n) => coord (f (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2)
    (fun r : Fin ((d + 1) * n) => coord (g (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2)

/-- A degree-`≤ 2d` skew polynomial read from its coordinates. -/
def decodeSkewPoly {K : Type} [Field K] {n : ℕ} (G : GaloisAlgebra K n) (d : ℕ)
    (coord : G.carrier ≃ₗ[K] (Fin n → K)) (v : Fin ((2 * d + 1) * n) → K) :
    Fin (2 * d + 1) → G.carrier :=
  fun k => coord.symm (fun j => v (finProdFinEquiv (k, j)))

/-- `C_K(μ_d)`: least program length multiplying degree-`≤ d` skew polynomials over `G`, minimised
over `K`-coordinate systems of `G`. -/
noncomputable def skewMulComplexity {K : Type} [Field K] {n : ℕ} (G : GaloisAlgebra K n) (d : ℕ) : ℕ :=
  sInf {cost : ℕ | ∃ (coord : G.carrier ≃ₗ[K] (Fin n → K))
    (prog : SLP K ((d + 1) * n + (d + 1) * n) ((2 * d + 1) * n)), prog.ops.length = cost ∧
    ∀ f g : Fin (d + 1) → G.carrier,
      decodeSkewPoly G d coord (prog.eval (encodeSkewPair G d coord f g)) = skewMulCoeff G d f g}

/-- The Caruso–Le Borgne conjecture: `C_K(μ_d) = Õ(d n min(d, n)^{ω−2})`. -/
def Goal : Prop :=
  ∀ (K : Type) [Field K] (ω : ℝ), IsMatMulExponent K ω →
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → ∀ G : GaloisAlgebra K n,
      (skewMulComplexity G d : ℝ) ≤
        C * (d : ℝ) * (n : ℝ) * ((min d n : ℕ) : ℝ) ^ (ω - 2) * Real.log (((d * n : ℕ) : ℝ) + 2) ^ k

end Boundless.Problems.Curated.SkewPolyMulCarusoLeBorgne
