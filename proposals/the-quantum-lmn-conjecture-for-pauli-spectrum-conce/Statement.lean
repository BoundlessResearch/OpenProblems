import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# AS1578: The Quantum LMN Conjecture for Pauli-Spectrum Concentration of Constant-Depth $\mathsf{QAC}^0$ Circuits

- **Primary source**: Daniel Grier, Jackson Morris, and Francisca Vasconcelos,
  *How OpenAI Proved $\mathsf{Parity} \notin \mathsf{QAC}^0$ and the State of Quantum Circuit Complexity*,
  arXiv:2612.13040v1 (December 8, 2026), Section 8.1, Open Problem 8.1 (citing Nadimpalli et al.,
  Conjecture 1).
  URL: https://arxiv.org/html/2612.13040v1
- **Open status**: Verified open as of 2026-12-09. Product projection localization establishes
  exponentially small Pauli tails above polynomial degree $k \ge N^t$ (Section 7.2, Eq. (7.9)),
  whereas the polylogarithmic-degree Quantum LMN bound
  $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}] \le \operatorname{poly}(G + 1)\, 2^{-\Omega(k^{1/d})}$
  for polynomial ancillae remains open.

## Formalization Notes
- Every $\mathsf{QAC}^0$ circuit on `N` qubits of depth `d` is constructed explicitly as a sequence
  of `d` layers of pairwise-disjoint single-qubit unitaries and multi-qubit generalized `CZ` gates
  (each `CZ_S` acting on a subset `S` of `≥ 2` qubits, conjugate to a generalized Toffoli gate by
  single-qubit Hadamards). The generalized Toffoli count `G` is computed constructively as
  `toffoliCount C`.
- For `n ≥ 1` input qubits and `a` ancilla qubits (`N = n + a`), qubit `0` is the designated output
  qubit, qubits `0 .. n-1` are the input qubits, and qubits `n .. n+a-1` are prepared in $|0^a\rangle$.
- The unnormalized Choi representation $\Phi_{\mathcal{E}}$ on $n + 1$ qubits (reference register $R$
  of $n$ qubits plus output qubit $O$), its Pauli coefficients
  $\widehat{\Phi_{\mathcal{E}}}(P \otimes Q) = 2^{-(n+1)} \operatorname{Tr}[(P \otimes Q)\Phi_{\mathcal{E}}]$,
  and its high-degree Pauli mass $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}] = \sum_{|P \otimes Q| > k} |\widehat{\Phi_{\mathcal{E}}}(P \otimes Q)|^2$
  are defined constructively matching Equations (7.10)–(7.11) of Grier–Morris–Vasconcelos (2026).
-/

namespace AS1578

open scoped BigOperators Matrix

/-- Extract bit `q` of a computational-basis index `x : Fin (2 ^ N)` as a `Bool`. -/
def bitAt {N : ℕ} (x : Fin (2 ^ N)) (q : Fin N) : Bool :=
  ((x.val >>> q.val) % 2) == 1

/-- Extract bit `q` of `x : Fin (2 ^ N)` as `Fin 2`. -/
def bitFin {N : ℕ} (x : Fin (2 ^ N)) (q : Fin N) : Fin 2 :=
  ⟨(x.val >>> q.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- Embed a single-qubit matrix `U : Matrix (Fin 2) (Fin 2) ℂ` acting on qubit `q` into
$\mathbb{C}^{2^N \times 2^N}$. -/
def embedSingleQubit {N : ℕ} (q : Fin N) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  Matrix.of fun x y =>
    if ∀ r : Fin N, r ≠ q → bitAt x r = bitAt y r then
      U (bitFin x q) (bitFin y q)
    else 0

/-- Generalized multi-qubit `CZ` gate on a subset `S` of qubits: applies phase `-1` to basis states
where every qubit in `S` is `1`, and `+1` otherwise. -/
def generalizedCZ {N : ℕ} (S : Finset (Fin N)) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  Matrix.diagonal fun x => if ∀ q ∈ S, bitAt x q = true then (-1 : ℂ) else 1

/-- A parallel layer of arbitrary single-qubit unitaries, one on each qubit. -/
structure SingleQubitLayer (N : ℕ) where
  gate : Fin N → Matrix (Fin 2) (Fin 2) ℂ
  unitary : ∀ q : Fin N, gate q * (gate q).conjTranspose = 1

/-- The $2^N \times 2^N$ unitary matrix of a `SingleQubitLayer`. -/
noncomputable def SingleQubitLayer.toMatrix {N : ℕ} (L : SingleQubitLayer N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (List.finRange N).foldl (fun acc q => embedSingleQubit q (L.gate q) * acc) 1

/-- A parallel layer of pairwise-disjoint multi-qubit generalized `CZ` gates (each on ≥ 2 qubits). -/
structure MultiCZLayer (N : ℕ) where
  supports : List (Finset (Fin N))
  card_ge_two : ∀ S ∈ supports, 2 ≤ S.card
  disjoint_supports : supports.Pairwise Disjoint

/-- The $2^N \times 2^N$ unitary matrix of a `MultiCZLayer`. -/
noncomputable def MultiCZLayer.toMatrix {N : ℕ} (L : MultiCZLayer N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  L.supports.foldl (fun acc S => generalizedCZ S * acc) 1

/-- Number of generalized Toffoli / `CZ` gates in a `MultiCZLayer`. -/
def MultiCZLayer.toffoliCount {N : ℕ} (L : MultiCZLayer N) : ℕ :=
  L.supports.length

/-- A depth-`d` $\mathsf{QAC}^0$ circuit on `N` qubits (Grier–Morris–Vasconcelos 2026, §2.2):
`d` multi-qubit `CZ` layers interleaved with arbitrary single-qubit unitary layers (including a
final single-qubit layer), so single-qubit gates are free and only multi-qubit layers count toward
depth `d`. -/
structure QACCircuit (N d : ℕ) where
  preSingle : Fin d → SingleQubitLayer N
  multiCZ : Fin d → MultiCZLayer N
  finalSingle : SingleQubitLayer N

/-- Total unitary matrix of a depth-`d` $\mathsf{QAC}^0$ circuit. -/
noncomputable def circuitUnitary {N d : ℕ} (C : QACCircuit N d) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  C.finalSingle.toMatrix *
    (List.ofFn (fun i : Fin d => (C.multiCZ i).toMatrix * (C.preSingle i).toMatrix)).foldl
      (fun acc M => M * acc) 1

/-- Total number `G` of generalized Toffoli / `CZ` gates in a depth-`d` $\mathsf{QAC}^0$ circuit. -/
def toffoliCount {N d : ℕ} (C : QACCircuit N d) : ℕ :=
  ∑ i : Fin d, (C.multiCZ i).toffoliCount

/-- Embed an `n`-qubit input basis state `x : Fin (2 ^ n)` with `a` ancillae set to $|0^a\rangle$
into `Fin (2 ^ (n + a))`. -/
def embedInput {n a : ℕ} (x : Fin (2 ^ n)) : Fin (2 ^ (n + a)) :=
  ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n a))⟩

/-- Combine output qubit `b : Fin 2` (qubit `0`) and garbage state `g : Fin (2 ^ (n + a - 1))`
(qubits `1 .. n+a-1`) into a basis index of `Fin (2 ^ (n + a))`, when `1 ≤ n`. -/
def combineOutGarbage {n a : ℕ} (hn : 1 ≤ n) (b : Fin 2)
    (g : Fin (2 ^ (n + a - 1))) : Fin (2 ^ (n + a)) :=
  ⟨b.val + 2 * g.val, by
    have h1 : 1 ≤ n + a := le_trans hn (Nat.le_add_right n a)
    have hpow : 2 ^ (n + a) = 2 * 2 ^ (n + a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel h1]
      rw [Nat.pow_succ, Nat.mul_comm]
    omega⟩

/-- Entry $((x, b), (y, b'))$ of the unnormalized Choi representation $\Phi_{\mathcal{E}}$ of the
single-output channel $\mathcal{E}$ implemented by `C` on `n` input qubits and `a` ancillae
(matching Eq. (7.10) of Grier–Morris–Vasconcelos 2026). -/
noncomputable def choiEntry {n a d : ℕ} (hn : 1 ≤ n) (C : QACCircuit (n + a) d)
    (x y : Fin (2 ^ n)) (b b' : Fin 2) : ℂ :=
  let U := circuitUnitary C
  ∑ g : Fin (2 ^ (n + a - 1)),
    U (combineOutGarbage hn b g) (embedInput x) *
    star (U (combineOutGarbage hn b' g) (embedInput y))

/-- The four single-qubit Pauli matrices $I, X, Y, Z$ indexed by `Fin 4`. -/
def pauli2x2 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- Matrix entry $((x, b), (y, b'))$ of the $(n+1)$-qubit Pauli string $P \otimes Q$. -/
def pauliTensorEntry {n : ℕ} (P : Fin n → Fin 4) (Q : Fin 4)
    (x y : Fin (2 ^ n)) (b b' : Fin 2) : ℂ :=
  (∏ i : Fin n, pauli2x2 (P i) (bitFin x i) (bitFin y i)) * pauli2x2 Q b b'

/-- Pauli weight $|P \otimes Q|$: number of non-identity single-qubit factors in $P \otimes Q$. -/
def pauliWeight {n : ℕ} (P : Fin n → Fin 4) (Q : Fin 4) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => P i ≠ 0)).card + (if Q = 0 then 0 else 1)

/-- Pauli coefficient $\widehat{\Phi_{\mathcal{E}}}(P \otimes Q) = 2^{-(n+1)} \operatorname{Tr}[(P \otimes Q)\Phi_{\mathcal{E}}]$
(matching Eq. (7.11) of Grier–Morris–Vasconcelos 2026). -/
noncomputable def pauliCoeff {n a d : ℕ} (hn : 1 ≤ n) (C : QACCircuit (n + a) d)
    (P : Fin n → Fin 4) (Q : Fin 4) : ℂ :=
  ((2 : ℂ)⁻¹ ^ (n + 1)) *
    ∑ x : Fin (2 ^ n), ∑ b : Fin 2, ∑ y : Fin (2 ^ n), ∑ b' : Fin 2,
      pauliTensorEntry P Q x y b b' * choiEntry hn C y x b' b

/-- High-degree Pauli mass $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}] = \sum_{|P \otimes Q| > k} |\widehat{\Phi_{\mathcal{E}}}(P \otimes Q)|^2$. -/
noncomputable def pauliWeightAbove {n a d : ℕ} (hn : 1 ≤ n) (C : QACCircuit (n + a) d)
    (k : ℕ) : ℝ :=
  ∑ P : Fin n → Fin 4, ∑ Q : Fin 4,
    if k < pauliWeight P Q then ‖pauliCoeff hn C P Q‖ ^ 2 else 0

/-- **The Quantum LMN Conjecture for $\mathsf{QAC}^0$ Circuits**
(Grier, Morris, & Vasconcelos 2026, Open Problem 8.1; Nadimpalli et al., Conjecture 1):
For every constant depth $d \ge 1$ and polynomial ancilla bound $a \le (n+1)^c$, there exist
constants $A > 0$, $B \in \mathbb{N}$, and $\alpha > 0$ (depending on $d$ and $c$) such that
every depth-$d$ $\mathsf{QAC}^0$ circuit $C$ on $n + a$ qubits with $G$ generalized Toffoli gates
satisfies $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}] \le A (G + 1)^B 2^{-\alpha k^{1/d}}$ for all $k \in \mathbb{N}$. -/
def AS1578_quantum_lmn_conjecture : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (c : ℕ),
  ∃ (A : ℝ) (B : ℕ) (α : ℝ), 0 < A ∧ 0 < α ∧
    ∀ (n a : ℕ) (hn : 1 ≤ n),
      a ≤ (n + 1) ^ c →
      ∀ (C : QACCircuit (n + a) d) (k : ℕ),
        pauliWeightAbove hn C k ≤
          A * ((toffoliCount C + 1 : ℝ) ^ B) * (2 : ℝ) ^ (-α * (k : ℝ) ^ (1 / (d : ℝ)))

/-! ### Sanity Theorems -/

/-- Every $(n+1)$-qubit Pauli string has weight at most $n + 1$. -/
theorem pauliWeight_le {n : ℕ} (P : Fin n → Fin 4) (Q : Fin 4) :
    pauliWeight P Q ≤ n + 1 := by
  unfold pauliWeight
  have h1 : (Finset.univ.filter (fun i : Fin n => P i ≠ 0)).card ≤ n := by
    calc (Finset.univ.filter (fun i : Fin n => P i ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  have h2 : (if Q = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
  omega

/-- The high-degree Pauli mass $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}]$ is always nonnegative. -/
theorem pauliWeightAbove_nonneg {n a d : ℕ} (hn : 1 ≤ n) (C : QACCircuit (n + a) d) (k : ℕ) :
    0 ≤ pauliWeightAbove hn C k := by
  unfold pauliWeightAbove
  apply Finset.sum_nonneg
  intro P _
  apply Finset.sum_nonneg
  intro Q _
  split_ifs
  · positivity
  · exact le_rfl

/-- The high-degree Pauli mass $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}]$ is antitone in the cutoff `k`. -/
theorem pauliWeightAbove_antitone {n a d : ℕ} (hn : 1 ≤ n) (C : QACCircuit (n + a) d)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    pauliWeightAbove hn C k₂ ≤ pauliWeightAbove hn C k₁ := by
  unfold pauliWeightAbove
  apply Finset.sum_le_sum
  intro P _
  apply Finset.sum_le_sum
  intro Q _
  by_cases h₂ : k₂ < pauliWeight P Q
  · have h₁ : k₁ < pauliWeight P Q := lt_of_le_of_lt hk h₂
    simp [h₁, h₂]
  · simp only [h₂, ↓reduceIte]
    split_ifs
    · positivity
    · exact le_rfl

/-- Above degree $n + 1$, the high-degree Pauli mass vanishes identically. -/
theorem pauliWeightAbove_eq_zero_of_ge {n a d : ℕ} (hn : 1 ≤ n) (C : QACCircuit (n + a) d)
    {k : ℕ} (hk : n + 1 ≤ k) :
    pauliWeightAbove hn C k = 0 := by
  unfold pauliWeightAbove
  apply Finset.sum_eq_zero
  intro P _
  apply Finset.sum_eq_zero
  intro Q _
  have hle : pauliWeight P Q ≤ k := le_trans (pauliWeight_le P Q) hk
  have hnot : ¬ k < pauliWeight P Q := not_lt.mpr hle
  simp [hnot]

end AS1578
