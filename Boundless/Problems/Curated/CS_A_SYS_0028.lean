import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Basic

/-!
# CS-A-SYS-0028 — Pătraşcu's multiphase conjecture

In the multiphase set-disjointness problem, a cell-probe data structure with
$\Theta(\log n)$-bit cells:
- (Phase I) preprocesses $k = \mathrm{poly}(n)$ sets $S_1, \dots, S_k \subseteq [n]$ into memory;
- (Phase II) receives a set $T \subseteq [n]$ and updates memory using at most $U = O(n t_u)$
  adaptive cell probes;
- (Phase III) receives an index $i \in [k]$ and outputs whether $S_i \cap T = \emptyset$
  using at most $Q = O(t_q)$ adaptive cell probes.

Pătraşcu conjectured that for a suitable polynomial $k = \mathrm{poly}(n)$ and some constant
$\varepsilon > 0$, every such cell-probe data structure satisfies
$\max\{U / n, Q\} \ge n^\varepsilon$ for all sufficiently large $n$.

## References
- Mihai Pătraşcu, *Towards polynomial lower bounds for dynamic problems*,
  STOC 2010, pp. 603–610.
- Young Kun Ko and Omri Weinstein, *An Adaptive Step Toward the Multiphase Conjecture*,
  arXiv:1910.13543 (2019).
-/

namespace Boundless.Curated.CS_A_SYS_0028

/-- A cell-probe memory with `numCells` cells, each storing a `w`-bit word in `Fin (2 ^ w)`. -/
abbrev Memory (numCells w : ℕ) := Fin numCells → Fin (2 ^ w)

/-- An adaptive cell-probe update decision tree of depth `d`: at each step it probes cell
`addr`, reads its `w`-bit contents `v`, writes `nextVal v` to `addr`, and branches
adaptively on `v`. -/
inductive UpdateTree (numCells w : ℕ) : ℕ → Type where
  | done : UpdateTree numCells w 0
  | probe {d : ℕ} :
      (addr : Fin numCells) →
      (nextVal : Fin (2 ^ w) → Fin (2 ^ w)) →
      (cont : Fin (2 ^ w) → UpdateTree numCells w d) →
      UpdateTree numCells w (d + 1)

/-- Execute an adaptive update decision tree on a cell-probe memory. -/
def UpdateTree.run {numCells w : ℕ} :
    {d : ℕ} → UpdateTree numCells w d → Memory numCells w → Memory numCells w
  | 0, .done, mem => mem
  | _ + 1, .probe addr nextVal cont, mem =>
      let v := mem addr
      let mem' : Memory numCells w := fun a => if a = addr then nextVal v else mem a
      (cont v).run mem'

/-- An adaptive cell-probe query decision tree of depth `d`: at each step it probes cell
`addr`, reads its `w`-bit contents `v`, and branches adaptively on `v`, finally outputting
a Boolean answer. -/
inductive QueryTree (numCells w : ℕ) : ℕ → Type where
  | answer : Bool → QueryTree numCells w 0
  | probe {d : ℕ} :
      (addr : Fin numCells) →
      (cont : Fin (2 ^ w) → QueryTree numCells w d) →
      QueryTree numCells w (d + 1)

/-- Execute an adaptive query decision tree on a cell-probe memory. -/
def QueryTree.run {numCells w : ℕ} :
    {d : ℕ} → QueryTree numCells w d → Memory numCells w → Bool
  | 0, .answer b, _ => b
  | _ + 1, .probe addr cont, mem => (cont (mem addr)).run mem

/-- A three-phase cell-probe data structure for the multiphase set-disjointness problem on
`k` subsets of `[n]`, using `numCells` memory cells of `w` bits each, `updateProbes`
adaptive update probes in Phase II, and `queryProbes` adaptive query probes in Phase III. -/
structure CellProbeDS (k n numCells w updateProbes queryProbes : ℕ) where
  preprocess : (Fin k → Fin n → Bool) → Memory numCells w
  update : (Fin n → Bool) → UpdateTree numCells w updateProbes
  query : Fin k → QueryTree numCells w queryProbes

/-- Exact correctness of `DS`: for every collection $S_1, \dots, S_k \subseteq [n]$, every
update set $T \subseteq [n]$, and every query index $i \in [k]$, Phase III outputs `true`
if and only if $S_i \cap T = \emptyset$. -/
def CellProbeDS.isCorrect {k n numCells w updateProbes queryProbes : ℕ}
    (DS : CellProbeDS k n numCells w updateProbes queryProbes) : Prop :=
  ∀ (S : Fin k → Fin n → Bool) (T : Fin n → Bool) (i : Fin k),
    let mem1 := DS.preprocess S
    let mem2 := (DS.update T).run mem1
    (DS.query i).run mem2 = true ↔ (∀ x : Fin n, ¬ (S i x = true ∧ T x = true))

/--
Pătraşcu's multiphase conjecture:
There exist a polynomial exponent $d_k \ge 1$ (setting $k = n^{d_k}$) and a constant
$\varepsilon > 0$ such that for every word-size constant $c_w \ge 1$ (cell word size
$w = c_w (\lfloor \log_2 n \rfloor + 1)$ bits and addressable memory `numCells ≤ 2 ^ w`),
for all sufficiently large $n \ge 2$, every correct cell-probe data structure for the
multiphase set-disjointness problem satisfies
$\max\{U / n, Q\} \ge n^\varepsilon$.
-/
def OpenProblem : Prop :=
  ∃ (d_k : ℕ) (ε : ℝ), 1 ≤ d_k ∧ 0 < ε ∧
    ∀ c_w : ℕ, 1 ≤ c_w →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 2 ≤ n →
        let w := c_w * (Nat.log 2 n + 1)
        ∀ (numCells updateProbes queryProbes : ℕ),
          numCells ≤ 2 ^ w →
          ∀ DS : CellProbeDS (n ^ d_k) n numCells w updateProbes queryProbes,
            DS.isCorrect →
            (n : ℝ) ^ ε ≤ max ((updateProbes : ℝ) / (n : ℝ)) (queryProbes : ℝ)

end Boundless.Curated.CS_A_SYS_0028
