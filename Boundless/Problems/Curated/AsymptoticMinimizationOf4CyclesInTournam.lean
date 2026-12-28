import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# FM540: Linial-Morgenstern Conjecture on Asymptotic Minimization of 4-Cycles in Tournaments

Primary source:
  Nati Linial and Avraham Morgenstern,
  "On the number of 4-cycles in a tournament",
  arXiv:1405.1576v3 [math.CO] (2015 / 2018; J. Combin. Theory Ser. A), Section 2.2, Conjecture 2.2.
  URL: https://arxiv.org/abs/1405.1576

Verbatim open quote (Abstract / Section 2.2, Conjecture 2.2):
  "We conjecture that the (asymptotic) minimizing T is a random blow-up of a constant-sized
  transitive tournament."
  Section 2.2, Conjecture 2.2: "The minimum of c_4, given c_3 is attained by a random blow-up
  of a transitive tournament T_m."

Mathematical context:
  For a finite tournament $T$ on $n$ vertices, let $c_3(T) = \operatorname{pr}(C_3, T)$ be the fraction
  of $3$-element vertex subsets inducing a cyclic triangle $C_3$, and $c_4(T) = \operatorname{pr}(C_4, T)$
  be the fraction of $4$-element vertex subsets inducing the unique $4$-vertex tournament $C_4$ containing
  a directed $4$-cycle.
  For a random blow-up $T(T_m; w_1, \dots, w_m)$ of the $m$-vertex transitive tournament $T_m$ with
  probability weights $w_i \ge 0$, $\sum_{i=1}^m w_i = 1$, Lemma 2.7 of Linial-Morgenstern shows
  $$c_3 = \frac{1}{4}\sum_{i=1}^m w_i^3, \qquad c_4 = \frac{3}{8}\sum_{i=1}^m w_i^4.$$
  Chan, Grzesik, Král', and Noel (arXiv:1902.00572, 2019) proved the conjecture in the regime
  $c_3 \ge 1/36$. The conjecture remains open for $0 < c_3 < 1/36$.
-/

namespace DriveCurated.Batch172.FM540

open Classical

/-- A tournament on `n` vertices represented by a directed adjacency predicate `adj`. -/
structure Tournament (n : ℕ) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u, adj u u = false
  total_asym : ∀ u v, u ≠ v → (adj u v = true ↔ adj v u = false)

/-- A 3-element subset `S` spans a cyclic triangle `C_3` iff it contains three distinct vertices
    forming a directed 3-cycle. -/
def SpansC3 {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) : Prop :=
  S.card = 3 ∧
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      T.adj a b = true ∧ T.adj b c = true ∧ T.adj c a = true

/-- A 4-element subset `S` spans the tournament `C_4` iff it contains four distinct vertices
    forming a directed 4-cycle. -/
def SpansC4 {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) : Prop :=
  S.card = 4 ∧
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      T.adj a b = true ∧ T.adj b c = true ∧ T.adj c d = true ∧ T.adj d a = true

/-- Number of cyclic triangles in `T`. -/
noncomputable def count3Cycles {n : ℕ} (T : Tournament n) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (SpansC3 T)).card

/-- Number of `C_4` subtournaments in `T`. -/
noncomputable def count4Cycles {n : ℕ} (T : Tournament n) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard 4).filter (SpansC4 T)).card

/-- Proportion `c_3(T) = pr(C_3, T)` of 3-subsets inducing `C_3`. -/
noncomputable def c3Density {n : ℕ} (T : Tournament n) : ℝ :=
  (count3Cycles T : ℝ) / (Nat.choose n 3 : ℝ)

/-- Proportion `c_4(T) = pr(C_4, T)` of 4-subsets inducing `C_4`. -/
noncomputable def c4Density {n : ℕ} (T : Tournament n) : ℝ :=
  (count4Cycles T : ℝ) / (Nat.choose n 4 : ℝ)

/-- Achievable `(3/8) * ∑ w_i^4` values among finite transitive-tournament random blow-ups
    having `(1/4) * ∑ w_i^3 = d`. -/
def InBlowupC4Set (d y : ℝ) : Prop :=
  ∃ (m : ℕ), 0 < m ∧ ∃ w : Fin m → ℝ,
    (∀ i, 0 ≤ w i) ∧
    (∑ i, w i = 1) ∧
    ((1 / 4 : ℝ) * ∑ i, (w i) ^ 3 = d) ∧
    y = (3 / 8 : ℝ) * ∑ i, (w i) ^ 4

/-- Conjectured asymptotic minimum `c_4` among tournaments with `c_3 = d`. -/
noncomputable def BlowupMinC4 (d : ℝ) : ℝ :=
  sInf { y : ℝ | InBlowupC4Set d y }

/-- The canonical transitive tournament on `n` vertices (`i → j` iff `i < j`). -/
def transitiveTournament (n : ℕ) : Tournament n where
  adj i j := decide (i.1 < j.1)
  loopless i := by simp
  total_asym i j hij := by
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    omega

/-- The standard cyclic 3-tournament on `Fin 3` (`0 → 1 → 2 → 0`). -/
def cyclicTriangle : Tournament 3 where
  adj i j := decide ((j.1 + 3 - i.1) % 3 = 1)
  loopless i := by
    simp only [decide_eq_false_iff_not]
    omega
  total_asym i j hij := by
    revert i j hij
    decide

/-- Sanity check 1: every transitive tournament has zero cyclic triangles (`c_3 = 0`). -/
theorem transitiveTournament_count3Cycles_zero (n : ℕ) :
    count3Cycles (transitiveTournament n) = 0 := by
  unfold count3Cycles
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ hS
  rcases hS with ⟨_, a, _, b, _, c, _, _, _, _, hab, hbc, hca⟩
  simp only [transitiveTournament, decide_eq_true_eq] at hab hbc hca
  omega

/-- Sanity check 2: every transitive tournament has zero `C_4` subtournaments (`c_4 = 0`). -/
theorem transitiveTournament_count4Cycles_zero (n : ℕ) :
    count4Cycles (transitiveTournament n) = 0 := by
  unfold count4Cycles
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ hS
  rcases hS with ⟨_, a, _, b, _, c, _, d, _, _, _, _, _, _, _, hab, hbc, hcd, hda⟩
  simp only [transitiveTournament, decide_eq_true_eq] at hab hbc hcd hda
  omega

/-- Sanity check 3: the 3-vertex cyclic tournament has at least one cyclic triangle. -/
theorem cyclicTriangle_count3Cycles_pos : 0 < count3Cycles cyclicTriangle := by
  unfold count3Cycles
  rw [Finset.card_pos]
  refine ⟨Finset.univ, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · simp [Finset.mem_powersetCard]
  · refine ⟨by simp, (0 : Fin 3), Finset.mem_univ _, (1 : Fin 3), Finset.mem_univ _,
      (2 : Fin 3), Finset.mem_univ _, by decide, by decide, by decide,
      by decide, by decide, by decide⟩

/-- Sanity check 4: at `d = 1/4` (`m = 1`, uniform blow-up of `T_1`), `3/8` is achievable. -/
theorem three_eighths_mem_blowupC4Set : InBlowupC4Set (1 / 4) (3 / 8) := by
  refine ⟨1, by norm_num, fun _ => 1, fun _ => by norm_num, by simp, by norm_num, by norm_num⟩

/-- Sanity check 5: every `y` in `InBlowupC4Set d` is nonnegative. -/
theorem inBlowupC4Set_nonneg {d y : ℝ} (hy : InBlowupC4Set d y) : 0 ≤ y := by
  rcases hy with ⟨m, _, w, hw, _, _, rfl⟩
  have hsum : 0 ≤ ∑ i : Fin m, (w i) ^ 4 :=
    Finset.sum_nonneg fun i _ => pow_nonneg (hw i) 4
  linarith

/--
**Linial-Morgenstern Conjecture 2.2** (arXiv:1405.1576v3, Section 2.2):
For every `3`-cycle density `d ∈ (0, 1/4]` and every `ε > 0`, there exist `δ > 0` and `N`
such that every tournament on `n ≥ N` vertices with `|c_3(T) - d| < δ` satisfies
`c_4(T) ≥ BlowupMinC4 d - ε`.
(Proved for `d ≥ 1/36` by Chan, Grzesik, Král', and Noel, 2019; open for `0 < d < 1/36`.)
-/
def LinialMorgensternC4Conjecture : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ (1 / 4 : ℝ) →
    ∀ eps : ℝ, 0 < eps →
      ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, 4 ≤ N ∧
        ∀ n : ℕ, N ≤ n → ∀ T : Tournament n,
          |c3Density T - d| < delta →
            BlowupMinC4 d - eps ≤ c4Density T

end DriveCurated.Batch172.FM540
