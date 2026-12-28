import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

/-!
# AS1569: Gerencser-Harangi Open Problem on Constant-Factor Exponential Upper Bound for Acute Sets

Primary source:
  Balazs Gerencser and Viktor Harangi,
  "An improved upper bound for acute sets",
  arXiv:2612.04183v1 (December 2, 2026), Section 1 (Introduction).
  URL: https://arxiv.org/html/2612.04183v1

Verbatim open quote (Section 1, Introduction):
  "It remains an open problem whether there exists an absolute constant $c_0 < 1$ such that $f(d) \le c_0 2^d$."

Mathematical context and modeling notes:
  A finite set $S \subset \mathbb{R}^d$ is called acute if every angle $\angle xyz$ determined
  by three distinct points $x, y, z \in S$ is strictly acute, i.e., $\langle x - y, z - y \rangle > 0$.
  Let $f(d)$ denote the maximum cardinality of an acute set in $\mathbb{R}^d$.
  Danzer and Grunbaum (1962) showed that nonobtuse sets have maximum cardinality $2^d$
  (attained uniquely by the vertices of a rectangular box), giving $f(d) \le 2^d - 1$ for $d \ge 2$.
  Exact values are known only for $d \le 3$: $f(1) = 2$, $f(2) = 3$, and $f(3) = 5$ (Croft, 1961).
  On the lower-bound side, Erdos and Furedi (1983), Ackerman and Ben-Zwi (2017), Harangi (2018),
  Zakharov (2019), and Gerencser and Harangi (2019) pushed the lower bound to $f(d) \ge 2^{d-1} + 1$
  for all $d \ge 2$ (a construction also recently linked to superlinear associative-memory capacity
  in linear attention).
  In arXiv:2612.04183v1 (Theorem 1.1), Gerencser and Harangi achieved the first asymptotic
  improvement over $2^d - 1$ for $d \ge 4$ in over sixty years, proving
  $f(d) \le 2^d (1 - c / (d \log(d + 1)))$ for an absolute constant $c > 0$.
  Whether the ratio $f(d) / 2^d$ is bounded away from $1$ by an absolute constant $c_0 < 1$
  (for all $d \ge 2$) remains open.

Degenerate-case and junk-value audit:
  1. For $d = 0$, $f(0) = 1 = 2^0$, and for $d = 1$, $f(1) = 2 = 2^1$ (any two distinct points in
     $\mathbb{R}^1$ have no triple, while any three distinct points on a line form a $\pi$ angle).
     Accordingly, the hypothesis `2 ≤ d` matches Theorem 1.1 of the paper and avoids trivial
     falsification at $d \in \{0, 1\}$.
  2. Expressing $f(d) \le c_0 2^d$ directly as a universal bound over all finite acute sets
     `S : Finset (Fin d → ℝ)` avoids `sSup` / `Nat.find` junk values altogether.
  3. The proved sanity lemma `acute_triangle_dim2` exhibits an explicit 3-point acute set in
     $\mathbb{R}^2$, showing $f(2) \ge 3$ and ruling out vacuity or $c_0 < 3/4$.
-/

namespace AS1569

open Classical

/-- Standard Euclidean inner product on $\mathbb{R}^d$. -/
def dotProd {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- A finite set $S \subset \mathbb{R}^d$ is acute if every triple of distinct points
$x, y, z \in S$ forms a strictly acute angle at $y$, i.e., $\langle x - y, z - y \rangle > 0$. -/
def IsAcuteSet {d : ℕ} (S : Finset (Fin d → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    x ≠ y → z ≠ y → x ≠ z →
    0 < dotProd (fun i => x i - y i) (fun i => z i - y i)

/-- Sanity check 1: the empty set is acute in every dimension. -/
theorem isAcuteSet_empty {d : ℕ} : IsAcuteSet (∅ : Finset (Fin d → ℝ)) := by
  intro x hx
  exact False.elim (Finset.notMem_empty x hx)

/-- Sanity check 2: explicit 3-point acute set $\{(0, 0), (2, 0), (1, 2)\} \subset \mathbb{R}^2$,
confirming $f(2) \ge 3$ and non-vacuity of `IsAcuteSet`. -/
theorem acute_triangle_dim2 :
    ∃ S : Finset (Fin 2 → ℝ), IsAcuteSet S ∧ S.card = 3 := by
  let p0 : Fin 2 → ℝ := fun i => if i = 0 then 0 else 0
  let p1 : Fin 2 → ℝ := fun i => if i = 0 then 2 else 0
  let p2 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2
  have h01 : p0 ≠ p1 := by
    intro h
    have := congrFun h 0
    simp [p0, p1] at this
  have h02 : p0 ≠ p2 := by
    intro h
    have := congrFun h 0
    simp [p0, p2] at this
  have h12 : p1 ≠ p2 := by
    intro h
    have := congrFun h 0
    simp [p1, p2] at this
  refine ⟨{p0, p1, p2}, ?_, ?_⟩
  · intro x hx y hy z hz hxy hzy hxz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact False.elim (hxy rfl)
    | exact False.elim (hzy rfl)
    | exact False.elim (hxz rfl)
    | norm_num [dotProd, Fin.sum_univ_two, p0, p1, p2]
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]

/-- Gerencser-Harangi Open Problem (arXiv:2612.04183v1, Section 1):
Does there exist an absolute constant $c_0 < 1$ such that every finite acute set
$S \subset \mathbb{R}^d$ ($d \ge 2$) satisfies $|S| \le c_0 \cdot 2^d$? -/
def GerencserHarangiAcuteSetProblem : Prop :=
  ∃ c0 : ℝ, c0 < 1 ∧
    ∀ d : ℕ, 2 ≤ d →
      ∀ S : Finset (Fin d → ℝ), IsAcuteSet S →
        (S.card : ℝ) ≤ c0 * (2 : ℝ) ^ d

end AS1569
