import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Ring

/-!
# FM570: Completeness of the Kaneko–Yamamoto Integral-Series Identity for Multiple Zeta Value Relations

## Primary Source
Masanobu Kaneko and Shuji Yamamoto,
"A new integral-series identity of multiple zeta values and regularizations,"
arXiv:1605.03117v3 (2016) / *Advances in Mathematics* 330 (2018), 743–762,
Theorem 4.1 (4.2) and Conjecture 4.3.

## Statement
For any non-empty positive-integer indices $\mathbf{k} = (k_1, \dots, k_r)$ and
$\mathbf{l} = (l_1, \dots, l_s)$, Theorem 4.1 of Kaneko and Yamamoto establishes the
regularization-free linear relation
$$\zeta(\mu(\mathbf{k}, \mathbf{l})) = \zeta(\mathbf{k} \circledast \mathbf{l}^\star)$$
between the linear-extension sum $\mu(\mathbf{k}, \mathbf{l}) \in \mathfrak{H}^0$ of a
canonical 2-poset integral and the circled harmonic product $\mathbf{k} \circledast \mathbf{l}^\star$.
Conjecture 4.3 asserts that every $\mathbb{Q}$-linear dependency among multiple zeta values
in $\mathfrak{H}^0$ is a $\mathbb{Q}$-linear combination of the relations
$\mu(\mathbf{k}, \mathbf{l}) - \mathbf{k} \circledast \mathbf{l}^\star$.
-/

namespace DriveCurated.Batch187.FM570

/-- A non-empty index $\mathbf{k} = (k_1, \dots, k_r)$ of positive integers ($k_i \ge 1$). -/
def IsPositiveIndex (ks : List ℕ) : Prop :=
  ks ≠ [] ∧ ∀ k ∈ ks, 1 ≤ k

/-- An admissible index in the sense of Kaneko–Yamamoto (§2): either empty ($\varnothing$) or
every component is $\ge 1$ and the final component satisfies $k_r \ge 2$ (ensuring convergence). -/
def IsAdmissible (ks : List ℕ) : Prop :=
  (∀ k ∈ ks, 1 ≤ k) ∧
    match ks.getLast? with
    | none => True
    | some k => 2 ≤ k

/-- Hoffman binary block $e_k = e_1 e_0^{k-1}$ for $k \ge 1$, encoding `true` for $e_1$ ($\bullet$)
and `false` for $e_0$ ($\circ$). -/
def indexBlock (k : ℕ) : List Bool :=
  true :: List.replicate (k - 1) false

/-- Maps an index $\mathbf{k} = (k_1, \dots, k_r)$ to its binary word $e_{k_1} \cdots e_{k_r}$. -/
def indexToWord (ks : List ℕ) : List Bool :=
  ks.flatMap indexBlock

/-- Helper decoding a binary word starting with `true` ($\bullet$) back into a positive-integer
index list. -/
def wordToIndexAux : ℕ → List Bool → List ℕ
  | acc, [] => if acc == 0 then [] else [acc]
  | acc, true :: bs => (if acc == 0 then [] else [acc]) ++ wordToIndexAux 1 bs
  | acc, false :: bs => wordToIndexAux (acc + 1) bs

/-- Decodes a non-empty Hoffman binary word $e_{k_1} \cdots e_{k_r}$ back to $(k_1, \dots, k_r)$. -/
def wordToIndex (bs : List Bool) : List ℕ :=
  wordToIndexAux 0 bs

/-- Fuel-indexed helper for the harmonic (stuffle) product `v * w`, structurally recursive on fuel
for direct kernel evaluation. -/
def stuffleTermsAux : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, [], w => [w]
  | _ + 1, v, [] => [v]
  | fuel + 1, a :: v, b :: w =>
      (stuffleTermsAux fuel v (b :: w)).map (a :: ·) ++
      (stuffleTermsAux fuel (a :: v) w).map (b :: ·) ++
      (stuffleTermsAux fuel v w).map ((a + b) :: ·)

/-- Computes all terms (with multiplicity) of the harmonic (stuffle) product $\mathbf{v} * \mathbf{w}$
on index lists in $\mathfrak{H}^1$ (Kaneko–Yamamoto §2). -/
def stuffleTerms (v w : List ℕ) : List (List ℕ) :=
  stuffleTermsAux (v.length + w.length + 1) v w

/-- Structural helper for $\mathbf{l}^\star$: splits consecutive components with `,` or `+`. -/
def starSumAux : ℕ → List ℕ → List (List ℕ)
  | a, [] => [[a]]
  | a, b :: rest => (starSumAux b rest).map (a :: ·) ++ starSumAux (a + b) rest

/-- Formal sum $\mathbf{l}^\star$ of the $2^{s-1}$ indices obtained by inserting `,` or `+`
between adjacent entries of $\mathbf{l} = (l_1, \dots, l_s)$ (Kaneko–Yamamoto §2). -/
def starSumTerms : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: rest => starSumAux a rest

/-- Circled harmonic product $(v e_k) \circledast (w e_l) = (v * w) e_{k+l}$ on non-empty
index lists (§2, equation after (2.3)). -/
def circleStarOne (ks ls : List ℕ) : List (List ℕ) :=
  match ks.reverse, ls.reverse with
  | kLast :: vRev, lLast :: wRev =>
      (stuffleTerms vRev.reverse wRev.reverse).map (· ++ [kLast + lLast])
  | _, _ => []

/-- All terms (with multiplicity) in $\mathbf{k} \circledast \mathbf{l}^\star$. -/
def circleStarStarTerms (ks ls : List ℕ) : List (List ℕ) :=
  (starSumTerms ls).flatMap (circleStarOne ks ·)

/-- Chain edges `(base, base+1), ..., (base+len-2, base+len-1)` for an ascending block of size `len`. -/
def muChainEdges : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | _, 1 => []
  | base, n + 2 => (base, base + 1) :: muChainEdges (base + 1) (n + 1)

/-- Constructs labels and directed edges (`u < v`) for the $\mathbf{l}$-part of diagram (4.1)
by processing `ls.reverse` from left (`l_s`, leftmost label $\circ$) to right (`l_1`). -/
def muLPartAux (bi : ℕ) (offset : ℕ) (prevTop : Option ℕ) :
    List ℕ → List Bool × List (ℕ × ℕ)
  | [] => ([], [])
  | li :: rest =>
      let blockLabels :=
        if bi == 0 then List.replicate li false else indexBlock li
      let chainE := muChainEdges offset li
      let linkE :=
        match prevTop with
        | none => []
        | some pt => [(offset, pt)]
      let myTop := offset + (li - 1)
      let (restL, restE) := muLPartAux (bi + 1) (offset + li) (some myTop) rest
      (blockLabels ++ restL, linkE ++ chainE ++ restE)

/-- Builds the Yamamoto 2-poset (labels and `<` edges) of diagram (4.1) for non-empty
positive indices `ks` and `ls`. -/
def muPoset (ks ls : List ℕ) : List Bool × List (ℕ × ℕ) :=
  let kLabels := indexToWord ks
  let nK := kLabels.length
  let kEdges := muChainEdges 0 nK
  let (lLabels, lEdges) := muLPartAux 0 nK none ls.reverse
  let topToLeft := if 0 < nK && 0 < lLabels.length then [(nK - 1, nK)] else []
  (kLabels ++ lLabels, kEdges ++ topToLeft ++ lEdges)

/-- Enumerates all total-order extensions of a finite poset on vertices `rem` via bounded
minimal-element peeling, emitting the 2-label sequence of each linear extension (`W(X)`). -/
def linExtAux (labels : List Bool) (edges : List (ℕ × ℕ)) :
    ℕ → List ℕ → List (List Bool)
  | 0, _ => [[]]
  | fuel + 1, rem =>
      let mins := rem.filter fun u =>
        !(edges.any fun e => e.2 == u && rem.contains e.1)
      mins.flatMap fun u =>
        let b := labels.getD u false
        (linExtAux labels edges fuel (rem.erase u)).map (b :: ·)

/-- All admissible index terms (with multiplicity) appearing in $\mu(\mathbf{k}, \mathbf{l})$
from Kaneko–Yamamoto §4, equation (4.1). -/
def muTerms (ks ls : List ℕ) : List (List ℕ) :=
  if ks.isEmpty || ls.isEmpty then []
  else
    let (labels, edges) := muPoset ks ls
    (linExtAux labels edges labels.length (List.range labels.length)).map wordToIndex

/-- Lifts a list of index terms (with multiplicity) to a formal $\mathbb{Q}$-linear combination
in $\mathfrak{H}^1$. -/
noncomputable def toWordSum (xs : List (List ℕ)) : List ℕ →₀ ℚ :=
  xs.foldl (fun acc ks => acc + Finsupp.single ks (1 : ℚ)) 0

/-- The formal $\mathbb{Q}$-linear combination $\mu(\mathbf{k}, \mathbf{l}) \in \mathfrak{H}^0$. -/
noncomputable def mu (ks ls : List ℕ) : List ℕ →₀ ℚ :=
  toWordSum (muTerms ks ls)

/-- The formal $\mathbb{Q}$-linear combination $\mathbf{k} \circledast \mathbf{l}^\star \in \mathfrak{H}^0$. -/
noncomputable def circleStar (ks ls : List ℕ) : List ℕ →₀ ℚ :=
  toWordSum (circleStarStarTerms ks ls)

/-- Real multiple zeta value $\zeta(\mathbf{k}) = \sum_{0 < m_1 < \dots < m_r}
m_1^{-k_1} \cdots m_r^{-k_r}$ for an admissible index $\mathbf{k}$, with $\zeta(\varnothing) = 1$
(Kaneko–Yamamoto §2). -/
noncomputable def mzvIndex (ks : List ℕ) : ℝ :=
  if ks.isEmpty then 1
  else ∑' (m : Fin ks.length → ℕ),
    if StrictMono m ∧ ∀ i, 1 ≤ m i then
      ∏ i : Fin ks.length, ((m i : ℝ) ^ ks[i])⁻¹
    else 0

/-- $\mathbb{Q}$-linear extension of $\zeta$ to formal combinations in $\mathfrak{H}^0$. -/
noncomputable def mzvEval (w : List ℕ →₀ ℚ) : ℝ :=
  w.sum fun ks q => (q : ℝ) * mzvIndex ks

/-- The generating set of all Kaneko–Yamamoto integral-series relations
$\mu(\mathbf{k}, \mathbf{l}) - \mathbf{k} \circledast \mathbf{l}^\star$ for non-empty
positive-integer indices $\mathbf{k}, \mathbf{l}$. -/
def kyRelations : Set (List ℕ →₀ ℚ) :=
  { r | ∃ ks ls : List ℕ, IsPositiveIndex ks ∧ IsPositiveIndex ls ∧ r = mu ks ls - circleStar ks ls }

/-- **Kaneko–Yamamoto Conjecture (Conjecture 4.3, FM570)**:
Every $\mathbb{Q}$-linear dependency among multiple zeta values in $\mathfrak{H}^0$ can be
deduced from the integral-series relations $\mu(\mathbf{k}, \mathbf{l}) = \mathbf{k} \circledast \mathbf{l}^\star$. -/
def KanekoYamamotoConjecture : Prop :=
  ∀ w : List ℕ →₀ ℚ, (∀ ks ∈ w.support, IsAdmissible ks) →
    mzvEval w = 0 → w ∈ Submodule.span ℚ kyRelations

/-- Sanity check 1: $\zeta(\varnothing) = 1$. -/
theorem mzvIndex_nil : mzvIndex [] = 1 := by
  simp [mzvIndex]

/-- Sanity check 2: Round-trip word encoding for $(1, 1, 3)$ ($e_1 e_1 e_3$). -/
theorem wordToIndex_indexToWord_example : wordToIndex (indexToWord [1, 1, 3]) = [1, 1, 3] := by
  decide

/-- Sanity check 3: Star-expansion $(2, 1)^\star = (2, 1) + (3)$ from Example 4.2. -/
theorem starSumTerms_example : starSumTerms [2, 1] = [[2, 1], [3]] := by
  decide

/-- Sanity check 4 (Example 4.2 of Kaneko–Yamamoto): $\mu((1,1), (2,1))$ has coefficient $6$ on $(1,1,3)$. -/
theorem muTerms_example42_113 : (muTerms [1, 1] [2, 1]).count [1, 1, 3] = 6 := by
  decide

/-- Sanity check 5 (Example 4.2): $\mu((1,1), (2,1))$ has coefficient $2$ on $(1,2,2)$. -/
theorem muTerms_example42_122 : (muTerms [1, 1] [2, 1]).count [1, 2, 2] = 2 := by
  decide

/-- Sanity check 6 (Example 4.2): $\mu((1,1), (2,1))$ has coefficient $1$ on $(2,1,2)$ and $9$ extensions total. -/
theorem muTerms_example42_212 : (muTerms [1, 1] [2, 1]).count [2, 1, 2] = 1 := by
  decide

theorem muTerms_example42_len : (muTerms [1, 1] [2, 1]).length = 9 := by
  decide

/-- Sanity check 7 (Example 4.2): $(1,1) \circledast (2,1)^\star = e_1 e_2 e_2 + e_2 e_1 e_2 + e_3 e_2 + e_1 e_4$. -/
theorem circleStarStarTerms_example42 :
    circleStarStarTerms [1, 1] [2, 1] = [[1, 2, 2], [2, 1, 2], [3, 2], [1, 4]] := by
  decide

private theorem foldl_single_apply (acc : List ℕ →₀ ℚ) (xs : List (List ℕ)) (t : List ℕ) :
    (xs.foldl (fun a x => a + Finsupp.single x (1 : ℚ)) acc) t = acc t + (xs.count t : ℚ) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih, Finsupp.add_apply, Finsupp.single_apply, List.count_cons]
      by_cases h : x = t
      · subst h
        simp [Nat.cast_add]
        ring
      · simp [h, beq_iff_eq]

/-- Bridge lemma: coefficients of `toWordSum xs` equal term multiplicities in `xs`. -/
theorem toWordSum_apply (xs : List (List ℕ)) (t : List ℕ) :
    toWordSum xs t = (xs.count t : ℚ) := by
  unfold toWordSum
  rw [foldl_single_apply, Finsupp.zero_apply, zero_add]

/-- Sanity check 8: In Example 4.2's relation, the $(2,1,2)$ terms cancel ($1 - 1 = 0$) and the
relation belongs to `kyRelations`. -/
theorem example42_diff_212 :
    (mu [1, 1] [2, 1] - circleStar [1, 1] [2, 1]) [2, 1, 2] = 0 := by
  rw [Finsupp.sub_apply, mu, circleStar, toWordSum_apply, toWordSum_apply, muTerms_example42_212]
  have hc : (circleStarStarTerms [1, 1] [2, 1]).count [2, 1, 2] = 1 := by decide
  rw [hc]
  ring

theorem example42_mem_kyRelations :
    mu [1, 1] [2, 1] - circleStar [1, 1] [2, 1] ∈ kyRelations := by
  refine ⟨[1, 1], [2, 1], ⟨by decide, fun k hk => ?_⟩, ⟨by decide, fun k hk => ?_⟩, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> omega

end DriveCurated.Batch187.FM570
