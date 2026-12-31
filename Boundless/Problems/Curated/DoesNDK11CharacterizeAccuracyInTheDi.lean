import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Open Problem DB983: Tightness Condition for Accuracy in the Multiple Caching Game

Primary source: Áron Jánosik, Csenge Miklós, Dániel G. Simon, and Kristóf Zólomy,
"Caching and Accumulation Games", `arXiv:2310.13777v2` [math.OC], Conjecture 1.5 (and
Definition 1.3), August 2025.

In the Multiple Caching Game `(n, d, k)`, Hider initially hides `d` indistinguishable treasures
among `n` boxes (multiple treasures may share a box). In each of `d` rounds, Searcher queries
a subset `Q ⊆ [n]` of size `|Q| ≤ k`. If at least one queried box currently contains a treasure,
Hider adversarially reveals and removes one treasure from some queried box; otherwise Searcher
immediately loses. Searcher wins if all `d` treasures are found.

By Theorems 2.5 and 2.7 (`arXiv:2310.13777v2`), for integers `n, d, k ≥ 1`,
`v_M(n, d, k) ≤ v_A(n, d, k) ≤ k^d / C(n + d - 1, d)`.
Thus a triplet `(n, d, k)` is *accurate* (`v_M = v_A = k^d / C(n + d - 1, d)`, Definition 1.3)
if and only if `v_M(n, d, k) = k^d / C(n + d - 1, d)`.
Conjecture 1.5 asserts that `(n, d, k)` is accurate whenever `n ≥ d * (k - 1) + 1`.
-/

namespace DriveCurated.Batch231.DB983

/-- Allowed query of Searcher: a subset of `Fin n` boxes of size at most `k`. -/
abbrev Query (n k : ℕ) : Type :=
  {Q : Finset (Fin n) // Q.card ≤ k}

/-- Distribution of `d` remaining treasures across `n` boxes. -/
abbrev BoxCounts (n d : ℕ) : Type :=
  {r : Fin n → Fin (d + 1) // ∑ x : Fin n, (r x).1 = d}

private lemma box_other_lt {n d : ℕ} (r : BoxCounts n (d + 1)) {x b : Fin n}
    (hb : 0 < (r.1 b).1) (hx : x ≠ b) : (r.1 x).1 < d + 1 := by
  have hmem : x ∈ (Finset.univ : Finset (Fin n)).erase b :=
    Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  have h1 : (r.1 x).1 ≤ ∑ y ∈ (Finset.univ : Finset (Fin n)).erase b, (r.1 y).1 :=
    Finset.single_le_sum (f := fun y : Fin n => (r.1 y).1) (fun _ _ => Nat.zero_le _) hmem
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun y => (r.1 y).1)
    (Finset.mem_univ b)
  rw [r.2] at h2
  omega

/-- Removing one treasure from box `b` (given `0 < r b`) transitions `BoxCounts n (d + 1)` to
    `BoxCounts n d`. -/
def decBox {n d : ℕ} (r : BoxCounts n (d + 1)) (b : Fin n) (hb : 0 < (r.1 b).1) :
    BoxCounts n d :=
  ⟨fun x =>
    if hx : x = b then ⟨(r.1 b).1 - 1, by omega⟩
    else ⟨(r.1 x).1, box_other_lt r hb hx⟩,
   by
     have hsum : (∑ x : Fin n, (if x = b then (r.1 b).1 - 1 else (r.1 x).1)) + 1 =
         ∑ x : Fin n, (r.1 x).1 := by
       rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
         (fun x => if x = b then (r.1 b).1 - 1 else (r.1 x).1) (Finset.mem_univ b)]
       rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
         (fun x => (r.1 x).1) (Finset.mem_univ b)]
       have hrest : ∑ x ∈ (Finset.univ : Finset (Fin n)).erase b,
             (if x = b then (r.1 b).1 - 1 else (r.1 x).1) =
           ∑ x ∈ (Finset.univ : Finset (Fin n)).erase b, (r.1 x).1 := by
         apply Finset.sum_congr rfl
         intro x hx
         simp [Finset.ne_of_mem_erase hx]
       simp [hrest]
       omega
     have hfin : (∑ x : Fin n, (if hx : x = b then (⟨(r.1 b).1 - 1, by omega⟩ : Fin (d + 1))
         else ⟨(r.1 x).1, box_other_lt r hb hx⟩).1) =
         ∑ x : Fin n, (if x = b then (r.1 b).1 - 1 else (r.1 x).1) := by
       apply Finset.sum_congr rfl
       intro x _
       by_cases hx : x = b <;> simp [hx]
     rw [hfin, r.2] at *
     omega⟩

/-- Pure Searcher strategy tree for `d` remaining rounds, observing which box `b ∈ q`
    had a treasure revealed and removed at each step. -/
inductive PureSearcher (n k : ℕ) : ℕ → Type
  | done : PureSearcher n k 0
  | step {d : ℕ} (q : Query n k) (cont : q.1 → PureSearcher n k d) : PureSearcher n k (d + 1)

instance instFintypePureSearcher (n k d : ℕ) : Fintype (PureSearcher n k d) := by
  induction d with
  | zero =>
      refine Fintype.ofEquiv Unit ?_
      exact
        { toFun := fun _ => PureSearcher.done
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun s => by cases s; rfl }
  | succ d ih =>
      letI := ih
      refine Fintype.ofEquiv (Σ q : Query n k, (q.1 → PureSearcher n k d)) ?_
      exact
        { toFun := fun p => PureSearcher.step p.1 p.2
          invFun := fun
            | PureSearcher.step q cont => ⟨q, cont⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun s => by cases s; rfl }

/-- Pure Hider (Adversary Revealer) sub-strategy starting from box distribution `r` with `d`
    remaining treasures: whenever a query `q` hits at least one non-empty box, Hider
    adversarially chooses which hit box `b ∈ q` to reveal and remove, with full recall
    of the realized query sequence. -/
def PureHiderNode (n k : ℕ) : (d : ℕ) → BoxCounts n d → Type
  | 0, _ => PUnit
  | d + 1, r =>
      ∀ q : Query n k, (∃ b : Fin n, b ∈ q.1 ∧ 0 < (r.1 b).1) →
        Σ b : {b : Fin n // b ∈ q.1 ∧ 0 < (r.1 b).1},
          PureHiderNode n k d (decBox r b.1 b.2.2)

/-- Complete pure Hider strategy: an initial distribution `r` of `d` treasures in `n` boxes
    paired with an adaptive adversary revealer tree. -/
abbrev PureHider (n k d : ℕ) : Type :=
  Σ r : BoxCounts n d, PureHiderNode n k d r

/-- Outcome of playing pure Searcher strategy `s` against pure Hider strategy node `h`
    at remaining treasure count `d` and distribution `r` (`true` iff Searcher finds all `d`
    treasures). -/
def simPlayNode {n k : ℕ} : ∀ {d : ℕ} {r : BoxCounts n d},
    PureSearcher n k d → PureHiderNode n k d r → Bool
  | 0, _, .done, _ => true
  | _ + 1, r, .step q cont, resp =>
      if h : ∃ b : Fin n, b ∈ q.1 ∧ 0 < (r.1 b).1 then
        let choice := resp q h
        simPlayNode (cont ⟨choice.1.1, choice.1.2.1⟩) choice.2
      else
        false

/-- Outcome of playing pure Searcher strategy `s` against pure Hider strategy `H`. -/
def simPlay {n k d : ℕ} (s : PureSearcher n k d) (H : PureHider n k d) : Bool :=
  simPlayNode s H.2

/-- Exact minimax value `v_M(n, d, k)` of the Multiple Caching Game (with Adversary Revealer):
    the supremum over mixed Searcher strategies `μ` of Searcher's worst-case winning
    probability over all pure Hider strategies `H`. -/
noncomputable def multipleCachingValue (n d k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ μ : PureSearcher n k d → ℝ,
    (∀ s, 0 ≤ μ s) ∧
    (∑ s, μ s = 1) ∧
    (∀ H : PureHider n k d, v ≤ ∑ s, if simPlay s H then μ s else 0)}

/-- **Open Problem DB983** (Jánosik, Miklós, Simon, and Zólomy `arXiv:2310.13777v2`,
    Conjecture 1.5): For every triple of positive integers `(n, d, k)` satisfying
    `n ≥ d * (k - 1) + 1`, the triplet `(n, d, k)` is accurate, i.e.,
    `v_M(n, d, k) = k^d / C(n + d - 1, d)` (which by Theorems 2.5 and 2.7 automatically
    forces `v_A(n, d, k)` to take the same value). -/
def MultipleCachingAccuracyConjecture : Prop :=
  ∀ n d k : ℕ, 1 ≤ n → 1 ≤ d → 1 ≤ k → d * (k - 1) + 1 ≤ n →
    multipleCachingValue n d k = (k : ℝ) ^ d / (Nat.choose (n + d - 1) d : ℝ)

private def boxSingleton (b : Fin 2) : BoxCounts 2 1 :=
  ⟨fun x => if x = b then 1 else 0, by fin_cases b <;> decide⟩

private def hiderAt (b : Fin 2) : PureHider 2 1 1 :=
  ⟨boxSingleton b, fun q h =>
    have hb : b ∈ q.1 := by
      rcases h with ⟨x, hxq, hxpos⟩
      by_cases hxb : x = b
      · simpa [hxb] using hxq
      · simp [boxSingleton, hxb] at hxpos
    ⟨⟨b, hb, by simp [boxSingleton]⟩, PUnit.unit⟩⟩

private def searcherSingle (b : Fin 2) : PureSearcher 2 1 1 :=
  .step ⟨{b}, by simp⟩ (fun _ => .done)

/-- Sanity check on `(n, d, k) = (2, 1, 1)`: verifies that `multipleCachingValue 2 1 1 = 1 / 2`,
    matching `k^d / C(n + d - 1, d) = 1 / C(2, 1) = 1 / 2` (Conjecture 1.5 holds here since
    `2 ≥ 1 * (1 - 1) + 1 = 1`). -/
theorem sanity_n2_d1_k1 : multipleCachingValue 2 1 1 = 1 / 2 := by
  classical
  unfold multipleCachingValue
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · refine ⟨0, fun s => if s = searcherSingle 0 then 1 else 0, ?_, ?_, ?_⟩
      · intro s; dsimp; split_ifs <;> norm_num
      · simp
      · intro H
        refine Finset.sum_nonneg (fun s _ => ?_)
        dsimp; split_ifs <;> norm_num
    · rintro v ⟨μ, hnonneg, hsum, hbound⟩
      have hv0 := hbound (hiderAt 0)
      have hv1 := hbound (hiderAt 1)
      have hdisj : ∀ s : PureSearcher 2 1 1,
          ¬(simPlay s (hiderAt 0) = true ∧ simPlay s (hiderAt 1) = true) := by
        rintro s ⟨hs0, hs1⟩
        cases s with
        | step q cont =>
            have h0 : ∃ x : Fin 2, x ∈ q.1 ∧ 0 < ((boxSingleton 0).1 x).1 := by
              change (if h : ∃ x : Fin 2, x ∈ q.1 ∧ 0 < ((boxSingleton 0).1 x).1 then
                simPlayNode (cont ⟨((hiderAt 0).2 q h).1.1, ((hiderAt 0).2 q h).1.2.1⟩)
                  ((hiderAt 0).2 q h).2 else false) = true at hs0
              split_ifs at hs0 with h0'
              exact h0'
            have h1 : ∃ x : Fin 2, x ∈ q.1 ∧ 0 < ((boxSingleton 1).1 x).1 := by
              change (if h : ∃ x : Fin 2, x ∈ q.1 ∧ 0 < ((boxSingleton 1).1 x).1 then
                simPlayNode (cont ⟨((hiderAt 1).2 q h).1.1, ((hiderAt 1).2 q h).1.2.1⟩)
                  ((hiderAt 1).2 q h).2 else false) = true at hs1
              split_ifs at hs1 with h1'
              exact h1'
            rcases h0 with ⟨x0, hx0q, hx0pos⟩
            rcases h1 with ⟨x1, hx1q, hx1pos⟩
            have eq0 : x0 = 0 := by
              by_contra hne
              simp [boxSingleton, hne] at hx0pos
            have eq1 : x1 = 1 := by
              by_contra hne
              simp [boxSingleton, hne] at hx1pos
            subst eq0; subst eq1
            have hsub : ({0, 1} : Finset (Fin 2)) ⊆ q.1 := by
              intro y hy
              simp at hy
              rcases hy with rfl | rfl <;> assumption
            have hcard := Finset.card_le_card hsub
            have h2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
            omega
      have hpt : ∀ s : PureSearcher 2 1 1,
          (if simPlay s (hiderAt 0) then μ s else 0) +
          (if simPlay s (hiderAt 1) then μ s else 0) ≤ μ s := by
        intro s
        by_cases hs0 : simPlay s (hiderAt 0) = true
        · have hs1 : simPlay s (hiderAt 1) = false := by
            cases h : simPlay s (hiderAt 1)
            · rfl
            · exact False.elim (hdisj s ⟨hs0, h⟩)
          simp [hs0, hs1]
        · have hs0f : simPlay s (hiderAt 0) = false := Bool.eq_false_iff.mpr hs0
          by_cases hs1 : simPlay s (hiderAt 1) = true <;> simp [hs0f, hs1, hnonneg s]
      have htot : v + v ≤ 1 := by
        calc v + v
            ≤ (∑ s : PureSearcher 2 1 1, if simPlay s (hiderAt 0) then μ s else 0) +
              (∑ s : PureSearcher 2 1 1, if simPlay s (hiderAt 1) then μ s else 0) :=
                add_le_add hv0 hv1
          _ = ∑ s : PureSearcher 2 1 1,
                ((if simPlay s (hiderAt 0) then μ s else 0) +
                 (if simPlay s (hiderAt 1) then μ s else 0)) :=
                (Finset.sum_add_distrib).symm
          _ ≤ ∑ s : PureSearcher 2 1 1, μ s := Finset.sum_le_sum (fun s _ => hpt s)
          _ = 1 := hsum
      linarith
  · refine le_csSup ?_ ?_
    · refine ⟨1, ?_⟩
      rintro v ⟨μ, hnonneg, hsum, hbound⟩
      have hv0 := hbound (hiderAt 0)
      calc v ≤ ∑ s : PureSearcher 2 1 1, if simPlay s (hiderAt 0) then μ s else 0 := hv0
        _ ≤ ∑ s : PureSearcher 2 1 1, μ s := by
            refine Finset.sum_le_sum (fun s _ => ?_)
            split_ifs
            · exact le_rfl
            · exact hnonneg s
        _ = 1 := hsum
    · let μ : PureSearcher 2 1 1 → ℝ := fun s =>
        (if s = searcherSingle 0 then (1 / 2 : ℝ) else 0) +
        (if s = searcherSingle 1 then (1 / 2 : ℝ) else 0)
      refine ⟨μ, ?_, ?_, ?_⟩
      · intro s; dsimp [μ]; split_ifs <;> norm_num
      · dsimp [μ]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
        norm_num
      · intro H
        rcases H with ⟨r, hnode⟩
        have hsum1 : (r.1 0).1 + (r.1 1).1 = 1 := by
          let g : Fin 2 → ℕ := fun x => (r.1 x).1
          have hg : ∑ x : Fin 2, g x = 1 := r.2
          have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
          rw [huniv, Finset.sum_pair (by decide)] at hg
          exact hg
        have hwin : ∀ b : Fin 2, 0 < (r.1 b).1 →
            simPlay (searcherSingle b) ⟨r, hnode⟩ = true := by
          intro b hb
          change (if h : ∃ x : Fin 2, x ∈ (⟨{b}, by simp⟩ : Query 2 1).1 ∧ 0 < (r.1 x).1 then
            simPlayNode PureSearcher.done (hnode ⟨{b}, by simp⟩ h).2 else false) = true
          split_ifs with hhit
          · rfl
          · exact False.elim (hhit ⟨b, by simp, hb⟩)
        have hpos : 0 < (r.1 0).1 ∨ 0 < (r.1 1).1 := by omega
        rcases hpos with h0 | h1
        · have hw := hwin 0 h0
          calc (1 / 2 : ℝ) ≤ μ (searcherSingle 0) := by
                dsimp [μ]; simp; split_ifs <;> norm_num
            _ = if simPlay (searcherSingle 0) ⟨r, hnode⟩ then μ (searcherSingle 0) else 0 := by
                simp [hw]
            _ ≤ ∑ s : PureSearcher 2 1 1,
                  if simPlay s ⟨r, hnode⟩ then μ s else 0 := by
                refine Finset.single_le_sum
                  (f := fun s : PureSearcher 2 1 1 => if simPlay s ⟨r, hnode⟩ then μ s else 0)
                  (fun s _ => ?_) (Finset.mem_univ (searcherSingle 0))
                split_ifs
                · dsimp [μ]; split_ifs <;> norm_num
                · exact le_rfl
        · have hw := hwin 1 h1
          calc (1 / 2 : ℝ) ≤ μ (searcherSingle 1) := by
                dsimp [μ]; simp; split_ifs <;> norm_num
            _ = if simPlay (searcherSingle 1) ⟨r, hnode⟩ then μ (searcherSingle 1) else 0 := by
                simp [hw]
            _ ≤ ∑ s : PureSearcher 2 1 1,
                  if simPlay s ⟨r, hnode⟩ then μ s else 0 := by
                refine Finset.single_le_sum
                  (f := fun s : PureSearcher 2 1 1 => if simPlay s ⟨r, hnode⟩ then μ s else 0)
                  (fun s _ => ?_) (Finset.mem_univ (searcherSingle 1))
                split_ifs
                · dsimp [μ]; split_ifs <;> norm_num
                · exact le_rfl

end DriveCurated.Batch231.DB983
