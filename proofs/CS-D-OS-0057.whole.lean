import Boundless.Problems.Curated.UnrelatedWeightedChairmanAssignment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-
A three-machine, sixteen-job certificate against Liu and Reis,
ITCS 2026 Conjecture 19 (arXiv:2511.18546v1, Conjecture 3).
The general conjecture was already disproved by Angus Muffatti.
See github.com/terrorproforma/maths, chairman-counterexample and
detector-chains/frontier_v2, for the prior disproof and 3 by 33 example.
Here a short construction and its formal proof give a lower bound
201/200 for every assignment, including off-support assignments.
Prepared with OpenAI Codex and Lean 4 for @liucy0417.
-/

open Boundless.Problems.Curated.UnrelatedWeightedChairmanAssignment
namespace ThreeRows
noncomputable section
open Finset
abbrev M := Fin 3
abbrev J := Fin 16

-- A, B, H in that order. Integers denote thousandths.
def triple (a b h : ℕ) (i : M) : ℝ :=
  (if i.val = 0 then (a : ℝ) else if i.val = 1 then (b : ℝ) else (h : ℝ)) / 1000

def share : ℕ → M → ℝ
  | 0 => triple 529 471 0
  | 1 => triple 690 0 310
  | 2 => triple 304 0 696
  | 3 => triple 625 0 375
  | 4 => triple 375 0 625
  | 5 | 6 => triple 500 0 500
  | 7 => triple 11 0 989
  | 8 => triple 0 736 264
  | 9 => triple 0 254 746
  | 10 => triple 0 695 305
  | 11 => triple 0 305 695
  | 12 => triple 0 625 375
  | 13 => triple 0 375 625
  | _ => triple 0 500 500

def weight : ℕ → M → ℝ
  | 0 => triple 1000 1000 1
  | 1 => triple 690 1 1000
  | 3 => triple 625 1 1000
  | 5 => triple 500 1 1000
  | 2 | 4 | 6 | 7 => triple 1000 1 1000
  | 8 => triple 1 736 1000
  | 10 => triple 1 695 1000
  | 12 => triple 1 625 1000
  | 14 => triple 1 500 1000
  | _ => triple 1 1000 1000

def x (i : M) (j : J) := share j.val i
def d (i : M) (j : J) := weight j.val i

set_option maxHeartbeats 3000000 in
lemma legal : IsFractionalAssignment x := by
  constructor
  · intro i j
    fin_cases j <;> fin_cases i <;> norm_num [x, share, triple]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ, x, share, triple]

set_option maxHeartbeats 3000000 in
lemma weights (i : M) (j : J) : 0 < d i j ∧ d i j ≤ 1 := by
  fin_cases j <;> fin_cases i <;> norm_num [d, weight, triple]

def E (s : J → M) (i : M) (n : ℕ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : J => j.val < n), d i j * (x i j - assignMatrix s i j)

lemma initial (s : J → M) (i : M) : E s i 0 = 0 := by simp [E]

lemma step (s : J → M) (i : M) (j : J) :
    E s i (j.val+1) = E s i j.val + d i j * (x i j - assignMatrix s i j) := by
  have h : univ.filter (fun k : J => k.val < j.val + 1) =
      insert j (univ.filter (fun k : J => k.val < j.val)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  unfold E
  rw [h, sum_insert (by simp), add_comm]

-- A path below the claimed bound cannot skip a row when its
-- error plus the next fractional contribution reaches the bound.
def Good (s : J → M) : Prop := ∀ j : J, ∀ i : M, |E s i (j.val+1)| < 201/200

lemma force {s : J → M} (g : Good s) (i : M) (j : J)
    (h : 201/200 ≤ E s i j.val + d i j*x i j) : s j = i := by
  by_contra hn
  have lt := (abs_lt.mp (g j i)).2
  rw [step, assignMatrix, ite_eq_right hn, sub_zero] at lt
  exact (not_lt.mpr h) lt

lemma pairStep {s : J → M} (g : Good s) (i : M) (ne : i ≠ 2) (j k : J)
    (adj : k.val = j.val+1) (a h a' h' : ℝ)
    (start : a ≤ E s i j.val ∧ h ≤ E s 2 j.val)
    (first : 201/200 ≤ a + d i j*x i j)
    (second : 201/200 ≤ h + d 2 j*x 2 j + d 2 k*x 2 k)
    (newA : a' ≤ a + d i j*(x i j-1) + d i k*x i k)
    (newH : h' ≤ h + d 2 j*x 2 j + d 2 k*(x 2 k-1)) :
    a' ≤ E s i (k.val+1) ∧ h' ≤ E s 2 (k.val+1) := by
  obtain ⟨ha,hh⟩ := start
  have sj := force g i j (by linarith only [ha,first])
  have sk := force g 2 k (by
    rw [adj, step, assignMatrix, sj, ite_eq_right ne, sub_zero]
    linarith only [hh,second])
  rw [step s i k, step s 2 k, adj, step s i j, step s 2 j]
  simp only [assignMatrix, sj, sk, ite_eq_left, ite_eq_right ne, ite_eq_right ne.symm, sub_zero]
  constructor
  · linarith only [ha,newA]
  · linarith only [hh,newH]

lemma quiet (s : J → M) (i : M) (j : J) (hx : x i j = 0) (hd : d i j = 1/1000) :
    E s i j.val - 1/1000 ≤ E s i (j.val+1) := by
  rw [step, hx, hd, assignMatrix]
  split <;> linarith

lemma firstA {s : J → M} (g : Good s) : s 0 = 0 := by
  by_contra hn
  have start : 529000/1000000 ≤ E s 0 1 ∧ -1/1000 ≤ E s 2 1 := by
    constructor
    · have k := step s 0 0
      rw [assignMatrix, ite_eq_right hn] at k
      norm_num [initial, x, d, share, weight, triple] at k
      linarith
    · have k := quiet s 2 0 (by norm_num [x, share, triple]) (by norm_num [d, weight, triple])
      norm_num [initial] at k
      linarith
  have u1 : 619100/1000000 ≤ E s 0 3 ∧ 5/1000 ≤ E s 2 3 := by
    refine pairStep g 0 (by decide) 1 2 (by rfl) (529000/1000000) ((-1)/1000)
      (619100/1000000) (5/1000) start ?_ ?_ ?_ ?_ <;>
      norm_num [x, d, share, weight, triple]
  have u3 : 759725/1000000 ≤ E s 0 5 ∧ 5/1000 ≤ E s 2 5 := by
    refine pairStep g 0 (by decide) 3 4 (by rfl) (619100/1000000) (5/1000)
      (759725/1000000) (5/1000) u1 ?_ ?_ ?_ ?_ <;>
      norm_num [x, d, share, weight, triple]
  have u5 : 1009725/1000000 ≤ E s 0 7 ∧ 5/1000 ≤ E s 2 7 := by
    refine pairStep g 0 (by decide) 5 6 (by rfl) (759725/1000000) (5/1000)
      (1009725/1000000) (5/1000) u3 ?_ ?_ ?_ ?_ <;>
      norm_num [x, d, share, weight, triple]
  have lim : E s 0 7 < 201/200 := (abs_lt.mp (g 6 0)).2
  linarith only [lim, u5.1]

-- The seven intervening jobs can lower B's error by at most 0.007.
lemma startB {s : J → M} (g : Good s) : 464000/1000000 ≤ E s 1 8 := by
  have h0 := step s 1 0
  rw [assignMatrix, firstA g, ite_eq_right (by decide : (0 : M) ≠ 1)] at h0
  norm_num [initial, x, d, weight, share, triple] at h0
  have h1 : E s 1 1 - 1/1000 ≤ E s 1 2 :=
    quiet s 1 1 (by norm_num [x, share, triple]) (by norm_num [d, weight, triple])
  have h2 : E s 1 2 - 1/1000 ≤ E s 1 3 :=
    quiet s 1 2 (by norm_num [x, share, triple]) (by norm_num [d, weight, triple])
  have h3 : E s 1 3 - 1/1000 ≤ E s 1 4 :=
    quiet s 1 3 (by norm_num [x, share, triple]) (by norm_num [d, weight, triple])
  have h4 : E s 1 4 - 1/1000 ≤ E s 1 5 :=
    quiet s 1 4 (by norm_num [x, share, triple]) (by norm_num [d, weight, triple])
  have h5 : E s 1 5 - 1/1000 ≤ E s 1 6 :=
    quiet s 1 5 (by norm_num [x, share, triple]) (by norm_num [d, weight, triple])
  have h6 : E s 1 6 - 1/1000 ≤ E s 1 7 :=
    quiet s 1 6 (by norm_num [x, share, triple]) (by norm_num [d, weight, triple])
  have h7 : E s 1 7 - 1/1000 ≤ E s 1 8 :=
    quiet s 1 7 (by norm_num [x, share, triple]) (by norm_num [d, weight, triple])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

lemma withCount {s : J → M} (j : J) {c : ℝ} (hc : ∃ n : ℕ, E s 2 j.val = c - (n : ℝ))
    (hd : d 2 j = 1) : ∃ n : ℕ, E s 2 (j.val+1) = c + x 2 j - (n : ℝ) := by
  obtain ⟨n,hn⟩ := hc
  rw [step, hd, hn, assignMatrix]
  split
  · refine ⟨n+1, ?_⟩
    push_cast
    linarith
  · exact ⟨n, by linarith⟩

-- The helper has total fractional load 3.995 after job eight.
-- Five or more assignments to H would give error at most -1.005.
lemma startH {s : J → M} (g : Good s) : -5/1000 ≤ E s 2 8 := by
  have h0 : ∃ n : ℕ, E s 2 1 = 0 - (n : ℝ) := by
    refine ⟨0, ?_⟩
    have k := step s 2 0
    rw [assignMatrix, firstA g, ite_eq_right (by decide : (0 : M) ≠ 2)] at k
    norm_num [initial, x, share, triple] at k
    simpa using k
  have h1 := withCount (s := s) 1 h0 (by norm_num [d, weight, triple])
  have h2 := withCount (s := s) 2 h1 (by norm_num [d, weight, triple])
  have h3 := withCount (s := s) 3 h2 (by norm_num [d, weight, triple])
  have h4 := withCount (s := s) 4 h3 (by norm_num [d, weight, triple])
  have h5 := withCount (s := s) 5 h4 (by norm_num [d, weight, triple])
  have h6 := withCount (s := s) 6 h5 (by norm_num [d, weight, triple])
  have h7 := withCount (s := s) 7 h6 (by norm_num [d, weight, triple])
  obtain ⟨n,hn⟩ := h7
  norm_num [x, share, triple] at hn
  have low : -(201/200 : ℝ) < E s 2 8 := (abs_lt.mp (g 7 2)).1
  have nlt : (n : ℝ) < 5 := by linarith only [low, hn]
  have nl : n < 5 := by exact_mod_cast nlt
  have n4 : (n : ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
  linarith only [hn, n4]

lemma impossible (s : J → M) : ¬Good s := by
  intro g
  have start := And.intro (startB g) (startH g)
  have u8 : 523696/1000000 ≤ E s 1 10 ∧ 5/1000 ≤ E s 2 10 := by
    refine pairStep g 1 (by decide) 8 9 (by rfl) (464000/1000000) ((-5)/1000)
      (523696/1000000) (5/1000) start ?_ ?_ ?_ ?_ <;>
      norm_num [x, d, share, weight, triple]
  have u10 : 616721/1000000 ≤ E s 1 12 ∧ 5/1000 ≤ E s 2 12 := by
    refine pairStep g 1 (by decide) 10 11 (by rfl) (523696/1000000) (5/1000)
      (616721/1000000) (5/1000) u8 ?_ ?_ ?_ ?_ <;>
      norm_num [x, d, share, weight, triple]
  have u12 : 757346/1000000 ≤ E s 1 14 ∧ 5/1000 ≤ E s 2 14 := by
    refine pairStep g 1 (by decide) 12 13 (by rfl) (616721/1000000) (5/1000)
      (757346/1000000) (5/1000) u10 ?_ ?_ ?_ ?_ <;>
      norm_num [x, d, share, weight, triple]
  have u14 : 1007346/1000000 ≤ E s 1 16 ∧ 5/1000 ≤ E s 2 16 := by
    refine pairStep g 1 (by decide) 14 15 (by rfl) (757346/1000000) (5/1000)
      (1007346/1000000) (5/1000) u12 ?_ ?_ ?_ ?_ <;>
      norm_num [x, d, share, weight, triple]
  have lim : E s 1 16 < 201/200 := (abs_lt.mp (g 15 1)).2
  linarith only [lim,u14.1]

lemma refute : ¬ Goal := by
  intro h
  obtain ⟨s,hs⟩ := h 3 16 (by decide) (by decide) d (fun i j => (weights i j).1) x legal
  have hd : maxWeight (by decide) (by decide) d ≤ 1 := by
    unfold maxWeight
    exact sup'_le _ _ (fun p _ => (weights p.1 p.2).2)
  apply impossible s
  intro j i
  have he : univ.filter (fun k : J => k.val < j.val+1) = univ.filter (fun k : J => k ≤ j) := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    change k.val < j.val+1 ↔ k.val ≤ j.val
    omega
  unfold E
  rw [he]
  exact lt_of_le_of_lt ((hs i j).trans hd) (by norm_num)

end
end ThreeRows

theorem BR.solution : ¬ (Boundless.Problems.Curated.UnrelatedWeightedChairmanAssignment.Goal) :=
  ThreeRows.refute

-- Export the same result under the repository's refutation entry point.
theorem BR.disproof : ¬ (Boundless.Problems.Curated.UnrelatedWeightedChairmanAssignment.Goal) :=
  BR.solution
