import Boundless.Problems.Curated.NoTreeConjectureForSwapEquilibriaUnderExtr
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/- ===== BranchArithmetic ===== -/

open scoped BigOperators

namespace TreeExtremeDestruction

/-- The opposite-end score is no greater than the new leaf score. -/
theorem leaf_not_unique (a b R Q : ℝ) (hR : a ≤ R) (hb : 0 ≤ b)
    (hQ : Q ≤ R^2) :
    (a+b)^2+Q ≤ a^2+(b+R)^2 := by
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hR)]

/-- A receiving branch root's score strictly decreases under migration into the branch. -/
theorem receiving_root_decreases (a b R y : ℝ) (ha : 0 < a)
    (hR : b ≤ R) (hy : y ≤ b-1) :
    (R+1)^2 + (y+a)^2 < (R+1+a)^2+y^2 := by
  have h : 0 < a*(R+1-y) := mul_pos ha (by linarith)
  nlinarith

/-- Degree two in a unique maximizer forces equal branch sizes. -/
theorem balanced_degree_two (a b childSq : ℝ)
    (hab : a ≤ b) (hInt : b = a ∨ a+1 ≤ b)
    (hSq : childSq ≤ (b-1)^2) (hUnique : a^2+b^2 < (a+1)^2+childSq) : a=b := by
  rcases hInt with h | h
  · linarith
  · nlinarith

theorem degree_two_reattach (b : ℝ) (h : 4 ≤ b) :
    (b+1)^2+1+(b-2)^2 < 2*b^2 := by nlinarith

/-- A branch square-sum never exceeds the square of its total size. -/
theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i)^2 ≤ (∑ i ∈ s, a i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hn := ha i (Finset.mem_insert_self _ _)
    have hsub : ∀ j ∈ s, 0 ≤ a j :=
      fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg hsub
    have hi' := ih hsub
    nlinarith [mul_nonneg hn hsum]

/-- A centroid's largest branch yields the sharp even-order upper bound. -/
theorem centroid_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (n : ℝ) (hn : 2 ≤ n) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ n/2)
    (hsum : ∑ i ∈ s, a i = n-1) :
    ∑ i ∈ s, (a i)^2 ≤ ((n-1)^2+1)/2 := by
  by_cases hsmall : ∀ i ∈ s, a i ≤ (n-1)/2
  · have h : ∑ i ∈ s, (a i)^2 ≤ ∑ i ∈ s, ((n-1)/2)*a i := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [mul_nonneg (ha i hi).1 (sub_nonneg.mpr (hsmall i hi))]
    rw [← Finset.mul_sum, hsum] at h
    nlinarith
  · push_neg at hsmall
    obtain ⟨i, hi, hlarge⟩ := hsmall
    have he := Finset.sum_erase_add s a hi
    have he' := Finset.sum_erase_add s (fun j => (a j)^2) hi
    have hs' : ∑ j ∈ s.erase i, (a j)^2 ≤ (∑ j ∈ s.erase i, a j)^2 :=
      sum_sq_le_sq_sum _ _ (fun j hj => (ha j (Finset.mem_of_mem_erase hj)).1)
    have hrest : ∑ j ∈ s.erase i, a j = n-1-a i := by linarith
    rw [hrest] at hs'
    have hle := (ha i hi).2
    have h0 : 0 ≤ (n/2-a i)*(a i-(n-2)/2) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- At a maximizer with at most two other branches, the relevance exceeds (n+1)/3. -/
theorem large_relevance (n t a b S : ℝ) (hn : 2 < n)
    (hsum : a+b=t-1) (hs : (n-t)^2+a^2+b^2 ≤ S)
    (hcent : S ≤ ((n-1)^2+1)/2) : (n+1)/3 < t := by
  by_contra! ht
  let L := (n+1)/3
  have h1 : 0 ≤ (L-t)*(2*n+1-3*(L+t)/2) := by
    apply mul_nonneg <;> dsimp [L] <;> linarith
  have h2 : (t-1)^2/2 ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
  have hd : (n-L)^2+(L-1)^2/2 ≤ (n-t)^2+(t-1)^2/2 := by
    nlinarith
  dsimp [L] at hd
  nlinarith

/-- Three separate branches each containing a distinct target-side are impossible. -/
theorem three_branches_impossible (n a b c : ℝ)
    (ha : (n+1)/3 < a) (hb : (n+1)/3 < b) (hc : (n+1)/3 < c)
    (hSum : a+b+c ≤ n-1) : False := by linarith

/-- Cheap branch selection when the two end branches are disjoint. -/
theorem cheap_branch_many (n m x y C sumMid : ℝ)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hx : x ≤ y) (hxy : x+y ≤ n-1)
    (hmid : (m-3)*x ≤ sumMid)
    (hcost : n-1+2*(n+1)/3+sumMid < m*C) : x<C := by
  by_contra! h
  have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m by linarith)
  nlinarith

theorem cheap_branch_two (n b relA relB C : ℝ)
    (hA : (n+1)/3 < relA) (hB : (n+1)/3 < relB)
    (hb : b=n-relA) (hC : 2*C=n-1+relB) : b<C := by linarith

/-- After migrating one child, every vertex on the destination path other than q
    has strictly greater score than the old local minimizer. -/
theorem internal_repair (A t z y S_B_p S_B_q : ℝ) (hA : t<A) (ht : 0≤t)
    (hz : 0<z) (hy : 0≤y) (hmin : S_B_q≤S_B_p) :
    A^2+S_B_q < A^2+S_B_p+2*t*y+2*(A-t)*z := by
  nlinarith [mul_nonneg ht hy, mul_pos (sub_pos.mpr hA) hz]

theorem off_path_repair (A z S_B_p S_B_q : ℝ) (hA : 0<A)
    (hz : 0<z) (hmin : S_B_q≤S_B_p) :
    A^2+S_B_q < A^2+S_B_p+2*A*z := by nlinarith [mul_pos hA hz]

theorem small_child (n A b t : ℝ) (hA : (n+1)/3<A)
    (hb : n=A+b) (ht : 2*t≤b-1) : t<A := by linarith

/-- Removing a strictly larger attack decreases the expected loss; no division needed. -/
theorem remove_unique_worst {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι)
    (loss : ι → ℝ) (h : q∈s) (hne : (s.erase q).Nonempty)
    (hstrict : ∀ x ∈ s.erase q, loss x < loss q) :
    (∑ x ∈ s.erase q, loss x)*(s.card : ℝ) <
      (∑ x ∈ s, loss x)*((s.erase q).card : ℝ) := by
  let k := ((s.erase q).card : ℝ)
  let S := ∑ x ∈ s.erase q, loss x
  have hlt : S < k * loss q := by
    dsimp [S,k]
    have h' : ∑ x ∈ s.erase q, loss x < ∑ _x ∈ s.erase q, loss q :=
      Finset.sum_lt_sum_of_nonempty hne hstrict
    simpa using h'
  have hcNat := Finset.card_erase_add_one h
  have hc : (s.card : ℝ)=k+1 := by dsimp [k]; exact_mod_cast hcNat.symm
  have hs : (∑ x ∈ s, loss x)=S+loss q := (Finset.sum_erase_add s loss h).symm
  rw [hc,hs]
  change S*(k+1)<(S+loss q)*k
  nlinarith

end TreeExtremeDestruction

/- ===== GraphBridge ===== -/

namespace TreeExtremeDestruction
open DriveCurated.Batch239.TC1216
namespace Cat
abbrev Graph (n : ℕ) := DriveCurated.Batch239.TC1216.SimpleGraph n
def toMath {n : ℕ} (G : Graph n) : _root_.SimpleGraph (Fin n) where
  Adj u v := G.adj u v = true
  symm := by
    constructor
    intro u v h
    simpa only [G.symm u v] using h
  loopless := by
    constructor
    intro u
    simp [G.loopless u]

def avoid {n : ℕ} (G : Graph n) (b : Fin n) : Graph n where
  adj := adjAvoiding G b
  symm u v := by simp only [adjAvoiding, G.symm u v]; ac_rfl
  loopless u := by simp [adjAvoiding, G.loopless]

theorem walk_reachSteps {n : ℕ} (G : Graph n) {u v : Fin n}
    (p : (toMath G).Walk u v) : reachSteps p.length G.adj u v = true := by
  induction p using _root_.SimpleGraph.Walk.concatRec with
  | Hnil => simp [reachSteps]
  | Hconcat p h ih =>
    rw [_root_.SimpleGraph.Walk.length_concat]
    simp only [reachSteps, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨_, List.mem_finRange _, ih, h⟩

theorem reachSteps_mono {n : ℕ} (adj : Fin n → Fin n → Bool) {u v : Fin n} {k l : ℕ}
    (hkl : k ≤ l) (h : reachSteps k adj u v = true) : reachSteps l adj u v = true := by
  induction hkl with
  | refl => exact h
  | step hle ih => simp [reachSteps, ih]

theorem reachable_iff_steps {n : ℕ} (G : Graph n) {k : ℕ} {u v : Fin n} :
    reachSteps k G.adj u v = true →
      (toMath G).Reachable u v := by
  induction k generalizing v with
  | zero =>
    simp only [reachSteps, decide_eq_true_eq]
    rintro rfl
    exact _root_.SimpleGraph.Reachable.refl _
  | succ k ih =>
    simp only [reachSteps, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    rintro (h | ⟨w, _, hw, hv⟩)
    · exact ih h
    · exact (ih hw).trans (_root_.SimpleGraph.Adj.reachable (show (toMath G).Adj w v from hv))

theorem reachSteps_exact {n : ℕ} (G : Graph n) (u v : Fin n) :
    reachSteps n G.adj u v = true ↔ (toMath G).Reachable u v := by
  refine ⟨reachable_iff_steps G, ?_⟩
  rintro ⟨p⟩
  classical
  let q := p.toPath
  have h : (q : (toMath G).Walk u v).length < Nat.card (Fin n) := q.isPath.length_lt_natCard
  rw [Nat.card_fin] at h
  exact reachSteps_mono G.adj h.le (walk_reachSteps G (q : (toMath G).Walk u v))

theorem connected_exact {n : ℕ} (hn : 0<n) (G : Graph n) :
    G.IsConnected ↔ (toMath G).Connected := by
  have hnE : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [DriveCurated.Batch239.TC1216.SimpleGraph.IsConnected, reachSteps_exact,
    _root_.SimpleGraph.connected_iff, _root_.SimpleGraph.Preconnected, hnE]

theorem reachWithout_exact {n : ℕ} (G : Graph n) (b u v : Fin n) :
    reachWithout G b u v = true ↔ u ≠ b ∧ v ≠ b ∧ (toMath (avoid G b)).Reachable u v := by
  rw [reachWithout, Bool.and_eq_true, Bool.and_eq_true]
  change ((!decide (u=b)) = true ∧ (!decide (v=b)) = true) ∧
      reachSteps n (avoid G b).adj u v = true ↔ _
  rw [reachSteps_exact]
  simp [and_assoc]

/-- The original model counts the destroyed vertex as isolated, and excludes the player. -/
theorem rel_self {n : ℕ} (G : Graph n) (b : Fin n) :
    rel G b b = n-1 := by
  simp only [rel, reachWithout, decide_true, Bool.not_true, Bool.false_and,
    Bool.not_false, Bool.and_true]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  have he : ((Finset.univ : Finset (Fin n)).filter (fun w => (!decide (w=b)) = true)) =
      Finset.univ.erase b := by
    ext w
    simp
  rw [he, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]

theorem rel_other {n : ℕ} (G : Graph n) (b v : Fin n) (hvb : v≠b) :
    rel G b v = n - ((Finset.univ : Finset (Fin n)).filter
      (fun w => reachWithout G b v w = true)).card := by
  unfold rel
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  have hs : reachWithout G b v v = true := by
    rw [reachWithout, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨by simp [hvb], by simp [hvb]⟩, ?_⟩
    exact (reachSteps_exact (avoid G b) v v).mpr (_root_.SimpleGraph.Reachable.refl _)
  have he : ((Finset.univ : Finset (Fin n)).filter
        (fun w => (!decide (w=v) && !reachWithout G b v w) = true)) =
      Finset.univ \ (Finset.univ.filter (fun w => reachWithout G b v w = true)) := by
    ext w
    by_cases hw : w=v
    · subst w; simp [hs]
    · simp [hw]
  rw [he, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin]

open scoped Sym2
theorem removeEdge_exact {n : ℕ} (G : Graph n) (a b : Fin n) :
    toMath (G.removeEdge a b) = (toMath G).deleteEdges {s(a,b)} := by
  ext u v
  change (!(decide (u=a) && decide (v=b) || decide (u=b) && decide (v=a)) && G.adj u v) = true ↔ _
  rw [_root_.SimpleGraph.deleteEdges_adj]
  change _ ↔ G.adj u v = true ∧ s(u,v) ∉ ({s(a,b)} : Set (Sym2 (Fin n)))
  simp [Bool.and_eq_true, Bool.or_eq_true, Prod.mk.injEq]
  tauto

theorem tree_exact {n : ℕ} (hn : 0<n) (G : Graph n) :
    G.IsTree ↔ (toMath G).IsTree := by
  rw [_root_.SimpleGraph.isTree_iff_minimal_connected]
  constructor
  · rintro ⟨hc, hmin⟩
    refine ⟨(connected_exact hn G).mp hc, ?_⟩
    intro H hH hle
    intro u v huv
    by_contra hab
    have hh : (toMath G).Adj u v := huv
    have hHle : H ≤ (toMath G).deleteEdges {s(u,v)} := by
      intro x y hxy
      rw [_root_.SimpleGraph.deleteEdges_adj]
      refine ⟨hle hxy, ?_⟩
      simp [Prod.mk.injEq]
      constructor
      · rintro rfl rfl; exact hab hxy
      · rintro rfl rfl; exact hab (hxy.symm)
    have hconn := hH.mono hHle
    rw [← removeEdge_exact] at hconn
    exact hmin u v hh ((connected_exact hn _).mpr hconn)
  · intro h
    refine ⟨(connected_exact hn G).mpr h.1, ?_⟩
    intro a b hab hc
    have hConn := (connected_exact hn _).mp hc
    rw [removeEdge_exact] at hConn
    have hGe := h.2 hConn (_root_.SimpleGraph.deleteEdges_le _)
    have hnot := hGe hab
    simpa using hnot

end Cat
end TreeExtremeDestruction

/- ===== ScoreBridge ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators
noncomputable section

/-- Cardinality of a connected component, on the entire original vertex set. -/
noncomputable def componentSize {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (c : H.ConnectedComponent) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => H.connectedComponentMk v=c)).card

theorem avoid_isolated {n : ℕ} (G : Graph n) (b : Fin n) :
    (toMath (avoid G b)).neighborSet b = ∅ := by
  ext w
  change adjAvoiding G b b w = true ↔ _
  simp [adjAvoiding]

theorem component_banned {n : ℕ} (G : Graph n) (b : Fin n) :
    componentSize (toMath (avoid G b)) ((toMath (avoid G b)).connectedComponentMk b)=1 := by
  classical
  unfold componentSize
  have h : ((Finset.univ : Finset (Fin n)).filter
      (fun v => (toMath (avoid G b)).connectedComponentMk v =
        (toMath (avoid G b)).connectedComponentMk b)) = {b} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      _root_.SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hr
      by_contra hne
      exact _root_.SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hne (avoid_isolated G b) hr
    · rintro rfl
      exact _root_.SimpleGraph.Reachable.refl _
  rw [h,Finset.card_singleton]

theorem rel_component {n : ℕ} (G : Graph n) (b v : Fin n) :
    rel G b v = n - componentSize (toMath (avoid G b)) ((toMath (avoid G b)).connectedComponentMk v) := by
  by_cases hvb : v=b
  · subst v
    rw [rel_self,component_banned]
  · rw [rel_other G b v hvb]
    classical
    unfold componentSize
    congr 1
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reachWithout_exact,
      _root_.SimpleGraph.ConnectedComponent.eq]
    rw [_root_.SimpleGraph.reachable_comm (u:=w) (v:=v)]
    constructor
    · tauto
    · intro hr
      refine ⟨hvb,?_,hr⟩
      intro hwb
      exact _root_.SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hvb (avoid_isolated G b) (hwb ▸ hr)

theorem componentSize_le {n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (c : H.ConnectedComponent) : componentSize H c≤n := by
  classical
  unfold componentSize
  simpa using Finset.card_filter_le (s:=(Finset.univ : Finset (Fin n))) (p:=fun v => H.connectedComponentMk v=c)

theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (a : ℕ) :
    l.foldl (fun k x => k+f x) a = a+(l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp [List.foldl_cons,ih,Nat.add_assoc]

theorem sep_sum {n : ℕ} (G : Graph n) (b : Fin n) :
    sep G b = ∑ v : Fin n, rel G b v := by
  unfold sep
  rw [foldl_add_eq_sum]
  simp [← List.sum_toFinset _ (List.nodup_finRange _)]

/-- The destroyed singleton is included, so total square score is 1 + S(b)
    in the paper proof. This definition uses only the catalogue graph. -/
noncomputable def totalScore {n : ℕ} (G : Graph n) (b : Fin n) :=
  ∑ v : Fin n, componentSize (toMath (avoid G b))
      ((toMath (avoid G b)).connectedComponentMk v)

theorem sep_score {n : ℕ} (G : Graph n) (b : Fin n) :
    sep G b + totalScore G b = n*n := by
  rw [sep_sum]
  unfold totalScore
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _v : Fin n, n := by
      apply Finset.sum_congr rfl
      intro v _
      rw [rel_component,Nat.sub_add_cancel (componentSize_le _ _)]
    _ = _ := by simp [Nat.mul_comm]

/-- Component grouping: the total score is exactly the sum of squared orders,
    including the singleton destroyed vertex. -/
theorem score_components {n : ℕ} (G : Graph n) (b : Fin n)
    [Fintype (toMath (avoid G b)).ConnectedComponent] :
    totalScore G b = ∑ c : (toMath (avoid G b)).ConnectedComponent,
        (componentSize (toMath (avoid G b)) c)^2 := by
  classical
  let H := toMath (avoid G b)
  let f := H.connectedComponentMk
  unfold totalScore
  have hh := Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) f
    (fun v => componentSize H (f v))
  rw [← hh]
  apply Finset.sum_congr rfl
  intro c _
  have h : (∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => f v=c), componentSize H (f v)) =
      ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => f v=c), componentSize H c := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [(Finset.mem_filter.mp hv).2]
  rw [h,Finset.sum_const]
  change (componentSize H c) • componentSize H c = componentSize H c ^ 2
  simp [nsmul_eq_mul,pow_two]

theorem foldMax_le {α : Type*} (l : List α) (f : α → ℕ) (z t : ℕ)
    (hz : z≤t) (hl : ∀ x∈l, f x≤t) :
    l.foldl (fun mx x => max mx (f x)) z≤t := by
  induction l generalizing z with
  | nil => exact hz
  | cons x l ih =>
    apply ih
    · exact max_le hz (hl _ (by simp))
    · intro y hy
      exact hl y (by simp [hy])

theorem le_foldMax {α : Type*} (l : List α) (f : α → ℕ) (z : ℕ) :
    z≤l.foldl (fun mx x => max mx (f x)) z := by
  induction l generalizing z with
  | nil => rfl
  | cons x l ih => exact (le_max_left _ _).trans (ih _)

theorem mem_le_foldMax {α : Type*} (l : List α) (f : α → ℕ) (z : ℕ) (x : α)
    (hx : x∈l) : f x≤l.foldl (fun mx x => max mx (f x)) z := by
  induction l generalizing z with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact (le_max_right _ _).trans (le_foldMax _ _ _)
    · exact ih _ h

theorem maxSep_mem_iff {n : ℕ} (G : Graph n) (u : Fin n) :
    u∈maxSepVerts G ↔ ∀ v : Fin n, totalScore G u≤totalScore G v := by
  have hh : ∀ v : Fin n, sep G v≤sepMax G := by
    intro v
    exact mem_le_foldMax _ _ _ _ (List.mem_finRange _)
  have hfold : ∀ t : ℕ, (∀ v : Fin n, sep G v≤t) → sepMax G≤t := by
    intro t h
    exact foldMax_le _ _ _ _ (Nat.zero_le _) (fun v _ => h v)
  simp only [maxSepVerts,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · intro h v
    have hu := sep_score G u
    have hv := sep_score G v
    have hh' := hh v
    omega
  · intro h
    have hv : ∀ v : Fin n, sep G v≤sep G u := by
      intro v
      have hu := sep_score G u
      have hv := sep_score G v
      have hh := h v
      omega
    exact le_antisymm (hh u) (hfold _ hv)

theorem maxSep_nodup {n : ℕ} (G : Graph n) : (maxSepVerts G).Nodup :=
  (List.nodup_finRange n).filter _

noncomputable def maxSet {n : ℕ} (G : Graph n) := (maxSepVerts G).toFinset

theorem maxSet_mem_iff {n : ℕ} (G : Graph n) (u : Fin n) :
    u∈maxSet G ↔ ∀ v : Fin n, totalScore G u≤totalScore G v := by
  rw [maxSet,List.mem_toFinset,maxSep_mem_iff]

theorem maxSet_nonempty {n : ℕ} (hn : 0<n) (G : Graph n) : (maxSet G).Nonempty := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (totalScore G) Finset.univ_nonempty
  exact ⟨u,(maxSet_mem_iff G u).mpr (fun v => hu v (Finset.mem_univ _))⟩

theorem costNum_sum {n : ℕ} (G : Graph n) (v : Fin n) :
    costNum G v = ∑ u ∈ maxSet G, rel G u v := by
  unfold costNum maxSet
  rw [foldl_add_eq_sum]
  simp [← List.sum_toFinset _ (maxSep_nodup G)]

theorem maxSepCount_card {n : ℕ} (G : Graph n) :
    maxSepCount G = (maxSet G).card := by
  unfold maxSepCount maxSet
  exact (List.toFinset_card_of_nodup (maxSep_nodup G)).symm

/-- Original comparison is the exact comparison of the expected losses. -/
noncomputable def cost {n : ℕ} (G : Graph n) (v : Fin n) : ℝ :=
  (∑ u∈maxSet G, (rel G u v : ℝ))/(maxSet G).card

theorem costLe_iff {n : ℕ} (hn : 0<n) (G G' : Graph n) (v : Fin n) :
    costLe G G' v ↔ cost G v ≤ cost G' v := by
  unfold costLe cost
  rw [costNum_sum,costNum_sum,maxSepCount_card,maxSepCount_card]
  have h1 : (0:ℝ)<(maxSet G).card := by exact_mod_cast Finset.card_pos.mpr (maxSet_nonempty hn G)
  have h2 : (0:ℝ)<(maxSet G').card := by exact_mod_cast Finset.card_pos.mpr (maxSet_nonempty hn G')
  rw [div_le_div_iff₀ h1 h2]
  exact_mod_cast Iff.rfl

end
end TreeExtremeDestruction.Cat

/- ===== BranchSets ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped Sym2 BigOperators
noncomputable section

theorem avoid_adj_iff {n : ℕ} (G : Graph n) (u x y : Fin n) :
    (toMath (avoid G u)).Adj x y ↔ x ≠ u ∧ y ≠ u ∧ (toMath G).Adj x y := by
  change adjAvoiding G u x y = true ↔ _
  simp [adjAvoiding, toMath, and_assoc]

theorem avoid_le {n : ℕ} (G : Graph n) (u : Fin n) :
    toMath (avoid G u) ≤ toMath G :=
  fun x y h => ((avoid_adj_iff G u x y).mp h).2.2

theorem avoid_reach_of_walk {n : ℕ} (G : Graph n) (u : Fin n)
    {x y : Fin n} (p : (toMath G).Walk x y) (hu : u ∉ p.support) :
    (toMath (avoid G u)).Reachable x y := by
  induction p with
  | nil => exact .refl _
  | @cons a b c hab p ih =>
    have ha : a ≠ u := by
      intro h; exact hu (by simp [h])
    have ht : u ∉ p.support := by
      intro h; exact hu (by simp [h])
    have hb : b ≠ u := by
      intro h; exact ht (h ▸ p.start_mem_support)
    exact ((avoid_adj_iff G u a b).mpr ⟨ha,hb,hab⟩).reachable.trans (ih ht)

/-- Adjacent branches are pairwise disconnected after destroying the root. -/
theorem distinct_neighbors_separated {n : ℕ} (G : Graph n)
    (hT : (toMath G).IsTree) {u a b : Fin n}
    (ha : (toMath G).Adj u a) (hb : (toMath G).Adj u b) (hne : a ≠ b) :
    ¬ (toMath (avoid G u)).Reachable a b := by
  intro hr
  let H := (toMath G).deleteEdges {s(u,b)}
  have hA : H.Adj u a := by
    apply _root_.SimpleGraph.deleteEdges_adj.mpr
    refine ⟨ha,?_⟩
    simp [Prod.mk.injEq, hne, hb.ne, ha.ne]
  have hle : toMath (avoid G u) ≤ H := by
    intro x y hh
    have h := (avoid_adj_iff G u x y).mp hh
    apply _root_.SimpleGraph.deleteEdges_adj.mpr
    refine ⟨h.2.2,?_⟩
    simp [Prod.mk.injEq, h.1, h.2.1]
  have hbridge := (_root_.SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hb
  exact hbridge (hA.reachable.trans (hr.mono hle))

/-- Every other vertex belongs to a branch rooted at a neighbor of the destroyed vertex. -/
theorem neighbor_branch_exists {n : ℕ} (G : Graph n) (hT : (toMath G).IsTree)
    (u v : Fin n) (hv : v ≠ u) :
    ∃ a, (toMath G).Adj u a ∧ (toMath (avoid G u)).Reachable a v := by
  obtain ⟨p,hp,_⟩ := hT.existsUnique_path u v
  cases p with
  | nil => exact (hv rfl).elim
  | @cons x y z h p =>
    have hh := (_root_.SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    exact ⟨y,h,avoid_reach_of_walk G u p hh.2⟩

def neighbors {n : ℕ} (G : Graph n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a => G.adj u a = true)

def branch {n : ℕ} (G : Graph n) (u a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => reachWithout G u a x = true)

theorem mem_neighbors {n : ℕ} (G : Graph n) (u a : Fin n) :
    a ∈ neighbors G u ↔ (toMath G).Adj u a := by
  simp [neighbors,toMath]

theorem mem_branch {n : ℕ} (G : Graph n) (u a x : Fin n) :
    x ∈ branch G u a ↔ a ≠ u ∧ x ≠ u ∧ (toMath (avoid G u)).Reachable a x := by
  simp [branch,reachWithout_exact]

theorem root_in_branch {n : ℕ} (G : Graph n) (u a : Fin n) (ha : a ≠ u) :
    a ∈ branch G u a :=
  (mem_branch G u a a).mpr ⟨ha,ha,.refl _⟩

theorem branch_disjoint {n : ℕ} (G : Graph n) (hT : (toMath G).IsTree) (u : Fin n)
    {a b : Fin n} (ha : a ∈ neighbors G u) (hb : b ∈ neighbors G u) (hne : a ≠ b) :
    Disjoint (branch G u a) (branch G u b) := by
  rw [Finset.disjoint_left]
  intro x hax hbx
  apply distinct_neighbors_separated G hT ((mem_neighbors _ _ _).mp ha) ((mem_neighbors _ _ _).mp hb) hne
  exact ((mem_branch _ _ _ _).mp hax).2.2.trans (((mem_branch _ _ _ _).mp hbx).2.2.symm)

theorem branches_cover {n : ℕ} (G : Graph n) (hT : (toMath G).IsTree) (u : Fin n) :
    (neighbors G u).biUnion (branch G u) = Finset.univ.erase u := by
  classical
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨a,ha,hx⟩
    exact ((mem_branch _ _ _ _).mp hx).2.1
  · intro hx
    obtain ⟨a,ha,hr⟩ := neighbor_branch_exists G hT u x hx
    exact ⟨a,(mem_neighbors _ _ _).mpr ha,(mem_branch _ _ _ _).mpr ⟨ha.ne.symm,hx,hr⟩⟩

theorem branches_sum {n : ℕ} (G : Graph n) (hT : (toMath G).IsTree) (u : Fin n) :
    ∑ a ∈ neighbors G u, (branch G u a).card = n-1 := by
  classical
  rw [← Finset.card_biUnion,branches_cover G hT u,Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ,Fintype.card_fin]
  intro a ha b hb hab
  exact branch_disjoint G hT u ha hb hab

theorem branch_card_component {n : ℕ} (G : Graph n) (u a : Fin n) (ha : a ≠ u) :
    (branch G u a).card = componentSize (toMath (avoid G u)) ((toMath (avoid G u)).connectedComponentMk a) := by
  classical
  unfold branch componentSize
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,reachWithout_exact,
    _root_.SimpleGraph.ConnectedComponent.eq]
  rw [_root_.SimpleGraph.reachable_comm (u:=x) (v:=a)]
  constructor
  · tauto
  · intro hr
    refine ⟨ha,?_,hr⟩
    intro hx
    exact _root_.SimpleGraph.not_reachable_of_neighborSet_right_eq_empty ha (avoid_isolated G u) (hx ▸ hr)

theorem branch_card_at_member {n : ℕ} (G : Graph n) {u a x : Fin n} (hx : x ∈ branch G u a) :
    componentSize (toMath (avoid G u)) ((toMath (avoid G u)).connectedComponentMk x) =
      (branch G u a).card := by
  have h := (mem_branch G u a x).mp hx
  rw [branch_card_component G u a h.1,
    (_root_.SimpleGraph.ConnectedComponent.eq.mpr h.2.2 : _)]
 
theorem rel_branch {n : ℕ} (G : Graph n) {u a x : Fin n} (hx : x ∈ branch G u a) :
    rel G u x = n - (branch G u a).card := by
  rw [rel_component,branch_card_at_member G hx]

/-- Exact original separation score, including the destroyed singleton. -/
theorem totalScore_branches {n : ℕ} (G : Graph n) (hT : (toMath G).IsTree) (u : Fin n) :
    totalScore G u = 1 + ∑ a ∈ neighbors G u, (branch G u a).card^2 := by
  classical
  let f := fun x : Fin n =>
    componentSize (toMath (avoid G u)) ((toMath (avoid G u)).connectedComponentMk x)
  have hu : f u = 1 := component_banned G u
  have hs := Finset.sum_erase_add (s:=(Finset.univ : Finset (Fin n))) f (Finset.mem_univ u)
  unfold totalScore
  change (∑ x : Fin n,f x) = _
  rw [← hs, hu, add_comm, ← branches_cover G hT u, Finset.sum_biUnion]
  · congr 1
    apply Finset.sum_congr rfl
    intro a ha
    calc
      (∑ x ∈ branch G u a,f x) = ∑ _x ∈ branch G u a, (branch G u a).card :=
        Finset.sum_congr rfl (fun x hx => branch_card_at_member G hx)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,pow_two]
  · intro a ha b hb hab
    exact branch_disjoint G hT u ha hb hab

end
end TreeExtremeDestruction.Cat

/- ===== JoinBridge ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped Sym2 BigOperators
noncomputable section

variable {n : ℕ}

/-- A destroyed vertex is isolated, without removing it from the universe. -/
def isolate (H : _root_.SimpleGraph (Fin n)) (p : Fin n) : _root_.SimpleGraph (Fin n) where
  Adj x y := x ≠ p ∧ y ≠ p ∧ H.Adj x y
  symm := by
    constructor
    intro x y h
    exact ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact H.loopless.irrefl x h.2.2

theorem isolate_le (H : _root_.SimpleGraph (Fin n)) (p : Fin n) :
    isolate H p ≤ H := fun _ _ h => h.2.2

theorem isolate_avoid (G : Graph n) (p : Fin n) :
    isolate (toMath G) p = toMath (avoid G p) := by
  ext x y
  exact (avoid_adj_iff G p x y).symm

theorem isolate_reach_of_not_reach (H : _root_.SimpleGraph (Fin n)) (p x y : Fin n)
    (hn : ¬ H.Reachable x p) (hxy : H.Reachable x y) : (isolate H p).Reachable x y := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => exact .refl _
  | @cons a b c h w ih =>
    have ha : a ≠ p := by intro he; exact hn (he ▸ _root_.SimpleGraph.Reachable.refl _)
    have hnB : ¬ H.Reachable b p := fun hr => hn (h.reachable.trans hr)
    have hb : b ≠ p := by intro he; exact hnB (he ▸ _root_.SimpleGraph.Reachable.refl _)
    exact (_root_.SimpleGraph.Adj.reachable
      (show (isolate H p).Adj a b from ⟨ha,hb,h⟩)).trans (ih hnB)

theorem reachable_add_edge_iff (H : _root_.SimpleGraph (Fin n)) (a b x y : Fin n) :
    (H ⊔ _root_.SimpleGraph.edge a b).Reachable x y ↔
      H.Reachable x y ∨ (H.Reachable x a ∧ H.Reachable b y) ∨
      (H.Reachable x b ∧ H.Reachable a y) := by
  let K := H ⊔ _root_.SimpleGraph.edge a b
  constructor
  · rintro ⟨p⟩
    induction p using _root_.SimpleGraph.Walk.concatRec with
    | Hnil => exact Or.inl (.refl _)
    | Hconcat p h ih =>
      change H.Adj _ _ ∨ (_root_.SimpleGraph.edge a b).Adj _ _ at h
      rcases h with h | h
      · rcases ih with ih | ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact Or.inl (ih.trans h.reachable)
        · exact Or.inr (Or.inl ⟨hx,hy.trans h.reachable⟩)
        · exact Or.inr (Or.inr ⟨hx,hy.trans h.reachable⟩)
      · rw [_root_.SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rcases ih with hx | ⟨hx,hy⟩ | ⟨hx,hy⟩
          · exact Or.inr (Or.inl ⟨hx,.refl _⟩)
          · exact Or.inr (Or.inl ⟨hx,.refl _⟩)
          · exact Or.inl hx
        · rcases ih with hx | ⟨hx,hy⟩ | ⟨hx,hy⟩
          · exact Or.inr (Or.inr ⟨hx,.refl _⟩)
          · exact Or.inl hx
          · exact Or.inr (Or.inr ⟨hx,.refl _⟩)
  · have hab : K.Reachable a b := by
      by_cases he : a=b
      · rw [he]
      · exact _root_.SimpleGraph.Adj.reachable
          (show K.Adj a b from Or.inr ((_root_.SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,he⟩))
    have hle : H ≤ K := le_sup_left
    rintro (h | ⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact h.mono hle
    · exact (hx.mono hle).trans (hab.trans (hy.mono hle))
    · exact (hx.mono hle).trans (hab.symm.trans (hy.mono hle))

noncomputable def compSet (H : _root_.SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun y => H.Reachable x y)

theorem mem_compSet (H : _root_.SimpleGraph (Fin n)) (x y : Fin n) :
    y ∈ compSet H x ↔ H.Reachable x y := by
  classical
  simp [compSet]

theorem compSet_eq (H : _root_.SimpleGraph (Fin n)) {x y : Fin n}
    (h : H.Reachable x y) : compSet H x = compSet H y := by
  classical
  ext z
  simp only [mem_compSet]
  exact ⟨fun hz => h.symm.trans hz,fun hz => h.trans hz⟩

theorem compSet_disjoint (H : _root_.SimpleGraph (Fin n)) {x y : Fin n}
    (h : ¬ H.Reachable x y) : Disjoint (compSet H x) (compSet H y) := by
  rw [Finset.disjoint_left]
  intro z hx hy
  exact h (((mem_compSet _ _ _).mp hx).trans ((mem_compSet _ _ _).mp hy).symm)

theorem compCard_eq (H : _root_.SimpleGraph (Fin n)) (x : Fin n) :
    (compSet H x).card = componentSize H (H.connectedComponentMk x) := by
  classical
  unfold compSet componentSize
  congr 1
  ext y
  simp [_root_.SimpleGraph.ConnectedComponent.eq,_root_.SimpleGraph.reachable_comm]

theorem compSet_join_in_left (H : _root_.SimpleGraph (Fin n)) (a b x : Fin n)
    (hx : H.Reachable x a) :
    compSet (H ⊔ _root_.SimpleGraph.edge a b) x = compSet H a ∪ compSet H b := by
  classical
  ext y
  simp only [mem_compSet, Finset.mem_union, reachable_add_edge_iff]
  constructor
  · rintro (h | ⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact Or.inl (hx.symm.trans h)
    · exact Or.inr h2
    · exact Or.inl h2
  · rintro (h | h)
    · exact Or.inl (hx.trans h)
    · exact Or.inr (Or.inl ⟨hx,h⟩)

theorem compSet_join_in_right (H : _root_.SimpleGraph (Fin n)) (a b x : Fin n)
    (hx : H.Reachable x b) :
    compSet (H ⊔ _root_.SimpleGraph.edge a b) x = compSet H a ∪ compSet H b := by
  classical
  ext y
  simp only [mem_compSet, Finset.mem_union, reachable_add_edge_iff]
  constructor
  · rintro (h | ⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact Or.inr (hx.symm.trans h)
    · exact Or.inr h2
    · exact Or.inl h2
  · rintro (h | h)
    · exact Or.inr (Or.inr ⟨hx,h⟩)
    · exact Or.inl (hx.trans h)

theorem compSet_join_outside (H : _root_.SimpleGraph (Fin n)) (a b x : Fin n)
    (ha : ¬ H.Reachable x a) (hb : ¬ H.Reachable x b) :
    compSet (H ⊔ _root_.SimpleGraph.edge a b) x = compSet H x := by
  classical
  ext y
  simp [mem_compSet, reachable_add_edge_iff,ha,hb]

noncomputable def squareScore (H : _root_.SimpleGraph (Fin n)) : ℕ :=
  ∑ x : Fin n, (compSet H x).card

theorem totalScore_squareScore (G : Graph n) (p : Fin n) :
    totalScore G p = squareScore (isolate (toMath G) p) := by
  rw [isolate_avoid]
  unfold totalScore squareScore
  exact Finset.sum_congr rfl (fun x _ => (compCard_eq _ x).symm)

/-- Adding a single edge between separate components increases the squared-component
score by twice the product of their sizes. -/
theorem squareScore_join (H : _root_.SimpleGraph (Fin n)) (a b : Fin n)
    (hab : ¬ H.Reachable a b) :
    squareScore (H ⊔ _root_.SimpleGraph.edge a b) =
      squareScore H + 2*(compSet H a).card*(compSet H b).card := by
  classical
  let A := compSet H a
  let B := compSet H b
  have hd : Disjoint A B := compSet_disjoint H hab
  have hcard := Finset.card_union_of_disjoint hd
  have hpoint : ∀ x : Fin n, (compSet (H ⊔ _root_.SimpleGraph.edge a b) x).card =
      (compSet H x).card + (if x ∈ A then B.card else 0) +
      (if x ∈ B then A.card else 0) := by
    intro x
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun h => Finset.disjoint_left.mp hd ha h
      have hr := ((mem_compSet H a x).mp ha).symm
      rw [compSet_join_in_left H a b x hr, compSet_eq H hr]
      simp only [ha,hb,if_true,if_false,add_zero]
      exact hcard
    · by_cases hb : x ∈ B
      · have hr := ((mem_compSet H b x).mp hb).symm
        rw [compSet_join_in_right H a b x hr,compSet_eq H hr]
        simp only [ha,hb,if_true,if_false,add_zero]
        change (A∪B).card = B.card + A.card
        rw [hcard, Nat.add_comm]
      · have hra : ¬H.Reachable x a := fun h => ha ((mem_compSet H a x).mpr h.symm)
        have hrb : ¬H.Reachable x b := fun h => hb ((mem_compSet H b x).mpr h.symm)
        rw [compSet_join_outside H a b x hra hrb]
        simp [ha,hb]
  unfold squareScore
  simp_rw [hpoint,Finset.sum_add_distrib]
  have hA : (∑ x : Fin n, if x∈A then B.card else 0) = A.card*B.card := by
    rw [← Finset.sum_filter]; simp
  have hB : (∑ x : Fin n, if x∈B then A.card else 0) = B.card*A.card := by
    rw [← Finset.sum_filter]; simp
  rw [hA,hB]
  ring

theorem isolate_join_of_ne (H : _root_.SimpleGraph (Fin n)) (p a b : Fin n)
    (ha : p≠a) (hb : p≠b) :
    isolate (H ⊔ _root_.SimpleGraph.edge a b) p =
      isolate H p ⊔ _root_.SimpleGraph.edge a b := by
  ext x y
  change (x≠p ∧ y≠p ∧ (H.Adj x y ∨ (_root_.SimpleGraph.edge a b).Adj x y)) ↔
    (x≠p ∧ y≠p ∧ H.Adj x y) ∨ (_root_.SimpleGraph.edge a b).Adj x y
  rw [_root_.SimpleGraph.edge_adj]
  constructor
  · rintro ⟨hx,hy,h|h⟩
    · exact Or.inl ⟨hx,hy,h⟩
    · exact Or.inr h
  · rintro (h|⟨⟨h1,h2⟩|⟨h1,h2⟩,hne⟩)
    · exact ⟨h.1,h.2.1,Or.inl h.2.2⟩
    · exact ⟨by simpa [h1] using ha.symm,by simpa [h2] using hb.symm,Or.inr ⟨Or.inl ⟨h1,h2⟩,hne⟩⟩
    · exact ⟨by simpa [h1] using hb.symm,by simpa [h2] using ha.symm,Or.inr ⟨Or.inr ⟨h1,h2⟩,hne⟩⟩

theorem isolate_join_of_eq (H : _root_.SimpleGraph (Fin n)) (p a b : Fin n)
    (hp : p=a ∨ p=b) :
    isolate (H ⊔ _root_.SimpleGraph.edge a b) p = isolate H p := by
  ext x y
  change (x≠p ∧ y≠p ∧ (H.Adj x y ∨ (_root_.SimpleGraph.edge a b).Adj x y)) ↔
    (x≠p ∧ y≠p ∧ H.Adj x y)
  rw [_root_.SimpleGraph.edge_adj]
  rcases hp with rfl | rfl <;> tauto

/-- Exact score contribution of a newly joined edge after destruction. -/
noncomputable def joinContribution (H : _root_.SimpleGraph (Fin n)) (p a b : Fin n) : ℕ :=
  if p=a ∨ p=b then 0 else
    2*(compSet (isolate H p) a).card*(compSet (isolate H p) b).card

theorem isolated_score_join (H : _root_.SimpleGraph (Fin n)) (p a b : Fin n)
    (hab : ¬H.Reachable a b) :
    squareScore (isolate (H ⊔ _root_.SimpleGraph.edge a b) p) =
      squareScore (isolate H p) + joinContribution H p a b := by
  by_cases hp : p=a ∨ p=b
  · rw [isolate_join_of_eq H p a b hp]
    simp [joinContribution,hp]
  · have ha : p≠a := fun h => hp (Or.inl h)
    have hb : p≠b := fun h => hp (Or.inr h)
    rw [isolate_join_of_ne H p a b ha hb]
    rw [squareScore_join _ _ _ (fun h => hab (h.mono (isolate_le H p)))]
    simp [joinContribution,hp]

theorem toMath_swap (G : Graph n) (a b c : Fin n) :
    toMath (G.swap a b c) = toMath (G.removeEdge a b) ⊔ _root_.SimpleGraph.edge a c := by
  ext u v
  by_cases huv : u=v
  · subst v; simp
  · change (!(decide (u=v)) &&
        ((decide (u=a) && decide (v=c) || decide (u=c) && decide (v=a)) ||
          (!(decide (u=a) && decide (v=b) || decide (u=b) && decide (v=a)) && G.adj u v))) = true ↔ _
    rw [_root_.SimpleGraph.sup_adj,_root_.SimpleGraph.edge_adj]
    change _ ↔ (!(decide (u=a) && decide (v=b) || decide (u=b) && decide (v=a)) && G.adj u v) = true ∨ _
    simp [huv]
    tauto

theorem toMath_remove_join_original (G : Graph n) (a b : Fin n)
    (hab : G.adj a b = true) :
    toMath G = toMath (G.removeEdge a b) ⊔ _root_.SimpleGraph.edge a b := by
  ext x y
  rw [_root_.SimpleGraph.sup_adj,_root_.SimpleGraph.edge_adj,removeEdge_exact,_root_.SimpleGraph.deleteEdges_adj]
  constructor
  · intro h
    by_cases he : s(x,y) = s(a,b)
    · right
      simp [Prod.mk.injEq] at he
      exact ⟨he,h.ne⟩
    · exact Or.inl ⟨h,by simpa using he⟩
  · rintro (h|⟨⟨h1,h2⟩|⟨h1,h2⟩,_⟩)
    · exact h.1
    · simpa [h1,h2] using (show (toMath G).Adj a b from hab)
    · rw [h1,h2]
      exact (show (toMath G).Adj a b from hab).symm

/-- Cutting a tree edge and reconnecting its detached side to another point in
the opposite component is a legal connected swap. -/
theorem swap_connected (G : Graph n) (hT : (toMath G).IsTree) (a b c : Fin n)
    (hab : G.adj a b = true)
    (hbc : (toMath (G.removeEdge a b)).Reachable b c) :
    (toMath (G.swap a b c)).Connected := by
  let H := toMath (G.removeEdge a b)
  have ha : ¬H.Reachable a b := by
    unfold H
    rw [removeEdge_exact]
    exact (_root_.SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic)
      (show (toMath G).Adj a b from hab)
  have hsides : ∀ x : Fin n, H.Reachable a x ∨ H.Reachable b x := by
    intro x
    have hx := hT.connected a x
    rw [toMath_remove_join_original G a b hab] at hx
    rcases (reachable_add_edge_iff H a b a x).mp hx with h | ⟨_,h⟩ | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (ha h)
  rw [toMath_swap]
  letI : Nonempty (Fin n) := ⟨a⟩
  apply _root_.SimpleGraph.Connected.mk
  intro x y
  apply (reachable_add_edge_iff H a c x y).mpr
  rcases hsides x with hx|hx <;> rcases hsides y with hy|hy
  · exact Or.inl (hx.symm.trans hy)
  · exact Or.inr (Or.inl ⟨hx.symm,hbc.symm.trans hy⟩)
  · exact Or.inr (Or.inr ⟨hx.symm.trans hbc,hy⟩)
  · exact Or.inl (hx.symm.trans hy)

/-- Exact score bridge for arbitrary tree-edge migration. The only changing
contribution is replacement of the attached component after destruction. -/
theorem swap_score_formula (G : Graph n) (hT : (toMath G).IsTree) (a b c p : Fin n)
    (hab : G.adj a b = true)
    (hbc : (toMath (G.removeEdge a b)).Reachable b c) :
    let H := toMath (G.removeEdge a b)
    totalScore (G.swap a b c) p + joinContribution H p a b =
      totalScore G p + joinContribution H p a c := by
  dsimp
  let H := toMath (G.removeEdge a b)
  have hn : ¬H.Reachable a b := by
    unfold H
    rw [removeEdge_exact]
    exact (_root_.SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic)
      (show (toMath G).Adj a b from hab)
  have hn' : ¬H.Reachable a c := fun h => hn (h.trans hbc.symm)
  rw [totalScore_squareScore,totalScore_squareScore,toMath_swap,toMath_remove_join_original G a b hab,
      isolated_score_join H p a c hn',isolated_score_join H p a b hn]
  dsimp [H]
  omega

end
end TreeExtremeDestruction.Cat

/- ===== CutSides ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped Sym2 BigOperators
noncomputable section
variable {n : ℕ}

abbrev cut (G : Graph n) (a b : Fin n) := toMath (G.removeEdge a b)

theorem cut_separates (G : Graph n) (hT : (toMath G).IsTree) (a b : Fin n)
    (hab : G.adj a b = true) : ¬ (cut G a b).Reachable a b := by
  unfold cut
  rw [removeEdge_exact]
  exact (_root_.SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic)
    (show (toMath G).Adj a b from hab)

theorem cut_covers (G : Graph n) (hT : (toMath G).IsTree) (a b : Fin n)
    (hab : G.adj a b = true) (x : Fin n) :
    (cut G a b).Reachable a x ∨ (cut G a b).Reachable b x := by
  have h := hT.connected a x
  rw [toMath_remove_join_original G a b hab] at h
  rcases (reachable_add_edge_iff (cut G a b) a b a x).mp h with h|⟨_,h⟩|⟨h,_⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (cut_separates G hT a b hab h)

theorem cut_symm (G : Graph n) (a b : Fin n) : cut G a b = cut G b a := by
  unfold cut
  rw [removeEdge_exact,removeEdge_exact,Sym2.eq_swap]

theorem cut_avoid_le (G : Graph n) (a b : Fin n) :
    toMath (avoid G a) ≤ cut G a b := by
  intro x y h
  have hh := (avoid_adj_iff G a x y).mp h
  unfold cut
  rw [removeEdge_exact,_root_.SimpleGraph.deleteEdges_adj]
  refine ⟨hh.2.2,?_⟩
  simp [Prod.mk.injEq,hh.1,hh.2.1]

/-- The component isolated by an edge cut is exactly the branch at its
other endpoint in the original tree. -/
theorem branch_eq_cut (G : Graph n) (hT : (toMath G).IsTree) (u a : Fin n)
    (ha : G.adj u a = true) :
    branch G u a = compSet (cut G u a) a := by
  classical
  have han : a≠u := (show (toMath G).Adj u a from ha).ne.symm
  have hn : ¬(cut G u a).Reachable a u :=
    fun h => cut_separates G hT u a ha h.symm
  ext v
  rw [mem_branch,mem_compSet]
  constructor
  · intro h
    exact h.2.2.mono (cut_avoid_le G u a)
  · intro h
    have hv : v≠u := fun he => hn (he ▸ h)
    have h' := isolate_reach_of_not_reach (cut G u a) u a v hn h
    refine ⟨han,hv,h'.mono ?_⟩
    intro x y hh
    apply (avoid_adj_iff G u x y).mpr
    exact ⟨hh.1,hh.2.1,(show cut G u a ≤ toMath G from by unfold cut; rw [removeEdge_exact]; exact _root_.SimpleGraph.deleteEdges_le _) hh.2.2⟩

theorem branches_opposite_disjoint (G : Graph n) (hT : (toMath G).IsTree)
    (u a : Fin n) (ha : G.adj u a = true) :
    Disjoint (branch G u a) (branch G a u) := by
  have ha' : G.adj a u=true := by rwa [G.symm]
  rw [branch_eq_cut G hT u a ha,branch_eq_cut G hT a u ha',← cut_symm G u a]
  exact compSet_disjoint _ (fun hr => cut_separates G hT u a ha hr.symm)

theorem branches_opposite_cover (G : Graph n) (hT : (toMath G).IsTree)
    (u a : Fin n) (ha : G.adj u a = true) :
    branch G u a ∪ branch G a u = Finset.univ := by
  classical
  have ha' : G.adj a u=true := by rwa [G.symm]
  rw [branch_eq_cut G hT u a ha,branch_eq_cut G hT a u ha',← cut_symm G u a]
  ext x
  simp only [Finset.mem_union,Finset.mem_univ,mem_compSet,iff_true]
  exact (cut_covers G hT u a ha x).symm

theorem opposite_branch_sum (G : Graph n) (hT : (toMath G).IsTree)
    (u a : Fin n) (ha : G.adj u a = true) :
    (branch G u a).card + (branch G a u).card=n := by
  rw [← Finset.card_union_of_disjoint (branches_opposite_disjoint G hT u a ha),
    branches_opposite_cover G hT u a ha,Finset.card_univ,Fintype.card_fin]

/-- When an isolated vertex is outside an existing component, the component is
unchanged (not just its cardinality). -/
theorem compSet_isolate_outside (H : _root_.SimpleGraph (Fin n)) (p x : Fin n)
    (hp : ¬ H.Reachable x p) : compSet (isolate H p) x = compSet H x := by
  classical
  ext y
  rw [mem_compSet,mem_compSet]
  exact ⟨fun h => h.mono (isolate_le _ _),isolate_reach_of_not_reach H p x y hp⟩

theorem cut_migrate_valid (G : Graph n) (hT : (toMath G).IsTree)
    (a b c : Fin n) (hab : G.adj a b = true) (hc : c ∈ branch G a b)
    (hcb : c≠b) :
    G.adj a c = false ∧ a≠c ∧ (G.swap a b c).IsConnected := by
  have hconn : (cut G a b).Reachable b c := by
    rw [branch_eq_cut G hT a b hab] at hc
    exact (mem_compSet _ _ _).mp hc
  have hn := cut_separates G hT a b hab
  have hac : a≠c := by intro he; rw [←he] at hconn; exact hn hconn.symm
  have hno : G.adj a c = false := by
    by_contra h
    have ha : (toMath G).Adj a c := by change G.adj a c=true; cases hh : G.adj a c <;> simp_all
    have hcut : (cut G a b).Adj a c := by
      unfold cut
      rw [removeEdge_exact,_root_.SimpleGraph.deleteEdges_adj]
      refine ⟨ha,?_⟩
      simp [Prod.mk.injEq,hcb,(show (toMath G).Adj a b from hab).ne]
    exact hn (hcut.reachable.trans hconn.symm)
  exact ⟨hno,hac,(connected_exact (by omega : 0<n) _).mpr (swap_connected G hT a b c hab hconn)⟩

/-- The removed edge separates the graph. If the destroyed vertex is on the
moving side, relocating the attachment leaves its separation score unchanged. -/
theorem swap_score_moving_side (G : Graph n) (hT : (toMath G).IsTree)
    (a b c p : Fin n) (hab : G.adj a b=true) (hc : c∈branch G a b)
    (hp : p∈branch G b a) :
    totalScore (G.swap a b c) p = totalScore G p := by
  have hbc : (cut G a b).Reachable b c := by
    rw [branch_eq_cut G hT a b hab] at hc
    exact (mem_compSet _ _ _).mp hc
  have hab' : G.adj b a=true := by rwa [G.symm]
  have hap : (cut G a b).Reachable a p := by
    rw [branch_eq_cut G hT b a hab',← cut_symm G a b] at hp
    exact (mem_compSet _ _ _).mp hp
  have hn := cut_separates G hT a b hab
  have hpb : ¬ (cut G a b).Reachable b p := fun h => hn (hap.trans h.symm)
  have hpc : ¬ (cut G a b).Reachable c p := fun h => hpb (hbc.trans h)
  have hform := swap_score_formula G hT a b c p hab hbc
  have hcontrib : joinContribution (cut G a b) p a b = joinContribution (cut G a b) p a c := by
    by_cases hea : p=a
    · simp [joinContribution,hea]
    · have heb : p≠b := fun he => hpb (he.symm ▸ _root_.SimpleGraph.Reachable.refl b)
      have hec : p≠c := fun he => hpc (he.symm ▸ _root_.SimpleGraph.Reachable.refl c)
      simp [joinContribution,hea,heb,hec,compSet_isolate_outside _ _ _ hpb,
        compSet_isolate_outside _ _ _ hpc,compSet_eq _ hbc]
  change totalScore (G.swap a b c) p + joinContribution (cut G a b) p a b =
      totalScore G p + joinContribution (cut G a b) p a c at hform
  omega

/-- Reattachment affects scores only where the old and new endpoints become
disconnected after destruction (or one of them is destroyed). -/
theorem swap_score_unchanged_if_endpoints_reach (G : Graph n) (hT : (toMath G).IsTree)
    (a b c p : Fin n) (hab : G.adj a b=true)
    (hbc : (cut G a b).Reachable b c) (hpb : p≠b) (hpc : p≠c)
    (h : (isolate (cut G a b) p).Reachable b c) :
    totalScore (G.swap a b c) p = totalScore G p := by
  have hform := swap_score_formula G hT a b c p hab hbc
  have hcontrib : joinContribution (cut G a b) p a b = joinContribution (cut G a b) p a c := by
    by_cases hea : p=a
    · simp [joinContribution,hea]
    · simp [joinContribution,hea,hpb,hpc,compSet_eq _ h]
  change totalScore (G.swap a b c) p + joinContribution (cut G a b) p a b =
      totalScore G p + joinContribution (cut G a b) p a c at hform
  omega

end
end TreeExtremeDestruction.Cat

/- ===== MigrationFacts ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped Sym2 BigOperators
noncomputable section
variable {n : ℕ}

theorem cut_le (G : Graph n) (a b : Fin n) : cut G a b  ≤  toMath G := by
  unfold cut
  rw [removeEdge_exact]
  exact _root_.SimpleGraph.deleteEdges_le _

theorem cut_adj_of_other (G : Graph n) {u a c : Fin n}
    (hc : (toMath G).Adj u c) (hca : c≠a) (hua : u≠a) :
    (cut G u a).Adj u c := by
  unfold cut
  rw [removeEdge_exact,_root_.SimpleGraph.deleteEdges_adj]
  refine ⟨hc,?_⟩
  simp [Prod.mk.injEq,hca,hua]

/-- Killing a vertex outside a branch does not break the path from the root
into that branch, even after a distinct branch edge is cut. -/
theorem reach_other_branch_after_cut (G : Graph n) (u a c p x : Fin n)
    (ha : (toMath G).Adj u a) (hc : (toMath G).Adj u c) (hca : c≠a)
    (hxp : x∈branch G u c) (hpu : p≠u) (hp : p∉branch G u c) :
    (isolate (cut G u a) p).Reachable u x := by
  have hpc : p≠c := by
    intro he
    apply hp
    rw [he]
    exact root_in_branch G u c hc.ne.symm
  let H0 := toMath (avoid G u)
  have hcx : H0.Reachable c x := ((mem_branch G u c x).mp hxp).2.2
  have hn : ¬H0.Reachable c p := fun h =>
    hp ((mem_branch G u c p).mpr ⟨hc.ne.symm,hpu,h⟩)
  have hr := isolate_reach_of_not_reach H0 p c x hn hcx
  have hle : isolate H0 p  ≤  isolate (cut G u a) p :=
    fun _ _ h => ⟨h.1,h.2.1,cut_avoid_le G u a h.2.2⟩
  have he : (isolate (cut G u a) p).Adj u c :=
    ⟨hpu.symm,hpc.symm,cut_adj_of_other G hc hca ha.ne⟩
  exact he.reachable.trans (hr.mono hle)

def exterior (G : Graph n) (u a b : Fin n) : Finset (Fin n) :=
  Finset.univ \ (branch G u a ∪ branch G u b)

theorem mem_exterior (G : Graph n) (u a b x : Fin n) :
    x∈exterior G u a b ↔ x∉branch G u a ∧ x∉branch G u b := by
  classical
  simp [exterior,not_or]

theorem exterior_card (G : Graph n) (hT : (toMath G).IsTree) (u a b : Fin n)
    (ha : a∈neighbors G u) (hb : b∈neighbors G u) (hne : a≠b) :
    (exterior G u a b).card = n-((branch G u a).card+(branch G u b).card) := by
  classical
  unfold exterior
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint (branch_disjoint G hT u ha hb hne),
    Finset.card_univ,Fintype.card_fin]

theorem exterior_reachable (G : Graph n) (hT : (toMath G).IsTree)
    (u a b p x : Fin n) (ha : a∈neighbors G u) (hb : b∈neighbors G u)
    (hne : a≠b) (hp : p∈branch G u a ∪ branch G u b)
    (hx : x∈exterior G u a b) :
    (isolate (cut G u a) p).Reachable u x := by
  classical
  have hpu : p≠u := by
    rcases Finset.mem_union.mp hp with h|h
    · exact ((mem_branch _ _ _ _).mp h).2.1
    · exact ((mem_branch _ _ _ _).mp h).2.1
  by_cases hxu : x=u
  · rw [hxu]
  · obtain ⟨c,hc,hreach⟩ := neighbor_branch_exists G hT u x hxu
    have hxc : x∈branch G u c := (mem_branch _ _ _ _).mpr ⟨hc.ne.symm,hxu,hreach⟩
    have hca : c≠a := fun he => ((mem_exterior _ _ _ _ _).mp hx).1 (he ▸ hxc)
    have hcb : c≠b := fun he => ((mem_exterior _ _ _ _ _).mp hx).2 (he ▸ hxc)
    have hnpc : p∉branch G u c := by
      intro hpc
      rcases Finset.mem_union.mp hp with hp|hp
      · exact Finset.disjoint_left.mp (branch_disjoint G hT u ha ((mem_neighbors _ _ _).mpr hc) hca.symm) hp hpc
      · exact Finset.disjoint_left.mp (branch_disjoint G hT u hb ((mem_neighbors _ _ _).mpr hc) hcb.symm) hp hpc
    exact reach_other_branch_after_cut G u a c p x ((mem_neighbors _ _ _).mp ha) hc hca hxc hpu hnpc

theorem isolate_graph_mono {H K : _root_.SimpleGraph (Fin n)} (h : H ≤ K) (p : Fin n) :
    isolate H p ≤ isolate K p := fun x y hxy => ⟨hxy.1,hxy.2.1,h hxy.2.2⟩

theorem compSet_mono {H K : _root_.SimpleGraph (Fin n)} (h : H ≤ K) (x : Fin n) :
    compSet H x⊆compSet K x :=
  fun y hy => (mem_compSet K x y).mpr (((mem_compSet H x y).mp hy).mono h)

theorem rel_compSet (G : Graph n) (p x : Fin n) :
    rel G p x=n-(compSet (isolate (toMath G) p) x).card := by
  rw [isolate_avoid,compCard_eq,rel_component]

/-- A surviving component of size s contributes s², in addition to the
destroyed singleton, to the exact square score. -/
theorem totalScore_component_lower (G : Graph n) (p u : Fin n) (hpu : p≠u) :
    1+(compSet (isolate (toMath G) p) u).card^2 ≤  totalScore G p := by
  classical
  let H := isolate (toMath G) p
  let C := compSet H u
  have hpnot : p∉ C := by
    intro hm
    have hr := (mem_compSet H u p).mp hm
    change (isolate (toMath G) p).Reachable u p at hr
    rw [isolate_avoid] at hr
    exact _root_.SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hpu.symm (avoid_isolated G p) hr
  have hpc : (compSet H p).card=1 := by
    change (compSet (isolate (toMath G) p) p).card=1
    rw [isolate_avoid,compCard_eq,component_banned]
  rw [totalScore_squareScore]
  change 1+C.card^2  ≤  squareScore H
  unfold squareScore
  calc
    _ = ∑ x∈insert p C, (compSet H x).card := by
      rw [Finset.sum_insert hpnot,hpc]
      congr 1
      symm
      calc
        (∑ x∈C, (compSet H x).card) = ∑ _x∈C, C.card := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [compSet_eq H ((mem_compSet H u x).mp hx).symm]
        _=C.card^2 := by simp [pow_two]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem exterior_score_lower (G : Graph n) (hT : (toMath G).IsTree)
    (u a b p : Fin n) (ha : a∈neighbors G u) (hb : b∈neighbors G u)
    (hne : a≠b) (hp : p∈branch G u a ∪ branch G u b) :
    1+(exterior G u a b).card^2 ≤ totalScore G p ∧
      1+(exterior G u a b).card^2 ≤ totalScore (G.swap a u b) p := by
  classical
  have hpu : p≠u := by
    rcases Finset.mem_union.mp hp with h|h
    · exact ((mem_branch _ _ _ _).mp h).2.1
    · exact ((mem_branch _ _ _ _).mp h).2.1
  have he : exterior G u a b⊆ compSet (isolate (cut G u a) p) u :=
    fun x hx => (mem_compSet _ _ _).mpr (exterior_reachable G hT u a b p x ha hb hne hp hx)
  have hle : cut G u a  ≤  toMath (G.swap a u b) := by
    rw [cut_symm G u a,toMath_swap]
    exact le_sup_left
  constructor
  · have hcard := Finset.card_le_card (he.trans (compSet_mono (isolate_graph_mono (cut_le G u a) p) u))
    exact (Nat.add_le_add_left (Nat.pow_le_pow_left hcard 2) 1).trans (totalScore_component_lower G p u hpu)
  · have hcard := Finset.card_le_card (he.trans (compSet_mono (isolate_graph_mono hle p) u))
    exact (Nat.add_le_add_left (Nat.pow_le_pow_left hcard 2) 1).trans (totalScore_component_lower (G.swap a u b) p u hpu)

theorem isolate_cut_at_endpoint (G : Graph n) (u a : Fin n) :
    isolate (cut G a u) u = isolate (toMath G) u := by
  ext x y
  change (x≠u ∧ y≠u ∧ (cut G a u).Adj x y) ↔ x≠u ∧ y≠u ∧ (toMath G).Adj x y
  unfold cut
  rw [removeEdge_exact,_root_.SimpleGraph.deleteEdges_adj]
  constructor
  · tauto
  · rintro ⟨hx,hy,h⟩
    refine ⟨hx,hy,h,?_⟩
    simp [Prod.mk.injEq,hx,hy]

theorem swap_root_score (G : Graph n) (hT : (toMath G).IsTree) (u a b : Fin n)
    (ha : a∈neighbors G u) (hb : b∈neighbors G u) (hne : a≠b) :
    totalScore (G.swap a u b) u =
      totalScore G u + 2*(branch G u a).card*(branch G u b).card := by
  have hAu := ((mem_neighbors _ _ _).mp ha).symm
  have hBu := (mem_neighbors _ _ _).mp hb
  have hbc : (cut G a u).Reachable u b := by
    rw [←cut_symm G u a]
    exact (cut_adj_of_other G hBu hne.symm ((mem_neighbors _ _ _).mp ha).ne).reachable
  have hf := swap_score_formula G hT a u b u hAu hbc
  change totalScore (G.swap a u b) u + joinContribution (cut G a u) u a u =
    totalScore G u + joinContribution (cut G a u) u a b at hf
  have hfa : (compSet (isolate (cut G a u) u) a).card=(branch G u a).card := by
    rw [isolate_cut_at_endpoint,isolate_avoid,compCard_eq,branch_card_component G u a hAu.ne]
  have hfb : (compSet (isolate (cut G a u) u) b).card=(branch G u b).card := by
    rw [isolate_cut_at_endpoint,isolate_avoid,compCard_eq,branch_card_component G u b hBu.ne.symm]
  simpa [joinContribution,hAu.ne.symm,hBu.ne,hfa,hfb] using hf

theorem swap_rel_mover_eq (G : Graph n) (hT : (toMath G).IsTree) (u a b p : Fin n)
    (hab : G.adj a u=true) (hbc : (cut G a u).Reachable u b)
    (hpa : p≠a) (hpu : p≠u) (hpb : p≠b)
    (h : (isolate (cut G a u) p).Reachable u b) :
    rel (G.swap a u b) p a=rel G p a := by
  rw [rel_compSet,rel_compSet,toMath_swap,toMath_remove_join_original G a u hab,
    isolate_join_of_ne _ _ _ _ hpa hpb,isolate_join_of_ne _ _ _ _ hpa hpu]
  rw [compSet_join_in_left _ a b a (.refl _),compSet_join_in_left _ a u a (.refl _),
    compSet_eq _ h]

theorem mover_rel_strict (G : Graph n) (hT : (toMath G).IsTree) (u a p : Fin n)
    (ha : G.adj u a=true) (hp : p∉branch G u a) (hpu : p≠u) :
    rel G p a < n-(branch G u a).card := by
  classical
  have hAu : G.adj a u=true := (show (toMath G).Adj u a from ha).symm
  have hpa : p≠a := by
    intro he
    apply hp
    rw [he]
    exact root_in_branch G u a (show (toMath G).Adj u a from ha).ne.symm
  let H := cut G a u
  have hn : ¬H.Reachable a p := by
    intro h
    apply hp
    rw [branch_eq_cut G hT u a ha,←cut_symm G a u,mem_compSet]
    exact h
  have hA : compSet H a=branch G u a := by
    rw [branch_eq_cut G hT u a ha,←cut_symm G a u]
  have hn' := cut_separates G hT a u hAu
  have hd : Disjoint (compSet (isolate H p) a) (compSet (isolate H p) u) :=
    compSet_disjoint _ (fun hr => hn' (hr.mono (isolate_le _ _)))
  have hs : (compSet (isolate H p) u).Nonempty := ⟨u,(mem_compSet _ _ _).mpr (.refl _)⟩
  have hsize := Finset.card_pos.mpr hs
  have hcomp : (compSet (isolate (toMath G) p) a).card =
      (branch G u a).card + (compSet (isolate H p) u).card := by
    rw [toMath_remove_join_original G a u hAu,isolate_join_of_ne _ _ _ _ hpa hpu,
      compSet_join_in_left _ a u a (.refl _),Finset.card_union_of_disjoint hd,
      compSet_isolate_outside H p a hn,hA]
  have hup : (compSet (isolate (toMath G) p) a).card ≤ n := by
    calc
      _  ≤  (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  rw [rel_compSet,hcomp]
  omega

end
end TreeExtremeDestruction.Cat

/- ===== HighDegree ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped Sym2 BigOperators
noncomputable section
variable {n : ℕ}

theorem two_small_branches_no_equilibrium (G : Graph n) (hT : (toMath G).IsTree)
    (u a b : Fin n) (ha : a∈neighbors G u) (hb : b∈neighbors G u) (hne : a≠b)
    (hu : u∈maxSet G) (hmulti : ((maxSet G).erase u).Nonempty)
    (hbound : totalScore G u < 1+(exterior G u a b).card^2) :
    ¬ IsExtremeVertexSE G := by
  classical
  intro hSE
  let G' := G.swap a u b
  let U := maxSet G
  let A := branch G u a
  let B := branch G u b
  let s := totalScore G u
  have hAu := ((mem_neighbors _ _ _).mp ha).symm
  have hBu := (mem_neighbors _ _ _).mp hb
  have hbc : (cut G a u).Reachable u b := by
    rw [←cut_symm G u a]
    exact (cut_adj_of_other G hBu hne.symm hAu.ne.symm).reachable
  have hB : b∈branch G a u := by
    rw [branch_eq_cut G hT a u hAu,mem_compSet]
    exact hbc
  obtain ⟨hnot,han,hconn⟩ := cut_migrate_valid G hT a u b hAu hB hBu.ne.symm
  have hrootPosA : 0<A.card := Finset.card_pos.mpr ⟨a,root_in_branch G u a hAu.ne⟩
  have hrootPosB : 0<B.card := Finset.card_pos.mpr ⟨b,root_in_branch G u b hBu.ne.symm⟩
  have hsroot : s<totalScore G' u := by
    change totalScore G u < totalScore (G.swap a u b) u
    rw [swap_root_score G hT u a b ha hb hne]
    have hpos := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hrootPosA) hrootPosB
    change 0 < 2*(branch G u a).card*(branch G u b).card at hpos
    omega
  have hbad : ∀ p∈A∪B, s<totalScore G p ∧ s<totalScore G' p := by
    intro p hp
    have hh := exterior_score_lower G hT u a b p ha hb hne hp
    exact ⟨hbound.trans_le hh.1,hbound.trans_le hh.2⟩
  have hmin : ∀ p : Fin n, s ≤ totalScore G p := (maxSet_mem_iff G u).mp hu
  have hUeq : ∀ p∈U, totalScore G p=s := by
    intro p hp
    exact le_antisymm ((maxSet_mem_iff G p).mp hp u) (hmin p)
  have hUout : ∀ p∈U, p∉A∪B := by
    intro p hp hpb
    have hh := (hbad p hpb).1
    rw [hUeq p hp] at hh
    exact (lt_irrefl _ hh)
  have hstable : ∀ p, p∉A∪B → p≠u →
      totalScore G' p = totalScore G p ∧ rel G' p a=rel G p a := by
    intro p hp hpu
    have hpA : p∉A := fun h => hp (Finset.mem_union_left B h)
    have hpB : p∉B := fun h => hp (Finset.mem_union_right A h)
    have hpa : p≠a := fun he => hpA (he.symm ▸ root_in_branch G u a hAu.ne)
    have hpb : p≠b := fun he => hpB (he.symm ▸ root_in_branch G u b hBu.ne.symm)
    have hEdge : (cut G a u).Adj u b := by
      rw [← cut_symm G u a]
      exact cut_adj_of_other G hBu hne.symm hAu.ne.symm
    have h : (isolate (cut G a u) p).Reachable u b :=
      (_root_.SimpleGraph.Adj.reachable (show (isolate (cut G a u) p).Adj u b from ⟨hpu.symm,hpb.symm,hEdge⟩))
    exact ⟨swap_score_unchanged_if_endpoints_reach G hT a u b p hAu hbc hpu hpb h,
      swap_rel_mover_eq G hT u a b p hAu hbc hpa hpu hpb h⟩
  obtain ⟨v,hv⟩ := hmulti
  have hvs : totalScore G' v=s := by
    have hvo := Finset.mem_of_mem_erase hv
    have hvn := Finset.ne_of_mem_erase hv
    exact (hstable v (hUout v hvo) hvn).1.trans (hUeq v hvo)
  have hneMin : ∀ p, s ≤ totalScore G' p := by
    intro p
    by_cases hp : p∈A∪B
    · exact (hbad p hp).2.le
    · by_cases heq : p=u
      · subst p; exact hsroot.le
      · rw [(hstable p hp heq).1]
        exact hmin p
  have hnew : maxSet G' = U.erase u := by
    ext p
    rw [maxSet_mem_iff]
    constructor
    · intro hp
      have hps : totalScore G' p=s := le_antisymm (hvs ▸ hp v) (hneMin p)
      have hnot : p∉A∪B := fun hh => (lt_irrefl s (hps ▸ (hbad p hh).2))
      have hn : p≠u := by
        intro he
        rw [he] at hps
        exact (lt_irrefl s (hps ▸ hsroot))
      refine Finset.mem_erase.mpr ⟨hn,?_⟩
      apply (maxSet_mem_iff G p).mpr
      intro q
      have hps' := (hstable p hnot hn).1.symm.trans hps
      rw [hps']
      exact hmin q
    · intro hp
      have hpU := Finset.mem_of_mem_erase hp
      have hpne := Finset.ne_of_mem_erase hp
      have hps := (hstable p (hUout p hpU) hpne).1.trans (hUeq p hpU)
      intro q
      rw [hps]
      exact hneMin q
  let loss := fun p : Fin n => (rel G p a : ℝ)
  have hstrict : ∀ p∈U.erase u, loss p<loss u := by
    intro p hp
    have hnot := hUout p (Finset.mem_of_mem_erase hp)
    have hpA : p∉A := fun h=>hnot (Finset.mem_union_left B h)
    have hpu := Finset.ne_of_mem_erase hp
    have hlt := mover_rel_strict G hT u a p ((mem_neighbors _ _ _).mp ha) hpA hpu
    have hrel := rel_branch G (root_in_branch G u a hAu.ne)
    unfold loss
    rw [hrel]
    exact_mod_cast hlt
  have hcross := TreeExtremeDestruction.remove_unique_worst U u loss hu ⟨v,hv⟩ hstrict
  have hpos1 : (0:ℝ)<(U.erase u).card := by exact_mod_cast Finset.card_pos.mpr ⟨v,hv⟩
  have hpos2 : (0:ℝ)<U.card := by exact_mod_cast Finset.card_pos.mpr ⟨u,hu⟩
  have hsLoss : (∑ p∈U.erase u, (rel G' p a:ℝ))=∑ p∈U.erase u, loss p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hh := (hstable p (hUout p (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)).2
    simp [hh,loss]
  have hlt : cost G' a < cost G a := by
    unfold cost
    rw [hnew,hsLoss]
    change (∑ p∈U.erase u,loss p)/(U.erase u).card < (∑ p∈U,loss p)/U.card
    exact (div_lt_div_iff₀ hpos1 hpos2).mpr hcross
  have hn : 0<n := Nat.zero_lt_of_lt a.isLt
  have he := hSE.2.1 a u b hAu hnot han hconn
  exact (not_lt_of_ge ((costLe_iff hn G G' a).mp he)) hlt

end
end TreeExtremeDestruction.Cat

/- ===== DegreeCase ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators
noncomputable section

theorem square_sum_nat {ι : Type*} (S : Finset ι) (f : ι→Nat) :
    ∑ i∈S, (f i)^2  ≤  (∑ i∈S, f i)^2 := by
  have h := TreeExtremeDestruction.sum_sq_le_sq_sum S (fun i => (f i:ℝ)) (fun i _ => Nat.cast_nonneg _)
  exact_mod_cast h

/-- Two smallest branches among at least four leave an exterior whose square
strictly dominates the complete original branch square-sum. -/
theorem choose_two_small {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι→Nat)
    (hS : 4 ≤ S.card) :
    ∃ a∈S, ∃ b∈S, a≠b ∧
      ∑ i∈S, (f i)^2 < (1+∑ i∈(S.erase a).erase b, f i)^2 := by
  classical
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha,hmina⟩ := Finset.exists_min_image S f hn
  let S' := S.erase a
  have hS' : 3 ≤ S'.card := by
    have h := Finset.card_erase_add_one ha
    change 3 ≤ (S.erase a).card
    omega
  obtain ⟨b,hb,hminb⟩ := Finset.exists_min_image S' f (Finset.card_pos.mp (by omega))
  have hbS := Finset.mem_of_mem_erase hb
  have hab := (Finset.ne_of_mem_erase hb).symm
  refine ⟨a,ha,b,hbS,hab,?_⟩
  let R := S'.erase b
  have hR : 2 ≤ R.card := by
    have hh := Finset.card_erase_add_one hb
    change 2 ≤ (S'.erase b).card
    omega
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (by omega : 0<R.card)
  let T := R.erase c
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    have h := Finset.card_erase_add_one hc
    change 0<(R.erase c).card
    omega
  obtain ⟨d,hd⟩ := hT
  have hc' : c∈S' := Finset.mem_of_mem_erase hc
  have hd' : d∈S' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
  have habF := hmina b hbS
  have hbcF := hminb c hc'
  have hbdF := hminb d hd'
  have hdsum : f d ≤ ∑ i∈T,f i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd
  have hbsum : f b ≤ ∑ i∈T,f i := hbdF.trans hdsum
  have hα := Nat.pow_le_pow_left habF 2
  have hβ := Nat.mul_le_mul hbcF hbsum
  have hQ := square_sum_nat T f
  have hRsum : ∑ i∈R,f i = (∑ i∈T,f i)+f c := (Finset.sum_erase_add R f hc).symm
  have hQsum : ∑ i∈R,(f i)^2 = (∑ i∈T,(f i)^2)+f c^2 :=
    (Finset.sum_erase_add R (fun x => f x^2) hc).symm
  have hSsum : ∑ i∈S,(f i)^2 = (∑ i∈R,(f i)^2)+f b^2+f a^2 := by
    rw [← Finset.sum_erase_add S (fun x => f x^2) ha]
    rw [← Finset.sum_erase_add S' (fun x => f x^2) hb]
  change (∑ i∈S,(f i)^2) < (1+∑ i∈R,f i)^2
  rw [hSsum,hQsum,hRsum]
  nlinarith [hα,hβ,hQ]

theorem high_degree_max_no_equilibrium {n : Nat} (G : Graph n) (hT : (toMath G).IsTree)
    (u : Fin n) (hu : u∈maxSet G) (hmulti : ((maxSet G).erase u).Nonempty)
    (hdeg : 4 ≤ (neighbors G u).card) : ¬ IsExtremeVertexSE G := by
  obtain ⟨a,ha,b,hb,hne,hineq⟩ := choose_two_small (neighbors G u) (fun x => (branch G u x).card) hdeg
  let S := neighbors G u
  let f := fun x => (branch G u x).card
  let R := (S.erase a).erase b
  have hsum : ∑ x∈S,f x = n-1 := branches_sum G hT u
  have hsplit : ∑ x∈S,f x = (∑ x∈R,f x)+f b+f a := by
    have hb' : b∈S.erase a := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
    rw [← Finset.sum_erase_add S f ha,←Finset.sum_erase_add (S.erase a) f hb']
  have hn : 0<n := Nat.zero_lt_of_lt u.isLt
  have he : (exterior G u a b).card=1+∑ x∈R,f x := by
    rw [exterior_card G hT u a b ha hb hne]
    change n-(f a+f b)=_
    omega
  have hbound : totalScore G u < 1+(exterior G u a b).card^2 := by
    rw [totalScore_branches G hT u,he]
    change 1+∑ x∈S,(f x)^2<_ 
    exact Nat.add_lt_add_left hineq 1
  exact two_small_branches_no_equilibrium G hT u a b ha hb hne hu hmulti hbound

/-- Exact original-catalogue corollary: a tree equilibrium with multiple
maximally destructive vertices cannot have a degree-at-least-four maximizer. -/
theorem high_degree_max_catalogue {n : Nat} (hn : 0<n) (G : Graph n) (ht : G.IsTree)
    (u : Fin n) (hu : u∈maxSet G) (hmulti : ((maxSet G).erase u).Nonempty)
    (hdeg : 4 ≤ (neighbors G u).card) : ¬ IsExtremeVertexSE G :=
  high_degree_max_no_equilibrium G ((tree_exact hn G).mp ht) u hu hmulti hdeg

end
end TreeExtremeDestruction.Cat

/- ===== CentroidPath ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators
noncomputable section
variable {n : Nat}

def maxBranch (G : Graph n) (u : Fin n) : Nat :=
  (neighbors G u).sup (fun a => (branch G u a).card)

/-- A finite tree has a centroid whose every branch has at most half the
vertices. Moving into a branch larger than half strictly decreases the
largest branch, so a minimum cannot have one. -/
theorem centroid_exists (G : Graph n) (hT : (toMath G).IsTree) (hn : 0<n) :
    ∃ u : Fin n, ∀ a∈neighbors G u, 2*(branch G u a).card ≤ n := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨u,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) (maxBranch G) Finset.univ_nonempty
  refine ⟨u,?_⟩
  intro a ha
  by_contra! hlarge
  let B := branch G u a
  have hAu := ((mem_neighbors _ _ _).mp ha).symm
  have hu : u∈neighbors G a := (mem_neighbors _ _ _).mpr hAu
  have hapos : a∈B := root_in_branch G u a hAu.ne
  have hBpos : 0<B.card := Finset.card_pos.mpr ⟨a,hapos⟩
  have hsum := opposite_branch_sum G hT u a ((mem_neighbors _ _ _).mp ha)
  have hsmall : ∀ v∈neighbors G a, (branch G a v).card < B.card := by
    intro v hv
    by_cases he : v=u
    · subst v
      change n < 2*B.card at hlarge
      change B.card+(branch G a u).card=n at hsum
      omega
    · have hd := branch_disjoint G hT a hv hu he
      have hcov := branches_opposite_cover G hT u a ((mem_neighbors _ _ _).mp ha)
      have hsub : branch G a v ⊆ B.erase a := by
        intro x hx
        have hnx : x∉branch G a u := fun hh => Finset.disjoint_left.mp hd hx hh
        have hmem : x∈B ∨ x∈branch G a u := by
          change x∈branch G u a ∨ x∈branch G a u
          rw [← Finset.mem_union,hcov]
          exact Finset.mem_univ _
        exact Finset.mem_erase.mpr ⟨((mem_branch _ _ _ _).mp hx).2.1,hmem.resolve_right hnx⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hapos)
  have hlt : maxBranch G a < B.card := (Finset.sup_lt_iff hBpos).mpr hsmall
  have hle : B.card ≤ maxBranch G u := by
    unfold maxBranch
    exact Finset.le_sup (f:=fun a => (branch G u a).card) ha
  have hmin' := hmin a (Finset.mem_univ a)
  exact (not_lt_of_ge hmin') (hlt.trans_le hle)

noncomputable def branchScoreR (G : Graph n) (u : Fin n) : ℝ :=
  ∑ a∈neighbors G u, ((branch G u a).card:ℝ)^2

theorem branchScoreR_eq (G : Graph n) (hT : (toMath G).IsTree) (u : Fin n) :
    (totalScore G u:ℝ)=1+branchScoreR G u := by
  rw [totalScore_branches G hT u]
  unfold branchScoreR
  push_cast
  rfl

theorem max_branchScoreR_bound (G : Graph n) (hT : (toMath G).IsTree) (q : Fin n)
    (hq : q∈maxSet G) (hn : 2 ≤ n) :
    branchScoreR G q ≤ (((n:ℝ)-1)^2+1)/2 := by
  obtain ⟨u,hu⟩ := centroid_exists G hT (by omega)
  have hc : branchScoreR G u ≤ (((n:ℝ)-1)^2+1)/2 := by
    unfold branchScoreR
    apply TreeExtremeDestruction.centroid_bound _ _ (n:ℝ)
      (by exact_mod_cast hn)
    · intro a ha
      refine ⟨Nat.cast_nonneg _,?_⟩
      have hh : (2:ℝ)*((branch G u a).card:ℝ) ≤ (n:ℝ) := by exact_mod_cast hu a ha
      linarith
    · have hh := branches_sum G hT u
      have hh' : (∑ a∈neighbors G u, ((branch G u a).card:ℝ)) =
          ((n-1:ℕ):ℝ) := by exact_mod_cast hh
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh'
      exact hh'
  have hqu := (maxSet_mem_iff G q).mp hq u
  have hqu' : (totalScore G q:ℝ) ≤ (totalScore G u:ℝ) := by exact_mod_cast hqu
  rw [branchScoreR_eq G hT q,branchScoreR_eq G hT u] at hqu'
  linarith

/-- At an original maximally destructive vertex of degree at most 3, every
non-self attack relevance is strictly larger than (n+1)/3. -/
theorem large_relevance_degree_three (G : Graph n) (hT : (toMath G).IsTree)
    (q v : Fin n) (hq : q∈maxSet G) (hv : v≠q) (hdeg : (neighbors G q).card ≤ 3)
    (hn : 3 ≤ n) : ((n:ℝ)+1)/3 < (rel G q v:ℝ) := by
  classical
  obtain ⟨a,ha,hr⟩ := neighbor_branch_exists G hT q v hv
  have hneA : a ∈ neighbors G q := (mem_neighbors _ _ _).mpr ha
  have hvA : v∈branch G q a := (mem_branch _ _ _ _).mpr ⟨ha.ne.symm,hv,hr⟩
  let S := (neighbors G q).erase a
  let f := fun i : Fin n => ((branch G q i).card:ℝ)
  let t := (rel G q v:ℝ)
  have hcard := Finset.card_erase_add_one hneA
  have hScard : S.card ≤ 2 := by
    change ((neighbors G q).erase a).card ≤ 2
    omega
  have hrel := rel_branch G hvA
  have hbn : (branch G q a).card ≤ n := by
    calc _  ≤  (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
         _ = n := by simp
  have ht : t=(n:ℝ)-f a := by
    unfold t f
    rw [hrel,Nat.cast_sub hbn]
  have hsum := branches_sum G hT q
  have hsumR : ∑ i∈neighbors G q,f i = (n:ℝ)-1 := by
    have htmp : (∑ i∈neighbors G q,((branch G q i).card:ℝ))=((n-1:ℕ):ℝ) := by exact_mod_cast hsum
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at htmp
    exact htmp
  have hRest : ∑ i∈S,f i=t-1 := by
    have hsplit := Finset.sum_erase_add (neighbors G q) f hneA
    change (∑ i∈S,f i)+f a=∑ i∈neighbors G q,f i at hsplit
    linarith
  have hsSq : (∑ i∈S,f i)^2  ≤  (S.card:ℝ)*∑ i∈S,(f i)^2 :=
    sq_sum_le_card_mul_sum_sq (s:=S) (f:=f)
  have hcR : (S.card:ℝ) ≤ 2 := by exact_mod_cast hScard
  have hnonneg : 0 ≤  ∑ i∈S,(f i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hquad : (t-1)^2 ≤ 2*∑ i∈S,(f i)^2 := by
    rw [hRest] at hsSq
    nlinarith [mul_nonneg (sub_nonneg.mpr hcR) hnonneg]
  have hscore : branchScoreR G q = ((n:ℝ)-t)^2+∑ i∈S,(f i)^2 := by
    unfold branchScoreR
    have hs := Finset.sum_erase_add (neighbors G q) (fun i => (f i)^2) hneA
    change (∑ i∈S,(f i)^2)+(f a)^2=∑ i∈neighbors G q,(f i)^2 at hs
    change (∑ i∈neighbors G q,(f i)^2)=_
    have hf : f a = (n:ℝ)-t := by linarith
    rw [←hs,hf,add_comm]
  have hupper := max_branchScoreR_bound G hT q hq (by omega)
  apply TreeExtremeDestruction.large_relevance (n:ℝ) t ((t-1)/2) ((t-1)/2) (branchScoreR G q)
    (by exact_mod_cast (show 2<n by omega))
  · ring
  · rw [hscore]
    nlinarith
  · exact hupper

/-- The side of a vertex q away from a root x fits inside the branch of x
containing q. -/
theorem relevance_le_containing_branch (G : Graph n) (hT : (toMath G).IsTree)
    (x a q : Fin n) (ha : a∈neighbors G x) (hq : q∈branch G x a) :
    rel G q x ≤ (branch G x a).card := by
  classical
  let B := branch G x a
  let H := cut G x a
  have ha' := (mem_neighbors _ _ _).mp ha
  have hq' : H.Reachable a q := by
    change q∈branch G x a at hq
    rw [branch_eq_cut G hT x a ha'] at hq
    exact (mem_compSet _ _ _).mp hq
  have hnx : ¬ H.Reachable x q := fun h => cut_separates G hT x a ha' (h.trans hq'.symm)
  have hsub : Finset.univ \ B ⊆ compSet (isolate (toMath G) q) x := by
    intro v hv
    have hnv : v∉B := (Finset.mem_sdiff.mp hv).2
    have hvr : H.Reachable x v := by
      rcases cut_covers G hT x a ha' v with hh|hh
      · exact hh
      · apply False.elim (hnv ?_)
        change v∈branch G x a
        rw [branch_eq_cut G hT x a ha',mem_compSet]
        exact hh
    have hr := isolate_reach_of_not_reach H q x v hnx hvr
    exact (mem_compSet _ _ _).mpr (hr.mono (isolate_graph_mono (cut_le G x a) q))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hcard
  rw [rel_compSet]
  change n-(compSet (isolate (toMath G) q) x).card ≤ B.card
  omega

/-- Three disjoint branches at a single vertex cannot each contain a distinct
maximizer, if every maximizer has degree at most 3. This is the no-branching
part of the path-structure argument. -/
theorem no_three_max_branches (G : Graph n) (hT : (toMath G).IsTree)
    (hn : 3 ≤ n) (hdeg : ∀ q∈maxSet G, (neighbors G q).card ≤ 3)
    (u a b c q1 q2 q3 : Fin n)
    (ha : a∈neighbors G u) (hb : b∈neighbors G u) (hc : c∈neighbors G u)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h1 : q1∈branch G u a) (h2 : q2∈branch G u b) (h3 : q3∈branch G u c)
    (hq1 : q1∈maxSet G) (hq2 : q2∈maxSet G) (hq3 : q3∈maxSet G) : False := by
  classical
  have hq1u := ((mem_branch _ _ _ _).mp h1).2.1
  have hq2u := ((mem_branch _ _ _ _).mp h2).2.1
  have hq3u := ((mem_branch _ _ _ _).mp h3).2.1
  have hrel1 := large_relevance_degree_three G hT q1 u hq1 hq1u.symm (hdeg q1 hq1) hn
  have hrel2 := large_relevance_degree_three G hT q2 u hq2 hq2u.symm (hdeg q2 hq2) hn
  have hrel3 := large_relevance_degree_three G hT q3 u hq3 hq3u.symm (hdeg q3 hq3) hn
  have hle1 : (rel G q1 u:ℝ) ≤ ((branch G u a).card:ℝ) := by exact_mod_cast relevance_le_containing_branch G hT u a q1 ha h1
  have hle2 : (rel G q2 u:ℝ) ≤ ((branch G u b).card:ℝ) := by exact_mod_cast relevance_le_containing_branch G hT u b q2 hb h2
  have hle3 : (rel G q3 u:ℝ) ≤ ((branch G u c).card:ℝ) := by exact_mod_cast relevance_le_containing_branch G hT u c q3 hc h3
  have hset : ({a,b,c} : Finset (Fin n))⊆neighbors G u := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hset
    (f:=fun x => (branch G u x).card) (fun _ _ _ => Nat.zero_le _)
  simp [hab,hac,hbc] at hsum
  rw [branches_sum G hT u] at hsum
  have hsum' : (((branch G u a).card:ℝ)+((branch G u b).card:ℝ)+((branch G u c).card:ℝ)) ≤ (n:ℝ)-1 := by
    have hsNat : (branch G u a).card+(branch G u b).card+(branch G u c).card ≤ n-1 := by omega
    have hh : ((branch G u a).card:ℝ)+((branch G u b).card:ℝ)+((branch G u c).card:ℝ) ≤ ((n-1:Nat):ℝ) := by exact_mod_cast hsNat
    rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh
  linarith

end
end TreeExtremeDestruction.Cat

/- ===== Reattach ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators
noncomputable section
variable {n : Nat}

/-- When a player reconnects its side to another member of a branch, any attack
in the branch leaves all of the player's detached side connected. -/
theorem reattach_rel_le_branch (G : Graph n) (hT : (toMath G).IsTree)
    (u b w p : Fin n) (hb : G.adj u b=true)
    (hw : w∈branch G u b) (hp : p∈branch G u b) :
    rel (G.swap u b w) p u ≤ (branch G u b).card := by
  classical
  let H := cut G u b
  have hbr : branch G u b = compSet H b := branch_eq_cut G hT u b hb
  have hbu : G.adj b u=true := (show (toMath G).Adj u b from hb).symm
  have hA : branch G b u = compSet H u := by
    rw [branch_eq_cut G hT b u hbu,←cut_symm G u b]
  have hn := cut_separates G hT u b hb
  have hpr : H.Reachable b p := by rw [hbr,mem_compSet] at hp; exact hp
  have hnp : ¬H.Reachable u p := fun h=>hn (h.trans hpr.symm)
  have hsub : compSet H u⊆compSet (isolate (toMath (G.swap u b w)) p) u := by
    have hd : compSet (isolate H p) u=compSet H u := compSet_isolate_outside H p u hnp
    rw [←hd]
    apply compSet_mono
    apply isolate_graph_mono
    change cut G u b ≤ toMath (G.swap u b w)
    rw [toMath_swap]
    exact le_sup_left
  have hle := Finset.card_le_card hsub
  have hs := opposite_branch_sum G hT u b hb
  rw [hA] at hs
  rw [rel_compSet]
  omega

/-- Exact original-model improving-swap criterion. It suffices to relocate the
root attachment to make a strictly more destructive attack inside a branch
whose size is less than the player's former cost. -/
theorem reattach_improves_of_lower_score (G : Graph n) (hT : (toMath G).IsTree)
    (u b w : Fin n) (hb : G.adj u b=true) (hw : w∈branch G u b) (hwb : w≠b)
    (hcheap : ((branch G u b).card:ℝ) < cost G u)
    (hbetter : ∃ p∈branch G u b, ∀ q∈maxSet G,
      totalScore (G.swap u b w) p < totalScore G q) :
    ¬ IsExtremeVertexSE G := by
  classical
  intro hSE
  let G' := G.swap u b w
  let H := cut G u b
  have hn : 0<n := Nat.zero_lt_of_lt u.isLt
  have hbu : G.adj b u=true := (show (toMath G).Adj u b from hb).symm
  have hw' : H.Reachable b w := by
    rw [branch_eq_cut G hT u b hb,mem_compSet] at hw
    exact hw
  obtain ⟨hnot,hne,hconn⟩ := cut_migrate_valid G hT u b w hb hw hwb
  obtain ⟨p,hp,hpbetter⟩ := hbetter
  obtain ⟨q,hq⟩ := maxSet_nonempty hn G
  have houtside : ∀ v, v∉branch G u b → totalScore G' v=totalScore G v := by
    intro v hv
    have hvA : v∈branch G b u := by
      have he : v∈branch G u b ∪ branch G b u := by
        rw [branches_opposite_cover G hT u b hb]
        exact Finset.mem_univ _
      exact (Finset.mem_union.mp he).resolve_left hv
    exact swap_score_moving_side G hT u b w v hb hw hvA
  have hnew : ∀ v∈maxSet G', v∈branch G u b := by
    intro v hv
    by_contra hnv
    have hqv := (maxSet_mem_iff G q).mp hq v
    have ho := houtside v hnv
    have hnewMin := (maxSet_mem_iff G' v).mp hv p
    have hlt := hpbetter q hq
    change totalScore G' p < totalScore G q at hlt
    omega
  have hpos : (0:ℝ)<(maxSet G').card := by exact_mod_cast Finset.card_pos.mpr (maxSet_nonempty hn G')
  have hcost' : cost G' u ≤ ((branch G u b).card:ℝ) := by
    unfold cost
    apply (div_le_iff₀ hpos).mpr
    calc
      _  ≤  ∑ _v ∈ maxSet G', ((branch G u b).card:ℝ) := by
        apply Finset.sum_le_sum
        intro v hv
        exact_mod_cast reattach_rel_le_branch G hT u b w v hb hw (hnew v hv)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have he := hSE.2.1 u b w hb hnot hne hconn
  exact (not_lt_of_ge ((costLe_iff hn G G' u).mp he)) (lt_of_le_of_lt hcost' hcheap)

/-- If a cheap branch contains an old maximizer other than its attachment root,
reconnecting directly to that maximizer gives a strictly improving swap. -/
theorem cheap_branch_nonroot_max (G : Graph n) (hT : (toMath G).IsTree)
    (u b q : Fin n) (hb : G.adj u b=true) (hqB : q∈branch G u b)
    (hq : q∈maxSet G) (hqb : q≠b)
    (hcheap : ((branch G u b).card:ℝ)<cost G u) :
    ¬ IsExtremeVertexSE G := by
  classical
  let H := cut G u b
  have hqR : H.Reachable b q := by rw [branch_eq_cut G hT u b hb,mem_compSet] at hqB; exact hqB
  have hqu := ((mem_branch G u b q).mp hqB).2.1
  have hf := swap_score_formula G hT u b q q hb hqR
  change totalScore (G.swap u b q) q+joinContribution H q u b =
    totalScore G q+joinContribution H q u q at hf
  have hpositive : 0<joinContribution H q u b := by
    unfold joinContribution
    rw [if_neg (by push_neg; exact ⟨hqu,hqb⟩)]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Finset.card_pos.mpr ⟨u,(mem_compSet _ _ _).mpr (.refl _)⟩))
      (Finset.card_pos.mpr ⟨b,(mem_compSet _ _ _).mpr (.refl _)⟩)
  have hz : joinContribution H q u q=0 := by simp [joinContribution]
  rw [hz,add_zero] at hf
  have hlt : totalScore (G.swap u b q) q<totalScore G q := by omega
  apply reattach_improves_of_lower_score G hT u b q hb hqB hqb hcheap
  exact ⟨q,hqB,fun v hv => hlt.trans_le ((maxSet_mem_iff G q).mp hq v)⟩

/-- If the attachment root is an old maximizer but fails to minimize the
detached component score, the cheaper internal attack is also an improving swap. -/
theorem cheap_branch_root_not_local_min (G : Graph n) (hT : (toMath G).IsTree)
    (u b w : Fin n) (hb : G.adj u b=true) (hw : w∈branch G u b)
    (hq : b∈maxSet G) (hcheap : ((branch G u b).card:ℝ)<cost G u)
    (hscore : squareScore (isolate (cut G u b) w) <
      squareScore (isolate (cut G u b) b)) :
    ¬ IsExtremeVertexSE G := by
  classical
  let H := cut G u b
  have hw' : H.Reachable b w := by rw [branch_eq_cut G hT u b hb,mem_compSet] at hw; exact hw
  have huw : w≠b := fun h => (lt_irrefl _ (h ▸ hscore))
  have hn := cut_separates G hT u b hb
  have hn' : ¬H.Reachable u w := fun h => hn (h.trans hw'.symm)
  have hsNew : totalScore (G.swap u b w) w=squareScore (isolate H w) := by
    rw [totalScore_squareScore,toMath_swap,isolated_score_join H w u w hn']
    simp [joinContribution]
  have hsOld : totalScore G b=squareScore (isolate H b) := by
    rw [totalScore_squareScore,toMath_remove_join_original G u b hb,isolated_score_join H b u b hn]
    simp [joinContribution]
  have hlt : totalScore (G.swap u b w) w<totalScore G b := by
    rw [hsNew,hsOld]
    exact hscore
  exact reattach_improves_of_lower_score G hT u b w hb hw huw hcheap
    ⟨w,hw,fun v _ => hlt.trans_le ((maxSet_mem_iff G b).mp hq v)⟩

end
end TreeExtremeDestruction.Cat

/- ===== LocalRepair ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped Sym2 BigOperators
noncomputable section
variable {n : Nat}

theorem cut_cut_comm (G : Graph n) (u q a : Fin n) :
    cut (G.removeEdge u q) a q = cut (G.removeEdge a q) u q := by
  unfold cut
  rw [removeEdge_exact,removeEdge_exact,removeEdge_exact,removeEdge_exact,
    _root_.SimpleGraph.deleteEdges_deleteEdges,_root_.SimpleGraph.deleteEdges_deleteEdges,
    Set.union_comm]

/-- Detaching two distinct branches at q produces three components. The
components of both detached branch roots are exactly the original branches. -/
theorem two_cut_components (G : Graph n) (hT : (toMath G).IsTree) (u q a : Fin n)
    (hu : G.adj q u=true) (ha : G.adj q a=true) (hne : u≠a) :
    let H := cut G u q
    let K := cut G a q
    let L := cut (G.removeEdge u q) a q
    H = L ⊔ _root_.SimpleGraph.edge a q ∧
    K = L ⊔ _root_.SimpleGraph.edge u q ∧
    compSet L u=branch G q u ∧ compSet L a=branch G q a ∧
    ¬L.Reachable u q ∧ ¬L.Reachable a q := by
  dsimp
  let H := cut G u q
  let K := cut G a q
  let L := cut (G.removeEdge u q) a q
  have hQu : (toMath G).Adj q u := hu
  have hQa : (toMath G).Adj q a := ha
  have huq : G.adj u q=true := hQu.symm
  have haq : G.adj a q=true := hQa.symm
  have hHaq : H.Adj a q := by
    unfold H
    rw [←cut_symm G q u]
    exact (cut_adj_of_other G hQa hne.symm hQu.ne).symm
  have hKuq : K.Adj u q := by
    unfold K
    rw [←cut_symm G q a]
    exact (cut_adj_of_other G hQu hne hQa.ne).symm
  have hH : H = L ⊔ _root_.SimpleGraph.edge a q :=
    toMath_remove_join_original (G.removeEdge u q) a q hHaq
  have hK : K = L ⊔ _root_.SimpleGraph.edge u q := by
    change K = cut (G.removeEdge u q) a q ⊔ _
    rw [cut_cut_comm G u q a]
    exact toMath_remove_join_original (G.removeEdge a q) u q hKuq
  have hLH : L ≤ H := by rw [hH]; exact le_sup_left
  have hLK : L ≤ K := by rw [hK]; exact le_sup_left
  have hnH : ¬H.Reachable u q := cut_separates G hT u q huq
  have hnK : ¬K.Reachable a q := cut_separates G hT a q haq
  have hnHa : ¬H.Reachable u a := fun h => hnH (h.trans hHaq.reachable)
  have hnKu : ¬K.Reachable a u := fun h => hnK (h.trans hKuq.reachable)
  have hnLu : ¬L.Reachable u q := fun h => hnH (h.mono hLH)
  have hnLa : ¬L.Reachable a q := fun h => hnK (h.mono hLK)
  have hcompU : compSet L u=branch G q u := by
    rw [branch_eq_cut G hT q u hu,←cut_symm G u q]
    change compSet L u=compSet H u
    rw [hH,compSet_join_outside L a q u (fun hr => hnHa (hr.mono hLH)) hnLu]
  have hcompA : compSet L a=branch G q a := by
    rw [branch_eq_cut G hT q a ha,←cut_symm G a q]
    change compSet L a=compSet K a
    rw [hK,compSet_join_outside L u q a (fun hr => hnKu (hr.mono hLK)) hnLa]
  exact ⟨hH,hK,hcompU,hcompA,hnLu,hnLa⟩

/-- The key local repair inequality: on the side of q opposite u, all attacks
other than q have strictly larger score after detaching the smaller branch
a-q than after detaching the larger exterior u-q. -/
theorem local_detach_score_gt (G : Graph n) (hT : (toMath G).IsTree)
    (u q a p : Fin n) (hu : G.adj q u=true) (ha : G.adj q a=true) (hne : u≠a)
    (hsize : (branch G q a).card < (branch G q u).card)
    (hp : p∈branch G u q) (hpq : p≠q) :
    squareScore (isolate (cut G u q) p) < squareScore (isolate (cut G a q) p) := by
  classical
  let H := cut G u q
  let K := cut G a q
  let L := cut (G.removeEdge u q) a q
  have hfacts := two_cut_components G hT u q a hu ha hne
  obtain ⟨hH,hK,hU,hA,hnU,hnA⟩ := hfacts
  change H = L ⊔ _root_.SimpleGraph.edge a q at hH
  change K = L ⊔ _root_.SimpleGraph.edge u q at hK
  change compSet L u=branch G q u at hU
  change compSet L a=branch G q a at hA
  change ¬L.Reachable u q at hnU
  change ¬L.Reachable a q at hnA
  have huq : G.adj u q=true := (show (toMath G).Adj q u from hu).symm
  have hHqp : H.Reachable q p := by
    rw [branch_eq_cut G hT u q huq,mem_compSet] at hp
    exact hp
  have hLH : L ≤ H := by rw [hH]; exact le_sup_left
  have hnp : ¬L.Reachable u p := fun h =>
    cut_separates G hT u q huq ((h.mono hLH).trans hHqp.symm)
  have hpu : p≠u := ((mem_branch _ _ _ _).mp hp).2.1
  have huComp : compSet (isolate L p) u=branch G q u :=
    (compSet_isolate_outside L p u hnp).trans hU
  have haComp : (compSet (isolate L p) a).card ≤ (branch G q a).card := by
    rw [←hA]
    exact Finset.card_le_card (compSet_mono (isolate_le L p) a)
  have hQ : 0<(compSet (isolate L p) q).card :=
    Finset.card_pos.mpr ⟨q,(mem_compSet _ _ _).mpr (.refl _)⟩
  have hcont : joinContribution L p a q < joinContribution L p u q := by
    unfold joinContribution
    rw [if_neg (show ¬(p=u ∨ p=q) from fun h => h.elim hpu hpq),huComp]
    by_cases hpa : p=a
    · rw [if_pos (show p=a ∨ p=q from Or.inl hpa)]
      exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hQ
    · rw [if_neg (show ¬(p=a ∨ p=q) from fun h => h.elim hpa hpq)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (haComp.trans_lt hsize) (by decide)) hQ
  change squareScore (isolate H p)<squareScore (isolate K p)
  rw [hH,hK,isolated_score_join L p a q hnA,isolated_score_join L p u q hnU]
  omega

/-- Repair of the sole internal maximizer at an attachment root. No path
arithmetic is needed: the comparison is between additions of the smaller
child component and the larger exterior component to a common double cut. -/
theorem local_root_repair_no_equilibrium (G : Graph n) (hT : (toMath G).IsTree)
    (u q a c : Fin n) (hu : q∈maxSet G)
    (hqu : G.adj q u=true) (hqa : G.adj q a=true) (hqc : G.adj q c=true)
    (hua : u≠a) (huc : u≠c) (hac : a≠c)
    (hmulti : ((maxSet G).erase q).Nonempty)
    (honly : ∀ p∈maxSet G, p∈branch G u q → p=q)
    (hsize : (branch G q a).card < (branch G q u).card)
    (hLocal : ∀ p∈branch G u q,
      squareScore (isolate (cut G u q) q) ≤ squareScore (isolate (cut G u q) p)) :
    ¬ IsExtremeVertexSE G := by
  classical
  intro hSE
  let G' := G.swap a q c
  let B := branch G u q
  let D := branch G q a
  let U := maxSet G
  let H := cut G u q
  let K := cut G a q
  let L := cut (G.removeEdge u q) a q
  let s := totalScore G q
  have hQu : (toMath G).Adj q u := hqu
  have hQa : (toMath G).Adj q a := hqa
  have hQc : (toMath G).Adj q c := hqc
  have huq : G.adj u q=true := hQu.symm
  have haq : G.adj a q=true := hQa.symm
  have hHaq : H.Adj a q := by
    unfold H; rw [←cut_symm G q u]
    exact (cut_adj_of_other G hQa hua.symm hQu.ne).symm
  have hHcq : H.Adj c q := by
    unfold H; rw [←cut_symm G q u]
    exact (cut_adj_of_other G hQc huc.symm hQu.ne).symm
  have hKqc : K.Adj q c := by
    unfold K; rw [←cut_symm G q a]
    exact cut_adj_of_other G hQc hac.symm hQa.ne
  have hD : D⊆B := by
    obtain ⟨hH,hK,hU,hA,hnU,hnA⟩ := two_cut_components G hT u q a hqu hqa hua
    change H=L ⊔ _root_.SimpleGraph.edge a q at hH
    change compSet L a=D at hA
    rw [←hA,show B=compSet H q from branch_eq_cut G hT u q huq]
    intro x hx
    have h : L.Reachable a x := (mem_compSet _ _ _).mp hx
    have hle : L ≤ H := by rw [hH]; exact le_sup_left
    exact (mem_compSet _ _ _).mpr (hHaq.symm.reachable.trans (h.mono hle))
  have haB : a∈B := hD (root_in_branch G q a hQa.ne.symm)
  have hcB : c∈B := by
    change c∈branch G u q
    rw [branch_eq_cut G hT u q huq,mem_compSet]
    exact hHcq.symm.reachable
  have hcBranch : c∈branch G a q := by
    rw [branch_eq_cut G hT a q haq,mem_compSet]
    exact hKqc.reachable
  obtain ⟨hnot,hane,hconn⟩ := cut_migrate_valid G hT a q c haq hcBranch hQc.ne.symm
  have hsOld : totalScore G q=squareScore (isolate H q) := by
    rw [totalScore_squareScore]
    exact congrArg squareScore (isolate_cut_at_endpoint G q u).symm
  have hmin : ∀ v, s ≤ totalScore G v := (maxSet_mem_iff G q).mp hu
  have hUeq : ∀ v∈U, totalScore G v=s :=
    fun v hv => le_antisymm ((maxSet_mem_iff G v).mp hv q) (hmin v)
  have hroot : s<totalScore G' q := by
    change totalScore G q<totalScore (G.swap a q c) q
    rw [swap_root_score G hT q a c ((mem_neighbors _ _ _).mpr hQa) ((mem_neighbors _ _ _).mpr hQc) hac]
    have hn1 := Finset.card_pos.mpr ⟨a,root_in_branch G q a hQa.ne.symm⟩
    have hn2 := Finset.card_pos.mpr ⟨c,root_in_branch G q c hQc.ne.symm⟩
    have hp := Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) hn1) hn2
    omega
  have hBad : ∀ p∈B, s<totalScore G' p := by
    intro p hp
    by_cases hpq : p=q
    · simpa [hpq] using hroot
    · have hdet := local_detach_score_gt G hT u q a p hqu hqa hua hsize hp hpq
      have hn := cut_separates G hT a q haq
      have hn' : ¬K.Reachable a c := fun hr => hn (hr.trans hKqc.symm.reachable)
      have hafter : totalScore G' p=squareScore (isolate K p) + joinContribution K p a c := by
        unfold G'
        rw [totalScore_squareScore,toMath_swap,isolated_score_join K p a c hn']
      have hloc := hLocal p hp
      change squareScore (isolate H q) ≤ squareScore (isolate H p) at hloc
      change squareScore (isolate H p)<squareScore (isolate K p) at hdet
      change s=squareScore (isolate H q) at hsOld
      omega
  have hstable : ∀ p, p∉B → totalScore G' p=totalScore G p ∧ rel G' p a=rel G p a := by
    intro p hp
    have hpq : p≠q := fun h => hp (h.symm ▸ root_in_branch G u q hQu.ne)
    have hpa : p≠a := fun h => hp (h.symm ▸ haB)
    have hpc : p≠c := fun h => hp (h.symm ▸ hcB)
    have hr : (isolate K p).Reachable q c := (_root_.SimpleGraph.Adj.reachable
      (show (isolate K p).Adj q c from ⟨hpq.symm,hpc.symm,hKqc⟩))
    exact ⟨swap_score_unchanged_if_endpoints_reach G hT a q c p haq hKqc.reachable hpq hpc hr,
      swap_rel_mover_eq G hT q a c p haq hKqc.reachable hpa hpq hpc hr⟩
  have hUout : ∀ p∈U.erase q, p∉B := by
    intro p hp hpB
    exact (Finset.ne_of_mem_erase hp) (honly p (Finset.mem_of_mem_erase hp) hpB)
  obtain ⟨v,hv⟩ := hmulti
  have hvs : totalScore G' v=s := (hstable v (hUout v hv)).1.trans (hUeq v (Finset.mem_of_mem_erase hv))
  have hmin' : ∀ p, s ≤ totalScore G' p := by
    intro p
    by_cases hp : p∈B
    · exact (hBad p hp).le
    · rw [(hstable p hp).1]
      exact hmin p
  have hnew : maxSet G'=U.erase q := by
    ext p
    rw [maxSet_mem_iff]
    constructor
    · intro hp
      have hps : totalScore G' p=s := le_antisymm (hvs ▸ hp v) (hmin' p)
      have hnB : p∉B := fun h => (lt_irrefl s (hps ▸ hBad p h))
      have hpq : p≠q := fun h=>hnB (h.symm ▸ root_in_branch G u q hQu.ne)
      refine Finset.mem_erase.mpr ⟨hpq,?_⟩
      apply (maxSet_mem_iff G p).mpr
      intro x
      rw [(hstable p hnB).1.symm,hps]
      exact hmin x
    · intro hp
      have hps := (hstable p (hUout p hp)).1.trans (hUeq p (Finset.mem_of_mem_erase hp))
      intro x; rw [hps];exact hmin' x
  let loss := fun p : Fin n => (rel G p a:ℝ)
  have hstrict : ∀ p∈U.erase q, loss p<loss q := by
    intro p hp
    have hnD : p∉D := fun h => hUout p hp (hD h)
    have hl := mover_rel_strict G hT q a p hqa hnD (Finset.ne_of_mem_erase hp)
    have hqr := rel_branch G (root_in_branch G q a hQa.ne.symm)
    unfold loss
    rw [hqr]
    exact_mod_cast hl
  have hcross := TreeExtremeDestruction.remove_unique_worst U q loss hu ⟨v,hv⟩ hstrict
  have hpos1 : (0:ℝ)<(U.erase q).card := by exact_mod_cast Finset.card_pos.mpr ⟨v,hv⟩
  have hpos2 : (0:ℝ)<U.card := by exact_mod_cast Finset.card_pos.mpr ⟨q,hu⟩
  have hsLoss : (∑ p∈U.erase q,(rel G' p a:ℝ))=∑ p∈U.erase q,loss p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [(hstable p (hUout p hp)).2,loss]
  have hlt : cost G' a<cost G a := by
    unfold cost
    rw [hnew,hsLoss]
    change (∑ p∈U.erase q,loss p)/(U.erase q).card <
      (∑ p∈U,loss p)/U.card
    exact (div_lt_div_iff₀ hpos1 hpos2).mpr hcross
  have hn : 0<n := Nat.zero_lt_of_lt a.isLt
  have he := hSE.2.1 a q c haq hnot hane hconn
  exact (not_lt_of_ge ((costLe_iff hn G G' a).mp he)) hlt

end
end TreeExtremeDestruction.Cat

/- ===== Triples ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators
noncomputable section
variable {n : Nat}

def Separates (G : Graph n) (m x y : Fin n) : Prop :=
  ¬(toMath (avoid G m)).Reachable x y

theorem separates_symm (G : Graph n) (m x y : Fin n) :
    Separates G m x y ↔ Separates G m y x := by
  unfold Separates
  rw [_root_.SimpleGraph.reachable_comm (u:=x) (v:=y)]

/-- In a tree a vertex on the unique path separates its endpoints, unless
both endpoints are that isolated vertex. -/
theorem path_mem_separates (G : Graph n) (hT : (toMath G).IsTree)
    {m x y : Fin n} (p : (toMath G).Walk x y) (hp : p.IsPath)
    (hm : m∈p.support) (hx : x≠m) : Separates G m x y := by
  intro hr
  let q := hr.some.toPath
  let w := (q : (toMath (avoid G m)).Walk x y).mapLe (avoid_le G m)
  have hw : w.IsPath := (_root_.SimpleGraph.Walk.isPath_mapLe (avoid_le G m)).mpr q.isPath
  have he := hT.isAcyclic.subsingleton_path x y |>.elim
      (⟨p,hp⟩ : (toMath G).Path x y) ⟨w,hw⟩
  have heq : p=w := congrArg Subtype.val he
  rw [heq] at hm
  change m∈((q : (toMath (avoid G m)).Walk x y).mapLe (avoid_le G m)).support at hm
  rw [_root_.SimpleGraph.Walk.support_mapLe_eq_support] at hm
  have hreach := _root_.SimpleGraph.Walk.reachable_of_mem_support
    (w:=(q : (toMath (avoid G m)).Walk x y)) q.val.start_mem_support hm
  exact _root_.SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hx (avoid_isolated G m) hreach

/-- The first intersection of the path from c to a with the a-b path is the
tree median. This vertex belongs to all three pairwise paths. -/
theorem median_paths (G : Graph n) (hT : (toMath G).IsTree) (a b c : Fin n) :
    ∃ m : Fin n,
      (∃ p : (toMath G).Walk a b, p.IsPath ∧ m∈p.support) ∧
      (∃ p : (toMath G).Walk c a, p.IsPath ∧ m∈p.support) ∧
      (∃ p : (toMath G).Walk c b, p.IsPath ∧ m∈p.support) := by
  classical
  obtain ⟨p,hp,_⟩ := hT.existsUnique_path a b
  obtain ⟨q,hq,_⟩ := hT.existsUnique_path c a
  have hInter : {x∈p.support.toFinset | x∈q.support}.Nonempty := by
    exact ⟨a,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support,q.end_mem_support⟩⟩
  obtain ⟨m,hm,hmq,hfirst⟩ :=
    q.exists_mem_support_forall_mem_support_imp_eq p.support.toFinset hInter
  have hmp : m∈p.support := List.mem_toFinset.mp hm
  let r := q.takeUntil m hmq
  let s := p.dropUntil m hmp
  have hr : r.IsPath := hq.takeUntil hmq
  have hs : s.IsPath := hp.dropUntil hmp
  have hmnot : m∉s.support.tail := by
    have hh := hs.support_nodup
    have hhead : m::s.support.tail=s.support := by
      calc
        m::s.support.tail = (s.support.head s.support_ne_nil)::s.support.tail :=
          congrArg (fun h => h::s.support.tail) s.head_support.symm
        _ = s.support := List.cons_head_tail s.support_ne_nil
    rw [←hhead] at hh
    exact (List.nodup_cons.mp hh).1
  have hdisj : r.support.Disjoint s.support.tail := by
    rw [List.disjoint_left]
    intro x hx hx'
    have hxs : x∈s.support := List.mem_of_mem_tail hx'
    have hxp : x∈p.support := p.support_dropUntil_subset_support hmp hxs
    have he : x=m := hfirst x (List.mem_toFinset.mpr hxp) hx
    exact hmnot (he ▸ hx')
  have hpath : (r.append s).IsPath :=
    (_root_.SimpleGraph.Walk.isPath_append r s).mpr ⟨hr,hs.tail,hdisj⟩
  have hmm : m∈(r.append s).support :=
    r.support_subset_support_append_left s r.end_mem_support
  exact ⟨m,⟨p,hp,hmp⟩,⟨q,hq,hmq⟩,⟨r.append s,hpath,hmm⟩⟩

theorem separated_neigh_distinct (G : Graph n) {m x y a b : Fin n}
    (hx : x∈branch G m a) (hy : y∈branch G m b) (h : Separates G m x y) :
    a≠b := by
  intro he
  subst b
  exact h (((mem_branch G m a x).mp hx).2.2.symm.trans ((mem_branch G m a y).mp hy).2.2)

/-- Under the no-three-branches hypothesis every triple of distinct optimal
attack vertices is collinear: one of the three separates the other two. -/
theorem max_triple_collinear (G : Graph n) (hT : (toMath G).IsTree)
    (hn : 3≤n) (hdeg : ∀ q∈maxSet G, (neighbors G q).card≤3)
    (x y z : Fin n) (hx : x∈maxSet G) (hy : y∈maxSet G) (hz : z∈maxSet G)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    Separates G x y z ∨ Separates G y x z ∨ Separates G z x y := by
  obtain ⟨m,⟨p,hp,hmp⟩,⟨q,hq,hmq⟩,⟨r,hr,hmr⟩⟩ := median_paths G hT x y z
  by_cases hmx : m=x
  · subst m
    exact Or.inl ((separates_symm G x z y).mp (path_mem_separates G hT r hr hmr hxz.symm))
  · by_cases hmy : m=y
    · subst m
      exact Or.inr (Or.inl ((separates_symm G y z x).mp (path_mem_separates G hT q hq hmq hyz.symm)))
    · by_cases hmz : m=z
      · subst m
        exact Or.inr (Or.inr (path_mem_separates G hT p hp hmp hxz))
      · have hsepXY := path_mem_separates G hT p hp hmp (Ne.symm hmx)
        have hsepZX := path_mem_separates G hT q hq hmq (Ne.symm hmz)
        have hsepZY := path_mem_separates G hT r hr hmr (Ne.symm hmz)
        obtain ⟨a,ha,hra⟩ := neighbor_branch_exists G hT m x (Ne.symm hmx)
        obtain ⟨b,hb,hrb⟩ := neighbor_branch_exists G hT m y (Ne.symm hmy)
        obtain ⟨c,hc,hrc⟩ := neighbor_branch_exists G hT m z (Ne.symm hmz)
        have hxa : x∈branch G m a := (mem_branch _ _ _ _).mpr ⟨ha.ne.symm,(Ne.symm hmx),hra⟩
        have hyb : y∈branch G m b := (mem_branch _ _ _ _).mpr ⟨hb.ne.symm,(Ne.symm hmy),hrb⟩
        have hzc : z∈branch G m c := (mem_branch _ _ _ _).mpr ⟨hc.ne.symm,(Ne.symm hmz),hrc⟩
        exact False.elim (no_three_max_branches G hT hn hdeg m a b c x y z
          ((mem_neighbors _ _ _).mpr ha) ((mem_neighbors _ _ _).mpr hb) ((mem_neighbors _ _ _).mpr hc)
          (separated_neigh_distinct G hxa hyb hsepXY)
          (separated_neigh_distinct G hzc hxa hsepZX).symm
          (separated_neigh_distinct G hzc hyb hsepZY).symm
          hxa hyb hzc hx hy hz)

end
end TreeExtremeDestruction.Cat

/- ===== CheapBranch ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators
noncomputable section
variable {n : Nat}

/-- A vertex outside a branch is still connected to the root when any vertex
within that branch is destroyed. -/
theorem outside_branch_reach (G : Graph n) (hT : (toMath G).IsTree)
    (u a q v : Fin n) (ha : a∈neighbors G u) (hq : q∈branch G u a)
    (hv : v∉branch G u a) : (toMath (avoid G q)).Reachable u v := by
  let H := cut G u a
  have ha' := (mem_neighbors _ _ _).mp ha
  have hq' : H.Reachable a q := by
    rw [branch_eq_cut G hT u a ha',mem_compSet] at hq
    exact hq
  have hnu : ¬ H.Reachable u q := fun h => cut_separates G hT u a ha' (h.trans hq'.symm)
  have hvr : H.Reachable u v := by
    rcases cut_covers G hT u a ha' v with hh|hh
    · exact hh
    · apply False.elim (hv ?_)
      rw [branch_eq_cut G hT u a ha',mem_compSet]
      exact hh
  have hr := isolate_reach_of_not_reach H q u v hnu hvr
  rw [←isolate_avoid]
  exact hr.mono (isolate_graph_mono (cut_le G u a) q)

/-- If q inside a branch separates the exterior root from r, the branch at q
containing r is a proper subset of that original branch. -/
theorem nested_branch (G : Graph n) (hT : (toMath G).IsTree)
    (u a q b r : Fin n) (ha : a∈neighbors G u) (hq : q∈branch G u a)
    (hr : r∈branch G q b) (hsep : Separates G q u r) :
    branch G q b⊆(branch G u a).erase q := by
  intro v hv
  refine Finset.mem_erase.mpr ⟨((mem_branch _ _ _ _).mp hv).2.1,?_⟩
  by_contra hnv
  have hu := outside_branch_reach G hT u a q v ha hq hnv
  have hvr := ((mem_branch _ _ _ _).mp hv).2.2.symm.trans ((mem_branch _ _ _ _).mp hr).2.2
  exact hsep (hu.trans hvr)

/-- Two distinct branches at a root have total size at most n-1. -/
theorem two_branch_size_bound (G : Graph n) (hT : (toMath G).IsTree)
    (u a b : Fin n) (ha : a∈neighbors G u) (hb : b∈neighbors G u) (hne : a≠b) :
    (branch G u a).card+(branch G u b).card ≤ n-1 := by
  classical
  rw [←Finset.card_union_of_disjoint (branch_disjoint G hT u ha hb hne)]
  have hsub : branch G u a ∪ branch G u b ⊆ Finset.univ.erase u := by
    intro x hx
    apply Finset.mem_erase.mpr
    rcases Finset.mem_union.mp hx with h|h
    · exact ⟨((mem_branch _ _ _ _).mp h).2.1,Finset.mem_univ _⟩
    · exact ⟨((mem_branch _ _ _ _).mp h).2.1,Finset.mem_univ _⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _=n-1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,Fintype.card_fin]

/-- A separation at p places the two other vertices in distinct branches.
The relevance to one of them is at least the size of the opposite branch. -/
theorem opposite_relevance_lower (G : Graph n) (hT : (toMath G).IsTree)
    (p u r : Fin n) (hup : u≠p) (hrp : r≠p) (hsep : Separates G p u r)
    (β : Nat) (hmin : ∀ b∈neighbors G p, r∈branch G p b → β ≤ (branch G p b).card) :
    β ≤ rel G p u := by
  obtain ⟨a,ha,hra⟩ := neighbor_branch_exists G hT p u hup
  obtain ⟨b,hb,hrb⟩ := neighbor_branch_exists G hT p r hrp
  have hUa : u∈branch G p a := (mem_branch _ _ _ _).mpr ⟨ha.ne.symm,hup,hra⟩
  have hRb : r∈branch G p b := (mem_branch _ _ _ _).mpr ⟨hb.ne.symm,hrp,hrb⟩
  have hab := separated_neigh_distinct G hUa hRb hsep
  have hsum := two_branch_size_bound G hT p a b ((mem_neighbors _ _ _).mpr ha) ((mem_neighbors _ _ _).mpr hb) hab
  have hβ := hmin b ((mem_neighbors _ _ _).mpr hb) hRb
  rw [rel_branch G hUa]
  omega

/-- Choose the smallest branch among directed pairs of maximum-separation
vertices. Collinearity makes that branch contain exactly one other maximizer,
and at most two other maximizers can contribute less than its size. -/
theorem exists_cheap_single_max_branch (G : Graph n) (hT : (toMath G).IsTree)
    (hn : 3 ≤ n) (hdeg : ∀ p∈maxSet G, (neighbors G p).card ≤ 3)
    (hm : 2 ≤ (maxSet G).card) :
    ∃ u∈maxSet G, ∃ b∈neighbors G u, ∃ q∈maxSet G,
      q∈branch G u b ∧
      (∀ p∈maxSet G, p∈branch G u b → p=q) ∧
      ((branch G u b).card:ℝ)<cost G u := by
  classical
  let U := maxSet G
  have hmU : 2 ≤ U.card := hm
  let candidates : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun pair => pair.1∈U ∧ pair.2∈neighbors G pair.1 ∧ ∃ v∈U, v∈branch G pair.1 pair.2)
  have hCand : candidates.Nonempty := by
    have hm' : 1<U.card := by omega
    obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hm'
    obtain ⟨b,hb,hr⟩ := neighbor_branch_exists G hT x y hxy.symm
    refine ⟨(x,b),?_⟩
    simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hx,(mem_neighbors _ _ _).mpr hb,
      y,hy,(mem_branch _ _ _ _).mpr ⟨hb.ne.symm,hxy.symm,hr⟩⟩
  obtain ⟨⟨u,b⟩,hmemb,hminimal⟩ :=
    Finset.exists_min_image candidates (fun pair => (branch G pair.1 pair.2).card) hCand
  have h1 : u∈U ∧ b∈neighbors G u ∧ ∃ q∈U, q∈branch G u b :=
    (Finset.mem_filter.mp hmemb).2
  obtain ⟨hu,hb,q,hq,hqB⟩ := h1
  let β := (branch G u b).card
  have hmin : ∀ p∈U, ∀ a∈neighbors G p, ∀ r∈U, r∈branch G p a → β ≤ (branch G p a).card := by
    intro p hp a ha r hr hB
    exact hminimal (p,a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,ha,r,hr,hB⟩)
  have hqu := ((mem_branch _ _ _ _).mp hqB).2.1
  have hunq : u≠q := hqu.symm
  have honly : ∀ r∈U, r∈branch G u b → r=q := by
    intro r hr hrB
    by_contra! hne
    have hru := ((mem_branch _ _ _ _).mp hrB).2.1
    rcases max_triple_collinear G hT hn hdeg u q r hu hq hr hunq hru.symm hne.symm with h|h|h
    · exact h (((mem_branch _ _ _ _).mp hqB).2.2.symm.trans ((mem_branch _ _ _ _).mp hrB).2.2)
    · obtain ⟨a,ha,hra⟩ := neighbor_branch_exists G hT q r hne
      have hrA : r∈branch G q a := (mem_branch _ _ _ _).mpr ⟨ha.ne.symm,hne,hra⟩
      have hsub := nested_branch G hT u b q a r hb hqB hrA h
      have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hqB)
      exact (not_lt_of_ge (hmin q hq a ((mem_neighbors _ _ _).mpr ha) r hr hrA)) hlt
    · obtain ⟨a,ha,hqa⟩ := neighbor_branch_exists G hT r q hne.symm
      have hqA : q∈branch G r a := (mem_branch _ _ _ _).mpr ⟨ha.ne.symm,hne.symm,hqa⟩
      have hsub := nested_branch G hT u b r a q hb hrB hqA h
      have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hrB)
      exact (not_lt_of_ge (hmin r hr a ((mem_neighbors _ _ _).mpr ha) q hq hqA)) hlt
  refine ⟨u,hu,b,hb,q,hq,hqB,honly,?_⟩
  -- A two-element attack set gives the direct arithmetic estimate.
  by_cases htwo : U.card=2
  · have hset : U={u,q} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
      · rw [Finset.card_pair hunq,htwo]
    have hr1 := large_relevance_degree_three G hT u q hu hqu (hdeg u hu) hn
    have hr2 := large_relevance_degree_three G hT q u hq hunq (hdeg q hq) hn
    have hrel := rel_branch G hqB
    have hβle : β ≤ n := by
      calc β ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
           _=n := by simp
    have hr1' : (rel G u q:ℝ)=(n:ℝ)-(β:ℝ) := by
      rw [hrel,Nat.cast_sub hβle]
    have hc : cost G u=((n:ℝ)-1+(rel G q u:ℝ))/2 := by
      unfold cost
      change (∑ p∈U,(rel G p u:ℝ))/(U.card:ℝ)=_
      rw [hset,Finset.card_pair hunq,Finset.sum_insert (by simp [hunq]),
        Finset.sum_singleton,rel_self,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      norm_num
    rw [hc]
    rw [hr1'] at hr1
    change (β:ℝ)<_
    linarith
  -- Three or more maximizers: a collinear triple gives two separate branches
  -- from some maximizer, so the minimum branch is at most half the tree.
  · have hthree : 2<U.card := by omega
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hthree
    have hpair_bound (p r s : Fin n) (hp : p∈U) (hr : r∈U) (hs : s∈U)
        (hrp : r≠p) (hsp : s≠p) (hsep : Separates G p r s) : 2*β ≤ n-1 := by
      obtain ⟨a,ha,hra⟩ := neighbor_branch_exists G hT p r hrp
      obtain ⟨c,hc,hsc⟩ := neighbor_branch_exists G hT p s hsp
      have hrA : r∈branch G p a := (mem_branch _ _ _ _).mpr ⟨ha.ne.symm,hrp,hra⟩
      have hsC : s∈branch G p c := (mem_branch _ _ _ _).mpr ⟨hc.ne.symm,hsp,hsc⟩
      have hne := separated_neigh_distinct G hrA hsC hsep
      have hsum := two_branch_size_bound G hT p a c ((mem_neighbors _ _ _).mpr ha) ((mem_neighbors _ _ _).mpr hc) hne
      have h1 := hmin p hp a ((mem_neighbors _ _ _).mpr ha) r hr hrA
      have h2 := hmin p hp c ((mem_neighbors _ _ _).mpr hc) s hs hsC
      omega
    have hβ : 2*β ≤ n-1 := by
      rcases max_triple_collinear G hT hn hdeg x y z hx hy hz hxy hxz hyz with h|h|h
      · exact hpair_bound x y z hx hy hz hxy.symm hxz.symm h
      · exact hpair_bound y x z hy hx hz hxy hyz.symm h
      · exact hpair_bound z x y hz hx hy hxz hyz h
    let S := U.erase u
    let Bad := S.filter (fun p => rel G p u<β)
    let Good := S.filter (fun p => ¬rel G p u<β)
    have hbad_sep (x y : Fin n) (hx : x∈Bad) (hy : y∈Bad) (hne : x≠y) :
        Separates G u x y := by
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hxu := Finset.ne_of_mem_erase hxS
      have hyu := Finset.ne_of_mem_erase hyS
      have hxU := Finset.mem_of_mem_erase hxS
      have hyU := Finset.mem_of_mem_erase hyS
      rcases max_triple_collinear G hT hn hdeg u x y hu hxU hyU hxu.symm hyu.symm hne with h|h|h
      · exact h
      · have hh := opposite_relevance_lower G hT x u y hxu.symm hne.symm h β
          (fun a ha hA => hmin x hxU a ha y hyU hA)
        exact False.elim (not_lt_of_ge hh (Finset.mem_filter.mp hx).2)
      · have hh := opposite_relevance_lower G hT y u x hyu.symm hne h β
          (fun a ha hA => hmin y hyU a ha x hxU hA)
        exact False.elim (not_lt_of_ge hh (Finset.mem_filter.mp hy).2)
    have hBad : Bad.card ≤ 2 := by
      by_contra! hh
      obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hh
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hzS := (Finset.mem_filter.mp hz).1
      have hxu := Finset.ne_of_mem_erase hxS
      have hyu := Finset.ne_of_mem_erase hyS
      have hzu := Finset.ne_of_mem_erase hzS
      obtain ⟨a,ha,hra⟩ := neighbor_branch_exists G hT u x hxu
      obtain ⟨b,hb,hrb⟩ := neighbor_branch_exists G hT u y hyu
      obtain ⟨c,hc,hrc⟩ := neighbor_branch_exists G hT u z hzu
      have hxa : x∈branch G u a := (mem_branch _ _ _ _).mpr ⟨ha.ne.symm,hxu,hra⟩
      have hyb : y∈branch G u b := (mem_branch _ _ _ _).mpr ⟨hb.ne.symm,hyu,hrb⟩
      have hzc : z∈branch G u c := (mem_branch _ _ _ _).mpr ⟨hc.ne.symm,hzu,hrc⟩
      exact no_three_max_branches G hT hn hdeg u a b c x y z
        ((mem_neighbors _ _ _).mpr ha) ((mem_neighbors _ _ _).mpr hb) ((mem_neighbors _ _ _).mpr hc)
        (separated_neigh_distinct G hxa hyb (hbad_sep x y hx hy hxy))
        (separated_neigh_distinct G hxa hzc (hbad_sep x z hx hz hxz))
        (separated_neigh_distinct G hyb hzc (hbad_sep y z hy hz hyz))
        hxa hyb hzc (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS) (Finset.mem_of_mem_erase hzS)
    let L : ℝ := ((n:ℝ)+1)/3
    let m : ℝ := (U.card:ℝ)
    let k : ℝ := (Bad.card:ℝ)
    let j : ℝ := (Good.card:ℝ)
    have hbadSum : k*L ≤ ∑ p∈Bad,(rel G p u:ℝ) := by
      calc
        _ = ∑ _p∈Bad,L := by simp [k,nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun p hp => (large_relevance_degree_three G hT p u
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
          (Finset.ne_of_mem_erase (Finset.mem_filter.mp hp).1).symm
          (hdeg p (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)) hn).le
    have hgoodSum : j*(β:ℝ) ≤ ∑ p∈Good,(rel G p u:ℝ) := by
      calc
        _ = ∑ _p∈Good,(β:ℝ) := by simp [j,nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun p hp => by exact_mod_cast (not_lt.mp (Finset.mem_filter.mp hp).2)
    have hcount : k+j+1=m := by
      have hcard := Finset.card_filter_add_card_filter_not (s:=S) (fun p => rel G p u<β)
      have hcard' : Bad.card+Good.card+1=U.card := by
        change Bad.card+Good.card=S.card at hcard
        have hS := Finset.card_erase_add_one hu
        change S.card+1=U.card at hS
        omega
      dsimp [k,j,m]
      exact_mod_cast hcard'
    have hsum : (∑ p∈U,(rel G p u:ℝ)) = (n:ℝ)-1+
        (∑ p∈Bad,(rel G p u:ℝ))+(∑ p∈Good,(rel G p u:ℝ)) := by
      have h := Finset.sum_erase_add U (fun p => (rel G p u:ℝ)) hu
      change (∑ p∈S,(rel G p u:ℝ))+(rel G u u:ℝ)=_ at h
      rw [rel_self,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h
      have hh := Finset.sum_filter_add_sum_filter_not S (fun p => rel G p u<β) (fun p => (rel G p u:ℝ))
      change (∑ p∈Bad,(rel G p u:ℝ))+(∑ p∈Good,(rel G p u:ℝ))=∑ p∈S,(rel G p u:ℝ) at hh
      linarith
    have hk0 : 0 ≤ k := Nat.cast_nonneg _
    have hk2 : k ≤ 2 := by dsimp [k]; exact_mod_cast hBad
    have hj0 : 0 ≤ j := Nat.cast_nonneg _
    have hm0 : 0<m := by dsimp [m]; exact_mod_cast (show 0<U.card by omega)
    have hb2 : (2:ℝ)*(β:ℝ) ≤ (n:ℝ)-1 := by
      have hh : (2:ℝ)*(β:ℝ) ≤ ((n-1:Nat):ℝ) := by exact_mod_cast hβ
      rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh
    have hgap : m*(β:ℝ)<(n:ℝ)-1+k*L+j*(β:ℝ) := by
      by_cases h : (β:ℝ) ≤ L
      · have hmul := mul_nonneg hk0 (sub_nonneg.mpr h)
        nlinarith [(show (3:ℝ) ≤ (n:ℝ) by exact_mod_cast hn)]
      · have hmul := mul_nonneg (sub_nonneg.mpr hk2) (sub_nonneg.mpr (le_of_not_ge h))
        dsimp [L] at hmul ⊢
        nlinarith [(show (3:ℝ) ≤ (n:ℝ) by exact_mod_cast hn)]
    unfold cost
    change (β:ℝ)<(∑ p∈U,(rel G p u:ℝ))/m
    apply (lt_div_iff₀ hm0).mpr
    rw [mul_comm,hsum]
    linarith

end
end TreeExtremeDestruction.Cat

/- ===== MultiFinish ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators
noncomputable section
variable {n : Nat}

theorem totalScore_fixed_branch_upper (G : Graph n) (hT : (toMath G).IsTree)
    (u a : Fin n) (ha : a∈neighbors G u) :
    totalScore G u ≤ 1+(branch G u a).card^2+(n-1-(branch G u a).card)^2 := by
  classical
  let S := neighbors G u
  let f := fun x => (branch G u x).card
  let R := S.erase a
  have hsum : ∑ x∈S,f x=n-1 := branches_sum G hT u
  have hsplit := Finset.sum_erase_add S f ha
  have hrest : ∑ x∈R,f x=n-1-f a := by
    change (∑ x∈R,f x)+f a=∑ x∈S,f x at hsplit
    omega
  have hsq := square_sum_nat R f
  have hsqsplit := Finset.sum_erase_add S (fun x => (f x)^2) ha
  rw [totalScore_branches G hT u]
  change 1+∑ x∈S,(f x)^2 ≤ 1+(f a)^2+(n-1-f a)^2
  rw [←hsqsplit,←hrest]
  change 1+((∑ x∈R,(f x)^2)+(f a)^2) ≤ 1+(f a)^2+(∑ x∈R,f x)^2
  omega

theorem compSet_singleton_of_no_adj (H : _root_.SimpleGraph (Fin n)) (q : Fin n)
    (h : ∀ x, ¬H.Adj q x) : compSet H q={q} := by
  classical
  have hns : H.neighborSet q=∅ := by
    ext x
    simpa using h x
  ext x
  rw [mem_compSet,Finset.mem_singleton]
  constructor
  · intro hr
    by_contra he
    exact _root_.SimpleGraph.not_reachable_of_neighborSet_right_eq_empty he hns hr.symm
  · rintro rfl
    exact .refl _

theorem root_degree_two_not_local_min (G : Graph n) (hT : (toMath G).IsTree)
    (u q a : Fin n) (hqu : G.adj q u=true) (hqa : G.adj q a=true)
    (hne : u≠a) (hN : neighbors G q={u,a})
    (hβ : 3 ≤ (branch G u q).card) :
    squareScore (isolate (cut G u q) a)<squareScore (isolate (cut G u q) q) := by
  classical
  let A := (branch G q u).card
  let B := (branch G u q).card
  let T := (branch G q a).card
  let H := cut G u q
  have hQu : (toMath G).Adj q u := hqu
  have hQa : (toMath G).Adj q a := hqa
  have huq : G.adj u q=true := hQu.symm
  have haq : G.adj a q=true := hQa.symm
  have hsum := opposite_branch_sum G hT q u hqu
  change A+B=n at hsum
  have hcutA := opposite_branch_sum G hT q a hqa
  change T+(branch G a q).card=n at hcutA
  have hsumQ := branches_sum G hT q
  rw [hN,Finset.sum_insert (by simp [hne]),Finset.sum_singleton] at hsumQ
  change A+T=n-1 at hsumQ
  have hTsize : T=B-1 := by omega
  have hqaSize : (branch G a q).card=A+1 := by omega
  have hscoreQ : totalScore G q=1+A^2+(B-1)^2 := by
    rw [totalScore_branches G hT q,hN,Finset.sum_insert (by simp [hne]),Finset.sum_singleton]
    change 1+(A^2+T^2)=_
    rw [hTsize]
    omega
  have hscoreA := totalScore_fixed_branch_upper G hT a q ((mem_neighbors _ _ _).mpr hQa.symm)
  rw [hqaSize] at hscoreA
  have hrest : n-1-(A+1)=B-2 := by omega
  rw [hrest] at hscoreA
  have hHqa : H.Adj q a := by
    unfold H
    rw [←cut_symm G q u]
    exact cut_adj_of_other G hQa hne.symm hQu.ne
  have hsep := cut_separates G hT u q huq
  have hNPa : ∀ x, ¬(isolate H a).Adj q x := by
    intro x hh
    have hGx := cut_le G u q hh.2.2
    have hxN := (mem_neighbors G q x).mpr hGx
    rw [hN] at hxN
    simp at hxN
    rcases hxN with h|h
    · exact hsep (h ▸ hh.2.2).reachable.symm
    · exact hh.2.1 h
  have hcompQ : (compSet (isolate H a) q).card=1 := by
    rw [compSet_singleton_of_no_adj _ _ hNPa,Finset.card_singleton]
  have hnotA : ¬ H.Reachable u a := fun hr => hsep (hr.trans hHqa.symm.reachable)
  have hcompU : (compSet (isolate H a) u).card = A := by
    rw [compSet_isolate_outside H a u hnotA]
    change (compSet (cut G u q) u).card=_
    rw [cut_symm G u q,←branch_eq_cut G hT q u hqu]
  have hjoin : joinContribution H a u q=2*A := by
    simp [joinContribution,hne.symm,hQa.ne.symm,hcompQ,hcompU]
  have hsa : totalScore G a=squareScore (isolate H a)+2*A := by
    rw [totalScore_squareScore,toMath_remove_join_original G u q huq,
      isolated_score_join H a u q hsep,hjoin]
  have hsq : totalScore G q=squareScore (isolate H q) := by
    rw [totalScore_squareScore]
    exact congrArg squareScore (isolate_cut_at_endpoint G q u).symm
  rw [←hsq,hscoreQ]
  have hB3 : 3 ≤ B := hβ
  have hdiff : 1+(A+1)^2+(B-2)^2 < (1+A^2+(B-1)^2)+2*A := by
    have he1 : B-1+1=B := by omega
    have he2 : B-2+2=B := by omega
    nlinarith
  change totalScore G a = squareScore (isolate (cut G u q) a)+2*A at hsa
  rw [hsa] at hscoreA
  omega

/-- Exact original model: no tree with at least two maximal-separation
vertices is an extreme-vertex swap equilibrium for n≥8. -/
theorem multiple_max_no_equilibrium (G : Graph n) (hT : (toMath G).IsTree)
    (hn : 8 ≤ n) (hmulti : 2 ≤ (maxSet G).card) :
    ¬ IsExtremeVertexSE G := by
  classical
  by_cases hbig : ∃ u∈maxSet G, 4 ≤ (neighbors G u).card
  · obtain ⟨u,hu,hdeg⟩ := hbig
    have h := Finset.card_erase_add_one hu
    exact high_degree_max_no_equilibrium G hT u hu (Finset.card_pos.mp (by omega)) hdeg
  · have hdeg : ∀ u∈maxSet G,(neighbors G u).card ≤ 3 := by
      intro u hu
      by_contra! h
      exact hbig ⟨u,hu,h⟩
    obtain ⟨u,hu,b,hb,q,hq,hqB,honly,hcheap⟩ :=
      exists_cheap_single_max_branch G hT (by omega) hdeg hmulti
    have hUb := (mem_neighbors _ _ _).mp hb
    by_cases he : q=b
    · subst q
      have hbu := hUb.symm
      let H := cut G u b
      by_cases hnlocal : ∃ w∈branch G u b,
          squareScore (isolate H w)<squareScore (isolate H b)
      · obtain ⟨w,hw,hs⟩ := hnlocal
        exact cheap_branch_root_not_local_min G hT u b w hUb hw hq hcheap hs
      · have hLocal : ∀ p∈branch G u b,
          squareScore (isolate H b) ≤ squareScore (isolate H p) := by
          intro p hp
          by_contra! h
          exact hnlocal ⟨p,hp,h⟩
        let A := (branch G b u).card
        let B := (branch G u b).card
        have hsum := opposite_branch_sum G hT b u hbu
        change A+B=n at hsum
        have hrA := large_relevance_degree_three G hT u b hu hUb.ne.symm (hdeg u hu) (by omega)
        have hrB := large_relevance_degree_three G hT b u hq hUb.ne (hdeg b hq) (by omega)
        have hrelA := rel_branch G (root_in_branch G u b hUb.ne.symm)
        have hrelB := rel_branch G (root_in_branch G b u hUb.ne)
        have heA : rel G u b=A := by rw [hrelA]; change n-B=A; omega
        have heB : rel G b u=B := by rw [hrelB]; change n-A=B; omega
        rw [heA] at hrA
        rw [heB] at hrB
        have hB3 : 3 ≤ B := by
          by_contra! h
          have h' : (B:ℝ) ≤ 2 := by exact_mod_cast (show B ≤ 2 by omega)
          linarith [(show (8:ℝ) ≤ (n:ℝ) by exact_mod_cast hn)]
        let C := (neighbors G b).erase u
        have huN : u∈neighbors G b := (mem_neighbors _ _ _).mpr hbu
        have hCcard := Finset.card_erase_add_one huN
        have hC2 : C.card ≤ 2 := by
          change ((neighbors G b).erase u).card ≤ 2
          have hh := hdeg b hq
          omega
        have hsumC : ∑ a∈C,(branch G b a).card=B-1 := by
          have hsplit := Finset.sum_erase_add (neighbors G b) (fun a => (branch G b a).card) huN
          rw [branches_sum G hT b] at hsplit
          change (∑ a∈C,(branch G b a).card)+A=n-1 at hsplit
          omega
        have hCne : C.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hsumC
          omega
        by_cases hc1 : C.card=1
        · obtain ⟨a,he⟩ := Finset.card_eq_one.mp hc1
          have haN := Finset.mem_of_mem_erase (show a∈C by simp [he])
          have hau := Finset.ne_of_mem_erase (show a∈C by simp [he])
          have hN : neighbors G b={u,a} := by
            rw [←Finset.insert_erase huN]
            change insert u C={u,a}
            rw [he]
          have hbad := root_degree_two_not_local_min G hT u b a hbu ((mem_neighbors _ _ _).mp haN) hau.symm hN hB3
          have hcut : (cut G u b).Adj b a := by
            rw [←cut_symm G b u]
            exact cut_adj_of_other G ((mem_neighbors _ _ _).mp haN) hau hbu.ne
          have haB : a∈branch G u b := by
            rw [branch_eq_cut G hT u b hUb,mem_compSet]
            exact hcut.reachable
          exact False.elim ((not_lt_of_ge (hLocal a haB)) hbad)
        · have hCeq : C.card=2 := by have := Finset.card_pos.mpr hCne; omega
          obtain ⟨a,c,hac,hC⟩ := Finset.card_eq_two.mp hCeq
          have haC : a∈C := by simp [hC]
          have hcC : c∈C := by simp [hC]
          have hau := Finset.ne_of_mem_erase haC
          have hcu := Finset.ne_of_mem_erase hcC
          have ha := (mem_neighbors _ _ _).mp (Finset.mem_of_mem_erase haC)
          have hc := (mem_neighbors _ _ _).mp (Finset.mem_of_mem_erase hcC)
          rw [hC,Finset.sum_pair hac] at hsumC
          have hmul := Finset.card_erase_add_one hq
          have hmulti' : ((maxSet G).erase b).Nonempty := Finset.card_pos.mp (by omega)
          by_cases hsmall : (branch G b a).card ≤ (branch G b c).card
          · have ht : 2*(branch G b a).card ≤ B-1 := by omega
            have ht' : (2:ℝ)*((branch G b a).card:ℝ) ≤ (B:ℝ)-1 := by
              have ht0 : (2:ℝ)*((branch G b a).card:ℝ) ≤ ((B-1:Nat):ℝ) := by exact_mod_cast ht
              rwa [Nat.cast_sub (by omega : 1 ≤ B),Nat.cast_one] at ht0
            have hsumR : (A:ℝ)+(B:ℝ)=(n:ℝ) := by exact_mod_cast hsum
            have hlt : (branch G b a).card<A := by exact_mod_cast (show ((branch G b a).card:ℝ)<(A:ℝ) from by linarith)
            exact local_root_repair_no_equilibrium G hT u b a c hq hbu ha hc hau.symm hcu.symm hac hmulti' honly hlt hLocal
          · have ht : 2*(branch G b c).card ≤ B-1 := by omega
            have ht' : (2:ℝ)*((branch G b c).card:ℝ) ≤ (B:ℝ)-1 := by
              have ht0 : (2:ℝ)*((branch G b c).card:ℝ) ≤ ((B-1:Nat):ℝ) := by exact_mod_cast ht
              rwa [Nat.cast_sub (by omega : 1 ≤ B),Nat.cast_one] at ht0
            have hsumR : (A:ℝ)+(B:ℝ)=(n:ℝ) := by exact_mod_cast hsum
            have hlt : (branch G b c).card<A := by exact_mod_cast (show ((branch G b c).card:ℝ)<(A:ℝ) from by linarith)
            exact local_root_repair_no_equilibrium G hT u b c a hq hbu hc ha hcu.symm hau.symm hac.symm hmulti' honly hlt hLocal
    · exact cheap_branch_nonroot_max G hT u b q hUb hqB hq he hcheap

end
end TreeExtremeDestruction.Cat

/- ===== Leaf ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators Sym2
noncomputable section
variable {n : Nat}

def Leaf (H : _root_.SimpleGraph (Fin n)) (w : Fin n) : Prop :=
  ∃ v, H.Adj w v ∧ ∀ x,H.Adj w x → x=v

theorem leaf_path_avoids (H : _root_.SimpleGraph (Fin n)) {w x y : Fin n}
    (hLeaf : Leaf H w) (hx : x≠w) (hy : y≠w)
    (p : H.Walk x y) (hp : p.IsPath) : w∉p.support := by
  classical
  intro hm
  let s := p.takeUntil w hm
  let t := p.dropUntil w hm
  have hn1 : ¬s.Nil := s.not_nil_of_ne hx
  have hn2 : ¬t.Nil := t.not_nil_of_ne hy.symm
  obtain ⟨v,hv,huniq⟩ := hLeaf
  have he : s.penultimate=t.snd :=
    (huniq _ (s.adj_penultimate hn1).symm).trans (huniq _ (t.adj_snd hn2)).symm
  have hpath : (s.append t).IsPath := by
    change ((p.takeUntil w hm).append (p.dropUntil w hm)).IsPath
    rw [p.take_spec hm]
    exact hp
  have hd := ((_root_.SimpleGraph.Walk.isPath_append s t).mp hpath).2.2
  have hmem : s.penultimate∈s.support := List.mem_of_mem_dropLast (s.penultimate_mem_dropLast_support hn1)
  have hmem' : t.snd∈t.support.tail := t.snd_mem_tail_support hn2
  rw [←he] at hmem'
  exact List.disjoint_left.mp hd hmem hmem'

theorem isolate_reach_of_walk {H : _root_.SimpleGraph (Fin n)} {w x y : Fin n}
    (p : H.Walk x y) (hw : w∉p.support) : (isolate H w).Reachable x y := by
  induction p with
  | nil => exact .refl _
  | @cons a b c h p ih =>
    have ha : a≠w := by intro he; exact hw (by simp [he])
    have htail : w∉p.support := by intro he; exact hw (by simp [he])
    have hb : b≠w := by intro he; exact htail (he ▸ p.start_mem_support)
    exact (_root_.SimpleGraph.Adj.reachable (show (isolate H w).Adj a b from ⟨ha,hb,h⟩)).trans (ih htail)

theorem leaf_compSet_isolate (H : _root_.SimpleGraph (Fin n)) (w x : Fin n)
    (hLeaf : Leaf H w) (hx : x≠w) :
    compSet (isolate H w) x=(compSet H x).erase w := by
  classical
  have hns : (isolate H w).neighborSet w=∅ := by
    ext y
    change (w≠w ∧ y≠w ∧ H.Adj w y) ↔ _
    simp
  ext y
  rw [mem_compSet,Finset.mem_erase,mem_compSet]
  constructor
  · intro hr
    refine ⟨?_,hr.mono (isolate_le H w)⟩
    intro he
    exact _root_.SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hx hns (he ▸ hr)
  · rintro ⟨hy,hr⟩
    let p := hr.some.toPath
    exact isolate_reach_of_walk p.val (leaf_path_avoids H hLeaf hx hy p.val p.isPath)

/-- Every nonempty tree branch of an original tree has a leaf of that tree.
Take one of two leaves of the cut component distinct from the attachment root,
or the attachment root itself if the component is a singleton. -/
theorem branch_has_leaf (G : Graph n) (hT : (toMath G).IsTree)
    (u b : Fin n) (hb : G.adj u b=true) :
    ∃ w∈branch G u b, Leaf (toMath G) w := by
  classical
  let H := cut G u b
  let C := H.connectedComponentMk b
  have hB : ∀ x : Fin n, x∈C.supp ↔ x∈branch G u b := by
    intro x
    rw [branch_eq_cut G hT u b hb,mem_compSet]
    change x∈(H.connectedComponentMk b).supp ↔ H.Reachable b x
    rw [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff,_root_.SimpleGraph.ConnectedComponent.eq]
    exact _root_.SimpleGraph.reachable_comm
  by_cases hsing : ∀ x∈branch G u b,x=b
  · refine ⟨b,root_in_branch G u b (show (toMath G).Adj u b from hb).ne.symm,u,
      (show (toMath G).Adj u b from hb).symm,?_⟩
    intro x hx
    by_contra hx'
    have hcut : H.Adj b x := by
      unfold H cut
      rw [removeEdge_exact,_root_.SimpleGraph.deleteEdges_adj]
      refine ⟨hx,?_⟩
      simp [Prod.mk.injEq,hx',(show (toMath G).Adj u b from hb).ne.symm]
    have hxb : x∈branch G u b := by
      rw [branch_eq_cut G hT u b hb,mem_compSet]
      exact hcut.reachable
    exact hx.ne (hsing x hxb).symm
  · push_neg at hsing
    obtain ⟨y,hy,hne⟩ := hsing
    have hbC : b∈C.supp := (hB b).mpr (root_in_branch G u b (show (toMath G).Adj u b from hb).ne.symm)
    have hyC : y∈C.supp := (hB y).mpr hy
    letI : Nontrivial C := ⟨⟨⟨y,hyC⟩,⟨b,hbC⟩,fun he => hne (congrArg Subtype.val he)⟩⟩
    have hTreeC : C.toSimpleGraph.IsTree :=
      (_root_.SimpleGraph.IsAcyclic.anti (cut_le G u b) hT.isAcyclic).isTree_connectedComponent C
    obtain ⟨x,y,hxy,hx,hy⟩ := hTreeC.exists_ne_and_degree_eq_one
    have hpick : ∃ v : C, v.val≠b ∧ C.toSimpleGraph.degree v=1 := by
      by_cases h : x.val=b
      · refine ⟨y,?_,hy⟩
        intro he
        apply hxy
        exact Subtype.ext (h.trans he.symm)
      · exact ⟨x,h,hx⟩
    obtain ⟨v,hvb,hdeg⟩ := hpick
    have hvB : v.val∈branch G u b := (hB v.val).mp v.property
    have hvu := ((mem_branch _ _ _ _).mp hvB).2.1
    obtain ⟨z,hz,huniq⟩ := _root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    refine ⟨v.val,hvB,z.val,(cut_le G u b) hz,?_⟩
    intro x hx
    have hxH : H.Adj v.val x := by
      have he : H.Adj v.val x = ((toMath G).deleteEdges {s(u,b)}).Adj v.val x :=
        congrArg (fun K : _root_.SimpleGraph (Fin n) => K.Adj v.val x) (removeEdge_exact G u b)
      apply he.mpr
      rw [_root_.SimpleGraph.deleteEdges_adj]
      refine ⟨hx,?_⟩
      simp [Prod.mk.injEq,hvu,hvb]
    have hxC := C.mem_supp_of_adj_mem_supp v.property hxH
    exact congrArg Subtype.val (huniq ⟨x,hxC⟩ hxH)

theorem leaf_score (G : Graph n) (hT : (toMath G).IsTree) (w : Fin n)
    (hw : Leaf (toMath G) w) :
    totalScore G w=1+(n-1)^2 := by
  classical
  obtain ⟨z,hz,huniq⟩ := hw
  have hN : neighbors G w={z} := by
    ext x
    rw [mem_neighbors,Finset.mem_singleton]
    exact ⟨huniq x,fun h=>h.symm ▸ hz⟩
  have hs := branches_sum G hT w
  rw [hN,Finset.sum_singleton] at hs
  rw [totalScore_branches G hT w,hN,Finset.sum_singleton,hs]

end
end TreeExtremeDestruction.Cat

/- ===== UniqueDegreeTwo ===== -/
open Finset BigOperators
set_option maxHeartbeats 2000000
namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
noncomputable section
variable {n : Nat}
theorem root_degree_two_internal_bound (G : Graph n) (hT : (toMath G).IsTree)
    (u q a : Fin n) (hqu : G.adj q u=true) (hqa : G.adj q a=true)
    (hne : u≠a) (hN : neighbors G q={u,a})
    (hβ : 3  ≤  (branch G u q).card) :
    squareScore (isolate (cut G u q) a)+2*(branch G q u).card  ≤ 
      1+((branch G q u).card+1)^2+((branch G u q).card-2)^2 := by
  classical
  let A := (branch G q u).card
  let B := (branch G u q).card
  let T := (branch G q a).card
  let H := cut G u q
  have hQu : (toMath G).Adj q u := hqu
  have hQa : (toMath G).Adj q a := hqa
  have huq : G.adj u q=true := hQu.symm
  have haq : G.adj a q=true := hQa.symm
  have hsum := opposite_branch_sum G hT q u hqu
  change A+B=n at hsum
  have hcutA := opposite_branch_sum G hT q a hqa
  change T+(branch G a q).card=n at hcutA
  have hsumQ := branches_sum G hT q
  rw [hN,Finset.sum_insert (by simp [hne]),Finset.sum_singleton] at hsumQ
  change A+T=n-1 at hsumQ
  have hTsize : T=B-1 := by omega
  have hqaSize : (branch G a q).card=A+1 := by omega
  have hscoreQ : totalScore G q=1+A^2+(B-1)^2 := by
    rw [totalScore_branches G hT q,hN,Finset.sum_insert (by simp [hne]),Finset.sum_singleton]
    change 1+(A^2+T^2)=_
    rw [hTsize]
    omega
  have hscoreA := totalScore_fixed_branch_upper G hT a q ((mem_neighbors _ _ _).mpr hQa.symm)
  rw [hqaSize] at hscoreA
  have hrest : n-1-(A+1)=B-2 := by omega
  rw [hrest] at hscoreA
  have hHqa : H.Adj q a := by
    unfold H
    rw [←cut_symm G q u]
    exact cut_adj_of_other G hQa hne.symm hQu.ne
  have hsep := cut_separates G hT u q huq
  have hNPa : ∀ x, ¬(isolate H a).Adj q x := by
    intro x hh
    have hGx := cut_le G u q hh.2.2
    have hxN := (mem_neighbors G q x).mpr hGx
    rw [hN] at hxN
    simp at hxN
    rcases hxN with h|h
    · exact hsep (h ▸ hh.2.2).reachable.symm
    · exact hh.2.1 h
  have hcompQ : (compSet (isolate H a) q).card=1 := by
    rw [compSet_singleton_of_no_adj _ _ hNPa,Finset.card_singleton]
  have hnotA : ¬ H.Reachable u a := fun hr => hsep (hr.trans hHqa.symm.reachable)
  have hcompU : (compSet (isolate H a) u).card = A := by
    rw [compSet_isolate_outside H a u hnotA]
    change (compSet (cut G u q) u).card=_
    rw [cut_symm G u q,←branch_eq_cut G hT q u hqu]
  have hjoin : joinContribution H a u q=2*A := by
    simp [joinContribution,hne.symm,hQa.ne.symm,hcompQ,hcompU]
  have hsa : totalScore G a=squareScore (isolate H a)+2*A := by
    rw [totalScore_squareScore,toMath_remove_join_original G u q huq,
      isolated_score_join H a u q hsep,hjoin]
  change squareScore (isolate H a)+2*A  ≤  1+(A+1)^2+(B-2)^2
  rw [←hsa]
  exact hscoreA

theorem singleton_max_strict (G : Graph n) (u v : Fin n)
    (hU : maxSet G={u}) (hv : v≠u) : totalScore G u<totalScore G v := by
  have hu : u∈maxSet G := by rw [hU];simp
  have hle := (maxSet_mem_iff G u).mp hu v
  by_contra! h
  have hvM : v∈maxSet G := (maxSet_mem_iff G v).mpr
    (fun x => h.trans ((maxSet_mem_iff G u).mp hu x))
  rw [hU,Finset.mem_singleton] at hvM
  exact hv hvM

theorem singleton_max_cost (G : Graph n) (u v : Fin n)
    (hU : maxSet G={u}) : cost G v=(rel G u v:ℝ) := by
  simp [cost,hU]

theorem positive_square_sum_two {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι→Nat) (hf : ∀ i∈S,0<f i) (hS : 2 ≤ S.card) :
    ∑ i∈S,f i^2  ≤  ((∑ i∈S,f i)-1)^2+1 := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  let R := S.erase a
  have hR : R.Nonempty := by
    have hh := Finset.card_erase_add_one ha
    apply Finset.card_pos.mp
    change 0<(S.erase a).card
    omega
  obtain ⟨b,hb⟩ := hR
  let r := ∑ i∈R,f i
  have hr : 0<r := (hf b (Finset.mem_of_mem_erase hb)).trans_le (Finset.single_le_sum (fun _ _=>Nat.zero_le _) hb)
  have hp := hf a ha
  have hQ := square_sum_nat R f
  have hsum : ∑ i∈S,f i=r+f a := (Finset.sum_erase_add S f ha).symm
  have hsq := Finset.sum_erase_add S (fun i=>f i^2) ha
  rw [←hsq,hsum]
  change (∑ i∈R,f i^2)+f a^2 ≤ (r+f a-1)^2+1
  have h1 : r-1+1=r := by omega
  have h2 : f a-1+1=f a := by omega
  have h3 : r+f a-1+1=r+f a := by omega
  change (∑ i∈R,f i^2) ≤ r^2 at hQ
  nlinarith [h1,h2,h3,Nat.zero_le ((r-1)*(f a-1))]

/-- The sole maximizer of degree two must have two equal branches. Its larger
branch root must also have precisely one child. Reattaching to that child
strictly lowers the minimum separation score and improves the maximizer. -/
theorem unique_degree_two_ordered (G : Graph n) (hT : (toMath G).IsTree)
    (hn : 8 ≤ n) (u a b : Fin n) (hU : maxSet G={u})
    (ha : G.adj u a=true) (hb : G.adj u b=true) (hne : a≠b)
    (hN : neighbors G u={a,b})
    (hsmall : (branch G u a).card ≤ (branch G u b).card) : ¬ IsExtremeVertexSE G := by
  classical
  let α := (branch G u a).card
  let β := (branch G u b).card
  have hUa : (toMath G).Adj u a := ha
  have hUb : (toMath G).Adj u b := hb
  have hbu : G.adj b u=true := hUb.symm
  have hsum := branches_sum G hT u
  rw [hN,Finset.sum_pair hne] at hsum
  change α+β=n-1 at hsum
  have hscoreU : totalScore G u=1+α^2+β^2 := by
    rw [totalScore_branches G hT u,hN,Finset.sum_pair hne]
    change 1+(α^2+β^2)=_
    ring
  have hBs := opposite_branch_sum G hT u b hb
  change β+(branch G b u).card=n at hBs
  have hbranch : (branch G b u).card=α+1 := by omega
  have hscoreB := totalScore_fixed_branch_upper G hT b u ((mem_neighbors _ _ _).mpr hUb.symm)
  rw [hbranch] at hscoreB
  have hrest : n-1-(α+1)=β-1 := by omega
  rw [hrest] at hscoreB
  have hstrict := singleton_max_strict G u b hU hUb.ne.symm
  rw [hscoreU] at hstrict
  have heq : α=β := by
    by_contra! hne'
    have hαβ : α+1 ≤ β := by change α ≤ β at hsmall; omega
    have hdiff : (α+1)^2+(β-1)^2 ≤ α^2+β^2 := by
      have hβ' : β-1+1=β := by omega
      nlinarith only [hαβ,hβ']
    omega
  have hβ4 : 4 ≤ β := by omega
  let C := (neighbors G b).erase u
  have huN : u∈neighbors G b := (mem_neighbors _ _ _).mpr hUb.symm
  have hsumC : ∑ a∈C,(branch G b a).card=β-1 := by
    have hsplit := Finset.sum_erase_add (neighbors G b) (fun a=>(branch G b a).card) huN
    rw [branches_sum G hT b,hbranch] at hsplit
    change (∑ a∈C,(branch G b a).card)+(α+1)=n-1 at hsplit
    omega
  have hCne : C.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hsumC
    omega
  have hC1 : C.card=1 := by
    by_contra! h
    have hpos := Finset.card_pos.mpr hCne
    have hC2 : 2 ≤ C.card := by omega
    have hposVal : ∀ i∈C, 0<(branch G b i).card := by
      intro i hi
      have hh := (mem_neighbors G b i).mp (Finset.mem_of_mem_erase hi)
      exact Finset.card_pos.mpr ⟨i,root_in_branch G b i hh.ne.symm⟩
    have hsq := positive_square_sum_two C (fun i=>(branch G b i).card) hposVal hC2
    rw [hsumC] at hsq
    have hscore : totalScore G b = 1+(α+1)^2+∑ i∈C,(branch G b i).card^2 := by
      rw [totalScore_branches G hT b,←Finset.sum_erase_add (neighbors G b) (fun x=>(branch G b x).card^2) huN,hbranch]
      change 1+((∑ x∈C,(branch G b x).card^2)+(α+1)^2)=_
      ring
    rw [hscore,heq] at hstrict
    have hdiff : (β+1)^2+1+(β-2)^2<2*β^2 := by
      have hβ1 : β-1+1=β := by omega
      have hβ2 : β-2+2=β := by omega
      nlinarith only [hβ1,hβ2,hβ4]
    have har : β-1-1=β-2 := by omega
    rw [har] at hsq
    omega
  obtain ⟨w,hwC⟩ := Finset.card_eq_one.mp hC1
  have hwMem : w∈C := by simp [hwC]
  have hwu := Finset.ne_of_mem_erase hwMem
  have hwb := (mem_neighbors G b w).mp (Finset.mem_of_mem_erase hwMem)
  have hNb : neighbors G b={u,w} := by
    rw [←Finset.insert_erase huN]
    change insert u C=_
    rw [hwC]
  have hbound := root_degree_two_internal_bound G hT u b w hbu hwb hwu.symm hNb (by change 3 ≤ β; omega)
  rw [hbranch] at hbound
  have hdiff : 1+(β+2)^2+(β-2)^2 < (1+β^2+β^2)+2*(β+1) := by
    have hh : β-2+2=β := by omega
    nlinarith only [hh,hβ4]
  have hh : squareScore (isolate (cut G u b) w)<totalScore G u := by
    rw [hscoreU,heq]
    change squareScore (isolate (cut G u b) w)+2*(α+1) ≤ 1+(α+1+1)^2+(β-2)^2 at hbound
    rw [heq] at hbound
    change squareScore (isolate (cut G u b) w)+2*(β+1) ≤ 1+(β+2)^2+(β-2)^2 at hbound
    omega
  have hHw : (cut G u b).Adj b w := by
    rw [←cut_symm G b u]
    exact cut_adj_of_other G hwb hwu hUb.ne.symm
  have hwB : w∈branch G u b := by
    rw [branch_eq_cut G hT u b hb,mem_compSet]
    exact hHw.reachable
  have hnew : totalScore (G.swap u b w) w=squareScore (isolate (cut G u b) w) := by
    have hnB := cut_separates G hT u b hb
    rw [totalScore_squareScore,toMath_swap,isolated_score_join _ _ _ _
      (fun hr => hnB (hr.trans hHw.symm.reachable))]
    simp [joinContribution]
  have hcheap : ((branch G u b).card:ℝ)<cost G u := by
    rw [singleton_max_cost G u u hU,rel_self,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    change (β:ℝ)<(n:ℝ)-1
    have hh : (2:ℝ)*(β:ℝ)=(n:ℝ)-1 := by
      rw [heq] at hsum
      have h0 : (β:ℝ)+(β:ℝ)=((n-1:Nat):ℝ) := by exact_mod_cast hsum
      rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,←two_mul] at h0
    linarith [(show (4:ℝ) ≤ (β:ℝ) by exact_mod_cast hβ4)]
  apply reattach_improves_of_lower_score G hT u b w hb hwB hwb.ne.symm hcheap
  refine ⟨w,hwB,?_⟩
  intro p hp
  rw [hU,Finset.mem_singleton] at hp
  rwa [hnew,hp]

theorem unique_degree_two_no_equilibrium (G : Graph n) (hT : (toMath G).IsTree)
    (hn : 8 ≤ n) (u : Fin n) (hU : maxSet G={u}) (hdeg : (neighbors G u).card=2) :
    ¬ IsExtremeVertexSE G := by
  obtain ⟨a,b,hne,hN⟩ := Finset.card_eq_two.mp hdeg
  have ha := (mem_neighbors G u a).mp (by simp [hN])
  have hb := (mem_neighbors G u b).mp (by simp [hN])
  rcases le_total (branch G u a).card (branch G u b).card with h|h
  · exact unique_degree_two_ordered G hT hn u a b hU ha hb hne hN h
  · exact unique_degree_two_ordered G hT hn u b a hU hb ha hne.symm (hN.trans (Finset.pair_comm a b)) h

end
end TreeExtremeDestruction.Cat

/- ===== UniqueMigration ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators Sym2
noncomputable section
variable {n : Nat}

/-- For any receiver in a distinct branch, the old attachment root merges the
two branches in its destruction score. -/
theorem swap_root_score_any (G : Graph n) (hT : (toMath G).IsTree) (u a b w : Fin n)
    (ha : a∈neighbors G u) (hb : b∈neighbors G u) (hne : a≠b) (hw : w∈branch G u b) :
    totalScore (G.swap a u w) u =
      totalScore G u + 2*(branch G u a).card*(branch G u b).card := by
  have hAu := ((mem_neighbors _ _ _).mp ha).symm
  have hBu := (mem_neighbors _ _ _).mp hb
  have hwu := ((mem_branch _ _ _ _).mp hw).2.1
  have hbc : (cut G a u).Reachable u w := by
    rw [←cut_symm G u a]
    have h1 := (cut_adj_of_other G hBu hne.symm hAu.ne.symm).reachable
    exact h1.trans (((mem_branch _ _ _ _).mp hw).2.2.mono (cut_avoid_le G u a))
  have hf := swap_score_formula G hT a u w u hAu hbc
  change totalScore (G.swap a u w) u + joinContribution (cut G a u) u a u =
    totalScore G u + joinContribution (cut G a u) u a w at hf
  have hfa : (compSet (isolate (cut G a u) u) a).card=(branch G u a).card := by
    rw [isolate_cut_at_endpoint,isolate_avoid,compCard_eq,branch_card_component G u a hAu.ne]
  have hfb : (compSet (isolate (cut G a u) u) w).card=(branch G u b).card := by
    rw [isolate_cut_at_endpoint,isolate_avoid,compCard_eq,branch_card_at_member G hw]
  simpa [joinContribution,hAu.ne.symm,hwu.symm,hfa,hfb] using hf

theorem receiver_score_decreases (G : Graph n) (hT : (toMath G).IsTree) (u a b w : Fin n)
    (ha : a∈neighbors G u) (hb : b∈neighbors G u) (hne : a≠b) (hw : w∈branch G u b)
    (hrest : (branch G u b).card < (exterior G u a b).card) :
    totalScore (G.swap a u w) b < totalScore G b := by
  classical
  let A := branch G u a
  let B := branch G u b
  let H := cut G a u
  have hAu := ((mem_neighbors _ _ _).mp ha).symm
  have hBu := (mem_neighbors _ _ _).mp hb
  have hbc : H.Reachable u w := by
    unfold H; rw [←cut_symm G u a]
    exact (cut_adj_of_other G hBu hne.symm hAu.ne.symm).reachable.trans
      (((mem_branch _ _ _ _).mp hw).2.2.mono (cut_avoid_le G u a))
  have hn := cut_separates G hT a u hAu
  have hbn : ¬H.Reachable a b := fun hr => hn (hr.trans (by
    unfold H; rw [←cut_symm G u a]
    exact (cut_adj_of_other G hBu hne.symm hAu.ne.symm).reachable.symm))
  have hcompA : compSet (isolate H b) a=A := by
    rw [compSet_isolate_outside H b a hbn]
    change compSet (cut G a u) a=branch G u a
    rw [←cut_symm G u a,branch_eq_cut G hT u a hAu.symm]
  have hApos : 0<A.card := Finset.card_pos.mpr ⟨a,root_in_branch G u a hAu.ne⟩
  have he : exterior G u a b⊆compSet (isolate H b) u := by
    intro x hx
    rw [mem_compSet]
    change (isolate (cut G a u) b).Reachable u x
    rw [←cut_symm G u a]
    exact exterior_reachable G hT u a b b x ha hb hne
      (Finset.mem_union_right A (root_in_branch G u b hBu.ne.symm)) hx
  have hcompU := Finset.card_le_card he
  have hco : compSet (isolate H b) w⊆B := by
    have hle : isolate H b  ≤  cut G u b := by
      rw [cut_symm G u b]
      exact (isolate_graph_mono (cut_le G a u) b).trans
        ((show isolate (toMath G) b  ≤  cut G b u by rw [isolate_avoid];exact cut_avoid_le G b u))
    have hwr : (cut G u b).Reachable b w := by
      rw [branch_eq_cut G hT u b hBu,mem_compSet] at hw
      exact hw
    have hC : compSet (cut G u b) w=B := by
      rw [compSet_eq _ hwr.symm,←branch_eq_cut G hT u b hBu]
    rw [←hC]
    exact compSet_mono hle w
  have hcw := Finset.card_le_card hco
  have hcont : joinContribution H b a w < joinContribution H b a u := by
    unfold joinContribution
    rw [if_neg (show ¬(b=a ∨ b=u) from fun h=>h.elim hne.symm hBu.ne.symm),
      hcompA]
    by_cases hbw : b=w
    · rw [if_pos (show b=a ∨ b=w from Or.inr hbw)]
      exact Nat.mul_pos (Nat.mul_pos (by decide) hApos)
        (Finset.card_pos.mpr ⟨u,(mem_compSet _ _ _).mpr (.refl _)⟩)
    · rw [if_neg (show ¬(b=a ∨ b=w) from fun h=>h.elim hne.symm hbw)]
      exact Nat.mul_lt_mul_of_pos_left
        (hcw.trans_lt (hrest.trans_le hcompU)) (Nat.mul_pos (by decide) hApos)
  have hf := swap_score_formula G hT a u w b hAu hbc
  change totalScore (G.swap a u w) b+joinContribution H b a u =
    totalScore G b+joinContribution H b a w at hf
  omega

/-- The isolated leaf's new score consists of the squared sizes of the two
separated sides and the destroyed singleton. -/
theorem leaf_receiver_score (G : Graph n) (hT : (toMath G).IsTree)
    (u a b w : Fin n) (ha : a∈neighbors G u) (hb : b∈neighbors G u) (hne : a≠b)
    (hw : w∈branch G u b) (hLeaf : Leaf (toMath G) w) :
    totalScore (G.swap a u w) w=
      1+(branch G u a).card^2+(n-(branch G u a).card-1)^2 := by
  classical
  let A := branch G u a
  let H := cut G a u
  have hAu := ((mem_neighbors _ _ _).mp ha).symm
  have hBu := (mem_neighbors _ _ _).mp hb
  have hwu := ((mem_branch _ _ _ _).mp hw).2.1
  have hwa : w≠a := by
    intro he
    have haB := he ▸ hw
    exact Finset.disjoint_left.mp (branch_disjoint G hT u ha hb hne)
      (root_in_branch G u a hAu.ne) haB
  have hbc : H.Reachable u w := by
    unfold H; rw [←cut_symm G u a]
    exact (cut_adj_of_other G hBu hne.symm hAu.ne.symm).reachable.trans
      (((mem_branch _ _ _ _).mp hw).2.2.mono (cut_avoid_le G u a))
  have hn := cut_separates G hT a u hAu
  have hn' : ¬H.Reachable a w := fun hr=>hn (hr.trans hbc.symm)
  have hca : compSet (isolate H w) a=A := by
    rw [compSet_isolate_outside H w a hn']
    change compSet (cut G a u) a=branch G u a
    rw [←cut_symm G u a,branch_eq_cut G hT u a hAu.symm]
  have hcu : (compSet H u).card=n-A.card := by
    change (compSet (cut G a u) u).card=n-A.card
    rw [←branch_eq_cut G hT a u hAu]
    have hs := opposite_branch_sum G hT u a hAu.symm
    change A.card+(branch G a u).card=n at hs
    omega
  have hwc : w∈compSet H u := (mem_compSet _ _ _).mpr hbc
  have hLeafH : Leaf H w := by
    obtain ⟨z,hz,huniq⟩ := hLeaf
    refine ⟨z,?_,?_⟩
    · unfold H cut
      rw [removeEdge_exact,_root_.SimpleGraph.deleteEdges_adj]
      refine ⟨hz,?_⟩
      simp [Prod.mk.injEq,hwa,hwu]
    · intro x hx
      exact huniq x (cut_le G a u hx)
  have hW : (compSet (isolate H w) u).card=n-A.card-1 := by
    rw [leaf_compSet_isolate H w u hLeafH hwu.symm,Finset.card_erase_of_mem hwc,hcu]
  have hcont : joinContribution H w a u=2*A.card*(n-A.card-1) := by
    simp [joinContribution,hwa,hwu,hca,hW]
  have hf := swap_score_formula G hT a u w w hAu hbc
  change totalScore (G.swap a u w) w + joinContribution H w a u =
    totalScore G w + joinContribution H w a w at hf
  rw [hcont,leaf_score G hT w hLeaf,show joinContribution H w a w=0 by simp [joinContribution],add_zero] at hf
  have hcpos : 0<(compSet H u).card := Finset.card_pos.mpr ⟨u,(mem_compSet _ _ _).mpr (.refl _)⟩
  rw [hcu] at hcpos
  have hlin : A.card+(n-A.card-1)=n-1 := by omega
  change totalScore (G.swap a u w) w=1+A.card^2+(n-A.card-1)^2
  have he : (n-1)^2 = A.card^2+(n-A.card-1)^2+2*A.card*(n-A.card-1) := by
    rw [←hlin]
    ring
  omega

/-- For a migration the mover's loss is strictly below the loss of its former
attachment root, except possibly at the mover and the new attachment. -/
theorem mover_loss_after_swap (G : Graph n) (hT : (toMath G).IsTree)
    (a u w p : Fin n) (hau : G.adj a u=true)
    (hw : (cut G a u).Reachable u w)
    (hsmall : (branch G u a).card < n-(branch G u a).card) (hpa : p≠a) :
    rel (G.swap a u w) p a  ≤  n-(branch G u a).card ∧
    (p≠w → rel (G.swap a u w) p a < n-(branch G u a).card) := by
  classical
  let H := cut G a u
  let A := branch G u a
  have hAu : (toMath G).Adj a u := hau
  have hn := cut_separates G hT a u hau
  have hn' : ¬H.Reachable a w := fun h=>hn (h.trans hw.symm)
  have hA : compSet H a=A := by
    change compSet (cut G a u) a=branch G u a
    rw [←cut_symm G u a,branch_eq_cut G hT u a hAu.symm]
  have hU : (compSet H w).card=n-A.card := by
    rw [compSet_eq H hw.symm]
    change (compSet (cut G a u) u).card=n-A.card
    rw [←branch_eq_cut G hT a u hau]
    have hsum := opposite_branch_sum G hT u a hAu.symm
    change A.card+(branch G a u).card=n at hsum
    omega
  by_cases hpw : p=w
  · subst p
    have hc : (compSet (isolate H w) a).card=A.card := by
      rw [compSet_isolate_outside H w a hn',hA]
    have hrel := rel_compSet (G.swap a u w) w a
    rw [toMath_swap,isolate_join_of_eq H w a w (Or.inr rfl),hc] at hrel
    exact ⟨hrel.le,fun h=>False.elim (h rfl)⟩
  · have hd : Disjoint (compSet (isolate H p) a) (compSet (isolate H p) w) :=
      compSet_disjoint _ (fun h=>hn' (h.mono (isolate_le H p)))
    have hFormula := rel_compSet (G.swap a u w) p a
    rw [toMath_swap,isolate_join_of_ne H p a w hpa hpw,
      compSet_join_in_left _ a w a (.refl _),Finset.card_union_of_disjoint hd] at hFormula
    by_cases hpA : p∈A
    · have hap : H.Reachable a p := (mem_compSet H a p).mp (hA.symm ▸ hpA)
      have hnW : ¬H.Reachable w p := fun h=>hn' (hap.trans h.symm)
      rw [compSet_isolate_outside H p w hnW,hU] at hFormula
      change A.card<n-A.card at hsmall
      change rel (G.swap a u w) p a ≤ n-A.card ∧ (p≠w → rel (G.swap a u w) p a<n-A.card)
      have hAcard : A.card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
             _=n := by simp
      have hlt : rel (G.swap a u w) p a < n-A.card := by omega
      exact ⟨hlt.le,fun _=>hlt⟩
    · have hnA : ¬H.Reachable a p := fun h=>hpA (hA ▸ (mem_compSet H a p).mpr h)
      rw [compSet_isolate_outside H p a hnA,hA] at hFormula
      have hpos : 0<(compSet (isolate H p) w).card :=
        Finset.card_pos.mpr ⟨w,(mem_compSet _ _ _).mpr (.refl _)⟩
      change rel (G.swap a u w) p a ≤ n-A.card ∧ (p≠w → rel (G.swap a u w) p a<n-A.card)
      have hbase : 0<n-A.card := by rw [←hU]; exact Finset.card_pos.mpr ⟨w,(mem_compSet _ _ _).mpr (.refl _)⟩
      have hlt : rel (G.swap a u w) p a<n-A.card := by omega
      exact ⟨hlt.le,fun _=>hlt⟩

end
end TreeExtremeDestruction.Cat

/- ===== Complete ===== -/

namespace TreeExtremeDestruction.Cat
open DriveCurated.Batch239.TC1216
open scoped BigOperators
noncomputable section
variable {n : Nat}
set_option maxHeartbeats 2000000

/-- Choose the two smallest branches, orienting them by the score of their
roots rather than their sizes. This preserves dominance by every other branch. -/
theorem choose_oriented_pair (G : Graph n) (u : Fin n)
    (hdeg : 3 ≤ (neighbors G u).card) :
    ∃ a∈neighbors G u, ∃ b∈neighbors G u, a≠b ∧
      totalScore G b ≤ totalScore G a ∧
      ∀ r∈((neighbors G u).erase a).erase b,
        (branch G u a).card ≤ (branch G u r).card ∧
        (branch G u b).card ≤ (branch G u r).card := by
  classical
  let S := neighbors G u
  let f := fun x => (branch G u x).card
  have hS : 3 ≤ S.card := hdeg
  obtain ⟨a,ha,hmina⟩ := Finset.exists_min_image S f (Finset.card_pos.mp (by omega))
  let S' := S.erase a
  have hS' : 2 ≤ S'.card := by
    have h := Finset.card_erase_add_one ha
    change 2 ≤ (S.erase a).card
    omega
  obtain ⟨b,hb,hminb⟩ := Finset.exists_min_image S' f (Finset.card_pos.mp (by omega))
  have hbS := Finset.mem_of_mem_erase hb
  have hab := (Finset.ne_of_mem_erase hb).symm
  have hh : ∀ r∈(S.erase a).erase b, f a ≤ f r ∧ f b ≤ f r := by
    intro r hr
    have hr' := Finset.mem_of_mem_erase hr
    exact ⟨hmina r (Finset.mem_of_mem_erase hr'),hminb r hr'⟩
  rcases le_total (totalScore G b) (totalScore G a) with h|h
  · exact ⟨a,ha,b,hbS,hab,h,hh⟩
  · refine ⟨b,hbS,a,ha,hab.symm,h,?_⟩
    intro r hr
    have he : (S.erase b).erase a=(S.erase a).erase b := by
      ext x
      simp only [Finset.mem_erase]
      tauto
    change r∈(S.erase b).erase a at hr
    rw [he] at hr
    exact ⟨(hh r hr).2,(hh r hr).1⟩

/-- Sole maximizer with at least three neighbors: move one of the two smallest
branches to a leaf of the other. The mover cannot become a new maximizer,
the receiving leaf is not the sole maximizer, and every other new maximizing
attack is strictly cheaper for the mover. -/
theorem unique_high_degree_no_equilibrium (G : Graph n) (hT : (toMath G).IsTree)
    (hn : 8 ≤ n) (u : Fin n) (hU : maxSet G={u}) (hdeg : 3 ≤ (neighbors G u).card) :
    ¬ IsExtremeVertexSE G := by
  classical
  intro hSE
  obtain ⟨a,ha,b,hb,hne,horient,hrest⟩ := choose_oriented_pair G u hdeg
  let A := branch G u a
  let B := branch G u b
  let R := ((neighbors G u).erase a).erase b
  let f := fun x => (branch G u x).card
  let α := A.card
  let β := B.card
  let ρ := ∑ x∈R,f x
  let Q := ∑ x∈R,(f x)^2
  have hb' : b∈(neighbors G u).erase a := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
  have hR : R.Nonempty := by
    have h1 := Finset.card_erase_add_one ha
    have h2 := Finset.card_erase_add_one hb'
    apply Finset.card_pos.mp
    change 0<(((neighbors G u).erase a).erase b).card
    omega
  obtain ⟨r,hr⟩ := hR
  have hr' := hrest r hr
  have hrsum : f r ≤ ρ := Finset.single_le_sum (fun _ _=>Nat.zero_le _) hr
  have hαρ : α ≤ ρ := hr'.1.trans hrsum
  have hβρ : β ≤ ρ := hr'.2.trans hrsum
  have hsum : α+β+ρ=n-1 := by
    have hs := branches_sum G hT u
    have hs1 := Finset.sum_erase_add (neighbors G u) f ha
    have hs2 := Finset.sum_erase_add ((neighbors G u).erase a) f hb'
    change (∑ x∈(neighbors G u).erase a,f x)+α=∑ x∈neighbors G u,f x at hs1
    change ρ+β=∑ x∈(neighbors G u).erase a,f x at hs2
    change ∑ x∈neighbors G u,f x=n-1 at hs
    omega
  have hsumSq : ∑ x∈neighbors G u,(f x)^2=α^2+β^2+Q := by
    rw [←Finset.sum_erase_add (neighbors G u) (fun x=>(f x)^2) ha]
    rw [←Finset.sum_erase_add ((neighbors G u).erase a) (fun x=>(f x)^2) hb']
    change Q+β^2+α^2=_
    ring
  have hQ : Q ≤ ρ^2 := square_sum_nat R f
  have hsmall : α<n-α := by omega
  have hExt : (exterior G u a b).card=ρ+1 := by
    rw [exterior_card G hT u a b ha hb hne]
    change n-(α+β)=_
    omega
  have hExtB : (branch G u b).card<(exterior G u a b).card := by
    rw [hExt]
    change β<ρ+1
    omega
  have hAu := ((mem_neighbors _ _ _).mp ha).symm
  have hBu := (mem_neighbors _ _ _).mp hb
  obtain ⟨w,hw,hLeaf⟩ := branch_has_leaf G hT u b hBu
  let G' := G.swap a u w
  have hwu := ((mem_branch _ _ _ _).mp hw).2.1
  have hwnA : w∉A := by
    intro h
    exact Finset.disjoint_left.mp (branch_disjoint G hT u ha hb hne) h hw
  have hcov := branches_opposite_cover G hT u a hAu.symm
  have hwOp : w∈branch G a u := by
    have hh : w∈branch G u a ∪ branch G a u := by rw [hcov];exact Finset.mem_univ _
    exact (Finset.mem_union.mp hh).resolve_left hwnA
  obtain ⟨hnot,hane,hconn⟩ := cut_migrate_valid G hT a u w hAu hwOp hwu
  have hcut : (cut G a u).Reachable u w := by
    rw [branch_eq_cut G hT a u hAu,mem_compSet] at hwOp
    exact hwOp
  have hdec := receiver_score_decreases G hT u a b w ha hb hne hw hExtB
  have hstableA := swap_score_moving_side G hT a u w a hAu hwOp
    (root_in_branch G u a hAu.ne)
  have hnotMaxA : a∉maxSet G' := by
    intro h
    have hl := (maxSet_mem_iff G' a).mp h b
    change totalScore (G.swap a u w) a  ≤  totalScore (G.swap a u w) b at hl
    omega
  have hroot := swap_root_score_any G hT u a b w ha hb hne hw
  have hleaf := leaf_receiver_score G hT u a b w ha hb hne hw hLeaf
  have hcomp : totalScore G' u ≤ totalScore G' w := by
    change totalScore (G.swap a u w) u  ≤  totalScore (G.swap a u w) w
    rw [hroot,hleaf,totalScore_branches G hT u]
    change 1+(∑ x∈neighbors G u,(f x)^2)+2*α*β  ≤  1+α^2+(n-α-1)^2
    rw [hsumSq]
    have hnα : n-α-1=β+ρ := by omega
    rw [hnα]
    have hineq := TreeExtremeDestruction.leaf_not_unique (α:ℝ) (β:ℝ) (ρ:ℝ) (Q:ℝ)
      (by exact_mod_cast hαρ) (by positivity) (by exact_mod_cast hQ)
    have hineqN : (α+β)^2+Q ≤ α^2+(β+ρ)^2 := by exact_mod_cast hineq
    nlinarith only [hineqN]
  have hnonempty := maxSet_nonempty (by omega : 0<n) G'
  obtain ⟨p,hp⟩ := hnonempty
  have hstrictExists : ∃ v∈maxSet G', v≠w := by
    by_cases he : p=w
    · subst p
      have hu' : u∈maxSet G' := (maxSet_mem_iff G' u).mpr
        (fun v=>hcomp.trans ((maxSet_mem_iff G' w).mp hp v))
      exact ⟨u,hu',hwu.symm⟩
    · exact ⟨p,hp,he⟩
  have hLoss : ∀ p∈maxSet G', rel G' p a ≤ n-α := by
    intro p hp
    have hpa : p≠a := fun he=>hnotMaxA (he ▸ hp)
    exact (mover_loss_after_swap G hT a u w p hAu hcut hsmall hpa).1
  obtain ⟨v,hv,hvw⟩ := hstrictExists
  have hvStrict : rel G' v a<n-α := by
    have hva : v≠a := fun he=>hnotMaxA (he ▸ hv)
    exact (mover_loss_after_swap G hT a u w v hAu hcut hsmall hva).2 hvw
  have hsumLt : (∑ p∈maxSet G',(rel G' p a:ℝ)) < ∑ _p∈maxSet G',((n-α:Nat):ℝ) := by
    apply Finset.sum_lt_sum
    · intro p hp
      exact_mod_cast hLoss p hp
    · exact ⟨v,hv,by exact_mod_cast hvStrict⟩
  have hpos : (0:ℝ)<(maxSet G').card := by exact_mod_cast Finset.card_pos.mpr ⟨v,hv⟩
  have hcost : cost G' a<((n-α:Nat):ℝ) := by
    unfold cost
    apply (div_lt_iff₀ hpos).mpr
    simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using hsumLt
  rw [←rel_branch G (root_in_branch G u a hAu.ne),←singleton_max_cost G u a hU] at hcost
  have he := hSE.2.1 a u w hAu hnot hane hconn
  exact (not_lt_of_ge ((costLe_iff (by omega : 0<n) G G' a).mp he)) hcost

/-- The unique maximizer has degree at least two by the centroid square score
bound, so the degree-two and higher-degree arguments exhaust this case. -/
theorem unique_max_no_equilibrium (G : Graph n) (hT : (toMath G).IsTree)
    (hn : 8 ≤ n) (u : Fin n) (hU : maxSet G={u}) : ¬ IsExtremeVertexSE G := by
  classical
  have hu : u∈maxSet G := by rw [hU];simp
  have hdeg : 2 ≤ (neighbors G u).card := by
    by_contra! h
    have hpos : (neighbors G u).Nonempty := by
      by_contra! hnE
      have hs := branches_sum G hT u
      rw [hnE,Finset.sum_empty] at hs
      omega
    have h1 : (neighbors G u).card=1 := by have := Finset.card_pos.mpr hpos;omega
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
    have hs := branches_sum G hT u
    rw [ha,Finset.sum_singleton] at hs
    have hc := max_branchScoreR_bound G hT u hu (by omega)
    unfold branchScoreR at hc
    rw [ha,Finset.sum_singleton,hs,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hc
    nlinarith [(show (8:ℝ) ≤ (n:ℝ) by exact_mod_cast hn)]
  by_cases htwo : (neighbors G u).card=2
  · exact unique_degree_two_no_equilibrium G hT hn u hU htwo
  · exact unique_high_degree_no_equilibrium G hT hn u hU (by omega)

/-- The exact catalogue proposition, with a concrete threshold of eight. -/
theorem complete_conjecture : ExtremeVertexNoTreeSEConjecture := by
  refine ⟨8,by decide,?_⟩
  intro n hn G hTree
  have hn0 : 0<n := by omega
  have hT := (tree_exact hn0 G).mp hTree
  by_cases hmulti : 2 ≤ (maxSet G).card
  · exact multiple_max_no_equilibrium G hT hn hmulti
  · have hc := Finset.card_pos.mpr (maxSet_nonempty hn0 G)
    have hone : (maxSet G).card=1 := by omega
    obtain ⟨u,hU⟩ := Finset.card_eq_one.mp hone
    exact unique_max_no_equilibrium G hT hn u hU

end
end TreeExtremeDestruction.Cat

open DriveCurated.Batch239.TC1216
theorem BR.solution : ExtremeVertexNoTreeSEConjecture := TreeExtremeDestruction.Cat.complete_conjecture
