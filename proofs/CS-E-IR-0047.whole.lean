import Boundless.Problems.Curated.CanEveryMaxsimLateInteractionSimilarityBeClo
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/- CS-E-IR-0047. Bin Huang (@benny108), assisted by OpenAI Codex.
   Uniform approximation for bounded MaxSim queries. -/
noncomputable section
open Boundless.Problems.Curated.MaxSimApproxSparseInfInnerProduct
namespace MaxSimNet
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ

lemma coord {u : Vec d} (h : vecDot u u ≤ 1) (i : Fin d) : |u i| ≤ 1 := by
  have hi : u i * u i ≤ vecDot u u :=
    Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith

lemma dot {u w v : Vec d} {r : ℝ} (h : dist u w ≤ r) (hv : vecDot v v ≤ 1) :
    |vecDot u v - vecDot w v| ≤ d * r := by
  unfold vecDot
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _i : Fin d, r := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul]
      have hi := (dist_le_pi_dist u w i).trans h
      rw [Real.dist_eq] at hi
      exact (mul_le_of_le_one_right (abs_nonneg _) (coord hv i)).trans hi
    _ = _ := by simp

lemma peak {u w : Vec d} {r : ℝ} (hr : 0 ≤ r) (h : dist u w ≤ r)
    (V : List (Vec d)) (hv : ∀ v ∈ V, vecDot v v ≤ 1) :
    |maxInnerProd u V - maxInnerProd w V| ≤ d * r := by
  induction V with
  | nil => simp [maxInnerProd, mul_nonneg (Nat.cast_nonneg d) hr]
  | cons v vs ih =>
    have a := dot h (hv v (by simp))
    have b := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    cases vs with
    | nil => simpa [maxInnerProd] using a
    | cons y ys =>
      change |max (vecDot u v) (maxInnerProd u (y :: ys)) - max (vecDot w v) (maxInnerProd w (y :: ys))| ≤ d * r
      rw [abs_le] at a b ⊢
      constructor <;> simp only [max_def] <;> split_ifs <;> linarith

lemma accum {r : ℝ} (hr : 0 ≤ r) (V : List (Vec d)) (hv : ∀ v ∈ V, vecDot v v ≤ 1)
    {m : ℕ} (x y : Fin m → Vec d) (h : ∀ i, dist (x i) (y i) ≤ r) (a b : ℝ) :
    |(List.ofFn x).foldl (fun z u => z + maxInnerProd u V) a -
     (List.ofFn y).foldl (fun z u => z + maxInnerProd u V) b| ≤ |a-b| + m*(d*r) := by
  induction m generalizing a b with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.foldl_cons, List.foldl_cons]
    refine (ih _ _ (fun i => h i.succ) _ _).trans ?_
    rw [add_sub_add_comm, Nat.cast_succ]
    have t := (abs_add_le (a-b) (maxInnerProd (x 0) V - maxInnerProd (y 0) V)).trans
      (add_le_add le_rfl (peak hr (h 0) V hv))
    linarith

def one (i : ℕ) : SparseInfVec := ⟨[(i,1)], by simp⟩
def table (n : ℕ) (f : ℕ → ℝ) : SparseInfVec :=
  ⟨(List.range n).map (fun i => (i, f i)), by simp [List.map_map, Function.comp_def, List.nodup_range]⟩

lemma readTable {i n : ℕ} (h : i < n) (f : ℕ → ℝ) :
    sparseInnerProd (one i) (table n f) = f i := by
  have e : (List.range n).find? (fun j => j == i) = some i := by
    cases hq : (List.range n).find? (fun j => j == i) with
    | none => exact False.elim ((List.find?_eq_none.mp hq) i (List.mem_range.mpr h) (by simp))
    | some j =>
      have hj : j = i := by simpa using List.find?_some hq
      rw [hj]
  simp [sparseInnerProd, one, table, List.find?_map, Function.comp_def, e]

end MaxSimNet
open MaxSimNet

theorem BR.solution : Boundless.Problems.Curated.MaxSimApproxSparseInfInnerProduct.Goal := by
  classical
  intro d m ε hd hm hε
  let r := ε / ((m:ℝ)*d)
  have hr : 0 < r := by unfold r; positivity
  let B := Set.Icc (fun _ : Fin m => fun _ : Fin d => (-1:ℝ)) (fun _ _ => 1)
  obtain ⟨t, _, ht, cover⟩ := (show IsCompact B from isCompact_Icc).finite_cover_balls hr
  let _ := ht.fintype
  let N := Fintype.card t
  let e : t ≃ Fin N := Fintype.equivFin t
  let center : ℕ → List (Vec d) := fun i =>
    if h : i < N then List.ofFn (e.symm ⟨i,h⟩).val else []
  have net (U : List (Vec d)) : ∃ i : ℕ, U.length = m → (∀ u ∈ U, vecDot u u ≤ 1) →
      i < N ∧ ∀ V : List (Vec d), (∀ v ∈ V, vecDot v v ≤ 1) →
        |maxSim (center i) V - maxSim U V| ≤ ε := by
    by_cases good : U.length = m ∧ ∀ u ∈ U, vecDot u u ≤ 1
    · obtain ⟨len, hu⟩ := good
      let x : Fin m → Vec d := fun i => U.get (i.cast len.symm)
      have hx : List.ofFn x = U := by
        subst m
        exact List.ofFn_get U
      have bd (i : Fin m) (j : Fin d) : |x i j| ≤ 1 := coord (hu _ (U.get_mem _)) j
      have xb : x ∈ B := ⟨fun i j => (abs_le.mp (bd i j)).1, fun i j => (abs_le.mp (bd i j)).2⟩
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (cover xb)
      obtain ⟨yt, near⟩ := Set.mem_iUnion.mp hy
      let z : t := ⟨y,yt⟩
      refine ⟨(e z).val, fun _ _ => ⟨(e z).isLt, ?_⟩⟩
      intro V hv
      have c : center (e z).val = List.ofFn y := by simp [center, z]
      have close : dist y x ≤ r := by rw [dist_comm]; exact (Metric.mem_ball.mp near).le
      have a := accum hr.le V hv y x (fun i => (dist_le_pi_dist y x i).trans close) 0 0
      rw [hx] at a
      rw [c]
      refine a.trans ?_
      simp only [sub_self, abs_zero, zero_add]
      unfold r
      field_simp
      exact le_rfl
    · exact ⟨0, fun h u => (good ⟨h,u⟩).elim⟩
  choose idx hi using net
  refine ⟨N+1, fun U => one (idx U), fun V => table N (fun i => maxSim (center i) V),
    fun U => by simp [one], fun V => by simp [table], ?_⟩
  intro U V len _ hu hv
  rw [readTable (hi U len hu).1]
  exact (hi U len hu).2 V hv

#print axioms BR.solution
