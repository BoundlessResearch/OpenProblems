import Boundless.Problems.Curated.BambooReduceMax

namespace BRCE

open Boundless.Problems.Curated.BambooReduceMax

/-- Integer growth rates; the real rates are `A i / 300000`. -/
def A (i : Fin 33) : ℕ :=
  if i.val = 0 then 46500 else if i.val = 1 then 69480 else if i.val = 2 then 120930 else 2103

/-- First index of maximal value. -/
def amax (g : Fin 33 → ℕ) : Fin 33 :=
  (List.finRange 33).foldl (fun b i => if g b < g i then i else b) 0

theorem foldl_max (g : Fin 33 → ℕ) (l : List (Fin 33)) (b : Fin 33) :
    g b ≤ g (l.foldl (fun b i => if g b < g i then i else b) b) ∧
    ∀ i ∈ l, g i ≤ g (l.foldl (fun b i => if g b < g i then i else b) b) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hx : g b < g x
    · simp only [hx, ite_true]
      obtain ⟨h1, h2⟩ := ih x
      exact ⟨le_trans hx.le h1, h1, h2⟩
    · simp only [hx, ite_false]
      obtain ⟨h1, h2⟩ := ih b
      exact ⟨h1, le_trans (not_lt.mp hx) h1, h2⟩

theorem amax_spec (g : Fin 33 → ℕ) (i : Fin 33) : g i ≤ g (amax g) :=
  (foldl_max g (List.finRange 33) 0).2 i (List.mem_finRange i)

theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

def step (s : Fin 33 → ℕ) : Fin 33 → ℕ :=
  let j := amax (fun i => s i + A i)
  let L := List.ofFn (fun i : Fin 33 => if j = i then 0 else s i + A i)
  fun i => L.getD i.val 0

theorem step_eq (s : Fin 33 → ℕ) (i : Fin 33) :
    step s i = if amax (fun i => s i + A i) = i then 0 else s i + A i := by
  unfold step
  exact getD_ofFn _ i

def sim : ℕ → Fin 33 → ℕ
  | 0 => fun _ => 0
  | t + 1 => step (sim t)

/-- The Reduce-Max cut sequence (ties broken towards the lowest index). -/
def cut (t : ℕ) : Fin 33 := amax (fun i => sim t i + A i)

noncomputable def rate (i : Fin 33) : ℝ := (A i : ℝ) / 300000

theorem after_eq (t : ℕ) (i : Fin 33) :
    after rate cut t i = (sim t i : ℝ) / 300000 := by
  induction t generalizing i with
  | zero => simp [after, sim]
  | succ t ih =>
    simp only [after, sim, step_eq, cut, ih, rate]
    split_ifs
    · simp
    · push_cast
      rw [add_div]

theorem grown_eq (t : ℕ) (i : Fin 33) :
    grown rate cut t i = ((sim t i + A i : ℕ) : ℝ) / 300000 := by
  unfold grown
  rw [after_eq]
  simp only [rate]
  push_cast
  rw [add_div]

set_option maxRecDepth 100000 in
theorem big : 2 * 300000 < sim 180 2 + A 2 := by decide +kernel

theorem sumA : ∑ i : Fin 33, A i = 300000 := by decide

end BRCE

open Boundless.Problems.Curated.BambooReduceMax in
theorem BR.solution : ¬ Goal := by
  intro hG
  have hpos : ∀ i, 0 < BRCE.rate i := by
    intro i
    unfold BRCE.rate BRCE.A
    split_ifs <;> norm_num
  have hsum : ∑ i, BRCE.rate i = 1 := by
    unfold BRCE.rate
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, BRCE.sumA]
    norm_num
  have hrun : ReduceMaxRun BRCE.rate BRCE.cut := by
    intro t i
    rw [BRCE.grown_eq, BRCE.grown_eq]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast BRCE.amax_spec (fun i => BRCE.sim t i + BRCE.A i) i
  have h := hG 33 BRCE.rate hpos hsum BRCE.cut hrun 180 2
  rw [BRCE.grown_eq] at h
  have hb : (2 * 300000 : ℝ) < ((BRCE.sim 180 2 + BRCE.A 2 : ℕ) : ℝ) := by
    exact_mod_cast BRCE.big
  rw [div_le_iff₀ (by norm_num)] at h
  exact absurd h (not_le.mpr hb)
