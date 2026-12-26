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

def simFrom (s : Fin 33 → ℕ) : ℕ → Fin 33 → ℕ
  | 0 => s
  | t + 1 => step (simFrom s t)

theorem simFrom_congr {s₁ s₂ : Fin 33 → ℕ} (h : ∀ i, s₁ i = s₂ i) (k : ℕ) :
    ∀ i, simFrom s₁ k i = simFrom s₂ k i := by
  have heq : s₁ = s₂ := funext h
  subst heq
  intro i
  rfl

theorem sim_add (a b : ℕ) : sim (a + b) = simFrom (sim a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change step (sim (a + b)) = step (simFrom (sim a) b)
    rw [ih]

def ofList (L : List ℕ) (i : Fin 33) : ℕ := L.getD i.val 0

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

def st0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def st15 : List ℕ := [139500, 69480, 0, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545, 31545]
def st30 : List ℕ := [93000, 0, 120930, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090, 63090]
def st45 : List ℕ := [46500, 208440, 0, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635, 94635]
def st60 : List ℕ := [0, 138960, 120930, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180, 126180]
def st75 : List ℕ := [139500, 69480, 0, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725, 157725]
def st90 : List ℕ := [93000, 0, 120930, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270, 189270]
def st105 : List ℕ := [0, 138960, 120930, 27339, 16824, 6309, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815, 220815]
def st120 : List ℕ := [139500, 0, 241860, 58884, 48369, 37854, 23133, 12618, 2103, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360, 252360]
def st135 : List ℕ := [279000, 277920, 241860, 90429, 79914, 69399, 54678, 44163, 33648, 27339, 18927, 14721, 6309, 2103, 0, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905, 283905]
def st150 : List ℕ := [186000, 69480, 241860, 121974, 111459, 100944, 86223, 75708, 65193, 58884, 50472, 46266, 37854, 33648, 31545, 21030, 18927, 12618, 6309, 0, 315450, 315450, 315450, 315450, 315450, 315450, 315450, 315450, 315450, 315450, 315450, 315450, 315450]
def st165 : List ℕ := [139500, 277920, 241860, 153519, 143004, 132489, 117768, 107253, 96738, 90429, 82017, 77811, 69399, 65193, 63090, 52575, 50472, 44163, 37854, 31545, 27339, 18927, 14721, 12618, 2103, 0, 346995, 346995, 346995, 346995, 346995, 346995, 346995]
def st180 : List ℕ := [46500, 0, 483720, 185064, 174549, 164034, 149313, 138798, 128283, 121974, 113562, 109356, 100944, 96738, 94635, 84120, 82017, 75708, 69399, 63090, 58884, 50472, 46266, 44163, 33648, 31545, 25236, 18927, 12618, 10515, 6309, 4206, 378540]

theorem eq_0 : ∀ i : Fin 33, sim 0 i = ofList st0 i := by decide

theorem step_15 : ∀ i : Fin 33, simFrom (ofList st0) 15 i = ofList st15 i := by decide +kernel

theorem eq_15 : ∀ i : Fin 33, sim 15 i = ofList st15 i := by
  intro i
  rw [show (15 : ℕ) = 0 + 15 from rfl, sim_add, simFrom_congr eq_0 15 i]
  exact step_15 i

theorem step_30 : ∀ i : Fin 33, simFrom (ofList st15) 15 i = ofList st30 i := by decide +kernel

theorem eq_30 : ∀ i : Fin 33, sim 30 i = ofList st30 i := by
  intro i
  rw [show (30 : ℕ) = 15 + 15 from rfl, sim_add, simFrom_congr eq_15 15 i]
  exact step_30 i

theorem step_45 : ∀ i : Fin 33, simFrom (ofList st30) 15 i = ofList st45 i := by decide +kernel

theorem eq_45 : ∀ i : Fin 33, sim 45 i = ofList st45 i := by
  intro i
  rw [show (45 : ℕ) = 30 + 15 from rfl, sim_add, simFrom_congr eq_30 15 i]
  exact step_45 i

theorem step_60 : ∀ i : Fin 33, simFrom (ofList st45) 15 i = ofList st60 i := by decide +kernel

theorem eq_60 : ∀ i : Fin 33, sim 60 i = ofList st60 i := by
  intro i
  rw [show (60 : ℕ) = 45 + 15 from rfl, sim_add, simFrom_congr eq_45 15 i]
  exact step_60 i

theorem step_75 : ∀ i : Fin 33, simFrom (ofList st60) 15 i = ofList st75 i := by decide +kernel

theorem eq_75 : ∀ i : Fin 33, sim 75 i = ofList st75 i := by
  intro i
  rw [show (75 : ℕ) = 60 + 15 from rfl, sim_add, simFrom_congr eq_60 15 i]
  exact step_75 i

theorem step_90 : ∀ i : Fin 33, simFrom (ofList st75) 15 i = ofList st90 i := by decide +kernel

theorem eq_90 : ∀ i : Fin 33, sim 90 i = ofList st90 i := by
  intro i
  rw [show (90 : ℕ) = 75 + 15 from rfl, sim_add, simFrom_congr eq_75 15 i]
  exact step_90 i

theorem step_105 : ∀ i : Fin 33, simFrom (ofList st90) 15 i = ofList st105 i := by decide +kernel

theorem eq_105 : ∀ i : Fin 33, sim 105 i = ofList st105 i := by
  intro i
  rw [show (105 : ℕ) = 90 + 15 from rfl, sim_add, simFrom_congr eq_90 15 i]
  exact step_105 i

theorem step_120 : ∀ i : Fin 33, simFrom (ofList st105) 15 i = ofList st120 i := by decide +kernel

theorem eq_120 : ∀ i : Fin 33, sim 120 i = ofList st120 i := by
  intro i
  rw [show (120 : ℕ) = 105 + 15 from rfl, sim_add, simFrom_congr eq_105 15 i]
  exact step_120 i

theorem step_135 : ∀ i : Fin 33, simFrom (ofList st120) 15 i = ofList st135 i := by decide +kernel

theorem eq_135 : ∀ i : Fin 33, sim 135 i = ofList st135 i := by
  intro i
  rw [show (135 : ℕ) = 120 + 15 from rfl, sim_add, simFrom_congr eq_120 15 i]
  exact step_135 i

theorem step_150 : ∀ i : Fin 33, simFrom (ofList st135) 15 i = ofList st150 i := by decide +kernel

theorem eq_150 : ∀ i : Fin 33, sim 150 i = ofList st150 i := by
  intro i
  rw [show (150 : ℕ) = 135 + 15 from rfl, sim_add, simFrom_congr eq_135 15 i]
  exact step_150 i

theorem step_165 : ∀ i : Fin 33, simFrom (ofList st150) 15 i = ofList st165 i := by decide +kernel

theorem eq_165 : ∀ i : Fin 33, sim 165 i = ofList st165 i := by
  intro i
  rw [show (165 : ℕ) = 150 + 15 from rfl, sim_add, simFrom_congr eq_150 15 i]
  exact step_165 i

theorem step_180 : ∀ i : Fin 33, simFrom (ofList st165) 15 i = ofList st180 i := by decide +kernel

theorem eq_180 : ∀ i : Fin 33, sim 180 i = ofList st180 i := by
  intro i
  rw [show (180 : ℕ) = 165 + 15 from rfl, sim_add, simFrom_congr eq_165 15 i]
  exact step_180 i

theorem big : 2 * 300000 < sim 180 2 + A 2 := by
  rw [eq_180 2]
  decide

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
