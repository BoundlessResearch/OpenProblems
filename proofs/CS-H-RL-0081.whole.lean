import Boundless.Problems.Curated.DoSRectangularRobustMdpsSatisfySubgradientDo
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
Subgradient dominance by a common one-state deviation.

For a pair of policies, maximize the difference of their robust value functions.
At this same state each active model admits the same policy change, with a
uniform lower bound on its directional gain. The bound survives convex mixing.
-/

open Boundless.Problems.Curated.SRectangularSubgradientDominance
open Finset
open scoped NNReal

namespace CommonDeviation
noncomputable section

variable {S A : ℕ} {γ : ℝ} {μ : Fin S → ℝ}
  {c π σ : Fin S → Fin A → ℝ}
  {P : Fin S → Fin A → Fin S → ℝ} {V W : Fin S → ℝ}
  {B : Fin S → Set (Fin A → Fin S → ℝ)}

def prodSet (B : Fin S → Set (Fin A → Fin S → ℝ)) :=
  {Q : Fin S → Fin A → Fin S → ℝ | ∀ s, Q s ∈ B s}

def rowsOK (B : Fin S → Set (Fin A → Fin S → ℝ)) : Prop :=
  ∀ s, (B s).Nonempty ∧ IsCompact (B s) ∧ ∀ K ∈ B s, ∀ a, IsProbDist (K a)

def step (γ : ℝ) (c π : Fin S → Fin A → ℝ) (V : Fin S → ℝ)
    (s : Fin S) (K : Fin A → Fin S → ℝ) : ℝ :=
  ∑ a, π s a * (c s a + γ * ∑ u, K a u * V u)

lemma average_le {n : ℕ} {p x y : Fin n → ℝ} {r : ℝ} (hp : IsProbDist p)
    (h : ∀ i, x i - y i ≤ r) : ∑ i, p i * x i - ∑ i, p i * y i ≤ r := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, p i * r := sum_le_sum fun i _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h i) (hp.1 i)
    _ = r := by rw [← sum_mul, hp.2, one_mul]

lemma diff_le (hγ : 0 ≤ γ) (hp : IsPolicy π) {s : Fin S}
    {K : Fin A → Fin S → ℝ} (hK : ∀ a, IsProbDist (K a)) {r : ℝ}
    (h : ∀ u, V u - W u ≤ r) :
    step γ c π V s K - step γ c π W s K ≤ γ * r := by
  apply average_le (hp s)
  intro a
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (average_le (hK a) h) hγ

lemma max_state [Nonempty (Fin S)] (V W : Fin S → ℝ) :
    ∃ t, ∀ u, V u - W u ≤ V t - W t := by
  obtain ⟨t, _, h⟩ := exists_max_image univ (fun s => V s - W s) univ_nonempty
  exact ⟨t, fun u => h u (mem_univ _)⟩

lemma compare_value [Nonempty (Fin S)] (hγ : 0 ≤ γ) (h1 : γ < 1) (hp : IsPolicy π)
    (hP : ∀ s a, IsProbDist (P s a)) (hv : IsValue γ c P π V)
    (hw : ∀ s, step γ c π W s (P s) ≤ W s) : ∀ u, V u ≤ W u := by
  obtain ⟨t, ht⟩ := max_state V W
  have eq : V t = step γ c π V t (P t) := hv t
  have e := diff_le (c := c) (s := t) hγ hp (hP t) ht
  have hn : V t - W t ≤ 0 := by
    by_contra! h
    have hl := mul_lt_mul_of_pos_right h1 h
    linarith only [hl, e, eq, hw t]
  exact fun u => sub_nonpos.mp ((ht u).trans hn)

lemma value_exists (hγ : 0 ≤ γ) (h1 : γ < 1) (hp : IsPolicy π) (hb : rowsOK B)
    (c : Fin S → Fin A → ℝ) :
    ∃ V P, P ∈ prodSet B ∧ IsValue γ c P π V ∧
      ∀ s K, K ∈ B s → step γ c π V s K ≤ V s := by
  have pick (V : Fin S → ℝ) (s : Fin S) :
      ∃ K ∈ B s, ∀ L ∈ B s, step γ c π V s L ≤ step γ c π V s K := by
    have hcont : Continuous (step γ c π V s) := by unfold step; fun_prop
    exact (hb s).2.1.exists_isMaxOn (hb s).1 hcont.continuousOn
  choose Q hQ hmax using pick
  let T := fun V s => step γ c π V s (Q V s)
  have upper (V W : Fin S → ℝ) (s : Fin S) :
      T V s - T W s ≤ γ * dist V W := by
    refine le_trans (sub_le_sub_left (hmax W s _ (hQ V s)) _) ?_
    apply diff_le hγ hp ((hb s).2.2 _ (hQ V s))
    intro u
    simpa only [Real.dist_eq] using
      (show V u - W u ≤ dist (V u) (W u) by rw [Real.dist_eq]; exact le_abs_self _).trans
        (dist_le_pi_dist V W u)
  have hc : ContractingWith (⟨γ, hγ⟩ : ℝ≥0) T := by
    refine ⟨h1, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
    change dist (T V) (T W) ≤ γ * dist V W
    apply (dist_pi_le_iff (mul_nonneg hγ dist_nonneg)).2
    intro s
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨upper V W s, by rw [dist_comm V W]; exact upper W V s⟩
  let V := hc.fixedPoint T
  have hfix : ∀ s, V s = step γ c π V s (Q V s) :=
    fun s => congrFun hc.fixedPoint_isFixedPt.symm s
  refine ⟨V, Q V, hQ V, hfix, fun s K hk => ?_⟩
  exact (hmax V s K hk).trans_eq (hfix s).symm

lemma ordinary_cost [Nonempty (Fin S)] (hγ : 0 ≤ γ) (h1 : γ < 1) (hp : IsPolicy π)
    (hP : ∀ s a, IsProbDist (P s a)) (hv : IsValue γ c P π V) (μ : Fin S → ℝ) :
    cost γ μ c P π = ∑ s, μ s * V s := by
  unfold cost
  apply IsGreatest.csSup_eq
  refine ⟨⟨V, hv, rfl⟩, ?_⟩
  rintro _ ⟨W, hw, rfl⟩
  have eq : W = V := funext fun u =>
    le_antisymm (compare_value hγ h1 hp hP hw (fun s => (hv s).symm.le) u)
      (compare_value hγ h1 hp hP hv (fun s => (hw s).symm.le) u)
  rw [eq]

lemma ordinary_exists (hγ : 0 ≤ γ) (h1 : γ < 1) (hp : IsPolicy π)
    (hP : ∀ s a, IsProbDist (P s a)) (c : Fin S → Fin A → ℝ) :
    ∃ V, IsValue γ c P π V := by
  have ok : rowsOK (fun s => {P s}) := fun s =>
    ⟨Set.singleton_nonempty _, isCompact_singleton, fun K hk => by
      change K = P s at hk
      rw [hk]
      exact hP s⟩
  obtain ⟨V, Q, hQ, hv, _⟩ := value_exists hγ h1 hp ok c
  have eq : Q = P := funext fun s => hQ s
  exact ⟨V, eq ▸ hv⟩

/-- The statewise maximum is simultaneously attained. Any other maximizer
for the initial distribution must agree on every state by full support. -/
lemma robust_value [Nonempty (Fin S)] (hγ : 0 ≤ γ) (h1 : γ < 1)
    (hm : ∀ s, 0 < μ s) (hp : IsPolicy π) (hb : rowsOK B) (c : Fin S → Fin A → ℝ) :
    ∃ V, robustCost γ μ c (prodSet B) π = ∑ s, μ s * V s ∧
      (∀ s K, K ∈ B s → step γ c π V s K ≤ V s) ∧
      (worstCase γ μ c (prodSet B) π).Nonempty ∧
      ∀ P ∈ worstCase γ μ c (prodSet B) π, ∀ W, IsValue γ c P π W → W = V := by
  obtain ⟨V, Q, hQ, hv, hmax⟩ := value_exists hγ h1 hp hb c
  have prob (P) (hP : P ∈ prodSet B) := fun s => (hb s).2.2 _ (hP s)
  have ub (P) (hP : P ∈ prodSet B) (W) (hw : IsValue γ c P π W) : ∀ s, W s ≤ V s :=
    compare_value hγ h1 hp (prob P hP) hw (fun s => hmax s _ (hP s))
  have cq := ordinary_cost hγ h1 hp (prob Q hQ) hv μ
  have eq : robustCost γ μ c (prodSet B) π = ∑ s, μ s * V s := by
    unfold robustCost
    apply IsGreatest.csSup_eq
    refine ⟨⟨Q, hQ, cq.symm⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨W, hw⟩ := ordinary_exists hγ h1 hp (prob P hP) c
    rw [ordinary_cost hγ h1 hp (prob P hP) hw μ]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ub P hP W hw s) (hm s).le
  refine ⟨V, eq, hmax, ⟨Q, hQ, cq.trans eq.symm⟩, ?_⟩
  rintro P ⟨hP, hcost⟩ W hw
  funext t
  refine (ub P hP W hw t).eq_of_not_lt ?_
  intro h
  have lt : ∑ s, μ s * W s < ∑ s, μ s * V s :=
    sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (ub P hP W hw s) (hm s).le)
      ⟨t, mem_univ _, mul_lt_mul_of_pos_left h (hm t)⟩
  exact lt.ne ((ordinary_cost hγ h1 hp (prob P hP) hw μ).symm.trans (hcost.trans eq))

/- The discounted flow contracts in total variation. -/
abbrev Mass (S : ℕ) := PiLp 1 (fun _ : Fin S => ℝ)

def flow (γ : ℝ) (μ : Fin S → ℝ) (P : Fin S → Fin A → Fin S → ℝ)
    (π : Fin S → Fin A → ℝ) (d : Mass S) : Mass S :=
  WithLp.toLp 1 fun t =>
    (1 - γ) * μ t + γ * ∑ s, ∑ a, d s * π s a * P s a t

lemma flow_contraction (hγ : 0 ≤ γ) (h1 : γ < 1) (hp : IsPolicy π)
    (hP : ∀ s a, IsProbDist (P s a)) (μ : Fin S → ℝ) :
    ContractingWith (⟨γ, hγ⟩ : ℝ≥0) (flow γ μ P π) := by
  refine ⟨h1, LipschitzWith.of_dist_le_mul fun d e => ?_⟩
  change dist (flow γ μ P π d) (flow γ μ P π e) ≤ γ * dist d e
  rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1]
  let F := fun s a t => |d s - e s| * π s a * P s a t
  have eq : ∑ t, ∑ s, ∑ a, F s a t = ∑ s, dist (d s) (e s) := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm, Real.dist_eq]
    simp only [F, ← mul_sum, show ∀ a, ∑ t, P s a t = 1 from fun a => (hP s a).2, mul_one, (hp s).2]
  rw [← eq, mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [Real.dist_eq]
  change |((1 - γ) * μ t + γ * ∑ s, ∑ a, d s * π s a * P s a t) -
    ((1 - γ) * μ t + γ * ∑ s, ∑ a, e s * π s a * P s a t)| ≤ _
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hγ
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun s _ => ?_)
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun a _ => ?_)
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg ((hp s).1 a),
    abs_of_nonneg ((hP s a).1 t)]

lemma flow_solution (hγ : 0 ≤ γ) (h1 : γ < 1) (hm : ∀ s, 0 < μ s)
    (hp : IsPolicy π) (hP : ∀ s a, IsProbDist (P s a)) :
    (∃ d, IsOccupancy γ μ P π d) ∧
    ∀ d, IsOccupancy γ μ P π d → ∀ s, (1 - γ) * μ s ≤ d s := by
  let T := flow γ μ P π
  have hc := flow_contraction hγ h1 hp hP μ
  let d := hc.fixedPoint T
  have hd : IsOccupancy γ μ P π (fun s => d s) :=
    fun s => congrArg (fun z : Mass S => z s) hc.fixedPoint_isFixedPt.symm
  have lower (x : Mass S) (hx : ∀ s, 0 ≤ x s) (t : Fin S) : (1 - γ) * μ t ≤ T x t :=
    le_add_of_nonneg_right (mul_nonneg hγ (sum_nonneg fun s _ =>
      sum_nonneg fun a _ => mul_nonneg (mul_nonneg (hx s) ((hp s).1 a)) ((hP s a).1 t)))
  have pos (n : ℕ) (s : Fin S) : 0 ≤ T^[n] 0 s := by
    induction n generalizing s with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (mul_nonneg (sub_nonneg.mpr h1.le) (hm s).le).trans (lower _ ih s)
  have nn (s : Fin S) : 0 ≤ d s := by
    have hcont : Continuous (fun z : Mass S => z s) := PiLp.continuous_apply _ _ _
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp (hc.tendsto_iterate_fixedPoint 0))
      (Filter.Eventually.of_forall fun n => pos n s)
  refine ⟨⟨_, hd⟩, fun e he s => ?_⟩
  have fix : Function.IsFixedPt T (WithLp.toLp 1 e) := by
    ext t
    exact (he t).symm
  have same : WithLp.toLp 1 e = d := hc.fixedPoint_unique fix
  calc
    (1 - γ) * μ s ≤ T d s := lower d nn s
    _ = d s := (hd s).symm
    _ = e s := congrArg (fun z : Mass S => z s) same.symm

def gain (π σ : Fin S → Fin A → ℝ) (g : Fin S × Fin A → ℝ) : ℝ :=
  ∑ s, ∑ a, (π s a - σ s a) * g (s, a)

lemma gain_convex (π σ : Fin S → Fin A → ℝ) (r : ℝ) :
    Convex ℝ {g | r ≤ gain π σ g} := by
  intro g hg z hz a b ha hb hab
  change r ≤ gain π σ g at hg
  change r ≤ gain π σ z at hz
  change r ≤ gain π σ (a • g + b • z)
  have eq : gain π σ (a • g + b • z) = a * gain π σ g + b * gain π σ z := by
    simp only [gain, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  calc
    r = a * r + b * r := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hg ha) (mul_le_mul_of_nonneg_left hz hb)

lemma bounded_gain (hp : IsPolicy π) (g : Fin S × Fin A → ℝ) :
    BddAbove {w : ℝ | ∃ σ, IsPolicy σ ∧ w = gain π σ g} := by
  refine ⟨∑ s, ∑ a, |g (s,a)|, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  have one {p : Fin A → ℝ} (h : IsProbDist p) (i : Fin A) : p i ≤ 1 :=
    (single_le_sum (s := univ) (f := p) (fun j _ => h.1 j) (mem_univ i)).trans_eq h.2
  refine sum_le_sum fun s _ => sum_le_sum fun a _ => ?_
  have h : |π s a - σ s a| ≤ 1 := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ ((hσ s).1 a)).trans (one (hp s) a),
      (sub_le_self _ ((hp s).1 a)).trans (one (hσ s) a)⟩
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

lemma common_gap (hγ : 0 ≤ γ) (h1 : γ < 1) (hm : ∀ s, 0 < μ s)
    (hp : IsPolicy π) (hs : IsPolicy σ) (hb : rowsOK B)
    (hw : (worstCase γ μ c (prodSet B) π).Nonempty) {r : ℝ}
    (h : ∀ P ∈ worstCase γ μ c (prodSet B) π, ∀ g, IsGradient γ μ c P π g →
      r ≤ gain π σ g) :
    r ≤ fwGap γ μ c (prodSet B) π := by
  have hne : (subdiff γ μ c (prodSet B) π).Nonempty := by
    obtain ⟨P, hP⟩ := hw
    have pr := fun s => (hb s).2.2 _ (hP.1 s)
    obtain ⟨V, hv⟩ := ordinary_exists hγ h1 hp pr c
    obtain ⟨d, hd⟩ := (flow_solution hγ h1 hm hp pr).1
    refine ⟨fun x => 1 / (1 - γ) * d x.1 * actionValue γ c P V x.1 x.2, ?_⟩
    exact subset_convexHull ℝ _ ⟨P, hP, V, d, hv, hd, fun _ => rfl⟩
  unfold fwGap
  refine le_csInf ?_ ?_
  · obtain ⟨g, hg⟩ := hne
    exact ⟨_, g, hg, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  have rg : r ≤ gain π σ g := by
    refine convexHull_min ?_ (gain_convex π σ r) hg
    rintro z ⟨P, hP, hz⟩
    exact h P hP z hz
  exact rg.trans (le_csSup (bounded_gain hp g) ⟨σ, hs, rfl⟩)

/-- Switch to the comparison policy at exactly one state. -/
def switchAt (π σ : Fin S → Fin A → ℝ) (t : Fin S) (s : Fin S) :=
  if s = t then σ s else π s

lemma switch_gain (t : Fin S) {g : Fin S × Fin A → ℝ} {d : Fin S → ℝ}
    (hv : IsValue γ c P π V)
    (hg : ∀ p : Fin S × Fin A, g p = 1 / (1 - γ) * d p.1 * actionValue γ c P V p.1 p.2) :
    gain π (switchAt π σ t) g =
      1 / (1 - γ) * d t * (V t - step γ c σ V t (P t)) := by
  unfold gain
  rw [sum_eq_single t]
  · have eq : V t = step γ c π V t (P t) := hv t
    conv_rhs => arg 2; lhs; rw [eq]
    simp only [switchAt, ite_true, step, ← sum_sub_distrib]
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [hg]; simp only [actionValue]; ring
  · intro s _ hst
    simp [switchAt, hst]
  · simp

/-- At a state of largest excess value, the comparison action mix
improves the Bellman objective under every active transition kernel. -/
lemma dominance [Nonempty (Fin S)] (hγ : 0 ≤ γ) (h1 : γ < 1)
    (hdist : IsProbDist μ) (hm : ∀ s, 0 < μ s) (hp : IsPolicy π) (hs : IsPolicy σ)
    (hb : rowsOK B) (c : Fin S → Fin A → ℝ) (i : Fin S) (hi : ∀ s, μ i ≤ μ s) :
    μ i * (1 - γ) * (robustCost γ μ c (prodSet B) π - robustCost γ μ c (prodSet B) σ)
      ≤ fwGap γ μ c (prodSet B) π := by
  obtain ⟨V, hv, _, hw, he⟩ := robust_value hγ h1 hm hp hb c
  obtain ⟨W, hwc, hmax, _, _⟩ := robust_value hγ h1 hm hs hb c
  rw [hv, hwc]
  have pos := sub_pos.mpr h1
  obtain ⟨t, ht⟩ := max_state V W
  have hmean := average_le hdist ht
  have factor := mul_pos (hm i) pos
  by_cases h : V t - W t ≤ 0
  · refine common_gap hγ h1 hm hp hp hb hw ?_
    intro P _ g _
    simpa [gain] using mul_nonpos_of_nonneg_of_nonpos factor.le (hmean.trans h)
  have hp' : IsPolicy (switchAt π σ t) := by
    intro u
    unfold switchAt
    split
    · exact hs u
    · exact hp u
  refine common_gap hγ h1 hm hp hp' hb hw ?_
  rintro P hP g ⟨Z, d, hz, hd, hg⟩
  have ez := he P hP Z hz
  subst Z
  rw [switch_gain t hz hg]
  have pr := fun s => (hb s).2.2 _ (hP.1 s)
  have dmin : μ i ≤ 1 / (1 - γ) * d t := by
    have dd := (flow_solution hγ h1 hm hp pr).2 d hd t
    rw [one_div, inv_mul_eq_div]
    exact (hi t).trans ((le_div_iff₀ pos).mpr (by rw [mul_comm]; exact dd))
  have action : (1 - γ) * (V t - W t) ≤ V t - step γ c σ V t (P t) := by
    have e := diff_le (c := c) (s := t) hγ hs (pr t) ht
    linarith only [e, hmax t _ (hP.1 t)]
  refine le_trans (mul_le_mul_of_nonneg_left hmean factor.le) ?_
  rw [mul_assoc]
  exact mul_le_mul dmin action (mul_nonneg pos.le (not_le.mp h).le) ((hm i).le.trans dmin)

end
end CommonDeviation

open CommonDeviation

theorem BR.solution : Boundless.Problems.Curated.SRectangularSubgradientDominance.Goal := by
  intro S A hS _ γ hγ h1 μ hdist hm c _ Pset hrect
  let : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  obtain ⟨B, hb, rfl⟩ := hrect
  obtain ⟨i, _, hi⟩ := exists_min_image univ μ univ_nonempty
  have hpos := mul_pos (hm i) (sub_pos.mpr h1)
  refine ⟨(μ i * (1 - γ))⁻¹, inv_pos.mpr hpos, ?_⟩
  intro π σ hp hs
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact dominance hγ h1 hdist hm hp hs hb c i (fun s => hi s (mem_univ s))
