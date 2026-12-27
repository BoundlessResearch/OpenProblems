import Boundless.Problems.Curated.CoordinationMechanismsPoA
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A uniform bound for two-terminal series-parallel networks

Han Wu. Source: Christodoulou, Mehlhorn and Pyrga, arXiv:1202.2877v2,
equation (1) on p. 3 and the network question on p. 4.

The definitions up to SeriesParallelClaim specify the entire statement.
The final theorem is RoutingSP.series_parallel. It uses the paper's
deviation limit, which can differ from the catalogue's pointwise test.
-/

noncomputable section
namespace RoutingSP
open scoped Classical

/-! ## Network, path flows and the claim -/

section
open Filter Topology
variable {ι : Type} [Fintype ι]
variable {P E Q F : Type} [Fintype P] [Fintype E]

structure Roads (ι : Type) where
  a : ι → ℝ
  b : ι → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ i, 0 ≤ b i

namespace Roads
variable (G : Roads ι)

def lat (i : ι) (x : ℝ) := G.a i * x + G.b i

def cost (L : ι → ℝ → ℝ) (x : ι → ℝ) := ∑ i, x i * L i (x i)

end Roads

def Feas (r : ℝ) (x : ι → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = r

/-- Monotonicity and left continuity at positive loads. -/
def Regular (L : ι → ℝ → ℝ) : Prop :=
  (∀ i, Monotone (L i)) ∧ ∀ i x y, 0 < x → y < L i x → ∃ z, 0 ≤ z ∧ z < x ∧ y < L i z

def single : Unit → Unit → Prop := fun _ _ => True

/-- Every left route can be followed by any right route. A path flow need
not factor into independent choices across the two blocks. -/
def series (U : E → P → Prop) (V : F → Q → Prop) : E ⊕ F → P × Q → Prop :=
  Sum.elim (fun e p => U e p.1) (fun e p => V e p.2)

def par (U : E → P → Prop) (V : F → Q → Prop) : E ⊕ F → P ⊕ Q → Prop
  | .inl e, .inl i => U e i
  | .inr e, .inr i => V e i
  | _, _ => False

/-- Full two-terminal series-parallel construction on edge/path incidences. -/
inductive SP : {P E : Type} → (E → P → Prop) → Prop where
| link : SP single
| chain {P E Q F : Type} {U : E → P → Prop} {V : F → Q → Prop} :
    SP U → SP V → SP (series U V)
| fork {P E Q F : Type} {U : E → P → Prop} {V : F → Q → Prop} :
    SP U → SP V → SP (par U V)

def load (U : E → P → Prop) (x : P → ℝ) (e : E) := ∑ i, if U e i then x i else 0

def pathCost (U : E → P → Prop) (d : E → ℝ) (i : P) := ∑ e, if U e i then d e else 0

def move (x : P → ℝ) (i j : P) (t : ℝ) (k : P) :=
  x k - (if i = k then t else 0) + (if j = k then t else 0)

def trip (U : E → P → Prop) (M : E → ℝ → ℝ) (x : P → ℝ) (i : P) :=
  pathCost U (fun e => M e (load U x e)) i

/-- Equation (1) compares a used path with the limiting cost after a switch.
Roads common to both paths keep their original loads. -/
def EquationOne (U : E → P → Prop) (M : E → ℝ → ℝ) (x : P → ℝ) : Prop :=
  ∀ i, 0 < x i → ∀ j, trip U M x i ≤
    Filter.liminf (fun ε => trip U M (move x i j ε) j) (𝓝[>] (0:ℝ))

/-- One schedule, chosen before demand, covers every equilibrium.
The comparison flow pays the original costs at its own loads. -/
def Guarantee (U : E → P → Prop) (G : Roads E) (M : E → ℝ → ℝ) (k : ℝ) :=
  Regular M ∧ (∀ i t, G.lat i t ≤ M i t) ∧
  ∀ r : ℝ, 0 < r → (∃ x, Feas r x ∧ EquationOne U M x) ∧
    ∀ x, Feas r x → EquationOne U M x → ∀ y, Feas r y →
      Roads.cost M (load U x) ≤ k * Roads.cost G.lat (load U y)

end

/-- A network can choose its own schedule. The factor is common to all networks. -/
def SeriesParallelClaim : Prop :=
  ∀ {P E : Type} [Fintype P] [Fintype E] {U : E → P → Prop},
    SP U → ∀ G : Roads E, ∃ M, Guarantee U G M (4/3 - 7/3000)

/-! ## Feasible flows and the potential argument -/

section
open Set MeasureTheory
variable {ι : Type} [Fintype ι]

def pot (L : ι → ℝ → ℝ) (x : ι → ℝ) := ∑ i, ∫ t in (0 : ℝ)..x i, L i t

lemma compact_feas (r : ℝ) : IsCompact {x : ι → ℝ | Feas r x} := by
  have eq : {x : ι → ℝ | Feas r x} = Icc (fun _ => (0:ℝ)) (fun _ => r) ∩
      {x : ι → ℝ | ∑ i, x i = r} := by
    ext x
    constructor
    · intro h
      change Feas r x at h
      refine ⟨⟨h.1, fun i => ?_⟩, h.2⟩
      exact (Finset.single_le_sum (f := x) (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2.le
    · rintro ⟨⟨h, _⟩, h'⟩
      exact ⟨h, h'⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ fun i _ =>
    continuous_apply i) continuous_const)

lemma inc_bound {g : ℝ → ℝ} (hg : Monotone g) {u v : ℝ} (huv : u ≤ v) :
    (v-u) * g u ≤ (∫ t in (0:ℝ)..v, g t) - (∫ t in (0:ℝ)..u, g t) ∧
    (∫ t in (0:ℝ)..v, g t) - (∫ t in (0:ℝ)..u, g t) ≤ (v-u) * g v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := u)
    hg.intervalIntegrable hg.intervalIntegrable, add_sub_cancel_left]
  have l := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => g u) (g := g)
    huv intervalIntegrable_const hg.intervalIntegrable (fun _ hx => hg hx.1)
  have k := intervalIntegral.integral_mono_on (μ := volume) (f := g) (g := fun _ => g v)
    huv hg.intervalIntegrable intervalIntegrable_const (fun _ hx => hg hx.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at l k
  exact ⟨l,k⟩

end

/-! ## Affine data and costs -/

section
open Set Filter Topology
variable {ι : Type} [Fintype ι]

namespace Roads
variable (G : Roads ι)

def A (x : ι → ℝ) := ∑ i, G.a i * (x i)^2
def B (x : ι → ℝ) := ∑ i, G.b i * x i

lemma left_aux {a b x y : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (ha : a < x)
    (hb : b < x) (h : y < f x) : ∃ z, a < z ∧ b < z ∧ z < x ∧ y < f z := by
  have hlo : ∀ᶠ z in 𝓝[<] x, a < z := (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hhi : ∀ᶠ z in 𝓝[<] x, b < z := (lt_mem_nhds hb).filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ z in 𝓝[<] x, y < f z :=
    ((hc.continuousAt.tendsto.eventually (lt_mem_nhds h))).filter_mono nhdsWithin_le_nhds
  exact (hlo.and (hhi.and ((show ∀ᶠ z in 𝓝[<] x, z < x from self_mem_nhdsWithin).and hh))).exists

omit [Fintype ι] in
lemma lat_regular : Regular G.lat := by
  constructor
  · intro i x y hxy
    unfold lat
    linarith only [mul_le_mul_of_nonneg_left hxy (G.ha i)]
  · intro i x y hx hy
    obtain ⟨z,hz,_,hzx,hz'⟩ := left_aux (f := G.lat i) (by unfold lat; fun_prop) hx hx hy
    exact ⟨z,hz.le,hzx,hz'⟩

end Roads

end

/-! ## Path loads -/

section
variable {P E : Type} [Fintype P] [Fintype E]

lemma exchange (U : E → P → Prop) (x : P → ℝ) (d : E → ℝ) :
    ∑ i, x i * pathCost U d i = ∑ e, load U x e * d e := by
  simp only [pathCost,load,Finset.mul_sum,Finset.sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [Finset.sum_comm]

omit [Fintype E] in
lemma load_pos {U : E → P → Prop} {x : P → ℝ} (hx : ∀ i, 0 ≤ x i) (e : E) :
    0 ≤ load U x e := Finset.sum_nonneg fun i _ => by split <;> simp [hx]

omit [Fintype E] in
lemma load_scale (U : E → P → Prop) (x : P → ℝ) (c : ℝ) :
    load U (fun i => c*x i) = fun e => c * load U x e := by
  ext e
  simp [load,Finset.mul_sum,mul_ite]

end

/-! ## Right-limit user equilibrium -/

section
variable {P E : Type} [Fintype P] [Fintype E]
open Filter Topology

def exclusive (U : E → P → Prop) (d : E → ℝ) (i j : P) :=
  ∑ e, if U e i ∧ ¬ U e j then d e else 0

omit [Fintype P] in
lemma exc_sub (U : E → P → Prop) (d : E → ℝ) (i j : P) :
    exclusive U d i j - exclusive U d j i = pathCost U d i - pathCost U d j := by
  unfold exclusive pathCost
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : U e i <;> by_cases k : U e j <;> simp [h,k]

omit [Fintype P] in
lemma exc_mono {U : E → P → Prop} {d w : E → ℝ} {i j : P}
    (h : ∀ e, U e i → ¬ U e j → d e ≤ w e) :
    exclusive U d i j ≤ exclusive U w i j := by
  refine Finset.sum_le_sum fun e _ => ?_
  split
  · exact h e ‹_ ∧ _›.1 ‹_ ∧ _›.2
  exact le_rfl

/-- Only edges added by a deviation receive the extra ε units.
The shared edges cancel. For monotone costs, testing every ε > 0
is equivalent to taking the right limit. -/
def UE (U : E → P → Prop) (L : E → ℝ → ℝ) (x : P → ℝ) : Prop :=
  ∀ i, 0 < x i → ∀ j, ∀ ε : ℝ, 0 < ε →
    exclusive U (fun e => L e (load U x e)) i j ≤
    exclusive U (fun e => L e (load U x e + ε)) j i

omit [Fintype P] in
lemma tendsto_exc {U : E → P → Prop} {d : E → ℝ} {w : ℝ → E → ℝ} {i j : P}
    (h : ∀ e, U e i → ¬ U e j → Tendsto (fun t => w t e) (𝓝[>] 0) (𝓝 (d e))) :
    Tendsto (fun t => exclusive U (w t) i j) (𝓝[>] 0) (𝓝 (exclusive U d i j)) := by
  unfold exclusive
  refine tendsto_finsetSum _ fun e _ => ?_
  by_cases he : U e i ∧ ¬ U e j
  · simpa [he.1,he.2] using h e he.1 he.2
  simp only [he,ite_false]
  exact tendsto_const_nhds

omit [Fintype E] [Fintype P] in
lemma left_lim {L : E → ℝ → ℝ} (h : Regular L) (e : E) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t => L e (x-t)) (𝓝[>] 0) (𝓝 (L e x)) := by
  rw [tendsto_order]
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  constructor
  · intro q hq
    obtain ⟨z,_,hz,hl⟩ := h.2 e x q hx hq
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t < x-z :=
      (gt_mem_nhds (sub_pos.mpr hz)).filter_mono nhdsWithin_le_nhds
    filter_upwards [he] with t ht
    exact hl.trans_le (h.1 e (by linarith))
  intro q hq
  filter_upwards [hp] with t ht
  exact lt_of_le_of_lt (h.1 e (by linarith)) hq

omit [Fintype E] in
lemma move_load (U : E → P → Prop) (x : P → ℝ) (i j : P) (t : ℝ) (e : E) :
    load U (move x i j t) e = load U x e -
      (if U e i then t else 0) + (if U e j then t else 0) := by
  have hw : ∀ k, (if U e k then move x i j t k else 0) =
      (if U e k then x k else 0) - (if i = k then (if U e i then t else 0) else 0) +
      (if j = k then (if U e j then t else 0) else 0) := by
    intro k
    unfold move
    split_ifs <;> first | (subst_vars; contradiction) | ring
  simp [load,hw,Finset.sum_add_distrib,Finset.sum_sub_distrib]

omit [Fintype E] in
lemma move_feas {r : ℝ} {x : P → ℝ} (hx : Feas r x) {i j : P} {t : ℝ}
    (ht : 0 ≤ t) (hi : t ≤ x i) : Feas r (move x i j t) := by
  refine ⟨fun k => ?_, by simp [move,Finset.sum_add_distrib,Finset.sum_sub_distrib,hx.2]⟩
  have h0 := hx.1 k
  unfold move
  split_ifs <;> subst_vars <;> linarith

lemma pot_est {L : E → ℝ → ℝ} (h : Regular L) (U : E → P → Prop)
    (x : P → ℝ) (i j : P) {t ε : ℝ} (ht : 0 < t) (hε : t ≤ ε) :
    pot L (load U (move x i j t)) - pot L (load U x) ≤
    t * (exclusive U (fun e => L e (load U x e + ε)) j i -
        exclusive U (fun e => L e (load U x e - t)) i j) := by
  unfold pot exclusive
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [move_load]
  by_cases hi : U e i <;> by_cases hj : U e j
  · simp [hi,hj]
  · simp only [hi,hj,not_false_eq_true, and_self,ite_true,ite_false,add_zero,false_and]
    have hl := (inc_bound (h.1 e) (show load U x e - t ≤ load U x e by linarith)).1
    linarith only [hl]
  · simp only [hi,hj,not_false_eq_true, and_self,ite_true,ite_false,sub_zero,false_and]
    have hl := (inc_bound (h.1 e) (show load U x e ≤ load U x e + t by linarith)).2
    linarith only [hl,mul_le_mul_of_nonneg_left (h.1 e (show load U x e + t ≤
      load U x e + ε by linarith)) ht.le]
  simp [hi,hj]

theorem exists_ue [Nonempty P] (U : E → P → Prop) {L : E → ℝ → ℝ} (h : Regular L)
    (r : ℝ) (hr : 0 < r) : ∃ x : P → ℝ, Feas r x ∧ UE U L x := by
  have hn : {x : P → ℝ | Feas r x}.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty P›
    refine ⟨fun j => if i = j then r else 0, fun j => ?_, by simp⟩
    dsimp only
    split <;> linarith
  have hc : Continuous (fun x => pot L (load U x)) := by
    unfold pot
    refine continuous_finsetSum _ fun e _ =>
      (intervalIntegral.continuous_primitive (μ := MeasureTheory.volume) (f := L e)
        (fun _ _ => (h.1 e).intervalIntegrable) 0).comp ?_
    unfold load
    exact continuous_finsetSum _ fun i _ => by
      by_cases hi : U e i <;> simp [hi] <;> fun_prop
  obtain ⟨x,hx,hmin⟩ := (compact_feas r).exists_isMinOn hn hc.continuousOn
  change Feas r x at hx
  refine ⟨x,hx,?_⟩
  intro i hi j ε hε
  have hc' : Tendsto (fun t => exclusive U (fun e => L e (load U x e-t)) i j)
      (𝓝[>] 0) (𝓝 (exclusive U (fun e => L e (load U x e)) i j)) := by
    apply tendsto_exc
    intro e he _
    have he' : x i ≤ load U x e := by
      unfold load
      have hh := Finset.single_le_sum (f := fun k => if U e k then x k else 0)
        (fun k _ => by split <;> simp [hx.1]) (Finset.mem_univ i)
      simpa only [he,ite_true] using hh
    exact left_lim h e (hi.trans_le he')
  apply le_of_tendsto hc'
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min ε (x i) :=
    (gt_mem_nhds (lt_min hε hi)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs] with t ht hs'
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hs'
  have hm : pot L (load U x) ≤ pot L (load U (move x i j t)) :=
    hmin (move_feas hx ht.le h2.le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((sub_nonneg.mpr hm).trans (pot_est h U x i j ht h1.le)) ht)

end

/-! ## Ordinary equilibrium under affine costs -/

section
variable {P E : Type} [Fintype P] [Fintype E]
open Filter Topology

variable (U : E → P → Prop) (G : Roads E)

def Std (y : P → ℝ) : Prop :=
  ∀ i, 0 < y i → ∀ j, pathCost U (fun e => G.lat e (load U y e)) i ≤
    pathCost U (fun e => G.lat e (load U y e)) j

omit [Fintype P] in
lemma strict_exc {i j : P} {d w : E → ℝ} (h : ∀ e, U e i → ¬ U e j → d e ≤ w e)
    {e : E} (hi : U e i) (hj : ¬ U e j) (hlt : d e < w e) :
    exclusive U d i j < exclusive U w i j := by
  unfold exclusive
  apply Finset.sum_lt_sum
  · intro k _
    split
    · exact h k ‹_ ∧ _›.1 ‹_ ∧ _›.2
    exact le_rfl
  exact ⟨e, Finset.mem_univ e,by simpa [hi,hj]⟩

lemma std_of_ue {x : P → ℝ} (he : UE U G.lat x) : Std U G x := by
  intro i hi j
  have ht : Tendsto (fun t => exclusive U (fun e => G.lat e (load U x e + t)) j i)
      (𝓝[>] 0) (𝓝 (exclusive U (fun e => G.lat e (load U x e)) j i)) := by
    refine tendsto_exc fun e _ _ => ?_
    have hc : Continuous (fun t => G.lat e (load U x e + t)) := by unfold Roads.lat; fun_prop
    simpa only [add_zero] using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  have hh := ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin
    (fun t ht => he i hi j t ht))
  exact sub_nonpos.mp (by rw [← exc_sub]; exact sub_nonpos.mpr hh)

end

/-! ## Marginal path flows under series composition -/

section
variable {P E : Type} [Fintype P] [Fintype E]
open Filter Topology

variable {Q F : Type} [Fintype Q] [Fintype F]

def left (x : P × Q → ℝ) (p : P) := ∑ q, x (p,q)
def right (x : P × Q → ℝ) (q : Q) := ∑ p, x (p,q)

lemma couple {r : ℝ} (hr : 0 < r) {a : P → ℝ} {b : Q → ℝ} (ha : Feas r a) (hb : Feas r b) :
    ∃ x : P × Q → ℝ, Feas r x ∧ left x = a ∧ right x = b := by
  let x := fun i : P × Q => a i.1 * b i.2 / r
  have hl : left x = a := by
    ext p
    simp [left,x,← Finset.sum_div,← Finset.mul_sum,hb.2,hr.ne']
  have hri : right x = b := by
    ext q
    simp [right,x,← Finset.sum_div,← Finset.sum_mul,ha.2,hr.ne']
  refine ⟨x,⟨fun i => div_nonneg (mul_nonneg (ha.1 _) (hb.1 _)) hr.le,?_⟩,hl,hri⟩
  rw [Fintype.sum_prod_type]
  change ∑ i, left x i = r
  rw [hl,ha.2]

variable (U : E → P → Prop) (V : F → Q → Prop)

omit [Fintype E] [Fintype F] in
lemma load_left (x : P × Q → ℝ) (e : E) :
    load (series U V) x (.inl e) = load U (left x) e := by
  unfold load
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : U e p <;> simp [series,h,left]

omit [Fintype E] [Fintype F] in
lemma load_right (x : P × Q → ℝ) (e : F) :
    load (series U V) x (.inr e) = load V (right x) e := by
  unfold load
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : V e q <;> simp [series,h,right]

end

/-! ## The load comparison and residual properties -/

section
variable {P E Q F : Type} [Fintype P] [Fintype E] [Fintype Q] [Fintype F]
variable {U : E → P → Prop} {V : F → Q → Prop}

def mass (x : P → ℝ) := ∑ i, x i

/-- The first flow faces paid prices l and entry bounds h. The second
minimizes path cost at d. The last two inequalities link prices to loads. -/
structure Compare (U : E → P → Prop) (x y : P → ℝ) (l h d : E → ℝ) : Prop where
  x0 : ∀ i, 0 ≤ x i
  y0 : ∀ i, 0 ≤ y i
  usex : ∀ i, 0 < x i → ∀ j, exclusive U l i j ≤ exclusive U h j i
  usey : ∀ i, 0 < y i → ∀ j, pathCost U d i ≤ pathCost U d j
  over : ∀ e, load U y e < load U x e → d e < l e
  under : ∀ e, load U x e ≤ load U y e → h e ≤ d e

def Low (U : E → P → Prop) (x y : P → ℝ) :=
  ∀ e, load U x e ≤ load U y e

def High (U : E → P → Prop) (x y : P → ℝ) :=
  Low U y x ∧ ∀ i, 0 < x i → ∀ e, U e i → load U y e < load U x e

def Sign (U : E → P → Prop) :=
  ∀ {x y : P → ℝ} {l h d : E → ℝ}, Compare U x y l h d →
    (mass x ≤ mass y → Low U x y) ∧ (mass y < mass x → High U x y)

/-- A signed path flow with nonnegative road loads can be rerouted
without changing the road loads or total mass. -/
def Residual (U : E → P → Prop) :=
  ∀ z : P → ℝ, (∀ e, 0 ≤ load U z e) →
    ∃ w, Feas (mass z) w ∧ load U w = load U z

structure StructureOK (U : E → P → Prop) : Prop where
  roads : ∀ i, ∃ e, U e i
  sign : Sign U
  residual : Residual U

theorem base_ok : StructureOK single := by
  refine ⟨fun _ => ⟨(),trivial⟩,?_,?_⟩
  · intro x y l h d _
    simp [mass,Low,High,load,single]
    grind
  · intro z hz
    exact ⟨z,⟨fun i => by simpa [load,single] using hz i,rfl⟩,rfl⟩

omit [Fintype E] [Fintype F] in
lemma ml (x : P × Q → ℝ) : mass (left x) = mass x := by
  simp only [mass,left,Fintype.sum_prod_type]

omit [Fintype E] [Fintype F] in
lemma mr (x : P × Q → ℝ) : mass (right x) = mass x := by
  simp only [mass,right,Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype P] [Fintype Q] in
lemma s_exc (U : E → P → Prop) (V : F → Q → Prop) (d : E ⊕ F → ℝ) (p i : P) (q j : Q) :
    exclusive (series U V) d (p,q) (i,j) =
      exclusive U (fun e => d (.inl e)) p i + exclusive V (fun e => d (.inr e)) q j := by
  unfold exclusive
  rw [Fintype.sum_sum_type]; rfl

omit [Fintype P] [Fintype Q] in
lemma s_pathCost (U : E → P → Prop) (V : F → Q → Prop) (d : E ⊕ F → ℝ) (p : P) (q : Q) :
    pathCost (series U V) d (p,q) = pathCost U (fun e => d (.inl e)) p +
      pathCost V (fun e => d (.inr e)) q := by
  unfold pathCost
  rw [Fintype.sum_sum_type]; rfl

lemma s_left {x y : P × Q → ℝ} {l h d : E ⊕ F → ℝ} (c : Compare (series U V) x y l h d) :
    Compare U (left x) (left y) (l ∘ Sum.inl) (h ∘ Sum.inl) (d ∘ Sum.inl) := by
  refine ⟨fun i => Finset.sum_nonneg fun j _ => c.x0 (i,j),
    fun i => Finset.sum_nonneg fun j _ => c.y0 (i,j),?_,?_,?_,?_⟩
  · intro i hi j
    obtain ⟨k,hk⟩ : ∃ k, 0 < x (i,k) := by
      by_contra! hh
      exact hi.not_ge (Finset.sum_nonpos fun k _ => hh k)
    have z := c.usex (i,k) hk (j,k)
    rw [s_exc,s_exc] at z
    simpa [exclusive,Function.comp_def] using z
  · intro i hi j
    obtain ⟨k,hk⟩ : ∃ k, 0 < y (i,k) := by
      by_contra! hh
      exact hi.not_ge (Finset.sum_nonpos fun k _ => hh k)
    have z := c.usey (i,k) hk (j,k)
    rw [s_pathCost,s_pathCost] at z
    exact le_of_add_le_add_right z
  · intro e he
    exact c.over (.inl e) (by rw [load_left,load_left]; exact he)
  · intro e he
    exact c.under (.inl e) (by rw [load_left,load_left]; exact he)

lemma s_right {x y : P × Q → ℝ} {l h d : E ⊕ F → ℝ} (c : Compare (series U V) x y l h d) :
    Compare V (right x) (right y) (l ∘ Sum.inr) (h ∘ Sum.inr) (d ∘ Sum.inr) := by
  refine ⟨fun i => Finset.sum_nonneg fun j _ => c.x0 (j,i),
    fun i => Finset.sum_nonneg fun j _ => c.y0 (j,i),?_,?_,?_,?_⟩
  · intro i hi j
    obtain ⟨k,hk⟩ : ∃ k, 0 < x (k,i) := by
      by_contra! hh
      exact hi.not_ge (Finset.sum_nonpos fun k _ => hh k)
    have z := c.usex (k,i) hk (k,j)
    rw [s_exc,s_exc] at z
    simpa [exclusive,Function.comp_def] using z
  · intro i hi j
    obtain ⟨k,hk⟩ : ∃ k, 0 < y (k,i) := by
      by_contra! hh
      exact hi.not_ge (Finset.sum_nonpos fun k _ => hh k)
    have z := c.usey (k,i) hk (k,j)
    rw [s_pathCost,s_pathCost] at z
    exact le_of_add_le_add_left z
  · intro e he
    exact c.over (.inr e) (by rw [load_right,load_right]; exact he)
  · intro e he
    exact c.under (.inr e) (by rw [load_right,load_right]; exact he)

end

/-! ## Closure under series composition -/

section
variable {P E Q F : Type} [Fintype P] [Fintype E] [Fintype Q] [Fintype F]
variable {U : E → P → Prop} {V : F → Q → Prop}

omit [Fintype E] [Fintype F] in
lemma couple0 {s : ℝ} {a : P → ℝ} {b : Q → ℝ} (ha : Feas s a) (hb : Feas s b) :
    ∃ w, Feas s w ∧ left w = a ∧ right w = b := by
  rcases lt_or_ge 0 s with h|h
  · exact couple h ha hb
  have le {T : Type} [Fintype T] {x : T → ℝ} (hh : Feas s x) : x = 0 := by
    funext i
    exact le_antisymm ((Finset.single_le_sum (f := x) (fun j _ => hh.1 j) (Finset.mem_univ i)).trans
      (hh.2.le.trans h)) (hh.1 i)
  have he : 0 = s := by simpa [le ha] using ha.2
  exact ⟨0,⟨fun _ => le_rfl,by simp [he.symm]⟩,by simp [left,le ha,funext_iff],
    by simp [right,le hb,funext_iff]⟩

lemma chain_ok (a : StructureOK U) (b : StructureOK V) : StructureOK (series U V) := by
  constructor
  · intro i
    obtain ⟨e,he⟩ := a.roads i.1
    exact ⟨.inl e,he⟩
  · intro x y l h d c
    obtain ⟨al,ah⟩ := a.sign (s_left c)
    obtain ⟨bl,bh⟩ := b.sign (s_right c)
    simp only [ml,mr] at al ah bl bh
    constructor
    · rintro hxy (e|e)
      · rw [load_left,load_left]; exact al hxy e
      · rw [load_right,load_right]; exact bl hxy e
    intro hxy
    constructor
    · rintro (e|e)
      · rw [load_left,load_left]; exact (ah hxy).1 e
      · rw [load_right,load_right]; exact (bh hxy).1 e
    rintro ⟨i,j⟩ hij (e|e) he
    · rw [load_left,load_left]
      exact (ah hxy).2 i (hij.trans_le (Finset.single_le_sum (f := fun k => x (i,k))
        (fun k _ => c.x0 _) (Finset.mem_univ j))) e he
    · rw [load_right,load_right]
      exact (bh hxy).2 j (hij.trans_le (Finset.single_le_sum (f := fun k => x (k,j))
        (fun k _ => c.x0 _) (Finset.mem_univ i))) e he
  · intro z hz
    obtain ⟨w,hw,hwl⟩ := a.residual (left z) (fun e => by rw [← load_left U V]; exact hz _)
    obtain ⟨v,hv,hvr⟩ := b.residual (right z) (fun e => by rw [← load_right U V]; exact hz _)
    rw [ml] at hw
    rw [mr] at hv
    obtain ⟨u,hu,hl,hr⟩ := couple0 hw hv
    refine ⟨u,hu,?_⟩
    funext e
    cases e with
    | inl i => rw [load_left,load_left,hl,hwl]
    | inr i => rw [load_right,load_right,hr,hvr]

omit [Fintype E] [Fintype F] in
lemma pl (U : E → P → Prop) (V : F → Q → Prop) (x : P ⊕ Q → ℝ) (e : E) :
    load (par U V) x (.inl e) = load U (x ∘ Sum.inl) e := by
  simp [load,Fintype.sum_sum_type,par]
  exact Finset.sum_congr rfl fun i _ => by split <;> rename_i ht' <;> simp [ht']

omit [Fintype E] [Fintype F] in
lemma pr (U : E → P → Prop) (V : F → Q → Prop) (x : P ⊕ Q → ℝ) (e : F) :
    load (par U V) x (.inr e) = load V (x ∘ Sum.inr) e := by
  simp [load,Fintype.sum_sum_type,par]
  exact Finset.sum_congr rfl fun i _ => by split <;> rename_i ht' <;> simp [ht']

omit [Fintype E] [Fintype F] in
lemma mp (x : P ⊕ Q → ℝ) : mass x = mass (x ∘ Sum.inl) + mass (x ∘ Sum.inr) := by
  simp [mass,Fintype.sum_sum_type]

lemma p_left {x y : P ⊕ Q → ℝ} {l h d : E ⊕ F → ℝ} (c : Compare (par U V) x y l h d) :
    Compare U (x ∘ Sum.inl) (y ∘ Sum.inl) (l ∘ Sum.inl) (h ∘ Sum.inl) (d ∘ Sum.inl) := by
  refine ⟨fun i => c.x0 _,fun i => c.y0 _,?_,?_,?_,?_⟩
  · intro i hi j
    have ht := c.usex (.inl i) hi (.inl j)
    simp [exclusive,Fintype.sum_sum_type,par] at ht ⊢
    refine le_trans (le_of_eq ?_) (ht.trans (le_of_eq ?_)) <;>
      exact Finset.sum_congr rfl fun e _ => by split <;> rename_i ht' <;> simp [ht']
  · intro i hi j
    have ht := c.usey (.inl i) hi (.inl j)
    simp [pathCost,Fintype.sum_sum_type,par] at ht ⊢
    refine le_trans (le_of_eq ?_) (ht.trans (le_of_eq ?_)) <;>
      exact Finset.sum_congr rfl fun e _ => by split <;> rename_i ht' <;> simp [ht']
  · intro e he
    exact c.over (.inl e) (by rw [pl,pl]; exact he)
  · intro e he
    exact c.under (.inl e) (by rw [pl,pl]; exact he)

lemma p_right {x y : P ⊕ Q → ℝ} {l h d : E ⊕ F → ℝ} (c : Compare (par U V) x y l h d) :
    Compare V (x ∘ Sum.inr) (y ∘ Sum.inr) (l ∘ Sum.inr) (h ∘ Sum.inr) (d ∘ Sum.inr) := by
  refine ⟨fun i => c.x0 _,fun i => c.y0 _,?_,?_,?_,?_⟩
  · intro i hi j
    have ht := c.usex (.inr i) hi (.inr j)
    simp [exclusive,Fintype.sum_sum_type,par] at ht ⊢
    refine le_trans (le_of_eq ?_) (ht.trans (le_of_eq ?_)) <;>
      exact Finset.sum_congr rfl fun e _ => by split <;> rename_i ht' <;> simp [ht']
  · intro i hi j
    have ht := c.usey (.inr i) hi (.inr j)
    simp [pathCost,Fintype.sum_sum_type,par] at ht ⊢
    refine le_trans (le_of_eq ?_) (ht.trans (le_of_eq ?_)) <;>
      exact Finset.sum_congr rfl fun e _ => by split <;> rename_i ht' <;> simp [ht']
  · intro e he
    exact c.over (.inr e) (by rw [pr,pr]; exact he)
  · intro e he
    exact c.under (.inr e) (by rw [pr,pr]; exact he)

end

/-! ## Closure under parallel composition -/

section
variable {P E Q F : Type} [Fintype P] [Fintype E] [Fintype Q] [Fintype F]
variable {U : E → P → Prop} {V : F → Q → Prop}

omit [Fintype E] in
lemma exists_use {x : P → ℝ} (h : 0 < mass x) : ∃ i, 0 < x i := by
  by_contra! hl
  exact h.not_ge (Finset.sum_nonpos fun i _ => hl i)

omit [Fintype E] in
lemma mass0 {x : P → ℝ} (h : ∀ i, 0 ≤ x i) : 0 ≤ mass x :=
  Finset.sum_nonneg fun i _ => h i

lemma clash {x y : P → ℝ} {l h d : E → ℝ} (c : Compare U x y l h d)
    {i j : P} (hi : 0 < x i) (hj : 0 < y j) (hr : ∃ e, U e i)
    (hd : ∀ e, U e i → ¬ U e j)
    (ht : ∀ e, U e i → load U y e < load U x e)
    (hh : ∀ e, U e j → load U x e ≤ load U y e) : False := by
  obtain ⟨e,he⟩ := hr
  have h₁ : exclusive U d i j < exclusive U l i j :=
    strict_exc U (fun a ha _ => (c.over a (ht a ha)).le) he (hd e he) (c.over e (ht e he))
  have h₂ : exclusive U h j i ≤ exclusive U d j i :=
    exc_mono fun a ha _ => c.under a (hh a ha)
  have h₃ : exclusive U d j i ≤ exclusive U d i j :=
    sub_nonpos.mp (by rw [exc_sub]; exact sub_nonpos.mpr (c.usey j hj i))
  exact h₁.not_ge ((c.usex i hi j).trans (h₂.trans h₃))

lemma crosslr (a : StructureOK U) (b : StructureOK V)
    {x y : P ⊕ Q → ℝ} {l h d : E ⊕ F → ℝ} (c : Compare (par U V) x y l h d)
    (hl : mass (y ∘ Sum.inl) < mass (x ∘ Sum.inl))
    (hr : mass (x ∘ Sum.inr) ≤ mass (y ∘ Sum.inr)) : mass (y ∘ Sum.inr) ≤ 0 := by
  by_contra! hp
  obtain ⟨i,hi⟩ := exists_use ((mass0 (p_left c).y0).trans_lt hl)
  obtain ⟨j,hj⟩ := exists_use hp
  obtain ⟨e,he⟩ := a.roads i
  refine clash c (i := .inl i) (j := .inr j) hi hj ⟨.inl e,he⟩ ?_ ?_ ?_
  · rintro (f|f) <;> simp [par]
  · rintro (f|f) hf
    · rw [pl,pl]; exact ((a.sign (p_left c)).2 hl).2 _ hi _ hf
    · exact hf.elim
  · rintro (f|f) hf
    · exact hf.elim
    · rw [pr,pr]; exact (b.sign (p_right c)).1 hr f

lemma crossrl (a : StructureOK U) (b : StructureOK V)
    {x y : P ⊕ Q → ℝ} {l h d : E ⊕ F → ℝ} (c : Compare (par U V) x y l h d)
    (hr : mass (y ∘ Sum.inr) < mass (x ∘ Sum.inr))
    (hl : mass (x ∘ Sum.inl) ≤ mass (y ∘ Sum.inl)) : mass (y ∘ Sum.inl) ≤ 0 := by
  by_contra! hp
  obtain ⟨i,hi⟩ := exists_use ((mass0 (p_right c).y0).trans_lt hr)
  obtain ⟨j,hj⟩ := exists_use hp
  obtain ⟨e,he⟩ := b.roads i
  refine clash c (i := .inr i) (j := .inl j) hi hj ⟨.inr e,he⟩ ?_ ?_ ?_
  · rintro (f|f) <;> simp [par]
  · rintro (f|f) hf
    · exact hf.elim
    · rw [pr,pr]; exact ((b.sign (p_right c)).2 hr).2 _ hi _ hf
  · rintro (f|f) hf
    · rw [pl,pl]; exact (a.sign (p_left c)).1 hl f
    · exact hf.elim

lemma zero_high {x y : P → ℝ} {l h d : E → ℝ} (c : Compare U x y l h d)
    (hxy : mass x ≤ mass y) (hy : mass y ≤ 0) : High U x y := by
  have z {w : P → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : mass w ≤ 0) (i : P) : w i = 0 :=
    le_antisymm ((Finset.single_le_sum (f := w) (fun k _ => hw k) (Finset.mem_univ i)).trans hm) (hw i)
  constructor
  · intro e
    simp [load,z c.y0 hy,z c.x0 (hxy.trans hy)]
  · intro i hi
    exact (hi.ne' (z c.x0 (hxy.trans hy) i)).elim

lemma fork_ok (a : StructureOK U) (b : StructureOK V) : StructureOK (par U V) := by
  constructor
  · rintro (i|i)
    · obtain ⟨e,he⟩ := a.roads i; exact ⟨.inl e,he⟩
    · obtain ⟨e,he⟩ := b.roads i; exact ⟨.inr e,he⟩
  · intro x y l h d c
    have h₁ := crosslr a b c
    have h₂ := crossrl a b c
    have m₁ := mass0 (p_left c).x0
    have m₂ := mass0 (p_right c).x0
    constructor
    · intro hx
      rw [mp x,mp y] at hx
      have hl : mass (x ∘ Sum.inl) ≤ mass (y ∘ Sum.inl) := by
        by_contra! ht
        linarith [h₁ ht (by linarith)]
      have hr : mass (x ∘ Sum.inr) ≤ mass (y ∘ Sum.inr) := by
        by_contra! ht
        linarith [h₂ ht hl]
      rintro (e|e)
      · rw [pl,pl]; exact (a.sign (p_left c)).1 hl e
      · rw [pr,pr]; exact (b.sign (p_right c)).1 hr e
    intro hx
    rw [mp x,mp y] at hx
    have hl : High U (x ∘ Sum.inl) (y ∘ Sum.inl) := by
      rcases lt_or_ge (mass (y ∘ Sum.inl)) (mass (x ∘ Sum.inl)) with ht|ht
      · exact (a.sign (p_left c)).2 ht
      · exact zero_high (p_left c) ht (h₂ (by linarith) ht)
    have hr : High V (x ∘ Sum.inr) (y ∘ Sum.inr) := by
      rcases lt_or_ge (mass (y ∘ Sum.inr)) (mass (x ∘ Sum.inr)) with ht|ht
      · exact (b.sign (p_right c)).2 ht
      · exact zero_high (p_right c) ht (h₁ (by linarith) ht)
    constructor
    · rintro (e|e)
      · rw [pl,pl]; exact hl.1 e
      · rw [pr,pr]; exact hr.1 e
    · rintro (i|i) hi (e|e) he
      · rw [pl,pl]; exact hl.2 i hi e he
      · exact he.elim
      · exact he.elim
      · rw [pr,pr]; exact hr.2 i hi e he
  · intro z hz
    obtain ⟨w,hw,hwl⟩ := a.residual (z ∘ Sum.inl) (fun e => by rw [← pl U V]; exact hz _)
    obtain ⟨v,hv,hvr⟩ := b.residual (z ∘ Sum.inr) (fun e => by rw [← pr U V]; exact hz _)
    refine ⟨Sum.elim w v,⟨?_,?_⟩,?_⟩
    · rintro (i|i)
      · exact hw.1 i
      · exact hv.1 i
    · rw [Fintype.sum_sum_type,mp z]; exact congrArg₂ (· + ·) hw.2 hv.2
    · funext e
      cases e with
      | inl i => rw [pl,pl]; exact congrFun hwl i
      | inr i => rw [pr,pr]; exact congrFun hvr i

omit [Fintype P] [Fintype E] in
theorem SP.data (h : SP U) : ∃ (_a : Fintype P) (_b : Fintype E), Nonempty P ∧ Nonempty E ∧ StructureOK U := by
  induction h with
  | link => exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,base_ok⟩
  | chain _ _ a b =>
    obtain ⟨_,_,_,_,a⟩ := a
    obtain ⟨_,_,_,_,b⟩ := b
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,chain_ok a b⟩
  | fork _ _ a b =>
    obtain ⟨_,_,_,_,a⟩ := a
    obtain ⟨_,_,_,_,b⟩ := b
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,fork_ok a b⟩

theorem SP.ok (h : SP U) : StructureOK U := by
  rename_i fp fe
  obtain ⟨a,b,_,_,ht⟩ := h.data
  have h₁ : a = fp := Subsingleton.elim _ _
  have h₂ : b = fe := Subsingleton.elim _ _
  subst a
  subst b
  exact ht

end

/-! ## Strictly increasing reference prices -/

section
variable {P E : Type} [Fintype P] [Fintype E]
variable {U : E → P → Prop}

def tiny (η t : ℝ) := η * max t 0 / (1 + max t 0)

lemma tnn {η : ℝ} (he : 0 < η) (x : ℝ) : 0 ≤ tiny η x :=
  div_nonneg (mul_nonneg he.le (le_max_right _ _)) (by linarith [le_max_right x 0])

lemma tinc {η x y : ℝ} (he : 0 < η) (h : x ≤ y) : tiny η x ≤ tiny η y := by
  unfold tiny
  apply (div_le_div_iff₀ (by linarith [le_max_right x 0]) (by linarith [le_max_right y 0])).mpr
  linarith only [mul_le_mul_of_nonneg_left (max_le_max h (le_refl (0 : ℝ))) he.le]

lemma tlt {η x y : ℝ} (he : 0 < η) (hx : 0 ≤ x) (h : x < y) : tiny η x < tiny η y := by
  unfold tiny
  rw [max_eq_left hx,max_eq_left (hx.trans h.le)]
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  linarith only [mul_lt_mul_of_pos_left h he]

lemma tcont (η : ℝ) : Continuous (tiny η) := by
  unfold tiny
  exact (continuous_const.mul (continuous_id.max continuous_const)).div
    (continuous_const.add (continuous_id.max continuous_const))
    (fun x => by change 1 + max x 0 ≠ 0; linarith [le_max_right x 0])

def C (G : Roads E) (v : E → ℝ) := G.A v + G.B v

lemma costC (G : Roads E) (v : E → ℝ) : Roads.cost G.lat v = C G v := by
  unfold Roads.cost Roads.lat C Roads.A Roads.B
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma A0 (G : Roads E) (v : E → ℝ) : 0 ≤ G.A v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (G.ha i) (sq_nonneg _)

lemma B0 (G : Roads E) {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) : 0 ≤ G.B v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (G.hb i) (hv i)

omit [Fintype E] in
lemma load_le {x : P → ℝ} {r : ℝ} (hx : Feas r x) (e : E) : load U x e ≤ r := by
  rw [← hx.2]
  exact Finset.sum_le_sum fun i _ => by split <;> simp [hx.1]

omit [Fintype E] in
lemma path_le {x : P → ℝ} {i : P} {e : E} (hx : ∀ i, 0 ≤ x i) (hu : U e i) :
    x i ≤ load U x e := by
  have h := Finset.single_le_sum (f := fun j => if U e j then x j else 0)
    (fun j _ => by split <;> simp [hx]) (Finset.mem_univ i)
  simpa [load,hu] using h

def Budget (U : E → P → Prop) (G : Roads E) (η : ℝ) : Prop :=
  ∀ (r : ℝ) (z : P → ℝ), 0 < r → Feas r z → ∀ f w : E → ℝ,
    (∀ e, 0 ≤ f e) → (∀ e, f e ≤ 2*r) → (∀ e, w e ≤ 2*r) →
      (∑ e, f e * tiny η (w e)) ≤ 1/10000000 * C G (load U z)

def Charged (U : E → P → Prop) (G : Roads E) := ∀ i, ∃ e, U e i ∧ 0 < G.a e + G.b e

lemma econ_lower [Nonempty P] (G : Roads E) (hc : Charged U G) :
    ∃ c : ℝ, 0 < c ∧ ∀ r z, 0 < r → Feas r z →
      c*r^2 ≤ (1+2*r)*C G (load U z) := by
  choose j hj hjp using hc
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ
    (fun i => G.a (j i) + G.b (j i)) Finset.univ_nonempty
  let b := G.a (j k) + G.b (j k)
  let N : ℝ := Fintype.card P
  have hn : 0 < N := by unfold N; positivity
  have hb : 0 < b := hjp k
  refine ⟨b/N^2,by positivity,?_⟩
  intro r z hr hz
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  let e := j i
  let x := load U z
  have hx : ∀ a, 0 ≤ x a := load_pos hz.1
  have he : x e ≤ r := load_le hz e
  have ht : r ≤ N*x e := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun p hp =>
      (hi p hp).trans (path_le hz.1 (hj i)))
    simpa only [hz.2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h
  have ha : G.a e * x e ^ 2 ≤ G.A x := Finset.single_le_sum
    (f := fun u => G.a u * x u ^ 2) (fun u _ => mul_nonneg (G.ha u) (sq_nonneg _)) (Finset.mem_univ e)
  have hd : G.b e * x e ≤ G.B x := Finset.single_le_sum
    (f := fun u => G.b u * x u) (fun u _ => mul_nonneg (G.hb u) (hx u)) (Finset.mem_univ e)
  have hd' : G.b e * (x e)^2 ≤ r * G.B x := by
    linarith only [mul_le_mul_of_nonneg_left hd hr.le,
      mul_le_mul_of_nonneg_left he (mul_nonneg (G.hb e) (hx e))]
  have h₁ : b/N^2 * r^2 ≤ b*(x e)^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < N^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht 2) hb.le]
  have h₂ : b ≤ G.a e + G.b e := hk i (Finset.mem_univ i)
  apply h₁.trans
  change _ ≤ (1+2*r)*(G.A x+G.B x)
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (x e)),ha,hd',B0 G hx,
    mul_nonneg hr.le (A0 G x),mul_nonneg hr.le (B0 G hx)]

theorem small_charge [Nonempty P] [Nonempty E] (G : Roads E) (hc : Charged U G) :
    ∃ η : ℝ, 0 < η ∧ Budget U G η := by
  obtain ⟨c,hc0,hh⟩ := econ_lower G hc
  let D : ℝ := Fintype.card E
  have hd : 0 < D := by unfold D; positivity
  let η := c / (40000000*D)
  have he : 0 < η := by unfold η; positivity
  refine ⟨η,he,?_⟩
  intro r z hr hz f w hf hfr hwr
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul (hfr i) (tinc he (hwr i)) (tnn he (w i)) (by linarith : 0 ≤ 2*r)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  apply h.trans
  change D * (2*r*tiny η (2*r)) ≤ _
  unfold tiny
  rw [max_eq_left (by linarith : 0 ≤ 2*r),← mul_div_assoc,← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0 < 1+2*r)).mpr
  have heq : η * (40000000*D) = c := div_mul_cancel₀ _ (by positivity)
  linarith only [congrArg (fun u => u*r^2) heq,hh r z hr hz]

end

/-! ## One schedule for all demands -/

section
variable {P E : Type} [Fintype P] [Fintype E]
variable {U : E → P → Prop}

open Filter Topology

variable (U : E → P → Prop) (G : Roads E) (η : ℝ)

def refL (e : E) (x : ℝ) := G.lat e x + tiny η x

def Ref (y : P → ℝ) := ∀ j, 0 < y j → ∀ i,
  pathCost U (fun e => refL G η e (load U y e)) j ≤ pathCost U (fun e => refL G η e (load U y e)) i

def Keep (v : E → ℝ) (r : ℝ) := (∃ y, Feas r y ∧ Ref U G η y ∧ v = load U y) ∧
  G.A v ≤ 6*G.B v

/-- Pool offers over all retained reference flows. A strict cutoff keeps
the lower value at a jump. Only the local load x varies with current demand. -/
def offers (i : E) (x : ℝ) : Set ℝ := {t | t = G.lat i x ∨
  ∃ v r, Keep U G η v r ∧ v i < 108/100*x ∧ t = G.lat i (v i)}

def core (i : E) (x : ℝ) := sSup (offers U G η i x)
def schedule (i : E) (x : ℝ) := core U G η i x + tiny η (108/100*x)

lemma base (i : E) (x : ℝ) : G.lat i x ∈ offers U G η i x := Or.inl rfl
lemma bnd (i : E) (x : ℝ) : BddAbove (offers U G η i x) := by
  refine ⟨G.lat i (108/100 * max x 0),?_⟩
  rintro _ (rfl | ⟨_,_,_,hx,rfl⟩)
  · exact G.lat_regular.1 i (by linarith [le_max_left x 0,le_max_right x 0])
  · exact G.lat_regular.1 i (by linarith [le_max_left x 0])

lemma low (i : E) (x : ℝ) : G.lat i x ≤ core U G η i x :=
  le_csSup (bnd U G η i x) (base U G η i x)

lemma active {i : E} {x r : ℝ} {v : E → ℝ} (hv : Keep U G η v r) (h : v i < 108/100*x) :
    G.lat i (v i) ≤ core U G η i x :=
  le_csSup (bnd U G η i x) (Or.inr ⟨v,r,hv,h,rfl⟩)

lemma cap (i : E) {x : ℝ} (hx : 0 ≤ x) : schedule U G η i x ≤ refL G η i (108/100*x) := by
  apply add_le_add_left
  apply csSup_le ⟨_,base U G η i x⟩
  rintro _ (rfl|⟨_,_,_,ht,rfl⟩)
  · exact G.lat_regular.1 i (by linarith)
  · exact G.lat_regular.1 i ht.le

lemma core_reg : Regular (core U G η) := by
  constructor
  · intro i x y h
    apply csSup_le ⟨_,base U G η i x⟩
    rintro _ (rfl|⟨_,_,hv,ht,rfl⟩)
    · exact (G.lat_regular.1 i h).trans (low U G η i y)
    · exact active U G η hv (by linarith)
  intro i x y hx hy
  obtain ⟨u,hu,hyu⟩ := (lt_csSup_iff (bnd U G η i x) ⟨_,base U G η i x⟩).mp hy
  rcases hu with rfl|⟨v,r,hv,ht,rfl⟩
  · obtain ⟨z,hz,hzx,hl⟩ := G.lat_regular.2 i x y hx hyu
    exact ⟨z,hz,hzx,hl.trans_le (low U G η i z)⟩
  · let z := max 0 ((100/108*v i+x)/2)
    have h : (100/108*v i+x)/2 ≤ z := le_max_right _ _
    refine ⟨z,le_max_left _ _,max_lt hx (by linarith),hyu.trans_le ?_⟩
    exact active U G η hv (by linarith)

omit [Fintype P] [Fintype E] in
lemma plus_regular {L : E → ℝ → ℝ} (hl : Regular L) {p : ℝ → ℝ} (hc : Continuous p)
    (hm : Monotone p) : Regular (fun i x => L i x + p x) := by
  refine ⟨fun i _ _ h => add_le_add (hl.1 i h) (hm h),?_⟩
  intro i x y hx hy
  obtain ⟨z,hz,hzx,hz'⟩ := hl.2 i x (y - p x) hx (by linarith)
  obtain ⟨w,hw,_,hwx,hp⟩ := Roads.left_aux hc hzx hzx (by linarith : y-L i z < p x)
  exact ⟨w,hz.trans hw.le,hwx,by linarith [hl.1 i hw.le]⟩

omit [Fintype E] in
lemma ref_reg (he : 0 < η) : Regular (refL G η) :=
  plus_regular G.lat_regular (tcont η) (fun _ _ h => tinc he h)

lemma sched_reg (he : 0 < η) : Regular (schedule U G η) :=
  plus_regular (core_reg U G η) ((tcont η).comp (show Continuous (fun x : ℝ => 108/100*x) by fun_prop))
    (fun _ _ h => tinc he (by linarith))

omit [Fintype E] in
lemma ref_cont (e : E) : Continuous (refL G η e) :=
  (show Continuous (G.lat e) by unfold Roads.lat; fun_prop).add (tcont η)

omit [Fintype E] in
lemma ref_strict (he : 0 < η) (e : E) {x y : ℝ} (hx : 0 ≤ x) (hl : x < y) :
    refL G η e x < refL G η e y :=
  add_lt_add_of_le_of_lt (G.lat_regular.1 e hl.le) (tlt he hx hl)

theorem ref_exists [Nonempty P] (he : 0 < η) {r : ℝ} (hr : 0 < r) :
    ∃ y, Feas r y ∧ Ref U G η y := by
  obtain ⟨y,hy,hs⟩ := exists_ue U (ref_reg G η he) r hr
  refine ⟨y,hy,?_⟩
  intro i hi j
  have ht : Tendsto (fun t => exclusive U (fun e => refL G η e (load U y e+t)) j i)
      (𝓝[>] 0) (𝓝 (exclusive U (fun e => refL G η e (load U y e)) j i)) := by
    refine tendsto_exc fun e _ _ => ?_
    have hc : Continuous (fun t => refL G η e (load U y e+t)) :=
      (ref_cont G η e).comp (continuous_const.add continuous_id)
    simpa only [add_zero] using (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  have hh := ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin
    (fun t ht => hs i hi j t ht))
  exact sub_nonpos.mp (by rw [← exc_sub]; exact sub_nonpos.mpr hh)

def pay (f : E → ℝ) (e : E) := schedule U G η e (f e)
def roof (f : E → ℝ) (e : E) := refL G η e (108/100*f e)

lemma use {x : P → ℝ} (hx : ∀ i, 0 ≤ x i) (he : UE U (schedule U G η) x)
    (i : P) (hi : 0 < x i) (j : P) :
    exclusive U (pay U G η (load U x)) i j ≤ exclusive U (roof G η (load U x)) j i := by
  have h : Tendsto (fun t => exclusive U
      (fun e => refL G η e (108/100*(load U x e + t))) j i)
      (𝓝[>] 0) (𝓝 (exclusive U (roof G η (load U x)) j i)) := by
    refine tendsto_exc fun e _ _ => ?_
    have hc : Continuous (fun t => refL G η e (108/100*(load U x e + t))) :=
      (ref_cont G η e).comp (show Continuous (fun t : ℝ => 108/100*(load U x e+t)) by fun_prop)
    simpa only [roof,add_zero] using
      (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  apply ge_of_tendsto h
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
  exact (he i hi j t ht).trans (exc_mono fun e _ _ =>
    cap U G η e (add_nonneg (load_pos hx e) ht.le))

end

/-! ## Bounding surcharge expenditures -/

section
variable {P E : Type} [Fintype P] [Fintype E]
variable {U : E → P → Prop}

variable {G : Roads E} {η : ℝ}

lemma ref_order (hs : Sign U) (he : 0 < η) {v w : E → ℝ} {p q : ℝ}
    (hv : Keep U G η v p) (hw : Keep U G η w q) (hpq : p ≤ q) : ∀ e, v e ≤ w e := by
  obtain ⟨x,hx,ox,rfl⟩ := hv.1
  obtain ⟨y,hy,oy,rfl⟩ := hw.1
  let l := fun e => refL G η e (load U x e)
  let d := fun e => refL G η e (load U y e)
  have c : Compare U x y l l d := by
    refine ⟨hx.1,hy.1,?_,oy,?_,?_⟩
    · intro i hi j
      exact sub_nonpos.mp (by rw [exc_sub]; exact sub_nonpos.mpr (ox i hi j))
    · intro i hi
      exact ref_strict G η he i (load_pos hy.1 i) hi
    · intro i hi
      exact (ref_reg G η he).1 i hi
  exact (hs c).1 (by unfold mass; rw [hx.2,hy.2]; exact hpq)

lemma compare_scaled (he : 0 < η) {x y : P → ℝ} {r : ℝ}
    (hx : ∀ i, 0 ≤ x i) (h : UE U (schedule U G η) x) (hy : Feas r y)
    (ho : Ref U G η y) (ht : G.A (load U y) ≤ 6*G.B (load U y)) :
    Compare U x (fun j => 100/108*y j) (pay U G η (load U x)) (roof G η (load U x))
      (fun e => refL G η e (load U y e)) := by
  refine ⟨hx,fun i => mul_nonneg (by norm_num) (hy.1 i),use U G η hx h,?_,?_,?_⟩
  · intro i hi j
    exact ho i (by linarith) j
  · intro e hlt
    rw [load_scale] at hlt
    have h' : load U y e < 108/100*load U x e := by linarith
    have hk : Keep U G η (load U y) r := ⟨⟨y,hy,ho,rfl⟩,ht⟩
    exact add_lt_add_of_le_of_lt (active U G η hk h') (tlt he (load_pos hy.1 e) h')
  · intro e hle
    rw [load_scale] at hle
    exact (ref_reg G η he).1 e (by linarith)

lemma scaled_order (hs : Sign U) (he : 0 < η) {x : P → ℝ} {r : ℝ}
    (hx : Feas r x) (h : UE U (schedule U G η) x)
    {v : E → ℝ} {p : ℝ} (ht : Keep U G η v p) :
    (r ≤ 100/108*p → ∀ e, 108/100 * load U x e ≤ v e) ∧
    (100/108*p < r → ∀ e, v e ≤ 108/100 * load U x e) := by
  obtain ⟨y,hy,ho,rfl⟩ := ht.1
  obtain ⟨ha,hb⟩ := hs (compare_scaled he hx.1 h hy ho ht.2)
  have hsum : mass (fun j => 100/108*y j) = 100/108*p := by
    unfold mass; rw [← Finset.mul_sum,hy.2]
  have hx' : mass x = r := hx.2
  rw [hsum,hx'] at ha hb
  constructor
  · intro hl e
    have he' := ha hl e
    rw [load_scale] at he'
    linarith
  · intro hl e
    have he' := (hb hl).1 e
    rw [load_scale] at he'
    linarith

def extra (U : E → P → Prop) (G : Roads E) (η : ℝ) (f : E → ℝ) (e : E) :=
  f e * (core U G η e (f e) - G.lat e (f e))

lemma one_extra (hs : Sign U) (he : 0 < η) {x : P → ℝ} {r : ℝ}
    (hx : Feas r x) (h : UE U (schedule U G η) x) (e : E) :
    ∃ v p, Keep U G η v p ∧ G.B v ≤ 108/100 * G.B (load U x) ∧
      extra U G η (load U x) e ≤ 9/100*(G.a e * v e ^ 2) := by
  let f := load U x
  have hf : ∀ e, 0 ≤ f e := load_pos hx.1
  by_cases hz : extra U G η f e ≤ 0
  · have ht : Keep U G η 0 0 := by
      refine ⟨⟨0,⟨fun _ => le_rfl,by simp⟩,?_,?_⟩,by simp [Roads.A,Roads.B]⟩
      · intro i hi
        exact False.elim ((lt_irrefl 0) hi)
      · funext e; simp [load]
    have hb : 0 ≤ G.B (load U x) := B0 G hf
    refine ⟨0,0,ht,?_,?_⟩
    · rw [show G.B 0 = 0 by simp [Roads.B]]
      linarith
    · simpa [f] using hz
  have hl : G.lat e (f e) < core U G η e (f e) := by
    by_contra! hn
    exact hz (mul_nonpos_of_nonneg_of_nonpos (hf e) (sub_nonpos.mpr hn))
  have hh : (9 * core U G η e (f e) + G.lat e (f e))/10 < core U G η e (f e) := by linarith
  obtain ⟨t,ht,hlt⟩ := (lt_csSup_iff (bnd U G η e (f e)) ⟨_,base U G η e (f e)⟩).mp hh
  rcases ht with rfl|⟨v,p,hv,ht,rfl⟩
  · linarith
  have hv0 : ∀ i, 0 ≤ v i := by
    obtain ⟨_,hy,_,rfl⟩ := hv.1
    exact load_pos hy.1
  have hh' := scaled_order hs he hx h hv
  have hpr : 100/108*p < r := lt_of_not_ge fun hn => ht.not_ge (hh'.1 hn e)
  refine ⟨v,p,hv,?_,?_⟩
  · unfold Roads.B
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (hh'.2 hpr i) (G.hb i)]
  · change f e * (core U G η e (f e) - G.lat e (f e)) ≤ _
    have hfv : f e < v e := by
      by_contra! hbad
      linarith [(G.lat_regular.1 e hbad)]
    have ht' : v e - f e ≤ 8/108*v e := by linarith
    have h₁ : f e * (v e - f e) ≤ 8/108 * (v e)^2 := by
      linarith only [mul_le_mul_of_nonneg_left ht' (hf e),
        mul_le_mul_of_nonneg_right hfv.le (hv0 e)]
    have h₂ : 9 * (core U G η e (f e) - G.lat e (f e)) ≤ 10*(G.a e * (v e - f e)) := by
      unfold Roads.lat at hlt ⊢
      linarith
    linarith only [mul_le_mul_of_nonneg_left h₂ (hf e),
      mul_le_mul_of_nonneg_left h₁ (G.ha e),mul_nonneg (G.ha e) (sq_nonneg (v e))]

/-- A single retained flow, at the largest witness demand, bounds
the sum of all road premiums. -/
lemma extras [Nonempty E] (hs : Sign U) (he : 0 < η) {x : P → ℝ} {r : ℝ}
    (hx : Feas r x) (h : UE U (schedule U G η) x) :
    ∑ e, extra U G η (load U x) e ≤ 3/5 * G.B (load U x) := by
  choose v p ht hb hp using one_extra hs he hx h
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have ha : (∑ e, extra U G η (load U x) e) ≤ 9/100 * G.A (v k) := by
    unfold Roads.A
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => (hp e).trans ?_
    have hnv : 0 ≤ v e e := by
      obtain ⟨y,hy,_,heq⟩ := (ht e).1
      rw [heq]; exact load_pos hy.1 e
    have hle := ref_order hs he (ht e) (ht k) (hk e (Finset.mem_univ e)) e
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hnv hle 2) (G.ha e)) (by norm_num)
  linarith only [ha,hb k,(ht k).2,B0 G (load_pos (U := U) hx.1)]

end

/-! ## Comparisons using the reference flow -/

section
variable {P E : Type} [Fintype P] [Fintype E]
variable {U : E → P → Prop}

variable {G : Roads E} {η : ℝ}

lemma total_compare {x y : P → ℝ} {s t : ℝ} {l d : E → ℝ}
    (hx : Feas s x) (hy : Feas t y)
    (h : ∀ i, 0 < x i → ∀ j, pathCost U l i ≤ pathCost U d j) :
    (∑ e, load U x e * l e) * t ≤ s * (∑ e, load U y e * d e) := by
  rw [← exchange,← exchange,← hx.2,← hy.2,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (hx.1 i).eq_or_lt with hi|hi
  · simp [← hi]
  linarith only [mul_le_mul_of_nonneg_left (h i hi j) (mul_nonneg hi.le (hy.1 j))]

def W (G : Roads E) (v : E → ℝ) := 1/4 * G.A v + 1/2 * G.B v

/-- At twice the demand the reference load v yields a near-optimal
comparison flow v/2 under the original costs. -/
lemma opt_charge {r : ℝ} (hr : 0 < r) (he : 0 < η) (hb : Budget U G η)
    {y z : P → ℝ} (hy : Feas (2*r) y) (ho : Ref U G η y) (hz : Feas r z) :
    W G (load U y) ≤ (1 + 1/10000000) * C G (load U z) := by
  let v := load U y
  let a := load U z
  have h := total_compare hy hz ho
  have h₁ : (∑ e, v e * refL G η e (v e)) ≤ ∑ e, 2*a e * refL G η e (v e) := by
    apply le_of_mul_le_mul_right _ hr
    simp_rw [mul_assoc (2:ℝ) (a _) (refL G η _ _)]
    rw [← Finset.mul_sum]
    change (∑ e, v e * refL G η e (v e))*r ≤ 2*r*(∑ e, a e * refL G η e (v e)) at h
    linarith only [h]
  have h₂ := hb r z hr hz (fun e => 2*a e) v
    (fun i => mul_nonneg (by norm_num) (load_pos hz.1 i))
    (fun i => by dsimp [a]; linarith [load_le (U := U) hz i]) (load_le hy)
  have h₃ : 4*W G v + 2*(∑ e, 2*a e * refL G η e (v e)) ≤
      4*C G a + 2*(∑ e, v e * refL G η e (v e)) + 2*(∑ e, 2*a e*tiny η (v e)) := by
    unfold W C Roads.A Roads.B
    simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    unfold refL Roads.lat
    linarith only [mul_nonneg (G.ha e) (sq_nonneg (v e-2*a e)),
      mul_nonneg (show 0 ≤ v e from load_pos hy.1 e) (tnn he (v e))]
  have h₄ : 0 ≤ C G a := add_nonneg (A0 _ _) (B0 _ (load_pos hz.1))
  change W G v ≤ (1+1/10000000)*C G a
  change _ ≤ 1/10000000*C G a at h₂
  linarith only [h₁,h₂,h₃,h₄]

lemma routes {x : P → ℝ} {r : ℝ} (hx : Feas r x) (hu : UE U (schedule U G η) x)
    (i : P) (hi : 0 < x i) (j : P) :
    pathCost U (pay U G η (load U x)) i ≤ pathCost U (roof G η (load U x)) j := by
  have h := use U G η hx.1 hu i hi j
  rw [← sub_nonpos,← sub_add_sub_cancel _ (pathCost U (pay U G η (load U x)) j),← exc_sub]
  have h₁ : exclusive U (roof G η (load U x)) j i -
      exclusive U (pay U G η (load U x)) j i ≤
      pathCost U (roof G η (load U x)) j - pathCost U (pay U G η (load U x)) j := by
    unfold exclusive pathCost
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have hcap : pay U G η (load U x) e ≤ roof G η (load U x) e :=
      cap U G η e (load_pos hx.1 e)
    by_cases ha : U e i <;> by_cases hb : U e j <;> simp [ha,hb,hcap]
  linarith only [h,h₁]

def paidCost (U : E → P → Prop) (G : Roads E) (η : ℝ) (x : P → ℝ) :=
  Roads.cost (schedule U G η) (load U x)

lemma dominate (U : E → P → Prop) (G : Roads E) (he : 0 < η) (e : E) (t : ℝ) :
    G.lat e t ≤ schedule U G η e t :=
  (low U G η e t).trans (le_add_of_nonneg_right (tnn he _))

lemma bound_A {x : P → ℝ} {r : ℝ} (he : 0 < η) (hx : Feas r x) :
    G.A (load U x) ≤ paidCost U G η x := by
  have h : Roads.cost G.lat (load U x) ≤ paidCost U G η x :=
    Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (dominate U G he e _) (load_pos hx.1 e)
  rw [costC] at h
  exact (le_add_of_nonneg_right (B0 G (load_pos hx.1))).trans h

lemma roof_bound {r : ℝ} (hr : 0 < r) (hb : Budget U G η)
    {x y z : P → ℝ} {t : ℝ} (hx : Feas r x) (hu : UE U (schedule U G η) x)
    (hy : Feas (t*r) y) (hyt : t ≤ 2) (hz : Feas r z) :
    t * paidCost U G η x ≤
      (∑ e, load U y e * G.lat e (108/100*load U x e)) + 1/10000000*C G (load U z) := by
  have h := total_compare hx hy (routes hx hu)
  have h₁ : t * paidCost U G η x ≤ ∑ e, load U y e * roof G η (load U x) e := by
    apply le_of_mul_le_mul_left _ hr
    change paidCost U G η x * (t*r) ≤ _ at h
    linarith only [h]
  have h₂ := hb r z hr hz (load U y) (fun e => 108/100 * load U x e) (load_pos hy.1)
    (fun e => (load_le hy e).trans (by linarith [mul_le_mul_of_nonneg_right hyt hr.le]))
    (fun e => by linarith [load_le (U := U) hx e])
  unfold roof refL at h₁
  simp only [mul_add,Finset.sum_add_distrib] at h₁
  exact h₁.trans (add_le_add le_rfl h₂)

end

/-! ## The uniform guarantee -/

section
variable {P E : Type} [Fintype P] [Fintype E]
variable {U : E → P → Prop}

variable {G : Roads E} {η : ℝ}

lemma unretained {r : ℝ} (hr : 0 < r) (he : 0 < η) (hb : Budget U G η)
    {x y z : P → ℝ} (hx : Feas r x) (hu : UE U (schedule U G η) x)
    (hy : Feas (2*r) y) (ho : Ref U G η y) (hz : Feas r z)
    (ht : ¬ G.A (load U y) ≤ 6*G.B (load U y)) :
    paidCost U G η x ≤ 1331/1000*C G (load U z) := by
  have h₀ := opt_charge hr he hb hy ho hz
  have h₁ := roof_bound hr hb hx hu hy (by norm_num) hz
  have h₂ : (∑ e, load U y e * G.lat e (108/100*load U x e)) ≤
      G.B (load U y) + 36/100*G.A (load U y) + 81/100*G.A (load U x) := by
    unfold Roads.A Roads.B
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold Roads.lat
    linarith only [mul_nonneg (G.ha i) (sq_nonneg (2*load U y i-3*load U x i))]
  unfold W at h₀
  have hz' : 0 ≤ C G (load U z) := add_nonneg (A0 _ _) (B0 _ (load_pos hz.1))
  linarith only [h₀,h₁,h₂,hz',bound_A (U := U) (G := G) he hx,ht]

lemma account [Nonempty E] {r : ℝ} (hr : 0 < r) (hs : Sign U) (he : 0 < η)
    (hb : Budget U G η) {x z : P → ℝ} (hx : Feas r x) (hu : UE U (schedule U G η) x)
    (hz : Feas r z) : paidCost U G η x ≤ G.A (load U x) + 8/5*G.B (load U x) +
      1/10000000*C G (load U z) := by
  let f := load U x
  have hb' := hb r z hr hz f (fun e => 108/100*f e) (load_pos hx.1)
    (fun e => by dsimp [f]; linarith [load_le (U := U) hx e])
    (fun e => by dsimp [f]; linarith [load_le (U := U) hx e])
  have heq : paidCost U G η x = G.A f + G.B f +
      (∑ e, extra U G η f e) + (∑ e, f e * tiny η (108/100*f e)) := by
    change Roads.cost (schedule U G η) f = _
    unfold Roads.cost schedule extra Roads.A Roads.B Roads.lat
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  dsimp [f] at hb' heq
  linarith only [heq,hb',extras hs he hx hu]

omit [Fintype E] in
lemma remainder {r : ℝ} (hs : Residual U) {x y : P → ℝ} (hx : Feas r x)
    (hy : Feas (2*r) y) (hc : ∀ i, 108/100*load U x i ≤ load U y i) :
    ∃ w, Feas (92/100*r) w ∧ ∀ i, load U w i = load U y i - 108/100*load U x i := by
  let z := fun i => y i - 108/100*x i
  have hl (e : E) : load U z e = load U y e - 108/100*load U x e := by
    simp only [z,load,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> ring
  have h : mass z = 92/100*r := by
    unfold mass z
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hx.2,hy.2]
    ring
  obtain ⟨w,hw,he⟩ := hs z (fun e => by rw [hl]; exact sub_nonneg.mpr (hc e))
  rw [h] at hw
  exact ⟨w,hw,fun i => by rw [he,hl]⟩

lemma retained [Nonempty E] {r : ℝ} (hr : 0 < r) (hs : StructureOK U) (he : 0 < η)
    (hb : Budget U G η) {x y z : P → ℝ} (hx : Feas r x) (hu : UE U (schedule U G η) x)
    (hy : Feas (2*r) y) (ho : Ref U G η y) (hz : Feas r z)
    (ht : G.A (load U y) ≤ 6*G.B (load U y)) :
    paidCost U G η x ≤ 1331/1000*C G (load U z) := by
  have ht' : Keep U G η (load U y) (2*r) := ⟨⟨y,hy,ho,rfl⟩,ht⟩
  have hcap := (scaled_order hs.sign he hx hu ht').1 (by linarith)
  obtain ⟨w,hw,hl⟩ := remainder hs.residual hx hy hcap
  have h₀ := opt_charge hr he hb hy ho hz
  have h₁ := roof_bound hr hb hx hu hw (by norm_num) hz
  have h₂ := account hr hs.sign he hb hx hu hz
  have h₃ : (∑ e, load U w e * G.lat e (108/100*load U x e)) +
      11664/20000*G.A (load U x) + 108/100*G.B (load U x) ≤
      1/2*G.A (load U y) + G.B (load U y) := by
    unfold Roads.A Roads.B
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hl]
    unfold Roads.lat
    linarith only [mul_nonneg (G.ha i) (sq_nonneg (load U y i-108/100*load U x i))]
  unfold W at h₀
  have hz' : 0 ≤ C G (load U z) := add_nonneg (A0 _ _) (B0 _ (load_pos hz.1))
  linarith only [h₀,h₁,h₂,h₃,hz',B0 G (load_pos (U := U) hx.1)]

def Solves (U : E → P → Prop) (G : Roads E) (M : E → ℝ → ℝ) : Prop :=
  Regular M ∧ (∀ e t, G.lat e t ≤ M e t) ∧
  ∀ r : ℝ, 0 < r → (∃ x, Feas r x ∧ UE U M x) ∧
    ∀ x, Feas r x → UE U M x → ∀ z, Feas r z →
      Roads.cost M (load U x) ≤ 1331/1000 * Roads.cost G.lat (load U z)

theorem priced [Nonempty P] [Nonempty E] (hs : StructureOK U) (G : Roads E)
    (hc : Charged U G) : ∃ M, Solves U G M := by
  obtain ⟨η,he,hb⟩ := small_charge G hc
  refine ⟨schedule U G η,sched_reg U G η he,dominate U G he,fun r hr =>
    ⟨exists_ue U (sched_reg U G η he) r hr,?_⟩⟩
  intro x hx hu z hz
  obtain ⟨y,hy,ho⟩ := ref_exists U G η he (show 0 < 2*r by linarith)
  rw [costC]
  by_cases ht : G.A (load U y) ≤ 6*G.B (load U y)
  · exact retained hr hs he hb hx hu hy ho hz ht
  · exact unretained hr he hb hx hu hy ho hz ht

theorem free [Nonempty P] (G : Roads E) (hc : ¬ Charged U G) : ∃ M, Solves U G M := by
  unfold Charged at hc
  push Not at hc
  obtain ⟨j,hj⟩ := hc
  refine ⟨G.lat,G.lat_regular,fun _ _ => le_rfl,fun r hr =>
    ⟨exists_ue U G.lat_regular r hr,?_⟩⟩
  intro x hx hu z hz
  have h₀ : pathCost U (fun e => G.lat e (load U x e)) j = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    split
    · rename_i h
      have h₁ : G.a e = 0 := by linarith [G.ha e,G.hb e,hj e h]
      have h₂ : G.b e = 0 := by linarith [G.ha e,G.hb e,hj e h]
      simp [Roads.lat,h₁,h₂]
    · rfl
  have hb : Roads.cost G.lat (load U x) ≤ 0 := by
    unfold Roads.cost
    rw [← exchange U x (fun e => G.lat e (load U x e))]
    apply Finset.sum_nonpos
    intro i _
    rcases (hx.1 i).eq_or_lt with h|h
    · simp [← h]
    · exact mul_nonpos_of_nonneg_of_nonpos h.le (((std_of_ue U G hu) i h j).trans_eq h₀)
  apply hb.trans
  rw [costC]
  exact mul_nonneg (by norm_num) (add_nonneg (A0 G _) (B0 G (load_pos hz.1)))

/-- The same modification works for every positive demand on a finite
two-terminal series-parallel network. Added delays count in the numerator. -/
theorem all_series_parallel (hs : SP U) (G : Roads E) : ∃ M, Solves U G M := by
  obtain ⟨a,b,hp,he,hs'⟩ := hs.data
  clear hs'
  clear a b
  by_cases hc : Charged U G
  · exact priced hs.ok G hc
  · exact free G hc

end

/-! ## Recovering equation (1) and the stated guarantee -/

section
open Filter Topology
variable {P E : Type} [Fintype P] [Fintype E]
variable {U : E → P → Prop} {M : E → ℝ → ℝ}

lemma change (U : E → P → Prop) (M : E → ℝ → ℝ) (x : P → ℝ) (i j : P) (t : ℝ) :
    trip U M (move x i j t) j - trip U M x i =
    exclusive U (fun e => M e (load U x e+t)) j i -
    exclusive U (fun e => M e (load U x e)) i j := by
  unfold trip pathCost exclusive
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : U e i <;> by_cases g : U e j <;> simp [move_load,h,g]

lemma rising (h : ∀ e, Monotone (M e)) (x : P → ℝ) (i j : P) :
    Monotone (fun t => trip U M (move x i j t) j) := by
  intro a b hab
  apply (sub_le_sub_iff_right (trip U M x i)).mp
  rw [change,change]
  apply (sub_le_sub_iff_right _).mpr
  exact exc_mono (fun e _ _ => h e (by linarith))

theorem equation_one_iff (h : ∀ e, Monotone (M e)) (x : P → ℝ) :
    EquationOne U M x ↔ UE U M x := by
  constructor
  · intro hp i hi j ε he
    have hc := (rising (U := U) h x i j).tendsto_nhdsGT (0:ℝ)
    have hle := hp i hi j
    rw [hc.liminf_eq] at hle
    have ht : 0 ≤ trip U M (move x i j ε) j - trip U M x i := by
      apply sub_nonneg.mpr
      apply hle.trans
      apply le_of_tendsto hc
      filter_upwards [(gt_mem_nhds he).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))] with u hu
      exact rising h x i j (le_of_lt hu)
    rw [change] at ht
    exact sub_nonneg.mp ht
  · intro hu i hi j
    have ht := (rising (U := U) h x i j).tendsto_nhdsGT (0:ℝ)
    rw [ht.liminf_eq]
    apply ge_of_tendsto ht
    filter_upwards [show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin] with u hu'
    apply sub_nonneg.mp
    rw [change]
    exact sub_nonneg.mpr (hu i hi j u hu')

end

/-- The improvement 7/3000 works at every depth of series and parallel composition. -/
theorem series_parallel : SeriesParallelClaim := by
  intro P E fp fe U hs G
  obtain ⟨M,h,hd,hw⟩ := all_series_parallel hs G
  refine ⟨M,h,hd,?_⟩
  rw [show (4:ℝ)/3-7/3000 = 1331/1000 by norm_num]
  simp only [equation_one_iff h.1]
  exact hw

end RoutingSP
end
