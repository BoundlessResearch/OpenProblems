import Boundless.Problems.Curated.DirectedShortestPathEdgeDiscrepancy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Hereditary edge discrepancy for directed unique shortest paths.
Mark any set of arcs and work on the n tails, not the set of arcs. Two sampled
marked tails, in their order on a path, determine its marked middle including
the last tail. Color a constant fraction at a time using these small cores.
-/

namespace MarkedTails
open Finset
noncomputable section
variable {n : ℕ}

def Framed (R : Fin n → Fin n → Finset (Fin n)) : Prop :=
  ∀ (T : Finset (Fin n)) (u v : Fin n), (T ∩ R u v).Nonempty →
    ∃ a ∈ T, ∃ b ∈ T, T ∩ R u v ⊆ insert b (R a b) ∧ insert b (R a b) ⊆ R u v

def bias (D B : Finset (Fin n)) : ℝ := ∑ i ∈ D, if i ∈ B then (1:ℝ) else -1

end
end MarkedTails

namespace MarkedTails

open Boundless.Problems.Curated.DirectedShortestPathEdgeDiscrepancy Finset

variable {n : ℕ} {G : WDigraph n} {u v a : Fin n}
  {e : Fin n × Fin n} {p q : List (Fin n × Fin n)}

private lemma cost_cons (G : WDigraph n) (e : Fin n × Fin n) (p : List (Fin n × Fin n)) :
    length G (e :: p) = G.weight e + length G p := by
  simp [length]

private lemma cost_append (G : WDigraph n) (p q : List (Fin n × Fin n)) :
    length G (p ++ q) = length G p + length G q := by
  simp [length]

/-- Starting at a visited vertex, the remaining path costs no more than the original. -/
private lemma from_visited (hp : IsPath G u v p) (ha : a ∈ vertices u p) :
    ∃ q, IsPath G a v q ∧ length G q ≤ length G p := by
  induction p generalizing u with
  | nil =>
    simp only [vertices, List.mem_singleton] at ha
    exact ⟨[], ha.symm ▸ hp, le_rfl⟩
  | cons e p ih =>
    rw [vertices, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨e :: p, hp, le_rfl⟩
    rw [IsPath] at hp
    obtain ⟨q, hq, hle⟩ := ih hp.2.2.2 ha
    refine ⟨q, hq, hle.trans ?_⟩
    rw [cost_cons]
    exact le_add_of_nonneg_left (G.weight_pos e hp.1).le

/-- Prepend edges of the first path in reverse order. If the new start is already
visited, discard the detour up to that visit rather than keeping a repeated vertex. -/
private lemma join_paths (hp : IsPath G u a p) (hq : IsPath G a v q) :
    ∃ r, IsPath G u v r ∧ length G r ≤ length G p + length G q := by
  induction p generalizing u with
  | nil =>
    rw [IsPath] at hp
    subst u
    exact ⟨q, hq, by simp [length]⟩
  | cons e p ih =>
    rw [IsPath] at hp
    obtain ⟨r, hr, hle⟩ := ih hp.2.2.2
    by_cases hu : u ∈ vertices e.2 r
    · obtain ⟨s, hs, hsr⟩ := from_visited hr hu
      refine ⟨s, hs, hsr.trans (hle.trans ?_)⟩
      rw [cost_cons, add_assoc]
      exact le_add_of_nonneg_left (G.weight_pos e hp.1).le
    · refine ⟨e :: r, ?_, ?_⟩
      · rw [IsPath]
        exact ⟨hp.1, hp.2.1, fun w hw hwu => hu (hwu ▸ hw), hr⟩
      · rw [cost_cons, cost_cons, add_assoc]
        exact add_le_add_right hle _

/-- Either side of a cut in a shortest path is shortest between its own endpoints. -/
private lemma cut_shortest (h : IsShortest G u v (p ++ q))
    (hp : IsPath G u a p) (hq : IsPath G a v q) :
    IsShortest G u a p ∧ IsShortest G a v q := by
  constructor
  · refine ⟨hp, ?_⟩
    intro s hs
    obtain ⟨t, ht, hle⟩ := join_paths hs hq
    have hc := (h.2 t ht).trans hle
    rw [cost_append] at hc
    exact le_of_add_le_add_right hc
  · refine ⟨hq, ?_⟩
    intro s hs
    obtain ⟨t, ht, hle⟩ := join_paths hp hs
    have hc := (h.2 t ht).trans hle
    rw [cost_append] at hc
    exact le_of_add_le_add_left hc

private lemma visited_prefix (u : Fin n) (p q : List (Fin n × Fin n)) :
    ∀ w ∈ vertices u p, w ∈ vertices u (p ++ q) := by
  induction p generalizing u with
  | nil =>
    intro w hw
    simp only [vertices, List.mem_singleton] at hw
    subst w
    cases q <;> simp [vertices]
  | cons e p ih =>
    intro w hw
    rw [vertices, List.mem_cons] at hw
    rw [List.cons_append, vertices, List.mem_cons]
    exact hw.imp_right (ih e.2 w)

private lemma extend_prefix (h : IsPath G u v (e :: (p ++ q)))
    (hp : IsPath G e.2 a p) : IsPath G u a (e :: p) := by
  rw [IsPath] at h ⊢
  exact ⟨h.1, h.2.1, fun w hw => h.2.2.1 w (visited_prefix e.2 p q w hw), hp⟩

variable {S : Finset (Fin n × Fin n)} {T : Finset (Fin n)}

/-- Tails of the marked edges of an edge list. -/
private def marked (S : Finset (Fin n × Fin n)) : List (Fin n × Fin n) → Finset (Fin n)
  | [] => ∅
  | e :: p => if e ∈ S then insert e.1 (marked S p) else marked S p

private lemma marked_append (S : Finset (Fin n × Fin n)) (p q : List (Fin n × Fin n)) :
    marked S (p ++ q) = marked S p ∪ marked S q := by
  induction p with
  | nil => simp [marked]
  | cons e p ih => by_cases h : e ∈ S <;> simp [marked, h, ih]

private lemma marked_vertex {x : Fin n} (hp : IsPath G u v p) (hx : x ∈ marked S p) :
    x ∈ vertices u p := by
  induction p generalizing u with
  | nil => simp [marked] at hx
  | cons e p ih =>
    rw [IsPath] at hp
    rw [vertices, List.mem_cons]
    rw [marked] at hx
    split at hx
    · rcases mem_insert.mp hx with h | h
      · exact Or.inl (h.trans hp.2.1)
      · exact Or.inr (ih hp.2.2.2 h)
    · exact Or.inr (ih hp.2.2.2 hx)

private lemma marked_sum (hp : IsPath G u v p) (χ : Fin n → ℤ) :
    ((p.filter (fun e => decide (e ∈ S))).map (fun e => χ e.1)).sum =
      ∑ i ∈ marked S p, χ i := by
  induction p generalizing u with
  | nil => simp [marked]
  | cons e p ih =>
    rw [IsPath] at hp
    have ht : e.1 ∉ marked S p := fun hx =>
      hp.2.2.1 e.1 (marked_vertex hp.2.2.2 hx) hp.2.1
    by_cases he : e ∈ S <;> simp [marked, he, sum_insert ht, ih hp.2.2.2]

private lemma hit_cons (T : Finset (Fin n)) (S : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) (p : List (Fin n × Fin n)) :
    T ∩ marked S (e :: p) = if e.1 ∈ T ∧ e ∈ S then insert e.1 (T ∩ marked S p)
      else T ∩ marked S p := by
  by_cases hs : e ∈ S
  · by_cases ht : e.1 ∈ T
    · simp [marked, hs, ht, inter_insert_of_mem ht]
    · simp [marked, hs, ht, inter_insert_of_notMem ht]
  · simp [marked, hs]

/-- Cut immediately before the last marked edge whose tail belongs to the sample. -/
private lemma cut_last (hp : IsPath G u v p) (hmeet : (T ∩ marked S p).Nonempty) :
    ∃ b ∈ T, ∃ q r, p = q ++ r ∧ IsPath G u b q ∧ IsPath G b v r ∧
      T ∩ marked S r = {b} := by
  induction p generalizing u with
  | nil => simp [marked] at hmeet
  | cons e p ih =>
    have hstep := hp
    rw [IsPath] at hstep
    by_cases hs : (T ∩ marked S p).Nonempty
    · obtain ⟨b, hb, q, r, hqr, hq, hr, heq⟩ := ih hstep.2.2.2 hs
      subst p
      exact ⟨b, hb, e :: q, r, rfl, extend_prefix hp hq, hr, heq⟩
    · have hz := not_nonempty_iff_eq_empty.mp hs
      rw [hit_cons, hz] at hmeet
      split at hmeet
      · rename_i he
        refine ⟨u, hstep.2.1 ▸ he.1, [], e :: p, rfl, ?_, hp, ?_⟩
        · simp [IsPath]
        · rw [hit_cons, ite_eq_left he, hz, hstep.2.1]
          rfl
      · simp at hmeet

/-- Skip to the first sampled marked tail, then keep the prefix up to the last one. -/
private lemma frame_on (hp : IsShortest G u v p) (hmeet : (T ∩ marked S p).Nonempty) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ q, IsShortest G a b q ∧
      T ∩ marked S p ⊆ insert b (marked S q) ∧ insert b (marked S q) ⊆ marked S p := by
  induction p generalizing u with
  | nil => simp [marked] at hmeet
  | cons e p ih =>
    have hstep := hp.1
    rw [IsPath] at hstep
    by_cases head : e.1 ∈ T ∧ e ∈ S
    · obtain ⟨b, hb, q, r, hcut, hq, hr, hlast⟩ := cut_last hp.1 hmeet
      refine ⟨u, hstep.2.1 ▸ head.1, b, hb, q, ?_, ?_, ?_⟩
      · rw [hcut] at hp
        exact (cut_shortest hp hq hr).1
      · rw [hcut, marked_append]
        intro x hx
        obtain ⟨hxt, hxm⟩ := mem_inter.mp hx
        rcases mem_union.mp hxm with h | h
        · exact mem_insert.mpr (Or.inr h)
        · have hxb := mem_inter.mpr ⟨hxt, h⟩
          rw [hlast, mem_singleton] at hxb
          exact mem_insert.mpr (Or.inl hxb)
      · rw [hcut, marked_append]
        have hbr : b ∈ T ∩ marked S r := by simp [hlast]
        intro x hx
        rcases mem_insert.mp hx with rfl | h
        · exact mem_union.mpr (Or.inr (mem_inter.mp hbr).2)
        · exact mem_union.mpr (Or.inl h)
    · rw [hit_cons, ite_eq_right head] at hmeet ⊢
      have hfirst : IsPath G u e.2 [e] :=
        extend_prefix (p := []) (q := p) hp.1 (by simp [IsPath])
      have hs := (cut_shortest (p := [e]) (q := p) hp hfirst hstep.2.2.2).2
      obtain ⟨a, ha, b, hb, q, hq, hleft, hright⟩ := ih hs hmeet
      refine ⟨a, ha, b, hb, q, hq, hleft, hright.trans ?_⟩
      rw [marked]
      split
      · exact subset_insert _ _
      · exact Subset.rfl

/-- The marked tails of the unique shortest paths form a framed system.
Unreachable pairs contribute the empty set. Simplicity ensures that each tail
contributes to the path sum exactly once. -/
theorem tail_system {n : ℕ} (G : WDigraph n) (hG : UniqueShortestPaths G)
    (S : Finset (Fin n × Fin n)) :
    ∃ R : Fin n → Fin n → Finset (Fin n), Framed R ∧
      ∀ u v p, IsShortest G u v p → ∀ χ : Fin n → ℤ,
        ((p.filter (fun e => decide (e ∈ S))).map (fun e => χ e.1)).sum =
          ∑ i ∈ R u v, χ i := by
  classical
  let R (u v : Fin n) := if h : ∃ p, IsShortest G u v p then marked S h.choose else ∅
  have hR : ∀ u v p, IsShortest G u v p → R u v = marked S p := by
    intro u v p hp
    have h : ∃ q, IsShortest G u v q := ⟨p, hp⟩
    dsimp only [R]
    rw [dite_eq_left h, (hG u v ⟨p, hp.1⟩).unique h.choose_spec hp]
  refine ⟨R, ?_, ?_⟩
  · intro T u v hmeet
    by_cases h : ∃ p, IsShortest G u v p
    · obtain ⟨p, hp⟩ := h
      rw [hR u v p hp] at hmeet ⊢
      obtain ⟨a, ha, b, hb, q, hq, hleft, hright⟩ := frame_on hp hmeet
      refine ⟨a, ha, b, hb, ?_⟩
      rw [hR a b q hq]
      exact ⟨hleft, hright⟩
    · simp [R, h] at hmeet
  · intro u v p hp χ
    rw [hR u v p hp]
    exact marked_sum hp.1 χ

end MarkedTails

/-! Sample the live ground set. Only one sample size is needed in each round. -/
namespace MarkedTails
open Finset Real
noncomputable section
variable {n : ℕ}

lemma union_bound {I Y : Type} [DecidableEq Y] (F : Finset I) (s : I → Finset Y)
    {x : ℝ} (h : ∀ i ∈ F, ((s i).card : ℝ) ≤ x) :
    ((F.biUnion s).card : ℝ) ≤ F.card * x := by
  have hc : ((F.biUnion s).card : ℝ) ≤ ↑(∑ i ∈ F, (s i).card) :=
    Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at hc
  exact hc.trans ((sum_le_sum h).trans_eq (by simp))

lemma avoid {A D : Finset (Fin n)} (sub : D ⊆ A) {z : ℝ} (ha : (0:ℝ) < A.card)
    (hz : z ≤ D.card) (r : ℕ) :
    (((univ : Finset (Fin r → ↥A)).filter (fun f => ∀ i, (f i).val ∉ D)).card : ℝ) ≤
      (A.card:ℝ)^r * exp (-(r:ℝ)*z/A.card) := by
  let B := (univ : Finset (Fin r → ↥A)).filter (fun f => ∀ i, (f i).val ∉ D)
  let toSmall := fun (f : ↥B) (i : Fin r) =>
    (⟨(f.val i).val,mem_sdiff.mpr ⟨(f.val i).property,(mem_filter.mp f.property).2 i⟩⟩ : ↥(A \ D))
  have inj : Function.Injective toSmall := by
    intro f g h
    apply Subtype.ext; funext i; apply Subtype.ext
    exact congrArg (fun y : ↥(A \ D) => y.val) (congrFun h i)
  have le : B.card ≤ (A \ D).card^r := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective toSmall inj
  have cmp : ((A \ D).card : ℝ) ≤ A.card * exp (-z / A.card) := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) ha.le)
    rw [mul_add, mul_div_cancel₀ _ ha.ne']
    linarith
  have hx : -(r:ℝ)*z/A.card = r * (-z/A.card) := by ring
  rw [hx, exp_nat_mul, ← mul_pow]
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr le)
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) cmp r

lemma sample (A : Finset (Fin n)) (F : Finset (Finset (Fin n))) {z : ℝ} {r : ℕ}
    (ha : (0:ℝ) < A.card) (few : (F.card:ℝ) * exp (-(r:ℝ)*z/A.card) < 1) :
    ∃ T ⊆ A, T.card ≤ r ∧ ∀ D ∈ F, D ⊆ A → Disjoint T D → (D.card:ℝ) ≤ z := by
  classical
  let big := F.filter (fun D => D ⊆ A ∧ z < (D.card:ℝ))
  let bad := fun D : Finset (Fin n) => (univ : Finset (Fin r → ↥A)).filter (fun f => ∀ i, (f i).val ∉ D)
  have ub : ((big.biUnion bad).card:ℝ) ≤ big.card * ((A.card:ℝ)^r * exp (-(r:ℝ)*z/A.card)) := by
    apply union_bound
    intro D hD
    obtain ⟨s,h⟩ := (mem_filter.mp hD).2
    exact avoid s ha h.le r
  have hlt : (big.biUnion bad).card < (univ : Finset (Fin r → ↥A)).card := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    have hf : (big.card:ℝ) * exp (-(r:ℝ)*z/A.card) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
        (exp_pos _).le) few
    exact ub.trans_lt (by linarith [mul_lt_mul_of_pos_right hf (pow_pos ha r)])
  obtain ⟨f,_,hok⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨univ.image (fun i => (f i).val), ?_, by simpa using (card_image_le (s := univ)
    (f := fun i => (f i).val)), ?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact (f i).property
  · intro D hd sub dis
    by_contra! far
    exact hok (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,sub,far⟩,mem_filter.mpr
      ⟨mem_univ _,fun i => disjoint_left.mp dis (mem_image_of_mem _ (mem_univ i))⟩⟩)

def ell (n : ℕ) : ℝ := 10 + log n

def width (n : ℕ) : ℝ := 200 * √(n:ℝ) * ell n ^ 2

def rad (n : ℕ) : ℝ := 100 * (n:ℝ) ^ ((1:ℝ)/4) * ell n ^ 2

lemma logscale (hn : 2 ≤ n) : 10 ≤ ell n ∧ ell n ≤ 21 * log n ∧ log ((n:ℝ)+1) ≤ ell n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lo := log_le_log (by norm_num : (0:ℝ) < 2) h
  have ll := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at ll
  have hi := log_le_log (show 0 < (n:ℝ)+1 by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hi
  unfold ell
  exact ⟨by linarith,by linarith,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

lemma tiny (hn : 2 ≤ n) {d : ℕ} (hd : d ≤ 4) :
    (n:ℝ)^d * exp (-10 * ell n) < 1/16 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have le : (d:ℝ) ≤ 4 := by exact_mod_cast hd
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by linarith)
  have eq : (n:ℝ)^d = exp (d * log (n:ℝ)) := by rw [exp_nat_mul, exp_log (by linarith)]
  rw [eq, ← exp_add, ← neg_neg ((d:ℝ) * _ + _), exp_neg, inv_eq_one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  apply lt_of_lt_of_le _ (add_one_le_exp _)
  unfold ell
  linarith [mul_le_mul_of_nonneg_right le hl]

lemma sample_size {m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) (large : 400 * ell n ^ 2 ≤ (m:ℝ)) :
    ∃ r : ℕ, ((r:ℝ)^2 + 1) * log ((m:ℝ)+1) ≤ (m:ℝ)/32 ∧
      -(r:ℝ)*width n/m ≤ -10*ell n := by
  have hL := (logscale hn).1
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have mpos : 0 < (m:ℝ) := by nlinarith
  have root : 20 * ell n ≤ √(m:ℝ) := by nlinarith [sqrt_nonneg (m:ℝ),sq_sqrt mpos.le]
  let r := ⌊√(m:ℝ)/(10 * ell n)⌋₊
  have up : (r:ℝ) * (10*ell n) ≤ √(m:ℝ) := (le_div_iff₀ (by linarith)).mp
    (Nat.floor_le (div_nonneg (sqrt_nonneg _) (by linarith)))
  have low : √(m:ℝ) ≤ r * (20*ell n) := by
    have h : √(m:ℝ) < ((r:ℝ)+1) * (10*ell n) :=
      (div_lt_iff₀ (by linarith)).mp (Nat.lt_floor_add_one _)
    linarith
  refine ⟨r, ?_, ?_⟩
  · have hl := (log_le_log (by positivity : 0 < (m:ℝ)+1)
      (add_le_add_left hm' 1)).trans (logscale hn).2.2
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (r:ℝ)^2+1)).trans
    have hz := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg r) (by linarith)) up 2
    rw [sq_sqrt mpos.le] at hz
    have hL' : ell n ≤ ell n ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hL' (sq_nonneg (r:ℝ))]
  · rw [div_le_iff₀ mpos]
    have e := mul_le_mul low (sqrt_le_sqrt hm') (sqrt_nonneg _) (by nlinarith [sqrt_nonneg (m:ℝ)])
    have f := mul_le_mul_of_nonneg_right e (show 0 ≤ ell n by linarith)
    rw [Real.mul_self_sqrt mpos.le] at f
    unfold width
    linarith

end
end MarkedTails

/-! The sampled first and last marked tails give a small set of possible cores.
The terminal marked edge has tail b, and is not part of the a-to-b path. -/
namespace MarkedTails
open Finset Real
noncomputable section
variable {n : ℕ}

def cores (R : Fin n → Fin n → Finset (Fin n)) (A T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  insert ∅ ((T ×ˢ T).image fun p => A ∩ insert p.2 (R p.1 p.2))

lemma cores_card (R : Fin n → Fin n → Finset (Fin n)) (A T : Finset (Fin n)) :
    (cores R A T).card ≤ T.card^2 + 1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact card_image_le.trans_eq (by rw [card_product, sq])

lemma cores_mono {R : Fin n → Fin n → Finset (Fin n)} {A T : Finset (Fin n)} :
    cores R A T ⊆ cores R A univ := by
  apply insert_subset_insert
  exact image_subset_image (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩)

lemma get_core {R : Fin n → Fin n → Finset (Fin n)} (hf : Framed R)
    {A T : Finset (Fin n)} (ht : T ⊆ A) (u v : Fin n) :
    ∃ C ∈ cores R A T, C ⊆ A ∩ R u v ∧ Disjoint T ((A ∩ R u v) \ C) := by
  by_cases h : (T ∩ R u v).Nonempty
  · obtain ⟨a,ha,b,hb,lo,hi⟩ := hf T u v h
    refine ⟨A ∩ insert b (R a b), mem_insert_of_mem (mem_image.mpr
      ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩), inter_subset_inter (Subset.refl _) hi, ?_⟩
    refine disjoint_left.mpr (fun g hg hd => ?_)
    exact (mem_sdiff.mp hd).2 (mem_inter.mpr ⟨ht hg,
      lo (mem_inter.mpr ⟨hg,(mem_inter.mp (mem_sdiff.mp hd).1).2⟩)⟩)
  · exact ⟨∅,mem_insert_self _ _,empty_subset _,disjoint_left.mpr fun g hg hd =>
      h ⟨g,mem_inter.mpr ⟨hg,(mem_inter.mp (mem_sdiff.mp hd).1).2⟩⟩⟩

lemma nets {R : Fin n → Fin n → Finset (Fin n)} (hn : 2 ≤ n) (hf : Framed R)
    (A : Finset (Fin n)) (ha : 400 * ell n ^ 2 ≤ (A.card:ℝ)) :
    ∃ B : Finset (Finset (Fin n)), (B.card:ℝ) * log ((A.card:ℝ)+1) ≤ (A.card:ℝ)/32 ∧
      ∀ u v, ∃ C ∈ B, C ⊆ A ∩ R u v ∧ (((A ∩ R u v) \ C).card:ℝ) ≤ width n := by
  have he := (logscale hn).1
  have hp : (0:ℝ) < A.card := by nlinarith
  obtain ⟨r,hr,hk⟩ := sample_size hn (by simpa using card_le_univ A) ha
  let pairs : Finset (Fin n × Fin n) := univ
  let F := (pairs ×ˢ cores R A univ).image fun p => (A ∩ R p.1.1 p.1.2) \ p.2
  have size : (F.card:ℝ) ≤ 2 * (n:ℝ)^4 := by
    have h1 : F.card ≤ n^2 * (n^2+1) := by
      apply card_image_le.trans
      rw [card_product]
      apply Nat.mul_le_mul
      · simp [pairs,sq]
      · simpa using cores_card R A univ
    have h2 : (F.card:ℝ) ≤ (n:ℝ)^2 * ((n:ℝ)^2+1) := by exact_mod_cast h1
    have h3 : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (by nlinarith : (0:ℝ) ≤ (n:ℝ)^2-1)]
  have few : (F.card:ℝ) * exp (-(r:ℝ)*width n/A.card) < 1 := by
    apply lt_of_le_of_lt (mul_le_mul size (exp_le_exp.mpr hk) (exp_pos _).le (by positivity))
    linarith [tiny hn (d := 4) le_rfl]
  obtain ⟨T,ht,hc,hit⟩ := sample A F hp few
  refine ⟨cores R A T, ?_, fun u v => ?_⟩
  · apply le_trans _ hr
    have b := (cores_card R A T).trans (Nat.add_le_add_right (Nat.pow_le_pow_left hc 2) 1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (log_nonneg (by simp))
  · obtain ⟨C,hC,hsub,hd⟩ := get_core hf ht u v
    refine ⟨C,hC,hsub,hit _ ?_ (sdiff_subset.trans inter_subset_left) hd⟩
    exact mem_image.mpr ⟨((u,v),C),mem_product.mpr ⟨mem_univ _,cores_mono hC⟩,rfl⟩

end
end MarkedTails

namespace MarkedTails
open Finset Real

namespace BiasAux
variable {n : ℕ} {A D : Finset (Fin n)}

/-- Expand a product over `A` by choosing one of the two signs at every index.
    Indices outside `D` have exponent zero for either sign. -/
private theorem moment (sub : D ⊆ A) (t : ℝ) :
    ∑ B ∈ A.powerset, Real.exp (t * bias D B) = (2 : ℝ) ^ A.card * Real.cosh t ^ D.card := by
  let c := fun i => if i ∈ D then t else 0
  have term (B : Finset (Fin n)) (hB : B ⊆ A) :
      Real.exp (t * bias D B) =
        (∏ i ∈ B, Real.exp (c i)) * ∏ i ∈ A \ B, Real.exp (-c i) := by
    let f := fun i => if i ∈ B then c i else -c i
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    apply congrArg Real.exp
    calc
      t * bias D B = ∑ i ∈ D, f i := by
        rw [bias, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        by_cases h : i ∈ B <;> simp [f, c, hi, h]
      _ = ∑ i ∈ A, f i := sum_subset sub fun i _ h => by simp [f, c, h]
      _ = (∑ i ∈ A \ B, f i) + ∑ i ∈ B, f i := (sum_sdiff hB).symm
      _ = _ := by
        rw [add_comm]
        exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by simp [f, hi])
          (sum_congr rfl fun i hi => by simp [f, (mem_sdiff.mp hi).2])
  calc
    _ = ∑ B ∈ A.powerset, (∏ i ∈ B, Real.exp (c i)) * ∏ i ∈ A \ B, Real.exp (-c i) :=
      sum_congr rfl fun B hB => term B (mem_powerset.mp hB)
    _ = ∏ i ∈ A, (Real.exp (c i) + Real.exp (-c i)) :=
      (prod_add (fun i => Real.exp (c i)) (fun i => Real.exp (-c i)) A).symm
    _ = ∏ i ∈ A, (2 * Real.cosh (c i)) := by
      refine prod_congr rfl fun i _ => ?_
      rw [Real.cosh_eq]
      ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const]
      congr 1
      calc
        _ = ∏ i ∈ D, Real.cosh (c i) :=
          (prod_subset sub fun i _ hi => by simp [c, hi]).symm
        _ = ∏ _i ∈ D, Real.cosh t := prod_congr rfl fun i hi => by simp [c, hi]
        _ = _ := prod_const _

private theorem moment_le (sub : D ⊆ A) {K : ℝ} (hs : (D.card : ℝ) ≤ K) (t : ℝ) :
    ∑ B ∈ A.powerset, Real.exp (t * bias D B) ≤
      (2 : ℝ) ^ A.card * Real.exp (K * (t ^ 2 / 2)) := by
  rw [moment sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ Real.exp (t ^ 2 / 2) ^ D.card :=
      pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) _
    _ = Real.exp ((D.card : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (by positivity))

end BiasAux

open BiasAux in
/-- Two-sided finite deviation bound, counting all subsets of `A` rather than
    working with a probability measure. -/
theorem deviation {n : ℕ} (A D : Finset (Fin n)) (sub : D ⊆ A) {K R : ℝ}
    (hk : 0 < K) (hr : 0 < R) (hs : (D.card : ℝ) ≤ K) :
    ((A.powerset.filter fun B => R ≤ |bias D B|).card : ℝ) ≤
      2 * (2 : ℝ) ^ A.card * Real.exp (-(R ^ 2) / (2 * K)) := by
  let t := R / K
  have ht : 0 < t := div_pos hr hk
  let F := A.powerset.filter fun B => R ≤ |bias D B|
  let f := fun (u : ℝ) B => Real.exp (u * bias D B)
  have major (B) (hB : B ∈ F) : Real.exp (t * R) ≤ f t B + f (-t) B := by
    rcases le_abs.mp (mem_filter.mp hB).2 with h | h
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le)).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have h' := mul_le_mul_of_nonneg_left h ht.le
      rw [mul_neg, ← neg_mul] at h'
      exact (Real.exp_le_exp.mpr h').trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  have bound : (F.card : ℝ) * Real.exp (t * R) ≤
      2 * (2 : ℝ) ^ A.card * Real.exp (K * (t ^ 2 / 2)) := by
    calc
      _ = ∑ _B ∈ F, Real.exp (t * R) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ B ∈ F, (f t B + f (-t) B) := sum_le_sum major
      _ ≤ ∑ B ∈ A.powerset, (f t B + f (-t) B) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [sum_add_distrib, mul_assoc, two_mul]
        have hneg := moment_le sub hs (-t)
        rw [neg_sq] at hneg
        exact add_le_add (moment_le sub hs t) hneg
  have exponent : K * (t ^ 2 / 2) - t * R = -(R ^ 2) / (2 * K) := by
    dsimp only [t]
    field_simp
    ring
  refine ((le_div_iff₀ (Real.exp_pos _)).mpr bound).trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub, exponent]

end MarkedTails

/-! Find two distant subsets with identical core counts and small errors.
A Hamming ball is controlled by the very same deviation bound as a remainder. -/
namespace MarkedTails
open Finset Real
open scoped symmDiff
noncomputable section
variable {n : ℕ}

def TailsBound (n : ℕ) : Prop :=
  ∀ (A D : Finset (Fin n)), D ⊆ A → ∀ {K R : ℝ}, 0 < K → 0 < R → (D.card:ℝ) ≤ K →
    (((A.powerset.filter fun B => R ≤ |bias D B|).card:ℝ)) ≤
      2 * (2:ℝ)^A.card * Real.exp (-(R^2)/(2*K))

lemma bias_count (D B : Finset (Fin n)) :
    bias D B = 2 * ((D ∩ B).card:ℝ) - D.card := by
  have eq (i : Fin n) : (if i ∈ B then (1:ℝ) else -1) =
      2 * (if i ∈ B then 1 else 0) - 1 := by split <;> norm_num
  simp only [bias, eq, sum_sub_distrib, ← Finset.mul_sum, sum_boole, filter_mem_eq_inter,
    sum_const, nsmul_eq_mul, mul_one]

lemma radius_bound (hn : 2 ≤ n) :
    0 < width n ∧ 0 < rad n ∧ -(rad n ^ 2)/(2*width n) ≤ -10*ell n := by
  have hL := (logscale hn).1
  have e : 0 < ell n := by linarith
  have p : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have eq : ((n:ℝ)^((1:ℝ)/4))^2 = √(n:ℝ) := by
    rw [← Real.rpow_mul_natCast p.le, Real.sqrt_eq_rpow]; norm_num
  have h1 : 0 < width n := by unfold width; positivity
  have h2 : 0 < rad n := by unfold rad; positivity
  refine ⟨h1,h2,?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 2*width n)]
  unfold rad width
  rw [mul_pow, mul_pow, eq]
  have h := mul_nonneg (show 0 ≤ ell n - 1 by linarith)
    (show 0 ≤ √(n:ℝ) * ell n ^ 3 by positivity)
  linarith [show 0 ≤ √(n:ℝ) * ell n ^ 3 by positivity]

lemma many_good (tail : TailsBound n) (hn : 2 ≤ n) (A : Finset (Fin n))
    (D : Fin n → Fin n → Finset (Fin n)) (hs : ∀ i j, D i j ⊆ A)
    (hw : ∀ i j, ((D i j).card : ℝ) ≤ width n) :
    ∃ G ⊆ A.powerset, (2:ℝ)^A.card / 2 < (G.card:ℝ) ∧
      ∀ B ∈ G, ∀ i j, |bias (D i j) B| < rad n := by
  classical
  let bad := fun x : Fin n × Fin n => A.powerset.filter fun B => rad n ≤ |bias (D x.1 x.2) B|
  obtain ⟨hk,hr,hz⟩ := radius_bound hn
  have estimate (x : Fin n × Fin n) (_ : x ∈ univ) :
      ((bad x).card:ℝ) ≤ 2 * (2:ℝ)^A.card * exp (-10 * ell n) :=
    (tail _ _ (hs x.1 x.2) hk hr (hw x.1 x.2)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz) (by positivity))
  let E := univ.biUnion bad
  have hE : (E.card:ℝ) < (2:ℝ)^A.card / 2 := by
    have hh := union_bound univ bad estimate
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hh
    have h := mul_lt_mul_of_pos_right (tiny hn (d := 2) (by decide))
      (by positivity : (0:ℝ) < 2^A.card)
    change ((univ.biUnion bad).card:ℝ) < _
    linarith [show (0:ℝ) < 2^A.card by positivity]
  have sub : E ⊆ A.powerset := biUnion_subset.mpr fun _ _ => filter_subset _ _
  refine ⟨A.powerset \ E, sdiff_subset, ?_, fun B hb i j => ?_⟩
  · rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), card_powerset, Nat.cast_pow,
      Nat.cast_ofNat]
    linarith
  · apply lt_of_not_ge
    intro he
    exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨(i,j),mem_univ _,
      mem_filter.mpr ⟨(mem_sdiff.mp hb).1,he⟩⟩)

lemma ball (tail : TailsBound n) (A : Finset (Fin n)) (hp : 0 < (A.card:ℝ))
    (G : Finset (Finset (Fin n))) (hs : G ⊆ A.powerset)
    (close : ∀ B ∈ G, ∀ C ∈ G, 4 * (B ∆ C).card ≤ A.card) :
    (G.card:ℝ) ≤ 2 * (2:ℝ)^A.card * exp (-(A.card:ℝ)/8) := by
  by_cases e : G.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp e, card_empty, Nat.cast_zero]; positivity
  obtain ⟨C,hc⟩ := e
  have h := tail A A Subset.rfl hp (half_pos hp) le_rfl
  rw [show -(((A.card:ℝ)/2)^2)/(2*A.card) = -(A.card:ℝ)/8 by field_simp; ring] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun B => B ∆ C)
  · intro B hb
    have s : B ∆ C ⊆ A := symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp (hs hb)) (mem_powerset.mp (hs hc)))
    refine mem_filter.mpr ⟨mem_powerset.mpr s,?_⟩
    rw [bias_count,inter_eq_right.mpr s]
    have le : 4 * ((B ∆ C).card:ℝ) ≤ A.card := by exact_mod_cast (close _ hb _ hc)
    linarith [neg_le_abs (2 * ((B ∆ C).card:ℝ) - A.card)]
  · exact fun _ _ _ _ he => symmDiff_left_inj.mp he

lemma separated_sets (tail : TailsBound n) (A : Finset (Fin n))
    (B : Finset (Finset (Fin n))) (G : Finset (Finset (Fin n)))
    (ha : 400 ≤ (A.card:ℝ)) (hs : G ⊆ A.powerset) (hg : (2:ℝ)^A.card / 2 < (G.card:ℝ))
    (hb : (B.card:ℝ) * log ((A.card:ℝ)+1) ≤ (A.card:ℝ)/32) :
    ∃ U ∈ G, ∃ V ∈ G, A.card < 4 * (U ∆ V).card ∧
      ∀ C ∈ B, (C ∩ U).card = (C ∩ V).card := by
  classical
  let code := fun U : Finset (Fin n) => fun D : ↥B =>
    (⟨(D.val ∩ (U ∩ A)).card, Nat.lt_succ_of_le (card_le_card
      (inter_subset_right.trans inter_subset_right))⟩ : Fin (A.card+1))
  let group := fun c : ↥B → Fin (A.card+1) => G.filter fun U => code U = c
  by_contra! h
  have small (c : ↥B → Fin (A.card+1)) (_ : c ∈ univ) :
      ((group c).card:ℝ) ≤ 2 * (2:ℝ)^A.card * exp (-(A.card:ℝ)/8) := by
    apply ball tail A (by linarith) _ ((filter_subset _ _).trans hs)
    intro U hu V hv
    obtain ⟨hu',h1⟩ := mem_filter.mp hu
    obtain ⟨hv',h2⟩ := mem_filter.mp hv
    have e : code U = code V := h1.trans h2.symm
    by_contra! too
    obtain ⟨D,hd,ne⟩ := h U hu' V hv' too
    have hh := congrArg Fin.val (congrFun e ⟨D,hd⟩)
    simp only [code, inter_eq_left.mpr (mem_powerset.mp (hs hu')),
      inter_eq_left.mpr (mem_powerset.mp (hs hv')),ne] at hh
  have sub : G ⊆ univ.biUnion group := fun U hU => mem_biUnion.mpr
    ⟨code U,mem_univ _,mem_filter.mpr ⟨hU,rfl⟩⟩
  have H := (show (G.card:ℝ) ≤ _ from Nat.cast_le.mpr (card_le_card sub)).trans
    (union_bound _ _ small)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one] at H
  have he : ((A.card:ℝ)+1)^B.card * exp (-(A.card:ℝ)/8) < 1/4 := by
    rw [show ((A.card:ℝ)+1)^B.card = exp (B.card * log ((A.card:ℝ)+1)) by
      rw [exp_nat_mul,exp_log (by positivity)], ← exp_add,
      ← neg_neg ((B.card:ℝ) * _ + _), exp_neg, inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    apply lt_of_lt_of_le _ (add_one_le_exp _)
    linarith
  linarith [mul_lt_mul_of_pos_right he (by positivity : (0:ℝ) < 2^A.card)]

end
end MarkedTails

/-! Subtract the two subsets. On the symmetric difference this colors vertices
by signs, and the reference sums cancel exactly. -/
namespace MarkedTails
open Finset Real
open scoped symmDiff
noncomputable section
variable {n : ℕ}

def ink (U V : Finset (Fin n)) (i : Fin n) : ℤ :=
  (if i ∈ U then 1 else 0) - (if i ∈ V then 1 else 0)

lemma ink_on {U V : Finset (Fin n)} {i} (hi : i ∈ U ∆ V) : ink U V i = 1 ∨ ink U V i = -1 := by
  rcases mem_symmDiff.mp hi with h|h <;> simp [ink,h.1,h.2]

lemma ink_off {U V : Finset (Fin n)} {i} (hi : i ∉ U ∆ V) : ink U V i = 0 := by
  simp only [mem_symmDiff] at hi
  by_cases u : i ∈ U <;> by_cases v : i ∈ V <;> simp_all [ink]

lemma diff_count (W U V : Finset (Fin n)) :
    (∑ i ∈ W, (ink U V i : ℝ)) = ((W ∩ U).card:ℝ) - (W ∩ V).card := by
  simp only [ink, Int.cast_sub,apply_ite (Int.cast : ℤ → ℝ),Int.cast_one,Int.cast_zero,
    sum_sub_distrib,sum_boole,filter_mem_eq_inter]

lemma ink_est {W C U V : Finset (Fin n)} (hc : C ⊆ W) (eq : (C ∩ U).card = (C ∩ V).card)
    (hu : |bias (W \ C) U| < rad n) (hv : |bias (W \ C) V| < rad n) :
    |∑ i ∈ W, (ink U V i : ℝ)| ≤ rad n := by
  rw [← sum_sdiff hc, diff_count C, eq, sub_self, add_zero, diff_count]
  rw [bias_count, abs_lt] at hu hv
  rw [abs_le]; constructor <;> linarith

lemma round_step (tail : TailsBound n) (hn : 2 ≤ n) {R : Fin n → Fin n → Finset (Fin n)}
    (hf : Framed R) (A : Finset (Fin n)) (ha : 400 * ell n ^ 2 ≤ (A.card:ℝ)) :
    ∃ (P : Finset (Fin n)) (φ : Fin n → ℤ), P ⊆ A ∧ A.card < 4 * P.card ∧
      (∀ i ∈ P, φ i = 1 ∨ φ i = -1) ∧
      ∀ u v, |∑ i ∈ P ∩ R u v, (φ i : ℝ)| ≤ rad n := by
  obtain ⟨B,hb,h⟩ := nets hn hf A ha
  choose C hC hs hk using h
  let D := fun u v => (A ∩ R u v) \ C u v
  have sub (u v) : D u v ⊆ A := sdiff_subset.trans inter_subset_left
  obtain ⟨G,hg,hsize,good⟩ := many_good tail hn A D sub hk
  obtain ⟨U,hu,V,hv,hlarge,eq⟩ := separated_sets tail A B G
    (by nlinarith [(logscale hn).1]) hg hsize hb
  have huv : U ∆ V ⊆ A := symmDiff_subset_union.trans
    (union_subset (mem_powerset.mp (hg hu)) (mem_powerset.mp (hg hv)))
  refine ⟨U ∆ V, ink U V,huv,hlarge,fun _ hi => ink_on hi,fun u v => ?_⟩
  rw [sum_subset (inter_subset_inter huv (Subset.refl _)) (by
    intro i hi ni
    have hz : i ∉ U ∆ V := fun h => ni (mem_inter.mpr ⟨h,(mem_inter.mp hi).2⟩)
    rw [ink_off hz,Int.cast_zero])]
  exact ink_est (hs u v) (eq _ (hC u v)) (good _ hu u v) (good _ hv u v)

lemma iterations (tail : TailsBound n) (hn : 2 ≤ n) {R : Fin n → Fin n → Finset (Fin n)}
    (hf : Framed R) (k : ℕ) (A : Finset (Fin n)) (ha : (A.card:ℝ) < exp (k/4 : ℝ)) :
    ∃ χ : Fin n → ℤ, (∀ i, χ i = 1 ∨ χ i = -1) ∧
      ∀ u v, |∑ i ∈ A ∩ R u v, (χ i : ℝ)| ≤ (k:ℝ) * (4 * rad n) := by
  induction k generalizing A with
  | zero =>
    simp only [Nat.cast_zero,zero_div,exp_zero] at ha
    have e : A.card < 1 := by exact_mod_cast ha
    have hz : A = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun _ => 1,fun _ => Or.inl rfl,by simp [hz]⟩
  | succ k ih =>
    by_cases e : 400 * ell n ^ 2 ≤ (A.card:ℝ)
    case neg =>
      refine ⟨fun _ => 1,fun _ => Or.inl rfl,fun u v => ?_⟩
      have hcard : ((A ∩ R u v).card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
      have hp : (1:ℝ) ≤ (n:ℝ)^((1:ℝ)/4) := one_le_rpow
        (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have hk : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ k+1)
      have hr := (radius_bound hn).2.1
      have key := mul_le_mul_of_nonneg_right hk (show 0 ≤ 4 * rad n by positivity)
      have hb : 400 * ell n ^ 2 ≤ 4 * rad n := by
        unfold rad; linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (ell n))]
      simp only [Int.cast_one, sum_const, nsmul_eq_mul, mul_one]
      rw [abs_of_nonneg (show (0:ℝ) ≤ (A ∩ R u v).card by positivity)]
      linarith
    obtain ⟨P,φ,sub,hcard,legal,he⟩ := round_step tail hn hf A e
    have small : ((A \ P).card:ℝ) < exp (k/4 : ℝ) := by
      rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
      have h : (A.card:ℝ) < 4 * P.card := by exact_mod_cast hcard
      calc
        _ < (3/4:ℝ) * A.card := by linarith
        _ < (3/4:ℝ) * exp (((k+1:ℕ):ℝ)/4) := mul_lt_mul_of_pos_left ha (by norm_num)
        _ ≤ exp (-(1:ℝ)/4) * exp (((k+1:ℕ):ℝ)/4) :=
          mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-(1:ℝ)/4)]) (exp_pos _).le
        _ = _ := by rw [← exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring
    obtain ⟨ψ,hl,hb⟩ := ih _ small
    let χ := fun i => if i ∈ P then φ i else ψ i
    refine ⟨χ, fun i => ?_, fun u v => ?_⟩
    · unfold χ; split
      next h => exact legal i h
      next => exact hl i
    have eq : (∑ i ∈ A ∩ R u v, (χ i : ℝ)) =
        (∑ i ∈ P ∩ R u v, (φ i : ℝ)) + ∑ i ∈ (A \ P) ∩ R u v, (ψ i : ℝ) := by
      have eu : A ∩ R u v = (P ∩ R u v) ∪ ((A \ P) ∩ R u v) := by
        rw [← union_inter_distrib_right, union_comm, sdiff_union_of_subset sub]
      rw [eu, sum_union (disjoint_sdiff.mono inter_subset_left inter_subset_left)]
      congr 1
      · exact sum_congr rfl fun _ hi => by simp only [χ,ite_eq_left (mem_inter.mp hi).1]
      · exact sum_congr rfl fun _ hi => by simp only [χ,ite_eq_right (mem_sdiff.mp (mem_inter.mp hi).1).2]
    rw [eq,Nat.cast_add,Nat.cast_one]
    apply (abs_add_le _ _).trans
    linarith [he u v,hb u v,(radius_bound hn).2.1]

lemma whole_color (tail : TailsBound n) (hn : 2 ≤ n) {R : Fin n → Fin n → Finset (Fin n)}
    (hf : Framed R) :
    ∃ χ : Fin n → ℤ, (∀ i, χ i = 1 ∨ χ i = -1) ∧
      ∀ u v, |∑ i ∈ R u v, (χ i : ℝ)| ≤
        (2000 * 21^3) * (n:ℝ)^((1:ℝ)/4) * log n ^ 3 := by
  have hl := (logscale hn).1
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let k := ⌈4 * ell n⌉₊
  have long : ((univ : Finset (Fin n)).card:ℝ) < exp (k/4 : ℝ) := by
    rw [card_univ,Fintype.card_fin,← Real.log_lt_iff_lt_exp hp]
    have hk : 4 * (10 + log n) ≤ (k:ℝ) := Nat.le_ceil _
    linarith
  have short : (k:ℝ) ≤ 5 * ell n := by
    have hk : (k:ℝ) < 4 * ell n + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  obtain ⟨χ,hh,hb⟩ := iterations tail hn hf k univ long
  refine ⟨χ,hh,fun u v => ?_⟩
  have h := hb u v
  rw [univ_inter] at h
  apply h.trans
  have hpos : 0 ≤ ell n := by linarith
  calc
    _ ≤ (5 * ell n) * (4 * rad n) := mul_le_mul_of_nonneg_right short (by
      have := (radius_bound hn).2.1; positivity)
    _ = 2000 * (n:ℝ)^((1:ℝ)/4) * ell n ^ 3 := by unfold rad; ring
    _ ≤ 2000 * (n:ℝ)^((1:ℝ)/4) * (21*log n) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (logscale hn).2.1 3) (by positivity)
    _ = _ := by ring

end
end MarkedTails

open MarkedTails Boundless.Problems.Curated.DirectedShortestPathEdgeDiscrepancy in
theorem BR.solution : Boundless.Problems.Curated.DirectedShortestPathEdgeDiscrepancy.Goal := by
  refine ⟨2000 * 21^3, 3, by norm_num, ?_⟩
  intro n hn G hG S _
  obtain ⟨R,hf,hs⟩ := tail_system G hG S
  obtain ⟨χ,sign,bound⟩ := whole_color (fun A D h => deviation A D h) hn hf
  refine ⟨fun e => χ e.1, fun e _ => sign e.1, ?_⟩
  intro u v p hp
  rw [hs _ _ _ hp χ, Int.cast_sum]
  exact bound u v
