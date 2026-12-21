import Boundless.Problems.ReserveLean.W47CrossThreeWitnessMms

-- Yamagata and Sumita, arXiv:2608.16109v2, Section 7.
-- Compare Qin, arXiv:2608.30267v2, Section 3 for EFX and PMMS.
-- The piecewise linear prices below charge only three certified goods.
open Finset
namespace ThreePrices
variable {m n : ℕ} {s : ℝ} {v : Fin m → ℝ}

noncomputable def price (s x : ℝ) : ℝ :=
  if s < x then 36*s else min (18*s) (30*x - min (3*s) (max 0 (10*x - 2*s)))

lemma basic {x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    0 ≤ price s x ∧ price s x ≤ 36*s := by
  unfold price
  split
  · constructor <;> linarith
  constructor
  · apply le_min (by linarith)
    have h : min (3*s) (max 0 (10*x-2*s)) ≤ 30*x :=
      (min_le_right _ _).trans (max_le (by linarith) (by linarith))
    linarith
  exact (min_le_left _ _).trans (by linarith)

lemma bounds {x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hl : x ≤ s) (ht : 10*x ≤ 7*s) :
    24*x ≤ price s x ∧ 20*x ≤ price s x ∧ 30*x-3*s ≤ price s x ∧
    (s ≤ 5*x → 20*x+2*s ≤ price s x) ∧ (5*x < s → 30*x ≤ price s x) := by
  unfold price
  rw [ite_eq_right hl.not_gt]
  have hh := min_le_left (3*s) (max 0 (10*x-2*s))
  have hu := min_le_right (3*s) (max 0 (10*x-2*s))
  rcases le_total 0 (10*x-2*s) with h|h
  · rw [max_eq_right h] at *
    refine ⟨le_min ?_ ?_,le_min ?_ ?_,le_min ?_ ?_,fun _ => le_min ?_ ?_,fun _ => le_min ?_ ?_⟩ <;> linarith
  · rw [max_eq_left h] at *
    refine ⟨le_min ?_ ?_,le_min ?_ ?_,le_min ?_ ?_,fun _ => le_min ?_ ?_,fun _ => le_min ?_ ?_⟩ <;> linarith

lemma supplement (hs : 0 < s) (hv : ∀ x, 0 ≤ v x)
    (S : Finset (Fin m)) (h : ∀ x ∈ S, 10*v x ≤ 7*s)
    (ht : 7*s ≤ 10*∑ x ∈ S, v x) : 18*s ≤ ∑ x ∈ S, price s (v x) := by
  have hb (x) (hx : x ∈ S) := bounds hs (hv x) (by linarith [h x hx]) (h x hx)
  let U := S.filter fun x => s ≤ 5*v x
  have sub : U ⊆ S := filter_subset _ _
  by_cases hc : 2 ≤ U.card
  · let f := fun x => price s (v x) - 20*v x
    have ha : ∑ _x ∈ U, 2*s ≤ ∑ x ∈ S, f x := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (fun x hx _ => sub_nonneg.mpr (hb x hx).2.1))
      exact sum_le_sum fun x hx => by
        linarith [(hb x (sub hx)).2.2.2.1 (mem_filter.mp hx).2]
    unfold f at ha
    rw [sum_const,nsmul_eq_mul,sum_sub_distrib,← mul_sum] at ha
    have hh : (2:ℝ) ≤ U.card := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonneg_right hh hs.le]
  · let f := fun x => 30*v x - price s (v x)
    have ha : ∑ x ∈ S, f x ≤ ∑ _x ∈ U, 3*s := by
      rw [← sum_sdiff sub]
      have hz : ∑ x ∈ S \ U, f x ≤ 0 := by
        apply sum_nonpos
        intro x hx
        obtain ⟨hx',hu⟩ := mem_sdiff.mp hx
        have hx'' : 5*v x < s := lt_of_not_ge fun hh => hu (mem_filter.mpr ⟨hx',hh⟩)
        exact sub_nonpos.mpr ((hb x hx').2.2.2.2 hx'')
      exact (add_le_of_nonpos_left hz).trans (sum_le_sum fun x hx => by
        unfold f
        linarith [(hb x (sub hx)).2.2.1])
    unfold f at ha
    rw [sum_const,nsmul_eq_mul,sum_sub_distrib,← mul_sum] at ha
    have hh : (U.card:ℝ) ≤ 1 := by exact_mod_cast (show U.card ≤ 1 by omega)
    linarith [mul_le_mul_of_nonneg_right hh hs.le]

lemma rich (hs : 0 < s) (hv : ∀ x, 0 ≤ v x) (S : Finset (Fin m))
    (ht : 17*s ≤ 10*∑ x ∈ S, v x) : 36*s ≤ ∑ x ∈ S, price s (v x) := by
  have hn (x) := (basic hs (hv x)).1
  by_cases he : ∃ x ∈ S, s < v x
  · obtain ⟨x,hx,hl⟩ := he
    exact le_trans (le_of_eq (by simp [price,hl] : 36*s = price s (v x)))
      (single_le_sum (f := fun j => price s (v j)) (fun j _ => hn j) hx)
  push Not at he
  have big (x) (hx : x ∈ S) (hy : 7*s < 10*v x) : 18*s ≤ price s (v x) := by
    unfold price
    rw [ite_eq_right (he x hx).not_gt]
    exact le_min le_rfl (by linarith [min_le_left (3*s) (max 0 (10*v x-2*s))])
  by_cases ex : ∃ x ∈ S, 7*s < 10*v x
  · obtain ⟨x,hx,hy⟩ := ex
    rw [← add_sum_erase _ _ hx] at ht ⊢
    have hh : 18*s ≤ ∑ j ∈ S.erase x, price s (v j) := by
      by_cases ex' : ∃ y ∈ S.erase x, 7*s < 10*v y
      · obtain ⟨y,hy',hz⟩ := ex'
        exact (big y (mem_of_mem_erase hy') hz).trans
          (single_le_sum (f := fun j => price s (v j)) (fun j _ => hn j) hy')
      push Not at ex'
      exact supplement hs hv _ ex' (by linarith [he x hx])
    linarith [big x hx hy]
  push Not at ex
  have hh := sum_le_sum (s := S) (fun x hx => (bounds hs (hv x) (he x hx) (ex x hx)).1)
  rw [← mul_sum] at hh
  linarith

lemma regulated (hs : 0 < s) (hv : ∀ x, 0 ≤ v x)
    (S W : Finset (Fin m)) (sub : W ⊆ S) (hc : W.card = min 3 S.card)
    (hw : ∀ g ∈ W, ∑ x ∈ S.erase g, v x ≤ s) :
    ∑ x ∈ S, price s (v x) ≤ 36*s := by
  by_cases hsmall : S.card ≤ 1
  · have h := sum_le_sum (s := S) (fun x _ => (basic hs (hv x)).2)
    rw [sum_const,nsmul_eq_mul] at h
    have hh : (S.card:ℝ) ≤ 1 := by exact_mod_cast hsmall
    linarith [mul_le_mul_of_nonneg_right hh hs.le]
  have hl (x) (hx : x ∈ S) : v x ≤ s := by
    obtain ⟨y,hy,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset (Fin m)).card < W.card by rw [card_singleton];omega)
    have hxy : x ≠ y := fun e => hne (mem_singleton.mpr e.symm)
    exact (single_le_sum (f := v) (fun j _ => hv j) (mem_erase.mpr ⟨hxy,hx⟩)).trans (hw y hy)
  by_cases htwo : S.card ≤ 2
  · have h : ∑ x ∈ S, price s (v x) ≤ ∑ _x ∈ S, 18*s := by
      apply sum_le_sum
      intro x hx
      rw [price,ite_eq_right (hl x hx).not_gt]
      exact min_le_left _ _
    rw [sum_const,nsmul_eq_mul] at h
    have hh : (S.card:ℝ) ≤ 2 := by exact_mod_cast htwo
    linarith [mul_le_mul_of_nonneg_right hh hs.le]
  have h3 : W.card = 3 := by omega
  let T := ∑ x ∈ S, v x
  have hh (g) (hg : g ∈ W) : T - s ≤ v g := by
    have he := add_sum_erase S v (sub hg)
    unfold T
    linarith [hw g hg]
  have hu : 2*T ≤ 3*s := by
    have h := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => hv j))
    rw [sum_const,h3,nsmul_eq_mul] at h
    change _ ≤ T at h
    norm_num at h
    linarith
  let D := fun x => 30*v x - price s (v x)
  have hn (x) (hx : x ∈ S) : 0 ≤ D x := by
    unfold D
    rw [price,ite_eq_right (hl x hx).not_gt]
    have hb : 0 ≤ min (3*s) (max 0 (10*v x-2*s)) :=
      le_min (by linarith) (le_max_left _ _)
    exact sub_nonneg.mpr ((min_le_right _ _).trans (sub_le_self _ hb))
  have hd (x) (hx : x ∈ W) : 10*T-12*s ≤ D x := by
    unfold D
    rw [price,ite_eq_right (hl x (sub hx)).not_gt]
    have hb : 10*T-12*s ≤ min (3*s) (max 0 (10*v x-2*s)) :=
      le_min (by linarith) (le_trans (by linarith [hh x hx]) (le_max_right _ _))
    exact le_sub_comm.mpr ((min_le_right _ _).trans (sub_le_sub_left hb _))
  have ha := (sum_le_sum hd).trans (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hn j hj))
  unfold D at ha
  rw [sum_const,h3,nsmul_eq_mul,sum_sub_distrib,← mul_sum] at ha
  norm_num at ha
  unfold T at ha
  linarith

open BoundlessResearch.Round47.WitnessMMS

lemma partition (p : Fin m → Fin n) (f : Fin m → ℝ) :
    ∑ j, ∑ x ∈ bundle p j, f x = ∑ x, f x :=
  sum_fiberwise_of_maps_to (fun x _ => mem_univ (p x)) f

theorem guarantee (hn : 0 < n) (V : Fin n → Fin m → ℝ) (hV : ∀ i x, 0 ≤ V i x)
    (a : Fin m → Fin n) (w : Fin n → Finset (Fin m)) (h : ThreeWitness V a w) :
    MMSGuarantee V a (10/17) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  intro i b
  by_contra! he
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun l => utility V i (bundle b l)) univ_nonempty
  let s := 10/17 * utility V i (bundle b j)
  have hl : utility V i (bundle a i) < s := he j
  have hs : 0 < s := lt_of_le_of_lt (sum_nonneg (fun x _ => hV i x)) hl
  let f := fun x => price s (V i x)
  have upper (l) : ∑ x ∈ bundle a l, f x ≤ 36*s :=
    regulated hs (hV i) _ (w l) (h.1 l).1 (h.1 l).2
      (fun g hg => (h.2 i l g hg).trans hl.le)
  have strict : ∑ x ∈ bundle a i, f x < 36*s := by
    have price_le (x) (hx : x ∈ bundle a i) : f x ≤ 30*V i x := by
      have hv : V i x ≤ s := (single_le_sum (f := V i) (fun y _ => hV i y) hx).trans hl.le
      unfold f
      rw [price,ite_eq_right hv.not_gt]
      exact (min_le_right _ _).trans (sub_le_self _ (le_min (by linarith) (le_max_left _ _)))
    have ht := sum_le_sum price_le
    rw [← mul_sum] at ht
    unfold utility at hl
    linarith
  have lower (l) : 36*s ≤ ∑ x ∈ bundle b l, f x := by
    apply rich hs (hV i)
    have ht := hj l (mem_univ l)
    unfold s utility
    unfold utility at ht
    linarith
  have h1 := sum_lt_sum (s := univ) (fun l _ => upper l) ⟨i,mem_univ _,strict⟩
  have h2 := sum_le_sum (s := univ) (fun l _ => lower l)
  rw [partition] at h1 h2
  exact h1.not_ge h2
end ThreePrices

theorem BR.solution : BoundlessResearch.Round47.WitnessMMS.ImproveThreeWitnessMMS := by
  refine ⟨2/119,by norm_num,?_⟩
  intro m n hn V hv a w h
  rw [show (4:ℝ)/7+2/119=10/17 by norm_num]
  exact ThreePrices.guarantee hn V hv a w h
