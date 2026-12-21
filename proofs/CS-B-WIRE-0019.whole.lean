import Boundless.Problems.Curated.ChannelHoppingRendezvousRatio
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Classical Finset Filter Boundless.Problems.Curated.ChannelHoppingRendezvousRatio
open scoped Topology
noncomputable section
namespace Hops

theorem bern (a b m : ℕ) : a^m * (a + m*b) ≤ a * (a+b)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ ≤ a^m * (a + m*b) * (a+b) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le (a^m*m*b*b)]
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih

theorem enough (N K m t : ℕ) (h : K < N) (hm : N ≤ m*K) (ht : N^2 < 2^t) :
    N^2 * (N-K)^(m*t) < N^(m*t) := by
  let a := N-K
  have ha : 0 < a := Nat.sub_pos_of_lt h
  have h₁ : 2*a^m ≤ N^m := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = a^m * (a+a) := by ring
      _ ≤ a^m * (a+m*K) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a * N^m := by
        have hh := bern a K m
        rwa [show a+K=N by omega] at hh
  rw [pow_mul,pow_mul]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht (pow_pos (pow_pos ha _) _))
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left h₁ _)

theorem cover {X I : Type} [Fintype X] [Fintype I] (S : I → Finset X) (K M : ℕ)
    (h : ∀ x, K ≤ (S x).card)
    (hM : Fintype.card I * (Fintype.card X-K)^M < Fintype.card X ^ M) :
    ∃ c : Fin M → X, ∀ x, ∃ j, c j ∈ S x := by
  let bad (x : I) : Finset (Fin M → X) :=
    univ.image (fun v : Fin M → ↥((S x)ᶜ : Finset X) => fun j => (v j).val)
  have hc (x : I) : (bad x).card ≤ (Fintype.card X-K)^M := by
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_fun,Fintype.card_coe,card_compl,Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (h x) _) _
  have ht : #(univ.biUnion bad) < #(univ : Finset (Fin M → X)) := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun i _ => hc i)) ?_
    simpa [Fintype.card_fun] using hM
  obtain ⟨c,_,hn⟩ := exists_mem_notMem_of_card_lt_card ht
  refine ⟨c,fun x => ?_⟩
  by_contra! hx
  apply hn
  refine mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ?_⟩
  exact ⟨fun j => ⟨c j,mem_compl.mpr (hx j)⟩, mem_univ _,rfl⟩

theorem palette {X I : Type} [Fintype X] [Fintype I] (P : I → X ≃ X)
    (B : Finset X) (M : ℕ) (room : 2 * B.card + M ≤ Fintype.card X)
    (hM : Fintype.card I * (Fintype.card X-M)^M < Fintype.card X ^ M) :
    ∃ A : Finset X, A.card ≤ B.card + 2*M ∧ (∀ x ∈ A, x ∉ B) ∧
      ∀ i, ∃ x ∈ A, P i x ∈ A := by
  obtain ⟨D,hD,d⟩ := exists_subset_card_eq (s := Bᶜ) (n := B.card+M)
    (by rw [card_compl]; omega)
  let S (i : I) := D.image (P i) \ B
  have low (i : I) : M ≤ (S i).card := by
    apply le_trans _ (le_card_sdiff B (D.image (P i)))
    rw [card_image_of_injective _ (P i).injective,d]
    omega
  obtain ⟨u,hu⟩ := cover S M M low hM
  refine ⟨D ∪ (univ.image u \ B), ?_, ?_, ?_⟩
  · have z : #(univ.image u \ B) ≤ M :=
      (card_le_card sdiff_subset).trans (card_image_le.trans (by simp))
    exact (card_union_le _ _).trans (by omega)
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_compl.mp (hD h)
    · exact (mem_sdiff.mp h).2
  · intro i
    obtain ⟨j,hj⟩ := hu i
    obtain ⟨hv,hb⟩ := mem_sdiff.mp hj
    obtain ⟨x,hx,he⟩ := mem_image.mp hv
    refine ⟨x,mem_union_left _ hx,mem_union_right _ ?_⟩
    rw [he]
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ j),hb⟩

variable {F : Type} [Field F] [Fintype F]
def twist (i : F × Fˣ) : F ≃ F :=
  ((Equiv.subLeft i.1).trans (Equiv.mulRight₀ (i.2 : F) i.2.ne_zero)).trans
    (Equiv.subLeft i.1)

theorem grid {N M : ℕ} (hN : 0 < N) (room : N+6*M+1 ≤ Fintype.card F)
    (hM : (Fintype.card F)^2 * (Fintype.card F-M)^M < Fintype.card F ^ M) :
    ∃ c : F → F → Fin N, ∀ (d : F) (r : Fˣ) (i : Fin N),
      ∃ (x : F) (y : Fˣ), c x y = i ∧ c (x+d) ((y:F)*r) = i := by
  have hh {I : Type} [Fintype I] (h : Fintype.card I ≤ (Fintype.card F)^2) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right ((Fintype.card F-M)^M) h) hM
  obtain ⟨A,a,_,ha⟩ := palette (fun d : F => Equiv.addRight d) ∅ M
    (by simp; omega) (hh (by nlinarith [show 1 ≤ Fintype.card F by omega]))
  rw [card_empty,zero_add] at a
  obtain ⟨B,b,dis,hb⟩ := palette (twist (F := F)) A M (by omega)
    (hh (by rw [Fintype.card_prod,Fintype.card_units,sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  let D := (insert 0 (A ∪ B))ᶜ
  have hd : N ≤ D.card := by
    dsimp [D]
    rw [card_compl]
    have := card_insert_le (0:F) (A ∪ B)
    have := card_union_le A B
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N) (β := ↥D)
    (by simpa using hd)
  let f (i : Fin N) := (e i).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let g := Function.invFun f
  have gf : Function.LeftInverse g f := Function.leftInverse_invFun hf
  refine ⟨fun x y => if x-y ∈ A then g y else if x-y ∈ B then g x else g (x-y), ?_⟩
  intro d r i
  have good : f i ≠ 0 ∧ f i ∉ A ∧ f i ∉ B := by
    simpa [D,f] using (e i).property
  by_cases h : (r : F) = 1
  · obtain ⟨z,hz,hz'⟩ := ha d
    change z + d ∈ A at hz'
    refine ⟨z + f i, Units.mk0 (f i) good.1, ?_⟩
    simp only [Units.val_mk0,h,mul_one,add_sub_cancel_right,
      show z + f i + d - f i = z+d by ring, ite_eq_left hz, ite_eq_left hz',gf i,and_self]
  by_cases k : d = 0
  · obtain ⟨z,hz,hz'⟩ := hb (f i,r)
    change f i - (f i - z)*(r:F) ∈ B at hz'
    have hn : f i - z ≠ 0 := sub_ne_zero.mpr fun he => good.2.2 (he ▸ hz)
    refine ⟨f i, Units.mk0 _ hn, ?_⟩
    simp only [Units.val_mk0,k,add_zero,sub_sub_cancel, ite_eq_right (dis _ hz),
      ite_eq_right (dis _ hz'),ite_eq_left hz,ite_eq_left hz',gf i,and_self]
  let y := d / ((r:F)-1)
  have hy : y ≠ 0 := div_ne_zero k (sub_ne_zero.mpr h)
  have eq : f i + y + d - y * (r:F) = f i := by
    have t : y * ((r:F)-1) = d := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    linear_combination -t
  refine ⟨f i + y,Units.mk0 y hy,?_⟩
  simp only [Units.val_mk0,add_sub_cancel_right,eq,ite_eq_right good.2.1,ite_eq_right good.2.2,gf i,and_self]

theorem near (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    ∀ᶠ N : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ a*N < p ∧ (p:ℝ) ≤ b*N := by
  have h (c : ℝ) (hc : 0 < c) :
      Tendsto (fun N : ℕ => Chebyshev.theta (c * N) / N) atTop (𝓝 c) := by
    have cv := (Chebyshev.tendsto_theta_div_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_mul_atTop hc)).mul_const c
    rw [one_mul] at cv
    apply cv.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change Chebyshev.theta (c*n) / (c*n) * c = _
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
  filter_upwards [(h a ha).eventually_lt (h b (ha.trans hb)) hb] with N hn
  by_contra! hno
  have eq : ((Ioc 0 ⌊a*N⌋₊).filter Nat.Prime) = ((Ioc 0 ⌊b*N⌋₊).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Ioc]
    exact ⟨fun h₁ => ⟨⟨h₁.1.1,le_trans h₁.1.2
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _)))⟩,h₁.2⟩,
      fun h₁ => ⟨⟨h₁.1.1,Nat.le_floor (le_of_not_gt fun e =>
        (hno p h₁.2 e).not_ge ((Nat.le_floor_iff (mul_nonneg (ha.trans hb).le (Nat.cast_nonneg N))).mp h₁.1.2))⟩,h₁.2⟩⟩
  unfold Chebyshev.theta at hn
  rw [eq] at hn
  exact lt_irrefl _ hn

theorem exp_large (m : ℕ) :
    ∀ᶠ t : ℕ in atTop, (m*m*t)^2 < 2^t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)).const_mul
    (((m:ℝ)*m)^2)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with t ht
  change ((m:ℝ)*m)^2 * ((t:ℝ)^2 / 2^t) < 1 at ht
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow] at ht
  exact_mod_cast ht

theorem cycle {p N : ℕ} (hp : p.Prime)
    (h : ∃ c : ZMod p → ZMod p → Fin N, ∀ (d : ZMod p) (r : (ZMod p)ˣ) (i : Fin N),
      ∃ (x : ZMod p) (y : (ZMod p)ˣ), c x y = i ∧ c (x+d) ((y:ZMod p)*r) = i) :
    ∃ c, MaxDiversity N (p*(p-1)) c := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨e⟩ : Nonempty (Multiplicative (ZMod (p-1)) ≃* (ZMod p)ˣ) := by
    rw [← hc]
    exact ⟨zmodCyclicMulEquiv inferInstance⟩
  let E := ZMod.chineseRemainder ((Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right p))
  obtain ⟨c,hc⟩ := h
  refine ⟨fun t => c (E t).1 (e (Multiplicative.ofAdd (E t).2)), ?_⟩
  intro τ i
  obtain ⟨x,y,hx,hy⟩ := hc (E τ).1 (e (Multiplicative.ofAdd (E τ).2)) i
  refine ⟨E.symm (x,(e.symm y).toAdd), ?_⟩
  simp only [map_add, RingEquiv.apply_symm_apply,Prod.fst_add,Prod.snd_add,
    ofAdd_add, map_mul, show Multiplicative.ofAdd (Multiplicative.toAdd (e.symm y)) = e.symm y from rfl, MulEquiv.apply_symm_apply,
    Units.val_mul]
  exact ⟨hx,hy⟩

end Hops

open Hops

theorem BR.solution : Boundless.Problems.Curated.ChannelHoppingRendezvousRatio.Goal := by
  intro ε hε
  let δ := min (ε/8) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd₁ : δ ≤ ε/8 := min_le_left _ _
  have hd₂ : δ ≤ 1/2 := min_le_right _ _
  obtain ⟨m,hm⟩ := exists_nat_gt (13/δ)
  have hm' := (div_lt_iff₀ hd).mp hm
  have mp : 0 < m := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hm'
    norm_num at hm'
  have mm : 0 < m*m := Nat.mul_pos mp mp
  obtain ⟨u,hu⟩ := eventually_atTop.1 (exp_large m)
  obtain ⟨v,hv⟩ := eventually_atTop.1 (near (1+δ) (1+2*δ) (by linarith) (by linarith))
  refine ⟨v+u*(m*m)+6*(m*m)+m, ?_⟩
  intro N hN
  have n : 0 < N := by omega
  obtain ⟨p,hp,lo,hi⟩ := hv N (by omega)
  let t := 2*N/(m*m)+1
  have hl : 2*N < m*m*t := Nat.lt_mul_div_succ _ mm
  have hut : u ≤ t := by
    have : u ≤ 2*N/(m*m) := (Nat.le_div_iff_mul_le mm).mpr (by omega)
    exact this.trans (Nat.le_succ _)
  have up : m*m*t ≤ 2*N + m*m := by
    dsimp [t]
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hpn : p ≤ 2*N := by
    have e : (p:ℝ) ≤ 2*N := hi.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact_mod_cast e
  have room : N + 6*(m*t) + 1 ≤ p := by
    have z : m * (6*(m*t)+1) ≤ 13*N := by
      nlinarith only [up,show 6*(m*m)+m ≤ N by omega]
    have zr : (m:ℝ) * (6*(m*(t:ℝ))+1) ≤ 13*N := by exact_mod_cast z
    have small : 6*((m:ℝ)*t)+1 ≤ δ*N := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
      rw [← mul_assoc (m:ℝ) δ]
      exact zr.trans (mul_le_mul_of_nonneg_right hm'.le (Nat.cast_nonneg _))
    have rr : (N:ℝ)+6*(m*(t:ℝ))+1 ≤ p := by linarith
    exact_mod_cast rr
  have hf := enough p (m*t) m t (by omega)
    (by rw [← mul_assoc]; omega) (lt_of_le_of_lt (Nat.pow_le_pow_left (hpn.trans hl.le) 2) (hu t hut))
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p*(p-1),Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt),?_,
    cycle hp (grid (F := ZMod p) (M := m*t) n (by rwa [ZMod.card]) (by rwa [ZMod.card]))⟩
  have bound : (1+2*δ)^2 ≤ 1+ε := by nlinarith
  calc
    _ ≤ ((p:ℝ))^2 := by exact_mod_cast (show p*(p-1) ≤ p^2 by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ ≤ ((1+2*δ)*N)^2 := pow_le_pow_left₀ (by positivity) hi _
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right bound (sq_nonneg _)
