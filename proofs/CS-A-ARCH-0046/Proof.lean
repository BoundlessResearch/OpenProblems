import Boundless.Problems.Curated.CS_A_ARCH_0046
/- OP-AR1715. Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0046
open Finset
variable {n b : ℕ} {p : Finset (Pool n)}

theorem proper (f : Layout n b) :
    clean p f ↔ ∀ i j, adjacent p i j → f i ≠ f j := by
  unfold clean stalls
  constructor
  · intro h i j a e
    obtain ⟨ne,v,hv,u,hu,hi,hj⟩ := a
    have t := (Finset.sup_eq_bot_iff _ _).mp (h v hv u hu) i hi
    change (u.filter fun k => f k = f i).card - 1 = 0 at t
    exact ne (card_le_one.mp (Nat.sub_eq_zero_iff_le.mp t) i
      (mem_filter.mpr ⟨hi,rfl⟩) j (mem_filter.mpr ⟨hj,e.symm⟩))
  · intro h v hv u hu
    apply (Finset.sup_eq_bot_iff _ _).mpr
    intro i _
    apply Nat.sub_eq_zero_iff_le.mpr
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨a,c⟩ := mem_filter.mp hj
    obtain ⟨d,e⟩ := mem_filter.mp hk
    exact Classical.byContradiction fun ne => h j k ⟨ne,v,hv,u,hu,a,d⟩ (c.trans e.symm)

theorem threshold : (∃ f : Layout n b, clean p f) ↔ chromatic p ≤ b := by
  constructor
  · rintro ⟨f,h⟩
    exact Nat.sInf_le (show ∃ g : Layout n b, ∀ i j, adjacent p i j → g i ≠ g j from
      ⟨f,(proper f).mp h⟩)
  · intro h
    have he : {k : ℕ | ∃ f : Layout n k, ∀ i j, adjacent p i j → f i ≠ f j}.Nonempty :=
      ⟨n,id,fun _ _ a => a.1⟩
    obtain ⟨f,hf⟩ := Nat.sInf_mem he
    refine ⟨fun i => Fin.castLE h (f i),(proper _).mpr ?_⟩
    intro i j a e
    exact hf i j a (Fin.ext (congrArg (@Fin.val b) e))

theorem peakZero (f : Layout n b) (hp : p.Nonempty) (h : ∀ a ∈ p, a ≠ []) :
    p.sup' hp (rate f) ≤ 0 ↔ clean p f := by
  rw [sup'_le_iff]
  have eq (a : Pool n) (ha : a ∈ p) : rate f a ≤ 0 ↔ ∀ u ∈ a, stalls f u = 0 := by
    have pos : 0 < (a.length : ℚ) := by exact_mod_cast List.length_pos_iff.mpr (h a ha)
    rw [rate,div_le_iff₀ pos,zero_mul]
    rw [← Nat.cast_zero (R:=ℚ),Nat.cast_le,Nat.le_zero,List.sum_eq_zero_iff]
    simp
  exact forall_congr' fun a => forall_congr' fun ha => eq a ha

theorem canonical (f : Layout n b) :
    ∃ g ∈ partitions n b, ∀ i j, g i = g j ↔ f i = f j := by
  let S := fun i => univ.filter fun j => f j = f i
  have m (i) : i ∈ S i := mem_filter.mpr ⟨mem_univ _,rfl⟩
  let g := fun i => (S i).min' ⟨i,m i⟩
  have a (i) : f (g i) = f i := (mem_filter.mp (min'_mem (S i) ⟨i,m i⟩)).2
  have eq (i j) : g i = g j ↔ f i = f j := by
    constructor
    · intro h
      exact (a i).symm.trans ((congrArg f h).trans (a j))
    · intro h
      have e : S i = S j := by simp [S,h]
      unfold g
      simp only [e]
  refine ⟨g,mem_filter.mpr ⟨mem_univ _,?_,fun i => ⟨min'_le _ _ (m i),(eq _ _).mpr (a i)⟩⟩,eq⟩
  have inj : Set.InjOn f ↑(univ.image g) := by
    intro i hi j hj e
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    exact (eq _ _).mpr ((a x).symm.trans (e.trans (a y)))
  rw [← card_image_of_injOn inj]
  simpa using card_le_univ ((univ.image g).image f)

theorem realize {g : Layout n n} (h : g ∈ partitions n b) :
    ∃ f : Layout n b, ∀ i j, g i = g j ↔ f i = f j := by
  let S := univ.image g
  have c : Fintype.card ↥S ≤ b := by
    rw [Fintype.card_coe]
    exact (mem_filter.mp h).2.1
  let t := fun i => (⟨g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩ : ↥S)
  let e := Fintype.equivFin ↥S
  refine ⟨fun i => Fin.castLE c (e (t i)),fun i j => ?_⟩
  constructor
  · intro a
    have u : t i = t j := Subtype.ext a
    exact congrArg (fun k => Fin.castLE c (e k)) u
  · intro a
    exact congrArg Subtype.val (e.injective (show e (t i) = e (t j) from
      Fin.ext (congrArg (@Fin.val b) a)))

theorem invariant {g : Layout n n} {f : Layout n b}
    (eq : ∀ i j, g i = g j ↔ f i = f j) : rate g = rate f := by
  have st : stalls g = stalls f := by
    funext u
    simp only [stalls,eq]
  funext v
  rw [rate,rate,st]

theorem banksAnswer : Banks := by
  intro n b _ hb p hp h
  obtain ⟨_,hg,_⟩ := canonical (n:=n) (fun _ => (⟨0,hb⟩ : Fin b))
  have hn : (partitions n b).Nonempty := ⟨_,hg⟩
  let A := fun g : Layout n n => p.sup' hp (rate g)
  let L := (partitions n b).inf' hn A
  have lower (f : Layout n b) : L ≤ p.sup' hp (rate f) := by
    obtain ⟨g,m,e⟩ := canonical f
    rw [← invariant e]
    exact inf'_le A m
  obtain ⟨g,m,a⟩ := exists_mem_eq_inf' hn A
  obtain ⟨f,e⟩ := realize m
  have att : L = p.sup' hp (rate f) := by rw [← invariant e]; exact a
  refine ⟨threshold,hn,lower,⟨f,att⟩,?_⟩
  change 0 < L ↔ _
  rw [← not_le,← not_le (a := chromatic p),← threshold]
  apply not_congr
  constructor
  · intro t
    exact ⟨f,(peakZero f hp h).mp (att.ge.trans t)⟩
  · rintro ⟨k,hk⟩
    exact (lower k).trans ((peakZero k hp h).mpr hk)

end Boundless.Curated.CS_A_ARCH_0046
namespace Boundless.Curated.CS_A_ARCH_0046
open Finset
variable {n b m : ℕ} {s : Menu m}

theorem bellLower (d : Device n b m) (w : Work)
    (ha : (univ : Finset (Act n b s)).Nonempty) (π : Policy n b s)
    (t : ℕ) (h : History) (z : Option (Act n b s)) :
    bell d w s ha t h z ≤ cost d w π t h z := by
  induction t generalizing h z with
  | zero => simp [bell,cost]
  | succ t ih =>
    rw [bell,cost]
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ ((w.valid h).1 x hx)
    exact (inf'_le _ (mem_univ (π (x::h) z))).trans
      (add_le_add le_rfl (ih (x::h) (some (π (x::h) z))))

theorem attain (d : Device n b m) (w : Work)
    (ha : (univ : Finset (Act n b s)).Nonempty) (T : ℕ) :
    ∃ π : Policy n b s, cost d w π T [] none = bell d w s ha T [] none := by
  classical
  let Q := fun (x : Shape) (u : History) (z : Option (Act n b s)) (a : Act n b s) =>
    (cycles d x z a : ℝ) + bell d w s ha (T-u.length) u (some a)
  have pick (x : Shape) (u : History) (z : Option (Act n b s)) :
      ∃ a, univ.inf' ha (Q x u z) = Q x u z a := by
    obtain ⟨a,_,e⟩ := exists_mem_eq_inf' ha (Q x u z)
    exact ⟨a,e⟩
  let π : Policy n b s := fun u z => (pick (u.headD (0,0,0)) u z).choose
  have aux (t : ℕ) (h : History) (z : Option (Act n b s)) (ht : t+h.length = T) :
      cost d w π t h z = bell d w s ha t h z := by
    induction t generalizing h z with
    | zero => simp [cost,bell]
    | succ t ih =>
      rw [cost,bell]
      apply sum_congr rfl
      intro x _
      congr 1
      have eq : univ.inf' ha (Q x (x::h) z) = Q x (x::h) z (π (x::h) z) := (pick x (x::h) z).choose_spec
      unfold Q at eq
      rw [show T-(x::h).length = t by simp; omega] at eq
      dsimp only
      rw [ih (x::h) _ (by simp; omega)]
      exact eq.symm
  exact ⟨π,aux T [] none (by simp)⟩
theorem onlineAnswer : Online := by
  classical
  intro n b m hb hm d w T
  have ha (u : Menu m) : (univ : Finset (Act n b u)).Nonempty := by
    obtain ⟨i,hi⟩ := u.property
    exact ⟨(⟨i,hi⟩,fun _ => ⟨0,hb⟩),mem_univ _⟩
  have hu : (univ : Finset (Menu m)).Nonempty :=
    ⟨⟨{⟨0,hm⟩},singleton_nonempty _⟩,mem_univ _⟩
  let F := fun u : Menu m => period d u * bell d w u (ha u) T [] none
  obtain ⟨s,_,e⟩ := exists_mem_eq_inf' hu F
  have best (u : Menu m) : F s ≤ F u := e.ge.trans (inf'_le F (mem_univ u))
  obtain ⟨π,r⟩ := attain d w (ha s) T
  refine ⟨ha,s,π,r,best,?_⟩
  intro u ρ
  rw [r]
  apply (best u).trans
  apply mul_le_mul_of_nonneg_left (bellLower d w (ha u) ρ T [] none)
  have c : (1:ℝ) ≤ u.val.card := by exact_mod_cast card_pos.mpr u.property
  exact mul_nonneg d.clock.1.le (add_nonneg zero_le_one (mul_nonneg d.clock.2
    (div_nonneg (Real.log_nonneg c) (Real.log_nonneg (by norm_num)))))

end Boundless.Curated.CS_A_ARCH_0046

open Boundless.Curated.CS_A_ARCH_0046 in
theorem BR.solution : Boundless.Curated.CS_A_ARCH_0046.OpenProblem := by
  exact ⟨banksAnswer, onlineAnswer⟩
