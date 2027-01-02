import Boundless.Problems.Curated.CS_A_SYS_0046
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0046
namespace Switch

-- One full-prefix copy costs m positive ticks. Each observed step reveals
-- the additional remote ticks that could be avoided with a local copy.
theorem interval (m paid : ℕ) (xs : List ℕ) (hp : paid < m) :
    if paid + xs.sum < m then online m paid xs = paid + xs.sum
    else m ≤ online m paid xs ∧ online m paid xs ≤ 2*m-1 := by
  induction xs generalizing paid with
  | nil => simp [online,hp]
  | cons x xs ih =>
    rw [List.sum_cons, ← Nat.add_assoc, online]
    by_cases h : paid+x < m
    · rw [ite_eq_left h]
      exact ih _ h
    · rw [ite_eq_right h, ite_eq_right (show ¬ paid+x+xs.sum < m by omega)]
      omega

theorem competitive (m : ℕ) (xs : List ℕ) (hm : 0 < m) :
    m * online m 0 xs ≤ (2*m-1) * min m xs.sum := by
  have h := interval m 0 xs hm
  rw [Nat.zero_add] at h
  split at h
  · rename_i small
    rw [h,min_eq_right small.le]
    exact Nat.mul_le_mul_right _ (by omega)
  · rename_i big
    rw [min_eq_left (le_of_not_gt big),Nat.mul_comm m]
    exact Nat.mul_le_mul_right _ h.2

-- On identical unit requests, the first purchase after j rentals exposes
-- a stopping time j+1. If no purchase occurs, stop after 2*m-1 rentals.
theorem obstruction (m j : ℕ) (hm : 0 < m) :
    (2*m-1) * min m (j+1) ≤ m * (j+m) := by
  by_cases h : m ≤ j+1
  · rw [min_eq_left h,Nat.mul_comm m]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [min_eq_right (by omega : j+1 ≤ m)]
    have aux := Nat.mul_le_mul_left (m-1) (show j+1 ≤ m by omega)
    have a : 1+(m-1)=m := by omega
    have b : 2*m-1 = m+(m-1) := by omega
    rw [b, Nat.add_mul]
    calc
      _ ≤ m*(j+1)+(m-1)*m := Nat.add_le_add_left aux _
      _ = m*(j+m) := by rw [Nat.mul_comm (m-1), ← Nat.mul_add, Nat.add_assoc,a]

theorem neverBuy (m : ℕ) (hm : 0 < m) :
    (2*m-1) * min m (2*m-1) = m*(2*m-1) := by
  rw [min_eq_left (by omega : m ≤ 2*m-1),Nat.mul_comm]

end Switch
namespace Tail

theorem append (w d : ℕ) (xs ys : List ℕ) :
    summary w d (xs ++ ys) = min w (summary w d xs + summary w d ys) := by
  simp only [summary, misses, List.filter_append, List.length_append]
  omega

theorem prune (w : ℕ) (xs ys zs : List ℕ)
    (dom : ∀ d, summary w d xs ≤ summary w d ys) :
    ∀ d, summary w d (xs ++ zs) ≤ summary w d (ys ++ zs) := by
  intro d
  rw [append,append]
  have := dom d
  omega

theorem deadline (k d : ℕ) (xs : List ℕ) (hk : k ≤ xs.length) :
    summary (xs.length-k+1) d xs < xs.length-k+1 ↔
    k ≤ (xs.filter (fun t => decide (t ≤ d))).length := by
  have part : misses d xs + (xs.filter (fun t => decide (t ≤ d))).length = xs.length := by
    clear hk
    unfold misses
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases h : d < x
      · simp [h,not_le.mpr h]
        omega
      · simp [h,le_of_not_gt h]
        omega
  unfold summary
  omega

theorem keep (w d : ℕ) (xs : List ℕ)
    (ordered : ∀ x ∈ xs.take w, ∀ y ∈ xs.drop w, y ≤ x) :
    misses d (xs.take w) = summary w d xs := by
  have eq : misses d xs = misses d (xs.take w) + misses d (xs.drop w) := by
    conv => lhs; rw [← List.take_append_drop w xs]
    simp only [misses,List.filter_append,List.length_append]
  have bound : misses d (xs.take w) ≤ w := by
    unfold misses
    exact le_trans (List.length_filter_le _ _) (by simp)
  unfold summary
  rw [eq]
  by_cases h : ∃ y ∈ xs.drop w, d < y
  · obtain ⟨y,hy,hd⟩ := h
    have all : (xs.take w).filter (fun t => decide (d < t)) = xs.take w :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (lt_of_lt_of_le hd (ordered x hx y hy)))
    have len : w ≤ xs.length := by
      by_contra! bad
      simp [List.drop_eq_nil_of_le bad.le] at hy
    have e : misses d (xs.take w) = w := by simp [misses,all,min_eq_left len]
    omega
  · have e : misses d (xs.drop w) = 0 := by
      have empty : (xs.drop w).filter (fun t => decide (d < t)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨a,b⟩ := List.mem_filter.mp hy
        exact h ⟨y,a,of_decide_eq_true b⟩
      simp [misses,empty]
    omega

end Tail
namespace Dispatch
open Finset
variable {S A : Type}

theorem optimum (m : Model S A) :
    ∃ π, valid m π ∧ (∀ n s, risk m π n s = value m n s) ∧
      ∀ σ, valid m σ → ∀ n s, value m n s ≤ risk m σ n s := by
  classical
  have best : ∀ n s, ∃ a ∈ m.legal s, value m (n+1) s =
      (m.obs s a).sup' (m.possible s a) (value m n) := by
    intro n s
    rw [value]
    exact Finset.exists_mem_eq_inf' (m.live s) _
  let π := fun n s => Classical.choose (best n s)
  refine ⟨π, fun n s => (Classical.choose_spec (best n s)).1, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro s
      rw [risk,funext ih]
      exact (Classical.choose_spec (best n s)).2.symm
  · intro σ hs n
    induction n with
    | zero => exact fun _ => le_rfl
    | succ n ih =>
      intro s
      rw [value,risk]
      refine le_trans (Finset.inf'_le _ (hs n s)) ?_
      exact Finset.sup'_le _ _ fun t ht =>
        (ih t).trans (Finset.le_sup' (risk m σ n) ht)
end Dispatch
namespace Pool

theorem envelope (s : Finset Point) (cap : Point) :
    (∃ x ∈ s, covers x cap) ↔ ∃ y ∈ front s, covers y cap := by
  classical
  constructor
  · rintro ⟨x,hx,h⟩
    let t := s.filter (fun z => covers z cap)
    have nt : t.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩
    obtain ⟨y,hy,best⟩ := Finset.exists_min_image t score nt
    obtain ⟨ys,yc⟩ := Finset.mem_filter.mp hy
    refine ⟨y,⟨ys,?_⟩,yc⟩
    intro z zs zy
    have zc : covers z cap := ⟨zy.1.trans yc.1,zy.2.1.trans yc.2.1,zy.2.2.trans yc.2.2⟩
    have le := best z (Finset.mem_filter.mpr ⟨zs,zc⟩)
    unfold score at le
    exact Prod.ext (by linarith [zy.1,zy.2.1,zy.2.2])
      (Prod.ext (by linarith [zy.1,zy.2.1,zy.2.2]) (by linarith [zy.1,zy.2.1,zy.2.2]))
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy.1,h⟩

-- Alternative dispatch branches can be compressed independently.
theorem merge (s t : Finset Point) (x : Point) :
    x ∈ front (s ∪ t) ↔ (x ∈ front s ∨ x ∈ front t) ∧
      ∀ y ∈ front s ∪ front t, covers y x → y = x := by
  constructor
  · rintro ⟨hx,uniq⟩
    constructor
    · rcases Finset.mem_union.mp hx with h|h
      · exact Or.inl ⟨h,fun y hy => uniq y (Finset.mem_union_left _ hy)⟩
      · exact Or.inr ⟨h,fun y hy => uniq y (Finset.mem_union_right _ hy)⟩
    · intro y hy
      exact uniq y (Finset.mem_union.mpr (Or.imp (fun a => a.1) (fun a => a.1) hy))
  · rintro ⟨hx,uniq⟩
    refine ⟨Finset.mem_union.mpr (Or.imp (fun a => a.1) (fun a => a.1) hx),?_⟩
    intro y hy yx
    have witness : ∃ z ∈ front s ∪ front t, covers z y := by
      have yy : covers y y := ⟨le_rfl,le_rfl,le_rfl⟩
      rcases Finset.mem_union.mp hy with h|h
      · obtain ⟨z,hz,c⟩ := (envelope s y).mp ⟨y,h,yy⟩
        exact ⟨z,Or.inl hz,c⟩
      · obtain ⟨z,hz,c⟩ := (envelope t y).mp ⟨y,h,yy⟩
        exact ⟨z,Or.inr hz,c⟩
    obtain ⟨z,hz,c⟩ := witness
    have eq := uniq z hz ⟨c.1.trans yx.1,c.2.1.trans yx.2.1,c.2.2.trans yx.2.2⟩
    subst z
    exact Prod.ext (le_antisymm yx.1 c.1)
      (Prod.ext (le_antisymm yx.2.1 c.2.1) (le_antisymm yx.2.2 c.2.2))

-- q counts distinct lines across all b tenants. Rates in bytes per tick.
theorem crossover (q B b setup bulk rho hbm : ℚ) (hr : 0 < rho) (hh : 0 < hbm) :
    b*setup + q*B/(rho*hbm) < b*bulk ↔
      q*B < b*(bulk-setup)*(rho*hbm) := by
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (mul_pos hr hh), mul_sub]

-- Synchronous cohort, common compute c, serialized first-copy time m.
-- The remaining resident rounds cost only c. Miss budgets use nearest ranks.
theorem cohort (c x m f g k : ℕ) (xs : List ℕ) :
    (eligible f g k ((c+x)::xs.map (c+·)) ∧
      (((c+x)::xs.map (c+·)).sum < ((c+m)::xs.map (fun _ => c)).sum ∨
       ¬ eligible f g k ((c+m)::xs.map (fun _ => c)))) ↔
    c+x ≤ f ∧ Tail.misses g (xs.map (c+·)) ≤ k ∧ (x+xs.sum < m ∨ f < c+m) := by
  have tot : (xs.map (c+·)).sum = (xs.map (fun _ => c)).sum + xs.sum := by
    induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  have bound : Tail.misses g (xs.map (fun _ => c)) ≤ Tail.misses g (xs.map (c+·)) := by
    clear tot
    unfold Tail.misses
    induction xs with
    | nil => simp
    | cons a as ih =>
      by_cases h : g < c
      · simp only [List.map_cons,List.filter_cons,decide_eq_true h,decide_eq_true (show g < c+a by omega),ite_true,List.length_cons]; omega
      · by_cases ha : g < c+a
        · simp [h,ha]
        · simp [h,ha]
  simp only [eligible,List.headD_cons,List.tail_cons,List.sum_cons,tot]
  omega

end Pool
theorem combined : OpenProblem :=
  ⟨@Switch.competitive,
   @Switch.obstruction,
   @Switch.neverBuy,
   @Tail.prune,
   @Tail.deadline,
   @Tail.keep,
   @Dispatch.optimum,
   @Pool.envelope,
   @Pool.merge,
   @Pool.crossover,
   @Pool.cohort⟩
end Boundless.Curated.CS_A_SYS_0046

theorem BR.solution : Boundless.Curated.CS_A_SYS_0046.OpenProblem := Boundless.Curated.CS_A_SYS_0046.combined
