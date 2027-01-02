import Boundless.Problems.Curated.CS_A_SYS_0044
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0044
namespace Crash
open Finset
variable {I : Type} [DecidableEq I]

-- s contains the pending bit positions. Loss includes unchanged bits
-- and a fixed auxiliary image through the supplied function.
theorem first (s : Finset I) (i : I) (xs : List I) :
    route s (i::xs) ↔ i ∈ s ∧ route (s.erase i) xs := by
  simp only [route,List.nodup_cons,List.toFinset_cons]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨mem_insert_self ..,b,(erase_insert (by simpa using a)).symm⟩
  · rintro ⟨h,b,e⟩
    have a : i ∉ xs.toFinset := by rw [e]; exact notMem_erase _ _
    exact ⟨⟨by simpa using a,b⟩,by rw [e,insert_erase h]⟩

theorem decision (loss : Finset I → ℚ) (n : ℕ) (s : Finset I) (len : s.card ≤ n)
    (b : ℚ) :
    score loss n s ≤ b ↔ ∃ xs, route s xs ∧ peak loss s xs ≤ b := by
  induction n generalizing s with
  | zero =>
    have e : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    constructor
    · exact fun h => ⟨[],by simp [route],h⟩
    · rintro ⟨_|⟨i,xs⟩,v,h⟩
      · exact h
      · simp [first] at v
  | succ n ih =>
    rw [score]
    split
    · rename_i ne
      rw [max_le_iff,inf'_le_iff]
      have sub : ∀ i ∈ s, (s.erase i).card ≤ n := by
        intro i hi
        rw [card_erase_of_mem hi]
        omega
      constructor
      · rintro ⟨a,i,hi,h⟩
        obtain ⟨xs,r,p⟩ := (ih _ (sub i hi)).mp h
        exact ⟨i::xs,(first ..).mpr ⟨hi,r⟩,max_le a p⟩
      · rintro ⟨_|⟨i,xs⟩,r,p⟩
        · have e : s = ∅ := by simpa [route] using r.2.symm
          exact (ne.ne_empty e).elim
        · obtain ⟨hi,v⟩ := (first ..).mp r
          rw [peak,max_le_iff] at p
          exact ⟨p.1,i,hi,(ih _ (sub i hi)).mpr ⟨xs,v,p.2⟩⟩
    · rename_i empty
      have e := not_nonempty_iff_eq_empty.mp empty
      subst s
      constructor
      · exact fun h => ⟨[],by simp [route],h⟩
      · rintro ⟨_|⟨i,xs⟩,v,h⟩
        · exact h
        · simp [first] at v

theorem optimum (loss : Finset I → ℚ) (s : Finset I) :
    ∃ xs, route s xs ∧ peak loss s xs = score loss s.card s ∧
      ∀ ys, route s ys → peak loss s xs ≤ peak loss s ys := by
  have lower : ∀ ys, route s ys → score loss s.card s ≤ peak loss s ys :=
    fun ys h => (decision loss s.card s le_rfl _).mpr ⟨ys,h,le_rfl⟩
  obtain ⟨xs,h,l⟩ := (decision loss s.card s le_rfl _).mp le_rfl
  exact ⟨xs,h,le_antisymm l (lower xs h),fun ys v => l.trans (lower ys v)⟩
-- The supplied set is closed under every strictly sublevel transition.
theorem cut (loss : Finset I → ℚ) (s : Finset I) (b : ℚ)
    (inside : Finset I → Prop) (start : loss s < b → inside s)
    (stop : ¬ inside ∅)
    (closed : ∀ x, inside x → ∀ i ∈ x, loss (x.erase i) < b → inside (x.erase i)) :
    b ≤ score loss s.card s := by
  obtain ⟨xs,r,e,best⟩ := optimum loss s
  rw [← e]
  clear e best
  induction xs generalizing s with
  | nil =>
    have emp : s = ∅ := r.2.symm
    subst s
    exact le_of_not_gt fun h => stop (start h)
  | cons i xs ih =>
    obtain ⟨hi,v⟩ := (first ..).mp r
    rw [peak]
    by_cases h : loss s < b
    · exact le_max_of_le_right (ih _ (closed s (start h) i hi) v)
    · exact le_max_of_le_left (le_of_not_gt h)

end Crash
namespace Capacity
open Finset
variable {I T : Type}

theorem exactDepth (m : Menu I T) (n k : ℕ) (s : Finset I) :
    k ≤ value m n s ↔ k ≤ n ∧ wins m k s := by
  induction n generalizing k s with
  | zero =>
    cases k <;> simp [value,wins]
  | succ n ih =>
    cases k with
    | zero => simp [wins]
    | succ k =>
      rw [value,wins,Finset.le_inf'_iff]
      simp only [Nat.succ_le_succ_iff]
      have child : ∀ t, k+1 ≤ (m.next s t).sup (fun u => value m n u+1) ↔
          k ≤ n ∧ ∃ u ∈ m.next s t, wins m k u := by
        intro t
        change k < _ ↔ _
        rw [Finset.lt_sup_iff]
        simp only [Nat.lt_succ_iff,ih]
        constructor
        · rintro ⟨u,h,a,b⟩
          exact ⟨a,u,h,b⟩
        · rintro ⟨a,u,h,b⟩
          exact ⟨u,h,a,b⟩
      simp only [child]
      obtain ⟨a,ha⟩ := m.live
      exact ⟨fun h => ⟨(h a ha).1,fun t ht => (h t ht).2⟩,
        fun h t ht => ⟨h.1,h.2 t ht⟩⟩

theorem budget (m : Menu I T) (k : ℕ) (s : Finset I) (h : wins m k s) :
    k ≤ s.card := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨t,ht⟩ := m.live
    rw [wins] at h
    obtain ⟨u,hu,w⟩ := h t ht
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih u w) (card_lt_card (m.clears _ _ _ hu)))

theorem optimal (m : Menu I T) (s : Finset I) (k : ℕ) :
    wins m k s ↔ k ≤ value m s.card s := by
  rw [exactDepth]
  exact ⟨fun h => ⟨budget m k s h,h⟩,And.right⟩

theorem tight (m : Menu I T) (full : ∀ s : Finset I, s.Nonempty →
    ∀ t ∈ m.tasks, ∃ u ∈ m.next s t, u.card+1=s.card) (s : Finset I) :
    value m s.card s = s.card := by
  have all : ∀ k, ∀ x : Finset I, k ≤ x.card → wins m k x := by
    intro k
    induction k with
    | zero => simp [wins]
    | succ k ih =>
      intro x hx
      rw [wins]
      intro t ht
      obtain ⟨u,h,e⟩ := full x (card_pos.mp (by omega)) t ht
      exact ⟨u,h,ih u (by omega)⟩
  exact le_antisymm (budget m _ s ((optimal m s _).mpr le_rfl))
    ((optimal m s _).mp (all _ _ le_rfl))
end Capacity
namespace Renewal
open Finset
variable {P : Type}

-- p is a contingent plan for one bounded regenerative cycle.
theorem root (s : Finset P) (live : s.Nonempty) (c t : P → ℚ)
    (pos : ∀ p ∈ s, 0 < t p) (g : ℚ) :
    residual s live c t g = 0 ↔
      (∃ p ∈ s, c p/t p = g) ∧ ∀ p ∈ s, g ≤ c p/t p := by
  unfold residual
  constructor
  · intro h
    obtain ⟨p,hp,v⟩ := exists_mem_eq_inf' live (fun p => c p-g*t p)
    refine ⟨⟨p,hp,(div_eq_iff (pos p hp).ne').mpr ?_⟩,?_⟩
    · linarith
    · intro i hi
      apply (le_div_iff₀ (pos i hi)).mpr
      have b := inf'_le (fun p => c p-g*t p) hi
      linarith
  · rintro ⟨⟨p,hp,v⟩,best⟩
    apply le_antisymm
    · refine (inf'_le _ hp).trans ?_
      have e := (div_eq_iff (pos p hp).ne').mp v
      linarith
    · exact le_inf' live _ fun i hi => sub_nonneg.mpr ((le_div_iff₀ (pos i hi)).mp (best i hi))

theorem existsRate (s : Finset P) (live : s.Nonempty) (c t : P → ℚ)
    (pos : ∀ p ∈ s, 0 < t p) :
    ∃! g, residual s live c t g = 0 := by
  obtain ⟨p,hp,best⟩ := exists_min_image s (fun i => c i/t i) live
  refine ⟨c p/t p,(root s live c t pos _).mpr ⟨⟨p,hp,rfl⟩,best⟩,?_⟩
  intro y hy
  obtain ⟨⟨i,hi,v⟩,b⟩ := (root s live c t pos y).mp hy
  exact le_antisymm (b p hp) (v ▸ best i hi)

theorem mixture (s : Finset P) (live : s.Nonempty) (c t : P → ℚ)
    (pos : ∀ p ∈ s, 0 < t p) (g : ℚ) (zero : residual s live c t g = 0)
    (w : P → ℚ) (prob : ∀ p ∈ s, 0 ≤ w p) :
    g * (∑ p ∈ s, w p*t p) ≤ ∑ p ∈ s, w p*c p := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have b := (le_div_iff₀ (pos p hp)).mp (((root s live c t pos g).mp zero).2 p hp)
  linarith [mul_le_mul_of_nonneg_left b (prob p hp)]
end Renewal
theorem combined : OpenProblem :=
  ⟨@Crash.decision,
   @Crash.optimum,
   @Crash.cut,
   @Capacity.optimal,
   @Capacity.tight,
   @Renewal.root,
   @Renewal.existsRate,
   @Renewal.mixture⟩
end Boundless.Curated.CS_A_SYS_0044

theorem BR.solution : Boundless.Curated.CS_A_SYS_0044.OpenProblem := Boundless.Curated.CS_A_SYS_0044.combined
