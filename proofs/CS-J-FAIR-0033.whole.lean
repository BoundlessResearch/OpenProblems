import Boundless.Problems.Curated.CS_J_FAIR_0033
/- CS-J-FAIR-0033. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0033
variable {X A W G : Type}

variable (m : Model X A W G)

variable [TopologicalSpace X] [TopologicalSpace A]

omit [TopologicalSpace X] [TopologicalSpace A] in
theorem falling (n : ℕ) : viable m (n+1) ⊆ viable m n := by
  induction n with
  | zero => exact fun _ h => h.1
  | succ n ih =>
    rintro y ⟨hy,a,ha⟩
    exact ⟨hy,a,fun w => ih (ha w)⟩

omit [TopologicalSpace X] [TopologicalSpace A] in
theorem necessity (π : Policy X A W G) (y : State X G) (hp : wins m π y)
    (h : List W) : run m π y h ∈ kernel m := by
  apply Set.mem_iInter.mpr
  intro n
  induction n generalizing h with
  | zero => exact hp h
  | succ n ih => exact ⟨hp h,π h (run m π y h),fun w => ih (w::h)⟩

theorem closedAll {Y I : Type} [TopologicalSpace Y] (P : Y → I → Prop)
    (h : ∀ i, IsClosed {y | P y i}) : IsClosed {y | ∀ i, P y i} := by
  rw [show {y | ∀ i, P y i} = ⋂ i, {y | P y i} by ext; simp]
  exact isClosed_iInter h

variable [CompactSpace A] {m}

omit [CompactSpace A] in
theorem contStep (hc : regular m) (w : W) :
    Continuous (fun p : State X G × A => step m p.1 p.2 w) := by
  have cp : Continuous (fun p : State X G × A => (p.1.1,p.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  refine ((hc w).1.comp cp).prodMk (Continuous.prodMk (continuous_pi fun g => ?_)
    continuous_fst.snd.snd)
  exact (((continuous_apply g).comp continuous_fst.snd.fst).add
    (((hc w).2 g).comp cp)).sub continuous_fst.snd.snd

theorem closedViable (hc : regular m) (n : ℕ) : IsClosed (viable m n) := by
  have hs : IsClosed {y : State X G | fair y} :=
    closedAll (fun y : State X G => fun g => 0 ≤ y.2.1 g) fun g =>
      isClosed_le continuous_const ((continuous_apply g).comp continuous_snd.fst)
  induction n with
  | zero => exact hs
  | succ n ih =>
    let D := {p : State X G × A | ∀ w, step m p.1 p.2 w ∈ viable m n}
    have hd : IsClosed D := closedAll (fun p : State X G × A => fun w =>
      step m p.1 p.2 w ∈ viable m n) fun w => ih.preimage (contStep hc w)
    rw [show viable m (n+1) = {y | fair y} ∩ Prod.fst '' D by
      ext y
      simp [viable,D]]
    exact hs.inter (isClosedMap_fst_of_compactSpace _ hd)

theorem keep (hc : regular m) (y : State X G) (hy : y ∈ kernel m) :
    ∃ a, ∀ w, step m y a w ∈ kernel m := by
  let S := fun n => {a | ∀ w, step m y a w ∈ viable m n}
  have cl (n) : IsClosed (S n) :=
    closedAll (fun a => fun w => step m y a w ∈ viable m n) fun w =>
      (closedViable hc n).preimage ((contStep hc w).comp (continuous_const.prodMk continuous_id))
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n _ h w => falling m n (h w)) (fun n => (Set.mem_iInter.mp hy (n+1)).2)
    (cl 0).isCompact cl
  exact ⟨a,fun w => Set.mem_iInter.mpr fun n => Set.mem_iInter.mp ha n w⟩

variable [Nonempty A]

theorem uniform (hc : regular m) :
    ∃ f : State X G → A, ∀ y, wins m (fun _ => f) y ↔ y ∈ kernel m := by
  classical
  let f := fun y => if h : y ∈ kernel m then (keep hc y h).choose else Classical.arbitrary A
  refine ⟨f,fun y => ⟨fun hp => necessity m _ y hp [],fun hy h => ?_⟩⟩
  suffices ht : run m (fun _ => f) y h ∈ kernel m from Set.mem_iInter.mp ht 0
  induction h with
  | nil => exact hy
  | cons w h ih =>
    rw [run]
    have he : ∀ z ∈ kernel m, ∀ u, step m z (f z) u ∈ kernel m := by
      intro z hz
      simp only [f,dite_eq_left hz]
      exact (keep hc z hz).choose_spec
    exact he _ ih w

omit [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty A] in
theorem lower (n : ℕ) (x : X) (b c : G → ℝ) (r s : ℝ) (hbc : b ≤ c) (hs : s ≤ r)
    (h : (x,b,r) ∈ viable m n) : (x,c,s) ∈ viable m n := by
  induction n generalizing x b c with
  | zero => exact fun g => (h g).trans (hbc g)
  | succ n ih =>
    obtain ⟨h,a,ha⟩ := h
    exact ⟨fun g => (h g).trans (hbc g),a,fun w =>
      ih _ _ _ (fun g => sub_le_sub (add_le_add_left (hbc g) _) hs) (ha w)⟩

theorem exactRates (hc : regular m) (x : X) (b : G → ℝ) :
    rates m x b = ⋂ n, horizon m x b n := by
  ext r
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨π,h⟩ n
    exact Set.mem_iInter.mp (necessity m π _ h []) (n+1)
  intro h
  obtain ⟨f,hf⟩ := uniform hc
  refine ⟨fun _ => f,(hf _).mpr (Set.mem_iInter.mpr ?_)⟩
  rintro (_|n)
  · exact falling m 0 (h 0)
  exact h n

variable [Nonempty G] [Nonempty W]

theorem frontier (hc : regular m) (x : X) (b : G → ℝ) (hb : ∀ g, 0 ≤ b g)
    (L U : ℝ) (hlu : ∀ z a w g, L ≤ m.earn z a w g ∧ m.earn z a w g ≤ U) :
    (∀ n, IsGreatest (horizon m x b n) (sSup (horizon m x b n))) ∧
    IsGreatest (rates m x b) (sInf (Set.range fun n => sSup (horizon m x b n))) := by
  let g := Classical.arbitrary G
  let w := Classical.arbitrary W
  have hL (n : ℕ) (z : X) (c : G → ℝ) (h : ∀ i, 0 ≤ c i) : (z,c,L) ∈ viable m n := by
    induction n generalizing z c with
    | zero => exact h
    | succ n ih =>
      let a := Classical.arbitrary A
      refine ⟨h,a,fun u => ih (m.next z a u) (fun i => c i + m.earn z a u i - L) ?_⟩
      intro i
      linarith [(hlu z a u i).1,h i]
  have opt (n : ℕ) : IsGreatest (horizon m x b n) (sSup (horizon m x b n)) := by
    have cl : IsClosed (horizon m x b n) :=
      (closedViable hc (n+1)).preimage (show Continuous (fun r : ℝ => (x,b,r)) from
        continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have ne : (horizon m x b n).Nonempty := ⟨L,hL (n+1) x b hb⟩
    have bd : BddAbove (horizon m x b n) := by
      refine ⟨b g + U,fun r hr => ?_⟩
      obtain ⟨_,a,ha⟩ := hr
      have hv : step m (x,b,r) a w ∈ viable m 0 :=
        (antitone_nat_of_succ_le (f := viable m) (falling m) (Nat.zero_le n)) (ha w)
      have hv' : 0 ≤ b g + m.earn x a w g - r := hv g
      linarith [(hlu x a w g).2]
    exact ⟨cl.csSup_mem ne bd,fun _ h => le_csSup bd h⟩
  refine ⟨opt,?_⟩
  rw [exactRates hc]
  have bd : BddBelow (Set.range fun n => sSup (horizon m x b n)) := by
    refine ⟨L,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (opt n).2 (show L ∈ horizon m x b n from hL (n+1) x b hb)
  constructor
  · apply Set.mem_iInter.mpr
    intro n
    exact lower (m := m) (n+1) x b b _ _ le_rfl (csInf_le bd (Set.mem_range_self n)) (opt n).1
  intro r hr
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  exact (opt n).2 (Set.mem_iInter.mp hr n)

namespace Trap
theorem gain (π : Policy (Option Bool) Bool Unit Bool) (r : ℝ) (h : wins system π (initial r))
    (hr : 0 < r) : π [] (initial r) = true := by
  by_contra! he
  have he' : π [] (initial r) = false := by simpa using he
  have loss (n : ℕ) : let z := run system π (initial r) (List.replicate (n+1) ());
                       z.1 = some false ∧ z.2.1 true = 2 - ((n : ℝ)+1)*r ∧ z.2.2 = r := by
    induction n with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero,run,he']
      simp [step,system,initial]
    | succ n ih =>
      rw [List.replicate_succ,run]
      generalize run system π (initial r) (List.replicate (n+1) ()) = z at ih ⊢
      obtain ⟨hx,hb,hr'⟩ := ih
      simp [step,system,hx,hb,hr']
      ring
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / r)
  have hq := h (List.replicate (n+1) ()) true
  rw [(loss n).2.1] at hq
  linarith [(div_lt_iff₀ hr).mp hn]

theorem exampleOpt : IsGreatest (rates system none (fun _ => 0)) 1 := by
  constructor
  · let π : Policy (Option Bool) Bool Unit Bool := fun _ _ => true
    refine ⟨π,?_⟩
    intro l
    suffices hs : ∀ r : State (Option Bool) Bool, fair r → r.2.2 = 1 →
        r.1 ≠ some false → fair (run system π r l) from hs (initial 1) (fun _ => le_rfl) rfl (by simp [initial])
    intro r h e he
    suffices h' : let z := run system π r l
                  fair z ∧ z.2.2 = 1 ∧ z.1 ≠ some false from h'.1
    induction l with
    | nil => exact ⟨h,e,he⟩
    | cons w l ih =>
      rw [run]
      generalize run system π r l = z at ih ⊢
      obtain ⟨hz,hr,hx⟩ := ih
      refine ⟨?_,hr,?_⟩
      · intro g
        have ht := hz g
        cases hh : z.1 with
        | none =>
          cases g <;> simp [step,π,system,hh,hr] <;> linarith
        | some t =>
          cases t
          · exact (hx hh).elim
          simpa [step,π,system,hh,hr] using ht
      · cases hh : z.1 with
        | none => simp [step,π,system,hh]
        | some t => simpa [step,π,system,hh] using (show t ≠ false from fun e => hx (hh.trans (congrArg some e)))
  rintro r ⟨π,h⟩
  by_contra! hr
  have ht := gain π r h (by linarith)
  have hh := h [()] true
  change 0 ≤ 0 + system.earn none (π [] (initial r)) () true - r at hh
  rw [ht] at hh
  change 0 ≤ 0 + (1:ℝ) - r at hh
  linarith
end Trap

omit [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty G] [Nonempty W] in
theorem finitePolicy (n : ℕ) (y : State X G) :
    y ∈ viable m n ↔ ∃ π, ∀ h : List W, h.length ≤ n → fair (run m π y h) := by
  classical
  constructor
  · intro hy
    have sel (k : ℕ) (z : State X G) :
        ∃ a, z ∈ viable m (k+1) → ∀ w, step m z a w ∈ viable m k := by
      by_cases hz : z ∈ viable m (k+1)
      · obtain ⟨a,ha⟩ := hz.2
        exact ⟨a,fun _ => ha⟩
      exact ⟨Classical.arbitrary A,fun h => (hz h).elim⟩
    let π : Policy X A W G := fun l z => (sel (n-l.length-1) z).choose
    refine ⟨π,fun h hl => ?_⟩
    suffices ht : run m π y h ∈ viable m (n-h.length) from
      (antitone_nat_of_succ_le (f := viable m) (falling m) (Nat.zero_le _)) ht
    induction h with
    | nil => simpa [run] using hy
    | cons w h ih =>
      rw [List.length_cons] at hl ⊢
      rw [run,show n-(h.length+1) = n-h.length-1 by omega]
      apply (sel (n-h.length-1) (run m π y h)).choose_spec _ w
      rw [show n-h.length-1+1 = n-h.length by omega]
      exact ih (by omega)
  rintro ⟨π,hπ⟩
  suffices hv : ∀ k (l : List W), l.length + k ≤ n → run m π y l ∈ viable m k from
    hv n [] (by simp)
  intro k
  induction k with
  | zero => exact fun l h => hπ l (by omega)
  | succ k ih =>
    intro l hl
    exact ⟨hπ l (by omega),π l (run m π y l),fun w => ih (w::l) (by simp; omega)⟩

omit [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty G] [Nonempty W]
    [Nonempty A] in
theorem characterize (π : Policy X A W G) (y : State X G) :
    wins m π y ↔ ∀ h, run m π y h ∈ kernel m :=
  ⟨necessity m π y,fun h l => Set.mem_iInter.mp (h l) 0⟩
end Boundless.Curated.CS_J_FAIR_0033

open Boundless.Curated.CS_J_FAIR_0033 in
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0033.OpenProblem := by
  refine ⟨?_,Trap.exampleOpt,Trap.gain⟩
  intro X A W G tx ta ca na nw ng m hc
  exact ⟨finitePolicy,characterize,uniform hc,exactRates hc,frontier hc⟩

#print axioms BR.solution
