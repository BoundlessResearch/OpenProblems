import Boundless.Problems.Curated.CS_A_SYS_0047
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0047
namespace Calibrate
variable {I H O R : Type} [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R]

-- obs is the exact queried tuple. U is the set of held-out configurations.
theorem criterion (U : Finset I) (q : ℕ) (e : R) (obs : H → O) (s : H → I → R) :
    (∃ predict, covers U q e obs s predict) ↔ ∃ a, compatible U q e obs s a := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    unfold covers at hf
    choose a ha using hf
    refine ⟨a,fun h => ⟨(ha h).1,(ha h).2.1⟩,?_⟩
    intro h g eq i ih ig
    have l := ((ha h).2.2 i ih).1
    rw [eq] at l
    linarith [((ha g).2.2 i ig).2]
  · rintro ⟨a,valid,pairs⟩
    refine ⟨estimator e obs s a,?_⟩
    intro h
    refine ⟨a h,(valid h).1,(valid h).2,?_⟩
    intro i hi
    let z : Set R := {x | ∃ g, obs g = obs h ∧ i ∈ a g ∧ x = s g i-e}
    have mem : s h i-e ∈ z := ⟨h,rfl,hi,rfl⟩
    have bound : ∀ x ∈ z, x ≤ s h i+e := by
      rintro x ⟨g,eq,ig,rfl⟩
      linarith [pairs g h eq i ig hi]
    exact ⟨le_csSup ⟨_,bound⟩ mem,csSup_le ⟨_,mem⟩ bound⟩
theorem attain [Fintype I] (U : Finset I) (q : ℕ) (obs : H → O) (s : H → I → R)
    (live : (possible U q obs s).Nonempty) :
    sInf (possible U q obs s) ∈ possible U q obs s := by
  classical
  let P := possible U q obs s
  let : TopologicalSpace (Finset I) := ⊥
  let : DiscreteTopology (Finset I) := ⟨rfl⟩
  let good : ↥P → Set (H → Finset I) := fun e => {a | compatible U q e.val obs s a}
  have closed : ∀ e, IsClosed (good e) := by
    intro e
    let ok := {u : Finset I | u ⊆ U ∧ q ≤ u.card}
    let pair := fun h g => {v : Finset I × Finset I |
      obs h = obs g → ∀ i ∈ v.1, i ∈ v.2 → s h i-s g i ≤ 2*e.val}
    have eq : good e = (⋂ h, (fun a : H → Finset I => a h) ⁻¹' ok) ∩
        (⋂ h, ⋂ g, (fun a : H → Finset I => (a h,a g)) ⁻¹' pair h g) := by
      ext a
      simp only [good,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage]
      rfl
    rw [eq]
    exact IsClosed.inter (isClosed_iInter fun h =>
      (isClosed_discrete ok).preimage (continuous_apply h))
      (isClosed_iInter fun h => isClosed_iInter fun g =>
      (isClosed_discrete (pair h g)).preimage
        ((continuous_apply h).prodMk (continuous_apply g)))
  obtain ⟨e₀,h₀⟩ := live
  have common : ∃ a, ∀ e : ↥P, a ∈ good e := by
    by_contra bad
    have disj : Disjoint Set.univ (⋂ e, good e) :=
      Set.disjoint_left.mpr fun a _ h => bad ⟨a,Set.mem_iInter.mp h⟩
    obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subfamily_closed good closed disj
    let z : ↥P := ⟨e₀,h₀⟩
    obtain ⟨e,_,best⟩ := Finset.exists_min_image (insert z f) Subtype.val
      ⟨z,Finset.mem_insert_self ..⟩
    obtain ⟨a,valid,pairs⟩ := e.property.2
    apply Set.disjoint_left.mp hf (Set.mem_univ a)
    refine Set.mem_iInter₂.mpr fun b hb => ⟨valid,?_⟩
    intro h g same i ih ig
    exact (pairs h g same i ih ig).trans
      (mul_le_mul_of_nonneg_left (best b (Finset.mem_insert_of_mem hb)) (by norm_num))
  obtain ⟨a,ha⟩ := common
  have ne : P.Nonempty := ⟨e₀,h₀⟩
  refine ⟨le_csInf ne (fun _ h => h.1),a,(ha ⟨e₀,h₀⟩).1,?_⟩
  intro h g same i ih ig
  have l : (s h i-s g i)/2 ≤ sInf P := by
    apply le_csInf ne
    intro e he
    have b := (ha ⟨e,he⟩).2 h g same i ih ig
    exact (div_le_iff₀ (by norm_num : (0:R)<2)).mpr (by simpa [mul_comm] using b)
  change s h i-s g i ≤ 2*sInf P
  linarith

theorem threshold [Fintype I] [DecidableEq I] (grid : Finset (Finset I))
    (q : Finset I → ℕ) (s : H → I → R) (e : R) (live : (sizes grid q s e).Nonempty) :
    IsLeast {k | ∃ K ∈ grid, K.card = k ∧ ∃ f, covers Kᶜ (q K) e (data s K) s f}
      ((sizes grid q s e).min' live) := by
  classical
  have eq : {k | ∃ K ∈ grid, K.card = k ∧ ∃ f, covers Kᶜ (q K) e (data s K) s f} =
      ↑(sizes grid q s e) := by
    ext k
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,sizes,Finset.mem_image,
      Finset.mem_filter,criterion]
    exact exists_congr fun _ => by tauto
  rw [eq]
  exact ⟨Finset.min'_mem _ _,fun _ h => Finset.min'_le _ _ h⟩

theorem minimax [Fintype I] [DecidableEq I] (grid : Finset (Finset I))
    (q : Finset I → ℕ) (s : H → I → R) (live : grid.Nonempty)
    (valid : ∀ K ∈ grid, (possible Kᶜ (q K) (data s K) s).Nonempty) :
    ∃ K ∈ grid, ∃ e : R, 0 ≤ e ∧ (∃ f, covers Kᶜ (q K) e (data s K) s f) ∧
      ∀ J ∈ grid, ∀ d : R, 0 ≤ d → (∃ f, covers Jᶜ (q J) d (data s J) s f) → e ≤ d := by
  obtain ⟨K,hK,best⟩ := Finset.exists_min_image grid
    (fun K => sInf (possible Kᶜ (q K) (data s K) s)) live
  have h := attain _ _ _ _ (valid K hK)
  refine ⟨K,hK,_,h.1,(criterion ..).mpr h.2,?_⟩
  intro J hJ d hd hf
  exact (best J hJ).trans (csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨hd,(criterion ..).mp hf⟩)

end Calibrate
namespace Exchange

theorem extreme (a b c l x u : ℚ) (pos : 0 < a) (lo : l < x) (hi : x < u) :
    quad a b c x < quad a b c l ∨ quad a b c x < quad a b c u := by
  by_contra! h
  have p := mul_pos (mul_pos (mul_pos pos (sub_pos.mpr lo)) (sub_pos.mpr hi))
    (sub_pos.mpr (lo.trans hi))
  have e := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hi.le)
  have f := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr lo.le)
  unfold quad at e f
  linarith

-- Updating Gram entries A,B,C by one feature row (D-x,x).
theorem improve (A B C D l x u : ℚ) (pos : 0 < A+2*B+C)
    (lo : l < x) (hi : x < u) :
    determinant A B C D x < determinant A B C D l ∨
    determinant A B C D x < determinant A B C D u := by
  have eq : ∀ y, determinant A B C D y =
      quad (A+2*B+C) (-2*D*(B+C)) (A*C+C*D^2-B^2) y := by
    intro y
    unfold determinant quad
    ring
  simp only [eq]
  exact extreme _ _ _ _ _ _ pos lo hi

theorem obstruction {I : Type} (D : Finset I) (f g pred : I → ℚ)
    (e : ℚ) (m : ℕ) (many : 2*m < D.card)
    (sep : ∀ i ∈ D, f i - g i > 2*e)
    (badF badG : Finset I)
    (okF : ∀ i ∈ D, i ∉ badF → f i - e ≤ pred i)
    (okG : ∀ i ∈ D, i ∉ badG → pred i ≤ g i + e) :
    m < badF.card ∨ m < badG.card := by
  classical
  have sub : D ⊆ badF ∪ badG := by
    intro i hi
    rw [Finset.mem_union]
    by_contra! h
    linarith [sep i hi,okF i hi h.1,okG i hi h.2]
  have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega
end Exchange
theorem combined : OpenProblem :=
  ⟨@Calibrate.criterion,
   @Calibrate.attain,
   @Calibrate.threshold,
   @Calibrate.minimax,
   @Exchange.improve,
   @Exchange.obstruction⟩
end Boundless.Curated.CS_A_SYS_0047

theorem BR.solution : Boundless.Curated.CS_A_SYS_0047.OpenProblem := Boundless.Curated.CS_A_SYS_0047.combined
