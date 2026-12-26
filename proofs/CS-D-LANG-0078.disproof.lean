import Boundless.Problems.Curated.BccspParSingleActionAxiomatisation

/-!
Disproof of `Boundless.Problems.Curated.BccspParSingleActionAxiomatisation.Goal`
by refuting `GoalNestedSim` at `n = 3`, i.e. showing that 3-nested simulation
equivalence over single-action `BCCSP_||` admits no finite ground-complete
equational basis.
-/

namespace BccspNestedSim3Disproof

open Boundless.Problems.Curated.BccspParSingleActionAxiomatisation

/-- Syntactic depth (maximum trace length) of a `BCCSP_||` term. -/
def depth : BccspParTerm → Nat
  | .zero => 0
  | .var _ => 0
  | .act p => depth p + 1
  | .alt p q => max (depth p) (depth q)
  | .par p q => depth p + depth q

/-- Syntactic constructor size of a `BCCSP_||` term. -/
def size : BccspParTerm → Nat
  | .zero => 1
  | .var _ => 1
  | .act p => size p + 1
  | .alt p q => size p + size q + 1
  | .par p q => size p + size q + 1

/-- Boolean occurrence test for a variable `x` in a term. -/
def varIn (x : Nat) : BccspParTerm → Bool
  | .zero => false
  | .var y => decide (x = y)
  | .act p => varIn x p
  | .alt p q => varIn x p || varIn x q
  | .par p q => varIn x p || varIn x q

/-- Deterministic linear chain `a^k.0`. -/
def chain : Nat → BccspParTerm
  | 0 => .zero
  | k + 1 => .act (chain k)

/-- Close all variables in a term by substituting `0`. -/
def closeTerm (t : BccspParTerm) : BccspParTerm :=
  substBccsp (fun _ => .zero) t

/-- Set of 1-step derivative depths of a term. -/
def D1 (p : BccspParTerm) (d : Nat) : Prop :=
  ∃ p', BccspStep p p' ∧ depth p' = d

/-- Strong bisimilarity on `BCCSP_||` over a single action. -/
def Bisimilar (p q : BccspParTerm) : Prop :=
  ∃ R : BccspParTerm → BccspParTerm → Prop,
    R p q ∧
    (∀ u v, R u v →
      (∀ u', BccspStep u u' → ∃ v', BccspStep v v' ∧ R u' v') ∧
      (∀ v', BccspStep v v' → ∃ u', BccspStep u u' ∧ R u' v'))

/-- Closed-instance equational derivability from a finite equation list `E`. -/
inductive ClosedDerivable (E : List (BccspParTerm × BccspParTerm)) :
    BccspParTerm → BccspParTerm → Prop where
  | eqInst {l r : BccspParTerm} (σ : Nat → BccspParTerm) :
      (l, r) ∈ E → (∀ x, IsClosedBccsp (σ x)) →
      ClosedDerivable E (substBccsp σ l) (substBccsp σ r)
  | refl {p : BccspParTerm} : IsClosedBccsp p → ClosedDerivable E p p
  | symm {p q : BccspParTerm} : ClosedDerivable E p q → ClosedDerivable E q p
  | trans {p q r : BccspParTerm} :
      ClosedDerivable E p q → ClosedDerivable E q r → ClosedDerivable E p r
  | act {p q : BccspParTerm} :
      ClosedDerivable E p q → ClosedDerivable E (.act p) (.act q)
  | alt {p1 p2 q1 q2 : BccspParTerm} :
      ClosedDerivable E p1 p2 → ClosedDerivable E q1 q2 →
      ClosedDerivable E (.alt p1 q1) (.alt p2 q2)
  | par {p1 p2 q1 q2 : BccspParTerm} :
      ClosedDerivable E p1 p2 → ClosedDerivable E q1 q2 →
      ClosedDerivable E (.par p1 q1) (.par p2 q2)

/-! ### Basic term, depth, substitution, and closedness lemmas -/

lemma size_pos (t : BccspParTerm) : 1 ≤ size t := by
  cases t <;> simp [size]

lemma step_depth_lt {p p' : BccspParTerm} (h : BccspStep p p') :
    depth p' < depth p := by
  induction h with
  | act p => simp [depth]
  | altL _ ih => simp [depth]; omega
  | altR _ ih => simp [depth]; omega
  | parL _ ih => simp [depth]; omega
  | parR _ ih => simp [depth]; omega

lemma no_step_of_depth_zero {p p' : BccspParTerm} (hd : depth p = 0)
    (hs : BccspStep p p') : False := by
  have := step_depth_lt hs
  omega

lemma exists_max_step {p : BccspParTerm} (hd : 0 < depth p) :
    ∃ p', BccspStep p p' ∧ depth p' = depth p - 1 := by
  induction p with
  | zero => simp [depth] at hd
  | var _ => simp [depth] at hd
  | act p _ => exact ⟨p, .act p, by simp [depth]⟩
  | alt p q ihp ihq =>
      simp only [depth] at hd ⊢
      by_cases hle : depth q ≤ depth p
      · have hp : 0 < depth p := by omega
        rcases ihp hp with ⟨p', hs, hdp⟩
        exact ⟨p', .altL hs, by omega⟩
      · have hq : 0 < depth q := by omega
        rcases ihq hq with ⟨q', hs, hdq⟩
        exact ⟨q', .altR hs, by omega⟩
  | par p q ihp ihq =>
      simp only [depth] at hd ⊢
      by_cases hp : 0 < depth p
      · rcases ihp hp with ⟨p', hs, hdp⟩
        exact ⟨.par p' q, .parL hs, by simp [depth]; omega⟩
      · have hq : 0 < depth q := by omega
        rcases ihq hq with ⟨q', hs, hdq⟩
        exact ⟨.par p q', .parR hs, by simp [depth]; omega⟩

lemma isClosed_subst {σ : Nat → BccspParTerm} (hσ : ∀ x, IsClosedBccsp (σ x)) :
    ∀ t, IsClosedBccsp (substBccsp σ t)
  | .zero => trivial
  | .var x => hσ x
  | .act p => isClosed_subst hσ p
  | .alt p q => ⟨isClosed_subst hσ p, isClosed_subst hσ q⟩
  | .par p q => ⟨isClosed_subst hσ p, isClosed_subst hσ q⟩

lemma isClosed_closeTerm (t : BccspParTerm) : IsClosedBccsp (closeTerm t) :=
  isClosed_subst (σ := fun _ => .zero) (fun _ => trivial) t

lemma closeTerm_eq_of_isClosed {t : BccspParTerm} (ht : IsClosedBccsp t) :
    closeTerm t = t := by
  induction t with
  | zero => rfl
  | var _ => cases ht
  | act p ih => simp only [closeTerm, substBccsp]; exact congrArg BccspParTerm.act (ih ht)
  | alt p q ihp ihq =>
      simp only [closeTerm, substBccsp]
      exact congrArg₂ BccspParTerm.alt (ihp ht.1) (ihq ht.2)
  | par p q ihp ihq =>
      simp only [closeTerm, substBccsp]
      exact congrArg₂ BccspParTerm.par (ihp ht.1) (ihq ht.2)

lemma subst_comp (ρ σ : Nat → BccspParTerm) :
    ∀ t, substBccsp ρ (substBccsp σ t) = substBccsp (fun x => substBccsp ρ (σ x)) t
  | .zero => rfl
  | .var _ => rfl
  | .act p => congrArg BccspParTerm.act (subst_comp ρ σ p)
  | .alt p q => congrArg₂ BccspParTerm.alt (subst_comp ρ σ p) (subst_comp ρ σ q)
  | .par p q => congrArg₂ BccspParTerm.par (subst_comp ρ σ p) (subst_comp ρ σ q)

lemma subst_congr_varIn {σ1 σ2 : Nat → BccspParTerm} :
    ∀ t, (∀ z, varIn z t = true → σ1 z = σ2 z) → substBccsp σ1 t = substBccsp σ2 t
  | .zero, _ => rfl
  | .var x, h => h x (by simp [varIn])
  | .act p, h =>
      congrArg BccspParTerm.act (subst_congr_varIn p (fun z hz => h z hz))
  | .alt p q, h =>
      congrArg₂ BccspParTerm.alt
        (subst_congr_varIn p (fun z hz => h z (by simp [varIn, hz])))
        (subst_congr_varIn q (fun z hz => h z (by simp [varIn, hz])))
  | .par p q, h =>
      congrArg₂ BccspParTerm.par
        (subst_congr_varIn p (fun z hz => h z (by simp [varIn, hz])))
        (subst_congr_varIn q (fun z hz => h z (by simp [varIn, hz])))

lemma depth_le_of_varIn {σ : Nat → BccspParTerm} {z : Nat} :
    ∀ w, varIn z w = true → depth (σ z) ≤ depth (substBccsp σ w)
  | .zero, h => by simp [varIn] at h
  | .var y, h => by
      simp [varIn] at h
      subst h
      exact Nat.le_refl _
  | .act p, h => by
      have ih := depth_le_of_varIn (σ := σ) (z := z) p h
      simp [substBccsp, depth]
      omega
  | .alt p q, h => by
      simp only [varIn, Bool.or_eq_true] at h
      simp only [substBccsp, depth]
      rcases h with hp | hq
      · have := depth_le_of_varIn (σ := σ) (z := z) p hp; omega
      · have := depth_le_of_varIn (σ := σ) (z := z) q hq; omega
  | .par p q, h => by
      simp only [varIn, Bool.or_eq_true] at h
      simp only [substBccsp, depth]
      rcases h with hp | hq
      · have := depth_le_of_varIn (σ := σ) (z := z) p hp; omega
      · have := depth_le_of_varIn (σ := σ) (z := z) q hq; omega

lemma depth_subst_zero_mono {σ τ : Nat → BccspParTerm}
    (h0 : ∀ x, depth (σ x) = 0 → depth (τ x) = 0) :
    ∀ w, depth (substBccsp σ w) = 0 → depth (substBccsp τ w) = 0
  | .zero, _ => rfl
  | .var x, h => h0 x h
  | .act _, h => by simp [substBccsp, depth] at h
  | .alt p q, h => by
      simp only [substBccsp, depth] at h ⊢
      have hp : depth (substBccsp σ p) = 0 := by omega
      have hq : depth (substBccsp σ q) = 0 := by omega
      rw [depth_subst_zero_mono h0 p hp, depth_subst_zero_mono h0 q hq]
      rfl
  | .par p q, h => by
      simp only [substBccsp, depth] at h ⊢
      have hp : depth (substBccsp σ p) = 0 := by omega
      have hq : depth (substBccsp σ q) = 0 := by omega
      rw [depth_subst_zero_mono h0 p hp, depth_subst_zero_mono h0 q hq]

lemma derivable_to_closed {E : List (BccspParTerm × BccspParTerm)} {p q : BccspParTerm}
    (h : BccspEqDerivable E p q) : ClosedDerivable E (closeTerm p) (closeTerm q) := by
  induction h with
  | ax σ hmem =>
      simp only [closeTerm]
      rw [subst_comp, subst_comp]
      exact .eqInst (fun x => closeTerm (σ x)) hmem (fun x => isClosed_closeTerm (σ x))
  | refl p => exact .refl (isClosed_closeTerm p)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | act _ ih => exact .act ih
  | alt _ _ ih1 ih2 => exact .alt ih1 ih2
  | par _ _ ih1 ih2 => exact .par ih1 ih2

lemma closedDerivable_to_derivable {E : List (BccspParTerm × BccspParTerm)} {p q : BccspParTerm}
    (h : ClosedDerivable E p q) : BccspEqDerivable E p q := by
  induction h with
  | eqInst σ hmem _ => exact .ax σ hmem
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | act _ ih => exact .act ih
  | alt _ _ ih1 ih2 => exact .alt ih1 ih2
  | par _ _ ih1 ih2 => exact .par ih1 ih2

lemma closedDerivable_isClosed {E : List (BccspParTerm × BccspParTerm)} {p q : BccspParTerm}
    (h : ClosedDerivable E p q) : IsClosedBccsp p ∧ IsClosedBccsp q := by
  induction h with
  | eqInst σ _ hσ => exact ⟨isClosed_subst hσ _, isClosed_subst hσ _⟩
  | refl hp => exact ⟨hp, hp⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | act _ ih => exact ih
  | alt _ _ ih1 ih2 => exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
  | par _ _ ih1 ih2 => exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩

/-! ### Properties of `Bisimilar` and `NestedSimPreorder` -/

lemma bisimilar_refl (p : BccspParTerm) : Bisimilar p p :=
  ⟨Eq, rfl, fun _ _ h => by subst h; exact ⟨fun u' hs => ⟨u', hs, rfl⟩, fun v' hs => ⟨v', hs, rfl⟩⟩⟩

lemma bisimilar_symm {p q : BccspParTerm} (h : Bisimilar p q) : Bisimilar q p := by
  rcases h with ⟨R, hRpq, hR⟩
  exact ⟨fun u v => R v u, hRpq, fun u v huv => ⟨(hR v u huv).2, (hR v u huv).1⟩⟩

lemma bisimilar_trans {p q r : BccspParTerm} (h1 : Bisimilar p q) (h2 : Bisimilar q r) :
    Bisimilar p r := by
  rcases h1 with ⟨R1, h1pq, hR1⟩
  rcases h2 with ⟨R2, h2qr, hR2⟩
  refine ⟨fun u w => ∃ v, R1 u v ∧ R2 v w, ⟨q, h1pq, h2qr⟩, ?_⟩
  rintro u w ⟨v, huv, hvw⟩
  constructor
  · intro u' hsu
    rcases (hR1 u v huv).1 u' hsu with ⟨v', hsv, hu'v'⟩
    rcases (hR2 v w hvw).1 v' hsv with ⟨w', hsw, hv'w'⟩
    exact ⟨w', hsw, v', hu'v', hv'w'⟩
  · intro w' hsw
    rcases (hR2 v w hvw).2 w' hsw with ⟨v', hsv, hv'w'⟩
    rcases (hR1 u v huv).2 v' hsv with ⟨u', hsu, hu'v'⟩
    exact ⟨u', hsu, v', hu'v', hv'w'⟩

lemma bisimilar_stepL {p q p' : BccspParTerm} (h : Bisimilar p q) (hs : BccspStep p p') :
    ∃ q', BccspStep q q' ∧ Bisimilar p' q' := by
  rcases h with ⟨R, hRpq, hR⟩
  rcases (hR p q hRpq).1 p' hs with ⟨q', hsq, hRp'q'⟩
  exact ⟨q', hsq, R, hRp'q', hR⟩

lemma bisimilar_stepR {p q q' : BccspParTerm} (h : Bisimilar p q) (hs : BccspStep q q') :
    ∃ p', BccspStep p p' ∧ Bisimilar p' q' := by
  rcases bisimilar_stepL (bisimilar_symm h) hs with ⟨p', hsp, hqp⟩
  exact ⟨p', hsp, bisimilar_symm hqp⟩

lemma bisimilar_of_steps {p q : BccspParTerm}
    (h1 : ∀ p', BccspStep p p' → ∃ q', BccspStep q q' ∧ Bisimilar p' q')
    (h2 : ∀ q', BccspStep q q' → ∃ p', BccspStep p p' ∧ Bisimilar p' q') :
    Bisimilar p q := by
  refine ⟨fun u v => (u = p ∧ v = q) ∨ Bisimilar u v, Or.inl ⟨rfl, rfl⟩, ?_⟩
  rintro u v (⟨rfl, rfl⟩ | hbis)
  · exact ⟨fun u' hs => by rcases h1 u' hs with ⟨v', hsv, hb⟩; exact ⟨v', hsv, Or.inr hb⟩,
           fun v' hs => by rcases h2 v' hs with ⟨u', hsu, hb⟩; exact ⟨u', hsu, Or.inr hb⟩⟩
  · exact ⟨fun u' hs => by rcases bisimilar_stepL hbis hs with ⟨v', hsv, hb⟩; exact ⟨v', hsv, Or.inr hb⟩,
           fun v' hs => by rcases bisimilar_stepR hbis hs with ⟨u', hsu, hb⟩; exact ⟨u', hsu, Or.inr hb⟩⟩

lemma bisimilar_to_nsim : ∀ n p q, Bisimilar p q → NestedSimPreorder n p q
  | 0, _, _, _ => trivial
  | n + 1, _, _, ⟨R, hRpq, hR⟩ =>
      ⟨R, hRpq, fun u v huv =>
        ⟨bisimilar_to_nsim n v u (bisimilar_symm ⟨R, huv, hR⟩), (hR u v huv).1⟩⟩

lemma bisimilar_to_nsimEquiv (n : Nat) {p q : BccspParTerm} (h : Bisimilar p q) :
    NestedSimEquiv n p q :=
  ⟨bisimilar_to_nsim n p q h, bisimilar_to_nsim n q p (bisimilar_symm h)⟩

lemma nsim_refl (n : Nat) (p : BccspParTerm) : NestedSimPreorder n p p :=
  bisimilar_to_nsim n p p (bisimilar_refl p)

lemma nsim_trans : ∀ n p q r,
    NestedSimPreorder n p q → NestedSimPreorder n q r → NestedSimPreorder n p r
  | 0, _, _, _, _, _ => trivial
  | n + 1, p, q, r, ⟨R1, h1pq, hR1⟩, ⟨R2, h2qr, hR2⟩ => by
      refine ⟨fun u w => ∃ v, R1 u v ∧ R2 v w, ⟨q, h1pq, h2qr⟩, ?_⟩
      rintro u w ⟨v, huv, hvw⟩
      refine ⟨nsim_trans n w v u (hR2 v w hvw).1 (hR1 u v huv).1, ?_⟩
      intro u' hsu
      rcases (hR1 u v huv).2 u' hsu with ⟨v', hsv, hu'v'⟩
      rcases (hR2 v w hvw).2 v' hsv with ⟨w', hsw, hv'w'⟩
      exact ⟨w', hsw, v', hu'v', hv'w'⟩

lemma nsimEquiv_refl (n : Nat) (p : BccspParTerm) : NestedSimEquiv n p p :=
  ⟨nsim_refl n p, nsim_refl n p⟩

lemma nsimEquiv_symm {n : Nat} {p q : BccspParTerm} (h : NestedSimEquiv n p q) :
    NestedSimEquiv n q p :=
  ⟨h.2, h.1⟩

lemma nsimEquiv_trans {n : Nat} {p q r : BccspParTerm}
    (h1 : NestedSimEquiv n p q) (h2 : NestedSimEquiv n q r) : NestedSimEquiv n p r :=
  ⟨nsim_trans n p q r h1.1 h2.1, nsim_trans n r q p h2.2 h1.2⟩

lemma nsim_down {n : Nat} {p q : BccspParTerm} (h : NestedSimPreorder (n + 1) p q) :
    NestedSimPreorder n q p := by
  rcases h with ⟨R, hRpq, hR⟩
  exact (hR p q hRpq).1

lemma nsim_succ_to_self : ∀ n p q, NestedSimPreorder (n + 1) p q → NestedSimPreorder n p q
  | 0, _, _, _ => trivial
  | n + 1, _, _, ⟨R, hRpq, hR⟩ =>
      ⟨R, hRpq, fun u v huv =>
        ⟨nsim_succ_to_self n v u (hR u v huv).1, (hR u v huv).2⟩⟩

lemma nsim_succ_to_equiv {n : Nat} {p q : BccspParTerm} (h : NestedSimPreorder (n + 1) p q) :
    NestedSimEquiv n p q :=
  ⟨nsim_succ_to_self n p q h, nsim_down h⟩

lemma nsim_step {n : Nat} {p q p' : BccspParTerm}
    (h : NestedSimPreorder (n + 1) p q) (hs : BccspStep p p') :
    ∃ q', BccspStep q q' ∧ NestedSimPreorder (n + 1) p' q' := by
  rcases h with ⟨R, hRpq, hR⟩
  rcases (hR p q hRpq).2 p' hs with ⟨q', hsq, hRp'q'⟩
  exact ⟨q', hsq, R, hRp'q', hR⟩

lemma nsim1_to_depth_le : ∀ d p q, depth p = d → NestedSimPreorder 1 p q → depth p ≤ depth q
  | 0, _, _, hd, _ => by omega
  | d + 1, p, q, hd, h => by
      have hp : 0 < depth p := by omega
      rcases exists_max_step hp with ⟨p', hsp, hdp'⟩
      rcases nsim_step h hsp with ⟨q', hsq, h1'⟩
      have hle := nsim1_to_depth_le d p' q' (by omega) h1'
      have hlt := step_depth_lt hsq
      omega

lemma depth_le_to_nsim1 {p q : BccspParTerm} (h : depth p ≤ depth q) :
    NestedSimPreorder 1 p q := by
  refine ⟨fun u v => depth u ≤ depth v, h, ?_⟩
  intro u v huv
  refine ⟨trivial, fun u' hsu => ?_⟩
  have hlt := step_depth_lt hsu
  have hv : 0 < depth v := by omega
  rcases exists_max_step hv with ⟨v', hsv, hdv'⟩
  exact ⟨v', hsv, by omega⟩

lemma nsim2_depth_eq {p q : BccspParTerm} (h : NestedSimPreorder 2 p q) :
    depth p = depth q := by
  have h1 := nsim1_to_depth_le (depth p) p q rfl (nsim_succ_to_self 1 p q h)
  have h2 := nsim1_to_depth_le (depth q) q p rfl (nsim_down h)
  omega

lemma nsim3_depth_eq {p q : BccspParTerm} (h : NestedSimPreorder 3 p q) :
    depth p = depth q :=
  nsim2_depth_eq (nsim_succ_to_self 2 p q h)

lemma nsim2_D1_sub {p q : BccspParTerm} (h : NestedSimPreorder 2 p q) {d : Nat} (hd : D1 p d) :
    D1 q d := by
  rcases hd with ⟨p', hsp, hdp⟩
  rcases nsim_step h hsp with ⟨q', hsq, h2'⟩
  exact ⟨q', hsq, (nsim2_depth_eq h2').symm.trans hdp⟩

lemma nsim3_D1_eq {p q : BccspParTerm} (h : NestedSimPreorder 3 p q) (d : Nat) :
    D1 p d ↔ D1 q d :=
  ⟨nsim2_D1_sub (nsim_succ_to_self 2 p q h), nsim2_D1_sub (nsim_down h)⟩

/-! ### Structural bisimulations for `0`, `||`, and `chain` -/

lemma bisimilar_depth_zero {p q : BccspParTerm} (hp : depth p = 0) (hq : depth q = 0) :
    Bisimilar p q := by
  refine ⟨fun u v => depth u = 0 ∧ depth v = 0, ⟨hp, hq⟩, ?_⟩
  rintro u v ⟨hu, hv⟩
  exact ⟨fun _ hs => False.elim (no_step_of_depth_zero hu hs),
         fun _ hs => False.elim (no_step_of_depth_zero hv hs)⟩

lemma bisimilar_par_comm (p q : BccspParTerm) : Bisimilar (.par p q) (.par q p) := by
  refine ⟨fun u v => ∃ a b, u = .par a b ∧ v = .par b a, ⟨p, q, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨a, b, rfl, rfl⟩
  constructor
  · intro u' hs
    cases hs with
    | parL h => exact ⟨.par b _, .parR h, _, b, rfl, rfl⟩
    | parR h => exact ⟨.par _ a, .parL h, a, _, rfl, rfl⟩
  · intro v' hs
    cases hs with
    | parL h => exact ⟨.par a _, .parR h, a, _, rfl, rfl⟩
    | parR h => exact ⟨.par _ b, .parL h, _, b, rfl, rfl⟩

lemma bisimilar_par_zero_left {p q : BccspParTerm} (hp : depth p = 0) :
    Bisimilar (.par p q) q := by
  refine ⟨fun u v => ∃ p0, depth p0 = 0 ∧ u = .par p0 v, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ v ⟨p0, hp0, rfl⟩
  constructor
  · intro u' hs
    cases hs with
    | parL h => exact False.elim (no_step_of_depth_zero hp0 h)
    | parR h => exact ⟨_, h, p0, hp0, rfl⟩
  · intro v' hs
    exact ⟨.par p0 v', .parR hs, p0, hp0, rfl⟩

lemma bisimilar_par_zero_right {p q : BccspParTerm} (hq : depth q = 0) :
    Bisimilar (.par p q) p :=
  bisimilar_trans (bisimilar_par_comm p q) (bisimilar_par_zero_left hq)

lemma isClosed_chain : ∀ k, IsClosedBccsp (chain k)
  | 0 => trivial
  | k + 1 => isClosed_chain k

lemma depth_chain : ∀ k, depth (chain k) = k
  | 0 => rfl
  | k + 1 => by simp [chain, depth, depth_chain k]

lemma step_chain_succ_iff (k : Nat) (p' : BccspParTerm) :
    BccspStep (chain (k + 1)) p' ↔ p' = chain k := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .act (chain k)

/-! ### Determinism (`Det`) and hereditary lemmas -/

/-- A term `p` is deterministic if `p <=_{2S} a^{depth p}.0`. -/
def Det (p : BccspParTerm) : Prop :=
  NestedSimPreorder 2 p (chain (depth p))

lemma det_of_nsim2_chain {p : BccspParTerm} {M : Nat}
    (h : NestedSimPreorder 2 p (chain M)) : Det p := by
  have hd := nsim2_depth_eq h
  rw [depth_chain] at hd
  rw [Det, hd]
  exact h

lemma det_of_depth_zero {p : BccspParTerm} (hd : depth p = 0) : Det p := by
  rw [Det, hd]
  exact bisimilar_to_nsim 2 p .zero (bisimilar_depth_zero hd rfl)

lemma det_step {p p' : BccspParTerm} (hd : Det p) (hs : BccspStep p p') :
    Det p' ∧ depth p' = depth p - 1 := by
  have hpos : 0 < depth p := by
    have := step_depth_lt hs
    omega
  cases hdp : depth p with
  | zero => omega
  | succ k =>
      have h2 : NestedSimPreorder 2 p (chain (k + 1)) := by
        rw [← hdp]
        exact hd
      rcases nsim_step h2 hs with ⟨q', hsq, h2'⟩
      rw [step_chain_succ_iff] at hsq
      subst hsq
      have hdp' := nsim2_depth_eq h2'
      rw [depth_chain] at hdp'
      exact ⟨det_of_nsim2_chain h2', by omega⟩

lemma det_D1_unique {p : BccspParTerm} (hd : Det p) {d : Nat} (h : D1 p d) :
    d = depth p - 1 := by
  rcases h with ⟨p', hsp, hdp'⟩
  have := (det_step hd hsp).2
  omega

lemma det_to_bisimilar_chain {p : BccspParTerm} (hd : Det p) :
    Bisimilar p (chain (depth p)) := by
  refine ⟨fun u v => Det u ∧ v = chain (depth u), ⟨hd, rfl⟩, ?_⟩
  rintro u _ ⟨hdu, rfl⟩
  constructor
  · intro u' hsu
    rcases det_step hdu hsu with ⟨hdu', hdep⟩
    have hpos : 0 < depth u := by have := step_depth_lt hsu; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    refine ⟨chain k, ?_, hdu', ?_⟩
    · rw [hk]; exact .act (chain k)
    · have : depth u' = k := by omega
      rw [this]
  · intro v' hsv
    cases hdu_eq : depth u with
    | zero =>
        rw [hdu_eq] at hsv
        exact False.elim (no_step_of_depth_zero rfl hsv)
    | succ k =>
        rw [hdu_eq, step_chain_succ_iff] at hsv
        subst hsv
        rcases exists_max_step (p := u) (by omega) with ⟨u', hsu, hdep⟩
        rcases det_step hdu hsu with ⟨hdu', _⟩
        refine ⟨u', hsu, hdu', ?_⟩
        have : depth u' = k := by omega
        rw [this]

lemma det_of_bisimilar {p q : BccspParTerm} (hb : Bisimilar p q) (hd : Det p) : Det q := by
  have h2pq : NestedSimPreorder 2 q p := bisimilar_to_nsim 2 q p (bisimilar_symm hb)
  have h2qc : NestedSimPreorder 2 q (chain (depth p)) := nsim_trans 2 q p (chain (depth p)) h2pq hd
  exact det_of_nsim2_chain h2qc

lemma det_of_depth_le_one {p : BccspParTerm} (hd : depth p ≤ 1) : Det p := by
  by_cases h0 : depth p = 0
  · exact det_of_depth_zero h0
  · have h1 : depth p = 1 := by omega
    rw [Det, h1]
    refine ⟨fun u v => (u = p ∧ v = chain 1) ∨ (depth u = 0 ∧ v = .zero), Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | ⟨hu0, rfl⟩)
    · refine ⟨depth_le_to_nsim1 (by simp [chain, depth]; omega), ?_⟩
      intro u' hsu
      have hlt := step_depth_lt hsu
      exact ⟨.zero, .act .zero, Or.inr ⟨by omega, rfl⟩⟩
    · exact ⟨depth_le_to_nsim1 (by simp [depth]),
             fun _ hsu => False.elim (no_step_of_depth_zero hu0 hsu)⟩

lemma det_act {p : BccspParTerm} (hd : Det (.act p)) : Det p :=
  (det_step hd (.act p)).1

lemma det_alt_left {p q : BccspParTerm} (hd : Det (.alt p q)) : Det p := by
  by_cases hp0 : depth p = 0
  · exact det_of_depth_zero hp0
  · have hpos : 0 < depth p := by omega
    rcases exists_max_step hpos with ⟨p0, hsp0, hdp0⟩
    have hstep0 := (det_step hd (.altL hsp0)).2
    have hmax : depth p = depth (.alt p q) := by
      simp only [depth] at hstep0 ⊢
      omega
    refine ⟨fun u v => (u = p ∧ v = chain (depth p)) ∨ (Det u ∧ v = chain (depth u)),
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | ⟨hdu, rfl⟩)
    · refine ⟨depth_le_to_nsim1 (by rw [depth_chain]; exact Nat.le_refl _), ?_⟩
      intro u' hsu
      rcases det_step hd (.altL hsu) with ⟨hdu', hdep⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      refine ⟨chain k, ?_, Or.inr ⟨hdu', ?_⟩⟩
      · rw [hk]; exact .act (chain k)
      · have : depth u' = k := by omega
        rw [this]
    · refine ⟨depth_le_to_nsim1 (by rw [depth_chain]; exact Nat.le_refl _), ?_⟩
      intro u' hsu
      rcases det_step hdu hsu with ⟨hdu', hdep⟩
      have hupos : 0 < depth u := by have := step_depth_lt hsu; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hupos)
      refine ⟨chain k, ?_, Or.inr ⟨hdu', ?_⟩⟩
      · rw [hk]; exact .act (chain k)
      · have : depth u' = k := by omega
        rw [this]

lemma det_alt_right {p q : BccspParTerm} (hd : Det (.alt p q)) : Det q := by
  have hb : Bisimilar (.alt p q) (.alt q p) := by
    refine bisimilar_of_steps ?_ ?_
    · intro u' hs
      cases hs with
      | altL h => exact ⟨u', .altR h, bisimilar_refl u'⟩
      | altR h => exact ⟨u', .altL h, bisimilar_refl u'⟩
    · intro v' hs
      cases hs with
      | altL h => exact ⟨v', .altR h, bisimilar_refl v'⟩
      | altR h => exact ⟨v', .altL h, bisimilar_refl v'⟩
  exact det_alt_left (det_of_bisimilar hb hd)

lemma det_par_right_aux : ∀ d p q, depth p = d → Det (.par p q) → Det q
  | 0, p, q, hp0, hd =>
      det_of_bisimilar (bisimilar_par_zero_left hp0) hd
  | d + 1, p, q, hpd, hd => by
      rcases exists_max_step (p := p) (by omega) with ⟨p', hsp, hdp'⟩
      have hd' : Det (.par p' q) := (det_step hd (.parL hsp)).1
      exact det_par_right_aux d p' q (by omega) hd'

lemma det_par_right {p q : BccspParTerm} (hd : Det (.par p q)) : Det q :=
  det_par_right_aux (depth p) p q rfl hd

lemma det_par_left {p q : BccspParTerm} (hd : Det (.par p q)) : Det p :=
  det_par_right (det_of_bisimilar (bisimilar_par_comm p q) hd)

lemma bisimilar_par_det {p q : BccspParTerm} (hp : Det p) (hq : Det q) :
    Bisimilar (.par p q) (chain (depth p + depth q)) := by
  refine ⟨fun u v => ∃ a b, u = .par a b ∧ Det a ∧ Det b ∧ v = chain (depth a + depth b),
          ⟨p, q, rfl, hp, hq, rfl⟩, ?_⟩
  rintro _ _ ⟨a, b, rfl, hda, hdb, rfl⟩
  constructor
  · intro u' hs
    cases hs with
    | parL h =>
        rename_i a'
        rcases det_step hda h with ⟨hda', hdep⟩
        have hpos : 0 < depth a := by have := step_depth_lt h; omega
        have heq : depth a + depth b = (depth a' + depth b) + 1 := by omega
        refine ⟨chain (depth a' + depth b), ?_, a', b, rfl, hda', hdb, rfl⟩
        rw [heq]; exact .act _
    | parR h =>
        rename_i b'
        rcases det_step hdb h with ⟨hdb', hdep⟩
        have hpos : 0 < depth b := by have := step_depth_lt h; omega
        have heq : depth a + depth b = (depth a + depth b') + 1 := by omega
        refine ⟨chain (depth a + depth b'), ?_, a, b', rfl, hda, hdb', rfl⟩
        rw [heq]; exact .act _
  · intro v' hs
    by_cases ha : 0 < depth a
    · rcases exists_max_step ha with ⟨a', hsa, hdep⟩
      rcases det_step hda hsa with ⟨hda', _⟩
      have heq : depth a + depth b = (depth a' + depth b) + 1 := by omega
      rw [heq, step_chain_succ_iff] at hs
      subst hs
      exact ⟨.par a' b, .parL hsa, a', b, rfl, hda', hdb, rfl⟩
    · by_cases hb : 0 < depth b
      · rcases exists_max_step hb with ⟨b', hsb, hdep⟩
        rcases det_step hdb hsb with ⟨hdb', _⟩
        have heq : depth a + depth b = (depth a + depth b') + 1 := by omega
        rw [heq, step_chain_succ_iff] at hs
        subst hs
        exact ⟨.par a b', .parR hsb, a, b', rfl, hda, hdb', rfl⟩
      · have h0 : depth a + depth b = 0 := by omega
        rw [h0] at hs
        exact False.elim (no_step_of_depth_zero rfl hs)

lemma det_par_intro {p q : BccspParTerm} (hp : Det p) (hq : Det q) : Det (.par p q) := by
  rw [Det, depth]
  exact bisimilar_to_nsim 2 (.par p q) (chain (depth p + depth q)) (bisimilar_par_det hp hq)

lemma det_of_varIn {σ : Nat → BccspParTerm} {z : Nat} :
    ∀ t, Det (substBccsp σ t) → varIn z t = true → Det (σ z)
  | .zero, _, h => by simp [varIn] at h
  | .var y, hd, h => by
      simp [varIn] at h
      subst h
      exact hd
  | .act p, hd, h => det_of_varIn p (det_act hd) h
  | .alt p q, hd, h => by
      simp only [varIn, Bool.or_eq_true] at h
      rcases h with hp | hq
      · exact det_of_varIn p (det_alt_left hd) hp
      · exact det_of_varIn q (det_alt_right hd) hq
  | .par p q, hd, h => by
      simp only [varIn, Bool.or_eq_true] at h
      rcases h with hp | hq
      · exact det_of_varIn p (det_par_left hd) hp
      · exact det_of_varIn q (det_par_right hd) hq

/-! ### Covering `D1` under zero-masking substitutions when `Det (σ t)` holds -/

lemma det_cover_D1 {σ σ' : Nat → BccspParTerm}
    (hmask : ∀ x, σ' x = σ x ∨ σ' x = .zero) :
    ∀ t, Det (substBccsp σ t) →
      ∃ L : List Nat, L.length ≤ size t ∧ ∀ d, D1 (substBccsp σ' t) d → d ∈ L
  | .zero, _ => ⟨[], by simp [size], fun _ ⟨_, hs, _⟩ => by cases hs⟩
  | .var x, hd => by
      simp only [substBccsp] at hd
      rcases hmask x with heq | hzero
      · refine ⟨[depth (σ x) - 1], by simp [size], fun d hD => ?_⟩
        simp only [substBccsp, heq] at hD
        have := det_D1_unique hd hD
        simp [this]
      · refine ⟨[], by simp [size], fun _ ⟨_, hs, _⟩ => ?_⟩
        simp only [substBccsp, hzero] at hs
        cases hs
  | .act p, _ => by
      refine ⟨[depth (substBccsp σ' p)], by simp [size], fun d ⟨q', hs, hq'⟩ => ?_⟩
      cases hs
      simp [hq']
  | .alt p q, hd => by
      rcases det_cover_D1 hmask p (det_alt_left hd) with ⟨L1, hlen1, hcov1⟩
      rcases det_cover_D1 hmask q (det_alt_right hd) with ⟨L2, hlen2, hcov2⟩
      refine ⟨L1 ++ L2, ?_, fun d ⟨u', hs, hdu'⟩ => ?_⟩
      · simp [size]; omega
      · cases hs with
        | altL h => exact List.mem_append.mpr (Or.inl (hcov1 d ⟨u', h, hdu'⟩))
        | altR h => exact List.mem_append.mpr (Or.inr (hcov2 d ⟨u', h, hdu'⟩))
  | .par p q, hd => by
      rcases det_cover_D1 hmask p (det_par_left hd) with ⟨L1, hlen1, hcov1⟩
      rcases det_cover_D1 hmask q (det_par_right hd) with ⟨L2, hlen2, hcov2⟩
      refine ⟨L1.map (· + depth (substBccsp σ' q)) ++ L2.map (depth (substBccsp σ' p) + ·),
              ?_, fun d ⟨u', hs, hdu'⟩ => ?_⟩
      · simp [size]; omega
      · cases hs with
        | parL h =>
            rename_i p'
            simp only [depth] at hdu'
            have hm : depth p' ∈ L1 := hcov1 (depth p') ⟨p', h, rfl⟩
            exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨depth p', hm, hdu'⟩))
        | parR h =>
            rename_i q'
            simp only [depth] at hdu'
            have hm : depth q' ∈ L2 := hcov2 (depth q') ⟨q', h, rfl⟩
            exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨depth q', hm, hdu'⟩))

/-! ### The sparse even-depth witness family `LHS_N` and `RHS_N` -/

/-- Sum of even chains `a^2 + a^4 + ... + a^{2N}`. -/
def psi : Nat → BccspParTerm
  | 0 => .zero
  | n + 1 => .alt (chain (2 * (n + 1))) (psi n)

/-- Sum of odd chains `a^3 + a^5 + ... + a^{2N+1}`. -/
def oddChains : Nat → BccspParTerm
  | 0 => .zero
  | n + 1 => .alt (chain (2 * (n + 1) + 1)) (oddChains n)

/-- Witness LHS: `a.0 || Psi_N`. -/
def lhsTerm (N : Nat) : BccspParTerm :=
  .par (.act .zero) (psi N)

/-- Witness RHS: `a.Psi_N + (a^3 + a^5 + ... + a^{2N+1})`. -/
def rhsTerm (N : Nat) : BccspParTerm :=
  .alt (.act (psi N)) (oddChains N)

lemma isClosed_psi : ∀ N, IsClosedBccsp (psi N)
  | 0 => trivial
  | n + 1 => ⟨isClosed_chain _, isClosed_psi n⟩

lemma isClosed_oddChains : ∀ N, IsClosedBccsp (oddChains N)
  | 0 => trivial
  | n + 1 => ⟨isClosed_chain _, isClosed_oddChains n⟩

lemma isClosed_lhsTerm (N : Nat) : IsClosedBccsp (lhsTerm N) :=
  ⟨trivial, isClosed_psi N⟩

lemma isClosed_rhsTerm (N : Nat) : IsClosedBccsp (rhsTerm N) :=
  ⟨isClosed_psi N, isClosed_oddChains N⟩

lemma depth_psi : ∀ N, depth (psi N) = 2 * N
  | 0 => rfl
  | n + 1 => by
      simp only [psi, depth, depth_chain, depth_psi n]
      omega

lemma depth_lhsTerm (N : Nat) : depth (lhsTerm N) = 2 * N + 1 := by
  simp [lhsTerm, depth, depth_psi]
  omega

lemma step_psi_iff : ∀ N q, BccspStep (psi N) q ↔ ∃ j, 1 ≤ j ∧ j ≤ N ∧ q = chain (2 * j - 1)
  | 0, q => by
      constructor
      · intro h; cases h
      · rintro ⟨j, hj1, hj0, _⟩; omega
  | n + 1, q => by
      constructor
      · intro h
        cases h with
        | altL h1 =>
            have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
            rw [heq, step_chain_succ_iff] at h1
            exact ⟨n + 1, by omega, by omega, h1⟩
        | altR h2 =>
            rcases (step_psi_iff n q).mp h2 with ⟨j, hj1, hjn, rfl⟩
            exact ⟨j, hj1, by omega, rfl⟩
      · rintro ⟨j, hj1, hjn, rfl⟩
        by_cases hj : j = n + 1
        · subst hj
          apply BccspStep.altL
          have heq : 2 * (n + 1) = (2 * (n + 1) - 1) + 1 := by omega
          rw [heq]
          exact .act _
        · exact .altR ((step_psi_iff n _).mpr ⟨j, hj1, by omega, rfl⟩)

lemma step_oddChains_iff : ∀ N q,
    BccspStep (oddChains N) q ↔ ∃ j, 1 ≤ j ∧ j ≤ N ∧ q = chain (2 * j)
  | 0, q => by
      constructor
      · intro h; cases h
      · rintro ⟨j, hj1, hj0, _⟩; omega
  | n + 1, q => by
      constructor
      · intro h
        cases h with
        | altL h1 =>
            rw [step_chain_succ_iff] at h1
            exact ⟨n + 1, by omega, by omega, h1⟩
        | altR h2 =>
            rcases (step_oddChains_iff n q).mp h2 with ⟨j, hj1, hjn, rfl⟩
            exact ⟨j, hj1, by omega, rfl⟩
      · rintro ⟨j, hj1, hjn, rfl⟩
        by_cases hj : j = n + 1
        · subst hj
          exact .altL (.act _)
        · exact .altR ((step_oddChains_iff n _).mpr ⟨j, hj1, by omega, rfl⟩)

lemma step_lhs_iff (N : Nat) (q : BccspParTerm) :
    BccspStep (lhsTerm N) q ↔
      q = .par .zero (psi N) ∨
      ∃ j, 1 ≤ j ∧ j ≤ N ∧ q = .par (.act .zero) (chain (2 * j - 1)) := by
  constructor
  · intro h
    cases h with
    | parL h1 => cases h1; exact Or.inl rfl
    | parR h2 =>
        rcases (step_psi_iff N _).mp h2 with ⟨j, hj1, hjN, rfl⟩
        exact Or.inr ⟨j, hj1, hjN, rfl⟩
  · rintro (rfl | ⟨j, hj1, hjN, rfl⟩)
    · exact .parL (.act .zero)
    · exact .parR ((step_psi_iff N _).mpr ⟨j, hj1, hjN, rfl⟩)

lemma step_rhs_iff (N : Nat) (q : BccspParTerm) :
    BccspStep (rhsTerm N) q ↔
      q = psi N ∨ ∃ j, 1 ≤ j ∧ j ≤ N ∧ q = chain (2 * j) := by
  constructor
  · intro h
    cases h with
    | altL h1 => cases h1; exact Or.inl rfl
    | altR h2 => exact Or.inr ((step_oddChains_iff N q).mp h2)
  · rintro (rfl | h)
    · exact .altL (.act _)
    · exact .altR ((step_oddChains_iff N q).mpr h)

lemma bisimilar_par_act_chain {j : Nat} (hj : 1 ≤ j) :
    Bisimilar (.par (.act .zero) (chain (2 * j - 1))) (chain (2 * j)) := by
  have hd1 : Det (.act .zero) := det_of_depth_le_one (by simp [depth])
  have hd2 : Det (chain (2 * j - 1)) := det_of_nsim2_chain (nsim_refl 2 _)
  have hb := bisimilar_par_det hd1 hd2
  have heq : depth (.act .zero) + depth (chain (2 * j - 1)) = 2 * j := by
    simp [depth, depth_chain]; omega
  rw [heq] at hb
  exact hb

lemma bisimilar_lhs_rhs (N : Nat) : Bisimilar (lhsTerm N) (rhsTerm N) := by
  refine bisimilar_of_steps ?_ ?_
  · intro u' hs
    rcases (step_lhs_iff N u').mp hs with rfl | ⟨j, hj1, hjN, rfl⟩
    · exact ⟨psi N, (step_rhs_iff N _).mpr (Or.inl rfl), bisimilar_par_zero_left rfl⟩
    · exact ⟨chain (2 * j), (step_rhs_iff N _).mpr (Or.inr ⟨j, hj1, hjN, rfl⟩),
             bisimilar_par_act_chain hj1⟩
  · intro v' hs
    rcases (step_rhs_iff N v').mp hs with rfl | ⟨j, hj1, hjN, rfl⟩
    · exact ⟨.par .zero (psi N), (step_lhs_iff N _).mpr (Or.inl rfl),
             bisimilar_par_zero_left rfl⟩
    · exact ⟨.par (.act .zero) (chain (2 * j - 1)),
             (step_lhs_iff N _).mpr (Or.inr ⟨j, hj1, hjN, rfl⟩),
             bisimilar_par_act_chain hj1⟩

lemma D1_lhsTerm_even {N j : Nat} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    D1 (lhsTerm N) (2 * j) := by
  refine ⟨.par (.act .zero) (chain (2 * j - 1)),
          (step_lhs_iff N _).mpr (Or.inr ⟨j, hj1, hjN, rfl⟩), ?_⟩
  simp [depth, depth_chain]
  omega

/-! ### `SubLhs`, `SubPsi`, `Dichotomy`, and `Rigidity` -/

/-- Every 1-step derivative of `s` is 3-nested-simulated by some 1-step derivative of `LHS_N`. -/
def SubLhs (N : Nat) (s : BccspParTerm) : Prop :=
  ∀ s', BccspStep s s' → ∃ w, BccspStep (lhsTerm N) w ∧ NestedSimPreorder 3 s' w

/-- Every 1-step derivative of `p` is deterministic of odd depth. -/
def SubPsi (p : BccspParTerm) : Prop :=
  ∀ p', BccspStep p p' → Det p' ∧ depth p' % 2 = 1

lemma subLhs_of_nsim3 {N : Nat} {s : BccspParTerm}
    (h : NestedSimPreorder 3 s (lhsTerm N)) : SubLhs N s :=
  fun _ hs => nsim_step h hs

lemma subLhs_of_nsim3_left {N : Nat} {s t : BccspParTerm}
    (hst : NestedSimPreorder 3 s t) (ht : SubLhs N t) : SubLhs N s := by
  intro s' hss'
  rcases nsim_step hst hss' with ⟨t', htt', h3⟩
  rcases ht t' htt' with ⟨w, hlw, h3w⟩
  exact ⟨w, hlw, nsim_trans 3 s' t' w h3 h3w⟩

lemma subLhs_alt_iff {N : Nat} {p q : BccspParTerm} :
    SubLhs N (.alt p q) ↔ SubLhs N p ∧ SubLhs N q := by
  constructor
  · intro h
    exact ⟨fun p' hs => h p' (.altL hs), fun q' hs => h q' (.altR hs)⟩
  · rintro ⟨hp, hq⟩ s' hs
    cases hs with
    | altL h => exact hp s' h
    | altR h => exact hq s' h

lemma subLhs_par_zero_left {N : Nat} {p q : BccspParTerm} (hp : depth p = 0)
    (h : SubLhs N (.par p q)) : SubLhs N q :=
  subLhs_of_nsim3_left (bisimilar_to_nsim 3 q (.par p q) (bisimilar_symm (bisimilar_par_zero_left hp))) h

lemma subLhs_par_zero_right {N : Nat} {p q : BccspParTerm} (hq : depth q = 0)
    (h : SubLhs N (.par p q)) : SubLhs N p :=
  subLhs_of_nsim3_left (bisimilar_to_nsim 3 p (.par p q) (bisimilar_symm (bisimilar_par_zero_right hq))) h

lemma subLhs_step_cases {N : Nat} {s s' : BccspParTerm}
    (h : SubLhs N s) (hs : BccspStep s s') :
    (NestedSimEquiv 2 s' (psi N) ∧ depth s' = 2 * N) ∨
    (Det s' ∧ ∃ j, 1 ≤ j ∧ j ≤ N ∧ depth s' = 2 * j) := by
  rcases h s' hs with ⟨w, hlw, h3⟩
  have h2 : NestedSimEquiv 2 s' w := nsim_succ_to_equiv h3
  rcases (step_lhs_iff N w).mp hlw with rfl | ⟨j, hj1, hjN, rfl⟩
  · have hb := bisimilar_to_nsimEquiv 2 (bisimilar_par_zero_left (p := .zero) (q := psi N) rfl)
    have h2p := nsimEquiv_trans h2 hb
    have hdp := nsim2_depth_eq h2p.1
    rw [depth_psi] at hdp
    exact Or.inl ⟨h2p, hdp⟩
  · have hb := bisimilar_to_nsimEquiv 2 (bisimilar_par_act_chain hj1)
    have h2c := nsimEquiv_trans h2 hb
    have hdp := nsim2_depth_eq h2c.1
    rw [depth_chain] at hdp
    exact Or.inr ⟨det_of_nsim2_chain h2c.1, j, hj1, hjN, hdp⟩

lemma subLhs_depth_le {N : Nat} {s : BccspParTerm} (h : SubLhs N s) :
    depth s ≤ 2 * N + 1 := by
  by_cases h0 : depth s = 0
  · omega
  · rcases exists_max_step (p := s) (by omega) with ⟨s', hs, hds'⟩
    rcases subLhs_step_cases h hs with ⟨_, hdp⟩ | ⟨_, j, _, hjN, hdp⟩
    · omega
    · omega

lemma subLhs_step_even {N : Nat} {s s' : BccspParTerm}
    (h : SubLhs N s) (hs : BccspStep s s') : depth s' % 2 = 0 := by
  rcases subLhs_step_cases h hs with ⟨_, hdp⟩ | ⟨_, j, _, _, hdp⟩ <;> omega

lemma subLhs_step_det_of_lt {N : Nat} {s s' : BccspParTerm}
    (h : SubLhs N s) (hs : BccspStep s s') (hlt : depth s' < 2 * N) : Det s' := by
  rcases subLhs_step_cases h hs with ⟨_, hdp⟩ | ⟨hdet, _⟩
  · omega
  · exact hdet

lemma subPsi_of_nsim2_psi {N : Nat} {p : BccspParTerm}
    (h : NestedSimPreorder 2 p (psi N)) : SubPsi p := by
  intro p' hsp
  rcases nsim_step h hsp with ⟨w, hpw, h2⟩
  rcases (step_psi_iff N w).mp hpw with ⟨j, hj1, _, rfl⟩
  have hdp := nsim2_depth_eq h2
  rw [depth_chain] at hdp
  exact ⟨det_of_nsim2_chain h2, by omega⟩

lemma psi_step_matched_bisimilar {N j : Nat} {q : BccspParTerm}
    (hq : NestedSimEquiv 2 q (psi N)) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    ∃ q', BccspStep q q' ∧ Bisimilar (chain (2 * j - 1)) q' := by
  have hstep : BccspStep (psi N) (chain (2 * j - 1)) :=
    (step_psi_iff N _).mpr ⟨j, hj1, hjN, rfl⟩
  rcases nsim_step hq.2 hstep with ⟨q', hsq, hc2q'⟩
  have hdetq' : Det q' := (subPsi_of_nsim2_psi hq.1 q' hsq).1
  have hdp : depth q' = 2 * j - 1 := by
    have := nsim2_depth_eq hc2q'
    rw [depth_chain] at this
    exact this.symm
  have hb := det_to_bisimilar_chain hdetq'
  rw [hdp] at hb
  exact ⟨q', hsq, bisimilar_symm hb⟩

lemma psi_nsim3_of_nsim2_equiv {N : Nat} {q : BccspParTerm}
    (hq : NestedSimEquiv 2 q (psi N)) : NestedSimPreorder 3 (psi N) q := by
  refine ⟨fun u v => (u = psi N ∧ v = q) ∨ Bisimilar u v, Or.inl ⟨rfl, rfl⟩, ?_⟩
  rintro u v (⟨rfl, rfl⟩ | hb)
  · refine ⟨hq.1, ?_⟩
    intro u' hsu
    rcases (step_psi_iff N u').mp hsu with ⟨j, hj1, hjN, rfl⟩
    rcases psi_step_matched_bisimilar hq hj1 hjN with ⟨q', hsq, hbis⟩
    exact ⟨q', hsq, Or.inr hbis⟩
  · exact ⟨bisimilar_to_nsim 2 v u (bisimilar_symm hb),
           fun u' hsu => by
             rcases bisimilar_stepL hb hsu with ⟨v', hsv, hb'⟩
             exact ⟨v', hsv, Or.inr hb'⟩⟩

lemma par_nsim3_lhs_of_depth1_psi {N : Nat} {p q : BccspParTerm}
    (hsub : SubLhs N (.par p q)) (hp1 : depth p = 1) (hq : NestedSimEquiv 2 q (psi N)) :
    NestedSimEquiv 3 (.par p q) (lhsTerm N) := by
  have hdq : depth q = 2 * N := by
    have := nsim2_depth_eq hq.1
    rw [depth_psi] at this
    exact this
  have hdpar : depth (.par p q) = 2 * N + 1 := by simp [depth, hp1, hdq]; omega
  have h2_pq_lhs : NestedSimPreorder 2 (.par p q) (lhsTerm N) := by
    refine ⟨fun u v => (u = .par p q ∧ v = lhsTerm N) ∨ NestedSimPreorder 2 u v,
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | h2)
    · refine ⟨depth_le_to_nsim1 (by rw [depth_lhsTerm, hdpar]; exact Nat.le_refl _), ?_⟩
      intro u' hsu
      rcases hsub u' hsu with ⟨w, hlw, h3⟩
      exact ⟨w, hlw, Or.inr (nsim_succ_to_self 2 u' w h3)⟩
    · refine ⟨nsim_down h2, ?_⟩
      intro u' hsu
      rcases nsim_step h2 hsu with ⟨v', hsv, h2'⟩
      exact ⟨v', hsv, Or.inr h2'⟩
  have h_lhs_step : ∀ u', BccspStep (lhsTerm N) u' →
      ∃ v', BccspStep (.par p q) v' ∧ NestedSimPreorder 3 u' v' := by
    intro u' hsu
    rcases (step_lhs_iff N u').mp hsu with rfl | ⟨j, hj1, hjN, rfl⟩
    · rcases exists_max_step (p := p) (by omega) with ⟨p', hsp, hdp'⟩
      have hp'0 : depth p' = 0 := by omega
      have h3a : NestedSimPreorder 3 (.par .zero (psi N)) (psi N) :=
        bisimilar_to_nsim 3 _ _ (bisimilar_par_zero_left rfl)
      have h3b : NestedSimPreorder 3 (psi N) q := psi_nsim3_of_nsim2_equiv hq
      have h3c : NestedSimPreorder 3 q (.par p' q) :=
        bisimilar_to_nsim 3 _ _ (bisimilar_symm (bisimilar_par_zero_left hp'0))
      exact ⟨.par p' q, .parL hsp, nsim_trans 3 _ _ _ (nsim_trans 3 _ _ _ h3a h3b) h3c⟩
    · rcases psi_step_matched_bisimilar hq hj1 hjN with ⟨q', hsq, hbis⟩
      have hdetp : Det p := det_of_depth_le_one (by omega)
      have hdetq' : Det q' := det_of_bisimilar hbis (det_of_nsim2_chain (nsim_refl 2 _))
      have hdq' : depth q' = 2 * j - 1 := by
        have := nsim2_depth_eq (bisimilar_to_nsim 2 _ _ hbis)
        rw [depth_chain] at this
        exact this.symm
      have hb1 : Bisimilar (.par (.act .zero) (chain (2 * j - 1))) (chain (2 * j)) :=
        bisimilar_par_act_chain hj1
      have hb2 : Bisimilar (.par p q') (chain (2 * j)) := by
        have hb := bisimilar_par_det hdetp hdetq'
        have heq : depth p + depth q' = 2 * j := by omega
        rw [heq] at hb
        exact hb
      exact ⟨.par p q', .parR hsq,
             bisimilar_to_nsim 3 _ _ (bisimilar_trans hb1 (bisimilar_symm hb2))⟩
  have h2_lhs_pq : NestedSimPreorder 2 (lhsTerm N) (.par p q) := by
    refine ⟨fun u v => (u = lhsTerm N ∧ v = .par p q) ∨ NestedSimPreorder 2 u v,
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | h2)
    · refine ⟨depth_le_to_nsim1 (by rw [depth_lhsTerm, hdpar]; exact Nat.le_refl _), ?_⟩
      intro u' hsu
      rcases h_lhs_step u' hsu with ⟨v', hsv, h3⟩
      exact ⟨v', hsv, Or.inr (nsim_succ_to_self 2 u' v' h3)⟩
    · refine ⟨nsim_down h2, ?_⟩
      intro u' hsu
      rcases nsim_step h2 hsu with ⟨v', hsv, h2'⟩
      exact ⟨v', hsv, Or.inr h2'⟩
  constructor
  · refine ⟨fun u v => (u = .par p q ∧ v = lhsTerm N) ∨ NestedSimPreorder 3 u v,
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | h3)
    · refine ⟨h2_lhs_pq, ?_⟩
      intro u' hsu
      rcases hsub u' hsu with ⟨w, hlw, h3'⟩
      exact ⟨w, hlw, Or.inr h3'⟩
    · refine ⟨nsim_down h3, ?_⟩
      intro u' hsu
      rcases nsim_step h3 hsu with ⟨v', hsv, h3'⟩
      exact ⟨v', hsv, Or.inr h3'⟩
  · refine ⟨fun u v => (u = lhsTerm N ∧ v = .par p q) ∨ NestedSimPreorder 3 u v,
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | h3)
    · refine ⟨h2_pq_lhs, ?_⟩
      intro u' hsu
      rcases h_lhs_step u' hsu with ⟨v', hsv, h3'⟩
      exact ⟨v', hsv, Or.inr h3'⟩
    · refine ⟨nsim_down h3, ?_⟩
      intro u' hsu
      rcases nsim_step h3 hsu with ⟨v', hsv, h3'⟩
      exact ⟨v', hsv, Or.inr h3'⟩

lemma par_det_of_depth_ge_two {N : Nat} {p q : BccspParTerm}
    (hsub : SubLhs N (.par p q)) (hp2 : 2 ≤ depth p) : Det q := by
  rcases exists_max_step (p := p) (by omega) with ⟨p', hsp, hdp'⟩
  rcases subLhs_step_cases hsub (.parL hsp) with ⟨h2psi, _⟩ | ⟨hdet, _⟩
  · rcases exists_max_step (p := p') (by omega) with ⟨p'', hsp', _⟩
    have hdet2 : Det (.par p'' q) := (subPsi_of_nsim2_psi h2psi.1 (.par p'' q) (.parL hsp')).1
    exact det_par_right hdet2
  · exact det_par_right hdet

/-- Dichotomy: a non-degenerate parallel composition under `LHS_N` is either
`3`-nested-simulation equivalent to `LHS_N`, or completely deterministic. -/
lemma dichotomy_par {N : Nat} {p q : BccspParTerm}
    (hp : 1 ≤ depth p) (hq : 1 ≤ depth q)
    (hsub : SubLhs N (.par p q))
    (hneq : ¬ NestedSimEquiv 3 (.par p q) (lhsTerm N)) :
    Det (.par p q) := by
  have hdle : depth p + depth q ≤ 2 * N + 1 := by
    have := subLhs_depth_le hsub
    simpa [depth] using this
  by_cases hlt : depth p + depth q ≤ 2 * N
  · rcases exists_max_step (p := p) (by omega) with ⟨p', hsp, hdp'⟩
    have hdetq : Det q :=
      det_par_right (subLhs_step_det_of_lt hsub (.parL hsp) (by simp [depth]; omega))
    rcases exists_max_step (p := q) (by omega) with ⟨q', hsq, hdq'⟩
    have hdetp : Det p :=
      det_par_left (subLhs_step_det_of_lt hsub (.parR hsq) (by simp [depth]; omega))
    exact det_par_intro hdetp hdetq
  · have hsum : depth p + depth q = 2 * N + 1 := by omega
    by_cases hp1 : depth p = 1
    · rcases exists_max_step (p := p) (by omega) with ⟨p', hsp, hdp'⟩
      have hp'0 : depth p' = 0 := by omega
      rcases subLhs_step_cases hsub (.parL hsp) with ⟨h2psi, _⟩ | ⟨hdet, _⟩
      · have hqpsi : NestedSimEquiv 2 q (psi N) :=
          nsimEquiv_trans
            (bisimilar_to_nsimEquiv 2 (bisimilar_symm (bisimilar_par_zero_left hp'0)))
            h2psi
        exact False.elim (hneq (par_nsim3_lhs_of_depth1_psi hsub hp1 hqpsi))
      · exact det_par_intro (det_of_depth_le_one (by omega)) (det_par_right hdet)
    · by_cases hq1 : depth q = 1
      · have hsub' : SubLhs N (.par q p) :=
          subLhs_of_nsim3_left (bisimilar_to_nsim 3 _ _ (bisimilar_par_comm q p)) hsub
        rcases exists_max_step (p := q) (by omega) with ⟨q', hsq, hdq'⟩
        have hq'0 : depth q' = 0 := by omega
        rcases subLhs_step_cases hsub' (.parL hsq) with ⟨h2psi, _⟩ | ⟨hdet, _⟩
        · have hppsi : NestedSimEquiv 2 p (psi N) :=
            nsimEquiv_trans
              (bisimilar_to_nsimEquiv 2 (bisimilar_symm (bisimilar_par_zero_left hq'0)))
              h2psi
          have h3qp := par_nsim3_lhs_of_depth1_psi hsub' hq1 hppsi
          have h3pq := nsimEquiv_trans (bisimilar_to_nsimEquiv 3 (bisimilar_par_comm p q)) h3qp
          exact False.elim (hneq h3pq)
        · exact det_par_intro (det_par_right hdet) (det_of_depth_le_one (by omega))
      · have hdetq : Det q := par_det_of_depth_ge_two hsub (by omega)
        have hsub' : SubLhs N (.par q p) :=
          subLhs_of_nsim3_left (bisimilar_to_nsim 3 _ _ (bisimilar_par_comm q p)) hsub
        have hdetp : Det p := par_det_of_depth_ge_two hsub' (by omega)
        exact det_par_intro hdetp hdetq

/-- Rigidity: any non-degenerate parallel composition 3-nested-simulation equivalent
to `LHS_N` (`N >= 2`) must split as depth 1 on one side and `2`-nested-simulation
equivalent to `Psi_N` on the other side. -/
lemma rigidity_par_lhs {N : Nat} {p q : BccspParTerm}
    (hN : 2 ≤ N) (hp : 1 ≤ depth p) (hq : 1 ≤ depth q)
    (heq : NestedSimEquiv 3 (.par p q) (lhsTerm N)) :
    (depth p = 1 ∧ NestedSimEquiv 2 q (psi N)) ∨
    (depth q = 1 ∧ NestedSimEquiv 2 p (psi N)) := by
  have hsub : SubLhs N (.par p q) := subLhs_of_nsim3 heq.1
  have hnotdet : ¬ Det (.par p q) := by
    intro hdet
    have hD2 : D1 (.par p q) 2 :=
      (nsim3_D1_eq heq.1 2).mpr (D1_lhsTerm_even (j := 1) (by omega) (by omega))
    have hD2N : D1 (.par p q) (2 * N) :=
      (nsim3_D1_eq heq.1 (2 * N)).mpr (D1_lhsTerm_even (by omega) (Nat.le_refl N))
    have h1 := det_D1_unique hdet hD2
    have h2 := det_D1_unique hdet hD2N
    omega
  by_cases hp1 : depth p = 1
  · rcases exists_max_step (p := p) (by omega) with ⟨p', hsp, hdp'⟩
    have hp'0 : depth p' = 0 := by omega
    rcases subLhs_step_cases hsub (.parL hsp) with ⟨h2psi, _⟩ | ⟨hdet, _⟩
    · refine Or.inl ⟨hp1, ?_⟩
      exact nsimEquiv_trans
        (bisimilar_to_nsimEquiv 2 (bisimilar_symm (bisimilar_par_zero_left hp'0)))
        h2psi
    · exact False.elim (hnotdet (det_par_intro (det_of_depth_le_one (by omega)) (det_par_right hdet)))
  · by_cases hq1 : depth q = 1
    · have hsub' : SubLhs N (.par q p) :=
        subLhs_of_nsim3_left (bisimilar_to_nsim 3 _ _ (bisimilar_par_comm q p)) hsub
      rcases exists_max_step (p := q) (by omega) with ⟨q', hsq, hdq'⟩
      have hq'0 : depth q' = 0 := by omega
      rcases subLhs_step_cases hsub' (.parL hsq) with ⟨h2psi, _⟩ | ⟨hdet, _⟩
      · refine Or.inr ⟨hq1, ?_⟩
        exact nsimEquiv_trans
          (bisimilar_to_nsimEquiv 2 (bisimilar_symm (bisimilar_par_zero_left hq'0)))
          h2psi
      · exact False.elim (hnotdet (det_par_intro (det_par_right hdet) (det_of_depth_le_one (by omega))))
    · have hdetq : Det q := par_det_of_depth_ge_two hsub (by omega)
      have hsub' : SubLhs N (.par q p) :=
        subLhs_of_nsim3_left (bisimilar_to_nsim 3 _ _ (bisimilar_par_comm q p)) hsub
      have hdetp : Det p := par_det_of_depth_ge_two hsub' (by omega)
      exact False.elim (hnotdet (det_par_intro hdetp hdetq))

/-- Any variable occurring inside a term whose image satisfies `SubPsi` and whose own
value satisfies `SubLhs N` must be deterministic. -/
lemma det_of_varIn_subPsi {N : Nat} {σ : Nat → BccspParTerm} {z : Nat} :
    ∀ w, SubPsi (substBccsp σ w) → varIn z w = true → SubLhs N (σ z) → Det (σ z)
  | .zero, _, hvar, _ => by simp [varIn] at hvar
  | .var y, hpsi, hvar, hsub => by
      simp [varIn] at hvar
      subst hvar
      apply det_of_depth_zero
      by_contra hne
      rcases exists_max_step (p := σ z) (by omega) with ⟨p', hsp, _⟩
      have hodd := (hpsi p' hsp).2
      have heven := subLhs_step_even hsub hsp
      omega
  | .act p, hpsi, hvar, _ =>
      det_of_varIn p (hpsi (substBccsp σ p) (.act _)).1 hvar
  | .alt p q, hpsi, hvar, hsub => by
      simp only [varIn, Bool.or_eq_true] at hvar
      rcases hvar with hp | hq
      · exact det_of_varIn_subPsi p (fun p' hs => hpsi p' (.altL hs)) hp hsub
      · exact det_of_varIn_subPsi q (fun q' hs => hpsi q' (.altR hs)) hq hsub
  | .par p q, hpsi, hvar, hsub => by
      simp only [varIn, Bool.or_eq_true] at hvar
      by_cases hp0 : depth (substBccsp σ p) = 0
      · rcases hvar with hp | hq
        · have hle := depth_le_of_varIn (σ := σ) (z := z) p hp
          exact det_of_depth_zero (by omega)
        · refine det_of_varIn_subPsi q (fun q' hs => ?_) hq hsub
          rcases hpsi (.par (substBccsp σ p) q') (.parR hs) with ⟨hd, hodd⟩
          exact ⟨det_par_right hd, by simp [depth, hp0] at hodd; exact hodd⟩
      · by_cases hq0 : depth (substBccsp σ q) = 0
        · rcases hvar with hp | hq
          · refine det_of_varIn_subPsi p (fun p' hs => ?_) hp hsub
            rcases hpsi (.par p' (substBccsp σ q)) (.parL hs) with ⟨hd, hodd⟩
            exact ⟨det_par_left hd, by simp [depth, hq0] at hodd; exact hodd⟩
          · have hle := depth_le_of_varIn (σ := σ) (z := z) q hq
            exact det_of_depth_zero (by omega)
        · rcases exists_max_step (p := substBccsp σ p) (by omega) with ⟨p', hsp, _⟩
          have hdetq : Det (substBccsp σ q) :=
            det_par_right (hpsi _ (.parL hsp)).1
          rcases exists_max_step (p := substBccsp σ q) (by omega) with ⟨q', hsq, _⟩
          have hdetp : Det (substBccsp σ p) :=
            det_par_left (hpsi _ (.parR hsq)).1
          rcases hvar with hp | hq
          · exact det_of_varIn p hdetp hp
          · exact det_of_varIn q hdetq hq

/-! ### The derivation invariant `Good` and top-level summands `TopIn` -/

/-- Invariant satisfied by `LHS_N` and violated by `RHS_N`: having a top-level
non-degenerate parallel summand equivalent to `LHS_N`. -/
def Good (N : Nat) : BccspParTerm → Prop
  | .zero => False
  | .var _ => False
  | .act _ => False
  | .alt p q => Good N p ∨ Good N q
  | .par p q =>
      if depth p = 0 then Good N q
      else if depth q = 0 then Good N p
      else NestedSimEquiv 3 (.par p q) (lhsTerm N)

/-- `s` occurs as a top-level summand of `t` modulo depth-0 parallel siblings under `σ`. -/
def TopIn (σ : Nat → BccspParTerm) (s : BccspParTerm) : BccspParTerm → Prop
  | .zero => False
  | .var x => s = .var x
  | .act p => s = .act p
  | .alt p q => TopIn σ s p ∨ TopIn σ s q
  | .par p q =>
      if depth (substBccsp σ p) = 0 then TopIn σ s q
      else if depth (substBccsp σ q) = 0 then TopIn σ s p
      else s = .par p q

lemma good_lhsTerm {N : Nat} (hN : 1 ≤ N) : Good N (lhsTerm N) := by
  simp only [lhsTerm, Good, depth, depth_psi]
  have h1 : (1 : Nat) ≠ 0 := by omega
  have h2 : 2 * N ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  exact nsimEquiv_refl 3 _

lemma not_good_oddChains (N : Nat) : ∀ k, ¬ Good N (oddChains k)
  | 0 => fun h => h
  | k + 1 => by
      simp only [oddChains, Good]
      rintro (h1 | h2)
      · exact h1
      · exact not_good_oddChains N k h2

lemma not_good_rhsTerm (N : Nat) : ¬ Good N (rhsTerm N) := by
  simp only [rhsTerm, Good]
  rintro (h1 | h2)
  · exact h1
  · exact not_good_oddChains N N h2

lemma nsim3_alt_of_left_subLhs {N : Nat} {a b : BccspParTerm}
    (ha : NestedSimEquiv 3 a (lhsTerm N)) (hb : SubLhs N b) :
    NestedSimEquiv 3 (.alt a b) (lhsTerm N) := by
  have hda : depth a = 2 * N + 1 := by
    have := nsim3_depth_eq ha.1
    rw [depth_lhsTerm] at this
    exact this
  have hdb : depth b ≤ 2 * N + 1 := subLhs_depth_le hb
  have hdab : depth (.alt a b) = 2 * N + 1 := by simp [depth]; omega
  have hsubab : SubLhs N (.alt a b) := subLhs_alt_iff.mpr ⟨subLhs_of_nsim3 ha.1, hb⟩
  have h2_ab_lhs : NestedSimPreorder 2 (.alt a b) (lhsTerm N) := by
    refine ⟨fun u v => (u = .alt a b ∧ v = lhsTerm N) ∨ NestedSimPreorder 2 u v,
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | h2)
    · refine ⟨depth_le_to_nsim1 (by rw [depth_lhsTerm, hdab]; exact Nat.le_refl _), ?_⟩
      intro u' hsu
      rcases hsubab u' hsu with ⟨w, hlw, h3⟩
      exact ⟨w, hlw, Or.inr (nsim_succ_to_self 2 u' w h3)⟩
    · refine ⟨nsim_down h2, ?_⟩
      intro u' hsu
      rcases nsim_step h2 hsu with ⟨v', hsv, h2'⟩
      exact ⟨v', hsv, Or.inr h2'⟩
  have h2_lhs_ab : NestedSimPreorder 2 (lhsTerm N) (.alt a b) := by
    refine ⟨fun u v => (u = lhsTerm N ∧ v = .alt a b) ∨ NestedSimPreorder 2 u v,
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | h2)
    · refine ⟨depth_le_to_nsim1 (by rw [depth_lhsTerm, hdab]; exact Nat.le_refl _), ?_⟩
      intro u' hsu
      rcases nsim_step (nsim_succ_to_self 2 _ _ ha.2) hsu with ⟨a', hsa, h2'⟩
      exact ⟨a', .altL hsa, Or.inr h2'⟩
    · refine ⟨nsim_down h2, ?_⟩
      intro u' hsu
      rcases nsim_step h2 hsu with ⟨v', hsv, h2'⟩
      exact ⟨v', hsv, Or.inr h2'⟩
  constructor
  · refine ⟨fun u v => (u = .alt a b ∧ v = lhsTerm N) ∨ NestedSimPreorder 3 u v,
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | h3)
    · refine ⟨h2_lhs_ab, ?_⟩
      intro u' hsu
      rcases hsubab u' hsu with ⟨w, hlw, h3'⟩
      exact ⟨w, hlw, Or.inr h3'⟩
    · refine ⟨nsim_down h3, ?_⟩
      intro u' hsu
      rcases nsim_step h3 hsu with ⟨v', hsv, h3'⟩
      exact ⟨v', hsv, Or.inr h3'⟩
  · refine ⟨fun u v => (u = lhsTerm N ∧ v = .alt a b) ∨ NestedSimPreorder 3 u v,
            Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | h3)
    · refine ⟨h2_ab_lhs, ?_⟩
      intro u' hsu
      rcases nsim_step ha.2 hsu with ⟨a', hsa, h3'⟩
      exact ⟨a', .altL hsa, Or.inr h3'⟩
    · refine ⟨nsim_down h3, ?_⟩
      intro u' hsu
      rcases nsim_step h3 hsu with ⟨v', hsv, h3'⟩
      exact ⟨v', hsv, Or.inr h3'⟩

lemma good_implies_nsim3_of_subLhs {N : Nat} :
    ∀ p, Good N p → SubLhs N p → NestedSimEquiv 3 p (lhsTerm N)
  | .zero, hg, _ => False.elim hg
  | .var _, hg, _ => False.elim hg
  | .act _, hg, _ => False.elim hg
  | .alt a b, hg, hsub => by
      rcases subLhs_alt_iff.mp hsub with ⟨hsuba, hsubb⟩
      rcases hg with hga | hgb
      · exact nsim3_alt_of_left_subLhs (good_implies_nsim3_of_subLhs a hga hsuba) hsubb
      · have h3ba := nsim3_alt_of_left_subLhs (good_implies_nsim3_of_subLhs b hgb hsubb) hsuba
        have hbcomm : Bisimilar (.alt a b) (.alt b a) := by
          refine bisimilar_of_steps ?_ ?_
          · intro u' hs
            cases hs with
            | altL h => exact ⟨u', .altR h, bisimilar_refl _⟩
            | altR h => exact ⟨u', .altL h, bisimilar_refl _⟩
          · intro v' hs
            cases hs with
            | altL h => exact ⟨v', .altR h, bisimilar_refl _⟩
            | altR h => exact ⟨v', .altL h, bisimilar_refl _⟩
        exact nsimEquiv_trans (bisimilar_to_nsimEquiv 3 hbcomm) h3ba
  | .par a b, hg, hsub => by
      simp only [Good] at hg
      split_ifs at hg with ha0 hb0
      · have h3b := good_implies_nsim3_of_subLhs b hg (subLhs_par_zero_left ha0 hsub)
        exact nsimEquiv_trans (bisimilar_to_nsimEquiv 3 (bisimilar_par_zero_left ha0)) h3b
      · have h3a := good_implies_nsim3_of_subLhs a hg (subLhs_par_zero_right hb0 hsub)
        exact nsimEquiv_trans (bisimilar_to_nsimEquiv 3 (bisimilar_par_zero_right hb0)) h3a
      · exact hg

lemma good_subst_extract {N : Nat} {σ : Nat → BccspParTerm} :
    ∀ t, Good N (substBccsp σ t) →
      ∃ s, TopIn σ s t ∧ Good N (substBccsp σ s) ∧
        ((∃ x, s = .var x) ∨
         (∃ u v, s = .par u v ∧ depth (substBccsp σ u) ≠ 0 ∧ depth (substBccsp σ v) ≠ 0))
  | .zero, hg => False.elim hg
  | .var x, hg => ⟨.var x, rfl, hg, Or.inl ⟨x, rfl⟩⟩
  | .act _, hg => False.elim hg
  | .alt p q, hg => by
      rcases hg with hp | hq
      · rcases good_subst_extract p hp with ⟨s, htop, hgs, hshape⟩
        exact ⟨s, Or.inl htop, hgs, hshape⟩
      · rcases good_subst_extract q hq with ⟨s, htop, hgs, hshape⟩
        exact ⟨s, Or.inr htop, hgs, hshape⟩
  | .par p q, hg => by
      simp only [substBccsp, Good] at hg
      split_ifs at hg with hp0 hq0
      · rcases good_subst_extract q hg with ⟨s, htop, hgs, hshape⟩
        exact ⟨s, by simp [TopIn, hp0, htop], hgs, hshape⟩
      · rcases good_subst_extract p hg with ⟨s, htop, hgs, hshape⟩
        exact ⟨s, by simp [TopIn, hp0, hq0, htop], hgs, hshape⟩
      · refine ⟨.par p q, by simp [TopIn, hp0, hq0], ?_, Or.inr ⟨p, q, rfl, hp0, hq0⟩⟩
        simp [substBccsp, Good, hp0, hq0, hg]

lemma topIn_good_lift {N : Nat} {σ : Nat → BccspParTerm} {s : BccspParTerm} :
    ∀ t, TopIn σ s t → Good N (substBccsp σ s) → Good N (substBccsp σ t)
  | .zero, ht, _ => False.elim ht
  | .var _, ht, hgs => by subst ht; exact hgs
  | .act _, ht, hgs => by subst ht; exact hgs
  | .alt p q, ht, hgs => by
      rcases ht with hp | hq
      · exact Or.inl (topIn_good_lift p hp hgs)
      · exact Or.inr (topIn_good_lift q hq hgs)
  | .par p q, ht, hgs => by
      simp only [TopIn] at ht
      simp only [substBccsp, Good]
      split_ifs at ht ⊢ with hp0 hq0
      · exact topIn_good_lift q ht hgs
      · exact topIn_good_lift p ht hgs
      · subst ht
        simp [substBccsp, Good, hp0, hq0] at hgs
        exact hgs

lemma topIn_D1_sub {σ τ : Nat → BccspParTerm} {s : BccspParTerm}
    (h0 : ∀ x, depth (σ x) = 0 → depth (τ x) = 0) :
    ∀ t, TopIn σ s t → ∀ d, D1 (substBccsp τ s) d → D1 (substBccsp τ t) d
  | .zero, ht, _, _ => False.elim ht
  | .var _, ht, _, hd => by subst ht; exact hd
  | .act _, ht, _, hd => by subst ht; exact hd
  | .alt p q, ht, d, hd => by
      rcases ht with hp | hq
      · rcases topIn_D1_sub h0 p hp d hd with ⟨p', hsp, hdp⟩
        exact ⟨p', .altL hsp, hdp⟩
      · rcases topIn_D1_sub h0 q hq d hd with ⟨q', hsq, hdq⟩
        exact ⟨q', .altR hsq, hdq⟩
  | .par p q, ht, d, hd => by
      simp only [TopIn] at ht
      split_ifs at ht with hp0 hq0
      · have hτp0 := depth_subst_zero_mono h0 p hp0
        rcases topIn_D1_sub h0 q ht d hd with ⟨q', hsq, hdq⟩
        exact ⟨.par (substBccsp τ p) q', .parR hsq, by simp [depth, hτp0, hdq]⟩
      · have hτq0 := depth_subst_zero_mono h0 q hq0
        rcases topIn_D1_sub h0 p ht d hd with ⟨p', hsp, hdp⟩
        exact ⟨.par p' (substBccsp τ q), .parL hsp, by simp [depth, hτq0, hdp]⟩
      · subst ht; exact hd

/-! ### Case A: variable top-level summand via marker substitution `rho` -/

/-- Marker substitution assigning depth `K` to `x`, `0` to depth-0 variables,
and `3K` to all other positive-depth variables. -/
def rho (σ : Nat → BccspParTerm) (x K : Nat) (z : Nat) : BccspParTerm :=
  if z = x then chain K
  else if depth (σ z) = 0 then .zero
  else chain (3 * K)

lemma isClosed_rho (σ : Nat → BccspParTerm) (x K z : Nat) :
    IsClosedBccsp (rho σ x K z) := by
  unfold rho
  split_ifs
  · exact isClosed_chain K
  · trivial
  · exact isClosed_chain (3 * K)

lemma depth_rho_zero_iff {σ : Nat → BccspParTerm} {x K : Nat}
    (hx : depth (σ x) ≠ 0) (hK : 1 ≤ K) :
    ∀ w, depth (substBccsp (rho σ x K) w) = 0 ↔ depth (substBccsp σ w) = 0
  | .zero => Iff.rfl
  | .var z => by
      simp only [substBccsp, rho]
      split_ifs with hzx hz0
      · subst hzx; simp [depth_chain]; omega
      · simp [depth, hz0]
      · simp [depth_chain, hz0]; omega
  | .act _ => by simp [substBccsp, depth]
  | .alt p q => by
      have ihp := depth_rho_zero_iff hx hK p
      have ihq := depth_rho_zero_iff hx hK q
      simp only [substBccsp, depth]
      omega
  | .par p q => by
      have ihp := depth_rho_zero_iff hx hK p
      have ihq := depth_rho_zero_iff hx hK q
      simp only [substBccsp, depth]
      omega

lemma depth_rho_dichotomy {σ : Nat → BccspParTerm} {x K : Nat} :
    ∀ w, depth (substBccsp (rho σ x K) w) ≤ size w ∨ K ≤ depth (substBccsp (rho σ x K) w)
  | .zero => Or.inl (by simp [substBccsp, depth, size])
  | .var z => by
      simp only [substBccsp, rho, size]
      split_ifs
      · exact Or.inr (by rw [depth_chain]; exact Nat.le_refl _)
      · exact Or.inl (by simp [depth])
      · exact Or.inr (by rw [depth_chain]; omega)
  | .act p => by
      rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) p with h1 | h2
      · exact Or.inl (by simp [substBccsp, depth, size]; omega)
      · exact Or.inr (by simp [substBccsp, depth]; omega)
  | .alt p q => by
      rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) p with hp1 | hp2
      · rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) q with hq1 | hq2
        · exact Or.inl (by simp [substBccsp, depth, size]; omega)
        · exact Or.inr (by simp [substBccsp, depth]; omega)
      · exact Or.inr (by simp [substBccsp, depth]; omega)
  | .par p q => by
      rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) p with hp1 | hp2
      · rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) q with hq1 | hq2
        · exact Or.inl (by simp [substBccsp, depth, size]; omega)
        · exact Or.inr (by simp [substBccsp, depth]; omega)
      · exact Or.inr (by simp [substBccsp, depth]; omega)

lemma step_depth_rho_dichotomy {σ : Nat → BccspParTerm} {x K : Nat} (hK : 1 ≤ K) :
    ∀ w w', BccspStep (substBccsp (rho σ x K) w) w' →
      depth w' ≤ size w ∨ K - 1 ≤ depth w'
  | .zero, _, hs => by cases hs
  | .var z, w', hs => by
      simp only [substBccsp, rho] at hs
      split_ifs at hs with hzx hz0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        rw [hk, step_chain_succ_iff] at hs
        subst hs
        exact Or.inr (by rw [depth_chain]; omega)
      · cases hs
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3 * K ≠ 0)
        rw [hk, step_chain_succ_iff] at hs
        subst hs
        exact Or.inr (by rw [depth_chain]; omega)
  | .act p, w', hs => by
      cases hs
      rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) p with h1 | h2
      · exact Or.inl (by simp [size]; omega)
      · exact Or.inr (by omega)
  | .alt p q, w', hs => by
      cases hs with
      | altL h =>
          rcases step_depth_rho_dichotomy hK p w' h with h1 | h2
          · exact Or.inl (by simp [size]; omega)
          · exact Or.inr h2
      | altR h =>
          rcases step_depth_rho_dichotomy hK q w' h with h1 | h2
          · exact Or.inl (by simp [size]; omega)
          · exact Or.inr h2
  | .par p q, w', hs => by
      cases hs with
      | parL h =>
          rename_i p'
          rcases step_depth_rho_dichotomy hK p p' h with hp1 | hp2
          · rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) q with hq1 | hq2
            · exact Or.inl (by simp [depth, size]; omega)
            · exact Or.inr (by simp [depth]; omega)
          · exact Or.inr (by simp [depth]; omega)
      | parR h =>
          rename_i q'
          rcases step_depth_rho_dichotomy hK q q' h with hq1 | hq2
          · rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) p with hp1 | hp2
            · exact Or.inl (by simp [depth, size]; omega)
            · exact Or.inr (by simp [depth]; omega)
          · exact Or.inr (by simp [depth]; omega)

lemma topIn_var_of_D1_rho {σ : Nat → BccspParTerm} {x K : Nat}
    (hx : depth (σ x) ≠ 0) (hK : 2 ≤ K) :
    ∀ t, size t + 1 < K → D1 (substBccsp (rho σ x K) t) (K - 1) → TopIn σ (.var x) t
  | .zero, _, ⟨_, hs, _⟩ => by cases hs
  | .var z, _, ⟨w', hs, hdw'⟩ => by
      simp only [substBccsp, rho] at hs
      split_ifs at hs with hzx hz0
      · subst hzx; rfl
      · cases hs
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3 * K ≠ 0)
        rw [hk, step_chain_succ_iff] at hs
        subst hs
        rw [depth_chain] at hdw'
        omega
  | .act p, hsz, ⟨w', hs, hdw'⟩ => by
      cases hs
      rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) p with h1 | h2
      · simp [size] at hsz; omega
      · omega
  | .alt p q, hsz, ⟨w', hs, hdw'⟩ => by
      simp only [size] at hsz
      cases hs with
      | altL h => exact Or.inl (topIn_var_of_D1_rho hx hK p (by omega) ⟨w', h, hdw'⟩)
      | altR h => exact Or.inr (topIn_var_of_D1_rho hx hK q (by omega) ⟨w', h, hdw'⟩)
  | .par p q, hsz, ⟨w', hs, hdw'⟩ => by
      simp only [size] at hsz
      simp only [TopIn]
      split_ifs with hp0 hq0
      · have hρp0 := (depth_rho_zero_iff (K := K) hx (by omega) p).mpr hp0
        cases hs with
        | parL h => exact False.elim (no_step_of_depth_zero hρp0 h)
        | parR h =>
            rename_i q'
            rw [depth, hρp0, Nat.zero_add] at hdw'
            exact topIn_var_of_D1_rho hx hK q (by omega) ⟨q', h, hdw'⟩
      · have hρq0 := (depth_rho_zero_iff (K := K) hx (by omega) q).mpr hq0
        cases hs with
        | parL h =>
            rename_i p'
            rw [depth, hρq0, Nat.add_zero] at hdw'
            exact topIn_var_of_D1_rho hx hK p (by omega) ⟨p', h, hdw'⟩
        | parR h => exact False.elim (no_step_of_depth_zero hρq0 h)
      · have hρp : 0 < depth (substBccsp (rho σ x K) p) := by
          have := (depth_rho_zero_iff (K := K) hx (by omega) p).not.mpr hp0; omega
        have hρq : 0 < depth (substBccsp (rho σ x K) q) := by
          have := (depth_rho_zero_iff (K := K) hx (by omega) q).not.mpr hq0; omega
        cases hs with
        | parL h =>
            rename_i p'
            simp only [depth] at hdw'
            rcases step_depth_rho_dichotomy (σ := σ) (x := x) (K := K) (by omega) p p' h with h1 | h2
            · rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) q with hq1 | hq2
              · omega
              · omega
            · omega
        | parR h =>
            rename_i q'
            simp only [depth] at hdw'
            rcases step_depth_rho_dichotomy (σ := σ) (x := x) (K := K) (by omega) q q' h with h1 | h2
            · rcases depth_rho_dichotomy (σ := σ) (x := x) (K := K) p with hp1 | hp2
              · omega
              · omega
            · omega

/-! ### Case B: parallel top-level summand via masking and pigeonhole -/

/-- Masking substitution preserving only variables in `s`. -/
def sigmaMask (σ : Nat → BccspParTerm) (s : BccspParTerm) (z : Nat) : BccspParTerm :=
  if varIn z s then σ z else .zero

lemma isClosed_sigmaMask {σ : Nat → BccspParTerm} (hσ : ∀ z, IsClosedBccsp (σ z))
    (s : BccspParTerm) (z : Nat) : IsClosedBccsp (sigmaMask σ s z) := by
  unfold sigmaMask
  split_ifs
  · exact hσ z
  · trivial

lemma sigmaMask_cases (σ : Nat → BccspParTerm) (s : BccspParTerm) (z : Nat) :
    sigmaMask σ s z = σ z ∨ sigmaMask σ s z = .zero := by
  unfold sigmaMask
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma cover_D1_nonGood {N : Nat} {σ : Nat → BccspParTerm} {s : BccspParTerm}
    (hvarDet : ∀ z, varIn z s = true → SubLhs N (σ z) → Det (σ z)) :
    ∀ t, SubLhs N (substBccsp σ t) → ¬ Good N (substBccsp σ t) →
      ∃ L : List Nat, L.length ≤ size t ∧ ∀ d, D1 (substBccsp (sigmaMask σ s) t) d → d ∈ L
  | .zero, _, _ => ⟨[], by simp [size], fun _ ⟨_, hs, _⟩ => by cases hs⟩
  | .var z, hsub, _ => by
      by_cases hv : varIn z s = true
      · have hdz : Det (σ z) := hvarDet z hv hsub
        refine ⟨[depth (σ z) - 1], by simp [size], fun d hD => ?_⟩
        simp only [substBccsp, sigmaMask, hv, ↓reduceIte] at hD
        have := det_D1_unique hdz hD
        simp [this]
      · refine ⟨[], by simp [size], fun _ ⟨_, hs, _⟩ => ?_⟩
        simp only [substBccsp, sigmaMask, hv, Bool.false_eq_true, ↓reduceIte] at hs
        cases hs
  | .act p, _, _ => by
      refine ⟨[depth (substBccsp (sigmaMask σ s) p)], by simp [size], fun d ⟨q', hs, hq'⟩ => ?_⟩
      cases hs
      simp [hq']
  | .alt p q, hsub, hng => by
      rcases subLhs_alt_iff.mp hsub with ⟨hsubp, hsubq⟩
      have hngp : ¬ Good N (substBccsp σ p) := fun h => hng (Or.inl h)
      have hngq : ¬ Good N (substBccsp σ q) := fun h => hng (Or.inr h)
      rcases cover_D1_nonGood hvarDet p hsubp hngp with ⟨L1, hl1, hc1⟩
      rcases cover_D1_nonGood hvarDet q hsubq hngq with ⟨L2, hl2, hc2⟩
      refine ⟨L1 ++ L2, by simp [size]; omega, fun d ⟨u', hs, hdu'⟩ => ?_⟩
      cases hs with
      | altL h => exact List.mem_append.mpr (Or.inl (hc1 d ⟨u', h, hdu'⟩))
      | altR h => exact List.mem_append.mpr (Or.inr (hc2 d ⟨u', h, hdu'⟩))
  | .par p q, hsub, hng => by
      have h0 : ∀ x, depth (σ x) = 0 → depth (sigmaMask σ s x) = 0 := by
        intro x hx
        rcases sigmaMask_cases σ s x with heq | hzero
        · simp [heq, hx]
        · simp [hzero, depth]
      by_cases hp0 : depth (substBccsp σ p) = 0
      · have hngq : ¬ Good N (substBccsp σ q) := by
          intro h; apply hng; simp [substBccsp, Good, hp0, h]
        rcases cover_D1_nonGood hvarDet q (subLhs_par_zero_left hp0 hsub) hngq with ⟨L2, hl2, hc2⟩
        have hmp0 := depth_subst_zero_mono h0 p hp0
        refine ⟨L2, by simp [size]; omega, fun d ⟨u', hs, hdu'⟩ => ?_⟩
        cases hs with
        | parL h => exact False.elim (no_step_of_depth_zero hmp0 h)
        | parR h =>
            rename_i q'
            simp only [depth, hmp0, Nat.zero_add] at hdu'
            exact hc2 d ⟨q', h, hdu'⟩
      · by_cases hq0 : depth (substBccsp σ q) = 0
        · have hngp : ¬ Good N (substBccsp σ p) := by
            intro h; apply hng; simp [substBccsp, Good, hp0, hq0, h]
          rcases cover_D1_nonGood hvarDet p (subLhs_par_zero_right hq0 hsub) hngp with ⟨L1, hl1, hc1⟩
          have hmq0 := depth_subst_zero_mono h0 q hq0
          refine ⟨L1, by simp [size]; omega, fun d ⟨u', hs, hdu'⟩ => ?_⟩
          cases hs with
          | parL h =>
              rename_i p'
              simp only [depth, hmq0, Nat.add_zero] at hdu'
              exact hc1 d ⟨p', h, hdu'⟩
          | parR h => exact False.elim (no_step_of_depth_zero hmq0 h)
        · have hneq : ¬ NestedSimEquiv 3 (.par (substBccsp σ p) (substBccsp σ q)) (lhsTerm N) := by
            intro h; apply hng; simp [substBccsp, Good, hp0, hq0, h]
          have hdet : Det (substBccsp σ (.par p q)) :=
            dichotomy_par (by omega) (by omega) hsub hneq
          exact det_cover_D1 (sigmaMask_cases σ s) (.par p q) hdet

lemma list_remove_mem : ∀ (L : List Nat) (a : Nat), a ∈ L →
    ∃ L' : List Nat, L'.length + 1 = L.length ∧ ∀ x, x ∈ L → x ≠ a → x ∈ L'
  | [], _, h => by cases h
  | b :: rest, a, h => by
      by_cases hba : b = a
      · subst hba
        refine ⟨rest, rfl, fun x hx hxa => ?_⟩
        cases hx with
        | head => exact False.elim (hxa rfl)
        | tail _ hm => exact hm
      · have hm : a ∈ rest := by
          cases h with
          | head => exact False.elim (hba rfl)
          | tail _ hm => exact hm
        rcases list_remove_mem rest a hm with ⟨rest', hlen, hcov⟩
        refine ⟨b :: rest', by simp [hlen], fun x hx hxa => ?_⟩
        cases hx with
        | head => exact .head _
        | tail _ hmr => exact .tail _ (hcov x hmr hxa)

lemma list_cover_evens_length : ∀ (N : Nat) (L : List Nat),
    (∀ j, 1 ≤ j → j ≤ N → 2 * j ∈ L) → N ≤ L.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, L, h => by
      have hmem : 2 * (n + 1) ∈ L := h (n + 1) (by omega) (Nat.le_refl _)
      rcases list_remove_mem L (2 * (n + 1)) hmem with ⟨L', hlen, hcov⟩
      have ih := list_cover_evens_length n L' (fun j hj1 hjn =>
        hcov (2 * j) (h j hj1 (by omega)) (by omega))
      omega

/-! ### Main preservation lemma for a sound equation `(l, r)` -/

lemma good_preserved_by_sound_eq {N : Nat} {l r : BccspParTerm} {σ : Nat → BccspParTerm}
    (hN : 2 ≤ N)
    (hrN : size r < N)
    (hEq : ∀ τ, (∀ z, IsClosedBccsp (τ z)) →
      NestedSimEquiv 3 (substBccsp τ l) (substBccsp τ r))
    (hσ : ∀ z, IsClosedBccsp (σ z))
    (hLhs : NestedSimEquiv 3 (substBccsp σ l) (lhsTerm N))
    (hGoodL : Good N (substBccsp σ l)) :
    Good N (substBccsp σ r) := by
  rcases good_subst_extract l hGoodL with ⟨s, htop, hgs, ⟨x, rfl⟩ | ⟨u, v, rfl, hu0, hv0⟩⟩
  · -- Case A: `s = .var x`
    simp only [substBccsp] at hgs
    have hx0 : depth (σ x) ≠ 0 := by
      intro h0
      have h3 := good_implies_nsim3_of_subLhs (σ x) hgs
        (fun _ hs => False.elim (no_step_of_depth_zero h0 hs))
      have hd := nsim3_depth_eq h3.1
      rw [depth_lhsTerm] at hd
      omega
    let K := size l + size r + 5
    have hK2 : 2 ≤ K := by omega
    have h0mono : ∀ z, depth (σ z) = 0 → depth (rho σ x K z) = 0 := by
      intro z hz
      simp only [rho]
      by_cases hzx : z = x
      · subst hzx; exact False.elim (hx0 hz)
      · simp [hzx, hz, depth]
    have hD1x : D1 (substBccsp (rho σ x K) (.var x)) (K - 1) := by
      simp only [substBccsp, rho, ↓reduceIte]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      refine ⟨chain k, ?_, by rw [depth_chain]; omega⟩
      rw [hk]; exact .act _
    have hD1l : D1 (substBccsp (rho σ x K) l) (K - 1) :=
      topIn_D1_sub h0mono l htop (K - 1) hD1x
    have h3lr := hEq (rho σ x K) (isClosed_rho σ x K)
    have hD1r : D1 (substBccsp (rho σ x K) r) (K - 1) :=
      (nsim3_D1_eq h3lr.1 (K - 1)).mp hD1l
    have htopr : TopIn σ (.var x) r :=
      topIn_var_of_D1_rho hx0 hK2 r (by omega) hD1r
    exact topIn_good_lift r htopr hgs
  · -- Case B: `s = .par u v`
    by_contra hngR
    have h3s : NestedSimEquiv 3 (substBccsp σ (.par u v)) (lhsTerm N) := by
      simp only [substBccsp, Good, hu0, hv0, ↓reduceIte] at hgs
      exact hgs
    have hrig := rigidity_par_lhs hN (by omega) (by omega) h3s
    have hvarDet : ∀ z, varIn z (.par u v) = true → SubLhs N (σ z) → Det (σ z) := by
      intro z hzv hsubz
      simp only [varIn, Bool.or_eq_true] at hzv
      rcases hrig with ⟨hu1, hvpsi⟩ | ⟨hv1, hupsi⟩
      · rcases hzv with hzu | hzv'
        · exact det_of_depth_le_one (Nat.le_trans (depth_le_of_varIn u hzu) (by omega))
        · exact det_of_varIn_subPsi v (subPsi_of_nsim2_psi hvpsi.1) hzv' hsubz
      · rcases hzv with hzu | hzv'
        · exact det_of_varIn_subPsi u (subPsi_of_nsim2_psi hupsi.1) hzu hsubz
        · exact det_of_depth_le_one (Nat.le_trans (depth_le_of_varIn v hzv') (by omega))
    have hsubR : SubLhs N (substBccsp σ r) :=
      subLhs_of_nsim3 (nsim_trans 3 _ _ _ (hEq σ hσ).2 hLhs.1)
    rcases cover_D1_nonGood hvarDet r hsubR hngR with ⟨L, hLlen, hLcov⟩
    have h0mono : ∀ z, depth (σ z) = 0 → depth (sigmaMask σ (.par u v) z) = 0 := by
      intro z hz
      rcases sigmaMask_cases σ (.par u v) z with heq | hzero
      · simp [heq, hz]
      · simp [hzero, depth]
    have hmaskEq : substBccsp (sigmaMask σ (.par u v)) (.par u v) = substBccsp σ (.par u v) :=
      subst_congr_varIn (.par u v) (fun z hz => by simp [sigmaMask, hz])
    have h3mask := hEq (sigmaMask σ (.par u v)) (isClosed_sigmaMask hσ (.par u v))
    have hevens : ∀ j, 1 ≤ j → j ≤ N → 2 * j ∈ L := by
      intro j hj1 hjN
      have hDs : D1 (substBccsp (sigmaMask σ (.par u v)) (.par u v)) (2 * j) := by
        rw [hmaskEq]
        exact (nsim3_D1_eq h3s.1 (2 * j)).mpr (D1_lhsTerm_even hj1 hjN)
      have hDl : D1 (substBccsp (sigmaMask σ (.par u v)) l) (2 * j) :=
        topIn_D1_sub h0mono l htop (2 * j) hDs
      have hDr : D1 (substBccsp (sigmaMask σ (.par u v)) r) (2 * j) :=
        (nsim3_D1_eq h3mask.1 (2 * j)).mp hDl
      exact hLcov (2 * j) hDr
    have hNle : N ≤ L.length := list_cover_evens_length N L hevens
    omega

/-! ### Full preservation along `ClosedDerivable` and final refutation -/

def maxEqSize : List (BccspParTerm × BccspParTerm) → Nat
  | [] => 0
  | (l, r) :: rest => max (max (size l) (size r)) (maxEqSize rest)

lemma size_lt_of_mem_maxEqSize {E : List (BccspParTerm × BccspParTerm)} {l r : BccspParTerm}
    (h : (l, r) ∈ E) : size l ≤ maxEqSize E ∧ size r ≤ maxEqSize E := by
  induction E with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨l0, r0⟩
      cases h with
      | head => simp [maxEqSize]; omega
      | tail _ hm =>
          rcases ih hm with ⟨hl, hr⟩
          simp [maxEqSize]
          omega

lemma good_preserved_closedDerivable {E : List (BccspParTerm × BccspParTerm)} {N : Nat}
    (hN : 2 ≤ N)
    (hMax : maxEqSize E < N)
    (hSound : ∀ p q, IsClosedBccsp p → IsClosedBccsp q →
      BccspEqDerivable E p q → NestedSimEquiv 3 p q)
    {t u : BccspParTerm} (hd : ClosedDerivable E t u) :
    NestedSimEquiv 3 t (lhsTerm N) → (Good N t ↔ Good N u) := by
  induction hd with
  | eqInst σ hmem hσ =>
      rename_i l r
      intro hLhs
      have hsz := size_lt_of_mem_maxEqSize hmem
      have hEqLR : ∀ τ, (∀ z, IsClosedBccsp (τ z)) →
          NestedSimEquiv 3 (substBccsp τ l) (substBccsp τ r) := fun τ hτ =>
        hSound _ _ (isClosed_subst hτ l) (isClosed_subst hτ r) (.ax τ hmem)
      have hEqRL : ∀ τ, (∀ z, IsClosedBccsp (τ z)) →
          NestedSimEquiv 3 (substBccsp τ r) (substBccsp τ l) := fun τ hτ =>
        nsimEquiv_symm (hEqLR τ hτ)
      have hLhsR : NestedSimEquiv 3 (substBccsp σ r) (lhsTerm N) :=
        nsimEquiv_trans (hEqRL σ hσ) hLhs
      exact ⟨good_preserved_by_sound_eq hN (by omega) hEqLR hσ hLhs,
             good_preserved_by_sound_eq hN (by omega) hEqRL hσ hLhsR⟩
  | refl _ => intro _; exact Iff.rfl
  | symm h ih =>
      intro hLhs
      have hcl := closedDerivable_isClosed h
      have h3 := hSound _ _ hcl.1 hcl.2 (closedDerivable_to_derivable h)
      exact (ih (nsimEquiv_trans h3 hLhs)).symm
  | trans h1 _ ih1 ih2 =>
      intro hLhs
      have hcl1 := closedDerivable_isClosed h1
      have h3 := hSound _ _ hcl1.1 hcl1.2 (closedDerivable_to_derivable h1)
      exact (ih1 hLhs).trans (ih2 (nsimEquiv_trans (nsimEquiv_symm h3) hLhs))
  | act _ _ => intro _; exact Iff.rfl
  | alt h1 h2 ih1 ih2 =>
      rename_i p1 p2 q1 q2
      intro hLhs
      have hcl1 := closedDerivable_isClosed h1
      have hcl2 := closedDerivable_isClosed h2
      have h3p := hSound _ _ hcl1.1 hcl1.2 (closedDerivable_to_derivable h1)
      have h3q := hSound _ _ hcl2.1 hcl2.2 (closedDerivable_to_derivable h2)
      rcases subLhs_alt_iff.mp (subLhs_of_nsim3 hLhs.1) with ⟨hsubp1, hsubq1⟩
      have hsubp2 : SubLhs N p2 := subLhs_of_nsim3_left h3p.2 hsubp1
      have hsubq2 : SubLhs N q2 := subLhs_of_nsim3_left h3q.2 hsubq1
      constructor
      · rintro (hp1 | hq1)
        · exact Or.inl ((ih1 (good_implies_nsim3_of_subLhs p1 hp1 hsubp1)).mp hp1)
        · exact Or.inr ((ih2 (good_implies_nsim3_of_subLhs q1 hq1 hsubq1)).mp hq1)
      · rintro (hp2 | hq2)
        · have h3p2 := good_implies_nsim3_of_subLhs p2 hp2 hsubp2
          exact Or.inl ((ih1 (nsimEquiv_trans h3p h3p2)).mpr hp2)
        · have h3q2 := good_implies_nsim3_of_subLhs q2 hq2 hsubq2
          exact Or.inr ((ih2 (nsimEquiv_trans h3q h3q2)).mpr hq2)
  | par h1 h2 ih1 ih2 =>
      rename_i p1 p2 q1 q2
      intro hLhs
      have hcl1 := closedDerivable_isClosed h1
      have hcl2 := closedDerivable_isClosed h2
      have h3p := hSound _ _ hcl1.1 hcl1.2 (closedDerivable_to_derivable h1)
      have h3q := hSound _ _ hcl2.1 hcl2.2 (closedDerivable_to_derivable h2)
      have hdp : depth p1 = depth p2 := nsim3_depth_eq h3p.1
      have hdq : depth q1 = depth q2 := nsim3_depth_eq h3q.1
      have h3par := hSound (.par p1 q1) (.par p2 q2) ⟨hcl1.1, hcl2.1⟩ ⟨hcl1.2, hcl2.2⟩
        (closedDerivable_to_derivable (.par h1 h2))
      simp only [Good, ← hdp, ← hdq]
      split_ifs with hp0 hq0
      · have h3q1 : NestedSimEquiv 3 q1 (lhsTerm N) :=
          nsimEquiv_trans (bisimilar_to_nsimEquiv 3 (bisimilar_symm (bisimilar_par_zero_left hp0))) hLhs
        exact ih2 h3q1
      · have h3p1 : NestedSimEquiv 3 p1 (lhsTerm N) :=
          nsimEquiv_trans (bisimilar_to_nsimEquiv 3 (bisimilar_symm (bisimilar_par_zero_right hq0))) hLhs
        exact ih1 h3p1
      · exact ⟨fun _ => nsimEquiv_trans (nsimEquiv_symm h3par) hLhs, fun _ => hLhs⟩

theorem not_hasFiniteGroundCompleteAx_nestedSim3 :
    ¬ HasFiniteGroundCompleteAx (NestedSimEquiv 3) := by
  rintro ⟨E, hE⟩
  let N := max 2 (maxEqSize E + 1)
  have hN : 2 ≤ N := Nat.le_max_left _ _
  have hMax : maxEqSize E < N := by omega
  have hSound : ∀ p q, IsClosedBccsp p → IsClosedBccsp q →
      BccspEqDerivable E p q → NestedSimEquiv 3 p q :=
    fun p q hp hq hd => (hE p q hp hq).mp hd
  have h3lr : NestedSimEquiv 3 (lhsTerm N) (rhsTerm N) :=
    bisimilar_to_nsimEquiv 3 (bisimilar_lhs_rhs N)
  have hder : BccspEqDerivable E (lhsTerm N) (rhsTerm N) :=
    (hE _ _ (isClosed_lhsTerm N) (isClosed_rhsTerm N)).mpr h3lr
  have hcd : ClosedDerivable E (lhsTerm N) (rhsTerm N) := by
    have h := derivable_to_closed hder
    rw [closeTerm_eq_of_isClosed (isClosed_lhsTerm N),
        closeTerm_eq_of_isClosed (isClosed_rhsTerm N)] at h
    exact h
  have hiff := good_preserved_closedDerivable hN hMax hSound hcd (nsimEquiv_refl 3 _)
  exact not_good_rhsTerm N (hiff.mp (good_lhsTerm (by omega)))

end BccspNestedSim3Disproof

theorem BR.solution :
    ¬ Boundless.Problems.Curated.BccspParSingleActionAxiomatisation.Goal := by
  intro hGoal
  exact BccspNestedSim3Disproof.not_hasFiniteGroundCompleteAx_nestedSim3 (hGoal.2.2 3 (by omega))
