import Boundless.Problems.CR40.LearningExtensions
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

-- === Rank.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
noncomputable section
open Classical
variable {n : Nat}

def restrictV (U : Perturbation n) (V : Class n) (o : Observation n) : Class n :=
  fun h => V h ∧ Certified U h o.clean o.label

def predicts (U : Perturbation n) (V : Class n) (r : Nat) (z : Point n) : Bool :=
  if ∃ x, U x z ∧ robustTreeShatters U r (fun h => V h ∧ Certified U h x false)
  then false else true

theorem tree_mono (U : Perturbation n) (k : Nat) {V W : Class n}
    (hsub : ∀ h, V h → W h) : robustTreeShatters U k V → robustTreeShatters U k W := by
  induction k generalizing V W with
  | zero =>
    rintro ⟨h,hV⟩; exact ⟨h,hsub h hV⟩
  | succ k ih =>
    rintro ⟨x0,x1,z,h0,h1,t0,t1⟩
    exact ⟨x0,x1,z,h0,h1,ih (fun h hV => ⟨hsub h hV.1,hV.2⟩) t0,
      ih (fun h hV => ⟨hsub h hV.1,hV.2⟩) t1⟩

theorem tree_nonempty (U : Perturbation n) (k : Nat) {V : Class n} :
    robustTreeShatters U k V → ∃ h, V h := by
  induction k generalizing V with
  | zero => exact id
  | succ k ih =>
    rintro ⟨x0,x1,z,h0,h1,t0,t1⟩
    obtain ⟨h,hh⟩ := ih t0
    exact ⟨h,hh.1⟩

/-- At any perturbed point z there cannot be two opposite labels with
rank-budget-r children, even when their certified clean centers differ. -/
theorem rank_drop (U : Perturbation n) (V : Class n) (r : Nat) (o : Observation n)
    (hd : RobustLitAtMost V U r) (hleg : U o.clean o.perturbed)
    (hm : predicts U V r o.perturbed ≠ o.label) :
    ¬ robustTreeShatters U r (restrictV U V o) := by
  intro htree
  unfold predicts at hm
  by_cases hex : ∃ x, U x o.perturbed ∧
      robustTreeShatters U r (fun h => V h ∧ Certified U h x false)
  · rw [if_pos hex] at hm
    have ho : o.label = true := by cases h:o.label <;> simp_all
    obtain ⟨x,hx,ht⟩ := hex
    apply hd
    refine ⟨x,o.clean,o.perturbed,hx,hleg,ht,?_⟩
    change robustTreeShatters U r (fun h => V h ∧ Certified U h o.clean o.label) at htree
    rw [ho] at htree; exact htree
  · rw [if_neg hex] at hm
    have ho : o.label = false := by cases h:o.label <;> simp_all
    apply hex
    change robustTreeShatters U r (fun h => V h ∧ Certified U h o.clean o.label) at htree
    rw [ho] at htree
    exact ⟨o.clean,hleg,htree⟩

theorem zero_predict (U : Perturbation n) (V : Class n) (h : Predictor n)
    (hd : RobustLitAtMost V U 0) (hh : V h) (o : Observation n)
    (hleg : U o.clean o.perturbed) (hc : Certified U h o.clean o.label) :
    predicts U V 0 o.perturbed = o.label := by
  by_contra hm
  exact rank_drop U V 0 o hd hleg hm ⟨h,hh,hc⟩

def isDeficit (U : Perturbation n) (V : Class n) (r : Nat) (h : Predictor n)
    (o : Observation n) : Prop :=
  Certified U h o.clean o.label ∧ predicts U V r o.perturbed ≠ o.label

def staticDeficits (U : Perturbation n) (V : Class n) (r : Nat) (h : Predictor n)
    (S : List (Observation n)) : List (Observation n) :=
  S.filter fun o => decide (isDeficit U V r h o)

theorem zero_deficits (U : Perturbation n) (V : Class n) (h : Predictor n)
    (hd : RobustLitAtMost V U 0) (hh : V h) (S : List (Observation n))
    (hleg : LegalSequence U S) : staticDeficits U V 0 h S = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro o ho
  have h' := List.mem_filter.mp ho
  have hdef : isDeficit U V 0 h o := of_decide_eq_true h'.2
  exact hdef.2 (zero_predict U V h hd hh o (hleg o h'.1) hdef.1)

/-- Expert updates are scheduled in advance and use clean center and label
only after prediction. A selected update reduces the residual rank budget;
the expert exists even on arbitrary, unrealizable streams. -/
def runDeficits (U : Perturbation n) (h : Predictor n) (V : Class n) (r : Nat) :
    List (Observation n) → List Bool → Nat
  | [], _ => 0
  | o::S, [] =>
      (if isDeficit U V r h o then 1 else 0) + runDeficits U h V r S []
  | o::S, b::bs =>
      (if isDeficit U V r h o then 1 else 0) +
      if b then runDeficits U h (restrictV U V o) (r-1) S bs else runDeficits U h V r S bs

def advance (U : Perturbation n) (V : Class n) (r : Nat) :
    List (Observation n) → List Bool → Class n × Nat
  | [], _ => (V,r)
  | _::hs, [] => advance U V r hs []
  | o::hs,b::bs =>
      if b then advance U (restrictV U V o) (r-1) hs bs else advance U V r hs bs

def maskedExpert (U : Perturbation n) (H : Class n) (d : Nat) (mask : List Bool) :
    OnlineLearner n := fun history z =>
  let s := advance U H d history mask
  predicts U s.1 s.2 z

theorem advance_snoc (U : Perturbation n) (V : Class n) (r : Nat)
    (p : List (Observation n)) (mask : List Bool) (o : Observation n) :
    advance U V r (p++[o]) mask =
      if mask[p.length]?.getD false then
        (restrictV U (advance U V r p mask).1 o, (advance U V r p mask).2 - 1)
      else advance U V r p mask := by
  induction p generalizing V r mask with
  | nil => cases mask <;> simp [advance]
  | cons a p ih =>
    cases mask with
    | nil => simpa [advance] using ih V r []
    | cons b bs =>
      cases b <;> simp [advance,ih]

theorem runDeficits_allfalse (U : Perturbation n) (h : Predictor n) (V : Class n)
    (r : Nat) (S : List (Observation n)) :
    runDeficits U h V r S (List.replicate S.length false) = (staticDeficits U V r h S).length := by
  induction S with
  | nil => rfl
  | cons o S ih =>
    rw [List.length_cons,List.replicate_succ]
    simp only [runDeficits, Bool.false_eq_true, if_false]
    rw [ih]
    by_cases hdef : isDeficit U V r h o <;> simp [staticDeficits,hdef] <;> omega

end
end RobustRegret


-- === Cover.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical
variable {n : Nat}

theorem select_filtered {α : Type} (P : α → Bool) (xs : List α) (j : Nat)
    (hj : j < (xs.filter P).length) :
    ∃ p o s, xs = p++o::s ∧ P o = true ∧ (p.filter P).length = j := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    by_cases h : P x = true
    · cases j with
      | zero => exact ⟨[],x,xs,rfl,h,rfl⟩
      | succ j =>
        have hj' : j < (xs.filter P).length := by simp [h] at hj; omega
        obtain ⟨p,o,s,he,ho,hp⟩ := ih j hj'
        exact ⟨x::p,o,s,by simp [he],ho,by simp [h,hp]⟩
    · have hj' : j < (xs.filter P).length := by simpa [h] using hj
      obtain ⟨p,o,s,he,ho,hp⟩ := ih j hj'
      exact ⟨x::p,o,s,by simp [he],ho,by simp [h,hp]⟩

theorem prefix_eq_of_len {α : Type} {p q s t : List α}
    (h : p++s = q++t) (hl : p.length = q.length) : p = q := by
  have ht := congrArg (List.take p.length) h
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length] at ht
  rw [List.take_append_of_le_length (by omega),hl,List.take_length] at ht
  exact ht

theorem prefix_len_unique {α : Type} (P : α → Bool) {p q s t : List α}
    (h : p++s = q++t) (hne : (p.filter P).length ≠ (q.filter P).length) :
    p.length ≠ q.length := by
  intro he
  exact hne (congrArg (fun l => (l.filter P).length) (prefix_eq_of_len h he))

@[simp] theorem no_true_replicate (i : Nat) : (List.replicate i false).count true = 0 := by
  rw [List.count_replicate]
  rfl

def putUpdate (i : Nat) (mask : List Bool) := List.replicate i false ++ true::mask
theorem putUpdate_inj (i : Nat) : Function.Injective (putUpdate i) := by
  intro a b he
  unfold putUpdate at he
  simpa using he
theorem putUpdate_count (i : Nat) (mask : List Bool) :
    (putUpdate i mask).count true = mask.count true + 1 := by simp [putUpdate,Nat.add_comm]
theorem putUpdate_length (i : Nat) (mask : List Bool) :
    (putUpdate i mask).length = i+1+mask.length := by simp [putUpdate]; omega
theorem firstTrue (i : Nat) (mask : List Bool) : (putUpdate i mask)[i]? = some true := by
  unfold putUpdate
  rw [List.getElem?_append_right (by simp)]
  simp
theorem beforeTrue (i j : Nat) (mask : List Bool) (h : j < i) :
    (putUpdate i mask)[j]? = some false := by
  unfold putUpdate
  rw [List.getElem?_append_left (by simpa using h),List.getElem?_replicate]
  simp [h]
theorem putUpdate_disjoint {i j : Nat} (h : i ≠ j) (a b : List Bool) :
    putUpdate i a ≠ putUpdate j b := by
  intro he
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have h1 := firstTrue i a
    rw [he,beforeTrue j i b hlt] at h1
    contradiction
  · have h1 := firstTrue j b
    rw [← he,beforeTrue i j a hgt] at h1
    contradiction

theorem runDeficits_prefix (U : Perturbation n) (h : Predictor n) (V : Class n) (r : Nat)
    (p : List (Observation n)) (o : Observation n) (S : List (Observation n)) (mask : List Bool) :
    runDeficits U h V r (p++o::S) (putUpdate p.length mask) =
      (staticDeficits U V r h p).length + (if isDeficit U V r h o then 1 else 0) +
      runDeficits U h (restrictV U V o) (r-1) S mask := by
  induction p with
  | nil => simp [putUpdate,staticDeficits,runDeficits]
  | cons a p ih =>
    simp only [putUpdate,List.length_cons,List.replicate_succ,List.cons_append,runDeficits,
      Bool.false_eq_true,if_false]
    change (if isDeficit U V r h a then 1 else 0) +
      runDeficits U h V r (p++o::S) (putUpdate p.length mask) = _
    rw [ih]
    by_cases ha : isDeficit U V r h a <;> simp [staticDeficits,ha] <;> omega

/-- A finite set of distinct expert masks with a precise weighted Kraft
identity. Each chosen update is on a true comparator-deficit round.
The m children of a branch correspond to the first m deficit indices. -/
theorem cover_leaves (U : Perturbation n) (m r : Nat) (hm : 0 < m)
    (V : Class n) (h : Predictor n) (S : List (Observation n))
    (hd : RobustLitAtMost V U r) (hh : V h) (hleg : LegalSequence U S) :
    ∃ F : Finset (List Bool),
      (∀ mask ∈ F, mask.length = S.length ∧ mask.count true ≤ r ∧
        runDeficits U h V r S mask ≤ r*m) ∧
      (∑ mask ∈ F, m^(r-mask.count true)) = m^r := by
  induction r generalizing V S with
  | zero =>
    refine ⟨{List.replicate S.length false},?_⟩
    constructor
    · intro mask hm'
      have he : mask = List.replicate S.length false := Finset.mem_singleton.mp hm'
      subst mask
      simp [runDeficits_allfalse,zero_deficits U V h hd hh S hleg]
    · simp
  | succ r ih =>
    by_cases hsmall : (staticDeficits U V (r+1) h S).length < m
    · refine ⟨{List.replicate S.length false},?_⟩
      constructor
      · intro mask hmem
        have he : mask = List.replicate S.length false := Finset.mem_singleton.mp hmem
        subst mask
        have hmul : m ≤ (r+1)*m := by
          simpa using Nat.mul_le_mul_right m (show 1 ≤ r+1 by omega)
        simp [runDeficits_allfalse]
        omega
      · simp
    · have hsel (j : Fin m) : ∃ p o s, S=p++o::s ∧
          isDeficit U V (r+1) h o ∧ (staticDeficits U V (r+1) h p).length = j.val := by
        obtain ⟨p,o,s,hp,hdef,hcount⟩ := select_filtered
          (fun o => decide (isDeficit U V (r+1) h o)) S j.val (by
            have hj := j.isLt
            unfold staticDeficits at hsmall
            omega)
        exact ⟨p,o,s,hp,of_decide_eq_true hdef,hcount⟩
      choose p o s hdecomp hdef hcount using hsel
      have hc (j : Fin m) : ∃ F : Finset (List Bool),
          (∀ mask ∈ F, mask.length = (s j).length ∧ mask.count true ≤ r ∧
            runDeficits U h (restrictV U V (o j)) r (s j) mask ≤ r*m) ∧
          (∑ mask ∈ F,m^(r-mask.count true)) = m^r := by
        apply ih (restrictV U V (o j)) (s j)
        · exact rank_drop U V (r+1) (o j) hd
            (hleg _ (by rw [hdecomp j]; simp)) (hdef j).2
        · exact ⟨hh,(hdef j).1⟩
        · intro a ha
          apply hleg a
          rw [hdecomp j]
          simp [ha]
      choose F hF hW using hc
      let G := fun j : Fin m => (F j).image (putUpdate (p j).length)
      refine ⟨Finset.univ.biUnion G,?_⟩
      constructor
      · intro mask hmem
        obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨tail,ht,rfl⟩ := Finset.mem_image.mp hj'
        have htail := hF j tail ht
        refine ⟨?_,?_,?_⟩
        · rw [putUpdate_length,htail.1,hdecomp j]; simp; omega
        · rw [putUpdate_count]; omega
        · rw [hdecomp j,runDeficits_prefix,hcount j,if_pos (hdef j)]
          rw [Nat.add_sub_cancel]
          have hjlt := j.isLt
          rw [Nat.add_mul,Nat.one_mul]
          omega
      · have hdis : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint G := by
          intro i hi j hj hij
          apply Finset.disjoint_left.mpr
          intro mask hmi hmj
          obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hmi
          obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp hmj
          have hneq : (p i).length ≠ (p j).length := by
            apply prefix_len_unique (fun o => decide (isDeficit U V (r+1) h o))
              ((hdecomp i).symm.trans (hdecomp j))
            change (staticDeficits U V (r+1) h (p i)).length ≠
              (staticDeficits U V (r+1) h (p j)).length
            rw [hcount i,hcount j]
            exact (Fin.val_ne_iff.mpr hij)
          exact putUpdate_disjoint hneq a b (hea.trans heb.symm)
        rw [Finset.sum_biUnion hdis]
        have hsum (j : Fin m) :
            (∑ mask ∈ G j,m^(r+1-mask.count true)) = m^r := by
          unfold G
          rw [Finset.sum_image (putUpdate_inj (p j).length).injOn]
          calc
            _ = ∑ mask ∈ F j,m^(r-mask.count true) := by
              apply Finset.sum_congr rfl
              intro mask hm'
              rw [putUpdate_count]
              congr 1
              omega
            _ = _ := hW j
        simp only [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        simpa [pow_succ, Nat.mul_comm]

end
end RobustRegret


-- === Prior.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical

def allMasks : Nat → Finset (List Bool)
  | 0 => {[]}
  | t+1 => ((allMasks t).image (false :: ·)) ∪ ((allMasks t).image (true :: ·))

theorem allMasks_mem (T : Nat) (mask : List Bool) : mask ∈ allMasks T ↔ mask.length = T := by
  induction T generalizing mask with
  | zero => simp [allMasks]
  | succ T ih =>
    cases mask with
    | nil => simp [allMasks]
    | cons b bs => cases b <;> simp [allMasks,ih]

theorem allMasks_poly (T : Nat) (x : ℝ) :
    (∑ mask ∈ allMasks T, x^mask.count true) = (1+x)^T := by
  induction T with
  | zero => simp [allMasks]
  | succ T ih =>
    rw [allMasks]
    have hd : Disjoint ((allMasks T).image (false :: ·)) ((allMasks T).image (true :: ·)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨c,hc,he⟩ := Finset.mem_image.mp hb
      cases he
    rw [Finset.sum_union hd,Finset.sum_image (show Function.Injective (false :: ·) from fun a b h => (List.cons.inj h).2).injOn,
      Finset.sum_image (show Function.Injective (true :: ·) from fun a b h => (List.cons.inj h).2).injOn]
    simp [List.count_cons,pow_succ]
    rw [← Finset.sum_mul,ih]; ring

def masks (T d : Nat) : Finset (List Bool) := (allMasks T).filter (fun mask => mask.count true ≤ d)
def massZ (T d m : Nat) : ℝ := ∑ mask ∈ masks T d, (m:ℝ)^(d-mask.count true)
def prior (T d m : Nat) (mask : List Bool) : ℝ :=
  if mask ∈ masks T d then (m:ℝ)^(d-mask.count true)/massZ T d m else 0

theorem prior_Z_pos (T d m : Nat) (hm : 0 < m) : 0 < massZ T d m := by
  have hmem : List.replicate T false ∈ masks T d := by
    simp [masks,allMasks_mem,no_true_replicate]
  unfold massZ
  apply Finset.sum_pos' (fun _ _ => by positivity)
  exact ⟨_,hmem,by positivity⟩

theorem prior_sum (T d m : Nat) (hm : 0 < m) :
    (∑ mask ∈ masks T d, prior T d m mask) = 1 := by
  calc
    _ = ∑ mask ∈ masks T d, (m:ℝ)^(d-mask.count true)/massZ T d m := by
      apply Finset.sum_congr rfl; intro mask hmem; simp [prior,hmem]
    _ = _ := by rw [← Finset.sum_div,← massZ]; exact div_self (prior_Z_pos T d m hm).ne'

theorem prior_nonneg (T d m : Nat) (hm : 0 < m) (mask : List Bool) :
    0 ≤ prior T d m mask := by
  unfold prior; split
  · exact div_nonneg (by positivity) (prior_Z_pos T d m hm).le
  · norm_num

theorem cover_mass (U : Perturbation n) (V : Class n) (h : Predictor n) (S : List (Observation n))
    (d m : Nat) (hm : 0 < m) (hd : RobustLitAtMost V U d) (hh : V h) (hleg : LegalSequence U S) :
    (m:ℝ)^d/massZ S.length d m ≤
      ∑ mask ∈ (masks S.length d).filter (fun mask => runDeficits U h V d S mask ≤ d*m),
        prior S.length d m mask := by
  classical
  obtain ⟨F,hF,hW⟩ := cover_leaves U m d hm V h S hd hh hleg
  have hsub : F ⊆ (masks S.length d).filter (fun mask => runDeficits U h V d S mask ≤ d*m) := by
    intro mask hmem
    have hx := hF mask hmem
    simp [masks,allMasks_mem,hx.1,hx.2.1,hx.2.2]
  have hWreal : (∑ mask ∈ F,(m:ℝ)^(d-mask.count true)) = (m:ℝ)^d := by
    exact_mod_cast hW
  calc
    _ = ∑ mask ∈ F, prior S.length d m mask := by
      symm
      calc
        _ = ∑ mask ∈ F, (m:ℝ)^(d-mask.count true)/massZ S.length d m := by
          apply Finset.sum_congr rfl; intro mask hmem
          have hx := hsub hmem
          have hms := (Finset.mem_filter.mp hx).1
          simp [prior,hms]
        _ = _ := by rw [← Finset.sum_div,hWreal]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun mask _ _ => prior_nonneg _ _ _ hm _)

/-- Mass normalization at each scale using binomial expansion (the masks
may have size at most d; the all-mask generating function is exact). -/
theorem massZ_bound (T d m : Nat) (hd : 0 < d) (hm : 0 < m) (hTm : d*m ≤ T) :
    ((d:ℝ)*m/T)^d * massZ T d m ≤ (m:ℝ)^d * Real.exp d := by
  let a : ℝ := (d:ℝ)*m/T
  have hT : 0 < T := lt_of_lt_of_le (Nat.mul_pos hd hm) hTm
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; apply (div_le_iff₀ (by positivity : 0 < (T:ℝ))).mpr; simpa using (show (d:ℝ)*(m:ℝ) ≤ (T:ℝ) by exact_mod_cast hTm)
  change a^d * massZ T d m ≤ _
  unfold massZ
  rw [Finset.mul_sum]
  have hpoint : ∀ mask ∈ masks T d,
      a^d * (m:ℝ)^(d-mask.count true) ≤ (m:ℝ)^d * ((d:ℝ)/T)^mask.count true := by
    intro mask hmem
    have hk := (Finset.mem_filter.mp hmem).2
    have hpow : a^d ≤ a^mask.count true := pow_le_pow_of_le_one ha0.le ha1 hk
    calc
      _ ≤ a^mask.count true * (m:ℝ)^(d-mask.count true) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by
        dsimp [a]
        rw [show (d:ℝ)*m/T = (m:ℝ)*((d:ℝ)/T) by ring,mul_pow]
        have hh := Nat.add_sub_of_le hk
        calc
          _ = ((m:ℝ)^mask.count true * (m:ℝ)^(d-mask.count true)) * ((d:ℝ)/T)^mask.count true := by ring
          _ = _ := by rw [← pow_add,hh]
  calc
    _ ≤ ∑ mask ∈ masks T d, (m:ℝ)^d*((d:ℝ)/T)^mask.count true := Finset.sum_le_sum hpoint
    _ ≤ ∑ mask ∈ allMasks T, (m:ℝ)^d*((d:ℝ)/T)^mask.count true :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (m:ℝ)^d * (1+(d:ℝ)/T)^T := by rw [← Finset.mul_sum,allMasks_poly]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 := Real.add_one_le_exp ((d:ℝ)/T)
      have h2 : (1+(d:ℝ)/T)^T ≤ (Real.exp ((d:ℝ)/T))^T :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using h1) _
      rw [← Real.exp_nat_mul] at h2
      convert h2 using 1
      congr 1
      field_simp

end
end RobustRegret


-- === Game.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical
variable {n : Nat}

/-- All game values are rational; no measurable selection or minimax
principle is needed for the binary-action stage. -/
def stageValue (a b : ℚ) : ℚ := max (a-1) (max (b-1) ((a+b-1)/2))
def probOne (a b : ℚ) : ℚ := max 0 (min 1 ((b-a+1)/2))
def correctProb (p : ℚ) (y : Bool) := if y then p else 1-p

theorem probOne_bounds (a b : ℚ) : 0 ≤ probOne a b ∧ probOne a b ≤ 1 := by
  simp [probOne]

theorem stage_primal (a b : ℚ) :
    a - correctProb (probOne a b) false ≤ stageValue a b ∧
    b - correctProb (probOne a b) true ≤ stageValue a b := by
  unfold correctProb probOne stageValue
  simp only [Bool.false_eq_true,ite_false,ite_true]
  by_cases hab : a ≥ b+1
  · have hp : (b-a+1)/2 ≤ 0 := by linarith
    rw [min_eq_right (show (b-a+1)/2 ≤ 1 by linarith),max_eq_left hp]
    constructor <;> linarith [le_max_left (a-1) (max (b-1) ((a+b-1)/2))]
  · by_cases hba : b ≥ a+1
    · rw [min_eq_left (show 1 ≤ (b-a+1)/2 by linarith),max_eq_right (by norm_num : (0:ℚ) ≤ 1)]
      have hb := (le_max_left (b-1) ((a+b-1)/2)).trans (le_max_right (a-1) _)
      constructor <;> linarith
    · rw [min_eq_right (show (b-a+1)/2 ≤ 1 by linarith),max_eq_right (show 0 ≤ (b-a+1)/2 by linarith)]
      have hm := (le_max_right (b-1) ((a+b-1)/2)).trans (le_max_right (a-1) _)
      constructor <;> linarith

def dualLabels (a b : ℚ) : Bool × Bool :=
  if a ≥ b+1 then (false,false) else if b ≥ a+1 then (true,true) else (false,true)
def pairBase (y z : Bool) : ℚ := if y=z then 1 else 1/2
def valLabel (a b : ℚ) (y : Bool) : ℚ := if y then b else a

theorem stage_dual (a b : ℚ) :
    let l := (dualLabels a b).1
    let r := (dualLabels a b).2
    stageValue a b = (valLabel a b l + valLabel a b r)/2 - pairBase l r := by
  dsimp [dualLabels]
  by_cases ha : a ≥ b+1
  · simp [ha,valLabel,pairBase,stageValue]
    have h1 : b-1 ≤ a-1 := by linarith
    have h2 : (a+b-1)/2 ≤ a-1 := by linarith
    exact ⟨by linarith,h2⟩
  · by_cases hb : b ≥ a+1
    · simp [ha,hb,valLabel,pairBase,stageValue]
      have h1 : a-1 ≤ b-1 := by linarith
      have h2 : (a+b-1)/2 ≤ b-1 := by linarith
      rw [max_eq_left h2,max_eq_right h1]
    · simp [ha,hb,valLabel,pairBase,stageValue]
      have h1 : a-1 ≤ (a+b-1)/2 := by linarith
      have h2 : b-1 ≤ (a+b-1)/2 := by linarith
      rw [max_eq_right h2,max_eq_right h1]
      ring

/-- A finite max with an explicit attained argument. -/
def fmax {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℚ) : ℚ :=
  (s.image f).max' (hs.image f)
theorem le_fmax {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℚ) {x : α}
    (hx : x ∈ s) : f x ≤ fmax s hs f := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
theorem fmax_attains {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℚ) :
    ∃ x ∈ s, f x = fmax s hs f :=
  Finset.mem_image.mp (Finset.max'_mem _ _)

def centers (U : Perturbation n) (z : Point n) : Finset (Point n) :=
  Finset.univ.filter (fun x => U x z)
theorem centers_nonempty (U : Perturbation n) (hU : Reflexive U) (z : Point n) :
    (centers U z).Nonempty := ⟨z,by simp [centers,hU z]⟩

def rewardCount (U : Perturbation n) (h : Predictor n) (S : List (Observation n)) : Nat :=
  S.length - robustCost U h S

def bestReward (U : Perturbation n) (H : Class n) (S : List (Observation n)) : Nat :=
  (Finset.univ.filter H).sup (fun h => rewardCount U h S)

theorem best_ge (U : Perturbation n) (H : Class n) (S : List (Observation n)) (h : Predictor n)
    (hh : H h) : rewardCount U h S ≤ bestReward U H S :=
  Finset.le_sup (f := fun h => rewardCount U h S) (by simp [hh])

def branchVal (U : Perturbation n) (hU : Reflexive U)
    (f : List (Observation n) → ℚ) (hist : List (Observation n)) (z : Point n) (y : Bool) : ℚ :=
  fmax (centers U z) (centers_nonempty U hU z) (fun x => f (hist++[⟨z,x,y⟩]))
def localVal (U : Perturbation n) (hU : Reflexive U)
    (f : List (Observation n) → ℚ) (hist : List (Observation n)) (z : Point n) : ℚ :=
  stageValue (branchVal U hU f hist z false) (branchVal U hU f hist z true)
def gameValue (U : Perturbation n) (H : Class n) (hU : Reflexive U) [Nonempty (Point n)] :
    Nat → List (Observation n) → ℚ
  | 0,hist => bestReward U H hist
  | k+1,hist => fmax Finset.univ Finset.univ_nonempty (localVal U hU (gameValue U H hU k) hist)

def oneProb (U : Perturbation n) (H : Class n) (hU : Reflexive U) [Nonempty (Point n)]
    (T : Nat) (hist : List (Observation n)) (z : Point n) : ℚ :=
  let k := T-(hist.length+1)
  probOne (branchVal U hU (gameValue U H hU k) hist z false)
    (branchVal U hU (gameValue U H hU k) hist z true)

theorem oneProb_bounds (U : Perturbation n) (H : Class n) (hU : Reflexive U)
    [Nonempty (Point n)] (T : Nat) (hist : List (Observation n)) (z : Point n) :
    0 ≤ oneProb U H hU T hist z ∧ oneProb U H hU T hist z ≤ 1 := probOne_bounds _ _

theorem game_step (U : Perturbation n) (H : Class n) (hU : Reflexive U)
    [Nonempty (Point n)] (T : Nat) (hist : List (Observation n)) (o : Observation n)
    (hl : hist.length < T) (ho : U o.clean o.perturbed) :
    gameValue U H hU (T-(hist.length+1)) (hist++[o]) -
      correctProb (oneProb U H hU T hist o.perturbed) o.label ≤
      gameValue U H hU (T-hist.length) hist := by
  let k := T-(hist.length+1)
  let f := gameValue U H hU k
  have he : T-hist.length = k+1 := by dsimp [k]; omega
  rw [he,gameValue]
  have h1 : f (hist++[o]) ≤ branchVal U hU f hist o.perturbed o.label := by
    cases o
    exact le_fmax _ _ _ (by simp [centers,ho])
  have h2 : branchVal U hU f hist o.perturbed o.label -
      correctProb (oneProb U H hU T hist o.perturbed) o.label ≤
      localVal U hU f hist o.perturbed := by
    have hx := stage_primal (branchVal U hU f hist o.perturbed false)
      (branchVal U hU f hist o.perturbed true)
    cases h : o.label
    · simpa [oneProb,k,f,localVal,h] using hx.1
    · simpa [oneProb,k,f,localVal,h] using hx.2
  have h3 := le_fmax Finset.univ Finset.univ_nonempty (localVal U hU f hist) (Finset.mem_univ o.perturbed)
  change f (hist++[o]) - correctProb _ _ ≤ _
  linarith

def expectedCorrect (U : Perturbation n) (H : Class n) (hU : Reflexive U)
    [Nonempty (Point n)] (T : Nat) : List (Observation n) → List (Observation n) → ℚ
  | _,[] => 0
  | hist,o::S => correctProb (oneProb U H hU T hist o.perturbed) o.label +
    expectedCorrect U H hU T (hist++[o]) S

theorem game_telescopes (U : Perturbation n) (H : Class n) (hU : Reflexive U)
    [Nonempty (Point n)] (T : Nat) (hist S : List (Observation n))
    (hlen : hist.length+S.length=T) (hleg : LegalSequence U S) :
    (bestReward U H (hist++S):ℚ) - expectedCorrect U H hU T hist S ≤
      gameValue U H hU (T-hist.length) hist := by
  induction S generalizing hist with
  | nil =>
    have hh : T-hist.length=0 := by simp at hlen; omega
    simp [hh,expectedCorrect,gameValue]
  | cons o S ih =>
    have hl : hist.length<T := by simp at hlen; omega
    have hstep := game_step U H hU T hist o hl (hleg o (by simp))
    have htail := ih (hist++[o]) (by simp at hlen ⊢; omega)
      (fun a ha => hleg a (by simp [ha]))
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,List.append_assoc,
      List.singleton_append] at htail
    simp only [expectedCorrect]
    linarith

/-- Binary dual tree, with fair branch coin; same-label nodes may use
deterministic duplicated observation. -/
inductive DTree (n : Nat) : Type
  | leaf
  | fork (a b : Observation n) (left right : DTree n)

def LegalTree (U : Perturbation n) : Nat → DTree n → Prop
  | 0,.leaf => True
  | k+1,.fork a b l r =>
    a.perturbed=b.perturbed ∧ U a.clean a.perturbed ∧ U b.clean b.perturbed ∧
    LegalTree U k l ∧ LegalTree U k r
  | _,_ => False

def dualReward (U : Perturbation n) (H : Class n) :
    DTree n → List (Observation n) → ℚ
  | .leaf,hist => bestReward U H hist
  | .fork a b l r,hist =>
    (dualReward U H l (hist++[a])+dualReward U H r (hist++[b]))/2 - pairBase a.label b.label

theorem game_dual (U : Perturbation n) (H : Class n) (hU : Reflexive U)
    [Nonempty (Point n)] (k : Nat) (hist : List (Observation n)) :
    ∃ tree, LegalTree U k tree ∧ dualReward U H tree hist = gameValue U H hU k hist := by
  induction k generalizing hist with
  | zero => exact ⟨.leaf,trivial,rfl⟩
  | succ k ih =>
    let f := gameValue U H hU k
    obtain ⟨z,hz,hval⟩ := fmax_attains Finset.univ Finset.univ_nonempty (localVal U hU f hist)
    let a := branchVal U hU f hist z false
    let b := branchVal U hU f hist z true
    let y0 := (dualLabels a b).1
    let y1 := (dualLabels a b).2
    obtain ⟨x0,hx0,hv0⟩ := fmax_attains (centers U z) (centers_nonempty U hU z) (fun x => f (hist++[⟨z,x,y0⟩]))
    obtain ⟨x1,hx1,hv1⟩ := fmax_attains (centers U z) (centers_nonempty U hU z) (fun x => f (hist++[⟨z,x,y1⟩]))
    let o0 : Observation n := ⟨z,x0,y0⟩
    let o1 : Observation n := ⟨z,x1,y1⟩
    obtain ⟨l,hl,hwl⟩ := ih (hist++[o0])
    obtain ⟨r,hr,hwr⟩ := ih (hist++[o1])
    refine ⟨.fork o0 o1 l r,⟨rfl,by simpa [centers] using hx0,by simpa [centers] using hx1,hl,hr⟩,?_⟩
    change (dualReward U H l (hist++[o0])+dualReward U H r (hist++[o1]))/2-pairBase y0 y1 = _
    rw [hwl,hwr]
    change (f (hist++[o0])+f (hist++[o1]))/2-pairBase y0 y1 = _
    rw [hv0,hv1]
    have hbranch (y : Bool) : branchVal U hU f hist z y = valLabel a b y := by cases y <;> rfl
    change (branchVal U hU f hist z y0+branchVal U hU f hist z y1)/2-pairBase y0 y1 = _
    rw [hbranch,hbranch, ← stage_dual]
    exact hval

end
end RobustRegret


-- === Expert.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
noncomputable section
open Classical
variable {n : Nat}

def observedDeficits (U : Perturbation n) (h : Predictor n) (A : OnlineLearner n) :
    List (Observation n) → List (Observation n) → Nat
  | _, [] => 0
  | hist,o::S => (if Certified U h o.clean o.label ∧ A hist o.perturbed ≠ o.label then 1 else 0) +
    observedDeficits U h A (hist++[o]) S

theorem advance_append (U : Perturbation n) (V : Class n) (r : Nat)
    (p s : List (Observation n)) (mask : List Bool) :
    advance U V r (p++s) mask =
      advance U (advance U V r p mask).1 (advance U V r p mask).2 s (mask.drop p.length) := by
  induction p generalizing mask V r with
  | nil => simp [advance]
  | cons o p ih =>
    cases mask with
    | nil => simpa [advance] using ih V r []
    | cons b mask =>
      cases b <;> simp [advance,ih]

theorem advance_drop_cons (U : Perturbation n) (V : Class n) (r : Nat)
    (p : List (Observation n)) (mask : List Bool) (o : Observation n) :
    advance U V r (p++[o]) mask =
      advance U (advance U V r p mask).1 (advance U V r p mask).2 [o] (mask.drop p.length) :=
  advance_append U V r p [o] mask

theorem expert_deficits (U : Perturbation n) (V : Class n) (d : Nat) (mask : List Bool)
    (h : Predictor n) (hist S : List (Observation n)) :
    observedDeficits U h (maskedExpert U V d mask) hist S =
      runDeficits U h (advance U V d hist mask).1 (advance U V d hist mask).2 S (mask.drop hist.length) := by
  induction S generalizing hist with
  | nil => rfl
  | cons o S ih =>
    simp only [observedDeficits, maskedExpert]
    rw [ih,advance_drop_cons]
    simp only [List.length_append,List.length_singleton,← List.drop_drop]
    cases hd : mask.drop hist.length with
    | nil =>
      simp [runDeficits,advance,isDeficit]
      by_cases htest : Certified U h o.clean o.label ∧
        predicts U (advance U V d hist mask).1 (advance U V d hist mask).2 o.perturbed ≠ o.label <;> simp [htest]
    | cons b bs =>
      cases b <;> simp [runDeficits,advance,isDeficit] <;>
        by_cases htest : Certified U h o.clean o.label ∧
          predicts U (advance U V d hist mask).1 (advance U V d hist mask).2 o.perturbed ≠ o.label <;> simp [htest]

theorem expert_deficits_initial (U : Perturbation n) (V : Class n) (d : Nat) (mask : List Bool)
    (h : Predictor n) (S : List (Observation n)) :
    observedDeficits U h (maskedExpert U V d mask) [] S = runDeficits U h V d S mask := by
  simpa [advance] using expert_deficits U V d mask h [] S

theorem foldl_seed {α : Type} (xs : List α) (f : α → Nat) (u v : Nat) :
    xs.foldl (fun a x => a+f x) (u+v) = u+xs.foldl (fun a x => a+f x) v := by
  induction xs generalizing v with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [Nat.add_assoc,ih]

theorem nsum_cons {α : Type} (a : α) (xs : List α) (f : α → Nat) :
    nsum (a::xs) f = f a+nsum xs f := by
  unfold nsum
  simp only [List.foldl_cons,zero_add]
  simpa using foldl_seed xs f (f a) 0

theorem online_le_robust_deficit (U : Perturbation n) (h : Predictor n) (A : OnlineLearner n)
    (hist S : List (Observation n)) :
    onlineMistakes A hist S ≤ robustCost U h S + observedDeficits U h A hist S := by
  induction S generalizing hist with
  | nil => simp [onlineMistakes,robustCost,nsum,observedDeficits]
  | cons o S ih =>
    unfold robustCost at *
    rw [nsum_cons]
    simp only [onlineMistakes,observedDeficits]
    have htail := ih (hist++[o])
    by_cases hc : Certified U h o.clean o.label <;>
      by_cases hm : A hist o.perturbed = o.label <;> simp [hc,hm] <;> omega

theorem robustCost_le_length (U : Perturbation n) (h : Predictor n) (S : List (Observation n)) :
    robustCost U h S ≤ S.length := by
  induction S with
  | nil => simp [robustCost,nsum]
  | cons o S ih =>
    unfold robustCost at *
    rw [nsum_cons]
    by_cases hc : Certified U h o.clean o.label <;> simp [hc] <;> omega
theorem rewardCount_cons (U : Perturbation n) (h : Predictor n) (o : Observation n)
    (S : List (Observation n)) :
    rewardCount U h (o::S) =
      (if Certified U h o.clean o.label then 1 else 0) + rewardCount U h S := by
  have hle := robustCost_le_length U h S
  unfold rewardCount robustCost at *
  rw [nsum_cons,List.length_cons]
  by_cases hc : Certified U h o.clean o.label <;> simp [hc] <;> omega

end
end RobustRegret


-- === Martingale.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical
variable {n : Nat}

structure Round (n : Nat) where
  actual : Observation n
  alternative : Observation n
abbrev Trace (n : Nat) := List (Round n)

def actuals (s : Trace n) : List (Observation n) := s.map Round.actual
def expect : DTree n → (Trace n → ℝ) → ℝ
  | .leaf,f => f []
  | .fork a b l r,f =>
      (expect l (fun s => f (⟨a,b⟩::s)) + expect r (fun s => f (⟨b,a⟩::s)))/2

theorem expect_const (tr : DTree n) (c : ℝ) : expect tr (fun _ => c) = c := by
  induction tr with
  | leaf => rfl
  | fork a b l r ihl ihr => rw [expect,ihl,ihr]; ring
theorem expect_mono (tr : DTree n) (f g : Trace n → ℝ) (h : ∀ s, f s ≤ g s) :
    expect tr f ≤ expect tr g := by
  induction tr generalizing f g with
  | leaf => exact h []
  | fork a b l r ihl ihr =>
    have hl := ihl (fun s => f (⟨a,b⟩::s)) (fun s => g (⟨a,b⟩::s)) (fun s => h _)
    have hr := ihr (fun s => f (⟨b,a⟩::s)) (fun s => g (⟨b,a⟩::s)) (fun s => h _)
    simp only [expect]; linarith
theorem expect_add (tr : DTree n) (f g : Trace n → ℝ) :
    expect tr (fun s => f s+g s) = expect tr f+expect tr g := by
  induction tr generalizing f g with
  | leaf => rfl
  | fork a b l r ihl ihr =>
    simp only [expect,ihl,ihr]; ring
theorem expect_mul (tr : DTree n) (c : ℝ) (f : Trace n → ℝ) :
    expect tr (fun s => c*f s) = c*expect tr f := by
  induction tr generalizing f with
  | leaf => rfl
  | fork a b l r ihl ihr =>
    simp only [expect,ihl,ihr]; ring
theorem expect_sum {α : Type} (tr : DTree n) (S : Finset α) (f : α → Trace n → ℝ) :
    expect tr (fun path => ∑ i ∈ S,f i path) = ∑ i ∈ S,expect tr (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [expect_const]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi,expect_add,ih]
def prob (tr : DTree n) (p : Trace n → Prop) : ℝ :=
  expect tr (fun s => if p s then 1 else 0)
theorem prob_bounds (tr : DTree n) (p : Trace n → Prop) : 0 ≤ prob tr p ∧ prob tr p ≤ 1 := by
  constructor
  · rw [← expect_const tr 0]
    apply expect_mono; intro; split <;> norm_num
  · rw [← expect_const tr 1]
    apply expect_mono; intro; split <;> norm_num
theorem prob_markov (tr : DTree n) (f : Trace n → ℝ) (hf : ∀ s, 0 ≤ f s) (a : ℝ) (ha : 0 < a) :
    prob tr (fun s => a < f s) ≤ expect tr f/a := by
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm,prob,← expect_mul]
  apply expect_mono
  intro s
  split <;> simp_all <;> linarith
theorem prob_exp_markov (tr : DTree n) (f : Trace n → ℝ) (a : ℝ)
    (h : expect tr (fun s => Real.exp (f s)) ≤ 1) :
    prob tr (fun s => a < f s) ≤ Real.exp (-a) := by
  have h1 := prob_markov tr (fun s => Real.exp (f s)) (by intro; positivity) (Real.exp a) (by positivity)
  have he : (fun s => Real.exp a < Real.exp (f s)) = (fun s => a < f s) := by
    funext; exact propext Real.exp_lt_exp
  rw [he] at h1
  rw [Real.exp_neg]
  exact h1.trans (by simpa [one_div] using div_le_div_of_nonneg_right h (Real.exp_pos a).le)

/-- Expectation over only paths satisfying the recursive legality
predicate; useful for pointwise claims requiring a valid trace. -/
def Follows : DTree n → Trace n → Prop
  | .leaf,s => s=[]
  | .fork a b l r,s => (∃ t, s=⟨a,b⟩::t ∧ Follows l t) ∨
                       (∃ t, s=⟨b,a⟩::t ∧ Follows r t)
theorem expect_mono_follows (tr : DTree n) (f g : Trace n → ℝ)
    (h : ∀ s, Follows tr s → f s ≤ g s) :
    expect tr f ≤ expect tr g := by
  induction tr generalizing f g with
  | leaf => exact h [] rfl
  | fork a b l r ihl ihr =>
    have hl := ihl (fun s => f (⟨a,b⟩::s)) (fun s => g (⟨a,b⟩::s))
      (fun s hs => h _ (Or.inl ⟨s,rfl,hs⟩))
    have hr := ihr (fun s => f (⟨b,a⟩::s)) (fun s => g (⟨b,a⟩::s))
      (fun s hs => h _ (Or.inr ⟨s,rfl,hs⟩))
    simp only [expect]; linarith

theorem follows_legal (U : Perturbation n) (T : Nat) (tr : DTree n) (s : Trace n)
    (ht : LegalTree U T tr) (hs : Follows tr s) :
    (actuals s).length=T ∧ LegalSequence U (actuals s) := by
  induction T generalizing tr s with
  | zero =>
    cases tr with
    | leaf => simp [Follows] at hs; subst s; simp [actuals,LegalSequence]
    | fork => contradiction
  | succ T ih =>
    cases tr with
    | leaf => contradiction
    | fork a b l r =>
      rcases ht with ⟨hab,ha,hb,hl,hr⟩
      rcases hs with ⟨s',rfl,hs'⟩|⟨s',rfl,hs'⟩
      · have h := ih l s' hl hs'
        simp only [actuals,List.map_cons,List.length_cons] at *
        exact ⟨by omega,fun o ho => by
          rcases List.mem_cons.mp ho with rfl|ho
          · exact ha
          · exact h.2 o ho⟩
      · have h := ih r s' hr hs'
        simp only [actuals,List.map_cons,List.length_cons] at *
        exact ⟨by omega,fun o ho => by
          rcases List.mem_cons.mp ho with rfl|ho
          · exact hb
          · exact h.2 o ho⟩

def corr (A : OnlineLearner n) (hist : List (Observation n)) (o : Observation n) : ℝ :=
  if A hist o.perturbed=o.label then 1 else 0
def center (A : OnlineLearner n) (hist : List (Observation n)) (a b : Observation n) : ℝ :=
  (corr A hist a-corr A hist b)/2
def M (A : OnlineLearner n) : List (Observation n) → Trace n → ℝ
  | _,[] => 0
  | hist,o::S => center A hist o.actual o.alternative + M A (hist++[o.actual]) S
def D (A B : OnlineLearner n) : List (Observation n) → Trace n → ℝ
  | _,[] => 0
  | hist,o::S => (corr A hist o.actual-corr B hist o.actual)^2+D A B (hist++[o.actual]) S

theorem center_symm (A : OnlineLearner n) (hist : List (Observation n)) (a b : Observation n) :
    center A hist b a = -center A hist a b := by unfold center; ring
theorem center_sq (A : OnlineLearner n) (hist : List (Observation n)) (a b : Observation n) :
    (center A hist a b)^2 ≤ 1/4 := by
  unfold center corr
  split <;> split <;> norm_num

theorem pair_sq (A B : OnlineLearner n) (hist : List (Observation n)) (a b : Observation n)
    (hab : a.perturbed=b.perturbed) :
    (corr A hist a - corr B hist a)^2=(corr A hist b-corr B hist b)^2 ∧
    (center A hist a b-center B hist a b)^2 ≤ (corr A hist a-corr B hist a)^2 := by
  unfold center corr
  rw [← hab]
  cases ha : A hist a.perturbed <;> cases hb : B hist a.perturbed <;>
    cases hy : a.label <;> cases hz : b.label <;> norm_num [ha,hb,hy,hz]

theorem exp_avg_bound (u : ℝ) : (Real.exp u+Real.exp (-u))/2 ≤ Real.exp (u^2/2) := by
  rw [← Real.cosh_eq]
  exact Real.cosh_le_exp_half_sq u

theorem mgf_single (U : Perturbation n) (T : Nat) (tr : DTree n) (ht : LegalTree U T tr)
    (A : OnlineLearner n) (hist : List (Observation n)) (θ : ℝ) :
    expect tr (fun s => Real.exp (θ*M A hist s)) ≤ Real.exp ((T:ℝ)*θ^2/8) := by
  induction T generalizing tr hist with
  | zero =>
    cases tr with
    | leaf => simp [expect,M]
    | fork => contradiction
  | succ T ih =>
    cases tr with
    | leaf => contradiction
    | fork a b l r =>
      rcases ht with ⟨hab,ha,hb,hl,hr⟩
      have hleft := ih l hl (hist++[a])
      have hright := ih r hr (hist++[b])
      let u := θ*center A hist a b
      have hL : expect l (fun s => Real.exp (θ*M A hist (⟨a,b⟩::s))) ≤
          Real.exp u * Real.exp ((T:ℝ)*θ^2/8) := by
        simp only [M]
        simp_rw [mul_add,Real.exp_add]
        rw [expect_mul]
        exact mul_le_mul_of_nonneg_left hleft (Real.exp_pos _).le
      have hR : expect r (fun s => Real.exp (θ*M A hist (⟨b,a⟩::s))) ≤
          Real.exp (-u) * Real.exp ((T:ℝ)*θ^2/8) := by
        simp only [M, center_symm A hist a b]
        simp_rw [mul_add,Real.exp_add,mul_neg]
        rw [expect_mul]
        exact mul_le_mul_of_nonneg_left hright (Real.exp_pos _).le
      have hu : u^2/2 ≤ θ^2/8 := by
        dsimp [u]; rw [mul_pow]
        have hx := mul_le_mul_of_nonneg_left (center_sq A hist a b) (sq_nonneg θ)
        linarith
      have hav := (exp_avg_bound u).trans (Real.exp_le_exp.mpr hu)
      simp only [expect]
      calc
        _ ≤ (Real.exp u+Real.exp (-u))/2*Real.exp ((T:ℝ)*θ^2/8) := by linarith
        _ ≤ Real.exp (θ^2/8)*Real.exp ((T:ℝ)*θ^2/8) :=
          mul_le_mul_of_nonneg_right hav (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

theorem mgf_pair (U : Perturbation n) (T : Nat) (tr : DTree n) (ht : LegalTree U T tr)
    (A B : OnlineLearner n) (hist : List (Observation n)) (θ : ℝ) :
    expect tr (fun s => Real.exp (θ*(M A hist s-M B hist s)-θ^2*D A B hist s/2)) ≤ 1 := by
  induction T generalizing tr hist with
  | zero =>
    cases tr with
    | leaf => simp [expect,M,D]
    | fork => contradiction
  | succ T ih =>
    cases tr with
    | leaf => contradiction
    | fork a b l r =>
      rcases ht with ⟨hab,ha,hb,hl,hr⟩
      have hleft := ih l hl (hist++[a])
      have hright := ih r hr (hist++[b])
      let v := θ*(center A hist a b-center B hist a b)
      let w := θ^2*(corr A hist a-corr B hist a)^2/2
      have hp := pair_sq A B hist a b hab
      have hL : expect l (fun s => Real.exp (θ*(M A hist (⟨a,b⟩::s)-M B hist (⟨a,b⟩::s))-θ^2*D A B hist (⟨a,b⟩::s)/2)) ≤
          Real.exp (v-w) := by
        have he (s : Trace n) : θ*(M A hist (⟨a,b⟩::s)-M B hist (⟨a,b⟩::s))-θ^2*D A B hist (⟨a,b⟩::s)/2 =
            (v-w)+(θ*(M A (hist++[a]) s-M B (hist++[a]) s)-θ^2*D A B (hist++[a]) s/2) := by
          simp only [M,D,v,w]; ring
        simp_rw [he,Real.exp_add]
        rw [expect_mul]
        simpa using mul_le_mul_of_nonneg_left hleft (Real.exp_pos (v-w)).le
      have hR : expect r (fun s => Real.exp (θ*(M A hist (⟨b,a⟩::s)-M B hist (⟨b,a⟩::s))-θ^2*D A B hist (⟨b,a⟩::s)/2)) ≤
          Real.exp (-v-w) := by
        have he (s : Trace n) : θ*(M A hist (⟨b,a⟩::s)-M B hist (⟨b,a⟩::s))-θ^2*D A B hist (⟨b,a⟩::s)/2 =
            (-v-w)+(θ*(M A (hist++[b]) s-M B (hist++[b]) s)-θ^2*D A B (hist++[b]) s/2) := by
          simp only [M,D,center_symm A hist a b,center_symm B hist a b,← hp.1,v,w]; ring
        simp_rw [he,Real.exp_add]
        rw [expect_mul]
        simpa using mul_le_mul_of_nonneg_left hright (Real.exp_pos (-v-w)).le
      have hw : v^2/2 ≤ w := by
        dsimp [v,w]; rw [mul_pow]
        have hx := mul_le_mul_of_nonneg_left hp.2 (sq_nonneg θ)
        linarith
      simp only [expect]
      calc
        _ ≤ (Real.exp (v-w)+Real.exp (-v-w))/2 := by linarith
        _ = (Real.exp v+Real.exp (-v))/2 * Real.exp (-w) := by
          simp [sub_eq_add_neg,Real.exp_add]; ring
        _ ≤ Real.exp (v^2/2)*Real.exp (-w) :=
          mul_le_mul_of_nonneg_right (exp_avg_bound v) (Real.exp_pos _).le
        _ ≤ 1 := by rw [← Real.exp_add,← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)

end
end RobustRegret


-- === Pathwise.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical
variable {n : Nat}

def baseR (a b : Observation n) : ℝ := (pairBase a.label b.label : ℚ)
def baseSum : Trace n → ℝ
  | [] => 0
  | o::S => baseR o.actual o.alternative + baseSum S

def totalCorr (A : OnlineLearner n) : List (Observation n) → Trace n → ℝ
  | _,[] => 0
  | hist,o::S => corr A hist o.actual + totalCorr A (hist++[o.actual]) S

def WExpert (A : OnlineLearner n) (s : Trace n) : ℝ :=
  totalCorr A [] s - baseSum s
def WHyp (U : Perturbation n) (h : Predictor n) (s : Trace n) : ℝ :=
  (rewardCount U h (actuals s):ℝ)-baseSum s

def hypCorr (U : Perturbation n) (h : Predictor n) (o : Observation n) : ℝ :=
  if Certified U h o.clean o.label then 1 else 0
def hyDistance (U : Perturbation n) (h : Predictor n) (A : OnlineLearner n) :
    List (Observation n) → Trace n → ℝ
  | _,[] => 0
  | hist,o::S => (corr A hist o.actual-hypCorr U h o.actual)^2+
      hyDistance U h A (hist++[o.actual]) S

def matchesPerturbed (s : Trace n) : Prop :=
  ∀ o ∈ s, o.actual.perturbed=o.alternative.perturbed

theorem follows_matches (U : Perturbation n) (T : Nat) (tr : DTree n) (s : Trace n)
    (ht : LegalTree U T tr) (hs : Follows tr s) : matchesPerturbed s := by
  induction T generalizing tr s with
  | zero =>
    cases tr with
    | leaf => simp [Follows] at hs; subst s; simp [matchesPerturbed]
    | fork => contradiction
  | succ T ih =>
    cases tr with
    | leaf => contradiction
    | fork a b l r =>
      rcases ht with ⟨hab,ha,hb,hl,hr⟩
      rcases hs with ⟨s',rfl,hs'⟩|⟨s',rfl,hs'⟩
      · have h := ih l s' hl hs'
        intro o ho
        rcases List.mem_cons.mp ho with rfl|ho
        · exact hab
        · exact h o ho
      · have h := ih r s' hr hs'
        intro o ho
        rcases List.mem_cons.mp ho with rfl|ho
        · exact hab.symm
        · exact h o ho

theorem correct_minus_base (A : OnlineLearner n) (hist : List (Observation n))
    (a b : Observation n) (hab : a.perturbed=b.perturbed) :
    corr A hist a - baseR a b ≤ center A hist a b := by
  unfold center corr baseR pairBase
  rw [← hab]
  cases h : A hist a.perturbed <;> cases ha : a.label <;> cases hb : b.label <;> norm_num [h,ha,hb]

theorem W_le_M_aux (A : OnlineLearner n) (hist : List (Observation n)) (s : Trace n)
    (hs : matchesPerturbed s) : totalCorr A hist s-baseSum s ≤ M A hist s := by
  induction s generalizing hist with
  | nil => simp [totalCorr,baseSum,M]
  | cons o s ih =>
    have hh := ih (hist++[o.actual]) (fun a ha => hs a (by simp [ha]))
    have h1 := correct_minus_base A hist o.actual o.alternative (hs o (by simp))
    simp only [totalCorr,baseSum,M]
    linarith

theorem W_le_M (A : OnlineLearner n) (s : Trace n) (hs : matchesPerturbed s) :
    WExpert A s ≤ M A [] s := W_le_M_aux A [] s hs

theorem hDist_identity (U : Perturbation n) (h : Predictor n) (A : OnlineLearner n)
    (hist : List (Observation n)) (s : Trace n) :
    hyDistance U h A hist s = totalCorr A hist s-(rewardCount U h (actuals s):ℝ)+
      2*(observedDeficits U h A hist (actuals s):ℝ) := by
  induction s generalizing hist with
  | nil => simp [hyDistance,totalCorr,actuals,rewardCount,robustCost,nsum,observedDeficits]
  | cons o s ih =>
    simp only [hyDistance,totalCorr,actuals,List.map_cons,rewardCount_cons,observedDeficits,Nat.cast_add]
    rw [ih]
    simp only [actuals]
    unfold hypCorr corr
    by_cases hc : Certified U h o.actual.clean o.actual.label <;>
      by_cases hp : A hist o.actual.perturbed = o.actual.label <;> simp [hc,hp] <;> ring

theorem hyp_le_expert_deficit (U : Perturbation n) (h : Predictor n) (A : OnlineLearner n)
    (hist : List (Observation n)) (s : Trace n) :
    (rewardCount U h (actuals s):ℝ) ≤ totalCorr A hist s +
      (observedDeficits U h A hist (actuals s):ℝ) := by
  induction s generalizing hist with
  | nil => simp [totalCorr,actuals,rewardCount,robustCost,nsum,observedDeficits]
  | cons o s ih =>
    have ht := ih (hist++[o.actual])
    simp only [totalCorr,actuals,List.map_cons,rewardCount_cons,observedDeficits,Nat.cast_add]
    simp only [actuals] at ht ⊢
    unfold corr
    by_cases hc : Certified U h o.actual.clean o.actual.label <;>
      by_cases hp : A hist o.actual.perturbed = o.actual.label <;> simp [hc,hp] <;> linarith

theorem D_triangle_hyp (U : Perturbation n) (h : Predictor n) (A B : OnlineLearner n)
    (hist : List (Observation n)) (s : Trace n) :
    D A B hist s ≤ hyDistance U h A hist s+hyDistance U h B hist s := by
  induction s generalizing hist with
  | nil => simp [D,hyDistance]
  | cons o s ih =>
    have ht := ih (hist++[o.actual])
    simp only [D,hyDistance]
    unfold hypCorr corr
    by_cases hc : Certified U h o.actual.clean o.actual.label <;>
      by_cases ha : A hist o.actual.perturbed=o.actual.label <;>
      by_cases hb : B hist o.actual.perturbed=o.actual.label <;> simp [hc,ha,hb] <;> linarith

theorem path_localize (U : Perturbation n) (h : Predictor n) (A : OnlineLearner n)
    (s : Trace n) (hs : matchesPerturbed s) (hw : 0 ≤ WHyp U h s)
    (B F : ℝ) (hM : M A [] s≤B)
    (hF : (observedDeficits U h A [] (actuals s):ℝ)≤F) :
    hyDistance U h A [] s ≤ B+2*F := by
  have hw' := W_le_M A s hs
  have hm := hDist_identity U h A [] s
  unfold WExpert WHyp at *
  linarith

theorem telescope_increments (f : Nat → ℝ) (J : Nat) :
    f J = f 0 + ∑ j ∈ Finset.range J, (f (j+1)-f j) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ,← add_assoc,← ih]; ring

/-- The deterministic chaining step after finding a good chain.
It depends on one-sided deficits only, not total label disagreements. -/
theorem chain_pathwise (U : Perturbation n) (h : Predictor n) (s : Trace n)
    (hs : matchesPerturbed s) (hw : 0 ≤ WHyp U h s)
    (J : Nat) (A : Nat → OnlineLearner n) (B F lam a : Nat → ℝ)
    (hM : ∀ j≤J, M (A j) [] s≤B j)
    (hF : ∀ j≤J, (observedDeficits U h (A j) [] (actuals s):ℝ)≤F j)
    (hlam : ∀ j<J, 0≤lam j)
    (hinc : ∀ j<J, M (A (j+1)) [] s-M (A j) [] s≤
      lam j*D (A (j+1)) (A j) [] s+a j/lam j) :
    WHyp U h s ≤ B 0+F J+∑ j ∈ Finset.range J,
      (lam j*(B (j+1)+B j+2*F (j+1)+2*F j)+a j/lam j) := by
  have hdist (j : Nat) (hj : j<J) :
      D (A (j+1)) (A j) [] s ≤ B (j+1)+B j+2*F (j+1)+2*F j := by
    have h1 := path_localize U h (A (j+1)) s hs hw _ _ (hM _ (by omega)) (hF _ (by omega))
    have h2 := path_localize U h (A j) s hs hw _ _ (hM _ (by omega)) (hF _ (by omega))
    have h3 := D_triangle_hyp U h (A (j+1)) (A j) [] s
    linarith
  have hinc' (j : Nat) (hj : j<J) :
      M (A (j+1)) [] s-M (A j) [] s≤
        lam j*(B (j+1)+B j+2*F (j+1)+2*F j)+a j/lam j :=
    (hinc j hj).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hdist j hj) (hlam j hj)) _)
  have hsum := Finset.sum_le_sum (s:=Finset.range J) (fun j hj=>hinc' j (Finset.mem_range.mp hj))
  have htel := telescope_increments (fun j => M (A j) [] s) J
  have hfinish := hyp_le_expert_deficit U h (A J) [] s
  have hwJ := W_le_M (A J) s hs
  have hm0 := hM 0 (Nat.zero_le _)
  have hfJ := hF J (Nat.le_refl _)
  unfold WHyp WExpert at *
  linarith

def payoff (U : Perturbation n) (H : Class n) (hist : List (Observation n)) (s : Trace n) : ℝ :=
  (bestReward U H (hist++actuals s):ℝ)-baseSum s

theorem dualReward_expect (U : Perturbation n) (H : Class n) (tr : DTree n) (hist : List (Observation n)) :
    (dualReward U H tr hist : ℝ) = expect tr (payoff U H hist) := by
  induction tr generalizing hist with
  | leaf => simp [dualReward,expect,payoff,actuals,baseSum]
  | fork a b l r ihl ihr =>
    simp only [dualReward,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,expect,ihl,ihr]
    have hL (s : Trace n) : payoff U H hist (⟨a,b⟩::s) = payoff U H (hist++[a]) s-baseR a b := by
      simp [payoff,actuals,baseSum,List.append_assoc,baseR]; ring
    have hR (s : Trace n) : payoff U H hist (⟨b,a⟩::s) = payoff U H (hist++[b]) s-baseR a b := by
      simp [payoff,actuals,baseSum,List.append_assoc,baseR,pairBase,eq_comm]; ring
    simp_rw [hL,hR,sub_eq_add_neg,expect_add,expect_const]
    unfold baseR
    ring

end
end RobustRegret


-- === Select.lean ===
namespace RobustRegret
open scoped BigOperators
noncomputable section
open Classical
variable {α : Type} (E : Finset α)

def mMass (w : α → ℝ) (P : α → Prop) : ℝ :=
  ∑ x ∈ E, if P x then w x else 0
def pMass (w v : α → ℝ) (P : α → α → Prop) : ℝ :=
  ∑ x ∈ E, w x * mMass E v (P x)

theorem mMass_nonneg (w : α → ℝ) (hw : ∀ x,0≤w x) (P : α → Prop) :
    0≤mMass E w P := Finset.sum_nonneg (fun x _ => by split <;> simp [hw])
theorem mMass_mono (w : α → ℝ) (hw : ∀ x,0≤w x) (P Q : α → Prop)
    (h : ∀ x,P x→Q x) : mMass E w P≤mMass E w Q := by
  apply Finset.sum_le_sum
  intro x hx
  by_cases hp : P x
  · simp [hp,h x hp]
  · by_cases hq : Q x <;> simp [hp,hq,hw]
theorem subtract_bad (w : α → ℝ) (hw : ∀ x,0≤w x) (G B L : α → Prop) :
    mMass E w G ≤ mMass E w (fun x => G x ∧ ¬B x ∧ ¬L x)+mMass E w B+mMass E w L := by
  unfold mMass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hg : G x <;> by_cases hb : B x <;> by_cases hl : L x <;>
    simp [hg,hb,hl,hw] <;> linarith [hw x]

def reach (G Bad : Nat → α → Prop) (BadPair : Nat → α → α → Prop) : Nat → α → Prop
  | 0,x => G 0 x ∧ ¬Bad 0 x
  | j+1,x => G (j+1) x ∧ ¬Bad (j+1) x ∧
    ∃ y ∈ E, reach G Bad BadPair j y ∧ ¬BadPair j x y

theorem lost_mass_bound (w v : α → ℝ) (hw : ∀ x,0≤w x) (hv : ∀ x,0≤v x)
    (R : α → Prop) (BadPair : α → α → Prop) (a b : ℝ) (ha : 0<a)
    (hr : a/2 ≤ mMass E v R)
    (hp : pMass E w v BadPair ≤ a*b/16) :
    mMass E w (fun x => ¬∃ y∈E,R y ∧ ¬BadPair x y) ≤ b/8 := by
  let L := fun x => ¬∃ y∈E,R y ∧ ¬BadPair x y
  have hl (x : α) (hx : L x) : a/2≤mMass E v (BadPair x) := by
    apply hr.trans
    unfold mMass
    apply Finset.sum_le_sum
    intro y hy
    by_cases hyR : R y
    · have hbad : BadPair x y := by
        by_contra hbad
        exact hx ⟨y,hy,hyR,hbad⟩
      simp [hyR,hbad]
    · by_cases hbad : BadPair x y <;> simp [hyR,hbad,hv]
  have hsum : mMass E w L * (a/2) ≤ pMass E w v BadPair := by
    unfold mMass pMass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    by_cases he : L x
    · simp only [if_pos he]
      rw [mul_comm (w x) (a/2)]
      nlinarith [mul_le_mul_of_nonneg_left (hl x he) (hw x)]
    · simp only [if_neg he,zero_mul]
      exact mul_nonneg (hw x) (mMass_nonneg E v hv _)
  change mMass E w L ≤ b/8
  have hmul : mMass E w L * (a/2) ≤ (b/8)*(a/2) := by linarith [hsum.trans hp]
  exact le_of_mul_le_mul_right hmul (by positivity)

theorem reach_mass (w : Nat → α → ℝ) (g : Nat → ℝ)
    (G Bad : Nat → α → Prop) (BadPair : Nat → α → α → Prop)
    (hw : ∀ j x,0≤w j x) (hg : ∀ j,0<g j)
    (J : Nat)
    (hG : ∀ j≤J, g j ≤ mMass E (w j) (G j))
    (hBad : ∀ j≤J, mMass E (w j) (Bad j) ≤ g j/16)
    (hPair : ∀ j<J, pMass E (w (j+1)) (w j) (BadPair j) ≤ g j*g (j+1)/16) :
    g J/2≤mMass E (w J) (reach E G Bad BadPair J) := by
  induction J with
  | zero =>
    have h := subtract_bad E (w 0) (hw 0) (G 0) (Bad 0) (fun _ => False)
    have he : (fun x => G 0 x ∧ ¬Bad 0 x ∧ ¬False) = reach E G Bad BadPair 0 := by
      funext x; apply propext; simp [reach]
    have hz : mMass E (w 0) (fun _ => False) = 0 := by simp [mMass]
    rw [he,hz,add_zero] at h
    linarith [hG 0 (Nat.le_refl _),hBad 0 (Nat.le_refl _),hg 0]
  | succ j ih =>
    have hprev := ih (fun k hk=>hG k (by omega)) (fun k hk=>hBad k (by omega))
      (fun k hk=>hPair k (by omega))
    let L := fun x => ¬∃ y∈E,reach E G Bad BadPair j y ∧ ¬BadPair j x y
    have hLost := lost_mass_bound E (w (j+1)) (w j) (hw _) (hw _) _ _ _ _
      (hg j) hprev (hPair j (by omega))
    have hlarge := subtract_bad E (w (j+1)) (hw _) (G (j+1)) (Bad (j+1)) L
    have he : (fun x => G (j+1) x ∧ ¬Bad (j+1) x ∧ ¬L x) = reach E G Bad BadPair (j+1) := by
      funext x; apply propext
      simp [L,reach]
    rw [he] at hlarge
    change mMass E (w (j+1)) L ≤ _ at hLost
    linarith [hG (j+1) (Nat.le_refl _),hBad (j+1) (Nat.le_refl _),hg (j+1)]

theorem reach_chain (G Bad : Nat → α → Prop) (BadPair : Nat → α → α → Prop) (J : Nat)
    (v : α) (hv : v∈E) (hr : reach E G Bad BadPair J v) :
    ∃ A : Nat → α, A J=v ∧ (∀ j≤J,A j∈E ∧ G j (A j) ∧ ¬Bad j (A j)) ∧
      ∀ j<J, ¬BadPair j (A (j+1)) (A j) := by
  induction J generalizing v with
  | zero =>
    refine ⟨fun _=>v,rfl,?_,?_⟩
    · intro j hj
      have he : j=0 := by omega
      subst j
      exact ⟨hv,hr.1,hr.2⟩
    · intro j hj; omega
  | succ J ih =>
    obtain ⟨hG,hB,y,hy,hyreach,hPair⟩ := hr
    obtain ⟨A,hA,hGood,hEdges⟩ := ih y hy hyreach
    let B := fun j => if j=J+1 then v else A j
    refine ⟨B,by simp [B],?_,?_⟩
    · intro j hj
      by_cases he : j=J+1
      · subst j
        simp [B,hv,hG,hB]
      · simpa [B,he] using hGood j (by omega)
    · intro j hj
      by_cases he : j=J
      · subst j; simpa [B,hA] using hPair
      · have he' : j+1≠J+1 := by omega
        have he'' : j≠J+1 := by omega
        simpa [B,he,he',he''] using hEdges j (by omega)

theorem select_chain (w : Nat → α → ℝ) (g : Nat → ℝ)
    (G Bad : Nat → α → Prop) (BadPair : Nat → α → α → Prop)
    (hw : ∀ j x,0≤w j x) (hg : ∀ j,0<g j)
    (J : Nat)
    (hG : ∀ j≤J, g j ≤ mMass E (w j) (G j))
    (hBad : ∀ j≤J, mMass E (w j) (Bad j) ≤ g j/16)
    (hPair : ∀ j<J, pMass E (w (j+1)) (w j) (BadPair j) ≤ g j*g (j+1)/16) :
    ∃ A : Nat → α, (∀ j≤J,A j∈E ∧ G j (A j) ∧ ¬Bad j (A j)) ∧
      ∀ j<J, ¬BadPair j (A (j+1)) (A j) := by
  have hM := reach_mass E w g G Bad BadPair hw hg J hG hBad hPair
  have hex : ∃ v∈E,reach E G Bad BadPair J v := by
    by_contra! hn
    have hzero : mMass E (w J) (reach E G Bad BadPair J)=0 := by
      unfold mMass
      exact Finset.sum_eq_zero (fun v hv=>by simp [hn v hv])
    rw [hzero] at hM
    linarith [hg J]
  obtain ⟨v,hv,hvr⟩ := hex
  obtain ⟨A,_,h1,h2⟩ := reach_chain E G Bad BadPair J v hv hvr
  exact ⟨A,h1,h2⟩

end
end RobustRegret


-- === Tail.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical
variable {n : Nat} {α : Type}

theorem prob_mono (tr : DTree n) (P Q : Trace n → Prop) (h : ∀ s, P s→Q s) :
    prob tr P≤prob tr Q := by
  apply expect_mono
  intro s
  by_cases hp : P s
  · simp [hp,h s hp]
  · by_cases hq : Q s <;> simp [hp,hq]

theorem single_tail (U : Perturbation n) (T : Nat) (hT : 0<T) (tr : DTree n)
    (ht : LegalTree U T tr) (A : OnlineLearner n) (a : ℝ) (ha : 0<a) :
    prob tr (fun s => Real.sqrt ((T:ℝ)*a/2)<M A [] s) ≤ Real.exp (-a) := by
  let B := Real.sqrt ((T:ℝ)*a/2)
  let theta := 4*B/T
  have hTr : 0<(T:ℝ) := by exact_mod_cast hT
  have hB : 0<B := by dsimp [B]; positivity
  have hBs : B^2=(T:ℝ)*a/2 := Real.sq_sqrt (by positivity)
  have htheta : 0<theta := by dsimp [theta]; positivity
  have he : theta*B-(T:ℝ)*theta^2/8=a := by
    dsimp [theta]
    field_simp
    nlinarith [hBs]
  let f := fun s : Trace n => theta*M A [] s-(T:ℝ)*theta^2/8
  have hmg := mgf_single U T tr ht A [] theta
  have hf : expect tr (fun s=>Real.exp (f s))≤1 := by
    dsimp [f]
    simp_rw [sub_eq_add_neg,add_comm (theta*M A [] _),Real.exp_add]
    rw [expect_mul]
    calc
      _ ≤ Real.exp (-((T:ℝ)*theta^2/8))*Real.exp ((T:ℝ)*theta^2/8) :=
        mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  refine (prob_mono tr _ (fun s=>a<f s) (fun s hs => ?_)).trans (prob_exp_markov tr f a hf)
  change B<M A [] s at hs
  dsimp [f]; rw [← he]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left hs htheta) _

theorem D_nonneg (A B : OnlineLearner n) (hist : List (Observation n)) (s : Trace n) :
    0≤D A B hist s := by
  induction s generalizing hist with
  | nil => simp [D]
  | cons o s ih => exact add_nonneg (sq_nonneg _) (ih _)

theorem pair_tail (U : Perturbation n) (T : Nat) (tr : DTree n)
    (ht : LegalTree U T tr) (A B : OnlineLearner n) (l a : ℝ) (hl : 0<l) :
    prob tr (fun s => l*D A B [] s+a/l<M A [] s-M B [] s) ≤ Real.exp (-a) := by
  let f := fun s : Trace n => l*(M A [] s-M B [] s)-l^2*D A B [] s/2
  have he : expect tr (fun s => Real.exp (f s))≤1 := mgf_pair U T tr ht A B [] l
  refine (prob_mono tr _ (fun s=>a<f s) (fun s hs=>?_)).trans (prob_exp_markov tr f a he)
  have hx := mul_lt_mul_of_pos_left hs hl
  have hh : l*(a/l)=a := by field_simp
  rw [mul_add,hh,← mul_assoc,← pow_two] at hx
  have hD : 0≤l^2*D A B [] s := mul_nonneg (sq_nonneg _) (D_nonneg _ _ _ _)
  dsimp [f]; linarith

theorem expect_mMass (tr : DTree n) (E : Finset α) (w : α → ℝ) (P : Trace n → α → Prop) :
    expect tr (fun s => mMass E w (P s)) = ∑ x ∈ E,w x*prob tr (fun s=>P s x) := by
  unfold mMass
  rw [expect_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have he (s : Trace n) : (if P s x then w x else 0) = w x*(if P s x then 1 else 0) := by
    split <;> simp_all
  simp_rw [he,expect_mul,prob]

theorem expect_pMass (tr : DTree n) (E : Finset α) (w v : α → ℝ) (P : Trace n → α → α → Prop) :
    expect tr (fun s => pMass E w v (P s)) =
      ∑ x ∈ E,∑ y ∈ E,w x*v y*prob tr (fun s=>P s x y) := by
  unfold pMass
  rw [expect_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [expect_mul,expect_mMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  ring

theorem mass_tail (tr : DTree n) (E : Finset α) (w : α → ℝ) (P : Trace n → α → Prop)
    (hw : ∀ x,0≤w x) (hs : ∑ x ∈ E,w x=1)
    (p a : ℝ) (ha : 0<a) (hp : ∀ x∈E,prob tr (fun s=>P s x)≤p) :
    prob tr (fun s=>a<mMass E w (P s))≤p/a := by
  have h1 := prob_markov tr (fun s=>mMass E w (P s)) (fun s=>mMass_nonneg E w hw _) a ha
  rw [expect_mMass] at h1
  apply h1.trans
  apply div_le_div_of_nonneg_right _ ha.le
  calc
    _ ≤ ∑ x ∈ E,w x*p := Finset.sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hp x hx) (hw x))
    _ = p := by rw [← Finset.sum_mul,hs,one_mul]

theorem pairmass_tail (tr : DTree n) (E : Finset α) (w v : α → ℝ) (P : Trace n → α → α → Prop)
    (hw : ∀ x,0≤w x) (hv : ∀ x,0≤v x) (ws : ∑ x ∈ E,w x=1) (vs : ∑ x ∈ E,v x=1)
    (p a : ℝ) (ha : 0<a) (hp : ∀ x∈E,∀ y∈E,prob tr (fun s=>P s x y)≤p) :
    prob tr (fun s=>a<pMass E w v (P s))≤p/a := by
  have hnn (s : Trace n) : 0≤pMass E w v (P s) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (mMass_nonneg E v hv _))
  have h1 := prob_markov tr (fun s=>pMass E w v (P s)) hnn a ha
  rw [expect_pMass] at h1
  apply h1.trans
  apply div_le_div_of_nonneg_right _ ha.le
  calc
    _ ≤ ∑ x ∈ E,∑ y ∈ E,w x*v y*p := Finset.sum_le_sum (fun x hx=>
      Finset.sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hp x hx y hy) (mul_nonneg (hw x) (hv y))))
    _ = p := by simp only [mul_assoc,← Finset.sum_mul,← Finset.mul_sum,vs,ws,one_mul]

theorem prob_union {ι : Type} (tr : DTree n) (I : Finset ι) (P : ι → Trace n → Prop) :
    prob tr (fun s=>∃ i∈I,P i s)≤∑ i ∈ I,prob tr (P i) := by
  unfold prob
  rw [← expect_sum]
  apply expect_mono
  intro s
  by_cases h : ∃ i∈I,P i s
  · obtain ⟨i,hi,hp⟩ := h
    have he : (∃ j∈I,P j s) := ⟨i,hi,hp⟩
    simp only [if_pos he]
    have h1 := Finset.single_le_sum (s:=I) (f:=fun j => if P j s then (1:ℝ) else 0)
      (fun j _=>by split <;> norm_num) hi
    simpa [hp] using h1
  · simp only [if_neg h]
    exact Finset.sum_nonneg (fun _ _=>by split <;> norm_num)

theorem prob_or (tr : DTree n) (P Q : Trace n → Prop) :
    prob tr (fun s=>P s∨Q s)≤prob tr P+prob tr Q := by
  unfold prob
  rw [← expect_add]
  apply expect_mono
  intro s
  by_cases hp : P s <;> by_cases hq : Q s <;> simp [hp,hq]

end
end RobustRegret


-- === Scales.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical

theorem four_interval (q : Nat) (hq : 0<q) : ∃ J : Nat, 4^J≤q ∧ q<4^(J+1) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hsmall : q<4
    · exact ⟨0,by simp; omega,hsmall⟩
    · have hq4 : 0<q/4 := Nat.div_pos (by omega) (by decide)
      obtain ⟨J,h1,h2⟩ := ih (q/4) (Nat.div_lt_self hq (by decide)) hq4
      refine ⟨J+1,?_,?_⟩
      · rw [pow_succ]
        exact (Nat.le_div_iff_mul_le (by decide : 0<4)).mp h1
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0<4)).mp h2

theorem scales_exist (T d : Nat) (hd : 0<d) (hdt : d≤T) :
    ∃ J : Nat, d*4^J≤T ∧ T<d*4^(J+1) := by
  obtain ⟨J,h1,h2⟩ := four_interval (T/d) (Nat.div_pos hdt hd)
  refine ⟨J,?_,?_⟩
  · have := (Nat.le_div_iff_mul_le hd).mp h1
    simpa [Nat.mul_comm] using this
  · have := (Nat.div_lt_iff_lt_mul hd).mp h2
    simpa [Nat.mul_comm] using this

def scaleM (T d j : Nat) := T/(d*4^j)
def sScale (T d j : Nat) : ℝ := d * scaleM T d j
def gExp (d j : Nat) := d*(2*j+3)
def gScale (d j : Nat) : ℝ := (1/2:ℝ)^gExp d j

theorem scaleM_pos (T d J j : Nat) (hd : 0<d) (hJ : d*4^J≤T) (hj : j≤J) :
    0<scaleM T d j := by
  unfold scaleM
  apply Nat.div_pos _ (by positivity)
  exact (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) hj)).trans hJ
theorem scaleM_mul (T d j : Nat) : d*scaleM T d j*4^j≤T := by
  unfold scaleM
  have h := Nat.div_mul_le_self T (d*4^j)
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
theorem scaleM_le (T d j : Nat) : d*scaleM T d j≤T := by
  have h := scaleM_mul T d j
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans h
theorem sScale_bound (T d j : Nat) : sScale T d j≤(T:ℝ)/4^j := by
  apply (le_div_iff₀ (by positivity : 0<(4:ℝ)^j)).mpr
  unfold sScale
  exact_mod_cast scaleM_mul T d j
theorem terminal_scale (T d J : Nat) (hd : 0<d) (hJ : T<d*4^(J+1)) :
    sScale T d J≤4*d := by
  unfold sScale scaleM
  have hden : 0<d*4^J := by positivity
  have hm : T/(d*4^J)<4 := by
    apply (Nat.div_lt_iff_lt_mul hden).mpr
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hJ
  have hmr : (T/(d*4^J):Nat)≤4 := by omega
  have hx : ((T/(d*4^J):Nat):ℝ) ≤ 4 := by exact_mod_cast hmr
  have hmul := mul_le_mul_of_nonneg_left hx (show 0≤(d:ℝ) by positivity)
  simpa [mul_comm] using hmul

theorem scale_ratio_lower (T d J j : Nat) (hd : 0<d) (hJ : d*4^J≤T) (hj : j≤J) :
    (1/2:ℝ)^(2*j+1) ≤ (d:ℝ)*scaleM T d j/T := by
  have hm := scaleM_pos T d J j hd hJ hj
  have hden : 0<d*4^j := by positivity
  have hT : 0<T := lt_of_lt_of_le (by positivity : 0<d*4^J) hJ
  let m := scaleM T d j
  have hrem := Nat.mod_lt T hden
  have hdiv := Nat.mod_add_div T (d*4^j)
  have he : T<2*(d*4^j)*m := by
    have h1 : d*4^j ≤ d*4^j*m := by exact Nat.le_mul_of_pos_right _ hm
    have h2 : T%(d*4^j)+(d*4^j)*m=T := hdiv
    rw [show 2*(d*4^j)*m=2*((d*4^j)*m) by ring]
    omega
  have hr : (T:ℝ) ≤ 2*(4:ℝ)^j*((d:ℝ)*m) := by
    have hh : (T:ℝ)<2*((d:ℝ)*4^j)*m := by exact_mod_cast he
    linarith only [hh]
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  have h4 : 0<(2*(4:ℝ)^j) := by positivity
  have hf : 1/(2*(4:ℝ)^j)≤(d:ℝ)*m/T := by
    apply (le_div_iff₀ hT').mpr
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ h4).mpr (by simpa [mul_comm,mul_left_comm,mul_assoc] using hr)
  rw [show (1/2:ℝ)^(2*j+1)=1/(2*(4:ℝ)^j) by
    rw [pow_succ,pow_mul]; norm_num; rw [div_pow,one_pow]; field_simp]
  exact hf

theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  exact Real.exp_one_lt_three.le.trans (by norm_num)

theorem scale_cover (T d J j : Nat) (hd : 0<d) (hJ : d*4^J≤T) (hj : j≤J)
    {n : Nat} (U : Perturbation n) (V : Class n) (h : Predictor n) (S : List (Observation n))
    (hlen : S.length=T) (hbound : RobustLitAtMost V U d) (hh : V h) (hleg : LegalSequence U S) :
    gScale d j ≤ mMass (masks T d) (prior T d (scaleM T d j))
      (fun mask => runDeficits U h V d S mask ≤ d*scaleM T d j) := by
  let m := scaleM T d j
  have hm : 0<m := scaleM_pos T d J j hd hJ hj
  have hZ := massZ_bound T d m hd hm (scaleM_le T d j)
  have hcov := cover_mass U V h S d m hm hbound hh hleg
  rw [hlen] at hcov
  have hZp := prior_Z_pos T d m hm
  have hA := scale_ratio_lower T d J j hd hJ hj
  have hpow : (gScale d j)*Real.exp d ≤ ((d:ℝ)*m/T)^d := by
    have hpow1 := pow_le_pow_left₀ (show 0≤(1/2:ℝ)^(2*j+1) by positivity) hA d
    have hpow2 : Real.exp d ≤ (4:ℝ)^d := by
      rw [show Real.exp (d:ℝ)=(Real.exp 1)^d by rw [← Real.exp_nat_mul,mul_one]]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_four d
    calc
      _ ≤ gScale d j*(4:ℝ)^d := mul_le_mul_of_nonneg_left hpow2 (by unfold gScale; positivity)
      _ = ((1/2:ℝ)^(2*j+1))^d := by
        unfold gScale gExp
        rw [← pow_mul,show d*(2*j+3)=(2*j+1)*d+2*d by ring,pow_add,pow_mul (1/2:ℝ) 2 d]
        norm_num
        rw [mul_assoc,← mul_pow]
        norm_num
      _ ≤ _ := hpow1
  have hel : gScale d j≤(m:ℝ)^d/massZ T d m := by
    apply (le_div_iff₀ hZp).mpr
    have h1 := mul_le_mul_of_nonneg_right hpow hZp.le
    have h2 : gScale d j*massZ T d m * Real.exp d ≤ (m:ℝ)^d * Real.exp d := by
      calc
        _ = (gScale d j*Real.exp d)*massZ T d m := by ring
        _ ≤ _ := h1.trans hZ
    exact le_of_mul_le_mul_right h2 (Real.exp_pos _)
  refine hel.trans ?_
  unfold mMass
  rw [Finset.sum_filter] at hcov
  refine hcov.trans_eq ?_
  apply Finset.sum_congr rfl
  intro mask hmem
  dsimp [m]
  by_cases he : runDeficits U h V d S mask ≤ d*scaleM T d j <;> simp [he]

end
end RobustRegret


-- === Numeric.lean ===
namespace RobustRegret
open scoped BigOperators
noncomputable section
open Classical

def aSingle (d t j : Nat) : ℝ := (gExp d j + j + t + 8 : Nat)
def aPair (d t j : Nat) : ℝ := (gExp d j+gExp d (j+1)+j+t+8 : Nat)
def threshold (T d t j : Nat) : ℝ := Real.sqrt ((T:ℝ)*aSingle d t j/2)
def distanceBound (T d t j : Nat) : ℝ :=
  threshold T d t (j+1)+threshold T d t j+2*sScale T d (j+1)+2*sScale T d j
def stepLam (T d t j : Nat) : ℝ := Real.sqrt (aPair d t j/distanceBound T d t j)
def Rroot (T d : Nat) := Real.sqrt ((T:ℝ)*d)

theorem aSingle_pos (d t j : Nat) : 0<aSingle d t j := by unfold aSingle; positivity
theorem aPair_pos (d t j : Nat) : 0<aPair d t j := by unfold aPair; positivity
theorem threshold_pos (T d t j : Nat) (hT : 0<T) : 0<threshold T d t j := by unfold threshold; have := aSingle_pos d t j; positivity
theorem dist_pos (T d t j : Nat) (hT : 0<T) : 0<distanceBound T d t j := by
  unfold distanceBound
  have h1 := threshold_pos T d t j hT
  have h2 := threshold_pos T d t (j+1) hT
  have h3 : 0≤sScale T d j := by unfold sScale; positivity
  have h4 : 0≤sScale T d (j+1) := by unfold sScale; positivity
  linarith
theorem lam_pos (T d t j : Nat) (hT : 0<T) : 0<stepLam T d t j := by
  unfold stepLam; have := aPair_pos d t j; have := dist_pos T d t j hT; positivity
theorem aSingle_bound (d t j : Nat) (hd : 0<d) :
    aSingle d t j ≤ 20 * ((t:ℝ)+1)*d*(j+1) := by
  unfold aSingle gExp
  push_cast
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hj : 0≤(j:ℝ) := by positivity
  have ht : 0≤(t:ℝ) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hd') hj,mul_nonneg (sub_nonneg.mpr hd') ht,
    mul_nonneg (mul_nonneg ht hj) (sub_nonneg.mpr hd'), mul_nonneg ht hj]
theorem aPair_bound (d t j : Nat) (hd : 0<d) :
    aPair d t j ≤ 20*((t:ℝ)+1)*d*(j+2) := by
  unfold aPair gExp
  push_cast
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hj : 0≤(j:ℝ) := by positivity
  have ht : 0≤(t:ℝ) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hd') hj,mul_nonneg (sub_nonneg.mpr hd') ht,
    mul_nonneg (mul_nonneg ht hj) (sub_nonneg.mpr hd'), mul_nonneg ht hj]

theorem threshold_bound (T d t j : Nat) (hd : 0<d) :
    threshold T d t j ≤ 5*((t:ℝ)+1)*Rroot T d*(j+1) := by
  let b : ℝ := (t:ℝ)+1
  let k : ℝ := (j:ℝ)+1
  have hb : 1≤b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hk : 1≤k := by dsimp [k]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hR : (Rroot T d)^2=(T:ℝ)*d := Real.sq_sqrt (by positivity)
  have hB : (threshold T d t j)^2=(T:ℝ)*aSingle d t j/2 := Real.sq_sqrt (by have := aSingle_pos d t j; positivity)
  have ha : aSingle d t j≤20*b*d*k := aSingle_bound d t j hd
  have hmul := mul_le_mul_of_nonneg_left ha (show 0≤(T:ℝ) by positivity)
  have hbk : 1≤b*k := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hk)]
  have hbk2 : b*k≤(b*k)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hbk) (show 0≤b*k by positivity)]
  have hmul2 := mul_le_mul_of_nonneg_right hbk2 (show 0≤(T:ℝ)*d by positivity)
  have hsq : (threshold T d t j)^2≤(5*b*Rroot T d*k)^2 := by
    calc
      _ = (T:ℝ)*aSingle d t j/2 := hB
      _ ≤ 10*((T:ℝ)*d)*(b*k) := by linarith only [hmul]
      _ ≤ 25*((T:ℝ)*d)*(b*k)^2 := by
        nlinarith [hmul2,mul_nonneg (show 0≤(T:ℝ)*d by positivity) (sq_nonneg (b*k))]
      _ = _ := by rw [mul_pow,mul_pow,mul_pow,hR]; ring
  change threshold T d t j≤5*b*Rroot T d*k
  have hnon : 0≤5*b*Rroot T d*k := by unfold Rroot; positivity
  exact le_of_sq_le_sq hsq hnon

theorem distance_bound (T d t j : Nat) (hd : 0<d) :
    distanceBound T d t j ≤ 10*((t:ℝ)+1)*Rroot T d*(j+2)+4*(T:ℝ)/4^j := by
  have h1 := threshold_bound T d t j hd
  have h2 := threshold_bound T d t (j+1) hd
  have h3 := sScale_bound T d j
  have h4 := sScale_bound T d (j+1)
  rw [pow_succ] at h4
  push_cast at h2
  have h0 : 0≤(T:ℝ)/4^j := by positivity
  have h5 : (T:ℝ)/(4^j*4)=(T:ℝ)/4^j/4 := by field_simp
  rw [h5] at h4
  have hnon : 0≤((t:ℝ)+1)*Rroot T d := by unfold Rroot; positivity
  unfold distanceBound
  simp only [div_eq_mul_inv] at *
  nlinarith

theorem lam_identity (T d t j : Nat) (hT : 0<T) :
    (stepLam T d t j*distanceBound T d t j+aPair d t j/stepLam T d t j)^2 =
      4*distanceBound T d t j*aPair d t j := by
  let l := stepLam T d t j
  let k := distanceBound T d t j
  let a := aPair d t j
  have hl : 0<l := lam_pos T d t j hT
  have hk : 0<k := dist_pos T d t j hT
  have ha : 0<a := aPair_pos d t j
  have hsq : l^2=a/k := Real.sq_sqrt (by positivity)
  have hka : k*l^2=a := by
    rw [hsq]
    field_simp
  have had : a/l=l*k := by apply (div_eq_iff hl.ne').mpr; rw [← hka]; ring
  change (l*k+a/l)^2=4*k*a
  rw [had,← hka]; ring

theorem increment_bound (T d t j : Nat) (hd : 0<d) (hT : 0<T) :
    stepLam T d t j*distanceBound T d t j+aPair d t j/stepLam T d t j ≤
      40*((t:ℝ)+1)*Real.sqrt (Rroot T d*d)*(j+2) +
      24*((t:ℝ)+1)*Rroot T d*(j+2)/2^j := by
  let b : ℝ := (t:ℝ)+1
  let k : ℝ := (j:ℝ)+2
  let R := Rroot T d
  let X := 40*b*Real.sqrt (R*d)*k
  let Y := 24*b*R*k/2^j
  have hb : 1≤b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hk : 1≤k := by dsimp [k]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hR : 0≤R := Real.sqrt_nonneg _
  have hR2 : R^2=(T:ℝ)*d := Real.sq_sqrt (by positivity)
  have hX : 0≤X := by dsimp [X]; positivity
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hK := distance_bound T d t j hd
  have ha := aPair_bound d t j hd
  have hk0 := (dist_pos T d t j hT).le
  have ha0 := (aPair_pos d t j).le
  have hbnd : 4*distanceBound T d t j*aPair d t j ≤
      4*(10*b*R*k+4*(T:ℝ)/4^j)*(20*b*d*k) := by
    rw [mul_assoc (4:ℝ),mul_assoc (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hK ha ha0 (by positivity)) (by norm_num)
  have hX2 : X^2 = 1600*b^2*(R*d)*k^2 := by
    dsimp [X]
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hY2 : Y^2 = 576*b^2*((T:ℝ)*d)*k^2/4^j := by
    dsimp [Y]
    rw [div_pow,mul_pow,mul_pow,mul_pow,hR2,← pow_mul]
    have he : (2:ℝ)^(j*2)=(4:ℝ)^j := by rw [Nat.mul_comm,pow_mul]; norm_num
    rw [he]; ring
  have hb2 : b≤b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0≤b by positivity)]
  have hk2 : k≤k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0≤k by positivity)]
  have hbkk : b*k≤b^2*k^2 := mul_le_mul hb2 hk2 (by positivity) (by positivity)
  have h1 : 4*(10*b*R*k)*(20*b*d*k)≤X^2 := by
    rw [hX2]
    have hh : 0≤b^2*(R*d)*k^2 := by positivity
    nlinarith only [hh]
  have h2 : 4*(4*(T:ℝ)/4^j)*(20*b*d*k)≤Y^2 := by
    rw [hY2]
    have hp := mul_le_mul_of_nonneg_left hbkk (show 0≤((T:ℝ)*d)/4^j by positivity)
    have hnon : 0≤((T:ℝ)*d)/4^j*(b^2*k^2) := by positivity
    calc
      _ = 320*(((T:ℝ)*d)/4^j*(b*k)) := by ring
      _ ≤ 320*(((T:ℝ)*d)/4^j*(b^2*k^2)) := by linarith
      _ ≤ 576*(((T:ℝ)*d)/4^j*(b^2*k^2)) := by linarith only [hnon]
      _ = _ := by ring
  have hs := lam_identity T d t j hT
  have hsq : (stepLam T d t j*distanceBound T d t j+aPair d t j/stepLam T d t j)^2≤(X+Y)^2 := by
    rw [hs]
    calc
      _ ≤ 4*(10*b*R*k+4*(T:ℝ)/4^j)*(20*b*d*k) := hbnd
      _ = 4*(10*b*R*k)*(20*b*d*k)+4*(4*(T:ℝ)/4^j)*(20*b*d*k) := by ring
      _ ≤ X^2+Y^2 := add_le_add h1 h2
      _ ≤ (X+Y)^2 := by nlinarith [mul_nonneg hX hY]
  exact le_of_sq_le_sq hsq (add_nonneg hX hY)

theorem geom_sum (J : Nat) : (∑ j ∈ Finset.range J,((j:ℝ)+2)/2^j)≤6 := by
  have he (J : Nat) : (∑ j ∈ Finset.range J,((j:ℝ)+2)/2^j)=6-(2*(J:ℝ)+6)/2^J := by
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      push_cast
      field_simp
      <;> ring
  rw [he]; have : 0≤(2*(J:ℝ)+6)/2^J := by positivity
  linarith

theorem halfpower (J : Nat) : ((J:ℝ)+2)^2≤100*2^(J/2) := by
  have helper (q : Nat) : ((2:ℝ)*q+3)^2≤100*2^q := by
    induction q with
    | zero => norm_num
    | succ q ih =>
      by_cases h : q=0
      · subst q; norm_num
      · have hq : 1≤(q:ℝ) := by exact_mod_cast (show 1≤q by omega)
        have hsq : (2*((q:ℝ)+1)+3)^2≤2*(2*(q:ℝ)+3)^2 := by nlinarith
        push_cast
        calc
          _ ≤ 2*(2*(q:ℝ)+3)^2 := hsq
          _ ≤ 2*(100*2^q) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = _ := by rw [pow_succ]; ring
  have hj : (J:ℝ)≤2*(J/2:Nat)+1 := by exact_mod_cast (show J≤2*(J/2)+1 by omega)
  have h1 : ((J:ℝ)+2)^2≤(2*(J/2:Nat)+3:ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  exact h1.trans (helper (J/2))

theorem root_scale (T d J : Nat) (hJ : d*4^J≤T) (hd : 0<d) :
    Real.sqrt (Rroot T d*d) ≤ Rroot T d/2^(J/2) := by
  let R := Rroot T d
  have hR : 0<R := by
    dsimp [R,Rroot]
    have hT : 0<T := lt_of_lt_of_le (by positivity : 0<d*4^J) hJ
    positivity
  have hR2 : R^2=(T:ℝ)*d := Real.sq_sqrt (by positivity)
  have hp : (2:ℝ)^(2*(J/2))≤(2:ℝ)^J :=
    pow_le_pow_right₀ (by norm_num) (show 2*(J/2)≤J by omega)
  have hd' : (d:ℝ)*4^J≤T := by exact_mod_cast hJ
  have h1 : ((2:ℝ)^J*d)^2≤R^2 := by
    rw [hR2,mul_pow,← pow_mul,show J*2=2*J by omega,pow_mul]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hd' (show 0≤(d:ℝ) by positivity)]
  have h2 := le_of_sq_le_sq h1 hR.le
  have hp' : ((2:ℝ)^(J/2))^2≤(2:ℝ)^J := by rwa [← pow_mul,Nat.mul_comm]
  have h3 : ((2:ℝ)^(J/2))^2*(d:ℝ)≤R := (mul_le_mul_of_nonneg_right hp' (by positivity)).trans h2
  have h4 : R*d≤(R/2^(J/2))^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (by positivity : 0<((2:ℝ)^(J/2))^2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left h3 hR.le]
  change Real.sqrt (R*d)≤_
  exact le_of_sq_le_sq (by rwa [Real.sq_sqrt (by positivity)]) (by positivity)

theorem numeric_chain_bound (T d J t : Nat) (hd : 0<d) (hJ : d*4^J≤T)
    (hJ' : T<d*4^(J+1)) :
    threshold T d t 0+sScale T d J+
      ∑ j ∈ Finset.range J,(stepLam T d t j*distanceBound T d t j+aPair d t j/stepLam T d t j)
      ≤ 5000*((t:ℝ)+1)*Rroot T d := by
  let b := (t:ℝ)+1
  let R := Rroot T d
  have hb : 1≤b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hT : 0<T := lt_of_lt_of_le (by positivity : 0<d*4^J) hJ
  have hdT : d≤T := (Nat.le_mul_of_pos_right _ (by positivity : 0<4^J)).trans hJ
  have hR : 0≤R := Real.sqrt_nonneg _
  have hR2 : R^2=(T:ℝ)*d := Real.sq_sqrt (by positivity)
  have hdt : (d:ℝ)≤T := by exact_mod_cast hdT
  have hRd : (d:ℝ)≤R := by
    apply le_of_sq_le_sq _ hR
    rw [hR2,pow_two]
    exact mul_le_mul_of_nonneg_right hdt (by positivity)
  have hroot := root_scale T d J hJ hd
  have hsumJ : (∑ j ∈ Finset.range J,((j:ℝ)+2)) ≤ ((J:ℝ)+2)^2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range J,((J:ℝ)+2) := Finset.sum_le_sum (fun j hj=>by
        have hh : (j:ℝ)≤J := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hj))
        linarith)
      _ = (J:ℝ)*((J:ℝ)+2)  := by simp; ring
      _ ≤ _ := by nlinarith
  have hpow := halfpower J
  have hS : Real.sqrt (R*d)*(∑ j ∈ Finset.range J,((j:ℝ)+2))≤100*R := by
    calc
      _ ≤ (R/2^(J/2)) * ((J:ℝ)+2)^2 := mul_le_mul hroot hsumJ (by positivity) (by positivity)
      _ ≤ (R/2^(J/2)) * (100*2^(J/2)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _  := by field_simp <;> ring
  have hsum := Finset.sum_le_sum (s:=Finset.range J) (fun j _=>increment_bound T d t j hd hT)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  simp_rw [mul_div_assoc] at hsum
  rw [← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hSa : (40*b*Real.sqrt (R*d))*(∑ j ∈ Finset.range J,((j:ℝ)+2)) ≤ 4000*b*R := by
    have h := mul_le_mul_of_nonneg_left hS (show 0≤40*b by positivity)
    nlinarith only [h]
  have hSb := mul_le_mul_of_nonneg_left (geom_sum J) (show 0≤24*b*R by positivity)
  have hB0 := threshold_bound T d t 0 hd
  norm_num at hB0
  have hterm := terminal_scale T d J hd hJ'
  have hbr : R≤b*R := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) hR]
  dsimp [b,R] at *
  rw [Finset.sum_add_distrib]
  linarith

end
end RobustRegret


-- === Bounds.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical
variable {n : Nat}

def expHalf (m : Nat) : ℝ := (1/2:ℝ)^m
theorem expHalf_pos (m : Nat) : 0<expHalf m := by unfold expHalf; positivity
theorem exp_neg_le_half (m : Nat) : Real.exp (-(m:ℝ)) ≤ expHalf m := by
  rw [Real.exp_neg]
  have h1 : (1:ℝ)+1≤Real.exp 1 := by simpa [add_comm] using Real.add_one_le_exp (1:ℝ)
  have h2 : (2:ℝ)^m≤(Real.exp 1)^m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h3 : (2:ℝ)^m≤Real.exp m := by rw [← Real.exp_nat_mul,mul_one] at h2; exact h2
  unfold expHalf
  rw [div_pow,one_pow]
  simpa [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h3

theorem half_sum_le_two (J : Nat) : (∑ j ∈ Finset.range J,expHalf j)≤2 := by
  have h (J : Nat) : (∑ j ∈ Finset.range J,expHalf j)=2-2*expHalf J := by
    induction J with
    | zero => norm_num [expHalf]
    | succ J ih => rw [Finset.sum_range_succ,ih]; unfold expHalf; rw [pow_succ]; ring
  rw [h]; have := expHalf_pos J; linarith

def badS (T d t : Nat) (U : Perturbation n) (H : Class n) (j : Nat) (s : Trace n)
    (mask : List Bool) : Prop := threshold T d t j < M (maskedExpert U H d mask) [] s
def badP (T d t : Nat) (U : Perturbation n) (H : Class n) (j : Nat) (s : Trace n)
    (v w : List Bool) : Prop :=
  stepLam T d t j * D (maskedExpert U H d v) (maskedExpert U H d w) [] s +
    aPair d t j/stepLam T d t j <
      M (maskedExpert U H d v) [] s-M (maskedExpert U H d w) [] s

def pri (T d j : Nat) := prior T d (scaleM T d j)
def badEventS (T d t : Nat) (U : Perturbation n) (H : Class n) (j : Nat) (s : Trace n) : Prop :=
  gScale d j/16 < mMass (masks T d) (pri T d j) (badS T d t U H j s)
def badEventP (T d t : Nat) (U : Perturbation n) (H : Class n) (j : Nat) (s : Trace n) : Prop :=
  gScale d j*gScale d (j+1)/16 <
    pMass (masks T d) (pri T d (j+1)) (pri T d j) (badP T d t U H j s)

theorem badS_prob (T d J j t : Nat) (hd : 0<d) (hJ : d*4^J≤T) (hj : j≤J)
    (U : Perturbation n) (H : Class n) (tr : DTree n) (ht : LegalTree U T tr) :
    prob tr (badEventS T d t U H j)≤ expHalf (j+t+4) := by
  have hT : 0<T := lt_of_lt_of_le (by positivity : 0<d*4^J) hJ
  have hm := scaleM_pos T d J j hd hJ hj
  have hs := mass_tail tr (masks T d) (pri T d j) (fun s mask=>badS T d t U H j s mask)
    (prior_nonneg _ _ _ hm) (prior_sum _ _ _ hm) (Real.exp (-(aSingle d t j))) (gScale d j/16)
    (by unfold gScale; positivity)
    (fun x _=>single_tail U T hT tr ht (maskedExpert U H d x) (aSingle d t j) (aSingle_pos d t j))
  refine hs.trans ?_
  unfold aSingle gScale
  apply (div_le_iff₀ (by positivity : 0<(1/2:ℝ)^gExp d j/16)).mpr
  have h0 := exp_neg_le_half (gExp d j+j+t+8)
  refine h0.trans ?_
  unfold expHalf
  rw [show gExp d j+j+t+8=(j+t+4)+gExp d j+4 by omega,pow_add,pow_add]
  norm_num
  ring_nf
  rfl

theorem badP_prob (T d J j t : Nat) (hd : 0<d) (hJ : d*4^J≤T) (hj : j<J)
    (U : Perturbation n) (H : Class n) (tr : DTree n) (ht : LegalTree U T tr) :
    prob tr (badEventP T d t U H j)≤ expHalf (j+t+4) := by
  have hT : 0<T := lt_of_lt_of_le (by positivity : 0<d*4^J) hJ
  have hm0 := scaleM_pos T d J j hd hJ (by omega)
  have hm1 := scaleM_pos T d J (j+1) hd hJ (by omega)
  have hs := pairmass_tail tr (masks T d) (pri T d (j+1)) (pri T d j)
    (fun s v w=>badP T d t U H j s v w)
    (prior_nonneg _ _ _ hm1) (prior_nonneg _ _ _ hm0) (prior_sum _ _ _ hm1) (prior_sum _ _ _ hm0)
    (Real.exp (-(aPair d t j))) (gScale d j*gScale d (j+1)/16) (by unfold gScale; positivity)
    (fun v _ w _=>pair_tail U T tr ht (maskedExpert U H d v) (maskedExpert U H d w)
      (stepLam T d t j) (aPair d t j) (lam_pos T d t j hT))
  refine hs.trans ?_
  unfold aPair gScale
  apply (div_le_iff₀ (by positivity : 0<(1/2:ℝ)^gExp d j*(1/2:ℝ)^gExp d (j+1)/16)).mpr
  refine (exp_neg_le_half (gExp d j+gExp d (j+1)+j+t+8)).trans ?_
  unfold expHalf
  rw [show gExp d j+gExp d (j+1)+j+t+8=(j+t+4)+gExp d j+gExp d (j+1)+4 by omega,pow_add,pow_add,pow_add]
  norm_num
  ring_nf
  rfl

def badEvent (T d J t : Nat) (U : Perturbation n) (H : Class n) (s : Trace n) : Prop :=
  (∃ j∈Finset.range (J+1),badEventS T d t U H j s) ∨
  (∃ j∈Finset.range J,badEventP T d t U H j s)

theorem expHalf_sum_shift (L t : Nat) :
    (∑ j ∈ Finset.range L, expHalf (j+t+4))≤expHalf t/8 := by
  have he (j : Nat) : expHalf (j+t+4)=expHalf (t+4)*expHalf j := by
    unfold expHalf; rw [show j+t+4=(t+4)+j by omega,pow_add]
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hp := mul_le_mul_of_nonneg_left (half_sum_le_two L) (expHalf_pos (t+4)).le
  calc
    _ ≤ expHalf (t+4)*2 := hp
    _ = _ := by unfold expHalf; rw [pow_add]; norm_num; ring

theorem badEvent_prob (T d J t : Nat) (hd : 0<d) (hJ : d*4^J≤T)
    (U : Perturbation n) (H : Class n) (tr : DTree n) (ht : LegalTree U T tr) :
    prob tr (badEvent T d J t U H) ≤ expHalf t := by
  have h1 := prob_union tr (Finset.range (J+1)) (badEventS T d t U H)
  have h2 := prob_union tr (Finset.range J) (badEventP T d t U H)
  have h1' := Finset.sum_le_sum (s:=Finset.range (J+1)) (fun j hj=>
    badS_prob T d J j t hd hJ (by have := Finset.mem_range.mp hj; omega) U H tr ht)
  have h2' := Finset.sum_le_sum (s:=Finset.range J) (fun j hj=>
    badP_prob T d J j t hd hJ (Finset.mem_range.mp hj) U H tr ht)
  have ho := prob_or tr (fun s=>∃ j∈Finset.range (J+1),badEventS T d t U H j s)
    (fun s=>∃ j∈Finset.range J,badEventP T d t U H j s)
  have hs := expHalf_sum_shift (J+1) t
  have hp := expHalf_sum_shift J t
  have hnon := expHalf_pos t
  unfold badEvent
  linarith

theorem good_path_bound (T d J t : Nat) (hd : 0<d) (hJ : d*4^J≤T)
    (hJ' : T<d*4^(J+1)) (U : Perturbation n) (H : Class n)
    (hbound : RobustLitAtMost H U d) (h : Predictor n) (hh : H h)
    (s : Trace n) (hTlen : (actuals s).length=T) (hleg : LegalSequence U (actuals s))
    (hmatch : matchesPerturbed s) (hgood : ¬badEvent T d J t U H s) :
    WHyp U h s ≤ 5000*((t:ℝ)+1)*Rroot T d := by
  by_cases hw : 0≤WHyp U h s
  · let G := fun j mask => runDeficits U h H d (actuals s) mask ≤ d*scaleM T d j
    let Bad := fun j mask => badS T d t U H j s mask
    let Pair := fun j v w => badP T d t U H j s v w
    -- The generic selector accepts positive priors at every index; for indices
    -- above J use the terminal prior. These indices do not affect the chain.
    let w := fun j => pri T d (min j J)
    have hwgt (j : Nat) (mask : List Bool) : 0≤w j mask :=
      prior_nonneg _ _ _ (scaleM_pos T d J _ hd hJ (Nat.min_le_right _ _)) _
    have he (j : Nat) (hj : j≤J) : w j = pri T d j := by simp [w,min_eq_left hj]
    have hG (j : Nat) (hj : j≤J) : gScale d j≤mMass (masks T d) (w j) (G j) := by
      rw [he j hj]; exact scale_cover T d J j hd hJ hj U H h (actuals s) hTlen hbound hh hleg
    have hB (j : Nat) (hj : j≤J) : mMass (masks T d) (w j) (Bad j)≤gScale d j/16 := by
      rw [he j hj]
      by_contra! hbad
      exact hgood (Or.inl ⟨j,Finset.mem_range.mpr (by omega),hbad⟩)
    have hP (j : Nat) (hj : j<J) : pMass (masks T d) (w (j+1)) (w j) (Pair j)≤gScale d j*gScale d (j+1)/16 := by
      rw [he _ (by omega),he _ (by omega)]
      by_contra! hbad
      exact hgood (Or.inr ⟨j,Finset.mem_range.mpr hj,hbad⟩)
    obtain ⟨v,hv,hvp⟩ := select_chain (masks T d) w (gScale d) G Bad Pair hwgt
      (fun _=>by unfold gScale; positivity) J hG hB hP
    let A := fun j => maskedExpert U H d (v j)
    have hM (j : Nat) (hj : j≤J) : M (A j) [] s≤threshold T d t j := le_of_not_gt (hv j hj).2.2
    have hF (j : Nat) (hj : j≤J) :
        (observedDeficits U h (A j) [] (actuals s):ℝ)≤sScale T d j := by
      dsimp [A,sScale]
      rw [expert_deficits_initial]
      exact_mod_cast (hv j hj).2.1
    have hinc (j : Nat) (hj : j<J) : M (A (j+1)) [] s-M (A j) [] s≤
        stepLam T d t j*D (A (j+1)) (A j) [] s+aPair d t j/stepLam T d t j :=
      le_of_not_gt (hvp j hj)
    have hT : 0<T := lt_of_lt_of_le (by positivity : 0<d*4^J) hJ
    have hp := chain_pathwise U h s hmatch hw J A (threshold T d t) (sScale T d)
      (stepLam T d t) (aPair d t) hM hF (fun j _=>(lam_pos T d t j hT).le) hinc
    exact hp.trans (numeric_chain_bound T d J t hd hJ hJ')
  · exact (le_of_not_ge hw).trans (by unfold Rroot; positivity)

theorem baseSum_nonneg (s : Trace n) : 0≤baseSum s := by
  induction s with
  | nil => simp [baseSum]
  | cons o s ih =>
    have hb : 0≤baseR o.actual o.alternative := by unfold baseR pairBase; split <;> norm_num
    exact add_nonneg hb ih

theorem payoff_good_bound (T d J t : Nat) (hd : 0<d) (hJ : d*4^J≤T)
    (hJ' : T<d*4^(J+1)) (U : Perturbation n) (H : Class n)
    (hbound : RobustLitAtMost H U d) (tr : DTree n) (ht : LegalTree U T tr)
    (s : Trace n) (hfol : Follows tr s) (hgood : ¬badEvent T d J t U H s) :
    payoff U H [] s≤5000*((t:ℝ)+1)*Rroot T d := by
  obtain ⟨hlen,hleg⟩ := follows_legal U T tr s ht hfol
  have hm := follows_matches U T tr s ht hfol
  have hbest (h : Predictor n) (hh : H h) :=
    good_path_bound T d J t hd hJ hJ' U H hbound h hh s hlen hleg hm hgood
  let rhs := 5000*((t:ℝ)+1)*Rroot T d+baseSum s
  have hnbase := baseSum_nonneg s
  have hrhs : 0≤rhs := by dsimp [rhs]; apply add_nonneg (by unfold Rroot; positivity) hnbase
  have hb : (bestReward U H (actuals s):ℝ)≤rhs := by
    unfold bestReward
    generalize hS : (Finset.univ.filter H : Finset (Predictor n))=F
    have hsub : ∀ h∈F,H h := by intro h hh; have hx : h∈Finset.univ.filter H := hS ▸ hh; exact (Finset.mem_filter.mp hx).2
    clear hS
    induction F using Finset.induction_on with
    | empty => simp [hrhs]
    | insert h F hmem ih =>
      rw [Finset.sup_insert,Nat.cast_max,max_le_iff]
      exact ⟨by have hx := hbest h (hsub h (by simp)); unfold WHyp at hx; dsimp [rhs]; linarith,
        ih (fun h hh=>hsub h (Finset.mem_insert_of_mem hh))⟩
  unfold payoff
  simp only [List.nil_append]
  dsimp [rhs] at hb
  linarith

theorem payoff_tail (T d J t : Nat) (hd : 0<d) (hJ : d*4^J≤T)
    (hJ' : T<d*4^(J+1)) (U : Perturbation n) (H : Class n)
    (hbound : RobustLitAtMost H U d) (tr : DTree n) (ht : LegalTree U T tr) :
    prob tr (fun s=>5000*((t:ℝ)+1)*Rroot T d<payoff U H [] s)≤expHalf t := by
  have h : prob tr (fun s=>5000*((t:ℝ)+1)*Rroot T d<payoff U H [] s)≤prob tr (badEvent T d J t U H) := by
    unfold prob
    apply expect_mono_follows
    intro s hf
    by_cases hb : badEvent T d J t U H s
    · split <;> simp [hb]
    · have hle := payoff_good_bound T d J t hd hJ hJ' U H hbound tr ht s hf hb
      simp [hb,not_lt.mpr hle]
  exact h.trans (badEvent_prob T d J t hd hJ U H tr ht)

end
end RobustRegret


-- === Finish.lean ===
namespace RobustRegret
open CertifiedRobustness.LearningExtensions
open scoped BigOperators
noncomputable section
open Classical
variable {n : Nat}

theorem reward_le_length (U : Perturbation n) (H : Class n) (S : List (Observation n)) :
    bestReward U H S≤S.length := by
  unfold bestReward
  apply Finset.sup_le
  intro h hh
  unfold rewardCount; omega

theorem payoff_le_T (T : Nat) (U : Perturbation n) (H : Class n)
    (tr : DTree n) (ht : LegalTree U T tr) (s : Trace n) (hf : Follows tr s) :
    payoff U H [] s≤T := by
  have hlen := (follows_legal U T tr s ht hf).1
  have h := reward_le_length U H (actuals s)
  rw [hlen] at h
  have hn := baseSum_nonneg s
  unfold payoff
  simp only [List.nil_append]
  have hr : (bestReward U H (actuals s):ℝ)≤T := by exact_mod_cast h
  linarith

theorem point_tail_sum (L : Nat) (x R : ℝ) (hR : 0≤R) (hx : x≤R*((L:ℝ)+1)) :
    x≤R*(1+∑ i ∈ Finset.range L, if R*((i:ℝ)+1)<x then 1 else 0) := by
  induction L with
  | zero => simpa using hx
  | succ L ih =>
    by_cases h : x≤R*(L+1)
    · have h1 := ih h
      rw [Finset.sum_range_succ]
      have h2 : 0≤(if R*((L:ℝ)+1)<x then (1:ℝ) else 0) := by split <;> norm_num
      have h3 := mul_nonneg hR h2
      nlinarith
    · have hall : (∑ i ∈ Finset.range (L+1),if R*((i:ℝ)+1)<x then (1:ℝ) else 0)=L+1 := by
        calc
          _ = ∑ i ∈ Finset.range (L+1),(1:ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hn : (i:ℝ)≤L := by exact_mod_cast (show i≤L by have := Finset.mem_range.mp hi; omega)
            have hle : R*((i:ℝ)+1)≤R*(L+1) := mul_le_mul_of_nonneg_left (by linarith) hR
            simp [hle.trans_lt (lt_of_not_ge h)]
          _ = _ := by simp
      rw [hall]
      push_cast at hx
      linarith

theorem dual_regret_bound (T d : Nat) (hd : 0<d) (hdt : d≤T)
    (U : Perturbation n) (H : Class n) (hbound : RobustLitAtMost H U d)
    (tr : DTree n) (ht : LegalTree U T tr) :
    (dualReward U H tr []:ℝ)≤15000*Rroot T d := by
  obtain ⟨J,hJ,hJ'⟩ := scales_exist T d hd hdt
  let R := 5000*Rroot T d
  have hT : 0<T := hd.trans_le hdt
  have hroot : 1≤Rroot T d := by
    have hp : (1:ℝ)≤(T:ℝ)*d := by exact_mod_cast (Nat.mul_pos hT hd)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    simpa using hp
  have hR : 1≤R := by dsimp [R]; linarith
  have hR0 : 0≤R := by linarith
  rw [dualReward_expect]
  have hpoint : expect tr (payoff U H []) ≤
      expect tr (fun s => R*(1+∑ t ∈ Finset.range T,if R*((t:ℝ)+1)<payoff U H [] s then 1 else 0)) := by
    apply expect_mono_follows
    intro s hs
    have hx := payoff_le_T T U H tr ht s hs
    apply point_tail_sum T _ R hR0
    have hmul := mul_le_mul_of_nonneg_right hR (show 0≤(T:ℝ)+1 by positivity)
    linarith
  refine hpoint.trans ?_
  rw [expect_mul,expect_add,expect_const,expect_sum]
  change R*(1+∑ t ∈ Finset.range T,prob tr (fun s=>R*((t:ℝ)+1)<payoff U H [] s))≤_
  have htail (t : Nat) : prob tr (fun s=>R*((t:ℝ)+1)<payoff U H [] s)≤expHalf t := by
    have h := payoff_tail T d J t hd hJ hJ' U H hbound tr ht
    have he : (fun s : Trace n => R*((t:ℝ)+1)<payoff U H [] s) =
      (fun s=>5000*((t:ℝ)+1)*Rroot T d<payoff U H [] s) := by
      funext s; dsimp [R]; congr 1; ring
    rwa [he]
  have hs : (∑ t ∈ Finset.range T,prob tr (fun s=>R*((t:ℝ)+1)<payoff U H [] s))≤2 :=
    (Finset.sum_le_sum fun t _=>htail t).trans (half_sum_le_two T)
  dsimp [R] at *
  nlinarith [mul_le_mul_of_nonneg_left hs hR0]

theorem original_value_bound (T d : Nat) (hd : 0<d) (hdt : d≤T)
    (U : Perturbation n) (H : Class n) (hU : Reflexive U) [Nonempty (Point n)]
    (hbound : RobustLitAtMost H U d) :
    (gameValue U H hU T []:ℝ)≤15000*Rroot T d := by
  obtain ⟨tr,ht,hv⟩ := game_dual U H hU T []
  rw [← hv]
  exact dual_regret_bound T d hd hdt U H hbound tr ht

/-- Rational discretization of a probability at mesh 1/r.
Only the fixed sequence is used in expectation, so one uniform seed shared
across all rounds suffices; no independence assumption is needed. -/
def grid (r : Nat) (p : ℚ) : Nat := ⌊(r:ℚ)*p⌋₊
theorem grid_bounds (r : Nat) (p : ℚ) (hp : 0≤p∧p≤1) :
    grid r p≤r ∧ (grid r p:ℚ)≤(r:ℚ)*p ∧ (r:ℚ)*p<(grid r p:ℚ)+1 := by
  have hnon : 0≤(r:ℚ)*p := mul_nonneg (by positivity) hp.1
  have hle : (r:ℚ)*p≤r := by simpa using mul_le_mul_of_nonneg_left hp.2 (by positivity : 0≤(r:ℚ))
  exact ⟨by simpa [grid] using Nat.floor_le_floor hle,Nat.floor_le hnon,Nat.lt_floor_add_one _⟩

def gridLearner (U : Perturbation n) (H : Class n) (hU : Reflexive U)
    [Nonempty (Point n)] (T r : Nat) (seed : Nat) : OnlineLearner n :=
  fun hist z=>decide (seed<grid r (oneProb U H hU T hist z))

theorem count_below (r k : Nat) (hk : k≤r) :
    (∑ i ∈ Finset.range r, if i<k then (1:Nat) else 0)=k := by
  rw [Finset.sum_boole]
  have h : (Finset.range r).filter (· < k)=Finset.range k := by
    ext i; simp; omega
  rw [h,Finset.card_range]
  rfl

theorem grid_errors (r k : Nat) (hk : k≤r) (y : Bool) :
    (∑ i ∈ Finset.range r, if decide (i<k)=y then (0:Nat) else 1) =
      if y then r-k else k := by
  cases y
  · calc
      _ = ∑ i ∈ Finset.range r, if i<k then (1:Nat) else 0 := by
        apply Finset.sum_congr rfl; intro i hi
        by_cases h : i<k <;> simp [h]
      _ = _ := count_below r k hk
  · have hs := count_below r k hk
    have heq : (∑ i ∈ Finset.range r, if decide (i<k)=true then (0:Nat) else 1) +
        (∑ i ∈ Finset.range r, if i<k then (1:Nat) else 0)=r := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ i ∈ Finset.range r,(1:Nat) := by
          apply Finset.sum_congr rfl; intro i hi
          by_cases h : i<k <;> simp [h]
        _ = _ := by simp
    rw [hs] at heq
    simp only [ite_true]
    omega

theorem grid_one_error (r : Nat) (p : ℚ) (y : Bool) (hp : 0≤p∧p≤1) :
    (Nat.cast (∑ i ∈ Finset.range r, if decide (i<grid r p)=y then (0:Nat) else 1) : ℚ) ≤
      (r:ℚ)*(1-correctProb p y)+1 := by
  obtain ⟨hk,hfloor,hceil⟩ := grid_bounds r p hp
  rw [grid_errors r _ hk]
  cases y
  · simp [correctProb]; linarith
  · simp [correctProb,Nat.cast_sub hk]; linarith

theorem nsum_append {α : Type} (xs ys : List α) (f : α → Nat) :
    nsum (xs++ys) f=nsum xs f+nsum ys f := by
  induction xs with
  | nil => simp [nsum]
  | cons a xs ih => simp [nsum_cons,ih, add_assoc]
theorem nsum_range (r : Nat) (f : Nat → Nat) : nsum (List.range r) f=∑ i ∈ Finset.range r,f i := by
  induction r with
  | zero => simp [nsum]
  | succ r ih => rw [List.range_succ,nsum_append,ih,Finset.sum_range_succ]; simp [nsum]

theorem expected_grid_bound (U : Perturbation n) (H : Class n) (hU : Reflexive U)
    [Nonempty (Point n)] (T r : Nat) (hist S : List (Observation n)) :
    (Nat.cast (∑ i ∈ Finset.range r,onlineMistakes (gridLearner U H hU T r i) hist S):ℚ) ≤
      (r:ℚ)*((S.length:ℚ)-expectedCorrect U H hU T hist S)+S.length := by
  induction S generalizing hist with
  | nil => simp [onlineMistakes,expectedCorrect]
  | cons o S ih =>
    have he : (∑ i ∈ Finset.range r,onlineMistakes (gridLearner U H hU T r i) hist (o::S)) =
        (∑ i ∈ Finset.range r, if decide (i<grid r (oneProb U H hU T hist o.perturbed))=o.label then (0:Nat) else 1) +
        (∑ i ∈ Finset.range r,onlineMistakes (gridLearner U H hU T r i) (hist++[o]) S) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    have h1 := grid_one_error r (oneProb U H hU T hist o.perturbed) o.label
      (oneProb_bounds U H hU T hist o.perturbed)
    have ht := ih (hist++[o])
    rw [he,Nat.cast_add]
    simp only [expectedCorrect,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h1,ht]

theorem shatters_depth_lower (U : Perturbation n) (k : Nat) (H : Class n) :
    robustTreeShatters U (k+1) H → robustTreeShatters U k H := by
  induction k generalizing H with
  | zero => intro h; exact tree_nonempty U 1 h
  | succ k ih =>
    rintro ⟨a,b,z,ha,hb,hl,hr⟩
    exact ⟨a,b,z,ha,hb,ih _ hl,ih _ hr⟩
theorem mistakes_le_length (A : OnlineLearner n) (hist S : List (Observation n)) :
    onlineMistakes A hist S≤S.length := by
  induction S generalizing hist with
  | nil => rfl
  | cons o S ih =>
    have ht := ih (hist++[o])
    unfold onlineMistakes
    split <;> simp <;> omega

/-- Final statement on the exact original goal, including the finite uniform
seed and Nat-subtraction semantics. -/
theorem exact_goal : OptimalRobustOnlineRegret := by
  refine ⟨256000000,by decide,?_⟩
  intro n d T H U hU hd
  by_cases hshort : T<d+1
  · refine ⟨1,fun _ _ _=>false,by decide,?_⟩
    intro S hlen hleg h hh
    rw [randomMistakes,nsum_range]
    simp only [Finset.sum_range_one,one_mul,one_pow]
    have hm := mistakes_le_length (fun _ _=>false : OnlineLearner n) [] S
    rw [hlen] at hm
    have he : onlineMistakes (fun _ _=>false) [] S-robustCost U h S≤T :=
      (Nat.sub_le _ _).trans hm
    calc
      _ ≤ T^2 := Nat.pow_le_pow_left he _
      _ ≤ (d+1)*T := by
        rw [pow_two]
        exact Nat.mul_le_mul_right T (by omega)
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        exact Nat.le_mul_of_pos_left _ (by decide)
  · have hlong : d+1≤T := by omega
    by_cases hn : n=0
    · subst n
      refine ⟨1,fun _ _ z=>z.elim0,by decide,?_⟩
      intro S hlen hleg h hh
      cases S with
      | nil => simp at hlen; omega
      | cons o os => exact o.perturbed.elim0
    · letI : Nonempty (Point n) := ⟨⟨0,by omega⟩⟩
      let N := d+1
      have hd' : RobustLitAtMost H U N := by
        intro hsh; exact hd (shatters_depth_lower U _ H hsh)
      let r := T+1
      refine ⟨r,gridLearner U H hU T r,by dsimp [r]; omega,?_⟩
      intro S hlen hleg h hh
      have hm := expected_grid_bound U H hU T r [] S
      rw [← nsum_range] at hm
      change (randomMistakes r (gridLearner U H hU T r) S:ℚ) ≤ _ at hm
      have htel := game_telescopes U H hU T [] S (by simp [hlen]) hleg
      simp only [List.nil_append,List.length_nil,Nat.sub_zero] at htel
      have hv := original_value_bound T N (by dsimp [N]; omega) hlong U H hU hd'
      have hR : 1≤Rroot T N := by
        have hp : (1:ℝ)≤(T:ℝ)*N := by
          exact_mod_cast (Nat.mul_pos (show 0<T by omega) (show 0<N by dsimp [N]; omega))
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by positivity)]
        simpa using hp
      have hbr := best_ge U H S h hh
      have hcost := robustCost_le_length U h S
      rw [hlen] at hcost
      have hB : ((T-robustCost U h S:Nat):ℚ)≤(bestReward U H S:ℚ) := by
        exact_mod_cast (by simpa [rewardCount,hlen] using hbr : T-robustCost U h S≤bestReward U H S)
      have hq : ((randomMistakes r (gridLearner U H hU T r) S:Nat):ℚ) -
          (r:ℚ)*robustCost U h S ≤ (r:ℚ)*gameValue U H hU T [] + T := by
        rw [hlen] at hm
        rw [Nat.cast_sub hcost] at hB
        have hr := (show 0≤(r:ℚ) by positivity)
        have h1 := mul_le_mul_of_nonneg_left htel hr
        have h2 := mul_le_mul_of_nonneg_left hB hr
        nlinarith only [hm,h1,h2]
      have hreal := (Rat.cast_le (K:=ℝ)).mpr hq
      push_cast at hreal
      have hr : (T:ℝ)≤r := by dsimp [r]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_left hv (show 0≤(r:ℝ) by positivity)
      have hrR : (r:ℝ)≤r*Rroot T N := by simpa using mul_le_mul_of_nonneg_left hR (show 0≤(r:ℝ) by positivity)
      have hdiff : ((randomMistakes r (gridLearner U H hU T r) S - r*robustCost U h S:Nat):ℝ)≤
          16000*(r:ℝ)*Rroot T N := by
        by_cases he : r*robustCost U h S≤randomMistakes r (gridLearner U H hU T r) S
        · rw [Nat.cast_sub he]
          push_cast
          nlinarith only [hreal,hmul,hr,hrR,show 0≤(r:ℝ)*Rroot T N by positivity]
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),Nat.cast_zero]
          positivity
      have hh2 := pow_le_pow_left₀ (by positivity : 0≤((randomMistakes r (gridLearner U H hU T r) S-r*robustCost U h S:Nat):ℝ)) hdiff 2
      rw [mul_pow,mul_pow,Rroot,Real.sq_sqrt (by positivity)] at hh2
      dsimp [N] at hh2
      push_cast at hh2
      exact_mod_cast (by nlinarith only [hh2] :
        ((randomMistakes r (gridLearner U H hU T r) S-r*robustCost U h S:Nat):ℝ)^2 ≤
          (256000000:ℝ)*(r:ℝ)^2*((d:ℝ)+1)*T)

end
end RobustRegret


-- === Solution.lean ===
/-- Affirmative answer to the unmodified catalogue target. -/
theorem BR.solution : CertifiedRobustness.LearningExtensions.OptimalRobustOnlineRegret :=
  RobustRegret.exact_goal
