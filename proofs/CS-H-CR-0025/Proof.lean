import Boundless.Problems.CR40.Learning
import Mathlib.Tactic
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

-- === ReweightProjection.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

theorem nsum_aux {α:Type} (xs:List α) (f:α→ℕ) (a:ℕ) :
    xs.foldl (fun v x=>v+f x) a=a+(xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem nsum_eq_sum {α:Type} (xs:List α) (f:α→ℕ) :
    nsum xs f=(xs.map f).sum := by
  exact (nsum_aux xs f 0).trans (Nat.zero_add _)

theorem nsum_fin {n:ℕ} (f:Fin n→ℕ) : nsum (List.finRange n) f=∑ i,f i := by
  rw [nsum_eq_sum,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

def qdot {n:ℕ} (p:Point n→ℕ) (f:Point n→ℚ) : ℚ :=
  ∑ i, (p i:ℚ)*f i

theorem qdot_mono {n:ℕ} (p:Point n→ℕ) (f g:Point n→ℚ) (h:∀ i,f i≤g i) :
    qdot p f≤qdot p g := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

theorem qdot_add {n:ℕ} (p:Point n→ℕ) (f g:Point n→ℚ) :
    qdot p (fun i=>f i+g i)=qdot p f+qdot p g := by
  simp only [qdot,mul_add,Finset.sum_add_distrib]

theorem qdot_sub {n:ℕ} (p:Point n→ℕ) (f g:Point n→ℚ) :
    qdot p (fun i=>f i-g i)=qdot p f-qdot p g := by
  simp only [qdot,mul_sub,Finset.sum_sub_distrib]

theorem qdot_scale {n:ℕ} (p:Point n→ℕ) (f:Point n→ℚ) (a:ℚ) :
    qdot p (fun i=>a*f i)=a*qdot p f := by
  unfold qdot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem qdot_const {n:ℕ} (p:Point n→ℕ) (a:ℚ) :
    qdot p (fun _=>a)=(mass p:ℚ)*a := by
  unfold qdot mass
  rw [nsum_fin,Nat.cast_sum,Finset.sum_mul]

theorem qdot_nat {n:ℕ} (p w:Point n→ℕ) :
    qdot p (fun i=>(w i:ℚ))=(mass (fun i=>p i*w i):ℚ) := by
  unfold mass qdot
  rw [nsum_fin,Nat.cast_sum]
  simp

def indicator {n:ℕ} (h g:Classifier n) (z:Point n) : ℚ :=
  if h z=g z then 0 else 1

theorem ind_nonneg {n:ℕ} (h g:Classifier n) (z:Point n) :
    0 ≤ indicator h g z := by unfold indicator; split <;> norm_num

theorem ind_le_one {n:ℕ} (h g:Classifier n) (z:Point n) :
    indicator h g z≤1 := by unfold indicator; split <;> norm_num

theorem error_qdot {n:ℕ} (p:Point n→ℕ) (h g:Classifier n) :
    (errors p h g:ℚ)=qdot p (indicator h g) := by
  unfold errors qdot
  rw [nsum_fin,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold indicator
  split <;> simp_all

theorem weighted_error_qdot {n:ℕ} (p w:Point n→ℕ) (h g:Classifier n) :
    (errors (fun z=>p z*w z) h g:ℚ)=qdot p (fun z=>(w z:ℚ)*indicator h g z) := by
  rw [error_qdot]
  unfold qdot
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

def proj (D x:ℚ) : ℚ := max 0 (min D x)

theorem proj_box (D x:ℚ) (hD:0≤D) : 0≤proj D x ∧ proj D x≤D := by
  unfold proj
  exact ⟨le_max_left _ _,max_le hD (min_le_left _ _)⟩

theorem proj_distance (D x y:ℚ) (hy0:0≤y) (hyD:y≤D) :
    (proj D x-y)^2≤(x-y)^2 := by
  have hD:0≤D:=hy0.trans hyD
  by_cases h0:x<0
  · have hp:proj D x=0:=by
      unfold proj
      rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    rw [hp]
    nlinarith [mul_nonneg (show 0≤ -x by linarith) (show 0≤y by linarith),sq_nonneg x]
  · by_cases h1:D<x
    · have hp:proj D x=D:=by
        unfold proj
        rw [min_eq_left (by linarith),max_eq_right hD]
      rw [hp]
      nlinarith [mul_nonneg (show 0≤x-D by linarith) (show 0≤D-y by linarith),sq_nonneg (x-D)]
    · have hp:proj D x=x:=by
        unfold proj
        rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      rw [hp]

def energy {n:ℕ} (p:Point n→ℕ) (u v:Point n→ℚ) : ℚ :=
  qdot p (fun z=>(u z-v z)^2)

def projected {n:ℕ} (D:ℚ) (u a:Point n→ℚ) : Point n→ℚ :=
  fun z=>proj D (u z+a z)

theorem energy_nonneg {n:ℕ} (p:Point n→ℕ) (u v:Point n→ℚ) :
    0≤energy p u v := by
  unfold energy qdot
  positivity

theorem energy_bound {n:ℕ} (p:Point n→ℕ) (D:ℚ) (u v:Point n→ℚ)
    (hu:∀ z,0≤u z ∧ u z≤D) (hv:∀ z,0≤v z ∧ v z≤D) :
    energy p u v≤(mass p:ℚ)*D^2 := by
  unfold energy
  rw [← qdot_const p (D^2)]
  apply qdot_mono
  intro z
  have H:=hu z
  have V:=hv z
  have h1 : 0≤D-(u z-v z):=by linarith
  have h2 : 0≤D+(u z-v z):=by linarith
  nlinarith [mul_nonneg h1 h2]

theorem projected_descent {n:ℕ} (p:Point n→ℕ) (D:ℚ) (u v a:Point n→ℚ)
    (hv:∀ z,0≤v z ∧ v z≤D) (ha:∀ z,-1≤a z ∧ a z≤1)
    (hsep:(mass p:ℚ)≤qdot p (fun z=>a z*(v z-u z))) :
    energy p (projected D u a) v≤energy p u v-(mass p:ℚ) := by
  have H1 : energy p (projected D u a) v ≤
      qdot p (fun z=>(u z+a z-v z)^2) := by
    unfold energy
    apply qdot_mono
    intro z
    exact proj_distance D _ _ (hv z).1 (hv z).2
  have Heq : qdot p (fun z=>(u z+a z-v z)^2) =
      energy p u v - 2*qdot p (fun z=>a z*(v z-u z)) + qdot p (fun z=>(a z)^2) := by
    unfold energy
    rw [← qdot_scale,← qdot_sub,← qdot_add]
    congr 1
    funext z
    ring
  have H2 : qdot p (fun z=>(a z)^2)≤(mass p:ℚ) := by
    rw [← mul_one (mass p:ℚ),← qdot_const]
    apply qdot_mono
    intro z
    have A:=ha z
    nlinarith [mul_nonneg (show 0≤1-a z by linarith) (show 0≤1+a z by linarith)]
  linarith

theorem impossible_long_updates {n:ℕ} (p:Point n→ℕ) (D:ℕ) (u:ℕ→Point n→ℚ)
    (v:Point n→ℚ) (a:ℕ→Point n→ℚ) (hp:0<mass p)
    (hu:∀ z,0≤u 0 z ∧ u 0 z≤(D:ℚ))
    (hv:∀ z,0≤v z ∧ v z≤(D:ℚ))
    (ha:∀ t z,-1≤a t z ∧ a t z≤1)
    (hsep:∀ t<D^2+1,(mass p:ℚ)≤qdot p (fun z=>a t z*(v z-u t z)))
    (hstep:∀ t<D^2+1,u (t+1)=projected (D:ℚ) (u t) (a t)) : False := by
  have H (t:ℕ) (ht:t≤D^2+1) :
      energy p (u t) v+(t:ℚ)*(mass p:ℚ)≤(mass p:ℚ)*(D:ℚ)^2 := by
    induction t with
    | zero =>
      simpa using energy_bound p (D:ℚ) (u 0) v hu hv
    | succ t ih =>
      have hlt:t<D^2+1:=by omega
      have P:=projected_descent p (D:ℚ) (u t) v (a t) hv (ha t) (hsep t hlt)
      rw [←hstep t hlt] at P
      have IH:=ih (by omega)
      push_cast
      linarith
  have K:=H (D^2+1) le_rfl
  have Hp:0<(mass p:ℚ):=by exact_mod_cast hp
  have Hn:=energy_nonneg p (u (D^2+1)) v
  push_cast at K
  linarith

end CertifiedRobustness.Learning


-- === ReweightVC.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

noncomputable def traceFamily {n m:ℕ} (H:Class n) (s:Fin m→Point n) : Finset (Finset (Fin m)) :=
  (Finset.univ.filter H).image (fun h:Classifier n=>Finset.univ.filter (fun i=>h (s i)=true))

theorem trace_mem {n m:ℕ} (H:Class n) (s:Fin m→Point n) (A:Finset (Fin m)) :
    A∈traceFamily H s ↔ ∃ h,H h ∧ A=Finset.univ.filter (fun i=>h (s i)=true) := by
  simp only [traceFamily,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hh,he⟩; exact ⟨h,hh,he.symm⟩
  · rintro ⟨h,hh,he⟩; exact ⟨h,hh,he.symm⟩

theorem trace_shatter_inj {n m:ℕ} (H:Class n) (s:Fin m→Point n) (A:Finset (Fin m))
    (hA:(traceFamily H s).Shatters A) : Set.InjOn s ↑A := by
  intro i hi j hj he
  by_contra hne
  obtain ⟨U,hU,hinter⟩:=hA (t:={i}) (by intro z hz; have hz':z=i:=Finset.mem_singleton.mp hz; subst z; exact hi)
  obtain ⟨h,hh,rfl⟩:=(trace_mem H s U).mp hU
  have Hi:i∈A∩(Finset.univ.filter (fun k=>h (s k)=true)):=by
    rw [hinter]
    simp
  have Hj:j∉A∩(Finset.univ.filter (fun k=>h (s k)=true)):=by
    rw [hinter]
    simpa using Ne.symm hne
  apply Hj
  refine Finset.mem_inter.mpr ⟨hj,?_⟩
  have Hih:(h (s i))=true := (Finset.mem_filter.mp (Finset.mem_inter.mp Hi).2).2
  simpa [←he] using Hih

theorem trace_shatter_bound {n m d:ℕ} (H:Class n) (s:Fin m→Point n) (A:Finset (Fin m))
    (hVC:VCAtMost H d) (hA:(traceFamily H s).Shatters A) : A.card≤d := by
  let xs:=A.toList.map s
  have hinj:=trace_shatter_inj H s A hA
  have hn:xs.Nodup:=List.Nodup.map_on (fun i hi j hj he=>hinj (by simpa using hi) (by simpa using hj) he) (Finset.nodup_toList _)
  have hall:∀ y:Classifier n,∃ h,H h∧∀ x∈xs,h x=y x := by
    intro y
    let t:=A.filter (fun i=>y (s i)=true)
    obtain ⟨U,hU,he⟩:=hA (Finset.filter_subset _ _ : t⊆A)
    obtain ⟨h,hh,rfl⟩:=(trace_mem H s U).mp hU
    refine ⟨h,hh,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    have Hia:i∈A:=by simpa using hi
    have Heq : h (s i)=true ↔ y (s i)=true := by
      constructor
      · intro hf
        have H:i∈A∩(Finset.univ.filter (fun k=>h (s k)=true)):=by simp [Hia,hf]
        rw [he] at H
        exact (Finset.mem_filter.mp H).2
      · intro hy
        have H:i∈t:=by simp [t,Hia,hy]
        change i∈A.filter (fun i=>y (s i)=true) at H
        rw [←he] at H
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp H).2).2
    cases ha:h (s i) <;> cases hb:y (s i) <;> simp_all
  have Hbound:=hVC xs hn hall
  simpa [xs] using Hbound

theorem trace_vc_dim {n m d:ℕ} (H:Class n) (s:Fin m→Point n)
    (hVC:VCAtMost H d) : (traceFamily H s).vcDim≤d := by
  unfold Finset.vcDim
  apply Finset.sup_le
  intro A hA
  exact trace_shatter_bound H s A hVC (Finset.mem_shatterer.mp hA)

theorem trace_growth {n m d:ℕ} (H:Class n) (s:Fin m→Point n)
    (hVC:VCAtMost H d) : (traceFamily H s).card≤(d+1)*(m+1)^d := by
  let F:=traceFamily H s
  have Hvc:F.vcDim≤d:=trace_vc_dim H s hVC
  have A:=Finset.card_le_card_shatterer F
  have B:=Finset.card_shatterer_le_sum_vcDim (𝒜:=F)
  rw [Fintype.card_fin] at B
  calc
    F.card ≤ F.shatterer.card := A
    _ ≤ ∑ k∈Finset.Iic F.vcDim,m.choose k := B
    _ ≤ ∑ k∈Finset.Iic d,m.choose k := Finset.sum_le_sum_of_subset (by intro k hk; exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans Hvc))
    _ ≤ ∑ k∈Finset.Iic d,(m+1)^d := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd:=Finset.mem_Iic.mp hk
      exact (Nat.choose_le_pow m k).trans ((Nat.pow_le_pow_left (by omega : m≤m+1) k).trans (Nat.pow_le_pow_right (by omega) hkd))
    _ = _ := by simp

end CertifiedRobustness.Learning


-- === ReweightCertificate.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical
set_option maxHeartbeats 1500000

def numeratorMass {n:ℕ} (p : Point n→ℕ) (u : Point n→ℚ) : ℚ := qdot p u

def numeratorGap {n:ℕ} (p : Point n→ℕ) (u : Point n→ℚ)
    (h g:Classifier n) : ℚ := qdot p (fun z=>u z*indicator h g z)

theorem indicator_triangle {n:ℕ} (h f g:Classifier n) (z:Point n) :
    indicator h f z ≤ indicator h g z+indicator g f z := by
  unfold indicator
  generalize h z = a
  generalize f z = b
  generalize g z = c
  cases a <;> cases b <;> cases c <;> norm_num

theorem proxy_bound {n:ℕ} (p:Point n→ℕ) (u:Point n→ℚ) (D:ℚ)
    (h f g:Classifier n) (hu:∀ z,0≤u z ∧ u z≤D) :
    numeratorGap p u h f ≤ numeratorGap p u h g+D*(errors p g f:ℚ) := by
  have H (z:Point n) : u z*indicator h f z ≤ u z*indicator h g z+D*indicator g f z := by
    have H1:=mul_le_mul_of_nonneg_left (indicator_triangle h f g z) (hu z).1
    have H2:=mul_le_mul_of_nonneg_right (hu z).2 (ind_nonneg g f z)
    nlinarith
  have K:=qdot_mono p (fun z=>u z*indicator h f z) (fun z=>u z*indicator h g z+D*indicator g f z) H
  rw [qdot_add,qdot_scale] at K
  unfold numeratorGap
  rw [error_qdot]
  exact K

theorem errors_symm {n:ℕ} (p:Point n→ℕ) (g f:Classifier n) :
    errors p f g=errors p g f := by
  unfold errors
  apply congrArg (nsum (List.finRange n))
  funext z
  by_cases h:g z=f z
  · simp only [if_pos h,if_pos h.symm]
  · simp only [if_neg h,if_neg (Ne.symm h)]

theorem proxy_bound_reverse {n:ℕ} (p:Point n→ℕ) (u:Point n→ℚ) (D:ℚ)
    (h f g:Classifier n) (hu:∀ z,0≤u z ∧ u z≤D) :
    numeratorGap p u h g ≤ numeratorGap p u h f+D*(errors p g f:ℚ) := by
  have H:=proxy_bound p u D h g f hu
  rw [errors_symm p g f] at H
  exact H

theorem errors_le_mass {n:ℕ} (p:Point n→ℕ) (h f:Classifier n) : errors p h f≤mass p := by
  have H:qdot p (indicator h f)≤qdot p (fun _=>1) :=
    qdot_mono p _ _ (ind_le_one h f)
  rw [←error_qdot,qdot_const,mul_one] at H
  exact_mod_cast H

theorem retained_pos {n:ℕ} (p:Point n→ℕ) (Q:ℕ) (v:Reweighting n)
    (hp:0<mass p) (hv:Retains p Q v) : 0<mass (weighted p v) := by
  rcases hv with ⟨⟨h0,hb⟩,hm⟩
  have pp:0<v.1*mass p:=Nat.mul_pos h0 hp
  by_contra hn
  have hzero:mass (weighted p v)=0:=by omega
  rw [hzero,Nat.mul_zero] at hm
  omega

def scaledComparator {n:ℕ} (p:Point n→ℕ) (E:ℕ) (v:Reweighting n) : Point n→ℚ :=
  fun z=>(64*(E:ℚ)*(mass p:ℚ)/(mass (weighted p v):ℚ))*(v.2 z:ℚ)

theorem scaled_box {n:ℕ} (p:Point n→ℕ) (E Q:ℕ) (v:Reweighting n)
    (hp:0<mass p) (hv:Retains p Q v) :
    ∀ z,0≤scaledComparator p E v z ∧ scaledComparator p E v z≤64*(E:ℚ)*(Q:ℚ) := by
  intro z
  have hpos:0<(mass (weighted p v):ℚ):=by exact_mod_cast retained_pos p Q v hp hv
  have hbound:(v.2 z:ℚ)≤v.1:=by exact_mod_cast hv.1.2 z
  have hret:(v.1:ℚ)*(mass p:ℚ)≤(Q:ℚ)*(mass (weighted p v):ℚ):=by exact_mod_cast hv.2
  have h0:0≤64*(E:ℚ)*(mass p:ℚ)/(mass (weighted p v):ℚ):=by positivity
  refine ⟨by unfold scaledComparator; positivity,?_⟩
  unfold scaledComparator
  calc
    _ ≤ (64*(E:ℚ)*(mass p:ℚ)/(mass (weighted p v):ℚ))*(v.1:ℚ) :=
      mul_le_mul_of_nonneg_left hbound h0
    _ = (64*(E:ℚ))*((v.1:ℚ)*(mass p:ℚ)/(mass (weighted p v):ℚ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).2 hret) (by positivity)

theorem scaled_mass {n:ℕ} (p:Point n→ℕ) (E Q:ℕ) (v:Reweighting n)
    (hp:0<mass p) (hv:Retains p Q v) :
    numeratorMass p (scaledComparator p E v)=64*(E:ℚ)*(mass p:ℚ) := by
  have hpos:0<(mass (weighted p v):ℚ):=by exact_mod_cast retained_pos p Q v hp hv
  unfold numeratorMass scaledComparator
  rw [qdot_scale,qdot_nat]
  change 64*(E:ℚ)*(mass p:ℚ)/(mass (weighted p v):ℚ)*(mass (weighted p v):ℚ)=_
  field_simp

theorem scaled_gap {n:ℕ} (p:Point n→ℕ) (E Q j a b:ℕ) (v:Reweighting n)
    (hp:0<mass p) (hv:Retains p Q v) (hb:0<b)
    (hlevel:j*b≤16*E*a)
    (h f:Classifier n) (hgap:a*mass (weighted p v)≤b*errors (weighted p v) h f) :
    4*(j:ℚ)*(mass p:ℚ)≤numeratorGap p (scaledComparator p E v) h f := by
  have hm:0<(mass (weighted p v):ℚ):=by exact_mod_cast retained_pos p Q v hp hv
  have hbq:0<(b:ℚ):=by exact_mod_cast hb
  have Hgap:(a:ℚ)*(mass (weighted p v):ℚ)≤(b:ℚ)*(errors (weighted p v) h f:ℚ):=by exact_mod_cast hgap
  have Hlevel:(j:ℚ)*(b:ℚ)≤16*(E:ℚ)*(a:ℚ):=by exact_mod_cast hlevel
  have Hrat:(a:ℚ)/(b:ℚ)≤(errors (weighted p v) h f:ℚ)/(mass (weighted p v):ℚ):=by
    rw [div_le_div_iff₀ hbq hm]
    simpa [mul_comm] using Hgap
  have Hrat2:4*(j:ℚ)≤64*(E:ℚ)*((a:ℚ)/(b:ℚ)):=by
    rw [←mul_div_assoc,le_div_iff₀ hbq]
    nlinarith
  have HE:0≤64*(E:ℚ):=by positivity
  have HM:0≤(mass p:ℚ):=by positivity
  unfold numeratorGap scaledComparator
  have Heq : (fun z : Point n=>
      64*(E:ℚ)*(mass p:ℚ)/(mass (weighted p v):ℚ)*(v.2 z:ℚ)*indicator h f z)=
      (fun z : Point n=> (64*(E:ℚ)*(mass p:ℚ)/(mass (weighted p v):ℚ))*((v.2 z:ℚ)*indicator h f z)) := by
    funext z
    ring
  rw [Heq,qdot_scale,← weighted_error_qdot]
  change _≤64*(E:ℚ)*(mass p:ℚ)/(mass (weighted p v):ℚ)*(errors (weighted p v) h f:ℚ)
  calc
    _ ≤ (64*(E:ℚ)*((a:ℚ)/(b:ℚ)))*(mass p:ℚ) := mul_le_mul_of_nonneg_right Hrat2 HM
    _ ≤ (64*(E:ℚ)*((errors (weighted p v) h f:ℚ)/(mass (weighted p v):ℚ)))*(mass p:ℚ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hrat HE) HM
    _ = _ := by ring

/-- From the actual original admissible comparator we obtain the precisely
scaled feasible comparison point used by the projected-violation proof,
including an unknown-target proxy loss of at most one scaled unit. -/
theorem scaled_proxy_feasible {n:ℕ} (H:Class n) (f g:Classifier n) (x:Point n)
    (p:Point n→ℕ) (E Q j a b:ℕ) (v:Reweighting n)
    (hp:0<mass p) (hv:Retains p Q v) (hb:0<b) (hlevel:j*b≤16*E*a)
    (hgap:CertificateGap H f x (weighted p v) a b)
    (hlabel:g x=f x)
    (hproxy:64*(E:ℚ)*(Q:ℚ)*(errors p g f:ℚ)≤(mass p:ℚ)) :
    let W:=scaledComparator p E v
    (∀ z,0≤W z ∧ W z≤64*(E:ℚ)*(Q:ℚ)) ∧
    numeratorMass p W=64*(E:ℚ)*(mass p:ℚ) ∧
    ∀ h, H h→h x≠g x→(4*(j:ℚ)-1)*(mass p:ℚ)≤numeratorGap p W h g := by
  dsimp
  have box:=scaled_box p E Q v hp hv
  refine ⟨box,scaled_mass p E Q v hp hv,?_⟩
  intro h hh hne
  have hne':h x≠f x:=by rwa [hlabel] at hne
  have A:=scaled_gap p E Q j a b v hp hv hb hlevel h f (hgap h hh hne')
  have B:=proxy_bound p (scaledComparator p E v) (64*(E:ℚ)*(Q:ℚ)) h f g box
  linarith

/-- Algebraic transfer back to the precise original Retains and
CertificateGap integer inequalities, without modifying the catalogue. -/
theorem accepted_good {n:ℕ} (H:Class n) (f:Classifier n) (x:Point n)
    (p:Point n→ℕ) (E Q j:ℕ) (w:Point n→ℕ)
    (hp:0<mass p) (hE:2≤E) (hQ:1≤Q) (hj:16≤j)
    (hw:∀ z,w z≤64*E*Q)
    (hlo:(64*(E:ℚ)-3)*(mass p:ℚ)≤numeratorMass p (fun z=>(w z:ℚ)))
    (hhi:numeratorMass p (fun z=>(w z:ℚ))≤(64*(E:ℚ)+3)*(mass p:ℚ))
    (hgood:∀ h,H h→h x≠f x→
      (4*(j:ℚ)-5)*(mass p:ℚ)≤numeratorGap p (fun z=>(w z:ℚ)) h f)
    (hlevels:∀ v:Reweighting n,Retains p Q v→∀ a b:ℕ,0<b→
      CertificateGap H f x (weighted p v) a b →
      E*a≤b ∨ 16*E*a<(j+1)*b) :
    GoodReweighting H f x p Q (64*E*Q,w) := by
  have hEq:2≤(E:ℚ):=by exact_mod_cast hE
  have hQq:1≤(Q:ℚ):=by exact_mod_cast hQ
  have hmq:0<(mass p:ℚ):=by exact_mod_cast hp
  have hjq:16≤(j:ℚ):=by exact_mod_cast hj
  unfold numeratorMass at hlo hhi
  rw [qdot_nat] at hlo hhi
  refine ⟨⟨⟨by positivity,hw⟩,?_⟩,?_⟩
  · have H:(64*(E:ℚ)*(Q:ℚ))*(mass p:ℚ)≤
      2*(Q:ℚ)*(mass (weighted p (64*E*Q,w)):ℚ) := by
      have K : 64*(E:ℚ)≤2*(64*(E:ℚ)-3):=by linarith
      have K1:=mul_le_mul_of_nonneg_right K (le_of_lt hmq)
      have K2 : 64*(E:ℚ)*(mass p:ℚ)≤2*(mass (fun i=>p i*w i):ℚ) := by linarith
      have K3:=mul_le_mul_of_nonneg_left K2 (show 0≤(Q:ℚ) by linarith)
      change (64*(E:ℚ)*(Q:ℚ))*(mass p:ℚ)≤2*(Q:ℚ)*(mass (fun i=>p i*w i):ℚ)
      calc
        _ = (Q:ℚ)*(64*(E:ℚ)*(mass p:ℚ)) := by ring
        _ ≤ (Q:ℚ)*(2*(mass (fun i=>p i*w i):ℚ)) := K3
        _ = _ := by ring
    exact_mod_cast H
  · intro v hv a b hb hg h hh hne
    have hvpos:=retained_pos p Q v hp hv
    have Hgap:=hg h hh hne
    have hab:a≤b:=by
      have H1:=Nat.mul_le_mul_left b (errors_le_mass (weighted p v) h f)
      exact Nat.le_of_mul_le_mul_right (Hgap.trans H1) hvpos
    have haq:(a:ℚ)≤b:=by exact_mod_cast hab
    have hbq:0<(b:ℚ):=by exact_mod_cast hb
    have haq0:0≤(a:ℚ):=by positivity
    have G:=hgood h hh hne
    unfold numeratorGap at G
    rw [←weighted_error_qdot] at G
    have Hcoef:(a:ℚ)*(64*(E:ℚ)+3)≤2*(b:ℚ)*(4*(j:ℚ)-5) := by
      rcases hlevels v hv a b hb hg with hl|hl
      · have hlq:(E:ℚ)*(a:ℚ)≤b:=by exact_mod_cast hl
        have H1:2*(b:ℚ)*59≤2*(b:ℚ)*(4*(j:ℚ)-5) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have H2:(a:ℚ)*(64*(E:ℚ)+3)≤67*(b:ℚ):=by nlinarith
        linarith
      · have hlq:16*(E:ℚ)*(a:ℚ)<((j:ℚ)+1)*(b:ℚ):=by exact_mod_cast hl
        have Hj:0≤4*(j:ℚ)-17:=by linarith
        nlinarith [mul_nonneg (le_of_lt hbq) Hj]
    have H : (a:ℚ)*(mass (weighted p (64*E*Q,w)):ℚ)≤
       2*(b:ℚ)*(errors (weighted p (64*E*Q,w)) h f:ℚ) := by
      calc
        _ ≤ (a:ℚ)*((64*(E:ℚ)+3)*(mass p:ℚ)) := mul_le_mul_of_nonneg_left hhi haq0
        _ = ((a:ℚ)*(64*(E:ℚ)+3))*(mass p:ℚ) := by ring
        _ ≤ (2*(b:ℚ)*(4*(j:ℚ)-5))*(mass p:ℚ) := mul_le_mul_of_nonneg_right Hcoef (le_of_lt hmq)
        _ = (2*(b:ℚ))*((4*(j:ℚ)-5)*(mass p:ℚ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left G (by positivity)
    exact_mod_cast H

end CertifiedRobustness.Learning


-- === ReweightSearch.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

def empirical {n:ℕ} (S:List (Example n)) (u:Point n→ℚ) : ℚ :=
  (S.map (fun e=>u e.1)).sum/(S.length:ℚ)

def empiricalGap {n:ℕ} (S:List (Example n)) (u:Point n→ℚ)
    (h g:Classifier n) : ℚ := empirical S (fun z=>u z*indicator h g z)

inductive Violation (n:ℕ)
  | low | high | opp (h:Classifier n)

def slope {n:ℕ} (g:Classifier n) : Violation n→Point n→ℚ
  | .low => fun _=>1
  | .high => fun _=>-1
  | .opp h => indicator h g

theorem slope_bound {n:ℕ} (g:Classifier n) (v:Violation n) (z:Point n) :
    -1≤slope g v z ∧ slope g v z≤1 := by
  cases v with
  | low => simp [slope]
  | high => simp [slope]
  | opp h => exact ⟨by have :=ind_nonneg h g z; simp [slope]; linarith,ind_le_one h g z⟩

noncomputable def violation {n:ℕ} (H:Class n) (g:Classifier n) (x:Point n)
    (E j:ℕ) (S:List (Example n)) (u:Point n→ℕ) : Option (Violation n) :=
  if empirical S (fun z=>(u z:ℚ))<64*(E:ℚ)-2 then some .low
  else if 64*(E:ℚ)+2<empirical S (fun z=>(u z:ℚ)) then some .high
  else if hh:∃ h,H h∧h x≠g x∧empiricalGap S (fun z=>(u z:ℚ)) h g<4*(j:ℚ)-3 then
    some (.opp (Classical.choose hh))
  else none

theorem violation_some {n:ℕ} (H:Class n) (g:Classifier n) (x:Point n)
    (E j:ℕ) (S:List (Example n)) (u:Point n→ℕ) (v:Violation n)
    (hv:violation H g x E j S u=some v) :
    (v=.low ∧ empirical S (fun z=>(u z:ℚ))<64*(E:ℚ)-2) ∨
    (v=.high ∧ 64*(E:ℚ)+2<empirical S (fun z=>(u z:ℚ))) ∨
    ∃ h,v=.opp h ∧ H h ∧ h x≠g x ∧
       empiricalGap S (fun z=>(u z:ℚ)) h g<4*(j:ℚ)-3 := by
  unfold violation at hv
  split at hv
  · rename_i h
    cases hv
    exact Or.inl ⟨rfl,h⟩
  · split at hv
    · rename_i h
      cases hv
      exact Or.inr (Or.inl ⟨rfl,h⟩)
    · split at hv
      · rename_i h
        cases hv
        exact Or.inr (Or.inr ⟨Classical.choose h,rfl,Classical.choose_spec h⟩)
      · contradiction

theorem violation_none {n:ℕ} (H:Class n) (g:Classifier n) (x:Point n)
    (E j:ℕ) (S:List (Example n)) (u:Point n→ℕ)
    (hv:violation H g x E j S u=none) :
    64*(E:ℚ)-2≤empirical S (fun z=>(u z:ℚ)) ∧
    empirical S (fun z=>(u z:ℚ))≤64*(E:ℚ)+2 ∧
    ∀ h,H h→h x≠g x→4*(j:ℚ)-3≤empiricalGap S (fun z=>(u z:ℚ)) h g := by
  unfold violation at hv
  split at hv
  · contradiction
  · rename_i h1
    split at hv
    · contradiction
    · rename_i h2
      split at hv
      · contradiction
      · rename_i h3
        refine ⟨le_of_not_gt h1,le_of_not_gt h2,?_⟩
        intro h hh hn
        by_contra! hlt
        exact h3 ⟨h,hh,hn,hlt⟩

def advance {n:ℕ} (D:ℕ) (g:Classifier n) (v:Violation n) (u:Point n→ℕ) : Point n→ℕ :=
  fun z=> match v with
  | .low => min D (u z+1)
  | .high => u z-1
  | .opp h => if h z=g z then u z else min D (u z+1)

theorem advance_box {n:ℕ} (D:ℕ) (g:Classifier n) (v:Violation n) (u:Point n→ℕ)
    (hu:∀ z,u z≤D) : ∀ z,advance D g v u z≤D := by
  intro z
  cases v with
  | low => exact min_le_left _ _
  | high => exact (Nat.sub_le _ _).trans (hu z)
  | opp h =>
    simp only [advance]
    split
    · exact hu z
    · exact min_le_left _ _

theorem advance_projected {n:ℕ} (D:ℕ) (g:Classifier n) (v:Violation n) (u:Point n→ℕ)
    (hu:∀ z,u z≤D) :
    (fun z=>(advance D g v u z:ℚ))=projected (D:ℚ) (fun z=>(u z:ℚ)) (slope g v) := by
  funext z
  have huz:(u z:ℚ)≤D:=by exact_mod_cast hu z
  cases v with
  | low =>
    simp only [advance,projected,slope,proj]
    push_cast
    rw [max_eq_right (le_min (by positivity) (by positivity))]
  | high =>
    simp only [advance,projected,slope,proj]
    rw [← sub_eq_add_neg]
    have hmin:min (D:ℚ) ((u z:ℚ)-1)=(u z:ℚ)-1:=min_eq_right (by linarith)
    rw [hmin]
    by_cases hz:u z=0
    · simp [hz]
    · have hp:1≤u z:=by omega
      have hpq:1≤(u z:ℚ):=by exact_mod_cast hp
      rw [max_eq_right (by linarith),Nat.cast_sub hp]
      norm_num
  | opp h =>
    simp only [advance,projected,slope,indicator,proj]
    by_cases H:h z=g z
    ·
      simp [H,min_eq_right huz,max_eq_right (show 0≤(u z:ℚ) by positivity)]
    · simp only [H,if_false]
      push_cast
      rw [max_eq_right (le_min (by positivity) (by positivity))]

def Accurate {n:ℕ} (p:Point n→ℕ) (S:List (Example n)) (u:Point n→ℚ) : Prop :=
  |(mass p:ℚ)*empirical S u-qdot p u|≤(mass p:ℚ)

def GoodBlock {n:ℕ} (H:Class n) (p:Point n→ℕ) (g:Classifier n)
    (S:List (Example n)) (u:Point n→ℕ) : Prop :=
  Accurate p S (fun z=>(u z:ℚ)) ∧
  ∀ h,H h→Accurate p S (fun z=>(u z:ℚ)*indicator h g z)

theorem block_separation {n:ℕ} (H:Class n) (p:Point n→ℕ) (g:Classifier n) (x:Point n)
    (E j:ℕ) (S:List (Example n)) (u:Point n→ℕ) (W:Point n→ℚ) (v:Violation n)
    (hp:0<mass p) (hb:GoodBlock H p g S u) (hv:violation H g x E j S u=some v)
    (hMass:numeratorMass p W=64*(E:ℚ)*(mass p:ℚ))
    (hGap:∀ h,H h→h x≠g x→(4*(j:ℚ)-1)*(mass p:ℚ)≤numeratorGap p W h g) :
    (mass p:ℚ)≤qdot p (fun z=>slope g v z*(W z-(u z:ℚ))) := by
  have hm:0<(mass p:ℚ):=by exact_mod_cast hp
  have Hmass:=abs_le.mp hb.1
  unfold Accurate at *
  unfold numeratorMass at hMass
  rcases violation_some H g x E j S u v hv with ⟨rfl,hl⟩|⟨rfl,hh⟩|⟨h,rfl,hh,hn,hlt⟩
  · simp only [slope,one_mul]
    rw [qdot_sub]
    have H:=mul_lt_mul_of_pos_left hl hm
    nlinarith
  · simp only [slope]
    rw [qdot_scale,qdot_sub]
    have H:=mul_lt_mul_of_pos_left hh hm
    nlinarith
  · have Hbound:=abs_le.mp (hb.2 h hh)
    have H:=mul_lt_mul_of_pos_left hlt hm
    have hg:=hGap h hh hn
    unfold empiricalGap at H
    unfold numeratorGap at hg
    simp only [slope]
    have he : (fun z:Point n=>indicator h g z*(W z-(u z:ℚ)))=
      (fun z:Point n=>W z*indicator h g z-(u z:ℚ)*indicator h g z) := by
      funext z; ring
    rw [he,qdot_sub]
    nlinarith

theorem block_accept_bounds {n:ℕ} (H:Class n) (p:Point n→ℕ) (g:Classifier n) (x:Point n)
    (E j:ℕ) (S:List (Example n)) (u:Point n→ℕ)
    (hb:GoodBlock H p g S u) (hv:violation H g x E j S u=none) :
    (64*(E:ℚ)-3)*(mass p:ℚ)≤numeratorMass p (fun z=>(u z:ℚ)) ∧
    numeratorMass p (fun z=>(u z:ℚ))≤(64*(E:ℚ)+3)*(mass p:ℚ) ∧
    ∀ h,H h→h x≠g x→(4*(j:ℚ)-4)*(mass p:ℚ)≤numeratorGap p (fun z=>(u z:ℚ)) h g := by
  have hm:0≤(mass p:ℚ):=by positivity
  have Hmass:=abs_le.mp hb.1
  rcases violation_none H g x E j S u hv with ⟨hl,hh,hg⟩
  have H1:=mul_le_mul_of_nonneg_left hl hm
  have H2:=mul_le_mul_of_nonneg_left hh hm
  refine ⟨?_,?_,?_⟩
  · unfold numeratorMass; linarith
  · unfold numeratorMass; linarith
  · intro h hh hn
    have Hb:=abs_le.mp (hb.2 h hh)
    have H3:=mul_le_mul_of_nonneg_left (hg h hh hn) hm
    unfold empiricalGap at H3
    unfold numeratorGap
    linarith

end CertifiedRobustness.Learning


-- === ReweightSigns.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical
open Real

def signedSum {m:ℕ} (d:Fin m→ℝ) (b:Fin m→Bool) : ℝ :=
  ∑ i, if b i then d i else -d i

noncomputable def signTail {m:ℕ} (d:Fin m→ℝ) (t:ℝ) : Finset (Fin m→Bool) :=
  Finset.univ.filter (fun b=>t≤signedSum d b)

theorem sign_exp_sum (m:ℕ) (d:Fin m→ℝ) (a:ℝ) :
    (∑ b:Fin m→Bool, Real.exp (a*signedSum d b))=
      ∏ i, (Real.exp (a*d i)+Real.exp (-a*d i)) := by
  calc
    _ = ∑ b:Fin m→Bool, ∏ i, Real.exp (a*(if b i then d i else -d i)) := by
      apply Finset.sum_congr rfl
      intro b _
      unfold signedSum
      rw [Finset.mul_sum,Real.exp_sum]
    _ = ∏ i:Fin m, ∑ b:Bool, Real.exp (a*(if b then d i else -d i)) := by
      simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (ι:=Fin m) (Finset.univ:Finset Bool)
        (fun i b=>Real.exp (a*(if b then d i else -d i))))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      simp [Fintype.sum_bool,add_comm,mul_neg,neg_mul]

theorem exp_sign_pair (a x:ℝ) (hx:-1≤x ∧ x≤1) :
    Real.exp (a*x)+Real.exp (-a*x)≤2*Real.exp (a^2/2) := by
  have H:=Real.cosh_le_exp_half_sq (a*x)
  have H1:0≤1-x^2:=by nlinarith [mul_nonneg (show 0≤1-x by linarith [hx.2]) (show 0≤1+x by linarith [hx.1])]
  have H2:(a*x)^2/2≤a^2/2:=by nlinarith [mul_nonneg (sq_nonneg a) H1]
  have H3:=Real.exp_le_exp.mpr H2
  rw [Real.cosh_eq] at H
  have He:-(a*x)= -a*x:=by ring
  rw [He] at H
  linarith

theorem signed_tail_count {m:ℕ} (hm:0<m) (d:Fin m→ℝ) (hd:∀ i,-1≤d i∧d i≤1)
    (t:ℝ) (ht:0≤t) :
    ((signTail d t).card:ℝ)≤(2:ℝ)^m*Real.exp (-t^2/(2*(m:ℝ))) := by
  let a:ℝ:=t/(m:ℝ)
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have ha:0≤a:=div_nonneg ht (le_of_lt hmR)
  let S:=signTail d t
  have H:(S.card:ℝ)*Real.exp (a*t)≤∑ b:Fin m→Bool,Real.exp (a*signedSum d b) := by
    calc
      _ = ∑ b∈S,Real.exp (a*t) := by simp
      _ ≤ ∑ b∈S,Real.exp (a*signedSum d b) := by
        apply Finset.sum_le_sum
        intro b hb
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ ha
        exact (Finset.mem_filter.mp hb).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Real.exp_nonneg _)
  rw [sign_exp_sum] at H
  have Hprod:(∏ i:Fin m, (Real.exp (a*d i)+Real.exp (-a*d i))) ≤
      ∏ _i:Fin m, 2*Real.exp (a^2/2) := by
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact exp_sign_pair a (d i) (hd i)
  have Hconst : (∏ _i:Fin m,2*Real.exp (a^2/2)) =
       (2:ℝ)^m*Real.exp ((m:ℝ)*a^2/2) := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    rw [←Real.exp_nat_mul]
    ring_nf
  rw [Hconst] at Hprod
  have A: (S.card:ℝ)≤ (2:ℝ)^m*Real.exp ((m:ℝ)*a^2/2)/Real.exp (a*t) :=
     (le_div_iff₀ (Real.exp_pos _)).mpr (H.trans Hprod)
  have eq: (2:ℝ)^m*Real.exp ((m:ℝ)*a^2/2)/Real.exp (a*t)=
      (2:ℝ)^m*Real.exp (-t^2/(2*(m:ℝ))) := by
    rw [mul_div_assoc,←Real.exp_sub]
    congr 2
    dsimp [a]
    field_simp
    <;> ring
  rw [eq] at A
  exact A

theorem signed_abs_tail_count {m:ℕ} (hm:0<m) (d:Fin m→ℝ) (hd:∀ i,-1≤d i∧d i≤1)
    (t:ℝ) (ht:0≤t) :
    ((Finset.univ.filter (fun b:Fin m→Bool=>t≤|signedSum d b|)).card:ℝ)≤
      2*(2:ℝ)^m*Real.exp (-t^2/(2*(m:ℝ))) := by
  let S:=Finset.univ.filter (fun b:Fin m→Bool=>t≤|signedSum d b|)
  have sub:S⊆signTail d t ∪ signTail (fun i=>-d i) t := by
    intro b hb
    have H:= (Finset.mem_filter.mp hb).2
    by_cases h:0≤signedSum d b
    · rw [abs_of_nonneg h] at H
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    · rw [abs_of_nonpos (le_of_not_ge h)] at H
      have He:signedSum (fun i=>-d i) b= -signedSum d b:=by
        unfold signedSum
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases hb:b i <;> simp [hb]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [He]⟩)
  have A:=Finset.card_le_card sub
  have B:=Finset.card_union_le (signTail d t) (signTail (fun i=>-d i) t)
  have H1:=signed_tail_count hm d hd t ht
  have H2:=signed_tail_count hm (fun i=>-d i) (fun i=>by have H:=hd i; constructor <;> linarith) t ht
  have C:(S.card:ℝ)≤((signTail d t).card:ℝ)+((signTail (fun i=>-d i) t).card:ℝ):=by exact_mod_cast A.trans B
  change (S.card:ℝ)≤_
  linarith
end CertifiedRobustness.Learning


-- === ReweightProbability.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

structure FinLaw (α:Type*) [Fintype α] where
  weight : α→ℝ
  nonneg : ∀ x,0≤weight x
  total : ∑ x,weight x=1

def fexpect {α:Type*} [Fintype α] (p:FinLaw α) (f:α→ℝ) : ℝ :=
  ∑ x,p.weight x*f x

noncomputable def fprob {α:Type*} [Fintype α] (p:FinLaw α) (P:α→Prop) : ℝ :=
  fexpect p (fun x=>if P x then 1 else 0)

theorem fexpect_mono {α:Type*} [Fintype α] (p:FinLaw α) (f g:α→ℝ) (h:∀ x,f x≤g x) :
    fexpect p f≤fexpect p g := Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (h x) (p.nonneg x))

theorem fexpect_const {α:Type*} [Fintype α] (p:FinLaw α) (c:ℝ) :
    fexpect p (fun _=>c)=c := by
  unfold fexpect
  change (∑ x,p.weight x*c)=c
  rw [←Finset.sum_mul,p.total,one_mul]

theorem fexpect_add {α:Type*} [Fintype α] (p:FinLaw α) (f g:α→ℝ) :
    fexpect p (fun x=>f x+g x)=fexpect p f+fexpect p g := by
  simp only [fexpect,mul_add,Finset.sum_add_distrib]

theorem fexpect_sub {α:Type*} [Fintype α] (p:FinLaw α) (f g:α→ℝ) :
    fexpect p (fun x=>f x-g x)=fexpect p f-fexpect p g := by
  simp only [fexpect,mul_sub,Finset.sum_sub_distrib]

theorem fexpect_scale {α:Type*} [Fintype α] (p:FinLaw α) (f:α→ℝ) (c:ℝ) :
    fexpect p (fun x=>c*f x)=c*fexpect p f := by
  unfold fexpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fexpect_sum {α β:Type*} [Fintype α] (p:FinLaw α) (s:Finset β) (f:β→α→ℝ) :
    fexpect p (fun x=>∑ i∈s,f i x)=∑ i∈s,fexpect p (f i) := by
  unfold fexpect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem fprob_nonneg {α:Type*} [Fintype α] (p:FinLaw α) (P:α→Prop) : 0≤fprob p P := by
  unfold fprob fexpect
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (p.nonneg x)
  change 0≤(if P x then (1:ℝ) else 0)
  split <;> norm_num

theorem fprob_mono {α:Type*} [Fintype α] (p:FinLaw α) (P Q:α→Prop) (h:∀ x,P x→Q x) :
    fprob p P≤fprob p Q := by
  unfold fprob
  apply fexpect_mono
  intro x
  by_cases hp:P x
  · simp [hp,h x hp]
  · simp [hp]; split <;> norm_num

theorem fprob_compl {α:Type*} [Fintype α] (p:FinLaw α) (P:α→Prop) :
    fprob p (fun x=>¬P x)=1-fprob p P := by
  unfold fprob
  calc
    _ = fexpect p (fun x=>1-(if P x then (1:ℝ) else 0)) := by
      congr 1
      funext x
      by_cases hx:P x <;> simp [hx]
    _ = _ := by rw [fexpect_sub,fexpect_const]

theorem fprob_or {α:Type*} [Fintype α] (p:FinLaw α) (P Q:α→Prop) :
    fprob p (fun x=>P x∨Q x)≤fprob p P+fprob p Q := by
  unfold fprob
  rw [←fexpect_add]
  apply fexpect_mono
  intro x
  by_cases hp:P x <;> by_cases hq:Q x <;> simp [hp,hq]

theorem fprob_union {α β:Type*} [Fintype α] (p:FinLaw α) (s:Finset β) (P:β→α→Prop) :
    fprob p (fun x=>∃ i∈s,P i x)≤∑ i∈s,fprob p (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [fprob,fexpect]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he:(fun x=>∃ j∈insert i s,P j x)=(fun x=>P i x∨∃ j∈s,P j x) := by
      funext x
      simp [Finset.mem_insert]
    rw [he]
    have H:=fprob_or p (P i) (fun x=>∃ j∈s,P j x)
    linarith

noncomputable def pairLaw {α β:Type*} [Fintype α] [Fintype β] (p:FinLaw α) (q:FinLaw β) : FinLaw (α×β) where
  weight x:=p.weight x.1*q.weight x.2
  nonneg x:=mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp_rw [←Finset.mul_sum,q.total,mul_one,p.total]

theorem fexpect_pair {α β:Type*} [Fintype α] [Fintype β] (p:FinLaw α) (q:FinLaw β) (f:α×β→ℝ) :
    fexpect (pairLaw p q) f=fexpect p (fun x=>fexpect q (fun y=>f (x,y))) := by
  unfold fexpect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change p.weight x*q.weight y*f (x,y)=_
  ring

theorem fprob_pair {α β:Type*} [Fintype α] [Fintype β] (p:FinLaw α) (q:FinLaw β) (P:α×β→Prop) :
    fprob (pairLaw p q) P=fexpect p (fun x=>fprob q (fun y=>P (x,y))) := by
  unfold fprob
  rw [fexpect_pair]

theorem fprob_equiv {α:Type*} [Fintype α] (p:FinLaw α) (e:Equiv.Perm α)
    (he:∀ x,p.weight (e x)=p.weight x) (P:α→Prop) :
    fprob p (fun x=>P (e x))=fprob p P := by
  unfold fprob fexpect
  symm
  apply Fintype.sum_equiv e.symm
  intro x
  have h:=he (e.symm x)
  rw [e.apply_symm_apply] at h
  change p.weight x*(if P x then (1:ℝ) else 0)=p.weight (e.symm x)*(if P (e (e.symm x)) then 1 else 0)
  rw [e.apply_symm_apply,h]

noncomputable def piLaw {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) : FinLaw (Fin m→α) where
  weight s:=∏ i,p.weight (s i)
  nonneg s:=Finset.prod_nonneg (fun i _=>p.nonneg _)
  total:=by
    simpa only [Fintype.piFinset_univ,p.total,Finset.prod_const_one] using
      (Finset.sum_prod_piFinset (ι:=Fin m) (Finset.univ:Finset α) (fun _ x=>p.weight x))

theorem fexpect_pi_prod {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) (f:Fin m→α→ℝ) :
    fexpect (piLaw p m) (fun s=>∏ i,f i (s i))=∏ i,fexpect p (f i) := by
  unfold fexpect
  change (∑ s:(Fin m→α),(∏ i,p.weight (s i))*(∏ i,f i (s i)))=_
  conv_lhs => arg 2; ext s; rw [←Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (ι:=Fin m) (Finset.univ:Finset α) (fun i x=>p.weight x*f i x))

theorem fexpect_coord {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) (i:Fin m) (f:α→ℝ) :
    fexpect (piLaw p m) (fun s=>f (s i))=fexpect p f := by
  have H:=fexpect_pi_prod p m (fun j x=>if j=i then f x else 1)
  have h1 : (fun s:Fin m→α=>∏ j:Fin m,if j=i then f (s j) else 1)=(fun s=>f (s i)) := by
    funext s; simp
  rw [h1] at H
  have h2:(fun j:Fin m=>fexpect p (fun x=>if j=i then f x else 1))=
      (fun j:Fin m=>if j=i then fexpect p f else 1) := by
    funext j
    by_cases hj:j=i
    · subst j; simp
    · simp [hj,fexpect_const]
  rw [h2] at H
  simpa using H

theorem fexpect_two_coord {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) (i j:Fin m)
    (hij:i≠j) (f g:α→ℝ) :
    fexpect (piLaw p m) (fun s=>f (s i)*g (s j))=fexpect p f*fexpect p g := by
  have H:=fexpect_pi_prod p m (fun k x=>(if k=i then f x else 1)*(if k=j then g x else 1))
  have h1 : (fun s:Fin m→α=>∏ k, (if k=i then f (s k) else 1)*(if k=j then g (s k) else 1))=
      (fun s=>f (s i)*g (s j)) := by
    funext s
    rw [Finset.prod_mul_distrib]
    simp
  rw [h1] at H
  have h2:(fun k:Fin m=>fexpect p (fun x=>(if k=i then f x else 1)*(if k=j then g x else 1)))=
      (fun k:Fin m=>(if k=i then fexpect p f else 1)*(if k=j then fexpect p g else 1)) := by
    funext k
    by_cases hk:k=i <;> by_cases hj:k=j
    · exact False.elim (hij (hk.symm.trans hj))
    · simp [hk,hj,hij,hij.symm]
    · simp [hk,hj,hij,hij.symm]
    · simp [hk,hj,fexpect_const]
  rw [h2,Finset.prod_mul_distrib] at H
  simpa using H

noncomputable def avg {α:Type*} {m:ℕ} (f:α→ℝ) (s:Fin m→α) : ℝ :=
  (∑ i,f (s i))/(m:ℝ)

theorem centered_square_bound {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) (f:α→ℝ)
    (hf:∀ x,0≤f x ∧ f x≤1) :
    fexpect (piLaw p m) (fun s=>(∑ i,(f (s i)-fexpect p f))^2)≤(m:ℝ) := by
  let mu:=fexpect p f
  let g:α→ℝ:=fun x=>f x-mu
  have hmu:0≤mu ∧ mu≤1 := by
    constructor
    · have := fexpect_mono p (fun _=>0) f (fun x=>(hf x).1)
      rwa [fexpect_const] at this
    · have := fexpect_mono p f (fun _=>1) (fun x=>(hf x).2)
      rwa [fexpect_const] at this
  have hg:fexpect p g=0:=by
    unfold g
    rw [fexpect_sub,fexpect_const]
    simp [mu]
  have hg2:fexpect p (fun x=>(g x)^2)≤1:=by
    rw [←fexpect_const p 1]
    apply fexpect_mono
    intro x
    have H:=hf x
    unfold g
    nlinarith [mul_nonneg (show 0≤1-(f x-mu) by linarith [hmu.1,hmu.2,H.1,H.2])
      (show 0≤1+(f x-mu) by linarith [hmu.1,hmu.2,H.1,H.2])]
  change fexpect (piLaw p m) (fun s=>(∑ i,g (s i))^2)≤_
  have hsum : (fun s:Fin m→α=>(∑ i,g (s i))^2)=
      (fun s:Fin m→α=>∑ i,∑ j,g (s i)*g (s j)) := by
    funext s
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hsum,fexpect_sum]
  simp_rw [fexpect_sum]
  calc
    _ ≤ ∑ i:Fin m, ∑ j:Fin m, if i=j then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij:i=j
      · subst j
        simp only [ite_true]
        have H:=fexpect_coord p m i (fun x=>(g x)^2)
        simp only [pow_two] at H hg2
        rw [H]
        exact hg2
      · simp [hij,fexpect_two_coord p m i j hij g g,hg]
    _ = _ := by simp

theorem fixed_deviation {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) (hm:0<m) (f:α→ℝ)
    (hf:∀ x,0≤f x ∧ f x≤1) (e:ℝ) (he:0<e) :
    fprob (piLaw p m) (fun s=>e < |avg f s-fexpect p f|)≤1/((m:ℝ)*e^2) := by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  let P: (Fin m→α)→Prop := fun s=>e < |avg f s-fexpect p f|
  let c:ℝ:=((m:ℝ)*e)^2
  have hc:0<c:=by dsimp [c]; positivity
  have H : c*fprob (piLaw p m) P≤fexpect (piLaw p m) (fun s=>(∑ i,(f (s i)-fexpect p f))^2) := by
    unfold fprob
    rw [←fexpect_scale]
    apply fexpect_mono
    intro s
    by_cases hp:P s
    · change c*(if P s then (1:ℝ) else 0)≤(∑ i:Fin m,(f (s i)-fexpect p f))^2
      rw [if_pos hp,mul_one]
      have heq: (∑ i:Fin m,(f (s i)-fexpect p f))=
          (m:ℝ)*(avg f s-fexpect p f):=by
        unfold avg
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        <;> ring
      change e < |avg f s-fexpect p f| at hp
      rw [heq]
      dsimp [c]
      have H:=sq_abs (avg f s-fexpect p f)
      have H1: e^2≤|avg f s-fexpect p f|^2:=pow_le_pow_left₀ (le_of_lt he) (le_of_lt hp) 2
      nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr H1)]
    · change c*(if P s then (1:ℝ) else 0)≤(∑ i:Fin m,(f (s i)-fexpect p f))^2
      rw [if_neg hp,mul_zero]
      positivity
  have H2:=centered_square_bound p m f hf
  have H3:(fprob (piLaw p m) P)≤(m:ℝ)/c:=(le_div_iff₀ hc).mpr (by linarith [H.trans H2])
  change fprob (piLaw p m) P≤_
  convert H3 using 1
  dsimp [c]
  field_simp
  <;> ring
end CertifiedRobustness.Learning


-- === ReweightRun.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

noncomputable def runLevel {n:ℕ} (H:Class n) (g:Classifier n) (x:Point n) (E D j:ℕ) :
    List (List (Example n))→(Point n→ℕ)→Option (Point n→ℕ)
  | [],_ => none
  | S::rest,u =>
      match violation H g x E j S u with
      | none => some u
      | some v => runLevel H g x E D j rest (advance D g v u)

noncomputable def safeLevel {n:ℕ} (H:Class n) (p:Point n→ℕ) (g:Classifier n)
    (x:Point n) (E D j:ℕ) : List (List (Example n))→(Point n→ℕ)→Prop
  | [],_ => True
  | S::rest,u => GoodBlock H p g S u ∧
      match violation H g x E j S u with
      | none => True
      | some v => safeLevel H p g x E D j rest (advance D g v u)

def acceptedBounds {n:ℕ} (H:Class n) (p:Point n→ℕ) (g:Classifier n) (x:Point n)
    (E D j:ℕ) (u:Point n→ℕ) : Prop :=
  (∀ z,u z≤D) ∧
  (64*(E:ℚ)-3)*(mass p:ℚ)≤numeratorMass p (fun z=>(u z:ℚ)) ∧
  numeratorMass p (fun z=>(u z:ℚ))≤(64*(E:ℚ)+3)*(mass p:ℚ) ∧
  ∀ h,H h→h x≠g x→(4*(j:ℚ)-4)*(mass p:ℚ)≤numeratorGap p (fun z=>(u z:ℚ)) h g

theorem run_accepted {n:ℕ} (H:Class n) (p:Point n→ℕ) (g:Classifier n) (x:Point n)
    (E D j:ℕ) (B:List (List (Example n))) (u w:Point n→ℕ)
    (hu:∀ z,u z≤D) (hs:safeLevel H p g x E D j B u)
    (hr:runLevel H g x E D j B u=some w) :
    acceptedBounds H p g x E D j w := by
  induction B generalizing u with
  | nil => simp [runLevel] at hr
  | cons S rest ih =>
    cases hv:violation H g x E j S u with
    | none =>
      have he:u=w:=by simpa [runLevel,hv] using hr
      subst w
      have hb:GoodBlock H p g S u:=by simpa [safeLevel,hv] using hs
      exact ⟨hu,block_accept_bounds H p g x E j S u hb hv⟩
    | some v =>
      have hs':safeLevel H p g x E D j rest (advance D g v u):=(by simpa [safeLevel,hv] using hs :
        GoodBlock H p g S u ∧ safeLevel H p g x E D j rest (advance D g v u)).2
      exact ih _ (advance_box D g v u hu) hs' (by simpa [runLevel,hv] using hr)

theorem run_failure_energy {n:ℕ} (H:Class n) (p:Point n→ℕ) (g:Classifier n) (x:Point n)
    (E D j:ℕ) (B:List (List (Example n))) (u:Point n→ℕ) (W:Point n→ℚ)
    (hp:0<mass p) (hu:∀ z,u z≤D) (hW:∀ z,0≤W z ∧ W z≤(D:ℚ))
    (hMass:numeratorMass p W=64*(E:ℚ)*(mass p:ℚ))
    (hGap:∀ h,H h→h x≠g x→(4*(j:ℚ)-1)*(mass p:ℚ)≤numeratorGap p W h g)
    (hs:safeLevel H p g x E D j B u)
    (hr:runLevel H g x E D j B u=none) :
    (B.length:ℚ)*(mass p:ℚ)≤energy p (fun z=>(u z:ℚ)) W := by
  induction B generalizing u with
  | nil => simpa using energy_nonneg p (fun z=>(u z:ℚ)) W
  | cons S rest ih =>
    cases hv:violation H g x E j S u with
    | none => simp [runLevel,hv] at hr
    | some v =>
      have HS:GoodBlock H p g S u ∧ safeLevel H p g x E D j rest (advance D g v u):=by
        simpa [safeLevel,hv] using hs
      have Sep:=block_separation H p g x E j S u W v hp HS.1 hv hMass hGap
      have Des:=projected_descent p (D:ℚ) (fun z=>(u z:ℚ)) W (slope g v) hW (slope_bound g v) Sep
      rw [←advance_projected D g v u hu] at Des
      have I:=ih (advance D g v u) (advance_box D g v u hu) HS.2 (by simpa [runLevel,hv] using hr)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

theorem run_feasible_accepts {n:ℕ} (H:Class n) (p:Point n→ℕ) (g:Classifier n) (x:Point n)
    (E D j:ℕ) (B:List (List (Example n))) (u:Point n→ℕ) (W:Point n→ℚ)
    (hp:0<mass p) (hB:D^2+1≤B.length) (hu:∀ z,u z≤D)
    (hW:∀ z,0≤W z ∧ W z≤(D:ℚ))
    (hMass:numeratorMass p W=64*(E:ℚ)*(mass p:ℚ))
    (hGap:∀ h,H h→h x≠g x→(4*(j:ℚ)-1)*(mass p:ℚ)≤numeratorGap p W h g)
    (hs:safeLevel H p g x E D j B u) :
    ∃ w, runLevel H g x E D j B u=some w := by
  cases h:runLevel H g x E D j B u with
  | some w => exact ⟨w,rfl⟩
  | none =>
    exfalso
    have H:=run_failure_energy H p g x E D j B u W hp hu hW hMass hGap hs h
    have hu':∀ z,0≤(u z:ℚ) ∧ (u z:ℚ)≤(D:ℚ):=fun z=>⟨by positivity,by exact_mod_cast hu z⟩
    have Bound:=energy_bound p (D:ℚ) (fun z=>(u z:ℚ)) W hu' hW
    have pp:0<(mass p:ℚ):=by exact_mod_cast hp
    have hb:(D:ℚ)^2+1≤(B.length:ℚ):=by exact_mod_cast hB
    have K:=mul_le_mul_of_nonneg_right hb (le_of_lt pp)
    linarith

theorem run_comparator_accepts {n:ℕ} (H:Class n) (p:Point n→ℕ) (f g:Classifier n) (x:Point n)
    (E Q j a b:ℕ) (B:List (List (Example n))) (v:Reweighting n)
    (hp:0<mass p) (hB:(64*E*Q)^2+1≤B.length) (hv:Retains p Q v) (hb:0<b)
    (hlevel:j*b≤16*E*a) (hgap:CertificateGap H f x (weighted p v) a b)
    (hlabel:g x=f x)
    (hproxy:64*(E:ℚ)*(Q:ℚ)*(errors p g f:ℚ)≤(mass p:ℚ))
    (hs:safeLevel H p g x E (64*E*Q) j B (fun _=>0)) :
    ∃ w, runLevel H g x E (64*E*Q) j B (fun _=>0)=some w := by
  obtain ⟨hbox,hm,hg⟩:=scaled_proxy_feasible H f g x p E Q j a b v hp hv hb hlevel hgap hlabel hproxy
  apply run_feasible_accepts H p g x E (64*E*Q) j B (fun _=>0) (scaledComparator p E v) hp hB (fun _=>Nat.zero_le _) _ hm hg hs
  intro z
  push_cast
  exact hbox z

end CertifiedRobustness.Learning


-- === ReweightUniform.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

noncomputable def fairLaw (m:ℕ) : FinLaw (Fin m→Bool) where
  weight _:=1/(2:ℝ)^m
  nonneg _:=by positivity
  total:=by
    simp [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem fair_prob_card (m:ℕ) (P:(Fin m→Bool)→Prop) :
    fprob (fairLaw m) P=((Finset.univ.filter P).card:ℝ)/(2:ℝ)^m := by
  unfold fprob fexpect
  change (∑ b:(Fin m→Bool),(1/(2:ℝ)^m)*(if P b then 1 else 0))=_
  rw [←Finset.mul_sum]
  have H:(∑ b:(Fin m→Bool),if P b then (1:ℝ) else 0)=((Finset.univ.filter P).card:ℝ):=by simp
  rw [H]
  ring

def switchPair {α:Type*} {m:ℕ} (b:Fin m→Bool) :
    Equiv.Perm ((Fin m→α)×(Fin m→α)) where
  toFun st:=(fun i=>if b i then st.1 i else st.2 i, fun i=>if b i then st.2 i else st.1 i)
  invFun st:=(fun i=>if b i then st.1 i else st.2 i, fun i=>if b i then st.2 i else st.1 i)
  left_inv st:=by
    apply Prod.ext <;> funext i <;> dsimp <;> cases hb:b i <;> simp [hb]
  right_inv st:=by
    apply Prod.ext <;> funext i <;> dsimp <;> cases hb:b i <;> simp [hb]

theorem switch_weight {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) (b:Fin m→Bool)
    (st:(Fin m→α)×(Fin m→α)) :
    (pairLaw (piLaw p m) (piLaw p m)).weight (switchPair b st)=
    (pairLaw (piLaw p m) (piLaw p m)).weight st := by
  change (∏ i,p.weight (if b i then st.1 i else st.2 i))*(∏ i,p.weight (if b i then st.2 i else st.1 i))=
    (∏ i,p.weight (st.1 i))*(∏ i,p.weight (st.2 i))
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hb:b i <;> simp [hb,mul_comm]

theorem expect_exchange {α β:Type*} [Fintype α] [Fintype β]
    (p:FinLaw α) (q:FinLaw β) (f:α→β→ℝ) :
    fexpect p (fun x=>fexpect q (f x))=fexpect q (fun y=>fexpect p (fun x=>f x y)) := by
  unfold fexpect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

noncomputable def deltaVec {α:Type*} {m:ℕ} (st:(Fin m→α)×(Fin m→α)) (f:α→ℝ) :
    Fin m→ℝ:=fun i=>f (st.1 i)-f (st.2 i)

theorem switched_difference {α:Type*} {m:ℕ} (hm:0<m)
    (st:(Fin m→α)×(Fin m→α)) (f:α→ℝ) (b:Fin m→Bool) :
    avg f (switchPair b st).1-avg f (switchPair b st).2=
      signedSum (deltaVec st f) b/(m:ℝ) := by
  unfold avg signedSum deltaVec
  rw [←sub_div,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change f (if b i then st.1 i else st.2 i)-f (if b i then st.2 i else st.1 i)=
    if b i then f (st.1 i)-f (st.2 i) else -(f (st.1 i)-f (st.2 i))
  cases hb:b i <;> simp [hb] <;> ring

theorem fair_sign_prob {m:ℕ} (hm:0<m) (d:Fin m→ℝ) (hd:∀ i,-1≤d i∧d i≤1)
    (t:ℝ) (ht:0≤t) :
    fprob (fairLaw m) (fun b=>t≤|signedSum d b|)≤
      2*Real.exp (-t^2/(2*(m:ℝ))) := by
  rw [fair_prob_card]
  have H:=signed_abs_tail_count hm d hd t ht
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^m)).mpr
  convert H using 1 <;> ring

theorem fixed_pair_bound {α:Type*} {m:ℕ} (hm:0<m) (F:Finset (α→ℝ))
    (hf:∀ f∈F,∀ x,0≤f x∧f x≤1) (st:(Fin m→α)×(Fin m→α))
    (e:ℝ) (he:0<e) (K:ℕ) (hK:(F.image (deltaVec st)).card≤K) :
    fprob (fairLaw m) (fun b=>∃ f∈F,e/2 < |avg f (switchPair b st).1-avg f (switchPair b st).2|)≤
      2*(K:ℝ)*Real.exp (-(m:ℝ)*e^2/8) := by
  let D:=F.image (deltaVec st)
  let t:ℝ:=(m:ℝ)*e/2
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have Hsub : fprob (fairLaw m) (fun b=>∃ f∈F,e/2 < |avg f (switchPair b st).1-avg f (switchPair b st).2|)≤
      fprob (fairLaw m) (fun b=>∃ d∈D,t≤|signedSum d b|) := by
    apply fprob_mono
    intro b hb
    obtain ⟨f,hf',h⟩:=hb
    refine ⟨deltaVec st f,Finset.mem_image.mpr ⟨f,hf',rfl⟩,?_⟩
    rw [switched_difference hm st f b,abs_div,abs_of_pos hmR] at h
    have hh: (e/2)*(m:ℝ) < |signedSum (deltaVec st f) b| := (lt_div_iff₀ hmR).mp h
    dsimp [t]
    linarith
  have H:=fprob_union (fairLaw m) D (fun d b=>t≤|signedSum d b|)
  have H1: (∑ d∈D,fprob (fairLaw m) (fun b=>t≤|signedSum d b|))≤
      ∑ _d∈D,2*Real.exp (-t^2/(2*(m:ℝ))) := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨f,hf',rfl⟩:=Finset.mem_image.mp hd
    apply fair_sign_prob hm
    · intro i
      have A:=hf f hf' (st.1 i)
      have B:=hf f hf' (st.2 i)
      unfold deltaVec
      constructor <;> linarith [A.1,A.2,B.1,B.2]
    · dsimp [t]; positivity
  have H2: (∑ _d∈D,2*Real.exp (-t^2/(2*(m:ℝ))))≤
      2*(K:ℝ)*Real.exp (-(m:ℝ)*e^2/8) := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    have hE: -t^2/(2*(m:ℝ))= -(m:ℝ)*e^2/8:=by
      dsimp [t]
      field_simp
      <;> ring
    rw [hE]
    have Hc:(D.card:ℝ)≤(K:ℝ):=by exact_mod_cast hK
    have hnonneg:0≤2*Real.exp (-(m:ℝ)*e^2/8):=by positivity
    have :=mul_le_mul_of_nonneg_right Hc hnonneg
    linarith
  exact Hsub.trans (H.trans (H1.trans H2))

theorem pair_uniform_bound {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) (hm:0<m)
    (F:Finset (α→ℝ)) (hf:∀ f∈F,∀ x,0≤f x∧f x≤1)
    (e:ℝ) (he:0<e) (K:ℕ)
    (hpat:∀ st:(Fin m→α)×(Fin m→α),(F.image (deltaVec st)).card≤K) :
    fprob (pairLaw (piLaw p m) (piLaw p m))
      (fun st=>∃ f∈F,e/2 < |avg f st.1-avg f st.2|)≤
      2*(K:ℝ)*Real.exp (-(m:ℝ)*e^2/8) := by
  let ps:=pairLaw (piLaw p m) (piLaw p m)
  let P:((Fin m→α)×(Fin m→α))→Prop:=fun st=>∃ f∈F,e/2 < |avg f st.1-avg f st.2|
  have hE: fprob ps P =
      fexpect (fairLaw m) (fun b=>fprob ps (fun st=>P (switchPair b st))) := by
    have heq:(fun b=>fprob ps (fun st=>P (switchPair b st)))=(fun _=>fprob ps P):=by
      funext b
      exact fprob_equiv ps (switchPair b) (switch_weight p m b) P
    rw [heq,fexpect_const]
  rw [hE]
  unfold fprob
  rw [expect_exchange]
  have H : fexpect ps (fun st=>fprob (fairLaw m) (fun b=>P (switchPair b st)))≤
      2*(K:ℝ)*Real.exp (-(m:ℝ)*e^2/8) := by
    have Hm:=fexpect_mono ps (fun st=>fprob (fairLaw m) (fun b=>P (switchPair b st)))
      (fun _=>2*(K:ℝ)*Real.exp (-(m:ℝ)*e^2/8)) (fun st=>fixed_pair_bound hm F hf st e he K (hpat st))
    rwa [fexpect_const] at Hm
  exact H

theorem uniform_deviation {α:Type*} [Fintype α] (p:FinLaw α) (m:ℕ) (hm:0<m)
    (F:Finset (α→ℝ)) (hf:∀ f∈F,∀ x,0≤f x∧f x≤1)
    (e:ℝ) (he:0<e) (hsize:8≤(m:ℝ)*e^2) (K:ℕ)
    (hpat:∀ st:(Fin m→α)×(Fin m→α),(F.image (deltaVec st)).card≤K) :
    fprob (piLaw p m) (fun s=>∃ f∈F,e < |avg f s-fexpect p f|)≤
      4*(K:ℝ)*Real.exp (-(m:ℝ)*e^2/8) := by
  let ps:=piLaw p m
  let Bad:(Fin m→α)→Prop:=fun s=>∃ f∈F,e < |avg f s-fexpect p f|
  let Pair:((Fin m→α)×(Fin m→α))→Prop:=fun st=>∃ f∈F,e/2 < |avg f st.1-avg f st.2|
  have Hcond(s:Fin m→α) : (if Bad s then (1/2:ℝ) else 0)≤
      fprob ps (fun t=>Pair (s,t)) := by
    by_cases hs:Bad s
    · rw [if_pos hs]
      obtain ⟨f,hf',hbad⟩:=hs
      have H:=fixed_deviation p m hm f (hf f hf') (e/2) (by linarith)
      have Hd: 1/((m:ℝ)*(e/2)^2)≤1/2:=by
        apply (div_le_iff₀ (by positivity : (0:ℝ)<(m:ℝ)*(e/2)^2)).mpr
        nlinarith
      have HG:fprob ps (fun t=>¬(e/2 < |avg f t-fexpect p f|))≥1/2:=by
        rw [fprob_compl]
        linarith [H.trans Hd]
      refine HG.trans (fprob_mono ps _ _ ?_)
      intro t ht
      refine ⟨f,hf',?_⟩
      have Htri := abs_sub_le (avg f s) (avg f t) (fexpect p f)
      have htab : |avg f t-fexpect p f|≤e/2:=le_of_not_gt ht
      -- triangle inequality uses the ghost sample as intermediate point
      linarith
    · rw [if_neg hs]
      exact fprob_nonneg ps _
  have hsum:=fexpect_mono ps (fun s=>if Bad s then (1/2:ℝ) else 0)
    (fun s=>fprob ps (fun t=>Pair (s,t))) Hcond
  have Heq:(fun s=>if Bad s then (1/2:ℝ) else 0)=(fun s=>(1/2:ℝ)*(if Bad s then 1 else 0)):=by
    funext s
    by_cases hs:Bad s <;> simp [hs]
  rw [Heq,fexpect_scale,←fprob_pair] at hsum
  have hsum' : (1/2:ℝ)*fprob ps Bad≤fprob (pairLaw ps ps) Pair := by
    have hb : fprob ps Bad=fexpect ps (fun s=>if Bad s then (1:ℝ) else 0) := by
      unfold fprob
      congr 1
      funext s
      by_cases hs:Bad s <;> simp [hs]
    rw [hb]
    exact hsum
  have H2:=pair_uniform_bound p m hm F hf e he K hpat
  change fprob ps Bad≤_
  linarith [hsum',H2]
end CertifiedRobustness.Learning


-- === ReweightBest.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

def unitWeight (n:ℕ) : Reweighting n := (1,fun _=>1)

theorem unit_retains {n:ℕ} (p:Point n→ℕ) (Q:ℕ) (hQ:1≤Q) :
    Retains p Q (unitWeight n) := by
  refine ⟨⟨by simp [unitWeight],fun _=>le_rfl⟩,?_⟩
  have he:weighted p (unitWeight n)=p:=by funext z; simp [weighted,unitWeight]
  rw [he]
  exact Nat.mul_le_mul_right (mass p) hQ

theorem unit_gap {n:ℕ} (H:Class n) (f:Classifier n) (x:Point n) (p:Point n→ℕ) (E:ℕ)
    (hg:CertificateGap H f x p 1 E) :
    CertificateGap H f x (weighted p (unitWeight n)) 1 E := by
  have he:weighted p (unitWeight n)=p:=by funext z; simp [weighted,unitWeight]
  rwa [he]

theorem unit_good_if_no_opp {n:ℕ} (H:Class n) (f:Classifier n) (x:Point n) (p:Point n→ℕ)
    (Q:ℕ) (hQ:1≤Q) (hno:¬∃ h,H h∧h x≠f x) :
    GoodReweighting H f x p Q (unitWeight n) := by
  refine ⟨unit_retains p (2*Q) (by omega),?_⟩
  intro v hv a b hb hg h hh hn
  exact False.elim (hno ⟨h,hh,hn⟩)

noncomputable def acceptedLevels {n:ℕ} (H:Class n) (g:Classifier n) (x:Point n)
    (E Q:ℕ) (blocks:ℕ→List (List (Example n))) : Finset ℕ :=
  (Finset.range (16*E+1)).filter (fun j=>(runLevel H g x E (64*E*Q) j (blocks j) (fun _=>0)).isSome)

theorem mem_acceptedLevels {n:ℕ} (H:Class n) (g:Classifier n) (x:Point n)
    (E Q j:ℕ) (blocks:ℕ→List (List (Example n))) :
    j∈acceptedLevels H g x E Q blocks ↔ j≤16*E ∧
    ∃ w,runLevel H g x E (64*E*Q) j (blocks j) (fun _=>0)=some w := by
  simp only [acceptedLevels,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hj,ht⟩
    refine ⟨by omega,?_⟩
    generalize he:runLevel H g x E (64*E*Q) j (blocks j) (fun _=>0)=o at ht
    cases o with
    | none => simp at ht
    | some w=> exact ⟨w,rfl⟩
  · rintro ⟨hj,w,hw⟩
    exact ⟨by omega,by simp [hw]⟩

noncomputable def bestWeight {n:ℕ} (H:Class n) (g:Classifier n) (x:Point n)
    (E Q:ℕ) (blocks:ℕ→List (List (Example n))) : Reweighting n :=
  if hno:¬∃ h,H h∧h x≠g x then unitWeight n
  else if hs:(acceptedLevels H g x E Q blocks).Nonempty then
    (64*E*Q,(runLevel H g x E (64*E*Q) ((acceptedLevels H g x E Q blocks).max' hs)
      (blocks ((acceptedLevels H g x E Q blocks).max' hs)) (fun _=>0)).getD (fun _=>0))
  else unitWeight n

theorem best_good {n:ℕ} (H:Class n) (f g:Classifier n) (x:Point n)
    (p:Point n→ℕ) (E Q:ℕ) (blocks:ℕ→List (List (Example n)))
    (hp:0<mass p) (hE:2≤E) (hQ:1≤Q)
    (hgap:CertificateGap H f x p 1 E) (hlabel:g x=f x)
    (hproxy:64*(E:ℚ)*(Q:ℚ)*(errors p g f:ℚ)≤(mass p:ℚ))
    (hlength:∀ j≤16*E,(64*E*Q)^2+1≤(blocks j).length)
    (hsafe:∀ j≤16*E,safeLevel H p g x E (64*E*Q) j (blocks j) (fun _=>0)) :
    GoodReweighting H f x p Q (bestWeight H g x E Q blocks) := by
  unfold bestWeight
  split
  · rename_i hno
    apply unit_good_if_no_opp H f x p Q hQ
    simpa [hlabel] using hno
  · rename_i hop
    let L:=acceptedLevels H g x E Q blocks
    have h16:16≤16*E:=by omega
    obtain ⟨w16,hw16⟩:=run_comparator_accepts H p f g x E Q 16 1 E (blocks 16) (unitWeight n)
      hp (hlength 16 h16) (unit_retains p Q hQ) (by omega) (by omega)
      (unit_gap H f x p E hgap) hlabel hproxy (hsafe 16 h16)
    have hin:16∈L:=(mem_acceptedLevels H g x E Q 16 blocks).mpr ⟨h16,w16,hw16⟩
    have hne:L.Nonempty:=⟨16,hin⟩
    rw [dif_pos hne]
    let j:=L.max' hne
    have hjmem:j∈L:=Finset.max'_mem _ _
    have hj:16≤j:=Finset.le_max' _ _ hin
    obtain ⟨hjbound,w,hw⟩:=(mem_acceptedLevels H g x E Q j blocks).mp hjmem
    change GoodReweighting H f x p Q (64*E*Q,(runLevel H g x E (64*E*Q) j (blocks j) (fun _=>0)).getD (fun _=>0))
    rw [hw]
    change GoodReweighting H f x p Q (64*E*Q,w)
    obtain ⟨hwbox,hlo,hhi,hg⟩:=run_accepted H p g x E (64*E*Q) j (blocks j) (fun _=>0) w
      (fun _=>Nat.zero_le _) (hsafe j hjbound) hw
    have hbox:∀ z,0≤(w z:ℚ)∧(w z:ℚ)≤64*(E:ℚ)*(Q:ℚ):=by
      intro z
      exact ⟨by positivity,by exact_mod_cast hwbox z⟩
    apply accepted_good H f x p E Q j w hp hE hQ hj hwbox hlo hhi
    · intro h hh hn
      have G:=hg h hh (by simpa [hlabel] using hn)
      have A:=proxy_bound_reverse p (fun z=>(w z:ℚ)) (64*(E:ℚ)*(Q:ℚ)) h f g hbox
      linarith
    · intro v hv a b hb hgapv
      by_cases hlow:E*a≤b
      · exact Or.inl hlow
      · right
        have hop':∃ h,H h∧h x≠f x:=by
          by_contra Hn
          exact hop (by simpa [hlabel] using Hn)
        obtain ⟨h,hh,hn⟩:=hop'
        have hab:a≤b:=Nat.le_of_mul_le_mul_right ((hgapv h hh hn).trans
          (Nat.mul_le_mul_left b (errors_le_mass (weighted p v) h f))) (retained_pos p Q v hp hv)
        let t:=16*E*a/b
        have ht:t≤16*E:=by
          apply (Nat.div_le_iff_le_mul hb).2
          have H:=Nat.mul_le_mul_left (16*E) hab
          omega
        have hlevel:t*b≤16*E*a:=Nat.div_mul_le_self _ _
        obtain ⟨wt,hwt⟩:=run_comparator_accepts H p f g x E Q t a b (blocks t) v hp
          (hlength t ht) hv hb hlevel hgapv hlabel hproxy (hsafe t ht)
        have htmem:t∈L:=(mem_acceptedLevels H g x E Q t blocks).mpr ⟨ht,wt,hwt⟩
        have htj:t≤j:=Finset.le_max' _ _ htmem
        have hfloor:16*E*a<(t+1)*b:=by
          have H:=Nat.mod_add_div (16*E*a) b
          have H2:=Nat.mod_lt (16*E*a) hb
          dsimp [t]
          nlinarith
        exact hfloor.trans_le (Nat.mul_le_mul_right b (by omega))

noncomputable def proxyChoice {n:ℕ} (H:Class n) (S:List (Example n)) : Classifier n :=
  if h:∃ g,H g∧∀ e∈S,g e.1=e.2 then Classical.choose h else fun _=>false

theorem proxyChoice_spec {n:ℕ} (H:Class n) (f:Classifier n) (S:List (Example n))
    (hf:H f) (hS:∀ e∈S,f e.1=e.2) :
    H (proxyChoice H S) ∧ ∀ e∈S,(proxyChoice H S) e.1=e.2 := by
  unfold proxyChoice
  have he:∃ g,H g∧∀ e∈S,g e.1=e.2:=⟨f,hf,hS⟩
  rw [dif_pos he]
  exact Classical.choose_spec he

theorem proxyChoice_accuracy {n:ℕ} (H:Class n) (f:Classifier n) (x:Point n)
    (p:Point n→ℕ) (E Q:ℕ) (S:List (Example n)) (hp:0<mass p) (hE:2≤E) (hQ:1≤Q)
    (hf:H f) (hS:∀ e∈S,f e.1=e.2)
    (hgap:CertificateGap H f x p 1 E)
    (hblock:GoodBlock H p f S (fun _=>64*E*Q)) :
    let g:=proxyChoice H S
    g x=f x ∧ 64*(E:ℚ)*(Q:ℚ)*(errors p g f:ℚ)≤(mass p:ℚ) := by
  let g:=proxyChoice H S
  have hg:=proxyChoice_spec H f S hf hS
  have hmap:(S.map (fun e=>(64*(E:ℚ)*(Q:ℚ))*indicator g f e.1))=S.map (fun _=>0):=by
    apply List.map_congr_left
    intro e he
    have heq:(g e.1)=f e.1:= (hg.2 e he).trans (hS e he).symm
    simp [indicator,heq]
  have hemp:empirical S (fun z=>(64*(E:ℚ)*(Q:ℚ))*indicator g f z)=0:=by
    unfold empirical
    rw [hmap]
    simp
  have hacc:=hblock.2 g hg.1
  unfold Accurate at hacc
  push_cast at hacc
  rw [hemp,qdot_scale,←error_qdot,mul_zero,zero_sub,abs_neg] at hacc
  have hnonneg:0≤64*(E:ℚ)*(Q:ℚ)*(errors p g f:ℚ):=by positivity
  rw [abs_of_nonneg hnonneg] at hacc
  refine ⟨?_,hacc⟩
  by_contra hne
  have hbad:=hgap g hg.1 hne
  have Hgap:(mass p:ℚ)≤(E:ℚ)*(errors p g f:ℚ):=by exact_mod_cast (by simpa using hbad : mass p≤E*errors p g f)
  have Hq:1≤(Q:ℚ):=by exact_mod_cast hQ
  have Hpos:0<(mass p:ℚ):=by exact_mod_cast hp
  have Herr:0≤(E:ℚ)*(errors p g f:ℚ):=by positivity
  have Hmul:=mul_le_mul_of_nonneg_right (show 1≤(Q:ℚ) from Hq) Herr
  nlinarith

end CertifiedRobustness.Learning


-- === ReweightBlockBase.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

noncomputable def natLaw {n:ℕ} (p:Point n→ℕ) (hp:0<mass p) : FinLaw (Point n) where
  weight z:=(p z:ℝ)/(mass p:ℝ)
  nonneg z:=by positivity
  total:=by
    rw [←Finset.sum_div,←Nat.cast_sum,←nsum_fin]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt hp))

def labelBlock {n m:ℕ} (f:Classifier n) (s:Fin m→Point n) : List (Example n) :=
  List.ofFn (fun i=>(s i,f (s i)))

end CertifiedRobustness.Learning


-- === ReweightConstants.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

def paramL (d E Q:ℕ):ℕ := (d+1)*E*Q+1
def paramD (E Q:ℕ):ℕ := 64*E*Q
def paramT (E Q:ℕ):ℕ := (paramD E Q)^2+1
def paramG (E:ℕ):ℕ := 16*E+1
def paramK (E Q:ℕ):ℕ := paramG E*paramT E Q+1
def paramB (d E Q:ℕ):ℕ := 2^40*(paramL d E Q)^10

theorem param_bounds (d E Q:ℕ) (hE:2≤E) (hQ:1≤Q) :
    let L:=paramL d E Q
    1≤L ∧ E≤L ∧ d+1≤L ∧ paramD E Q≤64*L ∧
    paramK E Q≤2^17*L^3 := by
  let L:=paramL d E Q
  have hL:1≤L:=by dsimp [L,paramL]; omega
  have hEQ:E*Q≤L:=by
    have h:=Nat.mul_le_mul_right (E*Q) (show 1≤d+1 by omega)
    dsimp [L,paramL]
    nlinarith
  have he:E≤L:=by
    exact (Nat.le_mul_of_pos_right E (by omega : 0<Q)).trans hEQ
  have hd:d+1≤L:=by
    have H:1≤E*Q:=by have H0:0<E*Q:=Nat.mul_pos (by omega) (by omega); omega
    have h:=Nat.mul_le_mul_left (d+1) H
    dsimp [L,paramL]
    nlinarith
  have hD:paramD E Q≤64*L:=by
    unfold paramD
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 64 hEQ
  have hT:paramT E Q≤4097*L^2:=by
    have h1: (paramD E Q)^2≤(64*L)^2:=Nat.pow_le_pow_left hD 2
    have h2:1≤L^2:=by
      have H0:0<L^2:=by positivity
      omega
    unfold paramT
    nlinarith
  have hG:paramG E≤17*L:=by
    unfold paramG
    omega
  have hK:paramK E Q≤2^17*L^3:=by
    have h:=Nat.mul_le_mul hG hT
    have hL3:1≤L^3:=by
      have H0:0<L^3:=by positivity
      omega
    unfold paramK
    norm_num
    nlinarith
  exact ⟨hL,he,hd,hD,hK⟩

theorem param_sample_bound (d E Q:ℕ) (hE:2≤E) (hQ:1≤Q) :
    paramK E Q*paramB d E Q≤2^57*((d+1)*E*Q+1)^13 := by
  have H:= (param_bounds d E Q hE hQ).2.2.2.2
  unfold paramB
  calc
    _ ≤ (2^17*(paramL d E Q)^3)*(2^40*(paramL d E Q)^10) :=
      Nat.mul_le_mul_right _ H
    _ = _ := by unfold paramL; ring

theorem exp_param_bound (d E Q:ℕ) (hE:2≤E) (hQ:1≤Q) :
    let D:ℝ:=paramD E Q
    let B:ℝ:=paramB d E Q
    let K:ℝ:=paramK E Q
    let R:ℝ:=((1+(d+1)*(paramB d E Q+paramB d E Q+1)^d:ℕ):ℝ)
    8≤B*(1/D)^2 ∧ K*(4*R*Real.exp (-B*(1/D)^2/8))≤1/4 := by
  let L:ℝ:=paramL d E Q
  let D:ℝ:=paramD E Q
  let B:ℝ:=paramB d E Q
  let K:ℝ:=paramK E Q
  let R:ℝ:=((1+(d+1)*(paramB d E Q+paramB d E Q+1)^d:ℕ):ℝ)
  obtain ⟨hLnat,hEnat,hdnat,hDnat,hKnat⟩:=param_bounds d E Q hE hQ
  have hL:1≤L:=by dsimp [L]; exact_mod_cast hLnat
  have hd:(d:ℝ)+1≤L:=by dsimp [L]; exact_mod_cast hdnat
  have hD:D≤64*L:=by dsimp [D,L]; exact_mod_cast hDnat
  have hK:K≤(2:ℝ)^17*L^3:=by dsimp [K,L]; exact_mod_cast hKnat
  have hDpos:0<D:=by dsimp [D,paramD]; positivity
  have hBdef:B=(2:ℝ)^40*L^10:=by dsimp [B,paramB,L]; push_cast; norm_num
  have hB:1≤B:=by
    rw [hBdef]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)
  have hRdef:R=1+((d:ℝ)+1)*(B+B+1)^d:=by
    dsimp [R,B]; push_cast; rfl
  have hR:R≤2*L*(3*B)^d:=by
    rw [hRdef]
    have h1:1≤((d:ℝ)+1)*(B+B+1)^d:=by
      have Hd:0≤(d:ℝ):=by positivity
      exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
    have h2:(B+B+1)^d≤(3*B)^d:=pow_le_pow_left₀ (by positivity) (by linarith) d
    calc
      _ ≤ 2*(((d:ℝ)+1)*(B+B+1)^d) := by linarith
      _ ≤ 2*(L*(3*B)^d) := by gcongr
      _ = _ := by ring
  have he2:(2:ℝ)≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
  have he3:(3:ℝ)≤Real.exp 2:=by linarith [Real.add_one_le_exp (2:ℝ)]
  have heL:L≤Real.exp L:=by linarith [Real.add_one_le_exp L]
  have hBexp:3*B≤Real.exp (42+10*L):=by
    rw [hBdef]
    calc
      _ ≤ Real.exp 2*((Real.exp 1)^40*(Real.exp L)^10) := by gcongr
      _ = _ := by
        rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
        congr 1
        norm_num
        <;> ring
  have hcoeff:16*K*R≤Real.exp (100*L^2):=by
    have hsmall:16*K*R≤(2:ℝ)^22*L^4*(3*B)^d:=by
      calc
        _ ≤ 16*((2:ℝ)^17*L^3)*(2*L*(3*B)^d) := by gcongr
        _ = _ := by ring
    refine hsmall.trans ?_
    calc
      _ ≤ (Real.exp 1)^22*(Real.exp L)^4*(Real.exp (42+10*L))^d := by gcongr
      _ = Real.exp (22+4*L+(d:ℝ)*(42+10*L)) := by
        rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
        congr 1
        norm_num
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have H:=mul_le_mul_of_nonneg_right (show (d:ℝ)≤L by linarith) (show 0≤42+10*L by linarith)
        nlinarith [sq_nonneg (L-1)]
  let X:=B*(1/D)^2/8
  have hX:100*L^2≤X:=by
    have h1:D^2≤(64*L)^2:=pow_le_pow_left₀ (le_of_lt hDpos) hD 2
    have h2:L^4≤L^10:=pow_le_pow_right₀ hL (by decide)
    have he:X=B/(8*D^2):=by dsimp [X]; ring
    rw [he]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<8*D^2)).mpr
    calc
      _ ≤ 100*L^2*(8*(64*L)^2) := by gcongr
      _ = 3276800*L^4 := by ring
      _ ≤ 3276800*L^10 := by gcongr
      _ ≤ B := by rw [hBdef]; gcongr; norm_num
  have hx:8≤B*(1/D)^2:=by dsimp [X] at hX; nlinarith
  have Hexp:=hcoeff.trans (Real.exp_le_exp.mpr hX)
  have Hmul:=mul_le_mul_of_nonneg_right Hexp (Real.exp_nonneg (-X))
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at Hmul
  change 8≤B*(1/D)^2 ∧ K*(4*R*Real.exp (-B*(1/D)^2/8))≤1/4
  refine ⟨hx,?_⟩
  have he:-B*(1/D)^2/8= -X:=by dsimp [X]; ring
  rw [he]
  nlinarith
end CertifiedRobustness.Learning


-- === ReweightFamily.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical
set_option maxHeartbeats 250000
noncomputable def normFun {n:ℕ} (D:ℕ) (v:Point n→ℚ) : Point n→ℝ :=
  fun z=>(v z:ℝ)/(D:ℝ)

noncomputable def weightedFamily {n:ℕ} (H:Class n) (g:Classifier n) (D:ℕ) (u:Point n→ℕ) :
    Finset (Point n→ℝ) :=
  {normFun D (fun z=>(u z:ℚ))} ∪
  (Finset.univ.filter H).image (fun h:Classifier n=>normFun D (fun z=>(u z:ℚ)*indicator h g z))

theorem normFun_box {n:ℕ} (D:ℕ) (hD:0<D) (v:Point n→ℚ)
    (hv:∀ z,0≤v z ∧ v z≤(D:ℚ)) : ∀ z,0≤normFun D v z∧normFun D v z≤1 := by
  intro z
  have h0:0<(D:ℝ):=by exact_mod_cast hD
  have hz0:0<=(v z:ℝ):=by exact_mod_cast (hv z).1
  have hzD:(v z:ℝ)≤(D:ℝ):=by exact_mod_cast (hv z).2
  unfold normFun
  exact ⟨div_nonneg hz0 (le_of_lt h0),(div_le_one h0).mpr hzD⟩

theorem weighted_family_box {n:ℕ} (H:Class n) (g:Classifier n) (D:ℕ) (hD:0<D)
    (u:Point n→ℕ) (hu:∀ z,u z≤D) :
    ∀ f∈weightedFamily H g D u,∀ z,0≤f z∧f z≤1 := by
  intro f hf
  unfold weightedFamily at hf
  rcases Finset.mem_union.mp hf with h|h
  · have he:=Finset.mem_singleton.mp h
    rw [he]
    exact normFun_box D hD (fun z=>(u z:ℚ)) (fun z=>⟨by positivity,by exact_mod_cast hu z⟩)
  · obtain ⟨h,hh,he⟩:=Finset.mem_image.mp h
    rw [←he]
    have Hbox(z:Point n):0≤(u z:ℚ)*indicator h g z ∧ (u z:ℚ)*indicator h g z≤(D:ℚ):=by
      have ha:(u z:ℚ)≤(D:ℚ):=by exact_mod_cast hu z
      have h0:0≤(u z:ℚ):=by positivity
      refine ⟨mul_nonneg h0 (ind_nonneg h g z),?_⟩
      calc
        _ ≤ (u z:ℚ)*1 := mul_le_mul_of_nonneg_left (ind_le_one h g z) h0
        _ = (u z:ℚ) := by ring
        _ ≤ (D:ℚ) := ha
    exact normFun_box D hD (fun z=>(u z:ℚ)*indicator h g z) Hbox

end CertifiedRobustness.Learning


-- === ReweightPatterns.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical
set_option maxHeartbeats 250000
noncomputable def traceDelta {n m:ℕ} (st:(Fin m→Point n)×(Fin m→Point n))
    (g:Classifier n) (D:ℕ) (u:Point n→ℕ) (A:Finset (Fin (m+m))) : Fin m→ℝ :=
  fun i=>
    normFun D (fun z=>(u z:ℚ)) (st.1 i)*(if (Fin.castAdd m i∈A ↔ g (st.1 i)=true) then 0 else 1)-
    normFun D (fun z=>(u z:ℚ)) (st.2 i)*(if (Fin.natAdd m i∈A ↔ g (st.2 i)=true) then 0 else 1)

theorem bool_true_iff_eq (a b:Bool) : ((a=true ↔ b=true) ↔ a=b) := by
  cases a <;> cases b <;> decide

theorem traceDelta_of_classifier {n m:ℕ} (st:(Fin m→Point n)×(Fin m→Point n))
    (g h:Classifier n) (D:ℕ) (u:Point n→ℕ) :
    traceDelta st g D u (Finset.univ.filter (fun k:Fin (m+m)=>h (Fin.addCases st.1 st.2 k)=true)) =
      deltaVec st (normFun D (fun z=>(u z:ℚ)*indicator h g z)) := by
  funext i
  unfold traceDelta deltaVec normFun indicator
  have hl:Fin.castAdd m i∈(Finset.univ.filter (fun k:Fin (m+m)=>h (Fin.addCases st.1 st.2 k)=true)) ↔ h (st.1 i)=true:=by simp
  have hr:Fin.natAdd m i∈(Finset.univ.filter (fun k:Fin (m+m)=>h (Fin.addCases st.1 st.2 k)=true)) ↔ h (st.2 i)=true:=by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.addCases_right]
  have H1: (Fin.castAdd m i∈Finset.univ.filter (fun k:Fin (m+m)=>h (Fin.addCases st.1 st.2 k)=true) ↔ g (st.1 i)=true) ↔ h (st.1 i)=g (st.1 i) := by rw [hl,bool_true_iff_eq]
  have H2: (Fin.natAdd m i∈Finset.univ.filter (fun k:Fin (m+m)=>h (Fin.addCases st.1 st.2 k)=true) ↔ g (st.2 i)=true) ↔ h (st.2 i)=g (st.2 i) := by rw [hr,bool_true_iff_eq]
  by_cases h1:h (st.1 i)=g (st.1 i) <;> by_cases h2:h (st.2 i)=g (st.2 i) <;> simp only [H1,H2,h1,h2,if_true,if_false,Rat.cast_zero,Rat.cast_one,Rat.cast_mul,mul_zero,mul_one,zero_div]

theorem weighted_patterns {n m d:ℕ} (H:Class n) (g:Classifier n) (D:ℕ) (u:Point n→ℕ)
    (hVC:VCAtMost H d) (st:(Fin m→Point n)×(Fin m→Point n)) :
    ((weightedFamily H g D u).image (deltaVec st)).card≤1+(d+1)*(m+m+1)^d := by
  let T:=traceFamily H (Fin.addCases st.1 st.2)
  let S:=({deltaVec st (normFun D (fun z=>(u z:ℚ)))}:Finset (Fin m→ℝ))
  have he : (((Finset.univ.filter H).image (fun h:Classifier n=>normFun D (fun z=>(u z:ℚ)*indicator h g z))).image (deltaVec st))=
      T.image (traceDelta st g D u) := by
    dsimp [T,traceFamily]
    rw [Finset.image_image,Finset.image_image]
    apply Finset.image_congr
    intro h hh
    exact (traceDelta_of_classifier st g h D u).symm
  have hs : (weightedFamily H g D u).image (deltaVec st)=S∪T.image (traceDelta st g D u) := by
    unfold weightedFamily
    rw [Finset.image_union,Finset.image_singleton,he]
  rw [hs]
  calc
    _ ≤ S.card+(T.image (traceDelta st g D u)).card := Finset.card_union_le _ _
    _ ≤ 1+T.card := by
      change 1+(T.image (traceDelta st g D u)).card≤1+T.card
      exact Nat.add_le_add_left Finset.card_image_le 1
    _ ≤ 1+(d+1)*(m+m+1)^d := by
      have Ht:=trace_growth (n:=n) (m:=m+m) (d:=d) H (Fin.addCases st.1 st.2) hVC
      have Ht':T.card≤(d+1)*(m+m+1)^d:=Ht
      exact Nat.add_le_add_left Ht' 1

end CertifiedRobustness.Learning


-- === ReweightAdaptive.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

theorem fprob_true {α:Type*} [Fintype α] (p:FinLaw α) : fprob p (fun _=>True)=1:=by
  unfold fprob
  simp [fexpect_const]

theorem fprob_false {α:Type*} [Fintype α] (p:FinLaw α) : fprob p (fun _=>False)=0:=by
  unfold fprob
  simp [fexpect_const]

theorem fprob_le_one {α:Type*} [Fintype α] (p:FinLaw α) (P:α→Prop) : fprob p P≤1:=by
  exact (fprob_mono p P (fun _=>True) (fun _ _=>trivial)).trans_eq (fprob_true p)

def wordConsEquiv (α:Type*) (T:ℕ) : (α×(Fin T→α))≃(Fin (T+1)→α) where
  toFun xt:=Fin.cons xt.1 xt.2
  invFun s:=(s 0,Fin.tail s)
  left_inv := by intro ⟨x,s⟩; simp
  right_inv := by
    intro s
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

theorem fprob_pi_cons {α:Type*} [Fintype α] (p:FinLaw α) (T:ℕ)
    (P:(Fin (T+1)→α)→Prop) :
    fprob (piLaw p (T+1)) P=fexpect p (fun x=>fprob (piLaw p T) (fun s=>P (Fin.cons x s))) := by
  rw [←fprob_pair p (piLaw p T) (fun st=>P (Fin.cons st.1 st.2))]
  unfold fprob fexpect
  apply Fintype.sum_equiv (wordConsEquiv α T).symm
  intro s
  change (∏ i,p.weight (s i))*(if P s then (1:ℝ) else 0)=
    (p.weight (s 0)*(∏ i:Fin T,p.weight (s i.succ)))*(if P (Fin.cons (s 0) (Fin.tail s)) then 1 else 0)
  rw [Fin.prod_univ_succ]
  simp

theorem fprob_coord {α:Type*} [Fintype α] (p:FinLaw α) (T:ℕ) (i:Fin T) (P:α→Prop) :
    fprob (piLaw p T) (fun s=>P (s i))=fprob p P := by
  unfold fprob
  exact fexpect_coord p T i (fun x=>if P x then 1 else 0)

theorem safeLevel_failure {n B:ℕ} (H:Class n) (p:Point n→ℕ) (hp:0<mass p)
    (f g:Classifier n) (x:Point n) (E D j:ℕ)
    (beta:ℝ) (hbeta:0≤beta)
    (hblock:∀ u:Point n→ℕ,(∀ z,u z≤D)→
      fprob (piLaw (natLaw p hp) B) (fun s=>¬GoodBlock H p g (labelBlock f s) u)≤beta)
    (T:ℕ) (u:Point n→ℕ) (hu:∀ z,u z≤D) :
    fprob (piLaw (piLaw (natLaw p hp) B) T)
      (fun s=>¬safeLevel H p g x E D j (List.ofFn (fun i=>labelBlock f (s i))) u)≤(T:ℝ)*beta := by
  let law:=piLaw (natLaw p hp) B
  induction T generalizing u with
  | zero =>
    have H:(fun s:Fin 0→(Fin B→Point n)=>¬safeLevel H p g x E D j (List.ofFn (fun i=>labelBlock f (s i))) u)=(fun _=>False):=by
      funext s
      simp [safeLevel]
    rw [H,fprob_false]
    norm_num
  | succ T ih =>
    rw [fprob_pi_cons]
    have Hcond (s:Fin B→Point n):
      fprob (piLaw law T) (fun rest=>¬safeLevel H p g x E D j
        (List.ofFn (fun i=>labelBlock f (@Fin.cons T (fun _=>Fin B→Point n) s rest i))) u)≤
        (if ¬GoodBlock H p g (labelBlock f s) u then (1:ℝ) else 0)+(T:ℝ)*beta := by
      by_cases hGood:GoodBlock H p g (labelBlock f s) u
      · simp [hGood]
        cases hv:violation H g x E j (labelBlock f s) u with
        | none =>
          have Hed:(fun rest:Fin T→(Fin B→Point n)=>¬safeLevel H p g x E D j
              (labelBlock f s::List.ofFn (fun i=>labelBlock f (rest i))) u)=(fun _=>False):=by
            funext r
            simp [List.ofFn_succ,safeLevel,hv,hGood]
          rw [Hed,fprob_false]
          positivity
        | some v =>
          have Hed:(fun rest:Fin T→(Fin B→Point n)=>¬safeLevel H p g x E D j
              (labelBlock f s::List.ofFn (fun i=>labelBlock f (rest i))) u)=
              (fun rest=>¬safeLevel H p g x E D j (List.ofFn (fun i=>labelBlock f (rest i))) (advance D g v u)):=by
            funext r
            simp [List.ofFn_succ,safeLevel,hv,hGood]
          rw [Hed]
          exact ih (advance D g v u) (advance_box D g v u hu)
      · simp [hGood]
        have P:=fprob_le_one (piLaw law T) (fun rest=>¬safeLevel H p g x E D j
          (labelBlock f s::List.ofFn (fun i=>labelBlock f (rest i))) u)
        have Q:0≤(T:ℝ)*beta:=by positivity
        linarith
    have Hb:=fexpect_mono law _ _ Hcond
    rw [fexpect_add,fexpect_const] at Hb
    have H0:=hblock u hu
    change (fexpect law fun s=>fprob (piLaw law T) (fun rest=>¬safeLevel H p g x E D j
      (List.ofFn (fun i=>labelBlock f (@Fin.cons T (fun _=>Fin B→Point n) s rest i))) u))≤_
    have heq : fexpect law (fun s=>if ¬GoodBlock H p g (labelBlock f s) u then (1:ℝ) else 0)=
        fprob law (fun s=>¬GoodBlock H p g (labelBlock f s) u) := by
      unfold fprob
      congr 1
      funext s
      by_cases h:GoodBlock H p g (labelBlock f s) u <;> simp [h]
    rw [heq] at Hb
    push_cast
    linarith [Hb,H0]

def blockTable {n B T:ℕ} (f:Classifier n) (s:Fin T→Fin B→Point n) :
    List (List (Example n)):=List.ofFn (fun i=>labelBlock f (s i))

def levelTable {n B T G:ℕ} (f:Classifier n) (s:Fin G→Fin T→Fin B→Point n) :
    ℕ→List (List (Example n)) :=
  fun j=>if hj:j<G then blockTable f (s ⟨j,hj⟩) else []

theorem levelTable_length {n B T G:ℕ} (f:Classifier n) (s:Fin G→Fin T→Fin B→Point n)
    (j:ℕ) (hj:j<G) : (levelTable f s j).length=T := by
  simp [levelTable,hj,blockTable]

theorem all_levels_failure {n B T:ℕ} (H:Class n) (p:Point n→ℕ) (hp:0<mass p)
    (f g:Classifier n) (x:Point n) (E D:ℕ)
    (beta:ℝ) (hbeta:0≤beta)
    (hblock:∀ u:Point n→ℕ,(∀ z,u z≤D)→
      fprob (piLaw (natLaw p hp) B) (fun s=>¬GoodBlock H p g (labelBlock f s) u)≤beta) :
    fprob (piLaw (piLaw (piLaw (natLaw p hp) B) T) (16*E+1))
      (fun s=>¬∀ j≤16*E,safeLevel H p g x E D j (levelTable f s j) (fun _=>0))≤
      ((16*E+1:ℕ):ℝ)*(T:ℝ)*beta := by
  let law:=piLaw (piLaw (natLaw p hp) B) T
  let G:=16*E+1
  have Hsub: fprob (piLaw law G)
      (fun s=>¬∀ j≤16*E,safeLevel H p g x E D j (levelTable f s j) (fun _=>0))≤
      fprob (piLaw law G) (fun s=>∃ j∈(Finset.univ:Finset (Fin G)),
        ¬safeLevel H p g x E D j.val (blockTable f (s j)) (fun _=>0)) := by
    apply fprob_mono
    intro s hs
    push_neg at hs
    obtain ⟨j,hj,hbad⟩:=hs
    have hj':j<G:=by dsimp [G]; omega
    refine ⟨⟨j,hj'⟩,Finset.mem_univ _,?_⟩
    simpa [levelTable,hj'] using hbad
  have Hunion:=fprob_union (piLaw law G) (Finset.univ:Finset (Fin G))
      (fun j s=>¬safeLevel H p g x E D j.val (blockTable f (s j)) (fun _=>0))
  have Hsum: (∑ j:Fin G,fprob (piLaw law G) (fun s=>¬safeLevel H p g x E D j.val
        (blockTable f (s j)) (fun _=>0)))≤∑ _j:Fin G,(T:ℝ)*beta := by
    apply Finset.sum_le_sum
    intro j _
    rw [fprob_coord law G j (fun S=>¬safeLevel H p g x E D j.val (blockTable f S) (fun _=>0))]
    exact safeLevel_failure H p hp f g x E D j.val beta hbeta hblock T (fun _=>0) (fun _=>Nat.zero_le _)
  exact Hsub.trans (Hunion.trans (Hsum.trans_eq (by simp [G,mul_assoc])))

end CertifiedRobustness.Learning


-- === ReweightBlocks.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical
set_option maxHeartbeats 250000
theorem empirical_norm {n m:ℕ} (f:Classifier n) (s:Fin m→Point n) (D:ℕ) (v:Point n→ℚ) :
    avg (normFun D v) s = (empirical (labelBlock f s) v:ℝ)/(D:ℝ) := by
  unfold avg normFun empirical labelBlock
  rw [List.map_ofFn,List.sum_ofFn,List.length_ofFn]
  push_cast
  rw [←Finset.sum_div]
  simp only [Function.comp_apply,Prod.fst]
  ring

theorem expected_norm {n:ℕ} (p:Point n→ℕ) (hp:0<mass p) (D:ℕ) (v:Point n→ℚ) :
    fexpect (natLaw p hp) (normFun D v)=(qdot p v:ℝ)/((mass p:ℝ)*(D:ℝ)) := by
  unfold fexpect natLaw normFun qdot
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem inaccurate_norm {n m:ℕ} (p:Point n→ℕ) (hp:0<mass p)
    (f:Classifier n) (s:Fin m→Point n) (D:ℕ) (hD:0<D) (v:Point n→ℚ)
    (h:¬Accurate p (labelBlock f s) v) :
    (1:ℝ)/(D:ℝ) < |avg (normFun D v) s-fexpect (natLaw p hp) (normFun D v)| := by
  have hM:0<(mass p:ℝ):=by exact_mod_cast hp
  have hDR:0<(D:ℝ):=by exact_mod_cast hD
  have H:(mass p:ℝ) < |((mass p:ℝ)*(empirical (labelBlock f s) v:ℝ)-(qdot p v:ℝ))|:=by
    unfold Accurate at h
    exact_mod_cast lt_of_not_ge h
  rw [empirical_norm,expected_norm]
  have he:(empirical (labelBlock f s) v:ℝ)/(D:ℝ)-(qdot p v:ℝ)/((mass p:ℝ)*(D:ℝ))=
      ((mass p:ℝ)*(empirical (labelBlock f s) v:ℝ)-(qdot p v:ℝ))/((mass p:ℝ)*(D:ℝ)):=by
    field_simp
    <;> ring
  rw [he,abs_div,abs_of_pos (mul_pos hM hDR)]
  apply (lt_div_iff₀ (mul_pos hM hDR)).mpr
  convert H using 1
  field_simp
  <;> ring

theorem unsafe_block_bound {n d m:ℕ} (H:Class n) (hVC:VCAtMost H d)
    (p:Point n→ℕ) (hp:0<mass p) (f g:Classifier n)
    (D:ℕ) (hD:0<D) (u:Point n→ℕ) (hu:∀ z,u z≤D) (hm:0<m)
    (hsize:8≤(m:ℝ)*((1:ℝ)/(D:ℝ))^2) :
    fprob (piLaw (natLaw p hp) m) (fun s=>¬GoodBlock H p g (labelBlock f s) u)≤
      4*((1+(d+1)*(m+m+1)^d:ℕ):ℝ)*Real.exp (-(m:ℝ)*((1:ℝ)/(D:ℝ))^2/8) := by
  let F:=weightedFamily H g D u
  have Huniform:=uniform_deviation (natLaw p hp) m hm F (weighted_family_box H g D hD u hu)
    (1/(D:ℝ)) (by positivity) hsize (1+(d+1)*(m+m+1)^d)
    (fun st=>weighted_patterns H g D u hVC st)
  apply le_trans (fprob_mono (piLaw (natLaw p hp) m) _ _ ?_) Huniform
  intro s hs
  unfold GoodBlock at hs
  by_cases h:Accurate p (labelBlock f s) (fun z=>(u z:ℚ))
  · have he:∃ k,H k∧¬Accurate p (labelBlock f s) (fun z=>(u z:ℚ)*indicator k g z):=by
      by_contra hn
      push_neg at hn
      exact hs ⟨h,hn⟩
    obtain ⟨k,hk,hbad⟩:=he
    refine ⟨normFun D (fun z=>(u z:ℚ)*indicator k g z),?_,inaccurate_norm p hp f s D hD _ hbad⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩)
  · refine ⟨normFun D (fun z=>(u z:ℚ)),?_,inaccurate_norm p hp f s D hD _ h⟩
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

end CertifiedRobustness.Learning


-- === ReweightLayout.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

def flattenBlocks (α:Type*) (K B:ℕ) : (Fin K→Fin B→α)≃(Fin (K*B)→α) where
  toFun s i:=s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun s k b:=s (finProdFinEquiv (k,b))
  left_inv s:=by funext k b; simp
  right_inv s:=by
    funext i
    change s ((finProdFinEquiv : Fin K×Fin B≃Fin (K*B)) (finProdFinEquiv.symm i))=s i
    rw [Equiv.apply_symm_apply]

theorem flat_weight {α:Type*} [Fintype α] (p:FinLaw α) (K B:ℕ) (s:Fin K→Fin B→α) :
    (piLaw p (K*B)).weight (flattenBlocks α K B s)=
    (piLaw (piLaw p B) K).weight s := by
  change (∏ i:Fin (K*B),p.weight (s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))=
    ∏ k:Fin K,∏ b:Fin B,p.weight (s k b)
  calc
    _ = ∏ ab:Fin K×Fin B,p.weight (s ab.1 ab.2) :=
      Fintype.prod_equiv (finProdFinEquiv.symm : Fin (K*B)≃Fin K×Fin B) _ _ (fun _=>rfl)
    _ = _ := Fintype.prod_prod_type _

theorem cons_weight {α:Type*} [Fintype α] (p:FinLaw α) (T:ℕ) (s:α×(Fin T→α)) :
    (piLaw p (T+1)).weight (wordConsEquiv α T s)=(pairLaw p (piLaw p T)).weight s := by
  change (∏ i,p.weight (@Fin.cons T (fun _=>α) s.1 s.2 i))=p.weight s.1*(∏ i,p.weight (s.2 i))
  rw [Fin.prod_univ_succ]
  simp

theorem fprob_equiv_between {α β:Type*} [Fintype α] [Fintype β] (p:FinLaw α) (q:FinLaw β)
    (e:α≃β) (he:∀ x,q.weight (e x)=p.weight x) (P:β→Prop) :
    fprob q P=fprob p (fun x=>P (e x)) := by
  unfold fprob fexpect
  symm
  apply Fintype.sum_equiv e
  intro x
  have H:=he x
  change p.weight x*(if P (e x) then (1:ℝ) else 0)=q.weight (e x)*(if P (e x) then 1 else 0)
  rw [H]

abbrev Layout (α:Type*) (B T G:ℕ) := (Fin B→α)×(Fin G→Fin T→Fin B→α)

def flattenLayout (α:Type*) (B T G:ℕ) :
    Layout α B T G ≃ (Fin ((G*T+1)*B)→α) :=
  (Equiv.prodCongr (Equiv.refl _) (flattenBlocks (Fin B→α) G T)).trans
    ((wordConsEquiv (Fin B→α) (G*T)).trans (flattenBlocks α (G*T+1) B))

noncomputable def layoutLaw {α:Type*} [Fintype α] (p:FinLaw α) (B T G:ℕ) :
    FinLaw (Layout α B T G) :=
  pairLaw (piLaw p B) (piLaw (piLaw (piLaw p B) T) G)

theorem layout_weight {α:Type*} [Fintype α] (p:FinLaw α) (B T G:ℕ) (s:Layout α B T G) :
    (piLaw p ((G*T+1)*B)).weight (flattenLayout α B T G s)=
      (layoutLaw p B T G).weight s := by
  let z: (Fin B→α)×(Fin (G*T)→Fin B→α) := (s.1,flattenBlocks (Fin B→α) G T s.2)
  change (piLaw p ((G*T+1)*B)).weight (flattenBlocks α (G*T+1) B (wordConsEquiv (Fin B→α) (G*T) z))=_
  rw [flat_weight,cons_weight]
  change (piLaw p B).weight s.1*(piLaw (piLaw p B) (G*T)).weight (flattenBlocks (Fin B→α) G T s.2)=_
  rw [flat_weight]
  rfl

def mapLayout {α β:Type*} {B T G:ℕ} (f:α→β) (s:Layout α B T G) : Layout β B T G :=
  (fun i=>f (s.1 i),fun j t i=>f (s.2 j t i))

theorem flattenLayout_map {α β:Type*} (f:α→β) (B T G:ℕ) (s:Layout α B T G) :
    flattenLayout β B T G (mapLayout f s)=fun i=>f (flattenLayout α B T G s i) := by
  funext i
  unfold flattenLayout flattenBlocks mapLayout wordConsEquiv
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Equiv.coe_fn_mk]
  let k:Fin (G*T+1):=(finProdFinEquiv.symm i).1
  let b:Fin B:=(finProdFinEquiv.symm i).2
  change @Fin.cons (G*T) (fun _=>Fin B→β) (fun i=>f (s.1 i))
      (fun j i=>f (s.2 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 i)) k b=
    f (@Fin.cons (G*T) (fun _=>Fin B→α) s.1 (fun j=>s.2 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) k b)
  refine Fin.cases ?_ ?_ k <;> simp

noncomputable def layoutLearner {n B T G:ℕ} (H:Class n) (x:Point n) (E Q:ℕ)
    (s:Layout (Example n) B T G) : Reweighting n :=
  let g:=proxyChoice H (List.ofFn s.1)
  bestWeight H g x E Q (fun j=>if hj:j<G then List.ofFn (fun t=>List.ofFn (s.2 ⟨j,hj⟩ t)) else [])

theorem layoutLearner_labeled {n B T G:ℕ} (H:Class n) (x:Point n) (E Q:ℕ)
    (f:Classifier n) (s:Layout (Point n) B T G) :
    layoutLearner H x E Q (mapLayout (fun z=>(z,f z)) s)=
    bestWeight H (proxyChoice H (labelBlock f s.1)) x E Q (levelTable f s.2) := rfl

noncomputable def sampleLearner {n:ℕ} (H:Class n) (x:Point n) (E Q B T G:ℕ) :
    List (Example n)→Reweighting n :=
  fun S=>layoutLearner H x E Q ((flattenLayout (Example n) B T G).symm
    (fun i=>(S[i.val]?).getD (x,false)))

theorem learner_flattened {n:ℕ} (H:Class n) (x:Point n) (E Q B T G:ℕ)
    (f:Classifier n) (s:Layout (Point n) B T G) :
    sampleLearner H x E Q B T G (labelBlock f (flattenLayout (Point n) B T G s))=
    layoutLearner H x E Q (mapLayout (fun z=>(z,f z)) s) := by
  unfold sampleLearner labelBlock
  congr 1
  apply (flattenLayout (Example n) B T G).injective
  rw [Equiv.apply_symm_apply,flattenLayout_map]
  funext i
  simp [List.getElem?_ofFn,i.isLt]

theorem layout_bad_bound {n B T:ℕ} (H:Class n) (p:Point n→ℕ) (hp:0<mass p)
    (f:Classifier n) (x:Point n) (E Q:ℕ) (hE:2≤E) (hQ:1≤Q) (hf:H f)
    (hgap:CertificateGap H f x p 1 E)
    (hT:(64*E*Q)^2+1≤T) (beta:ℝ) (hbeta:0≤beta)
    (hblock:∀ g:Classifier n,∀ u:Point n→ℕ,(∀ z,u z≤64*E*Q)→
      fprob (piLaw (natLaw p hp) B) (fun s=>¬GoodBlock H p g (labelBlock f s) u)≤beta) :
    fprob (layoutLaw (natLaw p hp) B T (16*E+1))
      (fun s=>¬GoodReweighting H f x p Q (layoutLearner H x E Q (mapLayout (fun z=>(z,f z)) s)))≤
      ((16*E+1:ℕ):ℝ)*(T:ℝ)*beta+beta := by
  let G:=16*E+1
  let law:=piLaw (natLaw p hp) B
  let lLaw:=piLaw (piLaw law T) G
  let D:=64*E*Q
  let Bad : Layout (Point n) B T G→Prop := fun s=>¬GoodReweighting H f x p Q
       (layoutLearner H x E Q (mapLayout (fun z=>(z,f z)) s))
  change fprob (pairLaw law lLaw) Bad≤_
  rw [fprob_pair]
  let Good0 : (Fin B→Point n)→Prop := fun s=>GoodBlock H p f (labelBlock f s) (fun _=>D)
  have Hcond(s:Fin B→Point n) : fprob lLaw (fun S=>Bad (s,S))≤
      (if ¬Good0 s then (1:ℝ) else 0)+(G:ℝ)*(T:ℝ)*beta := by
    by_cases hs:Good0 s
    · have hG:GoodBlock H p f (labelBlock f s) (fun _=>64*E*Q):=hs
      have hS:∀ e∈labelBlock f s,f e.1=e.2:=by
        intro e he
        obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he
        rfl
      let g:=proxyChoice H (labelBlock f s)
      obtain ⟨hg,hp'⟩:=proxyChoice_accuracy H f x p E Q (labelBlock f s) hp hE hQ hf hS hgap hG
      have HA := all_levels_failure (T:=T) H p hp f g x E D beta hbeta (hblock g)
      rw [if_neg (by exact not_not.mpr hs),zero_add]
      apply (fprob_mono lLaw _ (fun S=>¬∀ j≤16*E,safeLevel H p g x E D j (levelTable f S j) (fun _=>0)) ?_).trans HA
      intro S hbad
      intro Hsafe
      apply hbad
      rw [layoutLearner_labeled]
      apply best_good H f g x p E Q (levelTable f S) hp hE hQ hgap hg hp' _ Hsafe
      intro j hj
      rw [levelTable_length f S j (by dsimp [G]; omega)]
      exact hT
    · rw [if_pos hs]
      have HH:=fprob_le_one lLaw (fun S=>Bad (s,S))
      have HN:0≤(G:ℝ)*(T:ℝ)*beta:=by positivity
      linarith
  have Hsum:=fexpect_mono law _ _ Hcond
  rw [fexpect_add,fexpect_const] at Hsum
  have H0:fprob law (fun s=>¬Good0 s)≤beta:=hblock f (fun _=>D) (fun _=>le_rfl)
  change fexpect law (fun s=>fprob lLaw (fun S=>Bad (s,S)))≤_
  have heq:fexpect law (fun s=>if ¬Good0 s then (1:ℝ) else 0)=fprob law (fun s=>¬Good0 s):=by
    unfold fprob
    congr 1
    funext s
    by_cases h:Good0 s <;> simp [h]
  rw [heq] at Hsum
  linarith [Hsum,H0]

theorem sample_bad_bound {n B T:ℕ} (H:Class n) (p:Point n→ℕ) (hp:0<mass p)
    (f:Classifier n) (x:Point n) (E Q:ℕ) (hE:2≤E) (hQ:1≤Q) (hf:H f)
    (hgap:CertificateGap H f x p 1 E)
    (hT:(64*E*Q)^2+1≤T) (beta:ℝ) (hbeta:0≤beta)
    (hblock:∀ g:Classifier n,∀ u:Point n→ℕ,(∀ z,u z≤64*E*Q)→
      fprob (piLaw (natLaw p hp) B) (fun s=>¬GoodBlock H p g (labelBlock f s) u)≤beta) :
    fprob (piLaw (natLaw p hp) (((16*E+1)*T+1)*B))
      (fun s=>¬GoodReweighting H f x p Q (sampleLearner H x E Q B T (16*E+1) (labelBlock f s)))≤
      ((16*E+1:ℕ):ℝ)*(T:ℝ)*beta+beta := by
  let G:=16*E+1
  rw [fprob_equiv_between (layoutLaw (natLaw p hp) B T G) _ (flattenLayout (Point n) B T G)
    (layout_weight (natLaw p hp) B T G)]
  have he : (fun s:Layout (Point n) B T G=>¬GoodReweighting H f x p Q
      (sampleLearner H x E Q B T G (labelBlock f (flattenLayout (Point n) B T G s))))=
      (fun s=>¬GoodReweighting H f x p Q (layoutLearner H x E Q (mapLayout (fun z=>(z,f z)) s))) := by
    funext s
    rw [learner_flattened H x E Q B T G f s]
  rw [he]
  exact layout_bad_bound H p hp f x E Q hE hQ hf hgap hT beta hbeta hblock

end CertifiedRobustness.Learning


-- === ReweightWords.lean ===
namespace CertifiedRobustness.Learning
open scoped BigOperators Classical

theorem wordWeight_aux {α:Type} (p:α→ℕ) (S:List α) (a:ℕ) :
    S.foldl (fun acc x=>acc*p x) a=a*(S.map p).prod:=by
  induction S generalizing a with
  | nil => simp
  | cons x S ih => simp [ih,Nat.mul_assoc]

theorem wordWeight_ofFn {n m:ℕ} (p:Point n→ℕ) (s:Fin m→Point n) :
    wordWeight p (List.ofFn s)=∏ i,p (s i) := by
  unfold wordWeight
  rw [wordWeight_aux,one_mul,List.map_ofFn,List.prod_ofFn]
  rfl

theorem nsum_flatMap {α β:Type} (xs:List α) (F:α→List β) (g:β→ℕ) :
    nsum (xs.flatMap F) g=nsum xs (fun x=>nsum (F x) g) := by
  rw [nsum_eq_sum,nsum_eq_sum]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons,List.sum_append,nsum_eq_sum,ih]

theorem sum_words {n m:ℕ} (F:List (Point n)→ℕ) :
    nsum (words (List.finRange n) m) F = ∑ s:(Fin m→Point n), F (List.ofFn s) := by
  induction m generalizing F with
  | zero =>
    rw [nsum_eq_sum]
    simp [words]
  | succ m ih =>
    rw [words,nsum_flatMap]
    have he (S:List (Point n)) : nsum ((List.finRange n).map (fun x=>x::S)) F=∑ x:Point n,F (x::S) := by
      rw [nsum_eq_sum,List.map_map,←nsum_eq_sum,nsum_fin]
      rfl
    simp_rw [he]
    rw [ih,Finset.sum_comm]
    calc
      _ = ∑ st:Point n×(Fin m→Point n),F (st.1::List.ofFn st.2) := (Fintype.sum_prod_type _).symm
      _ = _ := by
        apply Fintype.sum_equiv (wordConsEquiv (Point n) m)
        intro st
        simp [wordConsEquiv,List.ofFn_succ]

theorem raw_bad_probability {n m:ℕ} (H:Class n) (f:Classifier n) (x:Point n)
    (p:Point n→ℕ) (Q:ℕ) (hp:0<mass p) (A:List (Example n)→Reweighting n) :
    fprob (piLaw (natLaw p hp) m) (fun s=>¬GoodReweighting H f x p Q (A (labelBlock f s)))=
      (reweightBadMass H f x p Q m A:ℝ)/(mass p:ℝ)^m := by
  unfold reweightBadMass
  rw [sum_words]
  push_cast
  unfold fprob fexpect
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  have hlabel:(List.ofFn s).map (fun z=>(z,f z))=labelBlock f s:=by simp [labelBlock,List.map_ofFn,Function.comp_def]
  rw [hlabel,wordWeight_ofFn]
  push_cast
  have hw:(piLaw (natLaw p hp) m).weight s=(∏ i,(p (s i):ℝ))/(mass p:ℝ)^m:=by
    change (∏ i,(p (s i):ℝ)/(mass p:ℝ))=_
    rw [Finset.prod_div_distrib]
    simp
  rw [hw]
  by_cases h:GoodReweighting H f x p Q (A (labelBlock f s)) <;> simp [h]

theorem bad_mass_of_bound {n m:ℕ} (H:Class n) (f:Classifier n) (x:Point n)
    (p:Point n→ℕ) (Q:ℕ) (hp:0<mass p) (A:List (Example n)→Reweighting n)
    (h:fprob (piLaw (natLaw p hp) m) (fun s=>¬GoodReweighting H f x p Q (A (labelBlock f s)))≤(1/4:ℝ)) :
    4*reweightBadMass H f x p Q m A≤mass p^m := by
  rw [raw_bad_probability H f x p Q hp A] at h
  have hpR:0<(mass p:ℝ)^m:=by positivity
  have Hbad: (reweightBadMass H f x p Q m A:ℝ)≤(1/4:ℝ)*(mass p:ℝ)^m:=(div_le_iff₀ hpR).mp h
  have H':(4:ℝ)*(reweightBadMass H f x p Q m A:ℝ)≤(mass p:ℝ)^m := by linarith [Hbad]
  exact_mod_cast H'
end CertifiedRobustness.Learning


-- === ReweightFinal.lean ===
namespace CertifiedRobustness.Learning
open scoped Classical

theorem solution : LearnCertificateReweighting := by
  unfold LearnCertificateReweighting
  refine ⟨2^57,13,by norm_num,?_⟩
  intro n d E Q H x hVC hE hQ
  let D:=paramD E Q
  let B:=paramB d E Q
  let T:=paramT E Q
  let G:=paramG E
  let m:=(G*T+1)*B
  let A:=sampleLearner H x E Q B T G
  refine ⟨m,A,?_ ,?_⟩
  · change paramK E Q*paramB d E Q≤_
    exact param_sample_bound d E Q hE hQ
  · intro p f hp hf hgap
    let beta:ℝ:=4*((1+(d+1)*(B+B+1)^d:ℕ):ℝ)*Real.exp (-(B:ℝ)*((1:ℝ)/(D:ℝ))^2/8)
    have hparam:=exp_param_bound d E Q hE hQ
    have hsize:8≤(B:ℝ)*((1:ℝ)/(D:ℝ))^2:=hparam.1
    have htotal:(paramK E Q:ℝ)*beta≤1/4:=hparam.2
    have hbeta:0≤beta:=by dsimp [beta]; positivity
    have hD:0<D:=by dsimp [D,paramD]; positivity
    have hB:0<B:=by dsimp [B,paramB,paramL]; positivity
    have hblock:∀ g:Classifier n,∀ u:Point n→ℕ,(∀ z,u z≤64*E*Q)→
      fprob (piLaw (natLaw p hp) B) (fun s=>¬GoodBlock H p g (labelBlock f s) u)≤beta := by
      intro g u hu
      exact unsafe_block_bound H hVC p hp f g D hD u hu hB hsize
    have Hprob:=sample_bad_bound H p hp f x E Q hE hQ hf hgap (T:=T) (B:=B)
      (by dsimp [T,paramT,paramD]; omega) beta hbeta hblock
    have Htotal: ((G:ℝ)*(T:ℝ))*beta+beta≤1/4:=by
      have Hk:(paramK E Q:ℝ)=(G:ℝ)*(T:ℝ)+1:=by
        dsimp [paramK,G,T]
        push_cast
        ring
      rw [Hk] at htotal
      nlinarith
    apply bad_mass_of_bound H f x p Q hp A
    exact Hprob.trans Htotal
end CertifiedRobustness.Learning

theorem BR.solution : CertifiedRobustness.Learning.LearnCertificateReweighting :=
  CertifiedRobustness.Learning.solution
