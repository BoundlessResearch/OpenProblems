import Boundless.Problems.Curated.CS_A_ARCH_0044
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0044
namespace StrictCycles
open Finset
variable {V : Type} [Fintype V]
variable (G : Incoming V)
theorem sound {a : V → ℤ} (h : feasible G a) : beats G := by
  have aux {u v k d} (w : Walk G u v k d) :
      a u + score (Fintype.card V) k d ≤ a v := by
    induction w with
    | nil => simp [score]
    | @push u v k d r _ e ih =>
      have q := h v u r e
      unfold score at *
      push_cast at *
      linarith
  intro v k d w z
  have t := aux w
  unfold score at t
  by_contra! m
  have f := mul_nonneg (Int.natCast_nonneg (Fintype.card V)) m
  omega

theorem rising (v : V) : Monotone (fun k => phase G k v) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [phase]
  exact le_sup' id (mem_insert_self _ _)

theorem edge {v u : V} {r : ℤ} (e : (u,r) ∈ G v) (k : ℕ) :
    phase G k u + score (Fintype.card V) 1 r ≤ phase G (k+1) v := by
  rw [phase]
  apply le_sup' id
  exact mem_insert_of_mem (mem_image.mpr ⟨(u,r),e,rfl⟩)

theorem witness {v : V} {k : ℕ} (h : phase G k v < phase G (k+1) v) :
    ∃ u r, (u,r) ∈ G v ∧ phase G (k+1) v = phase G k u + score (Fintype.card V) 1 r := by
  rw [phase] at h ⊢
  obtain ⟨t,m,e⟩ := exists_mem_eq_sup' (insert_nonempty (phase G k v)
    ((G v).image fun a => phase G k a.1 + score (Fintype.card V) 1 a.2)) id
  rcases mem_insert.mp m with q|q
  · exact (h.ne (e.trans q).symm).elim
  obtain ⟨⟨u,r⟩,p,rfl⟩ := mem_image.mp q
  exact ⟨u,r,p,e⟩

def shortTest := ∀ v k d, Walk G v v k d → 0 < k → k ≤ Fintype.card V → d < 0

theorem distinct (h : shortTest G) (k : ℕ) (small : k ≤ Fintype.card V)
    (v : V) (rise : ∀ j, k = j+1 → phase G j v < phase G k v) :
    ∃ S : Finset V, S.card = k+1 ∧ ∀ u ∈ S, ∃ j d, j ≤ k ∧ Walk G u v j d ∧
      phase G k v = phase G (k-j) u + score (Fintype.card V) j d := by
  classical
  induction k generalizing v with
  | zero =>
    refine ⟨{v},by simp,?_⟩
    intro u a
    obtain rfl := mem_singleton.mp a
    exact ⟨0,0,le_rfl,.nil _,by simp [score]⟩
  | succ k ih =>
    have t := rise k rfl
    obtain ⟨u,r,e,eq⟩ := witness G t
    have prev : ∀ j, k = j+1 → phase G j u < phase G k u := by
      intro j m
      subst k
      have f := edge G e j
      omega
    obtain ⟨S,c,a⟩ := ih (by omega) u prev
    have fresh : v ∉ S := by
      intro z
      obtain ⟨j,d,b,w,q⟩ := a v z
      have neg := h v (j+1) (d+r) (.push w e) (by omega) (by omega)
      have p : phase G (k-j) v ≤ phase G k v := rising G v (Nat.sub_le _ _)
      have m := mul_le_mul_of_nonneg_left (show d+r ≤ -1 by omega)
        (Int.natCast_nonneg (Fintype.card V))
      have bound : (j:ℤ)+1 ≤ Fintype.card V := by omega
      unfold score at eq q
      push_cast at eq q
      linarith
    refine ⟨insert v S,by rw [card_insert_of_notMem fresh,c],?_⟩
    intro x z
    rcases mem_insert.mp z with m|m
    · subst x
      exact ⟨0,0,by omega,.nil _,by simp [score]⟩
    obtain ⟨j,d,b,w,q⟩ := a x m
    refine ⟨j+1,d+r,by omega,.push w e,?_⟩
    rw [Nat.succ_sub_succ_eq_sub]
    unfold score at eq q ⊢
    push_cast at *
    linarith

theorem complete (n : ℕ) (hn : n+1 = Fintype.card V) :
    shortTest G → feasible G (phase G n) := by
  intro h v u r e
  apply (edge G e n).trans
  by_contra! t
  obtain ⟨S,c,_⟩ := distinct G h (n+1) hn.le v (by
    intro j q
    have : j = n := by omega
    subst j
    exact t)
  have := card_le_univ S
  omega


theorem exactTest (n : ℕ) (hn : n+1 = Fintype.card V) :
    beats G ↔ feasible G (phase G n) :=
  ⟨fun h => complete G n hn (fun v k d w p _ => h v k d w p),sound G⟩

theorem blocker (n : ℕ) (hn : n+1 = Fintype.card V)
    (fail : ¬ feasible G (phase G n)) :
    ∃ v k d, Walk G v v k d ∧ 0 < k ∧ k ≤ Fintype.card V ∧ 0 ≤ d := by
  have bad := mt (complete G n hn) fail
  unfold shortTest at bad
  push Not at bad
  exact bad

theorem stop (n : ℕ) :
    feasible G (phase G n) ↔ phase G (n+1) = phase G n := by
  constructor
  · intro h
    funext v
    apply le_antisymm _ (rising G v (Nat.le_succ n))
    by_contra! t
    obtain ⟨u,r,e,q⟩ := witness G t
    exact t.not_ge (q.le.trans (h v u r e))
  · intro eq v u r e
    have q := edge G e n
    rwa [eq] at q


theorem testAnswer : Test := by
  intro V _ G n h
  exact ⟨(exactTest G n h).trans (stop G n),fun a => blocker G n h (mt (stop G n).mp a)⟩
end StrictCycles

namespace Burst
open Finset
variable {V : Type}
variable (M : Model V)
theorem pathBound {x s v t y} (h : Path M x s v t y) :
    y ≤ M.rate * ((t:ℤ)-s) + M.phase v - M.phase x + (M.budget t - M.budget s) := by
  induction h with
  | start => simp
  | @next u t v d c y _ e ih =>
    have pd := M.positive u v d c e
    have b := M.burstBound v (t+d-1)
    rw [Nat.sub_add_cancel (by omega)] at b
    have a : M.budget t ≤ M.budget (t+d-1) := M.mono (by omega)
    have z := M.staticBound u v d c e
    push_cast
    linarith

-- One stream of simultaneous net reservations. Empty prefix included.
theorem safe (xs : List ℤ) (b : ℤ) :
    need xs ≤ b ↔ ∀ l r : List ℤ, xs = l ++ r → l.sum ≤ b := by
  induction xs generalizing b with
  | nil => simp [need]
  | cons x xs ih =>
    rw [need,max_le_iff,← le_sub_iff_add_le',ih]
    constructor
    · rintro ⟨a,c⟩ (_|⟨y,l⟩) r e
      · exact a
      obtain ⟨rfl,z⟩ := List.cons.inj e
      rw [List.sum_cons]
      linarith [c l r z]
    · intro h
      refine ⟨h [] _ rfl,?_⟩
      intro l r z
      have t := h (x::l) r (by simp [z])
      rw [List.sum_cons] at t
      linarith

theorem combine (xs ys : List ℤ) :
    need (xs ++ ys) = max (need xs) (xs.sum + need ys) := by
  induction xs with
  | nil =>
    have nn : 0 ≤ need ys := by cases ys <;> simp [need]
    simp [need,nn]
  | cons x xs ih =>
    rw [List.cons_append,need,ih,List.sum_cons,need]
    omega

variable {Ω E : Type} [Fintype Ω] [Fintype E]

omit [Fintype Ω] in
theorem capacity (events : E → List ℤ) (b : ℕ) :
    peak events ≤ b ↔ fits events b := by
  simp [peak,Finset.sup_le_iff,Int.toNat_le,safe,fits]

theorem quantile (events : Ω → E → List ℤ) (mass : Ω → ℕ)
    (target : ℕ) (h : target ≤ ∑ w, mass w) :
    ∃ b : ℕ, ∀ c, target ≤ covered events mass c ↔ b ≤ c := by
  have ok : ∃ c, target ≤ covered events mass c := by
    let f := fun w => peak (events w)
    refine ⟨univ.sup f,h.trans ?_⟩
    apply sum_le_sum
    intro w hw
    rw [ite_eq_left (show peak (events w) ≤ univ.sup f from Finset.le_sup (f:=f) hw)]
  refine ⟨Nat.find ok,fun c => ⟨fun t => Nat.find_min' ok t,?_⟩⟩
  intro e
  apply (Nat.find_spec ok).trans
  apply sum_le_sum
  intro w _
  split <;> split <;> omega


theorem robustAnswer : Robust :=
  ⟨fun _ M _ _ _ _ _ h => pathBound M h,combine,fun _ _ => capacity,fun _ _ _ _ => quantile⟩
end Burst
namespace PlacementGap
variable {V I C : Type} [Fintype V] [DecidableEq C]
variable (owner : V → I) (b : ℕ)
theorem realize (f : I → C) (h : packing owner b f) :
    ∃ e : V ≃ C × Fin b, localOnly owner b e := by
  let g := fun x => f (owner x)
  let a := fun c => Fintype.equivOfCardEq
    (show Fintype.card {x : V // g x = c} = Fintype.card (Fin b) by
      rw [Fintype.card_fin]; exact h c)
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaEquivProd C (Fin b)))
  refine ⟨e,?_⟩
  intro x y t
  exact congrArg f t

theorem recover (rep : I → V) (hr : ∀ i, owner (rep i) = i)
    (e : V ≃ C × Fin b) (h : localOnly owner b e) :
    ∃ f : I → C, packing owner b f := by
  let f := fun i => (e (rep i)).1
  have a (x : V) : f (owner x) = (e x).1 := h _ _ (hr _)
  refine ⟨f,fun c => ?_⟩
  let q : {x : V // f (owner x) = c} ≃ Fin b :=
    { toFun := fun x => (e x.val).2
      invFun := fun j => ⟨e.symm (c,j),by rw [a,e.apply_symm_apply]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change e.symm (c,(e x.val).2) = x.val
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext (x.property.symm.trans (a _)) rfl
      right_inv := by intro j; simp }
  exact (Fintype.card_congr q).trans (Fintype.card_fin b)

-- Symmetric unit-delay arcs and a unit load at every occupied processor.
def valid (H : ℕ) (e : V ≃ C × Fin b) (limit : ℕ) :=
  1 ≤ limit ∧ ∀ x y, x ≠ y → owner x = owner y →
    1 + (if (e x).1 = (e y).1 then 1 else H) ≤ limit

theorem gap (rep : I → V) (hr : ∀ i, owner (rep i) = i)
    (H : ℕ) (large : 2 ≤ H) :
    (∃ f : I → C, packing owner b f) ↔
    ∃ e : V ≃ C × Fin b, valid owner b H e 2 := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨e,a⟩ := realize owner b f h
    exact ⟨e,by decide,fun x y _ t => by simp [a x y t]⟩
  · rintro ⟨e,_,a⟩
    apply recover owner b rep hr e
    intro x y t
    by_contra ne
    have q := a x y (fun r => ne (by rw [r])) t
    rw [ite_eq_right ne] at q
    omega


theorem hardSide (rep : I → V) (hr : ∀ i, owner (rep i) = i)
    (no : ¬ ∃ f : I → C, packing owner b f)
    (H : ℕ) (e : V ≃ C × Fin b) (t : ℕ) (v : valid owner b H e t) : H+1 ≤ t := by
  have p : ¬ localOnly owner b e := fun h => no (recover owner b rep hr e h)
  unfold localOnly at p
  push Not at p
  obtain ⟨x,y,a,z⟩ := p
  have q := v.2 x y (fun r => z (by rw [r])) a
  rw [ite_eq_right z] at q
  omega

omit [Fintype V] in
theorem ceiling (H : ℕ) (hp : 1 ≤ H) (e : V ≃ C × Fin b) :
    valid owner b H e (H+1) := by
  refine ⟨by omega,?_⟩
  intro x y _ _
  split <;> omega

omit [Fintype V] in
theorem floorTwo (x y : V) (ne : x ≠ y) (same : owner x = owner y)
    (H : ℕ) (hp : 1 ≤ H) (e : V ≃ C × Fin b) (t : ℕ)
    (v : valid owner b H e t) : 2 ≤ t := by
  have q := v.2 x y ne same
  split at q <;> omega


open Finset StrictCycles
variable [DecidableEq V] [DecidableEq I]

theorem connection (H : ℕ) (e : V ≃ C × Fin b) (t : ℕ) (ht : 1 ≤ t) :
    beats (graph owner b H e (t+1)) ↔ valid owner b H e t := by
  let A := graph owner b H e (t+1)
  have arc (x y : V) (h : owner x = owner y) :
      (x,(duration b H e x y : ℤ) - ((t+1:ℕ):ℤ)) ∈ A y :=
    mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  constructor
  · intro h
    refine ⟨ht,?_⟩
    intro x y ne a
    have w := Walk.push (Walk.push (Walk.nil (G:=A) x) (arc x y a)) (arc y x a.symm)
    have z := h x _ _ w (by decide)
    simp only [duration,ite_eq_right ne,ite_eq_right ne.symm,eq_comm (a:=(e y).1) (b:=(e x).1)] at z
    omega
  · intro h
    apply sound A (a:=fun _ => 0)
    intro v u r m
    obtain ⟨x,hx,p⟩ := mem_image.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
    have z : duration b H e x v ≤ t := by
      unfold duration
      split
      · exact ht
      · exact h.2 x v (by assumption) (mem_filter.mp hx).2
    have one : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    unfold score
    have bnd := mul_le_mul_of_nonneg_left
      (show (duration b H e x v : ℤ) - ((t+1:ℕ):ℤ) ≤ -1 by omega)
      (Int.natCast_nonneg (Fintype.card V))
    dsimp only
    omega

theorem hardnessAnswer : Hardness := by
  intro V I C _ _ _ _ _ _ owner b H large sur edge _
  obtain ⟨x,y,ne,same⟩ := edge
  choose rep hr using sur
  refine ⟨?_,?_,?_⟩
  · intro e
    refine ⟨(connection owner b H e (H+1) (by omega)).mpr (ceiling owner b H (by omega) e),?_⟩
    intro a
    have bad := floorTwo owner b x y ne same H (by omega) e 1
      ((connection owner b H e 1 le_rfl).mp a)
    omega
  · rw [gap owner b rep hr H large]
    exact exists_congr fun e => (connection owner b H e 2 (by decide)).symm
  · intro e h
    by_contra no
    have bad := hardSide owner b rep hr no H e H ((connection owner b H e H (by omega)).mp h)
    omega
end PlacementGap
end Boundless.Curated.CS_A_ARCH_0044

open Boundless.Curated.CS_A_ARCH_0044 in
theorem BR.solution : Boundless.Curated.CS_A_ARCH_0044.OpenProblem := by
  exact ⟨PlacementGap.hardnessAnswer,StrictCycles.testAnswer,Burst.robustAnswer⟩
