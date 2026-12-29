import Boundless.Problems.Curated.VisiblyPushdownGroupSetsRecognisable
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
namespace CSDLANG0108
open Boundless.Problems.Curated.VisiblyPushdownGroupSetsRecognisable

variable {G : Type} [Group G]

/-- right quotient `g⁻¹ S` -/
def Kq (S : G → Prop) (g : G) : Set G := {t | S (g * t)}

/-- `ρ_g A = {t | g t ∈ A}` -/
def rho (g : G) (A : Set G) : Set G := {t | g * t ∈ A}

theorem Kq_mul (S : G → Prop) (g h : G) : Kq S (g * h) = rho h (Kq S g) := by
  ext t; simp [Kq, rho, mul_assoc]

theorem rho_mul (g h : G) (A : Set G) : rho (g * h) A = rho h (rho g A) := by
  ext t; simp [rho, mul_assoc]

theorem rho_one (A : Set G) : rho (1 : G) A = A := by
  ext t; simp [rho]

theorem rho_inv_rho (g : G) (A : Set G) : rho g⁻¹ (rho g A) = A := by
  ext t; simp [rho]

theorem recog_of_finite (S : G → Prop) (T : Type) [Finite T] (mulT : T → T → T) (ψ : G → T)
    (acc : T → Bool) (hmul : ∀ x y, ψ (x * y) = mulT (ψ x) (ψ y))
    (hacc : ∀ h, S h ↔ acc (ψ h) = true) : Recognisable S := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  cases n with
  | zero => exact (e (ψ 1)).elim0
  | succ m =>
    refine ⟨m, fun a b => e (mulT (e.symm a) (e.symm b)), e (ψ 1), fun g => e (ψ g),
      fun a => acc (e.symm a), rfl, ?_, ?_⟩
    · intro x y; simp [hmul]
    · intro h; simp [hacc]

theorem recog_of_range_finite (S : G → Prop) (hfin : (Set.range (Kq S)).Finite) :
    Recognisable S := by
  have : Finite (Set.range (Kq S)) := hfin.to_subtype
  let T := Set.range (Kq S) → Set.range (Kq S)
  have : Finite T := by
    classical
    have : Fintype (Set.range (Kq S)) := Fintype.ofFinite _
    unfold T; infer_instance
  let ψ : G → T := fun h A => ⟨rho h A.1, by
    obtain ⟨g, hg⟩ := A.2
    exact ⟨g * h, by rw [Kq_mul, hg]⟩⟩
  refine recog_of_finite S T (fun f f' => f' ∘ f) ψ
    (fun f => @decide ((1 : G) ∈ (f ⟨Kq S 1, 1, rfl⟩).1) (Classical.dec _)) ?_ ?_
  · intro x y; funext A; apply Subtype.ext; simp [ψ, rho_mul]
  · intro h
    rw [@decide_eq_true_iff _ (Classical.dec _)]
    show S h ↔ S (1 * (h * 1))
    rw [one_mul, mul_one]

theorem range_finite_of_gen (S : G → Prop) (P : Set G) (h1 : (1 : G) ∈ P)
    (hmul : ∀ a b, a ∈ P → b ∈ P → a * b ∈ P) (hgen : ∀ g, g ∈ Subgroup.closure P)
    (hfin : (Kq S '' P).Finite) : (Set.range (Kq S)).Finite := by
  have good : ∀ g, Set.MapsTo (rho g) (Kq S '' P) (Kq S '' P) := by
    intro g
    induction hgen g using Subgroup.closure_induction with
    | mem x hx =>
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨m * x, hmul _ _ hm hx, Kq_mul S m x⟩
    | one => intro A hA; rwa [funext rho_one]
    | mul x y _ _ hx hy =>
      intro A hA; rw [rho_mul]; exact hy (hx hA)
    | inv x _ hx =>
      have hinj : Set.InjOn (rho x) (Kq S '' P) := by
        intro A _ B _ hAB
        rw [← rho_inv_rho x A, hAB, rho_inv_rho]
      have hbij := (hfin.injOn_iff_bijOn_of_mapsTo hx).mp hinj
      intro A hA
      obtain ⟨B, hB, rfl⟩ := hbij.surjOn hA
      rwa [rho_inv_rho]
  refine hfin.subset ?_
  rintro _ ⟨g, rfl⟩
  have := good g ⟨1, h1, rfl⟩
  rwa [← Kq_mul, one_mul] at this


variable {k : Nat} {kind : Fin k × Bool → Kind} (M : VPA k kind)

theorem step_len (c c' : Fin (M.q + 1) × List (Fin (M.g + 1))) (x : Fin k × Bool)
    (h : c.2.length = c'.2.length) : (M.step c x).2.length = (M.step c' x).2.length := by
  rcases c with ⟨s, σ⟩
  rcases c' with ⟨s', σ'⟩
  rcases hk : kind x with _ | _ | _
  · simp [VPA.step, hk] at h ⊢; exact h
  · simp [VPA.step, hk] at h ⊢; exact h
  · rcases σ with _ | ⟨a, σ⟩ <;> rcases σ' with _ | ⟨b, σ'⟩ <;> simp [VPA.step, hk] at h ⊢
    exact h

theorem fold_len (v : List (Fin k × Bool)) : ∀ (c c' : Fin (M.q + 1) × List (Fin (M.g + 1))),
    c.2.length = c'.2.length →
    (v.foldl M.step c).2.length = (v.foldl M.step c').2.length := by
  induction v with
  | nil => intro c c' h; exact h
  | cons x v ih => intro c c' h; exact ih _ _ (step_len M c c' x h)

theorem fold_state_noresp (hr : ∀ x, kind x ≠ .response) (v : List (Fin k × Bool)) :
    ∀ (c c' : Fin (M.q + 1) × List (Fin (M.g + 1))), c.1 = c'.1 →
    (v.foldl M.step c).1 = (v.foldl M.step c').1 := by
  induction v with
  | nil => intro c c' h; exact h
  | cons x v ih =>
    intro c c' h
    apply ih
    rcases c with ⟨s, σ⟩
    rcases c' with ⟨s', σ'⟩
    simp only at h
    subst h
    rcases hk : kind x with _ | _ | _
    · simp [VPA.step, hk]
    · simp [VPA.step, hk]
    · exact absurd hk (hr x)



theorem foldl_eval (X : Fin k → G) (w : List (Fin k × Bool)) : ∀ a : G,
    w.foldl (fun acc x => acc * (if x.2 then (X x.1)⁻¹ else X x.1)) a
      = a * w.foldl (fun acc x => acc * (if x.2 then (X x.1)⁻¹ else X x.1)) 1 := by
  induction w with
  | nil => intro a; simp
  | cons x w ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih, ih (1 * _), one_mul, mul_assoc]

theorem evalWord_append (X : Fin k → G) (u v : List (Fin k × Bool)) :
    evalWord X (u ++ v) = evalWord X u * evalWord X v := by
  unfold evalWord
  rw [List.foldl_append, foldl_eval]

/-- Finiteness of the right quotients from a good set `W` of words. -/
theorem range_finite_of_words (X : Fin k → G) (S : G → Prop) (hgen : Generates X)
    (W : Set (List (Fin k × Bool))) (h0 : [] ∈ W) (happ : ∀ u v, u ∈ W → v ∈ W → u ++ v ∈ W)
    (hlet : ∀ a, evalWord X [a] ∈ Subgroup.closure (evalWord X '' W))
    (hst : ∀ u u', u ∈ W → u' ∈ W →
      (u.foldl M.step (M.start, [])).1 = (u'.foldl M.step (M.start, [])).1 →
      Kq S (evalWord X u) = Kq S (evalWord X u')) :
    (Set.range (Kq S)).Finite := by
  apply range_finite_of_gen S (evalWord X '' W) ⟨[], h0, rfl⟩
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, happ u v hu hv, evalWord_append X u v⟩
  · intro g
    obtain ⟨w, rfl⟩ := hgen g
    induction w with
    | nil => exact Subgroup.one_mem _
    | cons a w ih =>
      rw [show a :: w = [a] ++ w from rfl, evalWord_append]
      exact Subgroup.mul_mem _ (hlet a) ih
  · let E : Fin (M.q + 1) → Set G := fun p =>
      {t | ∃ u, u ∈ W ∧ (u.foldl M.step (M.start, [])).1 = p ∧ S (evalWord X u * t)}
    refine (Set.finite_range E).subset ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨(u.foldl M.step (M.start, [])).1, ?_⟩
    ext t
    constructor
    · rintro ⟨u', hu', hs, ht⟩
      rw [hst u u' hu hu' hs.symm]
      exact ht
    · intro ht
      exact ⟨u, hu, rfl, ht⟩

end CSDLANG0108

open Boundless.Problems.Curated.VisiblyPushdownGroupSetsRecognisable CSDLANG0108 in
theorem BR.solution : Boundless.Problems.Curated.VisiblyPushdownGroupSetsRecognisable.Goal := by
  intro G _ k X _ hgen kind M S hacc
  apply recog_of_range_finite
  -- the quotient of `π u` is determined by the configuration reached on `u`
  have hcfg : ∀ u u' : List (Fin k × Bool),
      (∀ v : List (Fin k × Bool), (M.accept (v.foldl M.step (u.foldl M.step (M.start, []))).1
        = true ↔ M.accept (v.foldl M.step (u'.foldl M.step (M.start, []))).1 = true)) →
      Kq S (evalWord X u) = Kq S (evalWord X u') := by
    intro u u' h
    ext t
    obtain ⟨v, rfl⟩ := hgen t
    show S (evalWord X u * evalWord X v) ↔ S (evalWord X u' * evalWord X v)
    rw [← evalWord_append, ← evalWord_append, ← hacc, ← hacc]
    unfold VPA.Accepts
    rw [List.foldl_append, List.foldl_append]
    exact h v
  by_cases hr : ∃ y, kind y = .response
  · obtain ⟨y, hy⟩ := hr
    have happ : ∀ u v : List (Fin k × Bool), (u.foldl M.step (M.start, [])).2 = [] →
        (v.foldl M.step (M.start, [])).2 = [] → ((u ++ v).foldl M.step (M.start, [])).2 = [] := by
      intro u v hu hv
      rw [List.foldl_append]
      have h := fold_len M v (u.foldl M.step (M.start, [])) (M.start, []) (by rw [hu])
      rw [hv, List.length_nil] at h
      exact List.eq_nil_of_length_eq_zero h
    refine range_finite_of_words M X S hgen {u | (u.foldl M.step (M.start, [])).2 = []} rfl
      happ ?_ ?_
    · intro a
      have hy1 : [y] ∈ {u : List (Fin k × Bool) | (u.foldl M.step (M.start, [])).2 = []} := by
        simp [VPA.step, hy]
      rcases ha : kind a with _ | _ | _
      · have h2 : [a, y] ∈ {u : List (Fin k × Bool) | (u.foldl M.step (M.start, [])).2 = []} := by
          simp [VPA.step, hy, ha]
        have he : evalWord X [a] = evalWord X [a, y] * (evalWord X [y])⁻¹ := by
          rw [show [a, y] = [a] ++ [y] from rfl, evalWord_append, mul_inv_cancel_right]
        rw [he]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, h2, rfl⟩)
          (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, hy1, rfl⟩))
      · exact Subgroup.subset_closure ⟨[a], by simp [VPA.step, ha], rfl⟩
      · exact Subgroup.subset_closure ⟨[a], by simp [VPA.step, ha], rfl⟩
    · intro u u' hu hu' hs
      apply hcfg
      intro v
      have : u.foldl M.step (M.start, []) = u'.foldl M.step (M.start, []) :=
        Prod.ext hs ((show _ = [] from hu).trans (show _ = [] from hu').symm)
      rw [this]
  · have hr' : ∀ x, kind x ≠ .response := fun x hx => hr ⟨x, hx⟩
    refine range_finite_of_words M X S hgen Set.univ trivial (fun _ _ _ _ => trivial)
      (fun a => Subgroup.subset_closure ⟨[a], trivial, rfl⟩) ?_
    intro u u' _ _ hs
    apply hcfg
    intro v
    rw [fold_state_noresp M hr' v _ _ hs]
