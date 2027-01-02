import Boundless.Problems.Curated.CS_A_SYS_0042
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0042
namespace Churn
variable {S A : Type}

-- The controller minimizes true score plus a bounded independent error.
-- A tie may be broken in favor of any minimizer.
theorem gap (cost : A → ℚ) (a : A) (d : ℚ) (hd : 0 ≤ d) :
    possible cost a d ↔ ∀ i, cost a - cost i ≤ 2*d := by
  classical
  constructor
  · rintro ⟨e,h,b⟩ i
    linarith [(h a).1,(h i).2,b i]
  · intro h
    refine ⟨fun i => if i=a then -d else d,?_,?_⟩
    · intro i
      dsimp only; split <;> constructor <;> linarith
    · intro i
      simp only [ite_true]
      split
      · subst i; exact le_rfl
      · linarith [h i]

theorem limit (d : ℚ) (hd : 0 ≤ d) (x y : S) (es : List (Edge S)) :
    path d x es y ↔ path (peak es) x es y ∧ peak es ≤ d := by
  have mono : ∀ (l : List (Edge S)) (u : S) (a b : ℚ), a ≤ b →
      path a u l y → path b u l y := by
    intro l
    induction l with
    | nil => simp [path]
    | cons e l ih =>
      intro u a b le
      simp only [path]
      exact fun h => ⟨h.1,h.2.1.trans le,ih _ _ _ le h.2.2⟩
  constructor
  · induction es generalizing x with
    | nil => simp [path,peak,hd]
    | cons e es ih =>
      simp only [path,peak]
      rintro ⟨eq,h,t⟩
      obtain ⟨a,b⟩ := ih _ t
      exact ⟨⟨eq,le_max_left _ _,mono _ _ _ _ (le_max_right _ _) a⟩,max_le h b⟩
  · exact fun h => mono _ _ _ _ h.2 h.1

theorem threshold (x : S) (p : Loop S) (d : ℚ) (hd : 0 ≤ d) :
    viable x p d ↔ viable x p (need p) ∧ need p ≤ d := by
  have nonneg : ∀ es : List (Edge S), 0 ≤ peak es := by
    intro es
    induction es with
    | nil => exact le_rfl
    | cons e es ih => exact ih.trans (le_max_right _ _)
  have pos : 0 ≤ need p := (nonneg p.entry).trans (le_max_left _ _)
  unfold viable
  rw [limit d hd x, limit d hd p.marked.dst, limit (need p) pos x,
    limit (need p) pos p.marked.dst]
  have a : peak p.entry ≤ need p := le_max_left _ _
  have b : p.marked.price ≤ need p := (le_max_left _ _).trans (le_max_right _ _)
  have c : peak p.back ≤ need p := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · rintro ⟨m,⟨u,h⟩,k,v,l⟩
    exact ⟨⟨m,⟨u,a⟩,b,v,c⟩,max_le h (max_le k l)⟩
  · rintro ⟨⟨m,⟨u,_⟩,_,v,_⟩,h⟩
    exact ⟨m,⟨u,a.trans h⟩,b.trans h,v,c.trans h⟩

theorem minimum (x : S) (ps : Finset (Loop S))
    (live : ∃ p ∈ ps, viable x p (need p)) :
    ∃ p ∈ ps, viable x p (need p) ∧ ∀ d : ℚ, 0 ≤ d →
      ((∃ q ∈ ps, viable x q d) ↔ need p ≤ d) := by
  classical
  let good := ps.filter fun p => viable x p (need p)
  obtain ⟨r,hr,vr⟩ := live
  have h : good.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,vr⟩⟩
  obtain ⟨p,hp,best⟩ := Finset.exists_min_image good need h
  obtain ⟨mem,v⟩ := Finset.mem_filter.mp hp
  refine ⟨p,mem,v,fun d hd => ⟨?_,fun le => ⟨p,mem,(threshold x p d hd).mpr ⟨v,le⟩⟩⟩⟩
  rintro ⟨q,hq,u⟩
  obtain ⟨w,l⟩ := (threshold x q d hd).mp u
  exact (best q (Finset.mem_filter.mpr ⟨hq,w⟩)).trans l

end Churn
namespace Region
open Finset
variable {S A : Type} [Fintype S] [Fintype A]

theorem realize (m : Model S A) (eps rate : ℚ) (fallback : S → A)
    (live : ∀ s, m.legal s (fallback s)) :
    (∃ x, feasible m eps rate x) ↔ ∃ μ π, stationary m eps rate μ π := by
  classical
  constructor
  · rintro ⟨x,pos,allowed,flow,time,count,tail⟩
    let μ := fun s => ∑ a, x s a
    let π := fun s a => if μ s = 0 then (if a=fallback s then (1:ℚ) else 0)
                         else x s a / μ s
    have nonneg : ∀ s, 0 ≤ μ s := fun s => sum_nonneg fun a _ => pos s a
    have factor : ∀ s a, μ s * π s a = x s a := by
      intro s a
      unfold π
      split
      · rename_i h
        have l : x s a ≤ μ s := single_le_sum (f:=x s) (fun b _ => pos s b) (mem_univ a)
        rw [h,zero_mul]
        exact le_antisymm (pos s a) (l.trans h.le)
      · rename_i h
        field_simp
    refine ⟨μ,π,nonneg,?_,?_,?_,?_⟩
    · intro s a
      unfold π
      split
      · split <;> simp
      · exact div_nonneg (pos s a) (nonneg s)
    · intro s
      by_cases h : μ s = 0
      · simp [π,h]
      · simp only [π,h,↓reduceIte,div_eq_mul_inv,← sum_mul]
        exact mul_inv_cancel₀ h
    · intro s a h
      have ne : a ≠ fallback s := fun e => h (e.symm ▸ live s)
      simp [π,ne,allowed s a h]
    · simp only [factor]
      exact ⟨flow,time,count,tail⟩
  · rintro ⟨μ,π,p,q,n,a,f,t,r,h⟩
    refine ⟨fun s b => μ s * π s b,fun s b => mul_nonneg (p s) (q s b),?_,?_,t,r,h⟩
    · intro s b l
      simp [a s b l]
    · intro s
      rw [← mul_sum,n,mul_one]
      exact f s
end Region
namespace Prefix
open Finset
variable {I J : Type}

-- Hidden uniform next prefix. Each tape can place at most k hits.
theorem hit [Fintype I] [Fintype J] (p : J → ℚ) (k : ℚ) (h : J → I → ℚ)
    (prob : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1)
    (capacity : ∀ j, ∑ i, h j i ≤ k) :
    ∑ i, (∑ j, p j*h j i) ≤ k := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j, p j*k := sum_le_sum fun j _ => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (capacity j) (prob j)
    _ = k := by rw [← sum_mul,mass,one_mul]

theorem worst [Fintype I] [Fintype J] [Nonempty I] (p : J → ℚ) (k : ℚ) (h : J → I → ℚ)
    (prob : ∀ j, 0 ≤ p j) (mass : ∑ j, p j = 1)
    (capacity : ∀ j, ∑ i, h j i ≤ k) :
    ∃ i, (Fintype.card I : ℚ)*(∑ j, p j*h j i) ≤ k := by
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty
    (fun i _ => bad i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at strict
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (hit p k h prob mass capacity)
    (by positivity))) strict

-- Cyclic consecutive windows, one per starting position.
theorem uniform [Fintype J] (h : J → I → ℚ) (k : ℚ)
    (regular : ∀ i, ∑ j, h j i = k) :
    ∀ i, (∑ j, (1/(Fintype.card J : ℚ))*h j i) = k / Fintype.card J := by
  intro i
  rw [← mul_sum,regular,div_mul_eq_mul_div,one_mul]
-- Shared unit-rate link. Prefix fetch must finish by f, handoff by g.
-- Sending fetch first attains both bounds whenever the joint test holds.
theorem link (fetch hand f g : ℚ) (_order : f ≤ g) :
    (∃ split : ℚ, fetch ≤ split ∧ split ≤ f ∧ hand ≤ g-split) ↔
      fetch ≤ f ∧ fetch+hand ≤ g := by
  constructor
  · rintro ⟨x,a,b,c⟩
    exact ⟨a.trans b,by linarith⟩
  · rintro ⟨a,b⟩
    exact ⟨fetch,le_rfl,a,by linarith⟩

theorem margin (fetch hand f g d : ℚ) (pos : 0 ≤ d) :
    (∀ x y : ℚ, -d ≤ x → x ≤ d → -d ≤ y → y ≤ d →
       fetch+x ≤ f ∧ fetch+x+(hand+y) ≤ g) ↔
      fetch+d ≤ f ∧ fetch+hand+2*d ≤ g := by
  constructor
  · intro h
    have b := h d d (by linarith) le_rfl (by linarith) le_rfl
    exact ⟨b.1,by linarith [b.2]⟩
  · rintro ⟨a,b⟩ x y _ hx _ hy
    constructor <;> linarith

end Prefix
theorem combined : OpenProblem :=
  ⟨@Churn.gap,
   @Churn.threshold,
   @Churn.minimum,
   @Region.realize,
   @Prefix.hit,
   @Prefix.worst,
   @Prefix.uniform,
   @Prefix.link,
   @Prefix.margin⟩
end Boundless.Curated.CS_A_SYS_0042

theorem BR.solution : Boundless.Curated.CS_A_SYS_0042.OpenProblem := Boundless.Curated.CS_A_SYS_0042.combined
