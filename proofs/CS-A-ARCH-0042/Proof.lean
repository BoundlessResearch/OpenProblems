import Boundless.Problems.Curated.CS_A_ARCH_0042
/- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0042
namespace Switch
variable {S A : Type}
theorem exactRank (E : S → A → S → Bool → Prop) (H : ℕ) (s : S) :
    Safe E H s ↔ Ranked E H s := by
  classical
  constructor
  · rintro ⟨W,start,step⟩
    let r := fun u => if h : ∃ k, W u k then Nat.find h else 0
    refine ⟨fun u => ∃ k, W u k, ⟨H,start⟩, r, ?_⟩
    intro u hu
    change ∃ k, W u k at hu
    have ok : W u (r u) := by simp only [r,dite_eq_left hu]; exact Nat.find_spec hu
    obtain ⟨pos,cap,a,live,h⟩ := step u _ ok
    refine ⟨pos,cap,a,live,?_⟩
    intro v b e
    have w := h v b e
    have hv : ∃ k, W v k := ⟨_,w⟩
    refine ⟨hv,?_⟩
    intro hb
    subst b
    rw [show r v = Nat.find hv by simp [r,hv]]
    have m := Nat.find_min' hv w
    change Nat.find hv ≤ r u - 1 at m
    omega
  · rintro ⟨R,start,r,step⟩
    refine ⟨fun u k => R u ∧ r u ≤ k ∧ k ≤ H, ⟨start,(step s start).2.1,le_rfl⟩,?_⟩
    rintro u k ⟨hu,lo,hi⟩
    obtain ⟨pos,_,a,live,h⟩ := step u hu
    refine ⟨by omega,hi,a,live,?_⟩
    intro v b e
    obtain ⟨hv,dec⟩ := h v b e
    refine ⟨hv,?_⟩
    cases b
    · have := dec rfl
      simp
      omega
    · exact ⟨(step v hv).2.1,le_rfl⟩
end Switch
namespace Receiver
variable {C I D Q : Type}
theorem exact (p : Plan C I D Q) (T B : ℕ) :
    Implement p T B ↔ Bound p T B := by
  classical
  constructor
  · rintro ⟨⟨tag,dec,h⟩,⟨occ,g⟩⟩
    refine ⟨⟨tag,?_⟩,?_⟩
    · rintro i j ⟨c,d,e,x,y,ne⟩ same
      have f := h c i d x
      rw [same,h c j e y] at f
      exact ne (Option.some.inj f.symm)
    · intro q a r w
      obtain ⟨eq,le⟩ := g q a r w
      omega
  · rintro ⟨⟨tag,h⟩,g⟩
    let possible := fun (c : C) (t : Fin T) (d : D) => ∃ i, tag i = t ∧ p.needs c i d
    let dec := fun c t => if w : ∃ d, possible c t d then some w.choose else none
    refine ⟨⟨tag,dec,?_⟩,⟨fun _ a r => a-r,?_⟩⟩
    · intro c i d x
      have w : ∃ d, possible c (tag i) d := ⟨d,i,rfl,x⟩
      simp only [dec,dite_eq_left w]
      obtain ⟨j,e,y⟩ := w.choose_spec
      congr 1
      by_contra ne
      exact h j i ⟨c,_,_,y,x,ne⟩ e
    · intro q a r w
      obtain ⟨lo,hi⟩ := g q a r w
      dsimp; omega
end Receiver
namespace Joint
variable {S A C I D Q : Type}
variable (m : Machine S A C I D Q)
theorem frontier (s : S) (T B H : ℕ) :
    Feasible m s T B H ↔ Certificate m s T B H := by
  constructor
  · rintro ⟨tag,dec,win⟩
    refine ⟨enabled m B tag dec, (Receiver.exact _ _ _).mp ?_,
      (Switch.exactRank _ _ _).mp win⟩
    refine ⟨⟨tag,dec,?_⟩,⟨fun _ x y => x-y,?_⟩⟩
    · rintro c i d ⟨u,a,h,e⟩
      exact h.1 c i d e
    · rintro q x y ⟨u,a,h,e⟩
      obtain ⟨z,eq,le⟩ := h.2 q x y e
      dsimp
      omega
  · rintro ⟨P,bound,R,start,r,step⟩
    obtain ⟨⟨tag,dec,ok⟩,⟨occ,cap⟩⟩ := (Receiver.exact _ _ _).mpr bound
    refine ⟨tag,dec,(Switch.exactRank _ _ _).mpr ⟨R,start,r,?_⟩⟩
    intro u hu
    obtain ⟨lo,hi,a,⟨v,b,p,e⟩,all⟩ := step u hu
    have en : enabled m B tag dec u a :=
      ⟨fun c i d w => ok c i d ⟨u,a,p,w⟩,
       fun q x y w => ⟨occ q x y,cap q x y ⟨u,a,p,w⟩⟩⟩
    exact ⟨lo,hi,a,⟨v,b,en,e⟩,fun t f h => all t f ⟨p,h.2⟩⟩
end Joint
namespace Joint

theorem threshold (n B : ℕ) :
    Feasible (burst n) () 1 B 1 ↔ n ≤ B := by
  constructor
  · rintro ⟨tag,dec,W,start,step⟩
    obtain ⟨_,_,a,⟨_,_,en,_⟩,_⟩ := step () 1 start
    obtain ⟨z,h,l⟩ := en.2 () n 0 (Or.inl ⟨le_rfl,rfl⟩)
    omega
  · intro h
    refine ⟨fun _ => 0,fun _ _ => some (),fun _ k => k = 1,rfl,?_⟩
    rintro u k rfl
    refine ⟨by decide,le_rfl,(),⟨(),true,⟨?_,?_⟩,rfl⟩,?_⟩
    · intro c i d _
      rfl
    · intro q x y w
      change (x ≤ n ∧ y = 0) ∨ (x = n ∧ y ≤ n) at w
      exact ⟨x-y,by omega,by omega⟩
    · intro v b e
      have hb : b = true := e.2
      subst b
      rfl
end Joint
namespace Slots

theorem capacity (n h t : ℕ) : Feasible n h t ↔ n ≤ h*t := by
  classical
  constructor
  · rintro ⟨s,a,d,ok⟩
    have inj : Function.Injective (fun i => (s i,a i)) := by
      intro i j e
      have f := congrArg (fun p : Fin h × Fin t => d p.1 p.2) e
      change d (s i) (a i) = d (s j) (a j) at f
      rw [ok,ok] at f
      exact Option.some.inj f
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ inj
  · intro bound
    have le : Fintype.card (Fin n) ≤ Fintype.card (Fin h × Fin t) := by
      simpa [Fintype.card_prod] using bound
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
    let d := fun s a => if w : ∃ i, f i = (s,a) then some w.choose else none
    refine ⟨fun i => (f i).1, fun i => (f i).2,d,?_⟩
    intro i
    have w : ∃ j, f j = ((f i).1,(f i).2) := ⟨i,rfl⟩
    simp only [d,dite_eq_left w]
    exact congrArg some (f.injective w.choose_spec)
end Slots
end Boundless.Curated.CS_A_ARCH_0042

open Boundless.Curated.CS_A_ARCH_0042 in
theorem BR.solution : Boundless.Curated.CS_A_ARCH_0042.OpenProblem := by
  exact ⟨fun _ _ _ _ _ _ => Joint.frontier, Joint.threshold, Slots.capacity⟩
