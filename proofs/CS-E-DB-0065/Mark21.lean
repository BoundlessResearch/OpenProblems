import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Turn27
import ComparatorSolution.Pass
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer
namespace Mark21
variable {C : Finset Word} {i j k y : Col}

structure Link (C : Finset Word) (i j : Col) : Prop where
  ne : i ≠ j
  two : overlap C i j = 2

theorem flip (e : Link C i j) : Link C j i :=
  ⟨e.ne.symm,by rw [overlap,inter_comm,← overlap,e.two]⟩

def Mark (C : Finset Word) (i : Col) : Prop :=
  ∀ ⦃j k y⦄, Link C i j → Link C i k → j ≠ k → y ≠ i → Link C j y → Link C k y → False

theorem degree (h : IsArmstrong C) (m : C.card = 12)
    (a : Link C i j) (b : Link C i k) (jk : j ≠ k) (c : Link C i y) : y=j ∨ y=k := by
  by_contra! q
  have r := Rows.rest h m a.ne a.two
  have t : k ∈ (univ.erase i).erase j := by simp [jk.symm,b.ne.symm]
  rw [← sum_erase_add _ _ t,extra,ite_eq_right b.ne.symm,b.two] at r
  have v := single_le_sum (f:=extra C i) (fun _ _ => Nat.zero_le _)
    (show y ∈ ((univ.erase i).erase j).erase k by simp [q.1,q.2,c.ne.symm])
  rw [extra,ite_eq_right c.ne.symm,c.two] at v
  omega

theorem inheritMark (h : IsArmstrong C) (m : C.card = 12)
    (a : Link C i j) (p : Mark C i) : Mark C j := by
  intro u v t b c uv tj d e
  rcases degree h m b c uv (flip a) with rfl|rfl
  · exact p a d tj.symm uv.symm c (flip e)
  · exact p a e tj.symm uv b (flip d)

theorem marked (h : IsArmstrong C) (m : C.card = 12) :
    ∃ i j k, Link C i j ∧ Link C i k ∧ j ≠ k ∧ Mark C i := by
  obtain ⟨b,z,a,bz,ba,za,x,w,c⟩ := tightAnchor h m
  have x' := flip (show Link C b a from ⟨ba,x⟩)
  have w' := flip (show Link C z a from ⟨za,w⟩)
  refine ⟨a,b,z,x',w',bz,?_⟩
  intro u v t l r uv ta d e
  rcases degree h m x' w' bz l with rfl|rfl <;>
    rcases degree h m x' w' bz r with eq|eq
  · exact uv eq.symm
  · subst v
    exact c t ta d.ne.symm e.ne.symm d.two e.two
  · subst v
    exact c t ta e.ne.symm d.ne.symm e.two d.two
  · exact uv eq.symm

def name (f : Col → Label) (i : Col) := num (eqPairs (f i))

structure Model (C : Finset Word) (f : Col → Label) : Prop where
  table : goodTable f
  agree : ∀ i j, overlap C i j = meet (f i) (f j)

def Hit (C : Finset Word) (f : Col → Label) (n : ℕ) :=
  ∃ i, Mark C i ∧ name f i = n

def Rep (C : Finset Word) (z : ℕ) := ∃ f, Model C f ∧ Hit C f Slice.a ∧ Hit C f Slice.b ∧ Hit C f z

theorem move {f : Col → Label} (p : Equiv.Perm Index) (s : E)
    (t : Hit C f (code p s)) : Hit C (rename p f) (code id s) := by
  obtain ⟨i,d,e⟩ := t
  have r := inj (labels (f i)) (tiny p s) (e.trans (Transfer.numeric p s).symm)
  have j : send p (eqPairs (rename p f i)) = send p (patt s) :=
    (renEdges p (Equiv.refl Sym) (f i)).trans r
  have k : eqPairs (rename p f i) = patt s := Finset.map_injective _ j
  exact ⟨i,d,(congrArg num k).trans (each s)⟩

theorem route {L R : E} {z : ℕ} {ok : ℕ → Bool} {t : Pass}
    (v : verify L R ok z t = true) (g : Rep C z) :
    ∃ w, ok w = true ∧ Rep C w := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨h,l⟩,r⟩,u⟩,x⟩,y⟩,w⟩ := v
  have e : Function.LeftInverse (readAt t.fromRows) (readAt t.toRows) :=
    fun i => h i (List.mem_finRange i)
  let p := Equiv.ofBijective (readAt t.toRows) (Finite.injective_iff_bijective.mp e.injective)
  obtain ⟨f,q,h1,h2,h3⟩ := g
  have s (a : E) (v : among z (code p a) = true) : Hit C (rename p f) (code id a) := by
    apply move
    simp only [among,Bool.or_eq_true,beq_iff_eq] at v
    rcases v with (k|k)|k
    · rw [k];exact h1
    · rw [k];exact h2
    · rw [k];exact h3
  have d : Model C (rename p f) := by
    refine ⟨renGood p (fun _ => Equiv.refl _) _ q.table,?_⟩
    intro i j
    rw [rename,rename,renMeet,q.agree]
  exact ⟨_,w,rename p f,d,l ▸ s L u,r ▸ s R x,s _ y⟩
end Mark21
