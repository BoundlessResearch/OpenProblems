import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Catalog
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {P : Col → Pattern}

theorem realize (h : feasible P) : ∃ C : Finset Word, IsArmstrong C ∧ C.card = 12 ∧
    ∀ i j, overlap C i j = (P i ∩ P j).card := by
  obtain ⟨f,g,e⟩ := (reprIff P).mp h
  let w (x : Index) : Word := fun i => f i x
  have exact2 (x y : Index) (ne : x ≠ y) : (agree (w x) (w y)).card = 2 := g.2.1 _ _ ne
  have inj : Function.Injective w := by
    intro x y n
    by_contra ne
    have eq := exact2 x y ne
    rw [n] at eq
    simp [agree] at eq
  let r : Index ↪ Word := ⟨w,inj⟩
  let C := univ.image r
  have m : C.card = 12 := by
    unfold C
    rw [card_image_of_injective _ r.injective]
    simp [Index]
  have t (i j) : overlap C i j = (P i ∩ P j).card := by
    rw [transportMeet r rfl,← e i,← e j];rfl
  refine ⟨C,⟨?_,?_⟩,m,t⟩
  · intro a ha b hb ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact (exact2 x y (fun l => ne (congrArg r l))).le
  · intro T ht
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp ht
    have z := h.2.2 i j ij
    rw [← t] at z
    obtain ⟨R,u⟩ := card_pos.mp z
    obtain ⟨a,b⟩ := mem_inter.mp u
    obtain ⟨c,_,l⟩ := mem_biUnion.mp a
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp l
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
    have hx := (mem_filter.mp (sub (mem_insert_self _ _))).1
    have hy := (mem_filter.mp (sub (mem_insert_of_mem (mem_singleton_self _)))).1
    refine ⟨x,hx,y,hy,ne,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|d
      · exact (edgeIff hx hy ne _).mp a
      · rw [mem_singleton.mp d];exact (edgeIff hx hy ne _).mp b
    · obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hy
      have l : (agree (r s) (r t)).card = 2 := exact2 s t (fun d => ne (congrArg r d))
      simp [ij,l]

def pos (X Y Z : Pattern) := X \ (Y ∪ Z)

def candidate (X Y Z : Pattern) (R : Piece) (U : Pattern) :=
  U ∈ tiles 4 univ ∧ X ∩ U = {R} ∧ R ∈ pos X Y Z ∧ Disjoint (Y ∩ Z) U ∧
  1 ≤ (Y ∩ U).card ∧ 1 ≤ (Z ∩ U).card ∧
  (Y ∩ U).card + (Y ∩ Z).card ≤ 3 ∧ (Z ∩ U).card + (Z ∩ Y).card ≤ 3

theorem limit3 (h : feasible P) (a b d j : Col) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ja : j ≠ a) (jb : j ≠ b) (jd : j ≠ d) :
    (P a ∩ P b).card + (P a ∩ P d).card + (P a ∩ P j).card ≤ 5 := by
  obtain ⟨C,hc,m,e⟩ := realize h
  have u := budget hc m a {b,d,j}
  simp [extra,ab.symm,ad.symm,ja,bd,jb.symm,jd.symm,e] at u
  have s := h.2.2 a b ab
  have t := h.2.2 a d ad
  have v := h.2.2 a j ja.symm
  omega

theorem inSlot (h : feasible P) (a b d j : Col) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ja : j ≠ a) (jb : j ≠ b) (jd : j ≠ d)
    (x : (P a ∩ P b).card = 2) (y : (P a ∩ P d).card = 2) :
    ∃ R, candidate (P a) (P b) (P d) R (P j) := by
  have t := limit3 h a b d j ab ad bd ja jb jd
  have u := limit3 h b a d j ab.symm bd ad jb ja jd
  have v := limit3 h d a b j ad.symm bd.symm ab jd ja jb
  rw [inter_comm (P b) (P a)] at u
  rw [inter_comm (P d) (P a)] at v
  have lo := h.2.2 a j ja.symm
  obtain ⟨R,e⟩ := card_eq_one.mp (show (P a ∩ P j).card = 1 by omega)
  obtain ⟨ra,rj⟩ := mem_inter.mp (show R ∈ P a ∩ P j by rw [e];simp)
  refine ⟨R,h.1 j,e,mem_sdiff.mpr ⟨ra,?_⟩,noThree h b d j bd jb.symm jd.symm,
    h.2.2 b j jb.symm,h.2.2 d j jd.symm,by omega,by omega⟩
  intro l
  rcases mem_union.mp l with rb|rd
  · exact disjoint_left.mp (noThree h a b j ab ja.symm jb.symm) (mem_inter.mpr ⟨ra,rb⟩) rj
  · exact disjoint_left.mp (noThree h a d j ad ja.symm jd.symm) (mem_inter.mpr ⟨ra,rd⟩) rj
end Rows
