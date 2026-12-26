import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Canon
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Piece := Finset Index
abbrev Pattern := Finset Piece

def options (S : Piece) (z : Index) : List Piece :=
  (List.finRange 12).flatMap fun i =>
    ((List.finRange 12).filter fun j => decide (i ∈ S ∧ j ∈ S ∧ z ≠ i ∧ z ≠ j ∧ i < j)).map
      fun j => {z,i,j}

theorem optionIff (S : Piece) (z : Index) (hz : z ∈ S) (A : Piece) :
    A ∈ options S z ↔ z ∈ A ∧ A ⊆ S ∧ A.card = 3 := by
  simp only [options,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,⟨hi,hj,zi,zj,lt⟩,rfl⟩
    simp [insert_subset_iff,hz,hi,hj,zi,zj,lt.ne]
  · rintro ⟨za,sub,sz⟩
    have h : (A.erase z).card = 2 := by rw [card_erase_of_mem za,sz]
    obtain ⟨i,j,n,e⟩ := card_eq_two.mp h
    have q : ({z,i,j} : Piece) = A := by rw [← e,insert_erase za]
    have a : i ∈ A.erase z := by rw [e];simp
    have b : j ∈ A.erase z := by rw [e];simp
    obtain ⟨iz,ia⟩ := mem_erase.mp a
    obtain ⟨jz,ja⟩ := mem_erase.mp b
    rcases lt_or_gt_of_ne n with l|l
    · exact ⟨i,j,⟨sub ia,sub ja,iz.symm,jz.symm,l⟩,q⟩
    · exact ⟨j,i,⟨sub ja,sub ia,jz.symm,iz.symm,l⟩,by rw [show ({j,i} : Piece) = {i,j} by ext;simp [or_comm]];exact q⟩

def tiles : ℕ → Piece → List Pattern
  | 0,S => if S = ∅ then [∅] else []
  | k+1,S => if h : S.Nonempty then
      (options S (S.min' h)).flatMap fun A =>
        (tiles k (S \ A)).map fun P => A.powersetCard 2 ∪ P
    else []

def fiber (f : Label) (S : Piece) (i : Sym) := S.filter fun x => f x = i
def localPairs (f : Label) (S : Piece) (I : Finset Sym) :=
  I.biUnion fun i => (fiber f S i).powersetCard 2
def proper (f : Label) (S : Piece) (I : Finset Sym) :=
  (∀ x ∈ S, f x ∈ I) ∧ ∀ i ∈ I, (fiber f S i).card = 3

theorem unpack (f : Label) (S : Piece) (I : Finset Sym) (i : Sym) (hi : i ∈ I) :
    localPairs f S I = (fiber f S i).powersetCard 2 ∪ localPairs f (S \ fiber f S i) (I.erase i) := by
  unfold localPairs
  conv => lhs;arg 1;rw [← insert_erase hi]
  rw [biUnion_insert]
  congr 1
  refine biUnion_congr rfl ?_
  intro j hj
  have h := (mem_erase.mp hj).1
  have eq : fiber f S j = fiber f (S \ fiber f S i) j := by
    ext x
    simp only [fiber,mem_filter,mem_sdiff]
    exact ⟨fun a => ⟨⟨a.1,fun b => h (a.2.symm.trans b.2)⟩,a.2⟩,fun b => ⟨b.1.1,b.2⟩⟩
  rw [eq]

theorem complete (f : Label) (S : Piece) (I : Finset Sym) (h : proper f S I) :
    localPairs f S I ∈ tiles I.card S := by
  generalize eq : I.card = k
  induction k generalizing I S with
  | zero =>
    have := card_eq_zero.mp eq
    subst I
    have es : S = ∅ := eq_empty_of_forall_notMem fun x hx => notMem_empty _ (h.1 x hx)
    simp [es,tiles,localPairs]
  | succ k ih =>
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < I.card by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fiber f S j).card by rw [h.2 j hj];decide)
    have s : S.Nonempty := ⟨x,(mem_filter.mp hx).1⟩
    let z := S.min' s
    have hz : z ∈ S := min'_mem _ s
    let i := f z
    have hi := h.1 z hz
    have u : fiber f S i ∈ options S z :=
      (optionIff _ _ hz _).mpr ⟨mem_filter.mpr ⟨hz,rfl⟩,filter_subset _ _,h.2 i hi⟩
    have good : proper f (S \ fiber f S i) (I.erase i) := by
      constructor
      · intro y hy
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact mem_erase.mpr ⟨fun e => b (mem_filter.mpr ⟨a,e⟩),h.1 _ a⟩
      · intro a ha
        obtain ⟨n,ai⟩ := mem_erase.mp ha
        have e : fiber f (S \ fiber f S i) a = fiber f S a := by
          ext y
          simp only [fiber,mem_filter,mem_sdiff]
          exact ⟨fun b => ⟨b.1.1,b.2⟩,fun b => ⟨⟨b.1,fun c => n (b.2.symm.trans c.2)⟩,b.2⟩⟩
        rw [e,h.2 _ ai]
    rw [tiles,dite_eq_left s]
    exact List.mem_flatMap.mpr ⟨_,u,List.mem_map.mpr ⟨_,
      ih _ _ good (by rw [card_erase_of_mem hi,eq];rfl),(unpack f S I i hi).symm⟩⟩

theorem soundTiles (S : Piece) (I : Finset Sym) (P : Pattern)
    (h : P ∈ tiles I.card S) : ∃ f, proper f S I ∧ localPairs f S I = P := by
  generalize e : I.card = k at h
  induction k generalizing S I P with
  | zero =>
    have := card_eq_zero.mp e
    subst I
    by_cases s : S = ∅
    · subst S
      simp [tiles] at h
      subst P
      exact ⟨first,by simp [proper],by simp [localPairs]⟩
    · simp [tiles,s] at h
  | succ k ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
    rw [tiles] at h
    split at h
    next hs =>
      obtain ⟨A,ha,m⟩ := List.mem_flatMap.mp h
      obtain ⟨_,sub,sz⟩ := (optionIff S _ (min'_mem S hs) A).mp ha
      obtain ⟨T,ht,rfl⟩ := List.mem_map.mp m
      obtain ⟨f,g,rfl⟩ := ih _ (I.erase i) T (by rw [card_erase_of_mem hi,e];rfl) ht
      let u : Label := fun x => if x ∈ A then i else f x
      have a : fiber u S i = A := by
        ext x
        rw [fiber,mem_filter]
        by_cases b : x ∈ A
        · simp [b,u,sub b]
        · refine ⟨fun v => ?_,fun v => False.elim (b v)⟩
          have n := (mem_erase.mp (g.1 x (mem_sdiff.mpr ⟨v.1,b⟩))).1
          exact False.elim (n (by simpa [u,b] using v.2))
      have b (j : Sym) (n : j ≠ i) : fiber u S j = fiber f (S \ A) j := by
        ext x
        by_cases l : x ∈ A <;> simp [fiber,u,l,n.symm]
      refine ⟨u,⟨?_,?_⟩,?_⟩
      · intro x hx
        by_cases d : x ∈ A
        · simpa [u,d] using hi
        · simpa [u,d] using (mem_erase.mp (g.1 x (mem_sdiff.mpr ⟨hx,d⟩))).2
      · intro j hj
        by_cases n : j = i
        · rw [n,a,sz]
        · rw [b j n,g.2 _ (mem_erase.mpr ⟨n,hj⟩)]
      · rw [unpack _ _ _ i hi,a]
        congr 1
        refine biUnion_congr rfl ?_
        intro j _
        have z : fiber u (S \ A) j = fiber f (S \ A) j := by
          apply filter_congr
          intro x hx
          simp [u,(mem_sdiff.mp hx).2]
        rw [z]
    next => simp at h

theorem tilesIff (P : Pattern) : P ∈ tiles 4 univ ↔
    ∃ f : Label, (∀ y, (fiber f univ y).card = 3) ∧ eqPairs f = P := by
  have n : (univ : Finset Sym).card = 4 := by simp [Sym]
  rw [← n]
  constructor
  · intro h
    obtain ⟨f,u,v⟩ := soundTiles _ _ P h
    exact ⟨f,fun y => u.2 _ (mem_univ y),v⟩
  · rintro ⟨f,h,rfl⟩
    exact complete f univ univ ⟨fun _ _ => mem_univ _,fun y _ => h y⟩
end Rows
