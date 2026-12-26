import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Filter
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Index := Fin 12
abbrev Label := Index → Fin 4
def first : Label := fun i => ⟨i.val / 3,by omega⟩
def place (i : Index) : Fin 3 := ⟨i.val % 3,by omega⟩
def eqPairs (f : Label) : Finset (Finset Index) :=
  univ.biUnion fun y => powersetCard 2 (univ.filter fun i => f i = y)
def meet (f g : Label) := (eqPairs f ∩ eqPairs g).card

variable {C : Finset Word}

theorem number (h : IsArmstrong C) (m : C.card = 12) (a : Col) :
    ∃ r : Index ↪ Word, univ.image r = C ∧ ∀ i, r i a = first i := by
  let e (b : Fin 4) := (Finset.equivFinOfCardEq (show (C.filter fun w => w a = b).card = 3
    from triples h m a b)).symm
  let f (b : Fin 4) (x : Fin 3) : Word := (e b x).val
  have good (b : Fin 4) (x : Fin 3) : f b x ∈ C ∧ f b x a = b :=
    mem_filter.mp (e b x).property
  let r := fun i : Index => f (first i) (place i)
  have inj : Function.Injective r := by
    intro i j hij
    have b : first i = first j :=
      (good _ _).2.symm.trans ((congrFun hij a).trans (good _ _).2)
    change f (first i) (place i) = f (first j) (place j) at hij
    rw [b] at hij
    have t : place i = place j := (e _).injective (Subtype.ext hij)
    have u := congrArg Fin.val b
    have v := congrArg Fin.val t
    simp only [first,place] at u v
    exact Fin.ext (by omega)
  refine ⟨⟨r,inj⟩,?_,fun i => (good _ _).2⟩
  change univ.image r = C
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact (good _ _).1
  · rw [card_image_of_injective _ inj,m];simp [Index]

theorem imageFiber (r : Index ↪ Word) (hr : univ.image r = C) (a : Col) (y : Fin 4) :
    C.filter (fun w => w a = y) = (univ.filter fun i => r i a = y).map r := by
  rw [← hr,filter_image,map_eq_image]

theorem transportPairs (r : Index ↪ Word) (hr : univ.image r = C) (a : Col) :
    edges C a = (eqPairs fun i => r i a).map (mapEmbedding r).toEmbedding := by
  ext R
  simp only [edges,eqPairs,mem_biUnion,mem_univ,true_and,imageFiber r hr,powersetCard_map,mem_map]
  constructor
  · rintro ⟨y,T,h,e⟩
    exact ⟨T,⟨y,h⟩,e⟩
  · rintro ⟨T,⟨y,h⟩,e⟩
    exact ⟨y,T,h,e⟩

theorem transportMeet (r : Index ↪ Word) (hr : univ.image r = C) (a b : Col) :
    overlap C a b = meet (fun i => r i a) (fun i => r i b) := by
  rw [overlap,transportPairs r hr,transportPairs r hr,← map_inter,card_map]
  rfl

def goodTable (f : Col → Label) :=
  (∀ i y, (univ.filter fun r => f i r = y).card = 3) ∧
  (∀ r s : Index, r ≠ s → (univ.filter fun i => f i r = f i s).card = 2) ∧
  (∀ i j : Col, i ≠ j → 1 ≤ meet (f i) (f j))

theorem toTable (h : IsArmstrong C) (m : C.card = 12)
    (r : Index ↪ Word) (hr : univ.image r = C) :
    goodTable (fun i k => r k i) := by
  refine ⟨?_,fun i j n => exactly h _ (hr ▸ mem_image_of_mem r (mem_univ i))
    _ (hr ▸ mem_image_of_mem r (mem_univ j)) (r.injective.ne n),?_⟩
  · intro i y
    have z := triples h m i y
    rw [Rows.count,imageFiber r hr,card_map] at z
    exact z
  · intro i j n
    rw [← transportMeet r hr]
    exact positive h n

theorem pairMeaning (f : Label) {r s : Index} (ne : r ≠ s) :
    {r,s} ∈ eqPairs f ↔ f r = f s := by
  simp [eqPairs,mem_powersetCard,ne]
  constructor
  · rintro ⟨y,h⟩
    exact (mem_filter.mp (h (mem_insert_self _ _))).2.trans
      (mem_filter.mp (h (mem_insert_of_mem (mem_singleton_self _)))).2.symm
  · intro e
    refine ⟨f s,?_⟩
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [*]

theorem ofTable (f : Col → Label) (h : goodTable f) : Goal := by
  let w (r : Index) : Word := fun i => f i r
  refine ⟨univ.image w,?_,?_⟩
  · intro x hx y hy n
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp hy
    exact (h.2.1 r s (fun e => n (congrArg w e))).le
  · intro T ht
    obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp ht
    obtain ⟨R,hR⟩ := card_pos.mp (h.2.2 i j n)
    obtain ⟨p,q⟩ := mem_inter.mp hR
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp p
    obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hy).2
    have sz : (agree (w r) (w s)).card = 2 := h.2.1 r s ne
    refine ⟨_,mem_image_of_mem w (mem_univ r),_,mem_image_of_mem w (mem_univ s),?_,?_⟩
    · intro e
      rw [e] at sz
      simp [agree] at sz
    · symm
      apply eq_of_subset_of_card_le _ (by rw [sz];simp [n])
      intro x hx
      rcases mem_insert.mp hx with rfl|z
      · exact mem_filter.mpr ⟨mem_univ _,(pairMeaning _ ne).mp p⟩
      · rw [mem_singleton.mp z]
        exact mem_filter.mpr ⟨mem_univ _,(pairMeaning _ ne).mp q⟩

theorem numberedGoal : Goal ↔ ∃ (f : Col → Label) (a b d : Col),
    goodTable f ∧ f a = first ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    meet first (f b) = 2 ∧ meet first (f d) = 2 ∧ meet (f b) (f d) ≤ 2 := by
  constructor
  · intro g
    obtain ⟨C,h,m⟩ := reduction.mp g
    obtain ⟨a,b,d,ab,ad,bd,x,y,z,_⟩ := anchors h m
    obtain ⟨r,hr,e⟩ := number h m a
    have fa : (fun k => r k a) = first := funext e
    rw [transportMeet r hr,fa] at x y
    rw [transportMeet r hr] at z
    exact ⟨_,a,b,d,toTable h m r hr,fa,ab,ad,bd,x,y,z⟩
  · rintro ⟨f,_,_,_,g,_⟩
    exact ofTable f g
end Rows
