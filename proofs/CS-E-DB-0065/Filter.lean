import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Preserve
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Board := Col → Block
abbrev Domains := Col → Finset Block
variable {C : Finset Word}

def fitB (S : Finset Col) (b : Board) : Bool :=
  decide (∀ i ∈ S,
    (∑ j ∈ S, if j = i then 0 else (b i ∩ b j).card - 1) ≤ 2 ∧
    ∀ j ∈ S, i ≠ j → 1 ≤ (b i ∩ b j).card ∧
    ∀ k ∈ S, i ≠ k → j ≠ k → ((b i ∩ b j) ∩ b k) = ∅)

theorem fitTrue (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    {b : Board} (e : ∀ i ∈ S, b i = edges C i) : fitB S b = true := by
  unfold fitB
  apply decide_eq_true
  intro i hi
  rw [e i hi]
  constructor
  · refine le_trans (le_of_eq ?_) (budget h m i S)
    apply sum_congr rfl
    intro j hj
    rw [e j hj]
    rfl
  intro j hj ij
  rw [e j hj]
  refine ⟨positive h ij,?_⟩
  intro k hk ik jk
  rw [e k hk]
  exact disjoint_iff_inter_eq_empty.mp (noTriple h i j k ij ik jk)

theorem putTrue {S : Finset Col} {b : Board} (e : ∀ i ∈ S, b i = edges C i)
    (k : Col) : ∀ i ∈ insert k S, Function.update b k (edges C k) i = edges C i := by
  intro i hi
  by_cases eq : i = k
  · subst i; simp
  rw [Function.update_of_ne eq]
  exact e i ((mem_insert.mp hi).resolve_left eq)

def prune (S : Finset Col) (b : Board) (D : Domains) (k : Col) : Domains :=
  if k ∈ S then D else Function.update D k ((D k).filter fun X =>
    fitB (insert k S) (Function.update b k X) = true ∧
    ∀ j ∈ (insert k S)ᶜ, ∃ Y ∈ D j,
      fitB (insert j (insert k S)) (Function.update (Function.update b k X) j Y) = true)

def containsDesign (C : Finset Word) (D : Domains) := ∀ i, edges C i ∈ D i

theorem keeps (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (b : Board) (e : ∀ i ∈ S, b i = edges C i) (D : Domains) (r : containsDesign C D)
    (k : Col) : containsDesign C (prune S b D k) := by
  unfold prune
  split
  · exact r
  intro i
  by_cases eq : i = k
  · subst i
    rw [Function.update_self,mem_filter]
    have step := putTrue e k
    exact ⟨r k,fitTrue h m _ step,fun j _ => ⟨_,r j,fitTrue h m _ (putTrue step j)⟩⟩
  rw [Function.update_of_ne eq]
  exact r i

def twiceB (C : Finset Word) (D : Domains) : Bool :=
  decide (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
    2 ≤ (univ.filter fun i : Col => ∃ X ∈ D i, ({u,v} : Finset Word) ∈ X).card)

theorem passTwice (h : IsArmstrong C) (D : Domains) (r : containsDesign C D) :
    twiceB C D = true := by
  unfold twiceB
  apply decide_eq_true
  intro u hu v hv n
  rw [← exactly h u hu v hv n]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,_,r i,(edgeIff hu hv n i).mpr hi⟩

def survives (C : Finset Word) (S : Finset Col) (b : Board) (D : Domains)
    (ks : List Col) : Bool :=
  let T := ks.foldl (prune S b) D
  twiceB C T && decide (∀ i : Col, (T i).Nonempty)

theorem survivesTrue (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (b : Board) (e : ∀ i ∈ S, b i = edges C i) (D : Domains) (r : containsDesign C D)
    (ks : List Col) : survives C S b D ks = true := by
  have pres : containsDesign C (ks.foldl (prune S b) D) := by
    induction ks generalizing D with
    | nil => exact r
    | cons k ks ih => exact ih _ (keeps h m S b e D r k)
  exact Bool.and_eq_true_iff.mpr ⟨passTwice h _ pres,decide_eq_true (fun i => ⟨_,pres i⟩)⟩

def fixTwo (D : Domains) (i j : Col) (X Y : Block) : Domains :=
  Function.update (Function.update D i {X}) j {Y}

theorem singletonTrue (D : Domains) (r : containsDesign C D) (i : Col) :
    containsDesign C (Function.update D i {edges C i}) := by
  intro k
  by_cases e : k = i
  · subst k; simp
  rw [Function.update_of_ne e]
  exact r k

def pairB (C : Finset Word) (S : Finset Col) (b : Board) (D : Domains)
    (i j : Col) (ks : List Col) : Bool :=
  decide (∃ X ∈ D i, ∃ Y ∈ D j,
    let S' := insert j (insert i S)
    let b' := Function.update (Function.update b i X) j Y
    fitB S' b' = true ∧ survives C S' b' (fixTwo D i j X Y) ks = true)

theorem pairTrue (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (b : Board) (e : ∀ i ∈ S, b i = edges C i) (D : Domains) (r : containsDesign C D)
    (i j : Col) (ks : List Col) : pairB C S b D i j ks = true := by
  unfold pairB
  apply decide_eq_true
  have p := putTrue (putTrue e i) j
  have q := singletonTrue _ (singletonTrue _ r i) j
  exact ⟨_,r i,_,r j,fitTrue h m _ p,survivesTrue h m _ _ p _ q ks⟩

theorem branchBarrier (g : Goal) :
    ∃ C : Finset Word, C.card = 12 ∧ IsArmstrong C ∧
      ∃ a b d, forkAt C a b d ∧
      ∀ (z : Board) (_ : ∀ i ∈ ({a,b,d} : Finset Col), z i = edges C i)
        (D : Domains) (_ : containsDesign C D) (i j : Col) (ks : List Col),
        pairB C {a,b,d} z D i j ks = true := by
  obtain ⟨C,h,m⟩ := reduction.mp g
  obtain ⟨a,b,d,ab,ad,bd,s,t,_⟩ := anchors h m
  exact ⟨C,m,h,a,b,d,⟨ab,ad,bd,s,t⟩,fun z e D r => pairTrue h m _ z e D r⟩

def vacancy (C : Finset Word) (a b d : Col) := edges C a \ (edges C b ∪ edges C d)

theorem slot (h : IsArmstrong C) (a b d : Col) (R : Finset Word)
    (v : R ∈ vacancy C a b d) :
    ∃! j, j ≠ a ∧ j ≠ b ∧ j ≠ d ∧ R ∈ edges C j := by
  obtain ⟨ra,nb⟩ := mem_sdiff.mp v
  have other : ((univ.filter fun i => R ∈ edges C i).erase a).card = 1 := by
    rw [card_erase_of_mem (show a ∈ univ.filter (fun i => R ∈ edges C i) from mem_filter.mpr ⟨mem_univ _,ra⟩),incidence h ra]
  obtain ⟨j,eq⟩ := card_eq_one.mp other
  have hj := mem_erase.mp (eq.symm ▸ mem_singleton_self j :
    j ∈ (univ.filter fun i => R ∈ edges C i).erase a)
  have rj := (mem_filter.mp hj.2).2
  refine ⟨j,⟨hj.1,?_,?_,rj⟩,?_⟩
  · rintro rfl; exact nb (mem_union_left _ rj)
  · rintro rfl; exact nb (mem_union_right _ rj)
  · rintro k ⟨ka,_,_,rk⟩
    have t : k ∈ (univ.filter fun i => R ∈ edges C i).erase a := mem_erase.mpr ⟨ka,mem_filter.mpr ⟨mem_univ _,rk⟩⟩
    rw [eq] at t
    exact mem_singleton.mp t

theorem distinctSlots (a j : Col) (e : overlap C a j = 1)
    {R T : Finset Word} (ra : R ∈ edges C a) (ta : T ∈ edges C a)
    (rj : R ∈ edges C j) (tj : T ∈ edges C j) : R = T := by
  obtain ⟨x,hx⟩ := card_eq_one.mp e
  have p := mem_inter.mpr ⟨ra,rj⟩
  have q := mem_inter.mpr ⟨ta,tj⟩
  rw [hx,mem_singleton] at p q
  exact p.trans q.symm
end Rows
