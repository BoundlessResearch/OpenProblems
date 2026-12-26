import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Completion
open Bank Packed Grid Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Missing
def twice (F : Family) :=
  ∀ r : ℕ, r < 66 → ∃ x ∈ F.image num, ∃ y ∈ F.image num,
    x ≠ y ∧ x.testBit r = true ∧ y.testBit r = true

theorem coordinates : ∀ r : Fin 66, ∃ i j : Index, i < j ∧
    j.val*(j.val-1)/2+i.val = r.val := by decide +kernel

theorem contains {S : Pattern} {i j : Index} (h : i < j) (m : ({i,j} : Piece) ∈ S) :
    (num S).testBit (j.val*(j.val-1)/2+i.val) = true := by
  have e := mask {{i,j}} S
  rw [inter_eq_left.mpr (singleton_subset_iff.mpr m),unit i j h,single] at e
  have u := congrArg (fun x : ℕ => x.testBit (j.val*(j.val-1)/2+i.val)) e
  simpa [Nat.testBit_and] using u

theorem owners {P : Col → Pattern} (h : feasible P) : twice (univ.image P) := by
  intro r m
  obtain ⟨i,j,v,e⟩ := coordinates ⟨r,m⟩
  change _ = r at e
  obtain ⟨x,y,n,d⟩ := card_eq_two.mp (h.2.1 i j v.ne)
  have a1 : ({i,j} : Piece) ∈ P x := (mem_filter.mp (d.symm ▸
    (show x ∈ ({x,y} : Finset Col) by simp) : x ∈ univ.filter fun l => ({i,j} : Piece) ∈ P l)).2
  have b1 : ({i,j} : Piece) ∈ P y := (mem_filter.mp (d.symm ▸
    (show y ∈ ({x,y} : Finset Col) by simp) : y ∈ univ.filter fun l => ({i,j} : Piece) ∈ P l)).2
  have mem (l : Col) : num (P l) ∈ (univ.image P).image num :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  rw [← e]
  exact ⟨_,mem x,_,mem y,fun q => n (Rows.different h (inj (tile (h.1 x)) (tile (h.1 y)) q)),
    contains v a1,contains v b1⟩

theorem keyList : ∀ R ∈ fixedA, R ∉ fixedB → num {R} ∈ keys := by
  intro R r m
  have a1 := mask {R} fixedA
  rw [inter_eq_left.mpr (singleton_subset_iff.mpr r),anchors.1] at a1
  have a2 := mask {R} fixedB
  rw [show ({R} : Pattern) ∩ fixedB = ∅ by simp [m],anchors.2,Grid.empty] at a2
  obtain ⟨_,_,h⟩ := mem_biUnion.mp r
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp h).2
  have f : ∀ x y : Index, single x y &&& 55358246671311987207 = single x y →
      single x y &&& 10380939536443212289 = 0 → single x y ∈ keys := by decide +kernel
  rcases lt_or_gt_of_ne n with p|p
  · rw [Grid.unit i j p] at *
    exact f i j a1 a2
  rw [pair_comm i j,Grid.unit j i p] at *
  exact f j i a1 a2

theorem register {D X : Pattern} {R : Piece} {z : ℕ} {F : Family}
    (u : domainD D) (w : num D = z) (m : X ∈ F) (g : validAt D R X) :
    ∃ i, SIMD.actual F z i ∧ column i = num X := by
  obtain ⟨t,j⟩ := inside g.1 (entry u g)
  obtain ⟨r,out⟩ := mem_sdiff.mp g.2.2.1
  have k := keyList R r (fun h => out (mem_union_left _ h))
  have v := (exactX u.1 g.1 g.2.2.1).mpr g
  rw [anchors.1,anchors.2,w] at v
  have d : num {R} &&& (b ||| z) = 0 := by
    rw [show b = num fixedB from anchors.2.symm,← w,unionNum,mask]
    apply (null (sub (show small {R} from Subset.trans (singleton_subset_iff.mpr r) (labels first)))).mpr
    exact eq_empty_of_forall_notMem fun y hy => out ((mem_singleton.mp (mem_inter.mp hy).1) ▸ (mem_inter.mp hy).2)
  refine ⟨_,⟨t,?_,_,k,d,?_⟩,j⟩
  · rw [j];exact mem_image_of_mem _ m
  rw [j];exact v
end Missing
