import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Bundle0
import ComparatorSolution.Bundle1
import ComparatorSolution.Bundle2
import ComparatorSolution.Bundle3
import ComparatorSolution.Bundle4
import ComparatorSolution.Bundle5
import ComparatorSolution.Bundle6
import ComparatorSolution.Bundle7
import ComparatorSolution.Bundle8
import ComparatorSolution.Bundle9
import ComparatorSolution.Bundle10
import ComparatorSolution.Bundle11
import ComparatorSolution.Bundle12
import ComparatorSolution.Bundle13
import ComparatorSolution.Bundle14
import ComparatorSolution.Bundle15

open Boundless.Problems.Curated.ArmstrongCodeFourThree Rows Finset Packed Grid Transfer
namespace Quota
theorem coverAll (g : Goal) : ∃ w ∈ Route.reps, present w := by
  obtain ⟨z,h,f,q,x,y,k,r⟩ := existsThird g
  have u : eqPairs (f k) ∈ tiles 4 univ := (tilesIff _).mpr ⟨f k,q.1 k,rfl⟩
  have j := Grid.covered Route.verified u
  rw [r,Route.gate,probe,h,Bool.not_true,Bool.false_or] at j
  obtain ⟨w,i,b⟩ := transport j ⟨f,q,x,y,k,r⟩
  exact ⟨w,List.contains_iff_mem.mp i,b⟩
def ruled : List ℕ := [2450278190074183688, 343401675584831624, 4650251390384619524, 434052075400282144, 1441758966873989184, 325965753335562248, 1441754722909429824, 342837656047194120, 451488096298008736, 325965891307126792, 451488066369028192, 342837639470254088, 1443975496951406596, 4776071805297248392, 329347730197452812, 180514525010722834, 324476915162284044, 324481296061956108, 2607586486350251396, 337776603483341196, 333420305261283464, 326607764367429896, 3459107595809194380, 189230899497811970, 328855148958863624, 326678133111670920, 334392693407350796, 342344099414151176, 342414605593085960, 329889106564218892, 4665799730879144192, 184931417653250050, 2594251682376583170, 334405475195945356, 436906355641567392, 327074378271948812, 1191484027421590532, 181349621086816258, 180515628783239186, 189433898626711682, 342414589080633480, 1207035209707947040, 6917865486923334028, 2472484993935493256, 183522410699423762, 18483124826186318096, 6917864383116744716, 335528085057181708, 1207035242843079936, 181358398003480578, 329910680184422796, 342344087695265800, 342344120880726280, 181345240236689410, 434658971052198048, 1198239390489904132, 184946789879136258, 182686206306566146, 180501369391153170, 180505750224764946, 182484297842769922, 182678539852841090, 184736097561493506, 185774193366269970, 190277780209401874, 324488975598223372, 324490079370739724, 325952593958354952, 326655043908550664, 331034372545184140, 333340040384102408, 342344103676084488, 342414609855021192, 441391246796210208, 1193757383659095428, 1207035225687983360, 1441767883360247872, 4657006790362480644, 9516141611473977348, 13835380246549370892]
theorem contains : ∀ z ∈ Route.reps, z ∈ ruled := by decide +kernel
theorem allNo {z : ℕ} (h : z ∈ ruled) : ¬ present z := by
  simp only [ruled,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact One0
  · exact One1
  · exact One2
  · exact One3
  · exact One4
  · exact One5
  · exact One6
  · exact One7
  · exact One8
  · exact One9
  · exact One10
  · exact One11
  · exact One12
  · exact One13
  · exact One14
  · exact One15
  · exact One16
  · exact One17
  · exact One18
  · exact One19
  · exact One20
  · exact One21
  · exact One22
  · exact One23
  · exact One24
  · exact One25
  · exact One26
  · exact One27
  · exact One28
  · exact One29
  · exact One30
  · exact One31
  · exact One32
  · exact One33
  · exact One34
  · exact One35
  · exact One36
  · exact One37
  · exact One38
  · exact One39
  · exact One40
  · exact One41
  · exact One42
  · exact One43
  · exact One44
  · exact One45
  · exact One46
  · exact One47
  · exact One48
  · exact One49
  · exact One50
  · exact One51
  · exact One52
  · exact One53
  · exact One54
  · exact One55
  · exact One56
  · exact One57
  · exact One58
  · exact One59
  · exact One60
  · exact One61
  · exact One62
  · exact One63
  · exact One64
  · exact One65
  · exact One66
  · exact One67
  · exact One68
  · exact One69
  · exact One70
  · exact One71
  · exact One72
  · exact One73
  · exact One74
  · exact One75
  · exact One76
  · exact One77
  · exact One78
  · exact One79
end Quota

theorem BR.solution : ¬ Boundless.Problems.Curated.ArmstrongCodeFourThree.Goal := by
  intro g
  obtain ⟨z,k,t⟩ := Quota.coverAll g
  exact Quota.allNo (Quota.contains z k) t
