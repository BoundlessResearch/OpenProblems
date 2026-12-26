import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Burst0
import ComparatorSolution.Burst1
import ComparatorSolution.Burst2
import ComparatorSolution.Burst3
import ComparatorSolution.Burst4
import ComparatorSolution.Burst5
import ComparatorSolution.Burst6
import ComparatorSolution.Burst7
import ComparatorSolution.Burst8
import ComparatorSolution.Burst9
import ComparatorSolution.Burst10
import ComparatorSolution.Burst11
import ComparatorSolution.Burst12
import ComparatorSolution.Burst13
import ComparatorSolution.Burst14
import ComparatorSolution.Burst15
import ComparatorSolution.Burst16
import ComparatorSolution.Burst17
import ComparatorSolution.Burst18
import ComparatorSolution.Burst19
import ComparatorSolution.Burst20
import ComparatorSolution.Burst21
import ComparatorSolution.Burst22
import ComparatorSolution.Burst23
import ComparatorSolution.Burst24
import ComparatorSolution.Burst25
import ComparatorSolution.Burst26
import ComparatorSolution.Burst27
import ComparatorSolution.Burst28
import ComparatorSolution.Burst29
import ComparatorSolution.Burst30
import ComparatorSolution.Burst31
import ComparatorSolution.Burst32
import ComparatorSolution.Burst33
import ComparatorSolution.Burst34
import ComparatorSolution.Burst35
import ComparatorSolution.Burst36
import ComparatorSolution.Burst37
import ComparatorSolution.Burst38
import ComparatorSolution.Burst39
import ComparatorSolution.Burst40
import ComparatorSolution.Burst41
import ComparatorSolution.Burst42
import ComparatorSolution.Burst43
import ComparatorSolution.Burst44
import ComparatorSolution.Burst45
import ComparatorSolution.Burst46
import ComparatorSolution.Burst47
import ComparatorSolution.Burst48
import ComparatorSolution.Burst49
import ComparatorSolution.Burst50
import ComparatorSolution.Burst51
import ComparatorSolution.Burst52
import ComparatorSolution.Burst53
import ComparatorSolution.Burst54
import ComparatorSolution.Burst55
import ComparatorSolution.Burst56
import ComparatorSolution.Burst57
open Boundless.Problems.Curated.ArmstrongCodeFourThree Transfer
namespace Swift
def settled : List ℕ := [2450278190074183688,343401675584831624,4650251390384619524,434052075400282144,1441758966873989184,325965753335562248,1441754722909429824,342837656047194120,451488096298008736,325965891307126792,451488066369028192,342837639470254088,1443975496951406596,4776071805297248392,329347730197452812,180514525010722834,324476915162284044,324481296061956108,2607586486350251396,337776603483341196,333420305261283464,326607764367429896,3459107595809194380,189230899497811970,328855148958863624,326678133111670920,334392693407350796,342344099414151176,342414605593085960,329889106564218892,4665799730879144192,184931417653250050,2594251682376583170,334405475195945356,436906355641567392,327074378271948812,1191484027421590532,181349621086816258,180515628783239186,189433898626711682,342414589080633480,1207035209707947040,6917865486923334028,2472484993935493256,183522410699423762,18483124826186318096,6917864383116744716,335528085057181708,1207035242843079936,181358398003480578,329910680184422796,342344087695265800,342344120880726280,181345240236689410,434658971052198048,1198239390489904132,184946789879136258,182686206306566146]
def pending := Band.hard.filter fun z => z ∉ settled
theorem settledNo {z : ℕ} (h : z ∈ settled) : ¬ present z := by
  simp only [settled,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Burst0
  · exact Burst1
  · exact Burst2
  · exact Burst3
  · exact Burst4
  · exact Burst5
  · exact Burst6
  · exact Burst7
  · exact Burst8
  · exact Burst9
  · exact Burst10
  · exact Burst11
  · exact Burst12
  · exact Burst13
  · exact Burst14
  · exact Burst15
  · exact Burst16
  · exact Burst17
  · exact Burst18
  · exact Burst19
  · exact Burst20
  · exact Burst21
  · exact Burst22
  · exact Burst23
  · exact Burst24
  · exact Burst25
  · exact Burst26
  · exact Burst27
  · exact Burst28
  · exact Burst29
  · exact Burst30
  · exact Burst31
  · exact Burst32
  · exact Burst33
  · exact Burst34
  · exact Burst35
  · exact Burst36
  · exact Burst37
  · exact Burst38
  · exact Burst39
  · exact Burst40
  · exact Burst41
  · exact Burst42
  · exact Burst43
  · exact Burst44
  · exact Burst45
  · exact Burst46
  · exact Burst47
  · exact Burst48
  · exact Burst49
  · exact Burst50
  · exact Burst51
  · exact Burst52
  · exact Burst53
  · exact Burst54
  · exact Burst55
  · exact Burst56
  · exact Burst57
theorem sound (g : Goal) : ∃ z ∈ pending, present z := by
  obtain ⟨z,h,t⟩ := Band.original g
  exact ⟨z,List.mem_filter.mpr ⟨h,decide_eq_true fun e => settledNo e t⟩,t⟩
theorem drained : pending = [] := by decide +kernel
end Swift

theorem BR.solution : ¬ Boundless.Problems.Curated.ArmstrongCodeFourThree.Goal := by
  intro g
  obtain ⟨z,h,_⟩ := Swift.sound g
  rw [Swift.drained] at h
  exact List.not_mem_nil h
