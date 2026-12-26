import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Frontier14
import ComparatorSolution.Look0
import ComparatorSolution.Look1
import ComparatorSolution.Look2
import ComparatorSolution.Look3
import ComparatorSolution.Look4
import ComparatorSolution.Look5
import ComparatorSolution.Look6
import ComparatorSolution.Look7
import ComparatorSolution.Look8
import ComparatorSolution.Look9
import ComparatorSolution.Look10
import ComparatorSolution.Look11
import ComparatorSolution.Look12
import ComparatorSolution.Look13
import ComparatorSolution.Look14
import ComparatorSolution.Look15
import ComparatorSolution.Look16
import ComparatorSolution.Look17
import ComparatorSolution.Look18
import ComparatorSolution.Look19
import ComparatorSolution.Look20
import ComparatorSolution.Look21
import ComparatorSolution.Look22
import ComparatorSolution.Look23
import ComparatorSolution.Look24
import ComparatorSolution.Look25
import ComparatorSolution.Look26
import ComparatorSolution.Look27
import ComparatorSolution.Look28
import ComparatorSolution.Look29
import ComparatorSolution.Look30
import ComparatorSolution.Look31
import ComparatorSolution.Look32
import ComparatorSolution.Look33
import ComparatorSolution.Look34
import ComparatorSolution.Look35
import ComparatorSolution.Look36
import ComparatorSolution.Look37
import ComparatorSolution.Look38
import ComparatorSolution.Look39
import ComparatorSolution.Look40
import ComparatorSolution.Look41
import ComparatorSolution.Look42
import ComparatorSolution.Look43
import ComparatorSolution.Look44
import ComparatorSolution.Look45
import ComparatorSolution.Look46
import ComparatorSolution.Look47
import ComparatorSolution.Look48
import ComparatorSolution.Look49
import ComparatorSolution.Look50
import ComparatorSolution.Look51
import ComparatorSolution.Look52
open Boundless.Problems.Curated.ArmstrongCodeFourThree Transfer
namespace Room
def settled : List ℕ := [1441758966873989184,1441754722909429824,342837656047194120,451488096298008736,325965891307126792,451488066369028192,342837639470254088,1443975496951406596,4776071805297248392,329347730197452812,180514525010722834,324476915162284044,324481296061956108,2607586486350251396,337776603483341196,333420305261283464,326607764367429896,3459107595809194380,189230899497811970,328855148958863624,326678133111670920,334392693407350796,342344099414151176,342414605593085960,329889106564218892,4665799730879144192,184931417653250050,2594251682376583170,334405475195945356,436906355641567392,327074378271948812,1191484027421590532,181349621086816258,180515628783239186,189433898626711682,342414589080633480,1207035209707947040,6917865486923334028,2472484993935493256,183522410699423762,18483124826186318096,6917864383116744716,335528085057181708,1207035242843079936,181358398003480578,329910680184422796,342344087695265800,342344120880726280,181345240236689410,434658971052198048,1198239390489904132,184946789879136258,182686206306566146]
def pending := rest.filter fun z => z ∉ settled
theorem settledNo {z : ℕ} (h : z ∈ settled) : ¬ present z := by
  simp only [settled,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Look0
  · exact Look1
  · exact Look2
  · exact Look3
  · exact Look4
  · exact Look5
  · exact Look6
  · exact Look7
  · exact Look8
  · exact Look9
  · exact Look10
  · exact Look11
  · exact Look12
  · exact Look13
  · exact Look14
  · exact Look15
  · exact Look16
  · exact Look17
  · exact Look18
  · exact Look19
  · exact Look20
  · exact Look21
  · exact Look22
  · exact Look23
  · exact Look24
  · exact Look25
  · exact Look26
  · exact Look27
  · exact Look28
  · exact Look29
  · exact Look30
  · exact Look31
  · exact Look32
  · exact Look33
  · exact Look34
  · exact Look35
  · exact Look36
  · exact Look37
  · exact Look38
  · exact Look39
  · exact Look40
  · exact Look41
  · exact Look42
  · exact Look43
  · exact Look44
  · exact Look45
  · exact Look46
  · exact Look47
  · exact Look48
  · exact Look49
  · exact Look50
  · exact Look51
  · exact Look52
theorem sound (g : Goal) : ∃ z ∈ pending, present z := by
  obtain ⟨z,h,t⟩ := frontier g
  exact ⟨z,List.mem_filter.mpr ⟨h,decide_eq_true fun e => settledNo e t⟩,t⟩
theorem drained : pending = [] := by decide +kernel
end Room

theorem BR.solution : ¬ Boundless.Problems.Curated.ArmstrongCodeFourThree.Goal := by
  intro g
  obtain ⟨z,h,_⟩ := Room.sound g
  rw [Room.drained] at h
  exact List.not_mem_nil h
