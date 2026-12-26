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
  have h68 := One68 zeroMask
  have h77 := One77 zeroMask
  have h70 := One70 zeroMask
  have h73 := One73 zeroMask
  have h78 := One78 zeroMask
  have h60 := One60 zeroMask
  have h62 := One62 zeroMask
  have h59 := One59 zeroMask
  have h76 := One76 zeroMask
  have h65 := One65 zeroMask
  have h67 := One67 zeroMask
  have h69 := One69 zeroMask
  have h79 := One79 zeroMask
  have h66 := One66 zeroMask
  have h72 := One72 zeroMask
  have h71 := One71 zeroMask
  have h63 := One63 zeroMask
  have h74 := One74 zeroMask
  have h61 := One61 zeroMask
  have h58 := One58 zeroMask
  have h64 := One64 zeroMask
  have h75 := One75 zeroMask
  have h2 := One2 zeroMask
  have v2 := Up2 zeroMask h2
  have h0 := One0 v2
  have v0 := Up0 v2 h0
  have h9 := One9 v0
  have v9 := Up9 v0 h9
  have h5 := One5 v9
  have v5 := Up5 v9 h5
  have h6 := One6 v5
  have v6 := Up6 v5 h6
  have h3 := One3 v6
  have v3 := Up3 v6 h3
  have h4 := One4 v3
  have v4 := Up4 v3 h4
  have h12 := One12 v4
  have v12 := Up12 v4 h12
  have h1 := One1 v12
  have v1 := Up1 v12 h1
  have h10 := One10 v1
  have v10 := Up10 v1 h10
  have h11 := One11 v10
  have v11 := Up11 v10 h11
  have h8 := One8 v11
  have v8 := Up8 v11 h8
  have h7 := One7 v8
  have v7 := Up7 v8 h7
  have h15 := One15 v7
  have v15 := Up15 v7 h15
  have h23 := One23 v15
  have v23 := Up23 v15 h23
  have h21 := One21 v23
  have v21 := Up21 v23 h21
  have h49 := One49 v21
  have v49 := Up49 v21 h49
  have h20 := One20 v49
  have v20 := Up20 v49 h20
  have h34 := One34 v20
  have v34 := Up34 v20 h34
  have h19 := One19 v34
  have v19 := Up19 v34 h19
  have h25 := One25 v19
  have v25 := Up25 v19 h25
  have h29 := One29 v25
  have v29 := Up29 v25 h29
  have h46 := One46 v29
  have v46 := Up46 v29 h46
  have h42 := One42 v46
  have v42 := Up42 v46 h42
  have h39 := One39 v42
  have v39 := Up39 v42 h39
  have h13 := One13 v39
  have v13 := Up13 v39 h13
  have h24 := One24 v13
  have v24 := Up24 v13 h24
  have h16 := One16 v24
  have v16 := Up16 v24 h16
  have h17 := One17 v16
  have v17 := Up17 v16 h17
  have h33 := One33 v17
  have v33 := Up33 v17 h33
  have h43 := One43 v33
  have v43 := Up43 v33 h43
  have h18 := One18 v43
  have v18 := Up18 v43 h18
  have h38 := One38 v18
  have v38 := Up38 v18 h38
  have h26 := One26 v38
  have v26 := Up26 v38 h26
  have h54 := One54 v26
  have v54 := Up54 v26 h54
  have h56 := One56 v54
  have v56 := Up56 v54 h56
  have h22 := One22 v56
  have v22 := Up22 v56 h22
  have h31 := One31 v22
  have v31 := Up31 v22 h31
  have h37 := One37 v31
  have v37 := Up37 v31 h37
  have h32 := One32 v37
  have v32 := Up32 v37 h32
  have h44 := One44 v32
  have v44 := Up44 v32 h44
  have h57 := One57 v44
  have v57 := Up57 v44 h57
  have h30 := One30 v57
  have v30 := Up30 v57 h30
  have h35 := One35 v30
  have v35 := Up35 v30 h35
  have h53 := One53 v35
  have v53 := Up53 v35 h53
  have h47 := One47 v53
  have v47 := Up47 v53 h47
  have h14 := One14 v47
  have v14 := Up14 v47 h14
  have h50 := One50 v14
  have v50 := Up50 v14 h50
  have h36 := One36 v50
  have v36 := Up36 v50 h36
  have h55 := One55 v36
  have v55 := Up55 v36 h55
  have h28 := One28 v55
  have v28 := Up28 v55 h28
  have h40 := One40 v28
  have v40 := Up40 v28 h40
  have h52 := One52 v40
  have v52 := Up52 v40 h52
  have h27 := One27 v52
  have v27 := Up27 v52 h27
  have h45 := One45 v27
  have v45 := Up45 v27 h45
  have h51 := One51 v45
  have v51 := Up51 v45 h51
  have h41 := One41 v51
  have v41 := Up41 v51 h41
  have h48 := One48 v41
  have v48 := Up48 v41 h48
  have h68 := One68 zeroMask
  have h77 := One77 zeroMask
  have h70 := One70 zeroMask
  have h73 := One73 zeroMask
  have h78 := One78 zeroMask
  have h60 := One60 zeroMask
  have h62 := One62 zeroMask
  have h59 := One59 zeroMask
  have h76 := One76 zeroMask
  have h65 := One65 zeroMask
  have h67 := One67 zeroMask
  have h69 := One69 zeroMask
  have h79 := One79 zeroMask
  have h66 := One66 zeroMask
  have h72 := One72 zeroMask
  have h71 := One71 zeroMask
  have h63 := One63 zeroMask
  have h74 := One74 zeroMask
  have h61 := One61 zeroMask
  have h58 := One58 zeroMask
  have h64 := One64 zeroMask
  have h75 := One75 zeroMask
  have h2 := One2 zeroMask
  have v2 := Up2 zeroMask h2
  have h0 := One0 v2
  have v0 := Up0 v2 h0
  have h9 := One9 v0
  have v9 := Up9 v0 h9
  have h5 := One5 v9
  have v5 := Up5 v9 h5
  have h6 := One6 v5
  have v6 := Up6 v5 h6
  have h3 := One3 v6
  have v3 := Up3 v6 h3
  have h4 := One4 v3
  have v4 := Up4 v3 h4
  have h12 := One12 v4
  have v12 := Up12 v4 h12
  have h1 := One1 v12
  have v1 := Up1 v12 h1
  have h10 := One10 v1
  have v10 := Up10 v1 h10
  have h11 := One11 v10
  have v11 := Up11 v10 h11
  have h8 := One8 v11
  have v8 := Up8 v11 h8
  have h7 := One7 v8
  have v7 := Up7 v8 h7
  have h15 := One15 v7
  have v15 := Up15 v7 h15
  have h23 := One23 v15
  have v23 := Up23 v15 h23
  have h21 := One21 v23
  have v21 := Up21 v23 h21
  have h49 := One49 v21
  have v49 := Up49 v21 h49
  have h20 := One20 v49
  have v20 := Up20 v49 h20
  have h34 := One34 v20
  have v34 := Up34 v20 h34
  have h19 := One19 v34
  have v19 := Up19 v34 h19
  have h25 := One25 v19
  have v25 := Up25 v19 h25
  have h29 := One29 v25
  have v29 := Up29 v25 h29
  have h46 := One46 v29
  have v46 := Up46 v29 h46
  have h42 := One42 v46
  have v42 := Up42 v46 h42
  have h39 := One39 v42
  have v39 := Up39 v42 h39
  have h13 := One13 v39
  have v13 := Up13 v39 h13
  have h24 := One24 v13
  have v24 := Up24 v13 h24
  have h16 := One16 v24
  have v16 := Up16 v24 h16
  have h17 := One17 v16
  have v17 := Up17 v16 h17
  have h33 := One33 v17
  have v33 := Up33 v17 h33
  have h43 := One43 v33
  have v43 := Up43 v33 h43
  have h18 := One18 v43
  have v18 := Up18 v43 h18
  have h38 := One38 v18
  have v38 := Up38 v18 h38
  have h26 := One26 v38
  have v26 := Up26 v38 h26
  have h54 := One54 v26
  have v54 := Up54 v26 h54
  have h56 := One56 v54
  have v56 := Up56 v54 h56
  have h22 := One22 v56
  have v22 := Up22 v56 h22
  have h31 := One31 v22
  have v31 := Up31 v22 h31
  have h37 := One37 v31
  have v37 := Up37 v31 h37
  have h32 := One32 v37
  have v32 := Up32 v37 h32
  have h44 := One44 v32
  have v44 := Up44 v32 h44
  have h57 := One57 v44
  have v57 := Up57 v44 h57
  have h30 := One30 v57
  have v30 := Up30 v57 h30
  have h35 := One35 v30
  have v35 := Up35 v30 h35
  have h53 := One53 v35
  have v53 := Up53 v35 h53
  have h47 := One47 v53
  have v47 := Up47 v53 h47
  have h14 := One14 v47
  have v14 := Up14 v47 h14
  have h50 := One50 v14
  have v50 := Up50 v14 h50
  have h36 := One36 v50
  have v36 := Up36 v50 h36
  have h55 := One55 v36
  have v55 := Up55 v36 h55
  have h28 := One28 v55
  have v28 := Up28 v55 h28
  have h40 := One40 v28
  have v40 := Up40 v28 h40
  have h52 := One52 v40
  have v52 := Up52 v40 h52
  have h27 := One27 v52
  have v27 := Up27 v52 h27
  have h45 := One45 v27
  have v45 := Up45 v27 h45
  have h51 := One51 v45
  have v51 := Up51 v45 h51
  have h41 := One41 v51
  have v41 := Up41 v51 h41
  have h48 := One48 v41
  have v48 := Up48 v41 h48
  simp only [ruled,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55
  · exact h56
  · exact h57
  · exact h58
  · exact h59
  · exact h60
  · exact h61
  · exact h62
  · exact h63
  · exact h64
  · exact h65
  · exact h66
  · exact h67
  · exact h68
  · exact h69
  · exact h70
  · exact h71
  · exact h72
  · exact h73
  · exact h74
  · exact h75
  · exact h76
  · exact h77
  · exact h78
  · exact h79
end Quota

theorem BR.solution : ¬ Boundless.Problems.Curated.ArmstrongCodeFourThree.Goal := by
  intro g
  obtain ⟨z,k,t⟩ := Quota.coverAll g
  exact Quota.allNo (Quota.contains z k) t
