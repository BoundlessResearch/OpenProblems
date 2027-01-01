import Boundless.Problems.Curated.StrictMultiPhraseLz77ImprovementOnConcatenate

open DriveCurated.Batch273.DB1109

namespace CS_E_IR_0051_Proof

/-- The string `S = 0001001121102021` (length 16) and its sample concatenation
`SCS(S, 8, 4)` (three samples at offsets 0, 4, 8). -/
theorem cex_lzS : lz77Size [0,0,0,1,0,0,1,1,2,1,1,0,2,0,2,1] = 11 := by decide

theorem cex_scs : scs [0,0,0,1,0,0,1,1,2,1,1,0,2,0,2,1] 8 4 =
    [0,0,0,1,0,0,1,1, 0,0,1,1,2,1,1,0, 2,1,1,0,2,0,2,1] := by decide

theorem cex_lzT :
    lz77Size [0,0,0,1,0,0,1,1, 0,0,1,1,2,1,1,0, 2,1,1,0,2,0,2,1] = 9 := by decide

end CS_E_IR_0051_Proof

/-- A strict two-phrase LZ77 improvement: `|LZ77(SCS(S,8,4))| = 9 < 11 - 1 = |LZ77(S)| - 1`. -/
theorem BR.solution : db1109_open_problem := by
  refine ⟨[0,0,0,1,0,0,1,1,2,1,1,0,2,0,2,1], 8, 4, by decide, by decide, by decide,
    by decide, ?_⟩
  rw [CS_E_IR_0051_Proof.cex_scs, CS_E_IR_0051_Proof.cex_lzT, CS_E_IR_0051_Proof.cex_lzS]
  decide
