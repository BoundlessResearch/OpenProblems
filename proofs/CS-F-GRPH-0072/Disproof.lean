import Boundless.Problems.Curated.AckConjecture
import Mathlib.Tactic

namespace AckDisproof

open Classical
open SimpleGraph Boundless.Problems.Curated.AckConjecture

def rowMasks : List Nat := [
  2235677450899378, 4469100081065161, 141699841692688, 1319826628482962,
  2579589578957037, 4130315476566737, 1057000981728818, 996040442109755,
  1302392307939977, 906028198430185, 3357941915654863, 3431541563733443,
  4434330260606348, 4502500115745042, 1178676469170560, 371649086116,
  4407569272047065, 3106118882592237, 4112585889679122, 3105569200211951,
  4501433890376076, 4157076465126020, 854340600417067, 4502871764831158,
  1055563107273736, 933855412358434, 2234239576444296, 35734176829633,
  2579632603861455, 35184494449347, 18004589942018, 1320376310863248,
  141150159312402, 2969643597338195, 4148320066508755, 531064385378322,
  3359557823404115, 529998160009356, 3358491598035149, 408290465094054,
  3413536973791425, 3519502638654480, 17961565037600, 1319783603578544,
  4095151569136137, 4373843239071547, 2252865094562883, 2597594168899055,
  3554687133103827, 53146059486947, 346365569104171, 549025950415922
]

def prefixMasks : List Nat := [
  4018, 11465, 5136, 6034, 8429, 721, 3634, 7995,
  14985, 1513, 6863, 13763, 3468, 2322, 384, 676,
  1497, 1517, 1810, 2031, 2444, 2692, 2859, 2998,
  3080, 3362, 3464, 4289, 4559, 4803, 5378, 5520,
  5650, 5715, 6099, 6162, 6227, 6284, 6349, 6566,
  8385, 9232, 9248, 9904, 10761, 12091, 13379, 13807,
  14035, 14051, 14635, 15410
]

def dRows : List (List Int) := [
  [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, -12, -3, -3, -3, 0, 0, -3, 0, 0, 9, 6, 6, -3, 3, -3, -6, -3, 9, 6, 6, 3, 9, 3, -6, -9, -6, -12, -6, -3, -3, 0, -3, 0, 0],
  [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 5, -1, -5, -1, -3, -5, 0, -4, 1, -2, 1, 3, 4, 3, -2, 0, 0, -2, -2, 5, 3, 2, 0, -1, 2, -1, -6, -4, -5, -1, 0, -2, 2, -3, -1, -1],
  [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -3, 0, 0, -3, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, -3, -3, 0, 0, 0, 0, 0, 3],
  [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 4, 2, 0, -2, 0, -1, 1, -2, 1, -3, 1, 0, 1, 0, 3, 1, 1, -1, -3, -1, -3, -4, -1, 2, 0, 2, 1, 2, 0, 1, 2, 0, -1, -1],
  [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 1, 0, -1, 0, 1, -1, -1, -1, 0, 2, 0, -1, 0, 0, -1, -1, 1, 0, 1, 0, 1, 1, 1, 0, 1, -1, 1, 0, 2, 1, 0, 1, 1],
  [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 2, 0, 1, -1, -1, -1, 0, -1, 0, -1, 0, 0, 2, 2, -2, 0, -2, 0, -2, 1, 1, 0, 1, 2, 1, 0, -1, 1, 0, -2, -2],
  [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, -3, 3, -6, 0, 12, 3, 3, 6, 0, 3, 3, 3, 0, -9, -9, -6, 3, -3, 3, 6, 3, -9, -6, -6, -3, -6, -3, 6, 12, 9, 12, 6, 3, 3, 0, 6, 0, 3],
  [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, -2, 4, 1, -4, 1, -3, -4, 3, -2, -1, -1, -1, 3, 5, 3, -1, 0, 0, -1, -1, 4, 3, 1, 0, 1, 1, -2, -6, -5, -4, 1, 0, -1, 1, -3, 1, -2],
  [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2, -4, -1, 4, -1, 3, 4, 0, 2, 1, 1, 1, -3, -5, -3, 1, 0, 0, 1, 1, -4, -3, -1, 0, -1, -1, 2, 6, 5, 7, 2, 0, 1, -1, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, -2, 1, 5, 1, 3, 2, 0, 1, 2, 2, 2, -3, -4, -3, 2, 0, 0, 2, 2, -5, -3, -2, 0, -2, -2, 1, 6, 4, 5, 1, 0, 2, -2, 3, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, -3, -3, -3, -3, -3, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, -2, 1, 2, 1, 0, 2, 0, 1, -1, 2, -1, 0, -1, 0, 2, 0, 0, 2, 2, -2, 0, -2, 0, 1, 1, 1, 3, 1, 2, 1, 3, 2, 1, 3, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, -1, 2, 4, 2, 3, 4, 0, 2, 1, 1, 1, -3, -2, -3, 1, 0, 0, 1, 1, -4, -3, -1, 0, -1, -1, 2, 3, 2, 4, 2, 0, 1, -1, 0, -1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, -1, -1, -1, 4, -1, 3, 1, 0, 2, 1, 1, 1, -3, -2, -3, 1, 0, 0, 1, 1, -1, 0, -1, 0, -1, -1, 2, 3, 2, 4, 2, 0, 1, -1, 0, 2, 2]
]

def edgeBool (i j : Fin 52) : Bool :=
  (rowMasks.getD i.val 0).testBit j.val

def adjInt (i j : Fin 52) : Int :=
  if edgeBool i j then 1 else 0

def dEntry (k : Fin 14) (j : Fin 52) : Int :=
  (dRows.getD k.val []).getD j.val 0

def cast14 (k : Fin 14) : Fin 52 :=
  ⟨k.val, by omega⟩

def sum14 {α : Type*} [Add α] (f : Fin 14 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13

lemma edgeBool_symm : ∀ i j : Fin 52, edgeBool i j = edgeBool j i := by decide

lemma edgeBool_loopless : ∀ i : Fin 52, edgeBool i i = false := by decide

def G550 : SimpleGraph (Fin 52) where
  Adj i j := edgeBool i j = true
  symm := ⟨fun i j h => by rw [edgeBool_symm]; exact h⟩
  loopless := ⟨fun i h => by rw [edgeBool_loopless] at h; exact Bool.false_ne_true h⟩

lemma G550_edgeSet_nonempty : G550.edgeSet.Nonempty := by
  refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  change edgeBool ⟨0, by omega⟩ ⟨1, by omega⟩ = true
  decide

lemma adjMatrix_eq_adjInt (i j : Fin 52) :
    G550.adjMatrix ℝ i j = (adjInt i j : ℝ) := by
  rw [SimpleGraph.adjMatrix_apply]
  simp only [adjInt]
  by_cases h : edgeBool i j = true
  · have h' : G550.Adj i j := h
    simp [h, h']
  · have h' : ¬ G550.Adj i j := h
    simp [h, h']

lemma recon_int : ∀ i j : Fin 52,
    3 * adjInt i j = sum14 (fun k => adjInt i (cast14 k) * dEntry k j) := by
  decide

lemma sum14_intCast (f : Fin 14 → Int) :
    ((sum14 f : Int) : ℝ) = sum14 (fun k => (f k : ℝ)) := by
  simp [sum14]

lemma recon_row (i j : Fin 52) :
    3 * G550.adjMatrix ℝ i j =
      sum14 (fun k => G550.adjMatrix ℝ i (cast14 k) * (dEntry k j : ℝ)) := by
  have h := congrArg (fun z : Int => (z : ℝ)) (recon_int i j)
  rw [Int.cast_mul, Int.cast_ofNat, sum14_intCast] at h
  simp only [Int.cast_mul] at h
  simp only [adjMatrix_eq_adjInt]
  exact h

lemma recon_span {y : Fin 52 → ℝ}
    (hy : y ∈ Submodule.span ℝ (Set.range (G550.adjMatrix ℝ))) :
    ∀ j : Fin 52, 3 * y j = sum14 (fun k => y (cast14 k) * (dEntry k j : ℝ)) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact recon_row i
  | zero =>
    intro j
    simp [sum14]
  | add x z _ _ hx hz =>
    intro j
    have h1 := hx j
    have h2 := hz j
    simp only [Pi.add_apply, sum14] at h1 h2 ⊢
    linarith
  | smul c x _ hx =>
    intro j
    have h1 := hx j
    calc 3 * (c • x) j = c * (3 * x j) := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = c * sum14 (fun k => x (cast14 k) * (dEntry k j : ℝ)) := by rw [h1]
      _ = sum14 (fun k => (c • x) (cast14 k) * (dEntry k j : ℝ)) := by
        simp only [Pi.smul_apply, smul_eq_mul, sum14]; ring

lemma prefixMasks_match : ∀ (i : Fin 52) (k : Fin 14),
    edgeBool i (cast14 k) = (prefixMasks.getD i.val 0).testBit k.val := by
  decide

def partialSum (k s : Nat) (j : Fin 52) : Int :=
  sum14 (fun m => if m.val < k then (if s.testBit m.val then dEntry m j else 0) else 0)

def remMin (k : Nat) (j : Fin 52) : Int :=
  sum14 (fun m => if k ≤ m.val then min (dEntry m j) 0 else 0)

def remMax (k : Nat) (j : Fin 52) : Int :=
  sum14 (fun m => if k ≤ m.val then max (dEntry m j) 0 else 0)

inductive CertTree where
  | p (j : Fin 52)
  | a (idx : Nat)
  | b (t0 t1 : CertTree)

def checkTree : Nat → Nat → CertTree → Bool
  | k, s, .p j =>
    let ps := partialSum k s j
    let lo := ps + remMin k j
    let hi := ps + remMax k j
    decide (hi < 0 ∨ lo > 3 ∨ (0 < lo ∧ hi < 3))
  | k, s, .a idx =>
    decide (k = 14) &&
      (if idx = 0 then decide (s = 0)
       else decide (idx ≤ 52 ∧ s = prefixMasks.getD (idx - 1) 0))
  | k, s, .b t0 t1 =>
    decide (k < 14) && checkTree (k + 1) s t0 && checkTree (k + 1) (s + 2 ^ k) t1

def certTree : CertTree :=
  (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.a 0) (.p 15)) (.p 15)) (.p 16)) (.b (.b
  (.p 41) (.p 15)) (.p 16))) (.p 16)) (.p 16)) (.b (.b (.b (.b (.p 43) (.p 37)) (.p 43)) (.b (.p 35)
  (.b (.p 40) (.b (.p 41) (.p 15))))) (.b (.b (.b (.b (.b (.a 15) (.p 15)) (.p 15)) (.p 16)) (.b (.b
  (.p 41) (.p 15)) (.p 16))) (.p 16)))) (.p 14)) (.b (.b (.b (.b (.b (.p 28) (.b (.b (.b (.p 15) (.a
  43)) (.p 21)) (.p 16))) (.p 16)) (.p 16)) (.b (.b (.p 51) (.b (.p 35) (.b (.p 51) (.p 33)))) (.b
  (.b (.p 28) (.b (.b (.b (.p 15) (.p 44)) (.p 21)) (.p 16))) (.p 16)))) (.p 14))) (.b (.b (.b (.b
  (.b (.b (.b (.b (.b (.p 15) (.p 27)) (.p 27)) (.p 16)) (.b (.b (.b (.p 15) (.a 42)) (.b (.a 3) (.p
  15))) (.p 16))) (.p 16)) (.p 16)) (.b (.b (.b (.b (.p 49) (.p 24)) (.p 28)) (.b (.b (.b (.p 21)
  (.p 15)) (.p 35)) (.b (.b (.p 21) (.p 15)) (.p 47)))) (.b (.b (.p 45) (.b (.b (.p 50) (.b (.a 32)
  (.p 15))) (.p 16))) (.p 16)))) (.p 14)) (.b (.b (.b (.b (.b (.p 35) (.b (.b (.p 15) (.p 21)) (.p
  24))) (.p 35)) (.p 16)) (.b (.b (.p 24) (.b (.p 35) (.b (.b (.b (.p 15) (.a 44)) (.p 17)) (.p
  17)))) (.b (.b (.p 35) (.b (.b (.p 15) (.p 21)) (.p 24))) (.p 35)))) (.p 14)))) (.b (.b (.b (.b
  (.b (.b (.b (.p 18) (.b (.p 39) (.b (.b (.a 25) (.p 15)) (.p 15)))) (.p 18)) (.p 16)) (.b (.b (.b
  (.p 38) (.p 28)) (.p 39)) (.b (.b (.p 18) (.b (.p 39) (.b (.b (.a 27) (.p 15)) (.p 15)))) (.p
  18)))) (.p 14)) (.p 39)) (.b (.b (.b (.b (.b (.b (.p 27) (.b (.p 25) (.p 47))) (.p 18)) (.p 16))
  (.b (.b (.b (.p 38) (.p 28)) (.p 19)) (.b (.b (.p 27) (.b (.p 25) (.p 45))) (.p 18)))) (.p 14))
  (.b (.b (.p 39) (.b (.p 19) (.p 39))) (.p 14))))) (.b (.b (.b (.b (.b (.p 22) (.b (.b (.b (.b (.p
  43) (.b (.p 15) (.b (.p 15) (.p 29)))) (.p 36)) (.b (.b (.p 40) (.b (.b (.a 22) (.p 15)) (.p 15)))
  (.p 38))) (.b (.b (.b (.p 19) (.p 16)) (.p 38)) (.p 16)))) (.p 14)) (.b (.b (.p 22) (.b (.b (.b
  (.b (.p 49) (.p 24)) (.p 36)) (.b (.b (.b (.b (.a 16) (.p 15)) (.p 15)) (.p 28)) (.p 38))) (.b (.b
  (.p 28) (.p 38)) (.p 16)))) (.p 14))) (.b (.b (.b (.p 22) (.b (.b (.b (.b (.p 49) (.p 24)) (.p
  18)) (.b (.b (.b (.p 21) (.p 15)) (.p 47)) (.p 38))) (.b (.b (.b (.b (.p 19) (.p 29)) (.p 16)) (.p
  38)) (.p 16)))) (.p 14)) (.b (.b (.p 22) (.b (.b (.p 24) (.b (.b (.b (.b (.p 15) (.p 29)) (.p 17))
  (.p 17)) (.p 38))) (.b (.b (.b (.b (.p 15) (.p 21)) (.p 24)) (.p 38)) (.b (.p 28) (.p 38))))) (.p
  14)))) (.b (.b (.b (.b (.p 22) (.b (.b (.b (.b (.p 15) (.b (.p 15) (.b (.a 38) (.p 15)))) (.p 28))
  (.p 40)) (.b (.b (.b (.p 39) (.b (.b (.a 21) (.p 15)) (.p 15))) (.b (.p 40) (.b (.b (.a 13) (.p
  15)) (.p 15)))) (.p 40)))) (.p 14)) (.b (.b (.p 22) (.b (.b (.b (.p 39) (.b (.p 16) (.p 33))) (.p
  33)) (.b (.b (.p 39) (.b (.p 25) (.p 33))) (.p 18)))) (.p 14))) (.b (.b (.b (.p 22) (.b (.b (.b
  (.b (.p 16) (.p 47)) (.p 28)) (.p 47)) (.b (.b (.b (.p 25) (.p 41)) (.b (.p 25) (.p 47))) (.p
  40)))) (.p 14)) (.b (.b (.p 22) (.b (.b (.p 16) (.b (.p 39) (.b (.p 16) (.p 33)))) (.b (.b (.p 39)
  (.b (.p 25) (.p 33))) (.p 18)))) (.p 14)))))) (.b (.b (.b (.b (.b (.b (.b (.b (.p 15) (.b (.p 39)
  (.b (.p 15) (.b (.p 15) (.p 35))))) (.b (.b (.p 28) (.b (.b (.p 15) (.b (.a 31) (.p 15))) (.p
  16))) (.p 16))) (.b (.p 15) (.b (.p 15) (.b (.p 39) (.b (.p 15) (.b (.p 15) (.p 35))))))) (.p 14))
  (.b (.b (.b (.b (.b (.p 39) (.p 43)) (.p 39)) (.b (.b (.p 28) (.b (.p 39) (.b (.b (.a 26) (.p 15))
  (.p 15)))) (.p 28))) (.b (.p 15) (.b (.b (.p 39) (.p 43)) (.p 39)))) (.p 14))) (.b (.b (.b (.b (.b
  (.b (.b (.p 15) (.b (.p 15) (.b (.a 36) (.p 15)))) (.p 28)) (.b (.p 39) (.b (.b (.p 15) (.b (.a
  33) (.p 15))) (.p 47)))) (.b (.b (.b (.p 39) (.b (.b (.a 14) (.p 15)) (.p 15))) (.b (.b (.p 15)
  (.b (.p 15) (.p 20))) (.b (.b (.p 18) (.p 15)) (.p 15)))) (.b (.p 27) (.b (.b (.b (.a 19) (.p 15))
  (.p 15)) (.p 16))))) (.b (.p 15) (.b (.b (.b (.p 15) (.p 45)) (.p 28)) (.b (.p 39) (.b (.b (.p 15)
  (.b (.a 4) (.p 15))) (.p 47)))))) (.p 14)) (.b (.b (.b (.b (.b (.p 39) (.b (.p 16) (.b (.p 15) (.b
  (.p 15) (.a 52))))) (.b (.p 35) (.b (.p 39) (.b (.b (.a 7) (.p 15)) (.p 15))))) (.b (.b (.p 39)
  (.b (.p 25) (.b (.b (.p 15) (.p 44)) (.p 21)))) (.p 28))) (.b (.p 16) (.b (.b (.p 39) (.b (.p 16)
  (.b (.p 15) (.p 45)))) (.b (.p 35) (.b (.p 39) (.b (.b (.a 1) (.p 15)) (.p 15))))))) (.p 14))))
  (.b (.b (.b (.b (.p 39) (.p 15)) (.p 14)) (.p 39)) (.b (.b (.b (.b (.b (.p 15) (.p 39)) (.p 39))
  (.b (.p 15) (.b (.p 15) (.p 39)))) (.p 14)) (.p 39)))) (.b (.b (.b (.b (.b (.p 22) (.b (.p 15) (.b
  (.p 15) (.b (.b (.p 15) (.p 28)) (.p 38))))) (.p 14)) (.b (.b (.p 22) (.b (.p 15) (.b (.b (.b (.p
  15) (.b (.p 15) (.b (.a 40) (.p 15)))) (.p 36)) (.b (.p 28) (.p 38))))) (.p 14))) (.b (.b (.b (.p
  22) (.b (.p 15) (.b (.b (.b (.p 15) (.b (.p 15) (.b (.p 18) (.p 15)))) (.p 18)) (.b (.b (.b (.p
  15) (.p 29)) (.p 47)) (.p 38))))) (.p 14)) (.b (.b (.p 22) (.b (.p 16) (.b (.b (.b (.p 16) (.b (.p
  15) (.p 41))) (.p 36)) (.b (.b (.p 39) (.b (.b (.a 24) (.p 15)) (.p 15))) (.p 38))))) (.p 14))))
  (.b (.b (.b (.b (.p 22) (.p 15)) (.p 14)) (.b (.b (.p 22) (.b (.p 15) (.b (.p 15) (.p 39)))) (.p
  14))) (.b (.b (.b (.p 22) (.b (.p 15) (.b (.p 15) (.b (.p 39) (.b (.p 15) (.p 47)))))) (.p 14))
  (.b (.b (.p 22) (.b (.p 15) (.b (.p 16) (.p 39)))) (.p 14))))))) (.b (.b (.b (.b (.b (.b (.p 32)
  (.b (.p 16) (.b (.b (.b (.b (.b (.b (.p 15) (.a 41)) (.b (.a 28) (.p 15))) (.p 16)) (.p 39)) (.p
  16)) (.p 16)))) (.b (.p 32) (.b (.p 16) (.b (.b (.b (.p 37) (.b (.b (.p 15) (.p 21)) (.p 24))) (.b
  (.p 28) (.b (.b (.p 41) (.p 15)) (.p 16)))) (.p 16))))) (.b (.b (.p 32) (.b (.p 16) (.b (.b (.b
  (.b (.b (.p 15) (.p 23)) (.p 24)) (.p 39)) (.b (.b (.b (.b (.a 6) (.p 15)) (.p 15)) (.p 16)) (.p
  39))) (.p 16)))) (.b (.p 32) (.b (.p 15) (.b (.b (.p 24) (.p 23)) (.p 15)))))) (.b (.b (.b (.b (.b
  (.b (.p 33) (.b (.b (.p 33) (.b (.b (.p 15) (.a 45)) (.p 35))) (.p 39))) (.b (.b (.b (.p 33) (.p
  16)) (.p 39)) (.p 16))) (.b (.b (.p 16) (.b (.b (.p 16) (.b (.p 15) (.b (.p 15) (.a 9)))) (.p
  28))) (.b (.p 33) (.b (.b (.p 33) (.b (.p 50) (.p 35))) (.p 39))))) (.b (.p 16) (.b (.b (.b (.p
  38) (.b (.b (.p 21) (.p 15)) (.b (.b (.p 15) (.a 2)) (.p 19)))) (.p 40)) (.p 16)))) (.b (.b (.b
  (.b (.p 24) (.b (.b (.p 46) (.p 34)) (.b (.p 41) (.p 34)))) (.b (.b (.b (.p 46) (.p 24)) (.b (.p
  46) (.p 24))) (.b (.p 28) (.b (.p 46) (.p 16))))) (.b (.p 16) (.b (.p 24) (.b (.b (.p 46) (.p 34))
  (.b (.p 41) (.p 34)))))) (.b (.b (.b (.b (.p 18) (.b (.p 50) (.p 16))) (.p 16)) (.p 15)) (.b (.b
  (.b (.p 37) (.b (.b (.p 42) (.p 19)) (.p 19))) (.p 18)) (.b (.b (.p 18) (.b (.b (.b (.a 10) (.p
  15)) (.p 15)) (.p 16))) (.p 16)))))) (.b (.b (.b (.b (.b (.p 24) (.b (.b (.p 33) (.p 47)) (.p
  39))) (.b (.p 33) (.b (.p 36) (.p 39)))) (.b (.p 16) (.b (.p 24) (.b (.b (.p 33) (.p 47)) (.p
  39))))) (.b (.b (.b (.b (.p 27) (.b (.b (.b (.p 44) (.p 15)) (.p 15)) (.p 16))) (.p 16)) (.p 15))
  (.b (.b (.b (.p 38) (.b (.p 28) (.p 19))) (.p 19)) (.b (.b (.p 27) (.b (.b (.b (.a 17) (.p 15))
  (.p 15)) (.p 16))) (.p 16))))) (.b (.b (.b (.b (.p 24) (.b (.b (.p 46) (.p 24)) (.b (.p 46) (.p
  24)))) (.b (.p 24) (.p 23))) (.b (.p 16) (.b (.p 24) (.b (.b (.p 46) (.p 24)) (.b (.p 46) (.p
  24)))))) (.b (.p 23) (.b (.p 19) (.p 23))))))) (.b (.b (.b (.b (.p 19) (.b (.p 16) (.b (.b (.p 39)
  (.p 16)) (.p 16)))) (.b (.p 31) (.b (.p 16) (.b (.b (.b (.b (.b (.p 15) (.p 21)) (.p 24)) (.p 36))
  (.b (.p 28) (.p 38))) (.p 16))))) (.b (.b (.p 31) (.p 51)) (.b (.p 31) (.b (.p 15) (.b (.b (.p 24)
  (.p 23)) (.p 15)))))) (.b (.b (.b (.p 31) (.b (.p 16) (.b (.b (.b (.b (.b (.p 21) (.p 15)) (.b (.p
  51) (.b (.a 39) (.p 15)))) (.p 39)) (.p 40)) (.p 16)))) (.b (.p 31) (.b (.p 22) (.b (.b (.b (.b
  (.b (.b (.p 15) (.a 5)) (.p 50)) (.p 33)) (.b (.b (.p 35) (.p 50)) (.p 33))) (.p 33)) (.b (.b (.p
  28) (.b (.b (.b (.a 18) (.p 15)) (.p 15)) (.p 16))) (.p 16)))))) (.b (.b (.p 31) (.b (.p 22) (.b
  (.b (.b (.b (.b (.p 21) (.b (.p 44) (.p 15))) (.p 47)) (.p 39)) (.p 47)) (.p 51)))) (.b (.p 31)
  (.b (.p 22) (.b (.b (.b (.b (.b (.p 15) (.p 23)) (.p 24)) (.b (.b (.p 15) (.p 23)) (.p 24))) (.b
  (.p 43) (.b (.b (.b (.p 44) (.p 15)) (.p 15)) (.p 23)))) (.p 23)))))))) (.b (.b (.b (.b (.b (.p
  32) (.b (.b (.b (.b (.b (.b (.p 15) (.p 28)) (.b (.b (.p 18) (.p 15)) (.p 15))) (.b (.b (.p 15)
  (.b (.p 15) (.a 47))) (.p 39))) (.b (.p 28) (.b (.b (.p 41) (.p 15)) (.p 16)))) (.p 16)) (.b (.b
  (.p 43) (.b (.b (.b (.p 15) (.b (.a 30) (.p 15))) (.p 25)) (.b (.p 41) (.p 25)))) (.b (.b (.b (.b
  (.p 15) (.p 28)) (.b (.b (.p 18) (.p 15)) (.p 15))) (.b (.b (.p 15) (.b (.p 15) (.a 12))) (.p
  39))) (.b (.p 28) (.b (.b (.p 41) (.p 15)) (.p 16))))))) (.b (.p 32) (.b (.b (.b (.b (.b (.p 30)
  (.p 28)) (.b (.p 30) (.b (.p 36) (.p 21)))) (.p 28)) (.p 16)) (.b (.b (.b (.b (.p 16) (.p 37)) (.p
  36)) (.b (.p 37) (.b (.b (.p 15) (.b (.p 15) (.a 50))) (.b (.p 36) (.p 15))))) (.b (.b (.b (.p 30)
  (.p 28)) (.b (.p 30) (.b (.p 36) (.p 21)))) (.p 28)))))) (.b (.b (.p 32) (.b (.b (.b (.b (.b (.p
  30) (.b (.p 51) (.b (.a 37) (.p 15)))) (.p 39)) (.b (.p 28) (.b (.b (.p 51) (.b (.a 34) (.p 15)))
  (.p 16)))) (.p 16)) (.b (.b (.b (.b (.p 16) (.b (.p 15) (.p 45))) (.p 18)) (.b (.b (.b (.p 15) (.p
  45)) (.b (.p 21) (.p 15))) (.b (.b (.p 15) (.b (.p 15) (.a 49))) (.p 39)))) (.b (.b (.b (.p 30)
  (.p 45)) (.p 39)) (.b (.p 28) (.b (.b (.p 50) (.b (.a 35) (.p 15))) (.p 16))))))) (.b (.p 32) (.b
  (.b (.b (.b (.b (.p 30) (.p 37)) (.b (.p 30) (.b (.p 15) (.p 21)))) (.b (.p 28) (.b (.b (.p 15)
  (.p 21)) (.p 49)))) (.b (.b (.p 28) (.b (.p 30) (.p 16))) (.p 16))) (.b (.b (.p 16) (.b (.b (.p
  16) (.p 37)) (.b (.p 16) (.b (.p 36) (.p 17))))) (.b (.b (.p 45) (.b (.p 30) (.b (.p 15) (.p
  21)))) (.b (.p 28) (.b (.b (.p 15) (.p 21)) (.p 49))))))))) (.b (.b (.b (.b (.b (.p 15) (.b (.p
  33) (.p 26))) (.p 15)) (.b (.b (.b (.b (.p 38) (.b (.b (.p 15) (.p 50)) (.b (.p 15) (.b (.p 15)
  (.p 18))))) (.b (.p 18) (.b (.p 24) (.p 49)))) (.b (.b (.p 27) (.b (.p 17) (.p 16))) (.p 16))) (.b
  (.b (.p 15) (.b (.p 38) (.b (.p 15) (.b (.p 15) (.p 19))))) (.b (.b (.p 38) (.b (.b (.p 15) (.b
  (.p 42) (.p 15))) (.b (.p 15) (.p 45)))) (.b (.p 18) (.b (.p 24) (.p 49))))))) (.b (.b (.b (.p 16)
  (.b (.b (.b (.p 16) (.b (.p 15) (.b (.p 15) (.a 51)))) (.p 42)) (.b (.b (.p 26) (.b (.b (.a 23)
  (.p 15)) (.p 15))) (.b (.p 26) (.b (.p 41) (.p 15)))))) (.p 16)) (.b (.b (.b (.p 50) (.p 39)) (.p
  28)) (.b (.b (.p 16) (.p 39)) (.b (.b (.p 37) (.b (.p 39) (.p 48))) (.p 39)))))) (.b (.b (.p 33)
  (.b (.b (.b (.b (.p 38) (.b (.b (.p 15) (.b (.p 15) (.p 27))) (.p 48))) (.b (.p 27) (.b (.b (.p
  21) (.p 15)) (.p 43)))) (.p 43)) (.b (.b (.p 16) (.b (.p 38) (.b (.p 16) (.p 19)))) (.b (.b (.p
  38) (.b (.b (.p 15) (.p 45)) (.p 48))) (.b (.p 27) (.b (.b (.p 21) (.p 15)) (.p 43))))))) (.b (.b
  (.b (.p 16) (.b (.p 16) (.b (.b (.p 16) (.p 43)) (.b (.p 16) (.b (.b (.p 15) (.a 46)) (.b (.a 8)
  (.p 15))))))) (.p 16)) (.b (.b (.b (.p 48) (.p 39)) (.p 43)) (.b (.p 16) (.b (.p 48) (.p
  39)))))))) (.b (.b (.b (.b (.p 18) (.b (.p 22) (.b (.b (.p 18) (.b (.b (.b (.p 15) (.b (.p 18) (.p
  15))) (.p 25)) (.p 36))) (.p 51)))) (.b (.p 19) (.b (.p 22) (.b (.b (.p 36) (.b (.b (.b (.p 15)
  (.p 28)) (.b (.p 36) (.p 15))) (.p 36))) (.b (.b (.b (.p 19) (.p 28)) (.p 36)) (.p 28)))))) (.b
  (.b (.p 18) (.b (.p 22) (.b (.b (.p 18) (.p 51)) (.p 51)))) (.b (.p 31) (.b (.p 22) (.b (.b (.p
  16) (.b (.b (.p 16) (.b (.p 36) (.p 17))) (.p 36))) (.b (.b (.b (.p 30) (.p 51)) (.p 36)) (.p
  51))))))) (.b (.b (.b (.p 31) (.b (.p 22) (.b (.b (.p 15) (.b (.b (.p 15) (.b (.p 15) (.b (.a 11)
  (.p 15)))) (.b (.p 15) (.b (.p 15) (.b (.p 44) (.p 15)))))) (.b (.b (.b (.b (.p 15) (.b (.a 29)
  (.p 15))) (.p 51)) (.b (.p 35) (.p 51))) (.p 51))))) (.b (.p 31) (.b (.p 22) (.b (.b (.p 16) (.b
  (.p 39) (.b (.p 16) (.p 33)))) (.b (.b (.b (.p 39) (.p 48)) (.b (.b (.p 15) (.b (.p 15) (.a 48)))
  (.p 48))) (.b (.p 28) (.b (.b (.b (.a 20) (.p 15)) (.p 15)) (.p 28)))))))) (.b (.b (.p 31) (.b (.p
  22) (.b (.b (.p 16) (.b (.b (.p 16) (.p 47)) (.b (.p 16) (.p 47)))) (.p 51)))) (.b (.p 31) (.b (.p
  22) (.b (.p 16) (.b (.p 48) (.p 43)))))))))))

lemma certTree_ok : checkTree 0 0 certTree = true := by decide

lemma sum14_le_sum14 {f g : Fin 14 → ℝ} (h : ∀ m, f m ≤ g m) :
    sum14 f ≤ sum14 g := by
  simp only [sum14]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
  have h12 := h 12; have h13 := h 13
  linarith

lemma sum14_add (f g : Fin 14 → ℝ) :
    sum14 f + sum14 g = sum14 (fun m => f m + g m) := by
  simp only [sum14]
  ring

lemma term_bounds {y : Fin 52 → ℝ} (hyBool : ∀ j, y j = 0 ∨ y j = 1)
    {k s : Nat} (hMatch : ∀ m : Fin 14, m.val < k → y (cast14 m) = if s.testBit m.val then 1 else 0)
    (j : Fin 52) (m : Fin 14) :
    (((if m.val < k then (if s.testBit m.val then dEntry m j else 0) else 0) : Int) : ℝ) +
      (((if k ≤ m.val then min (dEntry m j) 0 else 0) : Int) : ℝ) ≤
      y (cast14 m) * (dEntry m j : ℝ) ∧
    y (cast14 m) * (dEntry m j : ℝ) ≤
      (((if m.val < k then (if s.testBit m.val then dEntry m j else 0) else 0) : Int) : ℝ) +
      (((if k ≤ m.val then max (dEntry m j) 0 else 0) : Int) : ℝ) := by
  by_cases hmk : m.val < k
  · have hnk : ¬ (k ≤ m.val) := by omega
    rw [hMatch m hmk]
    simp only [hmk, hnk, ↓reduceIte, Int.cast_zero, add_zero]
    cases htb : s.testBit m.val <;> simp
  · have hge : k ≤ m.val := by omega
    simp only [hmk, hge, ↓reduceIte, Int.cast_zero, zero_add]
    rcases hyBool (cast14 m) with h0 | h1
    · rw [h0, zero_mul]
      constructor
      · exact_mod_cast Int.min_le_right (dEntry m j) 0
      · exact_mod_cast Int.le_max_right (dEntry m j) 0
    · rw [h1, one_mul]
      constructor
      · exact_mod_cast Int.min_le_left (dEntry m j) 0
      · exact_mod_cast Int.le_max_left (dEntry m j) 0

lemma testBit_add_pow2 (s k m : Nat) (_hs : s < 2 ^ k) (hmk : m < k) :
    (s + 2 ^ k).testBit m = s.testBit m := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k = 2 ^ m * (2 * 2 ^ (k - m - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [hpow, Nat.add_mul_div_left _ _ hpos]
  have hmod : (s / 2 ^ m + 2 * 2 ^ (k - m - 1)) % 2 = (s / 2 ^ m) % 2 := by omega
  simp [hmod]

lemma testBit_add_pow2_self (s k : Nat) (hs : s < 2 ^ k) :
    (s + 2 ^ k).testBit k = true := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : (s + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hs]
  rw [hdiv]
  decide

lemma checkTree_sound (t : CertTree) :
    ∀ (k s : Nat), s < 2 ^ k →
      checkTree k s t = true →
      ∀ (y : Fin 52 → ℝ),
        (∀ j, y j = 0 ∨ y j = 1) →
        (∀ j : Fin 52, 3 * y j = sum14 (fun m => y (cast14 m) * (dEntry m j : ℝ))) →
        (∀ m : Fin 14, m.val < k → y (cast14 m) = if s.testBit m.val then 1 else 0) →
        y = 0 ∨ ∃ i : Fin 52, y = G550.adjMatrix ℝ i := by
  induction t with
  | p j =>
    intro k s _ hok y hyBool hyRecon hMatch
    simp only [checkTree, decide_eq_true_eq] at hok
    have hlo : ((partialSum k s j + remMin k j : Int) : ℝ) ≤ 3 * y j := by
      rw [hyRecon j, Int.cast_add, partialSum, remMin, sum14_intCast, sum14_intCast, sum14_add]
      exact sum14_le_sum14 (fun m => (term_bounds hyBool hMatch j m).1)
    have hhi : 3 * y j ≤ ((partialSum k s j + remMax k j : Int) : ℝ) := by
      rw [hyRecon j, Int.cast_add, partialSum, remMax, sum14_intCast, sum14_intCast, sum14_add]
      exact sum14_le_sum14 (fun m => (term_bounds hyBool hMatch j m).2)
    rcases hyBool j with hy0 | hy1
    · rw [hy0] at hlo hhi
      rcases hok with h1 | h2 | ⟨h3, _⟩
      · have h1r : ((partialSum k s j + remMax k j : Int) : ℝ) < 0 := by exact_mod_cast h1
        linarith
      · have h2r : (3 : ℝ) < ((partialSum k s j + remMin k j : Int) : ℝ) := by exact_mod_cast h2
        linarith
      · have h3r : (0 : ℝ) < ((partialSum k s j + remMin k j : Int) : ℝ) := by exact_mod_cast h3
        linarith
    · rw [hy1] at hlo hhi
      rcases hok with h1 | h2 | ⟨_, h4⟩
      · have h1r : ((partialSum k s j + remMax k j : Int) : ℝ) < 0 := by exact_mod_cast h1
        linarith
      · have h2r : (3 : ℝ) < ((partialSum k s j + remMin k j : Int) : ℝ) := by exact_mod_cast h2
        linarith
      · have h4r : ((partialSum k s j + remMax k j : Int) : ℝ) < 3 := by exact_mod_cast h4
        linarith
  | a idx =>
    intro k s _ hok y _ hyRecon hMatch
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hk14, hidx⟩
    subst hk14
    by_cases h0 : idx = 0
    · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hidx
      subst hidx
      left
      funext j
      have h3 := hyRecon j
      have hz : ∀ m : Fin 14, y (cast14 m) = 0 := by
        intro m
        rw [hMatch m m.isLt]
        simp
      have hsum : sum14 (fun m => y (cast14 m) * (dEntry m j : ℝ)) = 0 := by
        simp [sum14, hz]
      rw [hsum] at h3
      simp only [Pi.zero_apply]
      linarith
    · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hidx
      rcases hidx with ⟨hle, hs⟩
      right
      refine ⟨⟨idx - 1, by omega⟩, ?_⟩
      funext j
      have h3 := hyRecon j
      have hr := recon_row ⟨idx - 1, by omega⟩ j
      have hpre : ∀ m : Fin 14, y (cast14 m) = G550.adjMatrix ℝ ⟨idx - 1, by omega⟩ (cast14 m) := by
        intro m
        rw [hMatch m m.isLt, hs, adjMatrix_eq_adjInt, adjInt, prefixMasks_match ⟨idx - 1, by omega⟩ m]
        cases (prefixMasks.getD (idx - 1) 0).testBit m.val <;> simp
      have hsum : sum14 (fun m => y (cast14 m) * (dEntry m j : ℝ)) =
          sum14 (fun m => G550.adjMatrix ℝ ⟨idx - 1, by omega⟩ (cast14 m) * (dEntry m j : ℝ)) := by
        simp only [sum14, hpre]
      rw [hsum, ← hr] at h3
      linarith
  | b t0 t1 ih0 ih1 =>
    intro k s hs hok y hyBool hyRecon hMatch
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hk14, hok0⟩, hok1⟩
    have hlt2 : s < 2 ^ (k + 1) := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlt2' : s + 2 ^ k < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      omega
    rcases hyBool ⟨k, by omega⟩ with hy0 | hy1
    · refine ih0 (k + 1) s hlt2 hok0 y hyBool hyRecon ?_
      intro m hmk
      by_cases hlt : m.val < k
      · exact hMatch m hlt
      · have hmeq : m.val = k := by omega
        have hcast : cast14 m = ⟨k, by omega⟩ := Fin.ext hmeq
        rw [hcast, hy0, hmeq, Nat.testBit_lt_two_pow hs]
        simp
    · refine ih1 (k + 1) (s + 2 ^ k) hlt2' hok1 y hyBool hyRecon ?_
      intro m hmk
      by_cases hlt : m.val < k
      · rw [testBit_add_pow2 s k m.val hs hlt]
        exact hMatch m hlt
      · have hmeq : m.val = k := by omega
        have hcast : cast14 m = ⟨k, by omega⟩ := Fin.ext hmeq
        rw [hcast, hy1, hmeq, testBit_add_pow2_self s k hs]
        simp

theorem ack_disproof : ¬ Boundless.Problems.Curated.AckConjecture.Goal := by
  intro hGoal
  rcases hGoal 52 G550 G550_edgeSet_nonempty with ⟨y, hyNe0, hyBool, hySpan, hyNeRow⟩
  have hcls := checkTree_sound certTree 0 0 (by omega) certTree_ok y hyBool
    (recon_span hySpan) (fun m hm => by omega)
  rcases hcls with rfl | ⟨i, rfl⟩
  · exact hyNe0 rfl
  · exact hyNeRow i rfl

end AckDisproof

theorem BR.solution : ¬ Boundless.Problems.Curated.AckConjecture.Goal :=
  AckDisproof.ack_disproof
