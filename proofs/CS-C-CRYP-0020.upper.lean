import Boundless.Problems.Zip.AesSboxMultiplicativeComplexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Boundless.Problems.Zip.AesSboxMultiplicativeComplexity

private def aesGates : List Gate :=
  [
    .xor 4 2, .xor 7 1, .xor 7 4, .xor 7 2, .xor 6 5, .xor 12 0,
    .xor 13 4, .xor 9 8, .xor 13 7, .xor 13 1, .xor 17 11, .xor 3 15,
    .xor 19 2, .xor 19 6, .xor 20 0, .xor 20 12, .xor 21 10, .xor 0 24,
    .xor 23 24, .xor 23 11, .xor 12 24, .xor 9 28, .xor 7 28, .and 15 20,
    .and 18 22, .xor 32 31, .and 14 0, .xor 34 31, .and 9 28, .and 17 13,
    .xor 37 36, .and 16 25, .xor 39 36, .and 10 24, .and 8 26, .xor 42 41,
    .and 11 23, .xor 44 41, .xor 33 21, .xor 35 45, .xor 38 43, .xor 40 45,
    .xor 46 43, .xor 47 27, .xor 48 29, .xor 49 30, .xor 50 51, .and 50 52,
    .xor 53 55, .and 54 56, .xor 57 51, .xor 52 53, .xor 51 55, .and 60 59,
    .xor 61 53, .xor 52 62, .xor 56 62, .and 53 64, .xor 65 63, .xor 56 65,
    .and 58 67, .xor 54 68, .xor 69 66, .xor 58 62, .xor 58 69, .xor 62 66,
    .xor 71 70, .and 73 20, .and 66 22, .and 62 0, .and 72 28, .and 69 13,
    .and 58 25, .and 71 24, .and 74 26, .and 70 23, .and 73 15, .and 66 18,
    .and 62 14, .and 72 9, .and 69 17, .and 58 16, .and 71 10, .and 74 8,
    .and 70 11, .xor 90 91, .xor 85 93, .xor 84 94, .xor 75 77, .xor 76 75,
    .xor 78 79, .xor 87 96, .xor 82 98, .xor 83 99, .xor 100 101, .xor 98 97,
    .xor 78 80, .xor 88 93, .xor 96 104, .xor 95 103, .xor 81 100, .xor 89 102,
    .xor 105 106, .xor 87 110, .not 111, .xor 90 108, .xor 94 86, .xor 95 108,
    .xor 102 110, .not 116, .xor 106 107, .xor 107 108, .not 119, .xor 109 113,
    .xor 121 92, .not 122, .xor 114 109
  ]

private def aesOut : Fin 8 → ℕ
  | ⟨0, _⟩ => 112
  | ⟨1, _⟩ => 117
  | ⟨2, _⟩ => 124
  | ⟨3, _⟩ => 118
  | ⟨4, _⟩ => 107
  | ⟨5, _⟩ => 123
  | ⟨6, _⟩ => 120
  | ⟨7, _⟩ => 115
private def getR (rev : List Bool) (len i : ℕ) : Bool :=
  if i < len then rev.getD (len - 1 - i) false else false

private def stepR (p : List Bool × ℕ) (g : Gate) : List Bool × ℕ :=
  let v := match g with
    | .const b => b
    | .not i => !(getR p.1 p.2 i)
    | .xor i j => Bool.xor (getR p.1 p.2 i) (getR p.1 p.2 j)
    | .and i j => (getR p.1 p.2 i) && (getR p.1 p.2 j)
  (v :: p.1, p.2 + 1)

private lemma getD_reverse_eq (l : List Bool) (i : ℕ) :
    l.getD i false = getR l.reverse l.length i := by
  unfold getR
  by_cases h : i < l.length
  · have hr : l.length - 1 - i < l.reverse.length := by simp; omega
    simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, List.getElem?_eq_getElem hr,
      Option.getD_some, List.getElem_reverse]
    congr 1
    omega
  · have hge : l.length ≤ i := Nat.le_of_not_lt h
    simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hge]
    rfl

private lemma foldl_stepR (gs : List Gate) (vals : List Bool) :
    gs.foldl stepR (vals.reverse, vals.length) =
      ((gs.foldl (fun v g => v ++ [g.value v]) vals).reverse,
       vals.length + gs.length) := by
  induction gs generalizing vals with
  | nil => simp
  | cons g gs ih =>
    have hv : (match g with
      | .const b => b
      | .not i => !(getR vals.reverse vals.length i)
      | .xor i j => Bool.xor (getR vals.reverse vals.length i)
          (getR vals.reverse vals.length j)
      | .and i j => (getR vals.reverse vals.length i) &&
          (getR vals.reverse vals.length j)) =
      g.value vals := by
      cases g <;> simp [Gate.value, ← getD_reverse_eq]
    simp only [List.foldl_cons, stepR, hv]
    have hrev : (g.value vals :: vals.reverse, vals.length + 1) =
        ((vals ++ [g.value vals]).reverse,
         (vals ++ [g.value vals]).length) := by
      simp
    rw [hrev]
    rw [ih (vals ++ [g.value vals])]
    simp only [Prod.mk.injEq, true_and, List.length_cons, List.length_append,
      List.length_nil]
    omega

private def evalFast (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : List Bool :=
  (aesGates.foldl stepR ([b7, b6, b5, b4, b3, b2, b1, b0], 8)).1

private def checkOne (n s : ℕ) : Bool :=
  let w := evalFast (Nat.testBit n 7) (Nat.testBit n 6)
    (Nat.testBit n 5) (Nat.testBit n 4) (Nat.testBit n 3)
    (Nat.testBit n 2) (Nat.testBit n 1) (Nat.testBit n 0)
  (List.finRange 8).all fun j =>
    (getR w 125 (aesOut j)) == Nat.testBit s j.val

private def checkSlice (offset : ℕ) : List ℕ → Bool
  | [] => true
  | s :: ss => checkOne offset s && checkSlice (offset + 1) ss

private lemma checkSlice_spec (offset : ℕ) (sub : List ℕ)
    (h : checkSlice offset sub = true) (k : ℕ) (hk : k < sub.length) :
    checkOne (offset + k) (sub.getD k 0) = true := by
  induction sub generalizing offset k with
  | nil => simp at hk
  | cons s ss ih =>
    simp only [checkSlice, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have hk' : k < ss.length := by simpa using hk
      have := ih (offset + 1) h.2 k hk'
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this

private lemma chk_00 :
    checkSlice 0 ((sboxTable.drop 0).take 16) = true := by
  decide

private lemma chk_01 :
    checkSlice 16 ((sboxTable.drop 16).take 16) = true := by
  decide

private lemma chk_02 :
    checkSlice 32 ((sboxTable.drop 32).take 16) = true := by
  decide

private lemma chk_03 :
    checkSlice 48 ((sboxTable.drop 48).take 16) = true := by
  decide

private lemma chk_04 :
    checkSlice 64 ((sboxTable.drop 64).take 16) = true := by
  decide

private lemma chk_05 :
    checkSlice 80 ((sboxTable.drop 80).take 16) = true := by
  decide

private lemma chk_06 :
    checkSlice 96 ((sboxTable.drop 96).take 16) = true := by
  decide

private lemma chk_07 :
    checkSlice 112 ((sboxTable.drop 112).take 16) = true := by
  decide

private lemma chk_08 :
    checkSlice 128 ((sboxTable.drop 128).take 16) = true := by
  decide

private lemma chk_09 :
    checkSlice 144 ((sboxTable.drop 144).take 16) = true := by
  decide

private lemma chk_10 :
    checkSlice 160 ((sboxTable.drop 160).take 16) = true := by
  decide

private lemma chk_11 :
    checkSlice 176 ((sboxTable.drop 176).take 16) = true := by
  decide

private lemma chk_12 :
    checkSlice 192 ((sboxTable.drop 192).take 16) = true := by
  decide

private lemma chk_13 :
    checkSlice 208 ((sboxTable.drop 208).take 16) = true := by
  decide

private lemma chk_14 :
    checkSlice 224 ((sboxTable.drop 224).take 16) = true := by
  decide

private lemma chk_15 :
    checkSlice 240 ((sboxTable.drop 240).take 16) = true := by
  decide

private lemma sbox_len : sboxTable.length = 256 := by
  have hd : (sboxTable.drop 240).length = 16 := by decide
  rw [List.length_drop] at hd
  omega

private lemma check_helper (n off : ℕ) (hge : off ≤ n) (hlt : n - off < 16)
    (hoff : off + 16 ≤ 256)
    (hc : checkSlice off ((sboxTable.drop off).take 16) = true) :
    checkOne n (sboxTable.getD n 0) = true := by
  have hs := sbox_len
  have hlen : ((sboxTable.drop off).take 16).length = 16 := by
    simp only [List.length_take, List.length_drop, hs]
    omega
  have hsp := checkSlice_spec off ((sboxTable.drop off).take 16) hc (n - off) (by omega)
  have hadd : off + (n - off) = n := by omega
  have hgd : ((sboxTable.drop off).take 16).getD (n - off) 0 = sboxTable.getD n 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hlt,
      ↓reduceIte, hadd]
  rw [hadd, hgd] at hsp
  exact hsp

private lemma check_all (n : ℕ) (hn : n < 256) :
    checkOne n (sboxTable.getD n 0) = true := by
  have hd : n / 16 < 16 := Nat.div_lt_of_lt_mul hn
  have h0 : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
  have hmod : n % 16 < 16 := Nat.mod_lt _ (by decide)
  rcases (show n / 16 = 0 ∨ n / 16 = 1 ∨ n / 16 = 2 ∨ n / 16 = 3 ∨
      n / 16 = 4 ∨ n / 16 = 5 ∨ n / 16 = 6 ∨ n / 16 = 7 ∨
      n / 16 = 8 ∨ n / 16 = 9 ∨ n / 16 = 10 ∨ n / 16 = 11 ∨
      n / 16 = 12 ∨ n / 16 = 13 ∨ n / 16 = 14 ∨ n / 16 = 15 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact check_helper n 0 (by omega) (by omega) (by omega) chk_00
  · exact check_helper n 16 (by omega) (by omega) (by omega) chk_01
  · exact check_helper n 32 (by omega) (by omega) (by omega) chk_02
  · exact check_helper n 48 (by omega) (by omega) (by omega) chk_03
  · exact check_helper n 64 (by omega) (by omega) (by omega) chk_04
  · exact check_helper n 80 (by omega) (by omega) (by omega) chk_05
  · exact check_helper n 96 (by omega) (by omega) (by omega) chk_06
  · exact check_helper n 112 (by omega) (by omega) (by omega) chk_07
  · exact check_helper n 128 (by omega) (by omega) (by omega) chk_08
  · exact check_helper n 144 (by omega) (by omega) (by omega) chk_09
  · exact check_helper n 160 (by omega) (by omega) (by omega) chk_10
  · exact check_helper n 176 (by omega) (by omega) (by omega) chk_11
  · exact check_helper n 192 (by omega) (by omega) (by omega) chk_12
  · exact check_helper n 208 (by omega) (by omega) (by omega) chk_13
  · exact check_helper n 224 (by omega) (by omega) (by omega) chk_14
  · exact check_helper n 240 (by omega) (by omega) (by omega) chk_15

private lemma andCount_ok : andCount aesGates ≤ 32 := by
  decide

private lemma sum_pow2_lt (x : Fin 8 → Bool) :
    (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0) < 256 := by
  rw [Fin.sum_univ_eight]
  have h0 : (if x 0 then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if x 1 then 2 else 0) ≤ 2 := by split <;> omega
  have h2 : (if x 2 then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if x 3 then 8 else 0) ≤ 8 := by split <;> omega
  have h4 : (if x 4 then 16 else 0) ≤ 16 := by split <;> omega
  have h5 : (if x 5 then 32 else 0) ≤ 32 := by split <;> omega
  have h6 : (if x 6 then 64 else 0) ≤ 64 := by split <;> omega
  have h7 : (if x 7 then 128 else 0) ≤ 128 := by split <;> omega
  have h0 := (by cases x 0 <;> decide : (if x 0 then 2 ^ (0 : Fin 8).val else 0) ≤ 1)
  have h1 := (by cases x 1 <;> decide : (if x 1 then 2 ^ (1 : Fin 8).val else 0) ≤ 2)
  have h2 := (by cases x 2 <;> decide : (if x 2 then 2 ^ (2 : Fin 8).val else 0) ≤ 4)
  have h3 := (by cases x 3 <;> decide : (if x 3 then 2 ^ (3 : Fin 8).val else 0) ≤ 8)
  have h4 := (by cases x 4 <;> decide : (if x 4 then 2 ^ (4 : Fin 8).val else 0) ≤ 16)
  have h5 := (by cases x 5 <;> decide : (if x 5 then 2 ^ (5 : Fin 8).val else 0) ≤ 32)
  have h6 := (by cases x 6 <;> decide : (if x 6 then 2 ^ (6 : Fin 8).val else 0) ≤ 64)
  have h7 := (by cases x 7 <;> decide : (if x 7 then 2 ^ (7 : Fin 8).val else 0) ≤ 128)
  omega

private lemma testBit_step_zero (b : Bool) (m : ℕ) :
    Nat.testBit (2 * m + if b then 1 else 0) 0 = b := by
  cases b <;> simp

private lemma testBit_step_succ (b : Bool) (m k : ℕ) :
    Nat.testBit (2 * m + if b then 1 else 0) (k + 1) = Nat.testBit m k := by
  rw [Nat.testBit_succ]
  cases b <;> simp [Nat.mul_add_div]

private lemma toByte_horner (x : Fin 8 → Bool) :
    toByte x =
      2 * (2 * (2 * (2 * (2 * (2 * (2 * (if x 7 then 1 else 0) +
        if x 6 then 1 else 0) + if x 5 then 1 else 0) +
        if x 4 then 1 else 0) + if x 3 then 1 else 0) +
        if x 2 then 1 else 0) + if x 1 then 1 else 0) +
        if x 0 then 1 else 0 := by
  unfold toByte
  rw [Fin.sum_univ_eight]
  have h0 : (if x 0 then 2 ^ (0 : Fin 8).val else 0) = (if x 0 then 1 else 0) * 1 := by
    cases x 0 <;> decide
  have h1 : (if x 1 then 2 ^ (1 : Fin 8).val else 0) = (if x 1 then 1 else 0) * 2 := by
    cases x 1 <;> decide
  have h2 : (if x 2 then 2 ^ (2 : Fin 8).val else 0) = (if x 2 then 1 else 0) * 4 := by
    cases x 2 <;> decide
  have h3 : (if x 3 then 2 ^ (3 : Fin 8).val else 0) = (if x 3 then 1 else 0) * 8 := by
    cases x 3 <;> decide
  have h4 : (if x 4 then 2 ^ (4 : Fin 8).val else 0) = (if x 4 then 1 else 0) * 16 := by
    cases x 4 <;> decide
  have h5 : (if x 5 then 2 ^ (5 : Fin 8).val else 0) = (if x 5 then 1 else 0) * 32 := by
    cases x 5 <;> decide
  have h6 : (if x 6 then 2 ^ (6 : Fin 8).val else 0) = (if x 6 then 1 else 0) * 64 := by
    cases x 6 <;> decide
  have h7 : (if x 7 then 2 ^ (7 : Fin 8).val else 0) = (if x 7 then 1 else 0) * 128 := by
    cases x 7 <;> decide
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

private lemma testBit_toByte (x : Fin 8 → Bool) (k : Fin 8) :
    Nat.testBit (toByte x) k.val = x k := by
  rw [toByte_horner]
  fin_cases k
  · exact testBit_step_zero (x 0) _
  · rw [testBit_step_succ]; exact testBit_step_zero (x 1) _
  · rw [testBit_step_succ, testBit_step_succ]; exact testBit_step_zero (x 2) _
  · rw [testBit_step_succ, testBit_step_succ, testBit_step_succ]; exact testBit_step_zero (x 3) _
  · rw [testBit_step_succ, testBit_step_succ, testBit_step_succ, testBit_step_succ]
    exact testBit_step_zero (x 4) _
  · rw [testBit_step_succ, testBit_step_succ, testBit_step_succ, testBit_step_succ,
      testBit_step_succ]
    exact testBit_step_zero (x 5) _
  · rw [testBit_step_succ, testBit_step_succ, testBit_step_succ, testBit_step_succ,
      testBit_step_succ, testBit_step_succ]
    exact testBit_step_zero (x 6) _
  · rw [testBit_step_succ, testBit_step_succ, testBit_step_succ, testBit_step_succ,
      testBit_step_succ, testBit_step_succ, testBit_step_succ]
    change Nat.testBit (if x 7 = true then 1 else 0) 0 = x 7
    cases hx : x 7 <;> rfl

theorem BR.solution : Upper := by
  refine ⟨aesGates, aesOut, ?_, andCount_ok⟩
  intro x j
  have hlt : toByte x < 256 := sum_pow2_lt x
  have hbyte := check_all (toByte x) hlt
  unfold checkOne at hbyte
  simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq] at hbyte
  have hj := hbyte j trivial
  have hbit : ∀ k : Fin 8, Nat.testBit (toByte x) k.val = x k :=
    testBit_toByte x
  have hb0 : Nat.testBit (toByte x) 0 = x 0 := hbit 0
  have hb1 : Nat.testBit (toByte x) 1 = x 1 := hbit 1
  have hb2 : Nat.testBit (toByte x) 2 = x 2 := hbit 2
  have hb3 : Nat.testBit (toByte x) 3 = x 3 := hbit 3
  have hb4 : Nat.testBit (toByte x) 4 = x 4 := hbit 4
  have hb5 : Nat.testBit (toByte x) 5 = x 5 := hbit 5
  have hb6 : Nat.testBit (toByte x) 6 = x 6 := hbit 6
  have hb7 : Nat.testBit (toByte x) 7 = x 7 := hbit 7
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7] at hj
  have hfold := foldl_stepR aesGates (List.ofFn x)
  have hlen : (List.ofFn x).length = 8 := by simp
  have hlen2 : aesGates.length = 117 := by decide
  have hrev : (List.ofFn x).reverse =
      [x 7, x 6, x 5, x 4, x 3, x 2, x 1, x 0] := by
    have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
      simp [List.ofFn_succ]
    rw [hof]; rfl
  rw [hlen, hrev] at hfold
  have hw_eq : (wires aesGates x).getD (aesOut j) false =
      getR (evalFast (x 7) (x 6) (x 5) (x 4) (x 3) (x 2) (x 1) (x 0))
        125 (aesOut j) := by
    unfold wires evalFast
    have h1 := congrArg Prod.fst hfold
    simp only at h1
    have hl : (aesGates.foldl (fun vals g => vals ++ [g.value vals])
        (List.ofFn x)).length = 125 := by
      have hg : ∀ (gs : List Gate) (v : List Bool),
          (gs.foldl (fun vals g => vals ++ [g.value vals]) v).length =
            v.length + gs.length := by
        intro gs
        induction gs with
        | nil => intro v; simp
        | cons g gs ih =>
          intro v
          simp only [List.foldl_cons]
          rw [ih]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      rw [hg, hlen, hlen2]
    rw [getD_reverse_eq, ← h1, hl]
  rw [hw_eq]
  exact hj
