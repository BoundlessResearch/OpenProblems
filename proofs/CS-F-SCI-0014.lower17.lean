import Boundless.Problems.Curated.SpencerSignMatrixConstant

namespace BRL17
open Boundless.Problems.Curated.SpencerSignMatrixConstant

def rowMasks : List Nat :=
  [0x0, 0x7F, 0x787, 0xBB8, 0x15D9, 0x1ACE, 0x1D62, 0x1E35, 0x26F2, 0x29E5,
   0x2D1E, 0x2E49, 0x332B, 0x3354, 0x34AC, 0x3893, 0x0]

def rmask (i : Fin 17) : Nat := rowMasks.getD i.val 0

def rowPairs : List (Fin 17 × Nat) :=
  [(1, 0x7F), (2, 0x787), (3, 0xBB8), (4, 0x15D9), (5, 0x1ACE),
   (6, 0x1D62), (7, 0x1E35), (8, 0x26F2), (9, 0x29E5), (10, 0x2D1E),
   (11, 0x2E49), (12, 0x332B), (13, 0x3354), (14, 0x34AC), (15, 0x3893)]

def pc14 (v : Nat) : Nat :=
  (v.testBit 0).toNat + (v.testBit 1).toNat + (v.testBit 2).toNat + (v.testBit 3).toNat +
  (v.testBit 4).toNat + (v.testBit 5).toNat + (v.testBit 6).toNat + (v.testBit 7).toNat +
  (v.testBit 8).toNat + (v.testBit 9).toNat + (v.testBit 10).toNat + (v.testBit 11).toNat +
  (v.testBit 12).toNat + (v.testBit 13).toNat

def goodSpan (mn mx : Nat) : Bool :=
  Nat.ble mn 2 || Nat.ble 12 mx || (Nat.ble mn 5 && Nat.ble (mn + 6) mx)

def scan (m : Nat) : List (Fin 17 × Nat) → Nat → Nat → Bool
  | [], mn, mx => goodSpan mn mx
  | (_, r) :: rest, mn, mx =>
    let p := pc14 (m ^^^ r)
    let mn' := min mn p
    let mx' := max mx p
    if goodSpan mn' mx' then true else scan m rest mn' mx'

def checkLow (m : Nat) : Bool :=
  let p0 := pc14 m
  if goodSpan p0 p0 then true else scan m rowPairs p0 p0

def chk (s : Nat) (len : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k acc => checkLow (s + k) && acc) len

theorem chk_succ (s k : Nat) : chk s (k + 1) = (checkLow (s + k) && chk s k) := rfl

theorem chk_spec (s : Nat) : ∀ len, chk s len = true → ∀ k < len, checkLow (s + k) = true := by
  intro len
  induction len with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    rw [chk_succ, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact ih h.2 k hk
    · subst hk; exact h.1

set_option maxRecDepth 100000 in
theorem c0 : chk 0 1024 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : chk 1024 1024 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : chk 2048 1024 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : chk 3072 1024 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : chk 4096 1024 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : chk 5120 1024 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : chk 6144 1024 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : chk 7168 1024 = true := by decide +kernel

theorem fromChunk {s len m : Nat} (hc : chk s len = true) (hlo : s ≤ m) (hhi : m < s + len) :
    checkLow m = true := by
  have h := chk_spec s len hc (m - s) (by omega)
  rwa [Nat.add_sub_cancel' hlo] at h

theorem checkLow_all (m : Nat) (hm : m < 8192) : checkLow m = true := by
  by_cases a0 : m < 1024
  · exact fromChunk c0 (Nat.zero_le m) a0
  by_cases a1 : m < 2048
  · exact fromChunk c1 (Nat.le_of_not_lt a0) a1
  by_cases a2 : m < 3072
  · exact fromChunk c2 (Nat.le_of_not_lt a1) a2
  by_cases a3 : m < 4096
  · exact fromChunk c3 (Nat.le_of_not_lt a2) a3
  by_cases a4 : m < 5120
  · exact fromChunk c4 (Nat.le_of_not_lt a3) a4
  by_cases a5 : m < 6144
  · exact fromChunk c5 (Nat.le_of_not_lt a4) a5
  by_cases a6 : m < 7168
  · exact fromChunk c6 (Nat.le_of_not_lt a5) a6
  · exact fromChunk c7 (Nat.le_of_not_lt a6) hm

theorem rowPairs_ok : ∀ p ∈ rowPairs, p.2 = rmask p.1 := by decide

theorem scan_spec (m : Nat) :
    ∀ (l : List (Fin 17 × Nat)) (mn mx : Nat),
    (∀ p ∈ l, p.2 = rmask p.1) →
    (∃ i_mn : Fin 17, pc14 (m ^^^ rmask i_mn) = mn) →
    (∃ i_mx : Fin 17, pc14 (m ^^^ rmask i_mx) = mx) →
    scan m l mn mx = true →
    ∃ i_mn i_mx : Fin 17, goodSpan (pc14 (m ^^^ rmask i_mn)) (pc14 (m ^^^ rmask i_mx)) = true
  | [], mn, mx, _, ⟨i_mn, hmn⟩, ⟨i_mx, hmx⟩, h => by
    refine ⟨i_mn, i_mx, ?_⟩
    rw [hmn, hmx]
    exact h
  | (i, r) :: rest, mn, mx, hl, ⟨i_mn, hmn⟩, ⟨i_mx, hmx⟩, h => by
    have hr : r = rmask i := hl (i, r) (by simp)
    have hrest : ∀ p ∈ rest, p.2 = rmask p.1 := fun p hp => hl p (by simp [hp])
    have hmn' : ∃ j : Fin 17, pc14 (m ^^^ rmask j) = min mn (pc14 (m ^^^ r)) := by
      rcases le_total mn (pc14 (m ^^^ r)) with hle | hle
      · exact ⟨i_mn, by rw [hmn, min_eq_left hle]⟩
      · exact ⟨i, by rw [← hr, min_eq_right hle]⟩
    have hmx' : ∃ j : Fin 17, pc14 (m ^^^ rmask j) = max mx (pc14 (m ^^^ r)) := by
      rcases le_total mx (pc14 (m ^^^ r)) with hle | hle
      · exact ⟨i, by rw [← hr, max_eq_right hle]⟩
      · exact ⟨i_mx, by rw [hmx, max_eq_left hle]⟩
    unfold scan at h
    dsimp only at h
    split at h
    · rename_i hgood
      obtain ⟨j_mn, hj_mn⟩ := hmn'
      obtain ⟨j_mx, hj_mx⟩ := hmx'
      exact ⟨j_mn, j_mx, by rw [hj_mn, hj_mx]; exact hgood⟩
    · exact scan_spec m rest _ _ hrest hmn' hmx' h

theorem checkLow_spec (m : Nat) (h : checkLow m = true) :
    ∃ i_mn i_mx : Fin 17, goodSpan (pc14 (m ^^^ rmask i_mn)) (pc14 (m ^^^ rmask i_mx)) = true := by
  have h0 : pc14 (m ^^^ rmask 0) = pc14 m := by
    have : rmask 0 = 0 := by decide
    simp [this]
  unfold checkLow at h
  dsimp only at h
  split at h
  · rename_i hgood
    exact ⟨0, 0, by rw [h0]; exact hgood⟩
  · exact scan_spec m rowPairs (pc14 m) (pc14 m) rowPairs_ok ⟨0, h0⟩ ⟨0, h0⟩ h

def sgn (b : Bool) : ℤ := if b then -1 else 1

def Amat : Matrix (Fin 17) (Fin 17) ℤ := fun i j => sgn ((rmask i).testBit j)

def ofBits : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, b => Nat.bit (b 0) (ofBits n (fun j => b j.succ))

theorem testBit_ofBits : ∀ (n : Nat) (b : Fin n → Bool) (j : Fin n),
    (ofBits n b).testBit j = b j
  | 0, _, j => j.elim0
  | n + 1, b, j => by
    induction j using Fin.cases with
    | zero => simp [ofBits]
    | succ j => simp [ofBits, Nat.testBit_bit_succ, testBit_ofBits n]

theorem ofBits_lt : ∀ (n : Nat) (b : Fin n → Bool), ofBits n b < 2 ^ n
  | 0, _ => by simp [ofBits]
  | n + 1, b => by
    have := ofBits_lt n (fun j => b j.succ)
    cases h : b 0 <;> simp [ofBits, h, Nat.bit, pow_succ] <;> omega

theorem sgn_mul (a b : Bool) : sgn a * sgn b = 1 - 2 * ((b ^^ a).toNat : ℤ) := by
  cases a <;> cases b <;> simp [sgn]

theorem rmask_hi14 (i : Fin 17) : (rmask i).testBit 14 = false := by fin_cases i <;> decide
theorem rmask_hi15 (i : Fin 17) : (rmask i).testBit 15 = false := by fin_cases i <;> decide
theorem rmask_hi16 (i : Fin 17) : (rmask i).testBit 16 = false := by fin_cases i <;> decide

theorem amat_hi14 (i : Fin 17) : Amat i 14 = 1 := by simp [Amat, rmask_hi14, sgn]
theorem amat_hi15 (i : Fin 17) : Amat i 15 = 1 := by simp [Amat, rmask_hi15, sgn]
theorem amat_hi16 (i : Fin 17) : Amat i 16 = 1 := by simp [Amat, rmask_hi16, sgn]

theorem rowsum14 (m : Nat) (b14 b15 b16 : Bool) (i : Fin 17) :
    (∑ j : Fin 14, Amat i ⟨j.val, by omega⟩ * sgn (m.testBit j.val)) +
      (Amat i 14 * sgn b14 + Amat i 15 * sgn b15 + Amat i 16 * sgn b16) =
    17 - 2 * ((pc14 (m ^^^ rmask i) + (b14.toNat + b15.toNat + b16.toNat) : Nat) : ℤ) := by
  have h14 : ∀ j : Fin 14,
      Amat i ⟨j.val, by omega⟩ * sgn (m.testBit j.val) =
      1 - 2 * (((m ^^^ rmask i).testBit j.val).toNat : ℤ) := by
    intro j
    simp only [Amat, sgn_mul, Nat.testBit_xor]
  rw [Finset.sum_congr rfl (fun j _ => h14 j)]
  rw [amat_hi14, amat_hi15, amat_hi16]
  simp only [one_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, pc14, Nat.cast_add]
  cases b14 <;> cases b15 <;> cases b16 <;> simp [sgn] <;> ring

theorem solvePos (x : Fin 17 → ℤ) (hx : ∀ j, x j = 1 ∨ x j = -1) (h13 : x 13 = 1) :
    ∃ i : Fin 17, 7 ≤ |∑ j : Fin 17, Amat i j * x j| := by
  let b : Fin 17 → Bool := fun j => decide (x j = -1)
  have hxb : ∀ j : Fin 17, x j = sgn (b j) := by
    intro j
    rcases hx j with h | h <;> simp [b, sgn, h]
  have hb13 : b 13 = false := by simp [b, h13]
  let m : Nat := ofBits 13 (fun j => b ⟨j.val, by omega⟩)
  have hm : m < 8192 := ofBits_lt 13 _
  have hxm14 : ∀ j : Fin 14, x ⟨j.val, by omega⟩ = sgn (m.testBit j.val) := by
    intro j
    rw [hxb]
    by_cases hj : j.val < 13
    · have htb := testBit_ofBits 13 (fun k => b ⟨k.val, by omega⟩) ⟨j.val, hj⟩
      simpa [m] using congrArg sgn htb.symm
    · have hj13 : j.val = 13 := by omega
      have htb : m.testBit 13 = false := Nat.testBit_lt_two_pow (by omega : m < 2 ^ 13)
      have hfin : (⟨j.val, by omega⟩ : Fin 17) = 13 := Fin.ext hj13
      rw [hfin, hb13, hj13, htb]
  have hsum : ∀ i : Fin 17,
      ∑ j : Fin 17, Amat i j * x j =
      17 - 2 * ((pc14 (m ^^^ rmask i) + ((b 14).toNat + (b 15).toNat + (b 16).toNat) : Nat) : ℤ) := by
    intro i
    have hsplit : ∑ j : Fin 17, Amat i j * x j =
        (∑ j : Fin 14, Amat i ⟨j.val, by omega⟩ * x ⟨j.val, by omega⟩) +
        (Amat i 14 * x 14 + Amat i 15 * x 15 + Amat i 16 * x 16) := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hsplit]
    simp_rw [hxm14, hxb 14, hxb 15, hxb 16]
    exact rowsum14 m (b 14) (b 15) (b 16) i
  obtain ⟨i_mn, i_mx, hgood⟩ := checkLow_spec m (checkLow_all m hm)
  unfold goodSpan at hgood
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hgood
  set t : Nat := (b 14).toNat + (b 15).toNat + (b 16).toNat
  have ht : t ≤ 3 := by dsimp [t]; cases b 14 <;> cases b 15 <;> cases b 16 <;> simp
  rcases hgood with (hmn2 | hmx12) | ⟨hmn5, hgap⟩
  · refine ⟨i_mn, ?_⟩
    rw [hsum i_mn]
    exact le_abs.mpr (Or.inl (by omega))
  · refine ⟨i_mx, ?_⟩
    rw [hsum i_mx]
    exact le_abs.mpr (Or.inr (by omega))
  · by_cases hle : pc14 (m ^^^ rmask i_mn) + t ≤ 5
    · refine ⟨i_mn, ?_⟩
      rw [hsum i_mn]
      exact le_abs.mpr (Or.inl (by omega))
    · refine ⟨i_mx, ?_⟩
      rw [hsum i_mx]
      exact le_abs.mpr (Or.inr (by omega))

end BRL17

open Boundless.Problems.Curated.SpencerSignMatrixConstant in
theorem BR.solution : Lower17 := by
  refine ⟨BRL17.Amat, ?_, ?_⟩
  · intro i j
    unfold BRL17.Amat BRL17.sgn
    split <;> simp
  · intro x hx
    rcases hx 13 with h13 | h13
    · exact BRL17.solvePos x hx h13
    · have hnx : ∀ j : Fin 17, (-x j) = 1 ∨ (-x j) = -1 := by
        intro j
        rcases hx j with h | h <;> simp [h]
      have hn13 : (-x 13) = 1 := by simp [h13]
      obtain ⟨i, hi⟩ := BRL17.solvePos (fun j => -x j) hnx hn13
      refine ⟨i, ?_⟩
      have heq : ∑ j : Fin 17, BRL17.Amat i j * (-x j) = -(∑ j : Fin 17, BRL17.Amat i j * x j) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      rw [heq, abs_neg] at hi
      exact hi
