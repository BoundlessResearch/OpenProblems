import Boundless.Problems.Curated.SpencerSignMatrixConstant

namespace BRL17
open Boundless.Problems.Curated.SpencerSignMatrixConstant

def rowMasks : List Nat :=
  [0x0, 0x7F, 0x787, 0xBB8, 0x15D9, 0x1ACE, 0x1D62, 0x1E35, 0x26F2, 0x29E5,
   0x2D1E, 0x2E49, 0x332B, 0x3354, 0x34AC, 0x3893, 0x0]

def rmask (i : Fin 17) : Nat := rowMasks.getD i.val 0

def pc17 (v : Nat) : Nat :=
  (v.testBit 0).toNat + (v.testBit 1).toNat + (v.testBit 2).toNat + (v.testBit 3).toNat +
  (v.testBit 4).toNat + (v.testBit 5).toNat + (v.testBit 6).toNat + (v.testBit 7).toNat +
  (v.testBit 8).toNat + (v.testBit 9).toNat + (v.testBit 10).toNat + (v.testBit 11).toNat +
  (v.testBit 12).toNat + (v.testBit 13).toNat + (v.testBit 14).toNat + (v.testBit 15).toNat +
  (v.testBit 16).toNat

def good (v : Nat) : Bool := Nat.ble (pc17 v) 5 || Nat.ble 12 (pc17 v)

def check (m : Nat) : Bool := (List.finRange 17).any (fun i => good (m ^^^ rmask i))

def chk (s : Nat) (len : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k acc => check (s + k) && acc) len

theorem chk_succ (s k : Nat) : chk s (k + 1) = (check (s + k) && chk s k) := rfl

theorem chk_spec (s : Nat) : ∀ len, chk s len = true → ∀ k < len, check (s + k) = true := by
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
theorem c0 : chk 0 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : chk 2048 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : chk 4096 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : chk 6144 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : chk 8192 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : chk 10240 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : chk 12288 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : chk 14336 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : chk 16384 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : chk 18432 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : chk 20480 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : chk 22528 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : chk 24576 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : chk 26624 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : chk 28672 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : chk 30720 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : chk 32768 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c17 : chk 34816 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c18 : chk 36864 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c19 : chk 38912 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c20 : chk 40960 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c21 : chk 43008 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : chk 45056 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : chk 47104 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c24 : chk 49152 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c25 : chk 51200 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26 : chk 53248 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c27 : chk 55296 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c28 : chk 57344 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c29 : chk 59392 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c30 : chk 61440 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c31 : chk 63488 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c32 : chk 65536 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33 : chk 67584 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c34 : chk 69632 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c35 : chk 71680 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c36 : chk 73728 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c37 : chk 75776 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c38 : chk 77824 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c39 : chk 79872 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c40 : chk 81920 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c41 : chk 83968 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c42 : chk 86016 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c43 : chk 88064 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c44 : chk 90112 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c45 : chk 92160 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c46 : chk 94208 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c47 : chk 96256 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c48 : chk 98304 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c49 : chk 100352 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c50 : chk 102400 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c51 : chk 104448 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c52 : chk 106496 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c53 : chk 108544 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c54 : chk 110592 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c55 : chk 112640 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c56 : chk 114688 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c57 : chk 116736 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c58 : chk 118784 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c59 : chk 120832 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c60 : chk 122880 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c61 : chk 124928 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c62 : chk 126976 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c63 : chk 129024 2048 = true := by decide +kernel

theorem fromChunk {s : Nat} (h : chk s 2048 = true) {m : Nat} (h1 : s ≤ m)
    (h2 : m < s + 2048) : check m = true := by
  have := chk_spec s 2048 h (m - s) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

theorem check_all (m : Nat) (hm : m < 131072) : check m = true := by
  by_cases a0 : m < 2048
  · exact fromChunk c0 (Nat.zero_le m) a0
  by_cases a1 : m < 4096
  · exact fromChunk c1 (Nat.le_of_not_lt a0) a1
  by_cases a2 : m < 6144
  · exact fromChunk c2 (Nat.le_of_not_lt a1) a2
  by_cases a3 : m < 8192
  · exact fromChunk c3 (Nat.le_of_not_lt a2) a3
  by_cases a4 : m < 10240
  · exact fromChunk c4 (Nat.le_of_not_lt a3) a4
  by_cases a5 : m < 12288
  · exact fromChunk c5 (Nat.le_of_not_lt a4) a5
  by_cases a6 : m < 14336
  · exact fromChunk c6 (Nat.le_of_not_lt a5) a6
  by_cases a7 : m < 16384
  · exact fromChunk c7 (Nat.le_of_not_lt a6) a7
  by_cases a8 : m < 18432
  · exact fromChunk c8 (Nat.le_of_not_lt a7) a8
  by_cases a9 : m < 20480
  · exact fromChunk c9 (Nat.le_of_not_lt a8) a9
  by_cases a10 : m < 22528
  · exact fromChunk c10 (Nat.le_of_not_lt a9) a10
  by_cases a11 : m < 24576
  · exact fromChunk c11 (Nat.le_of_not_lt a10) a11
  by_cases a12 : m < 26624
  · exact fromChunk c12 (Nat.le_of_not_lt a11) a12
  by_cases a13 : m < 28672
  · exact fromChunk c13 (Nat.le_of_not_lt a12) a13
  by_cases a14 : m < 30720
  · exact fromChunk c14 (Nat.le_of_not_lt a13) a14
  by_cases a15 : m < 32768
  · exact fromChunk c15 (Nat.le_of_not_lt a14) a15
  by_cases a16 : m < 34816
  · exact fromChunk c16 (Nat.le_of_not_lt a15) a16
  by_cases a17 : m < 36864
  · exact fromChunk c17 (Nat.le_of_not_lt a16) a17
  by_cases a18 : m < 38912
  · exact fromChunk c18 (Nat.le_of_not_lt a17) a18
  by_cases a19 : m < 40960
  · exact fromChunk c19 (Nat.le_of_not_lt a18) a19
  by_cases a20 : m < 43008
  · exact fromChunk c20 (Nat.le_of_not_lt a19) a20
  by_cases a21 : m < 45056
  · exact fromChunk c21 (Nat.le_of_not_lt a20) a21
  by_cases a22 : m < 47104
  · exact fromChunk c22 (Nat.le_of_not_lt a21) a22
  by_cases a23 : m < 49152
  · exact fromChunk c23 (Nat.le_of_not_lt a22) a23
  by_cases a24 : m < 51200
  · exact fromChunk c24 (Nat.le_of_not_lt a23) a24
  by_cases a25 : m < 53248
  · exact fromChunk c25 (Nat.le_of_not_lt a24) a25
  by_cases a26 : m < 55296
  · exact fromChunk c26 (Nat.le_of_not_lt a25) a26
  by_cases a27 : m < 57344
  · exact fromChunk c27 (Nat.le_of_not_lt a26) a27
  by_cases a28 : m < 59392
  · exact fromChunk c28 (Nat.le_of_not_lt a27) a28
  by_cases a29 : m < 61440
  · exact fromChunk c29 (Nat.le_of_not_lt a28) a29
  by_cases a30 : m < 63488
  · exact fromChunk c30 (Nat.le_of_not_lt a29) a30
  by_cases a31 : m < 65536
  · exact fromChunk c31 (Nat.le_of_not_lt a30) a31
  by_cases a32 : m < 67584
  · exact fromChunk c32 (Nat.le_of_not_lt a31) a32
  by_cases a33 : m < 69632
  · exact fromChunk c33 (Nat.le_of_not_lt a32) a33
  by_cases a34 : m < 71680
  · exact fromChunk c34 (Nat.le_of_not_lt a33) a34
  by_cases a35 : m < 73728
  · exact fromChunk c35 (Nat.le_of_not_lt a34) a35
  by_cases a36 : m < 75776
  · exact fromChunk c36 (Nat.le_of_not_lt a35) a36
  by_cases a37 : m < 77824
  · exact fromChunk c37 (Nat.le_of_not_lt a36) a37
  by_cases a38 : m < 79872
  · exact fromChunk c38 (Nat.le_of_not_lt a37) a38
  by_cases a39 : m < 81920
  · exact fromChunk c39 (Nat.le_of_not_lt a38) a39
  by_cases a40 : m < 83968
  · exact fromChunk c40 (Nat.le_of_not_lt a39) a40
  by_cases a41 : m < 86016
  · exact fromChunk c41 (Nat.le_of_not_lt a40) a41
  by_cases a42 : m < 88064
  · exact fromChunk c42 (Nat.le_of_not_lt a41) a42
  by_cases a43 : m < 90112
  · exact fromChunk c43 (Nat.le_of_not_lt a42) a43
  by_cases a44 : m < 92160
  · exact fromChunk c44 (Nat.le_of_not_lt a43) a44
  by_cases a45 : m < 94208
  · exact fromChunk c45 (Nat.le_of_not_lt a44) a45
  by_cases a46 : m < 96256
  · exact fromChunk c46 (Nat.le_of_not_lt a45) a46
  by_cases a47 : m < 98304
  · exact fromChunk c47 (Nat.le_of_not_lt a46) a47
  by_cases a48 : m < 100352
  · exact fromChunk c48 (Nat.le_of_not_lt a47) a48
  by_cases a49 : m < 102400
  · exact fromChunk c49 (Nat.le_of_not_lt a48) a49
  by_cases a50 : m < 104448
  · exact fromChunk c50 (Nat.le_of_not_lt a49) a50
  by_cases a51 : m < 106496
  · exact fromChunk c51 (Nat.le_of_not_lt a50) a51
  by_cases a52 : m < 108544
  · exact fromChunk c52 (Nat.le_of_not_lt a51) a52
  by_cases a53 : m < 110592
  · exact fromChunk c53 (Nat.le_of_not_lt a52) a53
  by_cases a54 : m < 112640
  · exact fromChunk c54 (Nat.le_of_not_lt a53) a54
  by_cases a55 : m < 114688
  · exact fromChunk c55 (Nat.le_of_not_lt a54) a55
  by_cases a56 : m < 116736
  · exact fromChunk c56 (Nat.le_of_not_lt a55) a56
  by_cases a57 : m < 118784
  · exact fromChunk c57 (Nat.le_of_not_lt a56) a57
  by_cases a58 : m < 120832
  · exact fromChunk c58 (Nat.le_of_not_lt a57) a58
  by_cases a59 : m < 122880
  · exact fromChunk c59 (Nat.le_of_not_lt a58) a59
  by_cases a60 : m < 124928
  · exact fromChunk c60 (Nat.le_of_not_lt a59) a60
  by_cases a61 : m < 126976
  · exact fromChunk c61 (Nat.le_of_not_lt a60) a61
  by_cases a62 : m < 129024
  · exact fromChunk c62 (Nat.le_of_not_lt a61) a62
  · exact fromChunk c63 (Nat.le_of_not_lt a62) hm

/-- `-1` for a set bit, `1` otherwise. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- Li's order-17 sign matrix: entry `(i, j)` is `-1` iff bit `j` of `rmask i` is set. -/
def Amat : Matrix (Fin 17) (Fin 17) ℤ := fun i j => sgn ((rmask i).testBit j)

/-- Bits `b 0, b 1, …` packed into a natural number (least significant first). -/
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

theorem pc17_eq (v : Nat) : (pc17 v : ℤ) = ∑ j : Fin 17, ((v.testBit j).toNat : ℤ) := by
  simp [pc17, Fin.sum_univ_succ]
  ring

theorem rowsum (m : Nat) (i : Fin 17) :
    ∑ j, Amat i j * sgn (m.testBit j) = 17 - 2 * (pc17 (m ^^^ rmask i) : ℤ) := by
  have : ∀ j : Fin 17, Amat i j * sgn (m.testBit j) = 1 - 2 * (((m ^^^ rmask i).testBit j).toNat : ℤ) := by
    intro j
    simp only [Amat, sgn_mul, Nat.testBit_xor]
  rw [Finset.sum_congr rfl (fun j _ => this j), pc17_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

end BRL17

open Boundless.Problems.Curated.SpencerSignMatrixConstant in
theorem BR.solution : Lower17 := by
  refine ⟨BRL17.Amat, ?_, ?_⟩
  · intro i j
    unfold BRL17.Amat BRL17.sgn
    split <;> simp
  · intro x hx
    let b : Fin 17 → Bool := fun j => decide (x j = -1)
    let m := BRL17.ofBits 17 b
    have hxm : ∀ j, x j = BRL17.sgn (m.testBit j) := by
      intro j
      rw [BRL17.testBit_ofBits]
      rcases hx j with h | h <;> simp [b, BRL17.sgn, h]
    have hm : m < 131072 := BRL17.ofBits_lt 17 b
    have hc := BRL17.check_all m hm
    unfold BRL17.check at hc
    rw [List.any_eq_true] at hc
    obtain ⟨i, -, hi⟩ := hc
    refine ⟨i, ?_⟩
    have hs : ∑ j, BRL17.Amat i j * x j = 17 - 2 * (BRL17.pc17 (m ^^^ BRL17.rmask i) : ℤ) := by
      simp_rw [hxm]
      exact BRL17.rowsum m i
    rw [hs]
    unfold BRL17.good at hi
    simp only [Bool.or_eq_true, Nat.ble_eq] at hi
    rcases hi with h | h
    · exact le_abs.mpr (Or.inl (by omega))
    · exact le_abs.mpr (Or.inr (by omega))
