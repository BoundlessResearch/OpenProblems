import Boundless.Problems.ReserveLean.W18CryptoCczDistance

namespace CS_C_CRYP_0049_Disproof

open Reserve.W18.CCZDistance

abbrev BV4 := BitVec 4

def bv (n : Nat) : BV4 := BitVec.ofNat 4 n

def fNat : Nat → Nat
  | 0 => 0 | 1 => 12 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 14 | 6 => 10 | 7 => 15
  | 8 => 9 | 9 => 1 | 10 => 8 | 11 => 13 | 12 => 11 | 13 => 5 | 14 => 6 | _ => 7

def gNat : Nat → Nat
  | 0 => 0 | 1 => 9 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 13 | 6 => 14 | 7 => 15
  | 8 => 10 | 9 => 8 | 10 => 6 | 11 => 12 | 12 => 1 | 13 => 11 | 14 => 5 | _ => 7

def f (x : BV4) : BV4 := bv (fNat x.toNat)
def g (x : BV4) : BV4 := bv (gNat x.toNat)

def swapAmb (p : Ambient 4 4) : Ambient 4 4 := (p.2, p.1)

theorem gf_id : ∀ x : BV4, g (f x) = x := by decide
theorem fg_id : ∀ y : BV4, f (g y) = y := by decide

theorem ccz_fg : CCZEquivalent f g := by
  refine ⟨swapAmb, swapAmb, ?_, ?_, ?_, ?_⟩
  · intro p q
    unfold swapAmb add
    dsimp only
    have hz : ∀ x : BV4, x ^^^ (0 : BV4) = x := by decide
    rw [hz, hz]
  · intro p; rfl
  · intro p; rfl
  · intro p
    constructor
    · intro h; simp only [swapAmb]; rw [h, gf_id]
    · intro h; simp only [swapAmb] at h; rw [h, fg_id]

def aF (x : BV4) : BV4 := x &&& bv 7

theorem affine_aF : Affine aF := by unfold Affine; decide
theorem hamming_f_aF : hamming f aF = 8 := by decide

theorem not_min_f_9 : ¬ IsMinimum f 9 := by
  intro h
  have hle := h.2 aF affine_aF
  rw [hamming_f_aF] at hle
  omega

def aG (x : BV4) : BV4 :=
  (if x.getLsbD 0 then bv 1 else bv 0) ^^^
  (if x.getLsbD 1 then bv 2 else bv 0) ^^^
  (if x.getLsbD 2 then bv 12 else bv 0) ^^^
  (if x.getLsbD 3 then bv 4 else bv 0)

theorem affine_aG : Affine aG := by unfold Affine; decide
theorem hamming_g_aG : hamming g aG = 9 := by decide

-- Fast 4-bit Boolean tuple for kernel-speed exhaustive checking
structure B4 where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  x3 : Bool
deriving DecidableEq, BEq

theorem b4_beq_false {u v : B4} (h : u ≠ v) : (u == v) = false := by
  cases u with | mk u0 u1 u2 u3 =>
  cases v with | mk v0 v1 v2 v3 =>
  cases u0 <;> cases v0 <;> cases u1 <;> cases v1 <;>
  cases u2 <;> cases v2 <;> cases u3 <;> cases v3 <;>
    first | exact absurd rfl h | rfl

def B4.xor (u v : B4) : B4 :=
  ⟨u.x0 != v.x0, u.x1 != v.x1, u.x2 != v.x2, u.x3 != v.x3⟩

def toB4 (x : BV4) : B4 :=
  ⟨x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3⟩

theorem toB4_xor (u v : BV4) : toB4 (u ^^^ v) = (toB4 u).xor (toB4 v) := by
  have h : ∀ a b : BV4, toB4 (a ^^^ b) = (toB4 a).xor (toB4 b) := by decide
  exact h u v

theorem toB4_eq_iff (u v : BV4) : (toB4 u == toB4 v) = (u == v) := by
  have h : ∀ a b : BV4, (toB4 a == toB4 b) = (a == b) := by decide
  exact h u v

def b0_0 : B4 := ⟨false, false, false, false⟩
def b0_1 : B4 := ⟨true, false, false, false⟩
def b0_2 : B4 := ⟨false, true, false, false⟩
def b0_3 : B4 := ⟨true, true, false, false⟩
def b0_4 : B4 := ⟨false, false, true, false⟩
def b0_5 : B4 := ⟨true, false, true, false⟩
def b0_6 : B4 := ⟨false, true, true, false⟩
def b0_7 : B4 := ⟨true, true, true, false⟩
def b0_8 : B4 := ⟨false, false, false, true⟩
def b0_9 : B4 := ⟨true, false, false, true⟩
def b0_10 : B4 := ⟨false, true, false, true⟩
def b0_11 : B4 := ⟨true, true, false, true⟩
def b0_12 : B4 := ⟨false, false, true, true⟩
def b0_13 : B4 := ⟨true, false, true, true⟩
def b0_14 : B4 := ⟨false, true, true, true⟩
def b0_15 : B4 := ⟨true, true, true, true⟩

def allB4 : List B4 :=
  [b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7,
   b0_8, b0_9, b0_10, b0_11, b0_12, b0_13, b0_14, b0_15]

theorem mem_allB4 (x : B4) : x ∈ allB4 := by
  cases x with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [allB4, b0_0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7,
            b0_8, b0_9, b0_10, b0_11, b0_12, b0_13, b0_14, b0_15]

def cnt4 (a0 a1 a2 a3 v : B4) : Nat :=
  (if a0 == v then 1 else 0) + (if a1 == v then 1 else 0) +
  (if a2 == v then 1 else 0) + (if a3 == v then 1 else 0)

def maxF4 (a0 a1 a2 a3 : B4) : Nat :=
  let c := cnt4 a0 a1 a2 a3
  max (max (c a0) (c a1)) (max (c a2) (c a3))

theorem cnt4_le_maxF4 (a0 a1 a2 a3 v : B4) : cnt4 a0 a1 a2 a3 v ≤ maxF4 a0 a1 a2 a3 := by
  unfold maxF4
  by_cases h0 : a0 = v
  · subst h0; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  · by_cases h1 : a1 = v
    · subst h1; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · by_cases h2 : a2 = v
      · subst h2; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      · by_cases h3 : a3 = v
        · subst h3; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        · unfold cnt4
          have e0 : (a0 == v) = false := b4_beq_false h0
          have e1 : (a1 == v) = false := b4_beq_false h1
          have e2 : (a2 == v) = false := b4_beq_false h2
          have e3 : (a3 == v) = false := b4_beq_false h3
          rw [e0, e1, e2, e3]; exact Nat.zero_le _

def cnt8 (a0 a1 a2 a3 a4 a5 a6 a7 v : B4) : Nat :=
  cnt4 a0 a1 a2 a3 v + cnt4 a4 a5 a6 a7 v

def maxF8 (a0 a1 a2 a3 a4 a5 a6 a7 : B4) : Nat :=
  let c := cnt8 a0 a1 a2 a3 a4 a5 a6 a7
  max (max (max (c a0) (c a1)) (max (c a2) (c a3)))
      (max (max (c a4) (c a5)) (max (c a6) (c a7)))

theorem cnt8_le_maxF8 (a0 a1 a2 a3 a4 a5 a6 a7 v : B4) :
    cnt8 a0 a1 a2 a3 a4 a5 a6 a7 v ≤ maxF8 a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold maxF8
  by_cases h0 : a0 = v
  · subst h0; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  · by_cases h1 : a1 = v
    · subst h1; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    · by_cases h2 : a2 = v
      · subst h2; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      · by_cases h3 : a3 = v
        · subst h3; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        · by_cases h4 : a4 = v
          · subst h4; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          · by_cases h5 : a5 = v
            · subst h5; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · by_cases h6 : a6 = v
              · subst h6; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
              · by_cases h7 : a7 = v
                · subst h7; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
                · unfold cnt8 cnt4
                  have e0 : (a0 == v) = false := b4_beq_false h0
                  have e1 : (a1 == v) = false := b4_beq_false h1
                  have e2 : (a2 == v) = false := b4_beq_false h2
                  have e3 : (a3 == v) = false := b4_beq_false h3
                  have e4 : (a4 == v) = false := b4_beq_false h4
                  have e5 : (a5 == v) = false := b4_beq_false h5
                  have e6 : (a6 == v) = false := b4_beq_false h6
                  have e7 : (a7 == v) = false := b4_beq_false h7
                  rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact Nat.zero_le _

theorem b4_xor_cancel (u v c : B4) : (u.xor v == c) = (u == c.xor v) := by
  cases u with | mk u0 u1 u2 u3 =>
  cases v with | mk v0 v1 v2 v3 =>
  cases c with | mk c0 c1 c2 c3 =>
  cases u0 <;> cases v0 <;> cases c0 <;>
  cases u1 <;> cases v1 <;> cases c1 <;>
  cases u2 <;> cases v2 <;> cases c2 <;>
  cases u3 <;> cases v3 <;> cases c3 <;> rfl

theorem cnt4_xor_eq (a0 a1 a2 a3 b2 v : B4) :
    cnt4 (a0.xor b2) (a1.xor b2) (a2.xor b2) (a3.xor b2) v =
    cnt4 a0 a1 a2 a3 (v.xor b2) := by
  unfold cnt4
  rw [b4_xor_cancel a0 b2 v, b4_xor_cancel a1 b2 v, b4_xor_cancel a2 b2 v, b4_xor_cancel a3 b2 v]

def chkTriple (b0 b1 b2 : B4) : Bool :=
  let b01 := b0.xor b1
  let m0 := maxF8 b0_0 (b0_9.xor b0) (b0_2.xor b1) (b0_3.xor b01)
                  (b0_4.xor b2) ((b0_13.xor b0).xor b2) ((b0_14.xor b1).xor b2) ((b0_15.xor b01).xor b2)
  let m1 := maxF8 b0_10 (b0_8.xor b0) (b0_6.xor b1) (b0_12.xor b01)
                  (b0_1.xor b2) ((b0_11.xor b0).xor b2) ((b0_5.xor b1).xor b2) ((b0_7.xor b01).xor b2)
  decide (m0 + m1 ≤ 7)

def chkPair (b0 b1 : B4) : Bool :=
  let b01 := b0.xor b1
  let s := maxF4 b0_0 (b0_9.xor b0) (b0_2.xor b1) (b0_3.xor b01) +
           maxF4 b0_4 (b0_13.xor b0) (b0_14.xor b1) (b0_15.xor b01) +
           maxF4 b0_10 (b0_8.xor b0) (b0_6.xor b1) (b0_12.xor b01) +
           maxF4 b0_1 (b0_11.xor b0) (b0_5.xor b1) (b0_7.xor b01)
  if s ≤ 7 then true else allB4.all (fun b2 => chkTriple b0 b1 b2)

def chkB0 (b0 : B4) : Bool :=
  allB4.all (fun b1 => chkPair b0 b1)

theorem c_0 : chkB0 b0_0 = true := by decide
theorem c_1 : chkB0 b0_1 = true := by decide
theorem c_2 : chkB0 b0_2 = true := by decide
theorem c_3 : chkB0 b0_3 = true := by decide
theorem c_4 : chkB0 b0_4 = true := by decide
theorem c_5 : chkB0 b0_5 = true := by decide
theorem c_6 : chkB0 b0_6 = true := by decide
theorem c_7 : chkB0 b0_7 = true := by decide
theorem c_8 : chkB0 b0_8 = true := by decide
theorem c_9 : chkB0 b0_9 = true := by decide
theorem c_10 : chkB0 b0_10 = true := by decide
theorem c_11 : chkB0 b0_11 = true := by decide
theorem c_12 : chkB0 b0_12 = true := by decide
theorem c_13 : chkB0 b0_13 = true := by decide
theorem c_14 : chkB0 b0_14 = true := by decide
theorem c_15 : chkB0 b0_15 = true := by decide

theorem chkB0_all (b0 : B4) : chkB0 b0 = true := by
  cases b0 with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d
    · exact c_0
    · exact c_8
    · exact c_4
    · exact c_12
    · exact c_2
    · exact c_10
    · exact c_6
    · exact c_14
    · exact c_1
    · exact c_9
    · exact c_5
    · exact c_13
    · exact c_3
    · exact c_11
    · exact c_7
    · exact c_15

theorem count_sum_le_7 (b0 b1 b2 c d : B4) :
    cnt8 b0_0 (b0_9.xor b0) (b0_2.xor b1) (b0_3.xor (b0.xor b1))
         (b0_4.xor b2) ((b0_13.xor b0).xor b2) ((b0_14.xor b1).xor b2) ((b0_15.xor (b0.xor b1)).xor b2) c +
    cnt8 b0_10 (b0_8.xor b0) (b0_6.xor b1) (b0_12.xor (b0.xor b1))
         (b0_1.xor b2) ((b0_11.xor b0).xor b2) ((b0_5.xor b1).xor b2) ((b0_7.xor (b0.xor b1)).xor b2) d ≤ 7 := by
  have hp := chkB0_all b0
  unfold chkB0 at hp
  rw [List.all_eq_true] at hp
  have hp1 := hp b1 (mem_allB4 b1)
  unfold chkPair at hp1
  dsimp only at hp1
  split at hp1
  · rename_i hs
    unfold cnt8
    rw [cnt4_xor_eq b0_4 (b0_13.xor b0) (b0_14.xor b1) (b0_15.xor (b0.xor b1)) b2 c,
        cnt4_xor_eq b0_1 (b0_11.xor b0) (b0_5.xor b1) (b0_7.xor (b0.xor b1)) b2 d]
    have h1 := cnt4_le_maxF4 b0_0 (b0_9.xor b0) (b0_2.xor b1) (b0_3.xor (b0.xor b1)) c
    have h2 := cnt4_le_maxF4 b0_4 (b0_13.xor b0) (b0_14.xor b1) (b0_15.xor (b0.xor b1)) (c.xor b2)
    have h3 := cnt4_le_maxF4 b0_10 (b0_8.xor b0) (b0_6.xor b1) (b0_12.xor (b0.xor b1)) d
    have h4 := cnt4_le_maxF4 b0_1 (b0_11.xor b0) (b0_5.xor b1) (b0_7.xor (b0.xor b1)) (d.xor b2)
    omega
  · rw [List.all_eq_true] at hp1
    have ht := hp1 b2 (mem_allB4 b2)
    unfold chkTriple at ht
    dsimp only at ht
    have hle := of_decide_eq_true ht
    have hc1 := cnt8_le_maxF8 b0_0 (b0_9.xor b0) (b0_2.xor b1) (b0_3.xor (b0.xor b1))
      (b0_4.xor b2) ((b0_13.xor b0).xor b2) ((b0_14.xor b1).xor b2) ((b0_15.xor (b0.xor b1)).xor b2) c
    have hc2 := cnt8_le_maxF8 b0_10 (b0_8.xor b0) (b0_6.xor b1) (b0_12.xor (b0.xor b1))
      (b0_1.xor b2) ((b0_11.xor b0).xor b2) ((b0_5.xor b1).xor b2) ((b0_7.xor (b0.xor b1)).xor b2) d
    omega

theorem xor_alg1 (u v c : BV4) : (u ^^^ c) ^^^ (v ^^^ c) ^^^ c = u ^^^ v ^^^ c := by
  rw [BitVec.xor_assoc u c, BitVec.xor_comm c (v ^^^ c), BitVec.xor_assoc v c c,
      BitVec.xor_self, BitVec.xor_zero, BitVec.xor_assoc]

theorem xor_alg2 (u v w c : BV4) : (u ^^^ v ^^^ c) ^^^ (w ^^^ c) ^^^ c = u ^^^ v ^^^ w ^^^ c :=
  xor_alg1 (u ^^^ v) w c

theorem xor_alg3 (u c b3 : BV4) : (b3 ^^^ c) ^^^ u ^^^ c = u ^^^ b3 := by
  rw [BitVec.xor_comm (b3 ^^^ c) u, BitVec.xor_assoc u (b3 ^^^ c) c,
      BitVec.xor_assoc b3 c c, BitVec.xor_self, BitVec.xor_zero]

theorem filter_compl_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter (fun x => !p x)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p h <;> simp <;> omega

theorem xor_eq_iff (u v c : BV4) : (u == v ^^^ c) = ((u ^^^ v) == c) := by
  by_cases h : u = v ^^^ c
  · subst h
    have h2 : (v ^^^ c) ^^^ v = c := by
      rw [BitVec.xor_comm v c, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [h2, beq_self_eq_true, beq_self_eq_true]
  · have h2 : u ^^^ v ≠ c := by
      intro heq; apply h
      rw [← heq, BitVec.xor_comm u v, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [beq_false_of_ne h, beq_false_of_ne h2]

theorem filter_len8 {α : Type} (p : α → Bool) (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    ([x0, x1, x2, x3, x4, x5, x6, x7].filter p).length =
    ((if p x0 then 1 else 0) + (if p x1 then 1 else 0) +
     (if p x2 then 1 else 0) + (if p x3 then 1 else 0)) +
    ((if p x4 then 1 else 0) + (if p x5 then 1 else 0) +
     (if p x6 then 1 else 0) + (if p x7 then 1 else 0)) := by
  simp only [List.filter_cons, List.filter_nil]
  cases p x0 <;> cases p x1 <;> cases p x2 <;> cases p x3 <;>
  cases p x4 <;> cases p x5 <;> cases p x6 <;> cases p x7 <;> rfl

theorem hamming_g_ge_9 (a : Map 4 4) (ha : Affine a) : 9 ≤ hamming g a := by
  let c := a (bv 0)
  let b0 := a (bv 1) ^^^ c
  let b1 := a (bv 2) ^^^ c
  let b2 := a (bv 4) ^^^ c
  let b3 := a (bv 8) ^^^ c
  have ha_eq : ∀ u v : BV4, a (u ^^^ v) = a u ^^^ a v ^^^ c := ha
  have h0 : a (bv 0) = c := rfl
  have h1 : a (bv 1) = b0 ^^^ c := by
    dsimp [b0]; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have h2 : a (bv 2) = b1 ^^^ c := by
    dsimp [b1]; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have h4 : a (bv 4) = b2 ^^^ c := by
    dsimp [b2]; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have h8 : a (bv 8) = c ^^^ b3 := by
    dsimp [b3]; rw [BitVec.xor_comm c (a (bv 8) ^^^ c), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have h3 : a (bv 3) = (b0 ^^^ b1) ^^^ c := by
    have := ha_eq (bv 1) (bv 2)
    have hx : bv 1 ^^^ bv 2 = bv 3 := by decide
    rw [hx, h1, h2] at this; rw [this, xor_alg1]
  have h5 : a (bv 5) = (b0 ^^^ b2) ^^^ c := by
    have := ha_eq (bv 1) (bv 4)
    have hx : bv 1 ^^^ bv 4 = bv 5 := by decide
    rw [hx, h1, h4] at this; rw [this, xor_alg1]
  have h6 : a (bv 6) = (b1 ^^^ b2) ^^^ c := by
    have := ha_eq (bv 2) (bv 4)
    have hx : bv 2 ^^^ bv 4 = bv 6 := by decide
    rw [hx, h2, h4] at this; rw [this, xor_alg1]
  have h7 : a (bv 7) = ((b0 ^^^ b1) ^^^ b2) ^^^ c := by
    have := ha_eq (bv 3) (bv 4)
    have hx : bv 3 ^^^ bv 4 = bv 7 := by decide
    rw [hx, h3, h4] at this; rw [this, xor_alg2]
  have h8' : a (bv 8) = b3 ^^^ c := by rw [h8, BitVec.xor_comm]
  have hhi : ∀ k : BV4, a (bv 8 ^^^ k) = a k ^^^ b3 := by
    intro k; rw [ha_eq (bv 8) k, h8', xor_alg3]
  have h9 : a (bv 9) = b0 ^^^ (c ^^^ b3) := by
    have := hhi (bv 1); have hx : bv 8 ^^^ bv 1 = bv 9 := by decide
    rw [hx, h1] at this; rw [this, BitVec.xor_assoc]
  have h10 : a (bv 10) = b1 ^^^ (c ^^^ b3) := by
    have := hhi (bv 2); have hx : bv 8 ^^^ bv 2 = bv 10 := by decide
    rw [hx, h2] at this; rw [this, BitVec.xor_assoc]
  have h11 : a (bv 11) = (b0 ^^^ b1) ^^^ (c ^^^ b3) := by
    have := hhi (bv 3); have hx : bv 8 ^^^ bv 3 = bv 11 := by decide
    rw [hx, h3] at this; rw [this, BitVec.xor_assoc]
  have h12 : a (bv 12) = b2 ^^^ (c ^^^ b3) := by
    have := hhi (bv 4); have hx : bv 8 ^^^ bv 4 = bv 12 := by decide
    rw [hx, h4] at this; rw [this, BitVec.xor_assoc]
  have h13 : a (bv 13) = (b0 ^^^ b2) ^^^ (c ^^^ b3) := by
    have := hhi (bv 5); have hx : bv 8 ^^^ bv 5 = bv 13 := by decide
    rw [hx, h5] at this; rw [this, BitVec.xor_assoc]
  have h14 : a (bv 14) = (b1 ^^^ b2) ^^^ (c ^^^ b3) := by
    have := hhi (bv 6); have hx : bv 8 ^^^ bv 6 = bv 14 := by decide
    rw [hx, h6] at this; rw [this, BitVec.xor_assoc]
  have h15 : a (bv 15) = ((b0 ^^^ b1) ^^^ b2) ^^^ (c ^^^ b3) := by
    have := hhi (bv 7); have hx : bv 8 ^^^ bv 7 = bv 15 := by decide
    rw [hx, h7] at this; rw [this, BitVec.xor_assoc]
  have hcompl := filter_compl_length (vectors 4) (fun x => g x == a x)
  have hlen16 : (vectors 4).length = 16 := by decide
  have hham : hamming g a + ((vectors 4).filter (fun x => g x == a x)).length = 16 := by
    unfold hamming
    have heq : (vectors 4).filter (fun x => g x != a x) =
        (vectors 4).filter (fun x => !(g x == a x)) := rfl
    rw [heq, hcompl, hlen16]
  have hsplit : vectors 4 =
      [bv 0, bv 1, bv 2, bv 3, bv 4, bv 5, bv 6, bv 7] ++
      [bv 8, bv 9, bv 10, bv 11, bv 12, bv 13, bv 14, bv 15] := by decide
  have hagree : ((vectors 4).filter (fun x => g x == a x)).length ≤ 7 := by
    rw [hsplit, List.filter_append, List.length_append, filter_len8, filter_len8]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    have hg0 : g (bv 0) = bv 0 := by decide
    have hg1 : g (bv 1) = bv 9 := by decide
    have hg2 : g (bv 2) = bv 2 := by decide
    have hg3 : g (bv 3) = bv 3 := by decide
    have hg4 : g (bv 4) = bv 4 := by decide
    have hg5 : g (bv 5) = bv 13 := by decide
    have hg6 : g (bv 6) = bv 14 := by decide
    have hg7 : g (bv 7) = bv 15 := by decide
    have hg8 : g (bv 8) = bv 10 := by decide
    have hg9 : g (bv 9) = bv 8 := by decide
    have hg10 : g (bv 10) = bv 6 := by decide
    have hg11 : g (bv 11) = bv 12 := by decide
    have hg12 : g (bv 12) = bv 1 := by decide
    have hg13 : g (bv 13) = bv 11 := by decide
    have hg14 : g (bv 14) = bv 5 := by decide
    have hg15 : g (bv 15) = bv 7 := by decide
    rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12, hg13, hg14, hg15]
    have h5a : bv 13 ^^^ (b0 ^^^ b2) = (bv 13 ^^^ b0) ^^^ b2 := (BitVec.xor_assoc _ _ _).symm
    have h6a : bv 14 ^^^ (b1 ^^^ b2) = (bv 14 ^^^ b1) ^^^ b2 := (BitVec.xor_assoc _ _ _).symm
    have h7a : bv 15 ^^^ ((b0 ^^^ b1) ^^^ b2) = (bv 15 ^^^ (b0 ^^^ b1)) ^^^ b2 := (BitVec.xor_assoc _ _ _).symm
    have h13a : bv 11 ^^^ (b0 ^^^ b2) = (bv 11 ^^^ b0) ^^^ b2 := (BitVec.xor_assoc _ _ _).symm
    have h14a : bv 5 ^^^ (b1 ^^^ b2) = (bv 5 ^^^ b1) ^^^ b2 := (BitVec.xor_assoc _ _ _).symm
    have h15a : bv 7 ^^^ ((b0 ^^^ b1) ^^^ b2) = (bv 7 ^^^ (b0 ^^^ b1)) ^^^ b2 := (BitVec.xor_assoc _ _ _).symm
    simp only [xor_eq_iff]
    rw [h5a, h6a, h7a, h13a, h14a, h15a]
    simp only [← toB4_eq_iff, toB4_xor]
    have t0 : toB4 (bv 0) = b0_0 := by decide
    have t1 : toB4 (bv 1) = b0_1 := by decide
    have t2 : toB4 (bv 2) = b0_2 := by decide
    have t3 : toB4 (bv 3) = b0_3 := by decide
    have t4 : toB4 (bv 4) = b0_4 := by decide
    have t5 : toB4 (bv 5) = b0_5 := by decide
    have t6 : toB4 (bv 6) = b0_6 := by decide
    have t7 : toB4 (bv 7) = b0_7 := by decide
    have t8 : toB4 (bv 8) = b0_8 := by decide
    have t9 : toB4 (bv 9) = b0_9 := by decide
    have t10 : toB4 (bv 10) = b0_10 := by decide
    have t11 : toB4 (bv 11) = b0_11 := by decide
    have t12 : toB4 (bv 12) = b0_12 := by decide
    have t13 : toB4 (bv 13) = b0_13 := by decide
    have t14 : toB4 (bv 14) = b0_14 := by decide
    have t15 : toB4 (bv 15) = b0_15 := by decide
    rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
    have hbd := count_sum_le_7 (toB4 b0) (toB4 b1) (toB4 b2) (toB4 c) ((toB4 b3).xor (toB4 c))
    unfold cnt8 cnt4 at hbd
    simp only [← b4_xor_cancel] at hbd
    exact hbd
  omega

theorem isMin_g_9 : IsMinimum g 9 :=
  ⟨⟨aG, affine_aG, hamming_g_aG⟩, hamming_g_ge_9⟩

end CS_C_CRYP_0049_Disproof

theorem BR.solution : ¬ Reserve.W18.CCZDistance.DistanceIsCCZInvariant := by
  intro hinv
  have hf9 : Reserve.W18.CCZDistance.IsMinimum CS_C_CRYP_0049_Disproof.f 9 :=
    (hinv 4 4 (by omega) (by omega)
      CS_C_CRYP_0049_Disproof.f CS_C_CRYP_0049_Disproof.g
      CS_C_CRYP_0049_Disproof.ccz_fg 9).mpr CS_C_CRYP_0049_Disproof.isMin_g_9
  exact CS_C_CRYP_0049_Disproof.not_min_f_9 hf9
