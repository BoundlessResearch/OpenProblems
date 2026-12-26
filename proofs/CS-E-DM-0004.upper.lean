import Boundless.Problems.Curated.ClusterLpGapCorrelationClustering
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace T4Proof

def powSq : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => powSq k (a * a)

def B : Nat := powSq 7 2 * powSq 4 2
def S0 : Nat := B
def S1 : Nat := S0 * S0
def S2 : Nat := S1 * S1
def S3 : Nat := S2 * S2

private lemma powSq_pos : ∀ k a, 0 < a → 0 < powSq k a
  | 0, _, ha => ha
  | k + 1, a, ha => powSq_pos k (a * a) (Nat.mul_pos ha ha)

private lemma B_pos : 0 < B :=
  Nat.mul_pos (powSq_pos 7 2 (by omega)) (powSq_pos 4 2 (by omega))

private lemma B_gt_one : 1 < B := by
  have h1 : 2 ≤ powSq 7 2 := by
    have hge : ∀ k a, 2 ≤ a → 2 ≤ powSq k a := by
      intro k
      induction k with
      | zero => intro a ha; exact ha
      | succ k ih => intro a ha; exact ih (a * a) (by nlinarith)
    exact hge 7 2 (by omega)
  have h2 : 1 ≤ powSq 4 2 := Nat.succ_le_of_lt (powSq_pos 4 2 (by omega))
  change 1 < powSq 7 2 * powSq 4 2
  nlinarith

private lemma S0_eq : S0 = B ^ 1 := (pow_one B).symm

private lemma S1_eq : S1 = B ^ 2 := by
  change B * B = B ^ 2
  ring

private lemma S2_eq : S2 = B ^ 4 := by
  change S1 * S1 = B ^ 4
  rw [S1_eq]
  ring

private lemma S3_eq : S3 = B ^ 8 := by
  change S2 * S2 = B ^ 8
  rw [S2_eq]
  ring

def c0 (p n : Nat) : Bool := Nat.ble n p

def c1 (p n : Nat) : Bool :=
  if Nat.beq n 0 then true
  else if c0 (p % S0) (n % S0) then c0 (p / S0) (n / S0) else false

def c2 (p n : Nat) : Bool :=
  if Nat.beq n 0 then true
  else if c1 (p % S1) (n % S1) then c1 (p / S1) (n / S1) else false

def c3 (p n : Nat) : Bool :=
  if Nat.beq n 0 then true
  else if c2 (p % S2) (n % S2) then c2 (p / S2) (n / S2) else false

def c4 (p n : Nat) : Bool :=
  if Nat.beq n 0 then true
  else if c3 (p % S3) (n % S3) then c3 (p / S3) (n / S3) else false

private lemma mod_pow_div_mod (x k i : Nat) (hi : i < k) :
    (x % B ^ k / B ^ i) % B = (x / B ^ i) % B := by
  have hBp : 0 < B := B_pos
  have hBi : 0 < B ^ i := Nat.pow_pos hBp
  have hk : k = i + (k - i) := by omega
  have h1 : k - i = 1 + (k - i - 1) := by omega
  have hpow : B ^ k = B ^ i * B ^ (k - i) := by rw [← pow_add, ← hk]
  have hdiv : x = B ^ i * (B ^ (k - i) * (x / B ^ k)) + x % B ^ k := by
    calc
      x = B ^ k * (x / B ^ k) + x % B ^ k := (Nat.div_add_mod x (B ^ k)).symm
      _ = B ^ i * (B ^ (k - i) * (x / B ^ k)) + x % B ^ k := by rw [hpow, mul_assoc]
  have hq : x / B ^ i = B ^ (k - i) * (x / B ^ k) + x % B ^ k / B ^ i := by
    conv_lhs => rw [hdiv]
    rw [Nat.mul_add_div hBi]
  rw [hq, h1, pow_add, pow_one, mul_assoc, Nat.mul_add_mod]

private lemma check_split {k p n : Nat}
    (hlo : ∀ i < k, (n % B ^ k / B ^ i) % B ≤ (p % B ^ k / B ^ i) % B)
    (hhi : ∀ i < k, (n / B ^ k / B ^ i) % B ≤ (p / B ^ k / B ^ i) % B) :
    ∀ i < 2 * k, (n / B ^ i) % B ≤ (p / B ^ i) % B := by
  intro i hi
  by_cases h : i < k
  · rw [← mod_pow_div_mod n k i h, ← mod_pow_div_mod p k i h]
    exact hlo i h
  · have hj : i - k < k := by omega
    have hik : i = k + (i - k) := by omega
    rw [hik, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact hhi (i - k) hj

private lemma div_lt_pow_of_lt {x k : Nat} (hx : x < B ^ (2 * k)) :
    x / B ^ k < B ^ k := by
  have hmul : B ^ (2 * k) = B ^ k * B ^ k := by
    rw [two_mul, pow_add]
  rw [hmul] at hx
  exact Nat.div_lt_of_lt_mul hx

private lemma nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private lemma nat_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private lemma bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢

private lemma c0_sound {p n : Nat} (hp : p < B ^ 1) (hn : n < B ^ 1)
    (h : c0 p n = true) : ∀ i < 1, (n / B ^ i) % B ≤ (p / B ^ i) % B := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [pow_zero, Nat.div_one]
  rw [pow_one] at hp hn
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hp]
  exact Nat.le_of_ble_eq_true h

private lemma c_step {k : Nat} {f : Nat → Nat → Bool}
    (hf : ∀ p n, p < B ^ k → n < B ^ k → f p n = true →
      ∀ i < k, (n / B ^ i) % B ≤ (p / B ^ i) % B)
    {s p n : Nat} (hs : s = B ^ k) (hp : p < B ^ (2 * k)) (hn : n < B ^ (2 * k))
    (h : (if Nat.beq n 0 then true
          else if f (p % s) (n % s) then f (p / s) (n / s) else false) = true) :
    ∀ i < 2 * k, (n / B ^ i) % B ≤ (p / B ^ i) % B := by
  cases h0 : Nat.beq n 0
  · rw [h0] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hlo
      rw [hs] at hlo h
      have hBk : 0 < B ^ k := Nat.pow_pos B_pos
      exact check_split
        (hf (p % B ^ k) (n % B ^ k) (Nat.mod_lt p hBk) (Nat.mod_lt n hBk) hlo)
        (hf (p / B ^ k) (n / B ^ k) (div_lt_pow_of_lt hp) (div_lt_pow_of_lt hn) h)
    · simp at h
  · have hn0 : n = 0 := Nat.eq_of_beq_eq_true h0
    subst hn0
    intro i _
    simp

private lemma c1_sound {p n : Nat} (hp : p < B ^ 2) (hn : n < B ^ 2)
    (h : c1 p n = true) : ∀ i < 2, (n / B ^ i) % B ≤ (p / B ^ i) % B :=
  c_step (fun _ _ => c0_sound) S0_eq hp hn h

private lemma c2_sound {p n : Nat} (hp : p < B ^ 4) (hn : n < B ^ 4)
    (h : c2 p n = true) : ∀ i < 4, (n / B ^ i) % B ≤ (p / B ^ i) % B :=
  c_step (fun _ _ => c1_sound) S1_eq hp hn h

private lemma c3_sound {p n : Nat} (hp : p < B ^ 8) (hn : n < B ^ 8)
    (h : c3 p n = true) : ∀ i < 8, (n / B ^ i) % B ≤ (p / B ^ i) % B :=
  c_step (fun _ _ => c2_sound) S2_eq hp hn h

private lemma c4_sound {p n : Nat} (hp : p < B ^ 16) (hn : n < B ^ 16)
    (h : c4 p n = true) : ∀ i < 16, (n / B ^ i) % B ≤ (p / B ^ i) % B :=
  c_step (fun _ _ => c3_sound) S3_eq hp hn h

def Valid1 : Nat → Nat → Nat → Prop
  | 0, b, v => v ≤ b ∧ b < B
  | d + 1, b, v => v % B ≤ b ∧ b < B ∧ Valid1 d b (v / B)

def evalHom1 (x y : ℝ) : Nat → Nat → ℝ
  | 0, v => (v : ℝ)
  | d + 1, v => ((v % B : Nat) : ℝ) * y ^ (d + 1) + x * evalHom1 x y d (v / B)

private lemma valid1_lt_pow : ∀ {d b v}, Valid1 d b v → v < B ^ (d + 1)
  | 0, _, _, ⟨h1, h2⟩ => by rw [pow_one]; omega
  | d + 1, _, v, ⟨h1, h2, h3⟩ => by
    have ih := valid1_lt_pow h3
    have hdiv := Nat.div_add_mod v B
    have hmod : v % B < B := by omega
    have hpow : B ^ (d + 2) = B * B ^ (d + 1) := by ring
    rw [hpow]
    nlinarith

private lemma valid1_lt_16 {d b v : Nat} (hd : d < 16) (hv : Valid1 d b v) :
    v < B ^ 16 := by
  have h1 : v < B ^ (d + 1) := valid1_lt_pow hv
  have h2 : B ^ (d + 1) ≤ B ^ 16 := Nat.pow_le_pow_right B_pos (by omega)
  exact lt_of_lt_of_le h1 h2

private lemma valid1_zero : ∀ (d : Nat), Valid1 d 0 0
  | 0 => ⟨le_rfl, B_pos⟩
  | d + 1 => ⟨by simp, B_pos, by simpa using valid1_zero d⟩

private lemma evalHom1_zero (x y : ℝ) : ∀ (d : Nat), evalHom1 x y d 0 = 0
  | 0 => by simp [evalHom1]
  | d + 1 => by simp [evalHom1, evalHom1_zero x y d]

private lemma valid1_mono : ∀ {d b1 b2 v}, b1 ≤ b2 → b2 < B → Valid1 d b1 v → Valid1 d b2 v
  | 0, _, _, _, h12, hb2, ⟨h1, _⟩ => ⟨le_trans h1 h12, hb2⟩
  | _ + 1, _, _, _, h12, hb2, ⟨h1, _, h3⟩ => ⟨le_trans h1 h12, hb2, valid1_mono h12 hb2 h3⟩

private lemma valid1_add (x y : ℝ) :
    ∀ {d b1 b2 u v}, Valid1 d b1 u → Valid1 d b2 v → b1 + b2 < B →
      Valid1 d (b1 + b2) (u + v) ∧
      evalHom1 x y d (u + v) = evalHom1 x y d u + evalHom1 x y d v
  | 0, _, _, _, _, ⟨hu, _⟩, ⟨hv, _⟩, hb => by
    refine ⟨⟨by omega, hb⟩, ?_⟩
    simp [evalHom1]
  | d + 1, _, _, u, v, ⟨hu1, _, hu2⟩, ⟨hv1, _, hv2⟩, hb => by
    have hBp : 0 < B := B_pos
    have hsum : u % B + v % B < B := by omega
    have hmod : (u + v) % B = u % B + v % B := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hsum]
    have hdiv : (u + v) / B = u / B + v / B := by
      have heq : u + v = B * (u / B + v / B) + (u % B + v % B) := by
        have h1 := Nat.div_add_mod u B
        have h2 := Nat.div_add_mod v B
        linarith
      conv_lhs => rw [heq]
      rw [Nat.mul_add_div hBp, Nat.div_eq_of_lt hsum, Nat.add_zero]
    have ⟨ihv, ihe⟩ := valid1_add x y hu2 hv2 hb
    refine ⟨⟨by rw [hmod]; omega, hb, by rw [hdiv]; exact ihv⟩, ?_⟩
    simp only [evalHom1, hmod, hdiv, ihe, Nat.cast_add]
    ring

private lemma valid1_scale (x y : ℝ) (c : Nat) :
    ∀ {d b v}, Valid1 d b v → c * b < B →
      Valid1 d (c * b) (c * v) ∧ evalHom1 x y d (c * v) = (c : ℝ) * evalHom1 x y d v
  | 0, _, _, ⟨hv, _⟩, hb => by
    refine ⟨⟨Nat.mul_le_mul_left c hv, hb⟩, ?_⟩
    simp [evalHom1]
  | d + 1, _, v, ⟨hv1, _, hv2⟩, hb => by
    have hBp : 0 < B := B_pos
    have hprod : c * (v % B) < B := lt_of_le_of_lt (Nat.mul_le_mul_left c hv1) hb
    have heq : c * v = B * (c * (v / B)) + c * (v % B) := by
      have h1 := Nat.div_add_mod v B
      nlinarith
    have hmod : (c * v) % B = c * (v % B) := by
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hprod]
    have hdiv : (c * v) / B = c * (v / B) := by
      conv_lhs => rw [heq]
      rw [Nat.mul_add_div hBp, Nat.div_eq_of_lt hprod, Nat.add_zero]
    have ⟨ihv, ihe⟩ := valid1_scale x y c hv2 hb
    refine ⟨⟨by rw [hmod]; exact Nat.mul_le_mul_left c hv1, hb, by rw [hdiv]; exact ihv⟩, ?_⟩
    simp only [evalHom1, hmod, hdiv, ihe, Nat.cast_mul]
    ring

private lemma valid1_shift (x y : ℝ) {d b v : Nat} (hv : Valid1 d b v) :
    Valid1 (d + 1) b (B * v) ∧ evalHom1 x y (d + 1) (B * v) = x * evalHom1 x y d v := by
  have hb : b < B := by
    cases d with
    | zero => exact hv.2
    | succ _ => exact hv.2.1
  have hBp : 0 < B := B_pos
  have hmod : (B * v) % B = 0 := Nat.mul_mod_right B v
  have hdiv : (B * v) / B = v := Nat.mul_div_right v hBp
  refine ⟨⟨by rw [hmod]; exact Nat.zero_le b, hb, by rw [hdiv]; exact hv⟩, ?_⟩
  simp only [evalHom1, hmod, hdiv, Nat.cast_zero, zero_mul, zero_add]

private lemma valid1_liftY (x y : ℝ) :
    ∀ {d b v}, Valid1 d b v →
      Valid1 (d + 1) b v ∧ evalHom1 x y (d + 1) v = y * evalHom1 x y d v
  | 0, b, v, ⟨h1, h2⟩ => by
    have hv : v < B := lt_of_le_of_lt h1 h2
    have hmod : v % B = v := Nat.mod_eq_of_lt hv
    have hdiv : v / B = 0 := Nat.div_eq_of_lt hv
    refine ⟨⟨by rw [hmod]; exact h1, h2, by rw [hdiv]; exact ⟨Nat.zero_le b, h2⟩⟩, ?_⟩
    simp only [evalHom1, hmod, hdiv, Nat.cast_zero, mul_zero, add_zero]
    ring
  | d + 1, _, v, ⟨h1, h2, h3⟩ => by
    have ⟨ihv, ihe⟩ := valid1_liftY x y h3
    refine ⟨⟨h1, h2, ihv⟩, ?_⟩
    change ((v % B : Nat) : ℝ) * y ^ (d + 2) + x * evalHom1 x y (d + 1) (v / B) =
      y * (((v % B : Nat) : ℝ) * y ^ (d + 1) + x * evalHom1 x y d (v / B))
    rw [ihe]
    ring

private lemma valid1_mulLin (x y : ℝ) (cb ca : Nat) {d b v : Nat}
    (hv : Valid1 d b v) (hb : (cb + ca) * b < B) :
    Valid1 (d + 1) ((cb + ca) * b) ((cb + ca * B) * v) ∧
    evalHom1 x y (d + 1) ((cb + ca * B) * v) =
      ((cb : ℝ) * y + (ca : ℝ) * x) * evalHom1 x y d v := by
  have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
  have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
  have ⟨hs1, he1⟩ := valid1_scale x y cb hv hcb
  have ⟨hl1, hel1⟩ := valid1_liftY x y hs1
  have ⟨hs2, he2⟩ := valid1_scale x y ca hv hca
  have ⟨hsh, hesh⟩ := valid1_shift x y hs2
  have hsum_b : cb * b + ca * b < B := by rwa [← Nat.add_mul]
  have ⟨hadd_v, hadd_e⟩ := valid1_add x y hl1 hsh hsum_b
  have heq_n : (cb + ca * B) * v = cb * v + B * (ca * v) := by ring
  have heq_b : cb * b + ca * b = (cb + ca) * b := by ring
  rw [heq_n, ← heq_b]
  refine ⟨hadd_v, ?_⟩
  rw [hadd_e, hel1, he1, hesh, he2]
  ring

private lemma evalHom1_le_of_digits {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ {d bp bn p n}, Valid1 d bp p → Valid1 d bn n →
      (∀ i ≤ d, (n / B ^ i) % B ≤ (p / B ^ i) % B) →
      evalHom1 x y d n ≤ evalHom1 x y d p
  | 0, _, _, p, n, ⟨hp1, hp2⟩, ⟨hn1, hn2⟩, hdig => by
    have h0 := hdig 0 le_rfl
    simp only [pow_zero, Nat.div_one] at h0
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hn1 hn2),
        Nat.mod_eq_of_lt (lt_of_le_of_lt hp1 hp2)] at h0
    exact Nat.cast_le.mpr h0
  | d + 1, _, _, p, n, ⟨_, _, hp3⟩, ⟨_, _, hn3⟩, hdig => by
    have h0 : n % B ≤ p % B := by
      have := hdig 0 (Nat.zero_le _)
      simpa using this
    have hrest : ∀ i ≤ d, (n / B / B ^ i) % B ≤ (p / B / B ^ i) % B := by
      intro i hi
      have := hdig (i + 1) (Nat.succ_le_succ hi)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have ih := evalHom1_le_of_digits hx hy hp3 hn3 hrest
    simp only [evalHom1]
    have hy_pow : 0 ≤ y ^ (d + 1) := pow_nonneg hy _
    have hc : ((n % B : Nat) : ℝ) ≤ ((p % B : Nat) : ℝ) := Nat.cast_le.mpr h0
    nlinarith

structure SP where
  p : Nat
  n : Nat

def sp0 : SP := ⟨0, 0⟩

def ValidSP (d b : Nat) (s : SP) : Prop := Valid1 d b s.p ∧ Valid1 d b s.n

def evalSP1 (x y : ℝ) (d : Nat) (s : SP) : ℝ :=
  evalHom1 x y d s.p - evalHom1 x y d s.n

private lemma evalSP1_nonneg_of_c4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {d b : Nat} (hd : d < 16) {s : SP} (hs : ValidSP d b s)
    (hc : c4 s.p s.n = true) : 0 ≤ evalSP1 x y d s := by
  have hp16 := valid1_lt_16 hd hs.1
  have hn16 := valid1_lt_16 hd hs.2
  have hdig := c4_sound hp16 hn16 hc
  have hle := evalHom1_le_of_digits hx hy hs.1 hs.2 (fun i hi => hdig i (by omega))
  unfold evalSP1
  linarith

structure SPB where
  s : SP
  cap : Nat
  ok : Bool

def spbOne : SPB := ⟨⟨1, 0⟩, 1, true⟩

def spbAdd (a b : SPB) : SPB :=
  let nc := a.cap + b.cap
  ⟨⟨a.s.p + b.s.p, a.s.n + b.s.n⟩, nc, a.ok && b.ok && Nat.blt nc B⟩

def spbSub (a b : SPB) : SPB :=
  let nc := a.cap + b.cap
  ⟨⟨a.s.p + b.s.n, a.s.n + b.s.p⟩, nc, a.ok && b.ok && Nat.blt nc B⟩

def spbScale (c : Nat) (a : SPB) : SPB :=
  let nc := c * a.cap
  ⟨⟨c * a.s.p, c * a.s.n⟩, nc, a.ok && Nat.blt nc B⟩

def spbMulLin (cb ca : Nat) (a : SPB) : SPB :=
  let m := cb + ca * B
  let nc := (cb + ca) * a.cap
  ⟨⟨m * a.s.p, m * a.s.n⟩, nc, a.ok && Nat.blt nc B⟩

def spbLift : Nat → SPB → SPB
  | 0, a => a
  | k + 1, a => spbLift k (spbMulLin 1 1 a)

private lemma spbOne_spec (x y : ℝ) :
    ValidSP 0 spbOne.cap spbOne.s ∧ evalSP1 x y 0 spbOne.s = 1 := by
  refine ⟨⟨⟨le_rfl, B_gt_one⟩, ⟨Nat.zero_le 1, B_gt_one⟩⟩, ?_⟩
  simp [evalSP1, evalHom1, spbOne]

private lemma spbAdd_spec (x y : ℝ) {d : Nat} {a b : SPB} {va vb : ℝ}
    (ha : a.ok = true → ValidSP d a.cap a.s ∧ evalSP1 x y d a.s = va)
    (hb : b.ok = true → ValidSP d b.cap b.s ∧ evalSP1 x y d b.s = vb)
    (hok : (spbAdd a b).ok = true) :
    ValidSP d (spbAdd a b).cap (spbAdd a b).s ∧ evalSP1 x y d (spbAdd a b).s = va + vb := by
  unfold spbAdd at hok ⊢
  obtain ⟨hab, hlt⟩ := bool_and_true hok
  obtain ⟨haok, hbok⟩ := bool_and_true hab
  have hB := nat_blt_true hlt
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hvb, heb⟩ := hb hbok
  obtain ⟨hpv, hpe⟩ := valid1_add x y hva.1 hvb.1 hB
  obtain ⟨hnv, hne⟩ := valid1_add x y hva.2 hvb.2 hB
  refine ⟨⟨hpv, hnv⟩, ?_⟩
  simp only [evalSP1, hpe, hne]
  rw [← hea, ← heb]
  unfold evalSP1
  ring

private lemma spbSub_spec (x y : ℝ) {d : Nat} {a b : SPB} {va vb : ℝ}
    (ha : a.ok = true → ValidSP d a.cap a.s ∧ evalSP1 x y d a.s = va)
    (hb : b.ok = true → ValidSP d b.cap b.s ∧ evalSP1 x y d b.s = vb)
    (hok : (spbSub a b).ok = true) :
    ValidSP d (spbSub a b).cap (spbSub a b).s ∧ evalSP1 x y d (spbSub a b).s = va - vb := by
  unfold spbSub at hok ⊢
  obtain ⟨hab, hlt⟩ := bool_and_true hok
  obtain ⟨haok, hbok⟩ := bool_and_true hab
  have hB := nat_blt_true hlt
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hvb, heb⟩ := hb hbok
  obtain ⟨hpv, hpe⟩ := valid1_add x y hva.1 hvb.2 hB
  obtain ⟨hnv, hne⟩ := valid1_add x y hva.2 hvb.1 hB
  refine ⟨⟨hpv, hnv⟩, ?_⟩
  simp only [evalSP1, hpe, hne]
  rw [← hea, ← heb]
  unfold evalSP1
  ring

private lemma spbScale_spec (x y : ℝ) (c : Nat) {d : Nat} {a : SPB} {va : ℝ}
    (ha : a.ok = true → ValidSP d a.cap a.s ∧ evalSP1 x y d a.s = va)
    (hok : (spbScale c a).ok = true) :
    ValidSP d (spbScale c a).cap (spbScale c a).s ∧
    evalSP1 x y d (spbScale c a).s = (c : ℝ) * va := by
  unfold spbScale at hok ⊢
  obtain ⟨haok, hlt⟩ := bool_and_true hok
  have hB := nat_blt_true hlt
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hpv, hpe⟩ := valid1_scale x y c hva.1 hB
  obtain ⟨hnv, hne⟩ := valid1_scale x y c hva.2 hB
  refine ⟨⟨hpv, hnv⟩, ?_⟩
  simp only [evalSP1, hpe, hne]
  rw [← hea]
  unfold evalSP1
  ring

private lemma spbMulLin_spec (x y : ℝ) (cb ca : Nat) {d : Nat} {a : SPB} {va : ℝ}
    (ha : a.ok = true → ValidSP d a.cap a.s ∧ evalSP1 x y d a.s = va)
    (hok : (spbMulLin cb ca a).ok = true) :
    ValidSP (d + 1) (spbMulLin cb ca a).cap (spbMulLin cb ca a).s ∧
    evalSP1 x y (d + 1) (spbMulLin cb ca a).s = ((cb : ℝ) * y + (ca : ℝ) * x) * va := by
  unfold spbMulLin at hok ⊢
  obtain ⟨haok, hlt⟩ := bool_and_true hok
  have hB := nat_blt_true hlt
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hpv, hpe⟩ := valid1_mulLin x y cb ca hva.1 hB
  obtain ⟨hnv, hne⟩ := valid1_mulLin x y cb ca hva.2 hB
  refine ⟨⟨hpv, hnv⟩, ?_⟩
  simp only [evalSP1, hpe, hne]
  rw [← hea]
  unfold evalSP1
  ring

private lemma spbLift_spec {x y : ℝ} (hxy : x + y = 1) :
    ∀ k {d : Nat} {a : SPB} {va : ℝ},
      (a.ok = true → ValidSP d a.cap a.s ∧ evalSP1 x y d a.s = va) →
      (spbLift k a).ok = true →
      ValidSP (d + k) (spbLift k a).cap (spbLift k a).s ∧
      evalSP1 x y (d + k) (spbLift k a).s = va
  | 0, _, _, _, ha, hok => by simpa [spbLift] using ha hok
  | k + 1, d, a, va, ha, hok => by
    have h1 : (spbMulLin 1 1 a).ok = true →
        ValidSP (d + 1) (spbMulLin 1 1 a).cap (spbMulLin 1 1 a).s ∧
        evalSP1 x y (d + 1) (spbMulLin 1 1 a).s = va := by
      intro hm
      obtain ⟨hv, he⟩ := spbMulLin_spec x y 1 1 ha hm
      refine ⟨hv, ?_⟩
      rw [he]
      have h11 : ((1 : Nat) : ℝ) * y + ((1 : Nat) : ℝ) * x = 1 := by
        simp only [Nat.cast_one, one_mul]; linarith
      rw [h11, one_mul]
    have h2 := spbLift_spec hxy k h1 hok
    have hd : d + 1 + k = d + (k + 1) := by omega
    simpa [spbLift, hd] using h2

noncomputable def qVal (y : ℝ) : ℝ := max 0 (min 1 ((13 / 6 : ℝ) * (y - 1 / 2)))

noncomputable def muVal (s : Bool) (y : ℝ) : ℝ :=
  if s then y + (1 - y) * qVal y else min ((3 / 2 : ℝ) * y) (2 * y - y ^ 2)

noncomputable def gammaVal (s : Bool) (y : ℝ) : ℝ :=
  if s then 1 - qVal y else 0

def thetaBase (s : Bool) (y : ℝ) : ℝ :=
  if s then y * (1 - y) ^ 2 else 0

noncomputable def budVal (s : Bool) (y : ℝ) : ℝ :=
  if s then 2 * (2773 / 1227 : ℝ) * (1 - y) ^ 2 / (2 - y)
  else (2773 / 1227 : ℝ) * y * (3 - 2 * y) / (2 - y)

noncomputable def kappaVal (s : Bool) (y : ℝ) : ℝ :=
  if s then 2 * (1 - y) / (2 - y) else y / (2 - y)

def lpVal (s : Bool) (y : ℝ) : ℝ :=
  if s then 1 - y else y

noncomputable def JVal (s1 s2 : Bool) (y1 y2 t : ℝ) : ℝ :=
  muVal s1 y1 * muVal s2 y2 + gammaVal s1 y1 * gammaVal s2 y2 * (t - y1 * y2)

noncomputable def payTri (s1 s2 s3 : Bool) (y1 y2 t : ℝ) : ℝ :=
  if s3 then muVal s1 y1 + muVal s2 y2 - 2 * JVal s1 s2 y1 y2 t
  else JVal s1 s2 y1 y2 t

noncomputable def relTri (s1 s2 s3 : Bool) (y1 y2 y3 t : ℝ) : ℝ :=
  (muVal s1 y1 + muVal s2 y2 - JVal s1 s2 y1 y2 t) * budVal s3 y3

noncomputable def DTri (s0 s1 s2 : Bool) (y0 y1 y2 t : ℝ) : ℝ :=
  (relTri s1 s2 s0 y1 y2 y0 t - payTri s1 s2 s0 y1 y2 t) +
  (relTri s2 s0 s1 y2 y0 y1 t - payTri s2 s0 s1 y2 y0 t) +
  (relTri s0 s1 s2 y0 y1 y2 t - payTri s0 s1 s2 y0 y1 t)

noncomputable def VTri (s0 s1 s2 : Bool) (y0 y1 y2 t : ℝ) : ℝ :=
  2 * (1012 / 25 : ℝ) * (
    thetaBase s1 y1 * thetaBase s2 y2 * (t - y1 * y2) +
    thetaBase s2 y2 * thetaBase s0 y0 * (t - y2 * y0) +
    thetaBase s0 y0 * thetaBase s1 y1 * (t - y0 * y1))

noncomputable def DPair (s : Bool) (y : ℝ) : ℝ :=
  2 * (budVal s y - (if s then 1 - muVal s y else muVal s y))

noncomputable def VPair (s : Bool) (y : ℝ) : ℝ :=
  2 * (1012 / 25 : ℝ) * (thetaBase s y) ^ 2 * y * (1 - y)

def pieceSign : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | _ + 3 => false

def InPiece (p : Nat) (y : ℝ) : Prop :=
  match p with
  | 0 => 0 ≤ y ∧ y ≤ 1 / 2
  | 1 => 1 / 2 ≤ y ∧ y ≤ 25 / 26
  | 2 => 25 / 26 ≤ y ∧ y ≤ 1
  | 3 => 0 ≤ y ∧ y ≤ 1 / 2
  | _ => 1 / 2 ≤ y ∧ y ≤ 1

lemma budget_combo_identity (s : Bool) {y : ℝ} (hy1 : y ≤ 1) :
    (2773 / 4000 : ℝ) * kappaVal s y + (1227 / 4000 : ℝ) * budVal s y =
    (13865 / 10000 : ℝ) * lpVal s y := by
  have h2 : (2 : ℝ) - y ≠ 0 := by linarith
  cases s <;> simp only [kappaVal, budVal, lpVal, Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [h2] <;> ring

lemma qVal_P0 {y : ℝ} (h : y ≤ 1 / 2) : qVal y = 0 := by
  unfold qVal
  have h1 : (13 / 6 : ℝ) * (y - 1 / 2) ≤ 0 := by linarith
  have h2 : min (1 : ℝ) ((13 / 6 : ℝ) * (y - 1 / 2)) ≤ 0 := le_trans (min_le_right _ _) h1
  exact max_eq_left h2

lemma qVal_P1 {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 25 / 26) :
    qVal y = (13 / 6 : ℝ) * (y - 1 / 2) := by
  unfold qVal
  have ha : 0 ≤ (13 / 6 : ℝ) * (y - 1 / 2) := by linarith
  have hb : (13 / 6 : ℝ) * (y - 1 / 2) ≤ 1 := by linarith
  rw [min_eq_right hb, max_eq_right ha]

lemma qVal_P2 {y : ℝ} (h : 25 / 26 ≤ y) : qVal y = 1 := by
  unfold qVal
  have hb : 1 ≤ (13 / 6 : ℝ) * (y - 1 / 2) := by linarith
  rw [min_eq_left hb]
  norm_num

lemma muVal_P0 {y : ℝ} (h : y ≤ 1 / 2) : muVal true y = y := by
  simp [muVal, qVal_P0 h]

lemma muVal_P1 {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 25 / 26) :
    muVal true y = y + (1 - y) * ((13 / 6 : ℝ) * (y - 1 / 2)) := by
  simp [muVal, qVal_P1 h1 h2]

lemma muVal_P2 {y : ℝ} (h : 25 / 26 ≤ y) : muVal true y = 1 := by
  simp [muVal, qVal_P2 h]

lemma gammaVal_P0 {y : ℝ} (h : y ≤ 1 / 2) : gammaVal true y = 1 := by
  simp [gammaVal, qVal_P0 h]

lemma gammaVal_P1 {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 25 / 26) :
    gammaVal true y = 1 - (13 / 6 : ℝ) * (y - 1 / 2) := by
  simp [gammaVal, qVal_P1 h1 h2]

lemma gammaVal_P2 {y : ℝ} (h : 25 / 26 ≤ y) : gammaVal true y = 0 := by
  simp [gammaVal, qVal_P2 h]

lemma muVal_N0 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    muVal false y = (3 / 2 : ℝ) * y := by
  simp only [muVal, Bool.false_eq_true, ↓reduceIte]
  exact min_eq_left (by nlinarith)

lemma muVal_N1 {y : ℝ} (h0 : 1 / 2 ≤ y) :
    muVal false y = 2 * y - y ^ 2 := by
  simp only [muVal, Bool.false_eq_true, ↓reduceIte]
  exact min_eq_right (by nlinarith)

lemma coin_bounds (s : Bool) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (a : Bool) :
    let p := muVal s y + gammaVal s y * ((if a then (1 : ℝ) else 0) - y)
    0 ≤ p ∧ p ≤ 1 := by
  cases s
  · simp only [gammaVal, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    by_cases h : y ≤ 1 / 2
    · rw [muVal_N0 hy0 h]; constructor <;> linarith
    · rw [muVal_N1 (by linarith)]; constructor <;> nlinarith
  · cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, muVal, gammaVal]
      have hsimp : y + (1 - y) * qVal y + (1 - qVal y) * -y = qVal y := by ring
      rw [hsimp]
      unfold qVal
      constructor
      · exact le_max_left 0 _
      · exact max_le (by norm_num) (min_le_left 1 _)
    · simp only [↓reduceIte, muVal, gammaVal]
      have hsimp : y + (1 - y) * qVal y + (1 - qVal y) * (1 - y) = 1 := by ring
      rw [hsimp]
      exact ⟨by norm_num, le_rfl⟩

def pairMu12 : Nat → Nat → Nat → Nat → SPB
  | 0, q, l, r => spbScale (12 * q) (spbLift 1 (spbMulLin l r spbOne))
  | 1, q, l, r =>
    let t1 := spbScale (12 * q) (spbLift 1 (spbMulLin l r spbOne))
    let t2 := spbMulLin (q - l) (q - r) (spbMulLin (26 * l - 13 * q) (26 * r - 13 * q) spbOne)
    spbAdd t1 t2
  | 2, q, _, _ => spbScale (12 * q * q) (spbLift 2 spbOne)
  | 3, q, l, r => spbScale (18 * q) (spbLift 1 (spbMulLin l r spbOne))
  | _ + 4, q, l, r => spbScale 12 (spbMulLin l r (spbMulLin (2 * q - l) (2 * q - r) spbOne))

def pairResPos (p q l r : Nat) : SPB :=
  let omL := q - l
  let omR := q - r
  let tmL := 2 * q - l
  let tmR := 2 * q - r
  let bud := spbScale (12 * 25 * 5546 * q ^ 7)
    (spbLift 7 (spbMulLin omL omR (spbMulLin omL omR spbOne)))
  let pay12 := spbSub (spbScale (12 * q * q) (spbLift 2 spbOne)) (pairMu12 p q l r)
  let pay := spbScale (1227 * 25 * q ^ 6) (spbLift 6 (spbMulLin tmL tmR pay12))
  let v1 := spbMulLin l r (spbMulLin l r (spbMulLin l r spbOne))
  let v2 := spbMulLin omL omR (spbMulLin omL omR
    (spbMulLin omL omR (spbMulLin omL omR (spbMulLin omL omR v1))))
  let var := spbScale (12 * 1227 * 1012) (spbMulLin tmL tmR v2)
  spbSub (spbSub bud pay) var

def pairResNeg (p q l r : Nat) : SPB :=
  let bud := spbScale (12 * 25 * 2773 * q)
    (spbLift 1 (spbMulLin l r (spbMulLin (3 * q - 2 * l) (3 * q - 2 * r) spbOne)))
  let pay := spbScale (1227 * 25) (spbMulLin (2 * q - l) (2 * q - r) (pairMu12 p q l r))
  spbSub bud pay

def checkPair1D (p q l r : Nat) : Bool :=
  if !Nat.blt 0 q then false
  else if !Nat.ble l r then false
  else if !Nat.ble r q then false
  else if Nat.beq p 1 && (!Nat.ble (13 * q) (26 * l) || !Nat.ble (26 * r) (25 * q)) then false
  else
    let res := if Nat.ble p 2 then pairResPos p q l r else pairResNeg p q l r
    res.ok && c4 res.s.p res.s.n

private lemma exists_ab_of_interval {q l r : Nat} {y : ℝ}
    (hq : 0 < q) (hlr : l ≤ r) (hyl : (l : ℝ) / q ≤ y) (hyr : y ≤ (r : ℝ) / q) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ (l : ℝ) * b + (r : ℝ) * a = (q : ℝ) * y := by
  have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases heq : l = r
  · subst heq
    refine ⟨0, 1, le_rfl, by norm_num, by ring, ?_⟩
    have hy : y = (l : ℝ) / q := le_antisymm hyr hyl
    rw [hy]
    field_simp [ne_of_gt hqp]
    ring
  · have hlt : (l : ℝ) < (r : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_ne hlr heq)
    have hden : (0 : ℝ) < (r : ℝ) - (l : ℝ) := by linarith
    refine ⟨((q : ℝ) * y - (l : ℝ)) / ((r : ℝ) - (l : ℝ)),
            ((r : ℝ) - (q : ℝ) * y) / ((r : ℝ) - (l : ℝ)), ?_, ?_, ?_, ?_⟩
    · apply div_nonneg _ (le_of_lt hden)
      have := (div_le_iff₀ hqp).mp hyl; linarith
    · apply div_nonneg _ (le_of_lt hden)
      have := (le_div_iff₀ hqp).mp hyr; linarith
    · field_simp [ne_of_gt hden]; ring
    · field_simp [ne_of_gt hden]; ring

private lemma cast_sub_nat {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : ℝ) = (a : ℝ) - (b : ℝ) :=
  Nat.cast_sub h

private lemma pairMu12_spec (p q l r : Nat) {a b y : ℝ}
    (hab : a + b = 1) (hlr : l ≤ r) (hrq : r ≤ q)
    (hp1 : p = 1 → 13 * q ≤ 26 * l ∧ 26 * r ≤ 25 * q)
    (hyab : (l : ℝ) * b + (r : ℝ) * a = (q : ℝ) * y)
    (hp : InPiece p y) (hok : (pairMu12 p q l r).ok = true) :
    ValidSP 2 (pairMu12 p q l r).cap (pairMu12 p q l r).s ∧
    evalSP1 a b 2 (pairMu12 p q l r).s = 12 * (q : ℝ) ^ 2 * muVal (pieceSign p) y := by
  have hlq : l ≤ q := le_trans hlr hrq
  have hOM : ((q - l : Nat) : ℝ) * b + ((q - r : Nat) : ℝ) * a = (q : ℝ) * (1 - y) := by
    rw [cast_sub_nat hlq, cast_sub_nat hrq]; nlinarith
  have hTM : ((2 * q - l : Nat) : ℝ) * b + ((2 * q - r : Nat) : ℝ) * a =
      (q : ℝ) * (2 - y) := by
    rw [cast_sub_nat (by omega : l ≤ 2 * q), cast_sub_nat (by omega : r ≤ 2 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
  match p with
  | 0 =>
    simp only [pairMu12] at hok ⊢
    have h1 := spbScale_spec a b (12 * q) (spbLift_spec hab 1
      (spbMulLin_spec a b l r (fun _ => spbOne_spec a b))) hok
    refine ⟨h1.1, ?_⟩
    have h2 : evalSP1 a b 2 (spbScale (12 * q) (spbLift 1 (spbMulLin l r spbOne))).s =
        ↑(12 * q) * ((↑l * b + ↑r * a) * 1) := h1.2
    rw [h2, mul_one, hyab, pieceSign, muVal_P0 hp.2]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 1 =>
    simp only [pairMu12] at hok ⊢
    have hp1c := hp1 rfl
    have hR : ((26 * l - 13 * q : Nat) : ℝ) * b + ((26 * r - 13 * q : Nat) : ℝ) * a =
        (q : ℝ) * (26 * y - 13) := by
      rw [cast_sub_nat hp1c.1, cast_sub_nat (by omega : 13 * q ≤ 26 * r)]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
    have h1 := spbAdd_spec a b
      (spbScale_spec a b (12 * q) (spbLift_spec hab 1
        (spbMulLin_spec a b l r (fun _ => spbOne_spec a b))))
      (spbMulLin_spec a b (q - l) (q - r)
        (spbMulLin_spec a b (26 * l - 13 * q) (26 * r - 13 * q)
          (fun _ => spbOne_spec a b))) hok
    refine ⟨h1.1, ?_⟩
    have h2 : evalSP1 a b 2 _ = _ := h1.2
    rw [h2, mul_one, mul_one, hyab, hOM, hR, pieceSign, muVal_P1 hp.1 hp.2]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 2 =>
    simp only [pairMu12] at hok ⊢
    have h1 := spbScale_spec a b (12 * q * q)
      (spbLift_spec hab 2 (fun _ => spbOne_spec a b)) hok
    refine ⟨h1.1, ?_⟩
    have h2 : evalSP1 a b 2 _ = _ := h1.2
    rw [h2, pieceSign, muVal_P2 hp.1]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 3 =>
    simp only [pairMu12] at hok ⊢
    have h1 := spbScale_spec a b (18 * q) (spbLift_spec hab 1
      (spbMulLin_spec a b l r (fun _ => spbOne_spec a b))) hok
    refine ⟨h1.1, ?_⟩
    have h2 : evalSP1 a b 2 _ = _ := h1.2
    rw [h2, mul_one, hyab, pieceSign, muVal_N0 hp.1 hp.2]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | _ + 4 =>
    simp only [pairMu12] at hok ⊢
    have h1 := spbScale_spec a b 12
      (spbMulLin_spec a b l r (spbMulLin_spec a b (2 * q - l) (2 * q - r)
        (fun _ => spbOne_spec a b))) hok
    refine ⟨h1.1, ?_⟩
    have h2 : evalSP1 a b 2 _ = _ := h1.2
    rw [h2, mul_one, hyab, hTM, pieceSign, muVal_N1 hp.1]
    simp only [Nat.cast_ofNat]; ring

private lemma pairResPos_spec (p q l r : Nat) {a b y : ℝ}
    (hab : a + b = 1) (hlr : l ≤ r) (hrq : r ≤ q)
    (hp1 : p = 1 → 13 * q ≤ 26 * l ∧ 26 * r ≤ 25 * q)
    (hyab : (l : ℝ) * b + (r : ℝ) * a = (q : ℝ) * y)
    (hp : InPiece p y) (hok : (pairResPos p q l r).ok = true) :
    ValidSP 9 (pairResPos p q l r).cap (pairResPos p q l r).s ∧
    evalSP1 a b 9 (pairResPos p q l r).s =
      12 * 25 * 5546 * (q : ℝ) ^ 9 * (1 - y) ^ 2 -
      1227 * 25 * (q : ℝ) ^ 9 * (2 - y) * (12 - 12 * muVal (pieceSign p) y) -
      12 * 1227 * 1012 * (q : ℝ) ^ 9 * (2 - y) * y ^ 3 * (1 - y) ^ 5 := by
  have hlq : l ≤ q := le_trans hlr hrq
  have hOM : ((q - l : Nat) : ℝ) * b + ((q - r : Nat) : ℝ) * a = (q : ℝ) * (1 - y) := by
    rw [cast_sub_nat hlq, cast_sub_nat hrq]; nlinarith
  have hTM : ((2 * q - l : Nat) : ℝ) * b + ((2 * q - r : Nat) : ℝ) * a =
      (q : ℝ) * (2 - y) := by
    rw [cast_sub_nat (by omega : l ≤ 2 * q), cast_sub_nat (by omega : r ≤ 2 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
  unfold pairResPos at hok ⊢
  dsimp only at hok ⊢
  let bud := spbScale (12 * 25 * 5546 * q ^ 7)
    (spbLift 7 (spbMulLin (q - l) (q - r) (spbMulLin (q - l) (q - r) spbOne)))
  let pay12 := spbSub (spbScale (12 * q * q) (spbLift 2 spbOne)) (pairMu12 p q l r)
  let pay := spbScale (1227 * 25 * q ^ 6) (spbLift 6 (spbMulLin (2 * q - l) (2 * q - r) pay12))
  let v1 := spbMulLin l r (spbMulLin l r (spbMulLin l r spbOne))
  let v2 := spbMulLin (q - l) (q - r) (spbMulLin (q - l) (q - r)
    (spbMulLin (q - l) (q - r) (spbMulLin (q - l) (q - r) (spbMulLin (q - l) (q - r) v1))))
  let var := spbScale (12 * 1227 * 1012) (spbMulLin (2 * q - l) (2 * q - r) v2)
  have hbud : bud.ok = true → ValidSP 9 bud.cap bud.s ∧
      evalSP1 a b 9 bud.s = 12 * 25 * 5546 * (q : ℝ) ^ 9 * (1 - y) ^ 2 := by
    intro h
    have h0 := spbScale_spec a b (12 * 25 * 5546 * q ^ 7)
      (spbLift_spec hab 7 (spbMulLin_spec a b (q - l) (q - r)
        (spbMulLin_spec a b (q - l) (q - r) (fun _ => spbOne_spec a b)))) h
    refine ⟨h0.1, ?_⟩
    rw [h0.2, mul_one, hOM]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hpay12 : pay12.ok = true → ValidSP 2 pay12.cap pay12.s ∧
      evalSP1 a b 2 pay12.s = 12 * (q : ℝ) ^ 2 * (1 - muVal (pieceSign p) y) := by
    intro h
    have h0 := spbSub_spec a b
      (spbScale_spec a b (12 * q * q) (spbLift_spec hab 2 (fun _ => spbOne_spec a b)))
      (pairMu12_spec p q l r hab hlr hrq hp1 hyab hp) h
    refine ⟨h0.1, ?_⟩
    rw [h0.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hpay : pay.ok = true → ValidSP 9 pay.cap pay.s ∧
      evalSP1 a b 9 pay.s =
        1227 * 25 * (q : ℝ) ^ 9 * (2 - y) * (12 - 12 * muVal (pieceSign p) y) := by
    intro h
    have h0 := spbScale_spec a b (1227 * 25 * q ^ 6)
      (spbLift_spec hab 6 (spbMulLin_spec a b (2 * q - l) (2 * q - r) hpay12)) h
    refine ⟨h0.1, ?_⟩
    rw [h0.2, hTM]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hv1 : v1.ok = true → ValidSP 3 v1.cap v1.s ∧
      evalSP1 a b 3 v1.s = ((q : ℝ) * y) ^ 3 := by
    intro h
    have h0 := spbMulLin_spec a b l r
      (spbMulLin_spec a b l r (spbMulLin_spec a b l r (fun _ => spbOne_spec a b))) h
    refine ⟨h0.1, ?_⟩
    rw [h0.2, mul_one, hyab]; ring
  have hv2 : v2.ok = true → ValidSP 8 v2.cap v2.s ∧
      evalSP1 a b 8 v2.s = ((q : ℝ) * (1 - y)) ^ 5 * ((q : ℝ) * y) ^ 3 := by
    intro h
    have h0 := spbMulLin_spec a b (q - l) (q - r)
      (spbMulLin_spec a b (q - l) (q - r)
        (spbMulLin_spec a b (q - l) (q - r)
          (spbMulLin_spec a b (q - l) (q - r)
            (spbMulLin_spec a b (q - l) (q - r) hv1)))) h
    refine ⟨h0.1, ?_⟩
    rw [h0.2, hOM]; ring
  have hvar : var.ok = true → ValidSP 9 var.cap var.s ∧
      evalSP1 a b 9 var.s =
        12 * 1227 * 1012 * (q : ℝ) ^ 9 * (2 - y) * y ^ 3 * (1 - y) ^ 5 := by
    intro h
    have h0 := spbScale_spec a b (12 * 1227 * 1012)
      (spbMulLin_spec a b (2 * q - l) (2 * q - r) hv2) h
    refine ⟨h0.1, ?_⟩
    rw [h0.2, hTM]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  exact spbSub_spec a b (spbSub_spec a b hbud hpay) hvar hok

private lemma pairResNeg_spec (p q l r : Nat) {a b y : ℝ}
    (hab : a + b = 1) (hlr : l ≤ r) (hrq : r ≤ q)
    (hp1 : p = 1 → 13 * q ≤ 26 * l ∧ 26 * r ≤ 25 * q)
    (hyab : (l : ℝ) * b + (r : ℝ) * a = (q : ℝ) * y)
    (hp : InPiece p y) (hok : (pairResNeg p q l r).ok = true) :
    ValidSP 3 (pairResNeg p q l r).cap (pairResNeg p q l r).s ∧
    evalSP1 a b 3 (pairResNeg p q l r).s =
      12 * 25 * 2773 * (q : ℝ) ^ 3 * y * (3 - 2 * y) -
      1227 * 25 * (q : ℝ) ^ 3 * (2 - y) * (12 * muVal (pieceSign p) y) := by
  have hTM : ((2 * q - l : Nat) : ℝ) * b + ((2 * q - r : Nat) : ℝ) * a =
      (q : ℝ) * (2 - y) := by
    rw [cast_sub_nat (by omega : l ≤ 2 * q), cast_sub_nat (by omega : r ≤ 2 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
  have h32 : ((3 * q - 2 * l : Nat) : ℝ) * b + ((3 * q - 2 * r : Nat) : ℝ) * a =
      (q : ℝ) * (3 - 2 * y) := by
    rw [cast_sub_nat (by omega : 2 * l ≤ 3 * q), cast_sub_nat (by omega : 2 * r ≤ 3 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
  unfold pairResNeg at hok ⊢
  dsimp only at hok ⊢
  let bud := spbScale (12 * 25 * 2773 * q)
    (spbLift 1 (spbMulLin l r (spbMulLin (3 * q - 2 * l) (3 * q - 2 * r) spbOne)))
  let pay := spbScale (1227 * 25) (spbMulLin (2 * q - l) (2 * q - r) (pairMu12 p q l r))
  have hbud : bud.ok = true → ValidSP 3 bud.cap bud.s ∧
      evalSP1 a b 3 bud.s = 12 * 25 * 2773 * (q : ℝ) ^ 3 * y * (3 - 2 * y) := by
    intro h
    have h0 := spbScale_spec a b (12 * 25 * 2773 * q)
      (spbLift_spec hab 1 (spbMulLin_spec a b l r
        (spbMulLin_spec a b (3 * q - 2 * l) (3 * q - 2 * r) (fun _ => spbOne_spec a b)))) h
    refine ⟨h0.1, ?_⟩
    rw [h0.2, mul_one, hyab, h32]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hpay : pay.ok = true → ValidSP 3 pay.cap pay.s ∧
      evalSP1 a b 3 pay.s =
        1227 * 25 * (q : ℝ) ^ 3 * (2 - y) * (12 * muVal (pieceSign p) y) := by
    intro h
    have h0 := spbScale_spec a b (1227 * 25)
      (spbMulLin_spec a b (2 * q - l) (2 * q - r)
        (pairMu12_spec p q l r hab hlr hrq hp1 hyab hp)) h
    refine ⟨h0.1, ?_⟩
    rw [h0.2, hTM]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  exact spbSub_spec a b hbud hpay hok

private lemma checkPair1D_sound (p q l r : Nat) (hcert : checkPair1D p q l r = true)
    {y : ℝ} (hyl : (l : ℝ) / q ≤ y) (hyr : y ≤ (r : ℝ) / q) (hp : InPiece p y) :
    VPair (pieceSign p) y ≤ DPair (pieceSign p) y := by
  unfold checkPair1D at hcert
  split at hcert
  · simp at hcert
  · rename_i hq0
    have hq : 0 < q := nat_blt_true (by simpa using hq0)
    split at hcert
    · simp at hcert
    · rename_i hlr0
      have hlr : l ≤ r := nat_ble_true (by simpa using hlr0)
      split at hcert
      · simp at hcert
      · rename_i hrq0
        have hrq : r ≤ q := nat_ble_true (by simpa using hrq0)
        split at hcert
        · simp at hcert
        · rename_i hp1_ok
          have hp1 : p = 1 → 13 * q ≤ 26 * l ∧ 26 * r ≤ 25 * q := by
            intro hp_eq
            subst hp_eq
            have h11 : Nat.beq 1 1 = true := rfl
            rw [h11, Bool.true_and] at hp1_ok
            cases ha1 : Nat.ble (13 * q) (26 * l) <;> cases ha2 : Nat.ble (26 * r) (25 * q)
            · simp [ha1, ha2] at hp1_ok
            · simp [ha1, ha2] at hp1_ok
            · simp [ha1, ha2] at hp1_ok
            · exact ⟨nat_ble_true ha1, nat_ble_true ha2⟩
          obtain ⟨a, b, ha, hb, hab, hyab⟩ := exists_ab_of_interval hq hlr hyl hyr
          have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
          have hy1 : y ≤ 1 := le_trans hyr ((div_le_one hqp).mpr (Nat.cast_le.mpr hrq))
          have h2my : (0 : ℝ) < 2 - y := by linarith
          obtain ⟨hok_res, hc4⟩ := bool_and_true hcert
          by_cases hp2 : Nat.ble p 2 = true
          · simp only [hp2, ↓reduceIte] at hok_res hc4
            have hsign : pieceSign p = true := by
              have hple : p ≤ 2 := nat_ble_true hp2
              match p, hple with
              | 0, _ => rfl
              | 1, _ => rfl
              | 2, _ => rfl
            have htot := pairResPos_spec p q l r hab hlr hrq hp1 hyab hp hok_res
            have hnn := evalSP1_nonneg_of_c4 ha hb (by omega) htot.1 hc4
            rw [htot.2, hsign] at hnn
            rw [hsign]
            simp only [VPair, DPair, budVal, thetaBase, ↓reduceIte]
            have hfac : (0 : ℝ) < 12 * 1227 * 25 * (q : ℝ) ^ 9 * (2 - y) := by positivity
            have hident : 12 * 1227 * 25 * (q : ℝ) ^ 9 * (2 - y) *
                (2 * (2 * (2773 / 1227 : ℝ) * (1 - y) ^ 2 / (2 - y) - (1 - muVal true y)) -
                 2 * (1012 / 25 : ℝ) * (y * (1 - y) ^ 2) ^ 2 * y * (1 - y)) =
                2 * (12 * 25 * 5546 * (q : ℝ) ^ 9 * (1 - y) ^ 2 -
                  1227 * 25 * (q : ℝ) ^ 9 * (2 - y) * (12 - 12 * muVal true y) -
                  12 * 1227 * 1012 * (q : ℝ) ^ 9 * (2 - y) * y ^ 3 * (1 - y) ^ 5) := by
              field_simp [ne_of_gt h2my]
              ring
            nlinarith
          · have hpf : Nat.ble p 2 = false := by
              cases h : Nat.ble p 2
              · rfl
              · exact absurd h hp2
            simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hok_res hc4
            have hsign : pieceSign p = false := by
              have hpgt : 2 < p := by
                by_contra hle
                have : Nat.ble p 2 = true := Nat.ble_eq_true_of_le (by omega)
                rw [hpf] at this; exact Bool.noConfusion this
              match p, hpgt with
              | _ + 3, _ => rfl
            have htot := pairResNeg_spec p q l r hab hlr hrq hp1 hyab hp hok_res
            have hnn := evalSP1_nonneg_of_c4 ha hb (by omega) htot.1 hc4
            rw [htot.2, hsign] at hnn
            rw [hsign]
            simp only [VPair, DPair, budVal, thetaBase, Bool.false_eq_true, ↓reduceIte,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
            have hfac : (0 : ℝ) < 12 * 1227 * 25 * (q : ℝ) ^ 3 * (2 - y) := by positivity
            have hident : 12 * 1227 * 25 * (q : ℝ) ^ 3 * (2 - y) *
                (2 * ((2773 / 1227 : ℝ) * y * (3 - 2 * y) / (2 - y) - muVal false y)) =
                2 * (12 * 25 * 2773 * (q : ℝ) ^ 3 * y * (3 - 2 * y) -
                  1227 * 25 * (q : ℝ) ^ 3 * (2 - y) * (12 * muVal false y)) := by
              field_simp [ne_of_gt h2my]
            nlinarith

private theorem cert_pair_P0 : checkPair1D 0 2 0 1 = true := rfl
private theorem cert_pair_P1 : checkPair1D 1 26 13 25 = true := rfl
private theorem cert_pair_P2 : checkPair1D 2 26 25 26 = true := rfl
private theorem cert_pair_N0 : checkPair1D 3 2 0 1 = true := rfl
private theorem cert_pair_N1 : checkPair1D 4 2 1 2 = true := rfl

lemma local_pair_ineq (s : Bool) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    VPair s y ≤ DPair s y := by
  cases s
  · by_cases h : y ≤ 1 / 2
    · exact checkPair1D_sound 3 2 0 1 cert_pair_N0 (by norm_num; linarith)
        (by norm_num; linarith) ⟨hy0, h⟩
    · exact checkPair1D_sound 4 2 1 2 cert_pair_N1 (by norm_num; linarith)
        (by norm_num; linarith) ⟨by linarith, hy1⟩
  · by_cases h1 : y ≤ 1 / 2
    · exact checkPair1D_sound 0 2 0 1 cert_pair_P0 (by norm_num; linarith)
        (by norm_num; linarith) ⟨hy0, h1⟩
    · by_cases h2 : y ≤ 25 / 26
      · exact checkPair1D_sound 1 26 13 25 cert_pair_P1 (by norm_num; linarith)
          (by norm_num; linarith) ⟨by linarith, h2⟩
      · exact checkPair1D_sound 2 26 25 26 cert_pair_P2 (by norm_num; linarith)
          (by norm_num; linarith) ⟨by linarith, hy1⟩


def rowNeg : List SP → List SP
  | [] => []
  | s :: ss => ⟨s.n, s.p⟩ :: rowNeg ss

def rowAdd : List SP → List SP → List SP
  | [], ys => ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: ys' => ⟨x.p + y.p, x.n + y.n⟩ :: rowAdd xs ys'

def rowSub : List SP → List SP → List SP
  | [], ys => rowNeg ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: ys' => ⟨x.p + y.n, x.n + y.p⟩ :: rowSub xs ys'

def rowScale (c : Nat) : List SP → List SP
  | [] => []
  | s :: ss => ⟨c * s.p, c * s.n⟩ :: rowScale c ss

def gridNeg : List (List SP) → List (List SP)
  | [] => []
  | r :: rs => rowNeg r :: gridNeg rs

def gridAdd : List (List SP) → List (List SP) → List (List SP)
  | [], ys => ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: ys' => rowAdd x y :: gridAdd xs ys'

def gridSub : List (List SP) → List (List SP) → List (List SP)
  | [], ys => gridNeg ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: ys' => rowSub x y :: gridSub xs ys'

def gridScale (c : Nat) : List (List SP) → List (List SP)
  | [] => []
  | r :: rs => rowScale c r :: gridScale c rs

def checkRow : List SP → Bool
  | [] => true
  | s :: ss => if c4 s.p s.n then checkRow ss else false

def checkGrid : List (List SP) → Bool
  | [] => true
  | r :: rs => if checkRow r then checkGrid rs else false

def rowMul0 (m : Nat) : List SP → List SP
  | [] => []
  | s :: ss => ⟨m * s.p, m * s.n⟩ :: rowMul0 m ss

def gridMul0 (m : Nat) : List (List SP) → List (List SP)
  | [] => []
  | r :: rs => rowMul0 m r :: gridMul0 m rs

def bRowMulAux (cb ca : Nat) (prev : SP) : List SP → List SP
  | [] => [⟨ca * prev.p, ca * prev.n⟩]
  | s :: ss => ⟨cb * s.p + ca * prev.p, cb * s.n + ca * prev.n⟩ :: bRowMulAux cb ca s ss

def bRowMul (cb ca : Nat) : List SP → List SP
  | [] => []
  | s :: ss => ⟨cb * s.p, cb * s.n⟩ :: bRowMulAux cb ca s ss

def gridMul1 (cb ca : Nat) : List (List SP) → List (List SP)
  | [] => []
  | r :: rs => bRowMul cb ca r :: gridMul1 cb ca rs

def bGridMul2Aux (cb ca : Nat) (prevR : List SP) : List (List SP) → List (List SP)
  | [] => [rowScale ca prevR]
  | r :: rs => rowAdd (rowScale cb r) (rowScale ca prevR) :: bGridMul2Aux cb ca r rs

def gridMul2 (cb ca : Nat) : List (List SP) → List (List SP)
  | [] => []
  | r :: rs => rowScale cb r :: bGridMul2Aux cb ca r rs

def ValidBoxRow (d0 : Nat) (d1 b : Nat) : List SP → Prop
  | [] => b < B
  | s :: ss =>
    match d1 with
    | 0 => ValidSP d0 b s ∧ ss = []
    | d1' + 1 => ValidSP d0 b s ∧ ValidBoxRow d0 d1' b ss

def evalBoxRow (a0 b0 a1 b1 : ℝ) (d0 : Nat) : Nat → List SP → ℝ
  | _, [] => 0
  | 0, s :: _ => evalSP1 a0 b0 d0 s
  | d1 + 1, s :: ss =>
    evalSP1 a0 b0 d0 s * b1 ^ (d1 + 1) + a1 * evalBoxRow a0 b0 a1 b1 d0 d1 ss

def ValidBox (d0 d1 : Nat) (d2 b : Nat) : List (List SP) → Prop
  | [] => b < B
  | r :: rs =>
    match d2 with
    | 0 => ValidBoxRow d0 d1 b r ∧ rs = []
    | d2' + 1 => ValidBoxRow d0 d1 b r ∧ ValidBox d0 d1 d2' b rs

def evalBox (a0 b0 a1 b1 a2 b2 : ℝ) (d0 d1 : Nat) : Nat → List (List SP) → ℝ
  | _, [] => 0
  | 0, r :: _ => evalBoxRow a0 b0 a1 b1 d0 d1 r
  | d2 + 1, r :: rs =>
    evalBoxRow a0 b0 a1 b1 d0 d1 r * b2 ^ (d2 + 1) + a2 * evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 rs

private lemma validSP_mono {d b1 b2 : Nat} {s : SP}
    (h12 : b1 ≤ b2) (hb2 : b2 < B) (hs : ValidSP d b1 s) : ValidSP d b2 s :=
  ⟨valid1_mono h12 hb2 hs.1, valid1_mono h12 hb2 hs.2⟩

private lemma validBoxRow_mono {d0 : Nat} :
    ∀ {d1 b1 b2 r}, b1 ≤ b2 → b2 < B → ValidBoxRow d0 d1 b1 r → ValidBoxRow d0 d1 b2 r
  | _, _, _, [], _, hb2, _ => by simp [ValidBoxRow, hb2]
  | 0, _, _, _ :: _, h12, hb2, ⟨h1, h2⟩ => ⟨validSP_mono h12 hb2 h1, h2⟩
  | d1 + 1, _, _, _ :: _, h12, hb2, ⟨h1, h2⟩ =>
    ⟨validSP_mono h12 hb2 h1, validBoxRow_mono h12 hb2 h2⟩

private lemma validBox_mono {d0 d1 : Nat} :
    ∀ {d2 b1 b2 g}, b1 ≤ b2 → b2 < B → ValidBox d0 d1 d2 b1 g → ValidBox d0 d1 d2 b2 g
  | _, _, _, [], _, hb2, _ => by simp [ValidBox, hb2]
  | 0, _, _, _ :: _, h12, hb2, ⟨h1, h2⟩ => ⟨validBoxRow_mono h12 hb2 h1, h2⟩
  | d2 + 1, _, _, _ :: _, h12, hb2, ⟨h1, h2⟩ =>
    ⟨validBoxRow_mono h12 hb2 h1, validBox_mono h12 hb2 h2⟩

private lemma rowNeg_box (a0 b0 a1 b1 : ℝ) {d0 : Nat} :
    ∀ {d1 b r}, ValidBoxRow d0 d1 b r →
      ValidBoxRow d0 d1 b (rowNeg r) ∧
      evalBoxRow a0 b0 a1 b1 d0 d1 (rowNeg r) = -evalBoxRow a0 b0 a1 b1 d0 d1 r
  | _, _, [], h => ⟨h, by simp [rowNeg, evalBoxRow]⟩
  | 0, _, s :: ss, ⟨hs, hss⟩ => by
    subst hss
    refine ⟨⟨⟨hs.2, hs.1⟩, rfl⟩, ?_⟩
    simp [rowNeg, evalBoxRow, evalSP1]
  | d1 + 1, _, s :: ss, ⟨hs, hss⟩ => by
    obtain ⟨ihv, ihe⟩ := rowNeg_box a0 b0 a1 b1 hss
    refine ⟨⟨⟨hs.2, hs.1⟩, ihv⟩, ?_⟩
    simp only [rowNeg, evalBoxRow, ihe]
    unfold evalSP1; ring

private lemma rowAdd_box (a0 b0 a1 b1 : ℝ) {d0 : Nat} :
    ∀ {d1 b1' b2' r1 r2}, ValidBoxRow d0 d1 b1' r1 → ValidBoxRow d0 d1 b2' r2 → b1' + b2' < B →
      ValidBoxRow d0 d1 (b1' + b2') (rowAdd r1 r2) ∧
      evalBoxRow a0 b0 a1 b1 d0 d1 (rowAdd r1 r2) =
        evalBoxRow a0 b0 a1 b1 d0 d1 r1 + evalBoxRow a0 b0 a1 b1 d0 d1 r2
  | _, _, _, [], r2, _, hr2, hb => by
    refine ⟨validBoxRow_mono (Nat.le_add_left _ _) hb hr2, ?_⟩
    simp [rowAdd, evalBoxRow]
  | 0, _, _, s1 :: ss1, [], ⟨hs1, hss1⟩, _, hb => by
    subst hss1
    refine ⟨⟨validSP_mono (Nat.le_add_right _ _) hb hs1, rfl⟩, ?_⟩
    simp [rowAdd, evalBoxRow]
  | d1 + 1, _, _, s1 :: ss1, [], ⟨hs1, hss1⟩, _, hb => by
    refine ⟨⟨validSP_mono (Nat.le_add_right _ _) hb hs1,
             validBoxRow_mono (Nat.le_add_right _ _) hb hss1⟩, ?_⟩
    simp [rowAdd, evalBoxRow]
  | 0, _, _, s1 :: ss1, s2 :: ss2, ⟨hs1, hss1⟩, ⟨hs2, hss2⟩, hb => by
    subst hss1; subst hss2
    obtain ⟨hpv, hpe⟩ := valid1_add a0 b0 hs1.1 hs2.1 hb
    obtain ⟨hnv, hne⟩ := valid1_add a0 b0 hs1.2 hs2.2 hb
    refine ⟨⟨⟨hpv, hnv⟩, rfl⟩, ?_⟩
    simp only [rowAdd, evalBoxRow, evalSP1, hpe, hne]; ring
  | d1 + 1, _, _, s1 :: ss1, s2 :: ss2, ⟨hs1, hss1⟩, ⟨hs2, hss2⟩, hb => by
    obtain ⟨hpv, hpe⟩ := valid1_add a0 b0 hs1.1 hs2.1 hb
    obtain ⟨hnv, hne⟩ := valid1_add a0 b0 hs1.2 hs2.2 hb
    obtain ⟨ihv, ihe⟩ := rowAdd_box a0 b0 a1 b1 hss1 hss2 hb
    refine ⟨⟨⟨hpv, hnv⟩, ihv⟩, ?_⟩
    simp only [rowAdd, evalBoxRow, evalSP1, hpe, hne, ihe]; ring

private lemma rowSub_box (a0 b0 a1 b1 : ℝ) {d0 : Nat} :
    ∀ {d1 b1' b2' r1 r2}, ValidBoxRow d0 d1 b1' r1 → ValidBoxRow d0 d1 b2' r2 → b1' + b2' < B →
      ValidBoxRow d0 d1 (b1' + b2') (rowSub r1 r2) ∧
      evalBoxRow a0 b0 a1 b1 d0 d1 (rowSub r1 r2) =
        evalBoxRow a0 b0 a1 b1 d0 d1 r1 - evalBoxRow a0 b0 a1 b1 d0 d1 r2
  | _, _, _, [], r2, _, hr2, hb => by
    obtain ⟨hv, he⟩ := rowNeg_box a0 b0 a1 b1 hr2
    refine ⟨validBoxRow_mono (Nat.le_add_left _ _) hb hv, ?_⟩
    simp [rowSub, evalBoxRow, he]
  | 0, _, _, s1 :: ss1, [], ⟨hs1, hss1⟩, _, hb => by
    subst hss1
    refine ⟨⟨validSP_mono (Nat.le_add_right _ _) hb hs1, rfl⟩, ?_⟩
    simp [rowSub, evalBoxRow]
  | d1 + 1, _, _, s1 :: ss1, [], ⟨hs1, hss1⟩, _, hb => by
    refine ⟨⟨validSP_mono (Nat.le_add_right _ _) hb hs1,
             validBoxRow_mono (Nat.le_add_right _ _) hb hss1⟩, ?_⟩
    simp [rowSub, evalBoxRow]
  | 0, _, _, s1 :: ss1, s2 :: ss2, ⟨hs1, hss1⟩, ⟨hs2, hss2⟩, hb => by
    subst hss1; subst hss2
    obtain ⟨hpv, hpe⟩ := valid1_add a0 b0 hs1.1 hs2.2 hb
    obtain ⟨hnv, hne⟩ := valid1_add a0 b0 hs1.2 hs2.1 hb
    refine ⟨⟨⟨hpv, hnv⟩, rfl⟩, ?_⟩
    simp only [rowSub, evalBoxRow, evalSP1, hpe, hne]; ring
  | d1 + 1, _, _, s1 :: ss1, s2 :: ss2, ⟨hs1, hss1⟩, ⟨hs2, hss2⟩, hb => by
    obtain ⟨hpv, hpe⟩ := valid1_add a0 b0 hs1.1 hs2.2 hb
    obtain ⟨hnv, hne⟩ := valid1_add a0 b0 hs1.2 hs2.1 hb
    obtain ⟨ihv, ihe⟩ := rowSub_box a0 b0 a1 b1 hss1 hss2 hb
    refine ⟨⟨⟨hpv, hnv⟩, ihv⟩, ?_⟩
    simp only [rowSub, evalBoxRow, evalSP1, hpe, hne, ihe]; ring

private lemma rowScale_box (a0 b0 a1 b1 : ℝ) (c : Nat) {d0 : Nat} :
    ∀ {d1 b r}, ValidBoxRow d0 d1 b r → c * b < B →
      ValidBoxRow d0 d1 (c * b) (rowScale c r) ∧
      evalBoxRow a0 b0 a1 b1 d0 d1 (rowScale c r) = (c : ℝ) * evalBoxRow a0 b0 a1 b1 d0 d1 r
  | _, _, [], _, hb => ⟨by simp [rowScale, ValidBoxRow, hb], by simp [rowScale, evalBoxRow]⟩
  | 0, _, s :: ss, ⟨hs, hss⟩, hb => by
    subst hss
    obtain ⟨hpv, hpe⟩ := valid1_scale a0 b0 c hs.1 hb
    obtain ⟨hnv, hne⟩ := valid1_scale a0 b0 c hs.2 hb
    refine ⟨⟨⟨hpv, hnv⟩, rfl⟩, ?_⟩
    simp only [rowScale, evalBoxRow, evalSP1, hpe, hne]; ring
  | d1 + 1, _, s :: ss, ⟨hs, hss⟩, hb => by
    obtain ⟨hpv, hpe⟩ := valid1_scale a0 b0 c hs.1 hb
    obtain ⟨hnv, hne⟩ := valid1_scale a0 b0 c hs.2 hb
    obtain ⟨ihv, ihe⟩ := rowScale_box a0 b0 a1 b1 c hss hb
    refine ⟨⟨⟨hpv, hnv⟩, ihv⟩, ?_⟩
    simp only [rowScale, evalBoxRow, evalSP1, hpe, hne, ihe]; ring

private lemma rowMul0_box (a0 b0 a1 b1 : ℝ) (cb ca : Nat) {d0 : Nat} :
    ∀ {d1 b r}, ValidBoxRow d0 d1 b r → (cb + ca) * b < B →
      ValidBoxRow (d0 + 1) d1 ((cb + ca) * b) (rowMul0 (cb + ca * B) r) ∧
      evalBoxRow a0 b0 a1 b1 (d0 + 1) d1 (rowMul0 (cb + ca * B) r) =
        ((cb : ℝ) * b0 + (ca : ℝ) * a0) * evalBoxRow a0 b0 a1 b1 d0 d1 r
  | _, _, [], _, hb => ⟨by simp [rowMul0, ValidBoxRow, hb], by simp [rowMul0, evalBoxRow]⟩
  | 0, _, s :: ss, ⟨hs, hss⟩, hb => by
    subst hss
    obtain ⟨hpv, hpe⟩ := valid1_mulLin a0 b0 cb ca hs.1 hb
    obtain ⟨hnv, hne⟩ := valid1_mulLin a0 b0 cb ca hs.2 hb
    refine ⟨⟨⟨hpv, hnv⟩, rfl⟩, ?_⟩
    simp only [rowMul0, evalBoxRow, evalSP1, hpe, hne]; ring
  | d1 + 1, _, s :: ss, ⟨hs, hss⟩, hb => by
    obtain ⟨hpv, hpe⟩ := valid1_mulLin a0 b0 cb ca hs.1 hb
    obtain ⟨hnv, hne⟩ := valid1_mulLin a0 b0 cb ca hs.2 hb
    obtain ⟨ihv, ihe⟩ := rowMul0_box a0 b0 a1 b1 cb ca hss hb
    refine ⟨⟨⟨hpv, hnv⟩, ihv⟩, ?_⟩
    simp only [rowMul0, evalBoxRow, evalSP1, hpe, hne, ihe]; ring

private lemma bRowMulAux_box (a0 b0 a1 b1 : ℝ) (cb ca : Nat) {d0 : Nat} :
    ∀ {d1 b prev r}, ValidSP d0 b prev → ValidBoxRow d0 d1 b r → (cb + ca) * b < B →
      ValidBoxRow d0 (d1 + 1) ((cb + ca) * b) (bRowMulAux cb ca prev r) ∧
      evalBoxRow a0 b0 a1 b1 d0 (d1 + 1) (bRowMulAux cb ca prev r) =
        (ca : ℝ) * evalSP1 a0 b0 d0 prev * b1 ^ (d1 + 1) +
        ((cb : ℝ) * b1 + (ca : ℝ) * a1) * evalBoxRow a0 b0 a1 b1 d0 d1 r
  | d1, b, prev, [], hprev, _, hb => by
    have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
    obtain ⟨hpv, hpe⟩ := valid1_scale a0 b0 ca hprev.1 hca
    obtain ⟨hnv, hne⟩ := valid1_scale a0 b0 ca hprev.2 hca
    have hm : ValidSP d0 ((cb + ca) * b) ⟨ca * prev.p, ca * prev.n⟩ :=
      validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb ⟨hpv, hnv⟩
    refine ⟨⟨hm, by cases d1 <;> exact hb⟩, ?_⟩
    simp only [bRowMulAux, evalBoxRow, evalSP1, hpe, hne]
    ring
  | 0, b, prev, s :: ss, hprev, ⟨hs, hss⟩, hb => by
    subst hss
    have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
    have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
    have hsum : cb * b + ca * b < B := by rwa [← Nat.add_mul]
    have heq : cb * b + ca * b = (cb + ca) * b := by ring
    obtain ⟨hp1, hpe1⟩ := valid1_scale a0 b0 cb hs.1 hcb
    obtain ⟨hn1, hne1⟩ := valid1_scale a0 b0 cb hs.2 hcb
    obtain ⟨hp2, hpe2⟩ := valid1_scale a0 b0 ca hprev.1 hca
    obtain ⟨hn2, hne2⟩ := valid1_scale a0 b0 ca hprev.2 hca
    obtain ⟨hp3, hpe3⟩ := valid1_add a0 b0 hp1 hp2 hsum
    obtain ⟨hn3, hne3⟩ := valid1_add a0 b0 hn1 hn2 hsum
    obtain ⟨hp4, hpe4⟩ := valid1_scale a0 b0 ca hs.1 hca
    obtain ⟨hn4, hne4⟩ := valid1_scale a0 b0 ca hs.2 hca
    rw [heq] at hp3 hn3
    refine ⟨⟨⟨hp3, hn3⟩,
      ⟨validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb ⟨hp4, hn4⟩, rfl⟩⟩, ?_⟩
    simp only [bRowMulAux, evalBoxRow, evalSP1, hpe3, hne3, hpe1, hne1, hpe2, hne2, hpe4, hne4]
    ring
  | d1 + 1, b, prev, s :: ss, hprev, ⟨hs, hss⟩, hb => by
    have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
    have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
    have hsum : cb * b + ca * b < B := by rwa [← Nat.add_mul]
    have heq : cb * b + ca * b = (cb + ca) * b := by ring
    obtain ⟨hp1, hpe1⟩ := valid1_scale a0 b0 cb hs.1 hcb
    obtain ⟨hn1, hne1⟩ := valid1_scale a0 b0 cb hs.2 hcb
    obtain ⟨hp2, hpe2⟩ := valid1_scale a0 b0 ca hprev.1 hca
    obtain ⟨hn2, hne2⟩ := valid1_scale a0 b0 ca hprev.2 hca
    obtain ⟨hp3, hpe3⟩ := valid1_add a0 b0 hp1 hp2 hsum
    obtain ⟨hn3, hne3⟩ := valid1_add a0 b0 hn1 hn2 hsum
    rw [heq] at hp3 hn3
    obtain ⟨ihv, ihe⟩ := bRowMulAux_box a0 b0 a1 b1 cb ca hs hss hb
    refine ⟨⟨⟨hp3, hn3⟩, ihv⟩, ?_⟩
    simp only [bRowMulAux, evalBoxRow, ihe]
    have hs1 : evalSP1 a0 b0 d0 ⟨cb * s.p + ca * prev.p, cb * s.n + ca * prev.n⟩ =
        (cb : ℝ) * evalSP1 a0 b0 d0 s + (ca : ℝ) * evalSP1 a0 b0 d0 prev := by
      simp only [evalSP1, hpe3, hne3, hpe1, hne1, hpe2, hne2]; ring
    rw [hs1]; ring

private lemma bRowMul_box (a0 b0 a1 b1 : ℝ) (cb ca : Nat) {d0 : Nat} :
    ∀ {d1 b r}, ValidBoxRow d0 d1 b r → (cb + ca) * b < B →
      ValidBoxRow d0 (d1 + 1) ((cb + ca) * b) (bRowMul cb ca r) ∧
      evalBoxRow a0 b0 a1 b1 d0 (d1 + 1) (bRowMul cb ca r) =
        ((cb : ℝ) * b1 + (ca : ℝ) * a1) * evalBoxRow a0 b0 a1 b1 d0 d1 r
  | _, _, [], _, hb => ⟨hb, by simp [bRowMul, evalBoxRow]⟩
  | 0, b, s :: ss, ⟨hs, hss⟩, hb => by
    subst hss
    have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
    have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
    obtain ⟨hp1, hpe1⟩ := valid1_scale a0 b0 cb hs.1 hcb
    obtain ⟨hn1, hne1⟩ := valid1_scale a0 b0 cb hs.2 hcb
    obtain ⟨hp2, hpe2⟩ := valid1_scale a0 b0 ca hs.1 hca
    obtain ⟨hn2, hne2⟩ := valid1_scale a0 b0 ca hs.2 hca
    refine ⟨⟨validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb ⟨hp1, hn1⟩,
      ⟨validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb ⟨hp2, hn2⟩, rfl⟩⟩, ?_⟩
    simp only [bRowMul, bRowMulAux, evalBoxRow, evalSP1, hpe1, hne1, hpe2, hne2]; ring
  | d1 + 1, b, s :: ss, ⟨hs, hss⟩, hb => by
    have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
    obtain ⟨hp1, hpe1⟩ := valid1_scale a0 b0 cb hs.1 hcb
    obtain ⟨hn1, hne1⟩ := valid1_scale a0 b0 cb hs.2 hcb
    obtain ⟨ihv, ihe⟩ := bRowMulAux_box a0 b0 a1 b1 cb ca hs hss hb
    refine ⟨⟨validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb ⟨hp1, hn1⟩, ihv⟩, ?_⟩
    simp only [bRowMul, evalBoxRow, ihe]
    have hs1 : evalSP1 a0 b0 d0 ⟨cb * s.p, cb * s.n⟩ = (cb : ℝ) * evalSP1 a0 b0 d0 s := by
      simp only [evalSP1, hpe1, hne1]; ring
    rw [hs1]; ring

private lemma gridNeg_box (a0 b0 a1 b1 a2 b2 : ℝ) {d0 d1 : Nat} :
    ∀ {d2 b g}, ValidBox d0 d1 d2 b g →
      ValidBox d0 d1 d2 b (gridNeg g) ∧
      evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 (gridNeg g) =
        -evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g
  | _, _, [], h => ⟨h, by simp [gridNeg, evalBox]⟩
  | 0, _, r :: rs, ⟨hr, hrs⟩ => by
    subst hrs
    obtain ⟨hv, he⟩ := rowNeg_box a0 b0 a1 b1 hr
    exact ⟨⟨hv, rfl⟩, by simp [gridNeg, evalBox, he]⟩
  | d2 + 1, _, r :: rs, ⟨hr, hrs⟩ => by
    obtain ⟨hv, he⟩ := rowNeg_box a0 b0 a1 b1 hr
    obtain ⟨ihv, ihe⟩ := gridNeg_box a0 b0 a1 b1 a2 b2 hrs
    refine ⟨⟨hv, ihv⟩, ?_⟩
    simp only [gridNeg, evalBox, he, ihe]; ring

private lemma gridAdd_box (a0 b0 a1 b1 a2 b2 : ℝ) {d0 d1 : Nat} :
    ∀ {d2 b1' b2' g1 g2}, ValidBox d0 d1 d2 b1' g1 → ValidBox d0 d1 d2 b2' g2 → b1' + b2' < B →
      ValidBox d0 d1 d2 (b1' + b2') (gridAdd g1 g2) ∧
      evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 (gridAdd g1 g2) =
        evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g1 + evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g2
  | _, _, _, [], g2, _, hg2, hb =>
    ⟨validBox_mono (Nat.le_add_left _ _) hb hg2, by simp [gridAdd, evalBox]⟩
  | 0, _, _, r1 :: rs1, [], ⟨hr1, hrs1⟩, _, hb => by
    subst hrs1
    exact ⟨⟨validBoxRow_mono (Nat.le_add_right _ _) hb hr1, rfl⟩, by simp [gridAdd, evalBox]⟩
  | d2 + 1, _, _, r1 :: rs1, [], ⟨hr1, hrs1⟩, _, hb =>
    ⟨⟨validBoxRow_mono (Nat.le_add_right _ _) hb hr1,
      validBox_mono (Nat.le_add_right _ _) hb hrs1⟩, by simp [gridAdd, evalBox]⟩
  | 0, _, _, r1 :: rs1, r2 :: rs2, ⟨hr1, hrs1⟩, ⟨hr2, hrs2⟩, hb => by
    subst hrs1; subst hrs2
    obtain ⟨hv, he⟩ := rowAdd_box a0 b0 a1 b1 hr1 hr2 hb
    exact ⟨⟨hv, rfl⟩, by simp [gridAdd, evalBox, he]⟩
  | d2 + 1, _, _, r1 :: rs1, r2 :: rs2, ⟨hr1, hrs1⟩, ⟨hr2, hrs2⟩, hb => by
    obtain ⟨hv, he⟩ := rowAdd_box a0 b0 a1 b1 hr1 hr2 hb
    obtain ⟨ihv, ihe⟩ := gridAdd_box a0 b0 a1 b1 a2 b2 hrs1 hrs2 hb
    refine ⟨⟨hv, ihv⟩, ?_⟩
    simp only [gridAdd, evalBox, he, ihe]; ring

private lemma gridSub_box (a0 b0 a1 b1 a2 b2 : ℝ) {d0 d1 : Nat} :
    ∀ {d2 b1' b2' g1 g2}, ValidBox d0 d1 d2 b1' g1 → ValidBox d0 d1 d2 b2' g2 → b1' + b2' < B →
      ValidBox d0 d1 d2 (b1' + b2') (gridSub g1 g2) ∧
      evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 (gridSub g1 g2) =
        evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g1 - evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g2
  | _, _, _, [], g2, _, hg2, hb => by
    obtain ⟨hv, he⟩ := gridNeg_box a0 b0 a1 b1 a2 b2 hg2
    exact ⟨validBox_mono (Nat.le_add_left _ _) hb hv, by simp [gridSub, evalBox, he]⟩
  | 0, _, _, r1 :: rs1, [], ⟨hr1, hrs1⟩, _, hb => by
    subst hrs1
    exact ⟨⟨validBoxRow_mono (Nat.le_add_right _ _) hb hr1, rfl⟩, by simp [gridSub, evalBox]⟩
  | d2 + 1, _, _, r1 :: rs1, [], ⟨hr1, hrs1⟩, _, hb =>
    ⟨⟨validBoxRow_mono (Nat.le_add_right _ _) hb hr1,
      validBox_mono (Nat.le_add_right _ _) hb hrs1⟩, by simp [gridSub, evalBox]⟩
  | 0, _, _, r1 :: rs1, r2 :: rs2, ⟨hr1, hrs1⟩, ⟨hr2, hrs2⟩, hb => by
    subst hrs1; subst hrs2
    obtain ⟨hv, he⟩ := rowSub_box a0 b0 a1 b1 hr1 hr2 hb
    exact ⟨⟨hv, rfl⟩, by simp [gridSub, evalBox, he]⟩
  | d2 + 1, _, _, r1 :: rs1, r2 :: rs2, ⟨hr1, hrs1⟩, ⟨hr2, hrs2⟩, hb => by
    obtain ⟨hv, he⟩ := rowSub_box a0 b0 a1 b1 hr1 hr2 hb
    obtain ⟨ihv, ihe⟩ := gridSub_box a0 b0 a1 b1 a2 b2 hrs1 hrs2 hb
    refine ⟨⟨hv, ihv⟩, ?_⟩
    simp only [gridSub, evalBox, he, ihe]; ring

private lemma gridScale_box (a0 b0 a1 b1 a2 b2 : ℝ) (c : Nat) {d0 d1 : Nat} :
    ∀ {d2 b g}, ValidBox d0 d1 d2 b g → c * b < B →
      ValidBox d0 d1 d2 (c * b) (gridScale c g) ∧
      evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 (gridScale c g) =
        (c : ℝ) * evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g
  | _, _, [], _, hb => ⟨by simp [gridScale, ValidBox, hb], by simp [gridScale, evalBox]⟩
  | 0, _, r :: rs, ⟨hr, hrs⟩, hb => by
    subst hrs
    obtain ⟨hv, he⟩ := rowScale_box a0 b0 a1 b1 c hr hb
    exact ⟨⟨hv, rfl⟩, by simp [gridScale, evalBox, he]⟩
  | d2 + 1, _, r :: rs, ⟨hr, hrs⟩, hb => by
    obtain ⟨hv, he⟩ := rowScale_box a0 b0 a1 b1 c hr hb
    obtain ⟨ihv, ihe⟩ := gridScale_box a0 b0 a1 b1 a2 b2 c hrs hb
    refine ⟨⟨hv, ihv⟩, ?_⟩
    simp only [gridScale, evalBox, he, ihe]; ring

private lemma gridMul0_box (a0 b0 a1 b1 a2 b2 : ℝ) (cb ca : Nat) {d0 d1 : Nat} :
    ∀ {d2 b g}, ValidBox d0 d1 d2 b g → (cb + ca) * b < B →
      ValidBox (d0 + 1) d1 d2 ((cb + ca) * b) (gridMul0 (cb + ca * B) g) ∧
      evalBox a0 b0 a1 b1 a2 b2 (d0 + 1) d1 d2 (gridMul0 (cb + ca * B) g) =
        ((cb : ℝ) * b0 + (ca : ℝ) * a0) * evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g
  | _, _, [], _, hb => ⟨by simp [gridMul0, ValidBox, hb], by simp [gridMul0, evalBox]⟩
  | 0, _, r :: rs, ⟨hr, hrs⟩, hb => by
    subst hrs
    obtain ⟨hv, he⟩ := rowMul0_box a0 b0 a1 b1 cb ca hr hb
    exact ⟨⟨hv, rfl⟩, by simp [gridMul0, evalBox, he]⟩
  | d2 + 1, _, r :: rs, ⟨hr, hrs⟩, hb => by
    obtain ⟨hv, he⟩ := rowMul0_box a0 b0 a1 b1 cb ca hr hb
    obtain ⟨ihv, ihe⟩ := gridMul0_box a0 b0 a1 b1 a2 b2 cb ca hrs hb
    refine ⟨⟨hv, ihv⟩, ?_⟩
    simp only [gridMul0, evalBox, he, ihe]; ring

private lemma gridMul1_box (a0 b0 a1 b1 a2 b2 : ℝ) (cb ca : Nat) {d0 d1 : Nat} :
    ∀ {d2 b g}, ValidBox d0 d1 d2 b g → (cb + ca) * b < B →
      ValidBox d0 (d1 + 1) d2 ((cb + ca) * b) (gridMul1 cb ca g) ∧
      evalBox a0 b0 a1 b1 a2 b2 d0 (d1 + 1) d2 (gridMul1 cb ca g) =
        ((cb : ℝ) * b1 + (ca : ℝ) * a1) * evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g
  | _, _, [], _, hb => ⟨by simp [gridMul1, ValidBox, hb], by simp [gridMul1, evalBox]⟩
  | 0, _, r :: rs, ⟨hr, hrs⟩, hb => by
    subst hrs
    obtain ⟨hv, he⟩ := bRowMul_box a0 b0 a1 b1 cb ca hr hb
    exact ⟨⟨hv, rfl⟩, by simp [gridMul1, evalBox, he]⟩
  | d2 + 1, _, r :: rs, ⟨hr, hrs⟩, hb => by
    obtain ⟨hv, he⟩ := bRowMul_box a0 b0 a1 b1 cb ca hr hb
    obtain ⟨ihv, ihe⟩ := gridMul1_box a0 b0 a1 b1 a2 b2 cb ca hrs hb
    refine ⟨⟨hv, ihv⟩, ?_⟩
    simp only [gridMul1, evalBox, he, ihe]; ring

private lemma bGridMul2Aux_box (a0 b0 a1 b1 a2 b2 : ℝ) (cb ca : Nat) {d0 d1 : Nat} :
    ∀ {d2 b prevR g}, ValidBoxRow d0 d1 b prevR → ValidBox d0 d1 d2 b g → (cb + ca) * b < B →
      ValidBox d0 d1 (d2 + 1) ((cb + ca) * b) (bGridMul2Aux cb ca prevR g) ∧
      evalBox a0 b0 a1 b1 a2 b2 d0 d1 (d2 + 1) (bGridMul2Aux cb ca prevR g) =
        (ca : ℝ) * evalBoxRow a0 b0 a1 b1 d0 d1 prevR * b2 ^ (d2 + 1) +
        ((cb : ℝ) * b2 + (ca : ℝ) * a2) * evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g
  | d2, b, prevR, [], hprev, _, hb => by
    have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
    obtain ⟨hv, he⟩ := rowScale_box a0 b0 a1 b1 ca hprev hca
    have hm := validBoxRow_mono (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb hv
    refine ⟨⟨hm, by cases d2 <;> exact hb⟩, ?_⟩
    simp only [bGridMul2Aux, evalBox, he]; ring
  | 0, b, prevR, r :: rs, hprev, ⟨hr, hrs⟩, hb => by
    subst hrs
    have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
    have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
    have hsum : cb * b + ca * b < B := by rwa [← Nat.add_mul]
    have heq : cb * b + ca * b = (cb + ca) * b := by ring
    obtain ⟨hv1, he1⟩ := rowScale_box a0 b0 a1 b1 cb hr hcb
    obtain ⟨hv2, he2⟩ := rowScale_box a0 b0 a1 b1 ca hprev hca
    obtain ⟨hv3, he3⟩ := rowAdd_box a0 b0 a1 b1 hv1 hv2 hsum
    obtain ⟨hv4, he4⟩ := rowScale_box a0 b0 a1 b1 ca hr hca
    rw [heq] at hv3
    refine ⟨⟨hv3, ⟨validBoxRow_mono (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb hv4, rfl⟩⟩,
      ?_⟩
    simp only [bGridMul2Aux, evalBox, he3, he1, he2, he4]; ring
  | d2 + 1, b, prevR, r :: rs, hprev, ⟨hr, hrs⟩, hb => by
    have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
    have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
    have hsum : cb * b + ca * b < B := by rwa [← Nat.add_mul]
    have heq : cb * b + ca * b = (cb + ca) * b := by ring
    obtain ⟨hv1, he1⟩ := rowScale_box a0 b0 a1 b1 cb hr hcb
    obtain ⟨hv2, he2⟩ := rowScale_box a0 b0 a1 b1 ca hprev hca
    obtain ⟨hv3, he3⟩ := rowAdd_box a0 b0 a1 b1 hv1 hv2 hsum
    rw [heq] at hv3
    obtain ⟨ihv, ihe⟩ := bGridMul2Aux_box a0 b0 a1 b1 a2 b2 cb ca hr hrs hb
    refine ⟨⟨hv3, ihv⟩, ?_⟩
    simp only [bGridMul2Aux, evalBox, he3, he1, he2, ihe]; ring

private lemma gridMul2_box (a0 b0 a1 b1 a2 b2 : ℝ) (cb ca : Nat) {d0 d1 : Nat} :
    ∀ {d2 b g}, ValidBox d0 d1 d2 b g → (cb + ca) * b < B →
      ValidBox d0 d1 (d2 + 1) ((cb + ca) * b) (gridMul2 cb ca g) ∧
      evalBox a0 b0 a1 b1 a2 b2 d0 d1 (d2 + 1) (gridMul2 cb ca g) =
        ((cb : ℝ) * b2 + (ca : ℝ) * a2) * evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g
  | _, _, [], _, hb => ⟨hb, by simp [gridMul2, evalBox]⟩
  | 0, b, r :: rs, ⟨hr, hrs⟩, hb => by
    subst hrs
    have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
    have hca : ca * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb
    obtain ⟨hv1, he1⟩ := rowScale_box a0 b0 a1 b1 cb hr hcb
    obtain ⟨hv2, he2⟩ := rowScale_box a0 b0 a1 b1 ca hr hca
    refine ⟨⟨validBoxRow_mono (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb hv1,
      ⟨validBoxRow_mono (Nat.mul_le_mul_right b (Nat.le_add_left ca cb)) hb hv2, rfl⟩⟩, ?_⟩
    simp only [gridMul2, bGridMul2Aux, evalBox, he1, he2]; ring
  | d2 + 1, b, r :: rs, ⟨hr, hrs⟩, hb => by
    have hcb : cb * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb
    obtain ⟨hv1, he1⟩ := rowScale_box a0 b0 a1 b1 cb hr hcb
    obtain ⟨ihv, ihe⟩ := bGridMul2Aux_box a0 b0 a1 b1 a2 b2 cb ca hr hrs hb
    refine ⟨⟨validBoxRow_mono (Nat.mul_le_mul_right b (Nat.le_add_right cb ca)) hb hv1, ihv⟩, ?_⟩
    simp only [gridMul2, evalBox, he1, ihe]; ring

private lemma checkRow_box_nonneg {a0 b0 a1 b1 : ℝ}
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) {d0 : Nat} (hd0 : d0 < 16) :
    ∀ {d1 b r}, ValidBoxRow d0 d1 b r → checkRow r = true →
      0 ≤ evalBoxRow a0 b0 a1 b1 d0 d1 r
  | _, _, [], _, _ => by simp [evalBoxRow]
  | 0, _, s :: ss, ⟨hs, hss⟩, hc => by
    subst hss
    unfold checkRow at hc
    split at hc
    · rename_i h4
      exact evalSP1_nonneg_of_c4 ha0 hb0 hd0 hs h4
    · simp at hc
  | d1 + 1, _, s :: ss, ⟨hs, hss⟩, hc => by
    unfold checkRow at hc
    split at hc
    · rename_i h4
      have h1 := evalSP1_nonneg_of_c4 ha0 hb0 hd0 hs h4
      have h2 := checkRow_box_nonneg ha0 hb0 ha1 hb1 hd0 hss hc
      have hbp : 0 ≤ b1 ^ (d1 + 1) := pow_nonneg hb1 _
      simp only [evalBoxRow]; nlinarith
    · simp at hc

private lemma checkGrid_box_nonneg {a0 b0 a1 b1 a2 b2 : ℝ}
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2) {d0 d1 : Nat} (hd0 : d0 < 16) :
    ∀ {d2 b g}, ValidBox d0 d1 d2 b g → checkGrid g = true →
      0 ≤ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 g
  | _, _, [], _, _ => by simp [evalBox]
  | 0, _, r :: rs, ⟨hr, hrs⟩, hc => by
    subst hrs
    unfold checkGrid at hc
    split at hc
    · rename_i hcr
      exact checkRow_box_nonneg ha0 hb0 ha1 hb1 hd0 hr hcr
    · simp at hc
  | d2 + 1, _, r :: rs, ⟨hr, hrs⟩, hc => by
    unfold checkGrid at hc
    split at hc
    · rename_i hcr
      have h1 := checkRow_box_nonneg ha0 hb0 ha1 hb1 hd0 hr hcr
      have h2 := checkGrid_box_nonneg ha0 hb0 ha1 hb1 ha2 hb2 hd0 hrs hc
      have hbp : 0 ≤ b2 ^ (d2 + 1) := pow_nonneg hb2 _
      simp only [evalBox]; nlinarith
    · simp at hc

structure GridB where
  g : List (List SP)
  cap : Nat
  ok : Bool

def gbOne : GridB := ⟨[[⟨1, 0⟩]], 1, true⟩
def gbZero : GridB := ⟨[], 0, true⟩

def gbAdd (a b : GridB) : GridB :=
  let nc := a.cap + b.cap
  ⟨gridAdd a.g b.g, nc, a.ok && b.ok && Nat.blt nc B⟩

def gbSub (a b : GridB) : GridB :=
  let nc := a.cap + b.cap
  ⟨gridSub a.g b.g, nc, a.ok && b.ok && Nat.blt nc B⟩

def gbScale (c : Nat) (a : GridB) : GridB :=
  if Nat.beq c 0 then ⟨[], 0, a.ok⟩
  else
    let nc := c * a.cap
    ⟨gridScale c a.g, nc, a.ok && Nat.blt nc B⟩

def gbMul0 (cb ca : Nat) (a : GridB) : GridB :=
  let nc := (cb + ca) * a.cap
  ⟨gridMul0 (cb + ca * B) a.g, nc, a.ok && Nat.blt nc B⟩

def gbMul1 (cb ca : Nat) (a : GridB) : GridB :=
  let nc := (cb + ca) * a.cap
  ⟨gridMul1 cb ca a.g, nc, a.ok && Nat.blt nc B⟩

def gbMul2 (cb ca : Nat) (a : GridB) : GridB :=
  let nc := (cb + ca) * a.cap
  ⟨gridMul2 cb ca a.g, nc, a.ok && Nat.blt nc B⟩

private lemma gbOne_box (a0 b0 a1 b1 a2 b2 : ℝ) :
    ValidBox 0 0 0 gbOne.cap gbOne.g ∧ evalBox a0 b0 a1 b1 a2 b2 0 0 0 gbOne.g = 1 := by
  refine ⟨⟨⟨⟨⟨le_rfl, B_gt_one⟩, ⟨Nat.zero_le 1, B_gt_one⟩⟩, rfl⟩, rfl⟩, ?_⟩
  simp [gbOne, evalBox, evalBoxRow, evalSP1, evalHom1]

private lemma gbZero_box (a0 b0 a1 b1 a2 b2 : ℝ) (d0 d1 d2 : Nat) :
    ValidBox d0 d1 d2 gbZero.cap gbZero.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 gbZero.g = 0 :=
  ⟨by simp [gbZero, ValidBox, B_pos], by simp [gbZero, evalBox]⟩

private lemma gbAdd_box (a0 b0 a1 b1 a2 b2 : ℝ) {d0 d1 d2 : Nat} {a b : GridB} {va vb : ℝ}
    (ha : a.ok = true → ValidBox d0 d1 d2 a.cap a.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 a.g = va)
    (hb : b.ok = true → ValidBox d0 d1 d2 b.cap b.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 b.g = vb)
    (hok : (gbAdd a b).ok = true) :
    ValidBox d0 d1 d2 (gbAdd a b).cap (gbAdd a b).g ∧
    evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 (gbAdd a b).g = va + vb := by
  unfold gbAdd at hok ⊢
  obtain ⟨hab, hlt⟩ := bool_and_true hok
  obtain ⟨haok, hbok⟩ := bool_and_true hab
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hvb, heb⟩ := hb hbok
  obtain ⟨hv, he⟩ := gridAdd_box a0 b0 a1 b1 a2 b2 hva hvb (nat_blt_true hlt)
  exact ⟨hv, by rw [he, hea, heb]⟩

private lemma gbSub_box (a0 b0 a1 b1 a2 b2 : ℝ) {d0 d1 d2 : Nat} {a b : GridB} {va vb : ℝ}
    (ha : a.ok = true → ValidBox d0 d1 d2 a.cap a.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 a.g = va)
    (hb : b.ok = true → ValidBox d0 d1 d2 b.cap b.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 b.g = vb)
    (hok : (gbSub a b).ok = true) :
    ValidBox d0 d1 d2 (gbSub a b).cap (gbSub a b).g ∧
    evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 (gbSub a b).g = va - vb := by
  unfold gbSub at hok ⊢
  obtain ⟨hab, hlt⟩ := bool_and_true hok
  obtain ⟨haok, hbok⟩ := bool_and_true hab
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hvb, heb⟩ := hb hbok
  obtain ⟨hv, he⟩ := gridSub_box a0 b0 a1 b1 a2 b2 hva hvb (nat_blt_true hlt)
  exact ⟨hv, by rw [he, hea, heb]⟩

private lemma gbScale_box (a0 b0 a1 b1 a2 b2 : ℝ) (c : Nat) {d0 d1 d2 : Nat} {a : GridB} {va : ℝ}
    (ha : a.ok = true → ValidBox d0 d1 d2 a.cap a.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 a.g = va)
    (hok : (gbScale c a).ok = true) :
    ValidBox d0 d1 d2 (gbScale c a).cap (gbScale c a).g ∧
    evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 (gbScale c a).g = (c : ℝ) * va := by
  unfold gbScale at hok ⊢
  cases hc0 : Nat.beq c 0
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨haok, hlt⟩ := bool_and_true hok
    obtain ⟨hva, hea⟩ := ha haok
    obtain ⟨hv, he⟩ := gridScale_box a0 b0 a1 b1 a2 b2 c hva (nat_blt_true hlt)
    exact ⟨hv, by rw [he, hea]⟩
  · have hcz : c = 0 := Nat.eq_of_beq_eq_true hc0
    subst hcz
    simp [evalBox, ValidBox, B_pos]

private lemma gbMul0_box (a0 b0 a1 b1 a2 b2 : ℝ) (cb ca : Nat) {d0 d1 d2 : Nat}
    {a : GridB} {va : ℝ}
    (ha : a.ok = true → ValidBox d0 d1 d2 a.cap a.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 a.g = va)
    (hok : (gbMul0 cb ca a).ok = true) :
    ValidBox (d0 + 1) d1 d2 (gbMul0 cb ca a).cap (gbMul0 cb ca a).g ∧
    evalBox a0 b0 a1 b1 a2 b2 (d0 + 1) d1 d2 (gbMul0 cb ca a).g =
      ((cb : ℝ) * b0 + (ca : ℝ) * a0) * va := by
  unfold gbMul0 at hok ⊢
  obtain ⟨haok, hlt⟩ := bool_and_true hok
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hv, he⟩ := gridMul0_box a0 b0 a1 b1 a2 b2 cb ca hva (nat_blt_true hlt)
  exact ⟨hv, by rw [he, hea]⟩

private lemma gbMul1_box (a0 b0 a1 b1 a2 b2 : ℝ) (cb ca : Nat) {d0 d1 d2 : Nat}
    {a : GridB} {va : ℝ}
    (ha : a.ok = true → ValidBox d0 d1 d2 a.cap a.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 a.g = va)
    (hok : (gbMul1 cb ca a).ok = true) :
    ValidBox d0 (d1 + 1) d2 (gbMul1 cb ca a).cap (gbMul1 cb ca a).g ∧
    evalBox a0 b0 a1 b1 a2 b2 d0 (d1 + 1) d2 (gbMul1 cb ca a).g =
      ((cb : ℝ) * b1 + (ca : ℝ) * a1) * va := by
  unfold gbMul1 at hok ⊢
  obtain ⟨haok, hlt⟩ := bool_and_true hok
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hv, he⟩ := gridMul1_box a0 b0 a1 b1 a2 b2 cb ca hva (nat_blt_true hlt)
  exact ⟨hv, by rw [he, hea]⟩

private lemma gbMul2_box (a0 b0 a1 b1 a2 b2 : ℝ) (cb ca : Nat) {d0 d1 d2 : Nat}
    {a : GridB} {va : ℝ}
    (ha : a.ok = true → ValidBox d0 d1 d2 a.cap a.g ∧ evalBox a0 b0 a1 b1 a2 b2 d0 d1 d2 a.g = va)
    (hok : (gbMul2 cb ca a).ok = true) :
    ValidBox d0 d1 (d2 + 1) (gbMul2 cb ca a).cap (gbMul2 cb ca a).g ∧
    evalBox a0 b0 a1 b1 a2 b2 d0 d1 (d2 + 1) (gbMul2 cb ca a).g =
      ((cb : ℝ) * b2 + (ca : ℝ) * a2) * va := by
  unfold gbMul2 at hok ⊢
  obtain ⟨haok, hlt⟩ := bool_and_true hok
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hv, he⟩ := gridMul2_box a0 b0 a1 b1 a2 b2 cb ca hva (nat_blt_true hlt)
  exact ⟨hv, by rw [he, hea]⟩

def sRowMulAux (m a1 : Nat) (prev : SP) : List SP → List SP
  | [] => [⟨a1 * prev.p, a1 * prev.n⟩]
  | s :: ss => ⟨m * s.p + a1 * prev.p, m * s.n + a1 * prev.n⟩ :: sRowMulAux m a1 s ss

def sRowMul (m a1 : Nat) : List SP → List SP
  | [] => []
  | s :: ss => ⟨m * s.p, m * s.n⟩ :: sRowMulAux m a1 s ss

def sGridMulAux (m a1 a2 : Nat) (prevR : List SP) : List (List SP) → List (List SP)
  | [] => [rowScale a2 prevR]
  | r :: rs => rowAdd (sRowMul m a1 r) (rowScale a2 prevR) :: sGridMulAux m a1 a2 r rs

def sGridMul (a0 a1 a2 a3 : Nat) : List (List SP) → List (List SP)
  | [] => []
  | r :: rs =>
    let m := a3 + a0 * B
    sRowMul m a1 r :: sGridMulAux m a1 a2 r rs

def gbSimpMulLin (a0 a1 a2 a3 : Nat) (a : GridB) : GridB :=
  let nc := (a0 + a1 + a2 + a3) * a.cap
  ⟨sGridMul a0 a1 a2 a3 a.g, nc, a.ok && Nat.blt nc B⟩

def gbSimpLift : Nat → GridB → GridB
  | 0, a => a
  | k + 1, a => gbSimpLift k (gbSimpMulLin 1 1 1 1 a)

def ValidSimpRow (d b : Nat) : List SP → Prop
  | [] => b < B
  | s :: ss =>
    match d with
    | 0 => ValidSP 0 b s ∧ ss = []
    | d' + 1 => ValidSP (d' + 1) b s ∧ ValidSimpRow d' b ss

def evalSimpRow (u0 u1 u3 : ℝ) : Nat → List SP → ℝ
  | _, [] => 0
  | 0, s :: _ => evalSP1 u0 u3 0 s
  | d + 1, s :: ss => evalSP1 u0 u3 (d + 1) s + u1 * evalSimpRow u0 u1 u3 d ss

def ValidSimp (d b : Nat) : List (List SP) → Prop
  | [] => b < B
  | r :: rs =>
    match d with
    | 0 => ValidSimpRow 0 b r ∧ rs = []
    | d' + 1 => ValidSimpRow (d' + 1) b r ∧ ValidSimp d' b rs

def evalSimp (u0 u1 u2 u3 : ℝ) : Nat → List (List SP) → ℝ
  | _, [] => 0
  | 0, r :: _ => evalSimpRow u0 u1 u3 0 r
  | d + 1, r :: rs => evalSimpRow u0 u1 u3 (d + 1) r + u2 * evalSimp u0 u1 u2 u3 d rs

private lemma validSimpRow_mono :
    ∀ {d b1 b2 r}, b1 ≤ b2 → b2 < B → ValidSimpRow d b1 r → ValidSimpRow d b2 r
  | _, _, _, [], _, hb2, _ => by simp [ValidSimpRow, hb2]
  | 0, _, _, _ :: _, h12, hb2, ⟨h1, h2⟩ => ⟨validSP_mono h12 hb2 h1, h2⟩
  | d + 1, _, _, _ :: _, h12, hb2, ⟨h1, h2⟩ =>
    ⟨validSP_mono h12 hb2 h1, validSimpRow_mono h12 hb2 h2⟩

private lemma validSimp_mono :
    ∀ {d b1 b2 g}, b1 ≤ b2 → b2 < B → ValidSimp d b1 g → ValidSimp d b2 g
  | _, _, _, [], _, hb2, _ => by simp [ValidSimp, hb2]
  | 0, _, _, _ :: _, h12, hb2, ⟨h1, h2⟩ => ⟨validSimpRow_mono h12 hb2 h1, h2⟩
  | d + 1, _, _, _ :: _, h12, hb2, ⟨h1, h2⟩ =>
    ⟨validSimpRow_mono h12 hb2 h1, validSimp_mono h12 hb2 h2⟩

private lemma rowNeg_simp (u0 u1 u3 : ℝ) :
    ∀ {d b r}, ValidSimpRow d b r →
      ValidSimpRow d b (rowNeg r) ∧
      evalSimpRow u0 u1 u3 d (rowNeg r) = -evalSimpRow u0 u1 u3 d r
  | _, _, [], h => ⟨h, by simp [rowNeg, evalSimpRow]⟩
  | 0, _, s :: ss, ⟨hs, hss⟩ => by
    subst hss; exact ⟨⟨⟨hs.2, hs.1⟩, rfl⟩, by simp [rowNeg, evalSimpRow, evalSP1]⟩
  | d + 1, _, s :: ss, ⟨hs, hss⟩ => by
    obtain ⟨ihv, ihe⟩ := rowNeg_simp u0 u1 u3 hss
    refine ⟨⟨⟨hs.2, hs.1⟩, ihv⟩, ?_⟩
    simp only [rowNeg, evalSimpRow, ihe]; unfold evalSP1; ring

private lemma rowAdd_simp (u0 u1 u3 : ℝ) :
    ∀ {d b1 b2 r1 r2}, ValidSimpRow d b1 r1 → ValidSimpRow d b2 r2 → b1 + b2 < B →
      ValidSimpRow d (b1 + b2) (rowAdd r1 r2) ∧
      evalSimpRow u0 u1 u3 d (rowAdd r1 r2) =
        evalSimpRow u0 u1 u3 d r1 + evalSimpRow u0 u1 u3 d r2
  | _, _, _, [], r2, _, hr2, hb =>
    ⟨validSimpRow_mono (Nat.le_add_left _ _) hb hr2, by simp [rowAdd, evalSimpRow]⟩
  | 0, _, _, s1 :: ss1, [], ⟨hs1, hss1⟩, _, hb => by
    subst hss1
    exact ⟨⟨validSP_mono (Nat.le_add_right _ _) hb hs1, rfl⟩, by simp [rowAdd, evalSimpRow]⟩
  | d + 1, _, _, s1 :: ss1, [], ⟨hs1, hss1⟩, _, hb =>
    ⟨⟨validSP_mono (Nat.le_add_right _ _) hb hs1,
      validSimpRow_mono (Nat.le_add_right _ _) hb hss1⟩, by simp [rowAdd, evalSimpRow]⟩
  | 0, _, _, s1 :: ss1, s2 :: ss2, ⟨hs1, hss1⟩, ⟨hs2, hss2⟩, hb => by
    subst hss1; subst hss2
    obtain ⟨hpv, hpe⟩ := valid1_add u0 u3 hs1.1 hs2.1 hb
    obtain ⟨hnv, hne⟩ := valid1_add u0 u3 hs1.2 hs2.2 hb
    exact ⟨⟨⟨hpv, hnv⟩, rfl⟩, by simp only [rowAdd, evalSimpRow, evalSP1, hpe, hne]; ring⟩
  | d + 1, _, _, s1 :: ss1, s2 :: ss2, ⟨hs1, hss1⟩, ⟨hs2, hss2⟩, hb => by
    obtain ⟨hpv, hpe⟩ := valid1_add u0 u3 hs1.1 hs2.1 hb
    obtain ⟨hnv, hne⟩ := valid1_add u0 u3 hs1.2 hs2.2 hb
    obtain ⟨ihv, ihe⟩ := rowAdd_simp u0 u1 u3 hss1 hss2 hb
    exact ⟨⟨⟨hpv, hnv⟩, ihv⟩, by simp only [rowAdd, evalSimpRow, evalSP1, hpe, hne, ihe]; ring⟩

private lemma rowSub_simp (u0 u1 u3 : ℝ) :
    ∀ {d b1 b2 r1 r2}, ValidSimpRow d b1 r1 → ValidSimpRow d b2 r2 → b1 + b2 < B →
      ValidSimpRow d (b1 + b2) (rowSub r1 r2) ∧
      evalSimpRow u0 u1 u3 d (rowSub r1 r2) =
        evalSimpRow u0 u1 u3 d r1 - evalSimpRow u0 u1 u3 d r2
  | _, _, _, [], r2, _, hr2, hb => by
    obtain ⟨hv, he⟩ := rowNeg_simp u0 u1 u3 hr2
    exact ⟨validSimpRow_mono (Nat.le_add_left _ _) hb hv, by simp [rowSub, evalSimpRow, he]⟩
  | 0, _, _, s1 :: ss1, [], ⟨hs1, hss1⟩, _, hb => by
    subst hss1
    exact ⟨⟨validSP_mono (Nat.le_add_right _ _) hb hs1, rfl⟩, by simp [rowSub, evalSimpRow]⟩
  | d + 1, _, _, s1 :: ss1, [], ⟨hs1, hss1⟩, _, hb =>
    ⟨⟨validSP_mono (Nat.le_add_right _ _) hb hs1,
      validSimpRow_mono (Nat.le_add_right _ _) hb hss1⟩, by simp [rowSub, evalSimpRow]⟩
  | 0, _, _, s1 :: ss1, s2 :: ss2, ⟨hs1, hss1⟩, ⟨hs2, hss2⟩, hb => by
    subst hss1; subst hss2
    obtain ⟨hpv, hpe⟩ := valid1_add u0 u3 hs1.1 hs2.2 hb
    obtain ⟨hnv, hne⟩ := valid1_add u0 u3 hs1.2 hs2.1 hb
    exact ⟨⟨⟨hpv, hnv⟩, rfl⟩, by simp only [rowSub, evalSimpRow, evalSP1, hpe, hne]; ring⟩
  | d + 1, _, _, s1 :: ss1, s2 :: ss2, ⟨hs1, hss1⟩, ⟨hs2, hss2⟩, hb => by
    obtain ⟨hpv, hpe⟩ := valid1_add u0 u3 hs1.1 hs2.2 hb
    obtain ⟨hnv, hne⟩ := valid1_add u0 u3 hs1.2 hs2.1 hb
    obtain ⟨ihv, ihe⟩ := rowSub_simp u0 u1 u3 hss1 hss2 hb
    exact ⟨⟨⟨hpv, hnv⟩, ihv⟩, by simp only [rowSub, evalSimpRow, evalSP1, hpe, hne, ihe]; ring⟩

private lemma rowScale_simp (u0 u1 u3 : ℝ) (c : Nat) :
    ∀ {d b r}, ValidSimpRow d b r → c * b < B →
      ValidSimpRow d (c * b) (rowScale c r) ∧
      evalSimpRow u0 u1 u3 d (rowScale c r) = (c : ℝ) * evalSimpRow u0 u1 u3 d r
  | _, _, [], _, hb => ⟨by simp [rowScale, ValidSimpRow, hb], by simp [rowScale, evalSimpRow]⟩
  | 0, _, s :: ss, ⟨hs, hss⟩, hb => by
    subst hss
    obtain ⟨hpv, hpe⟩ := valid1_scale u0 u3 c hs.1 hb
    obtain ⟨hnv, hne⟩ := valid1_scale u0 u3 c hs.2 hb
    exact ⟨⟨⟨hpv, hnv⟩, rfl⟩, by simp only [rowScale, evalSimpRow, evalSP1, hpe, hne]; ring⟩
  | d + 1, _, s :: ss, ⟨hs, hss⟩, hb => by
    obtain ⟨hpv, hpe⟩ := valid1_scale u0 u3 c hs.1 hb
    obtain ⟨hnv, hne⟩ := valid1_scale u0 u3 c hs.2 hb
    obtain ⟨ihv, ihe⟩ := rowScale_simp u0 u1 u3 c hss hb
    exact ⟨⟨⟨hpv, hnv⟩, ihv⟩, by simp only [rowScale, evalSimpRow, evalSP1, hpe, hne, ihe]; ring⟩

private lemma sRowMulAux_simp (u0 u1 u3 : ℝ) (a0 a1 a3 : Nat) :
    ∀ {d b prev r}, ValidSP (d + 1) b prev → ValidSimpRow d b r → (a3 + a0 + a1) * b < B →
      ValidSimpRow (d + 1) ((a3 + a0 + a1) * b) (sRowMulAux (a3 + a0 * B) a1 prev r) ∧
      evalSimpRow u0 u1 u3 (d + 1) (sRowMulAux (a3 + a0 * B) a1 prev r) =
        (a1 : ℝ) * evalSP1 u0 u3 (d + 1) prev +
        ((a3 : ℝ) * u3 + (a0 : ℝ) * u0 + (a1 : ℝ) * u1) * evalSimpRow u0 u1 u3 d r
  | d, b, prev, [], hprev, _, hb => by
    have ha1 : a1 * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left a1 _)) hb
    obtain ⟨hpv, hpe⟩ := valid1_scale u0 u3 a1 hprev.1 ha1
    obtain ⟨hnv, hne⟩ := valid1_scale u0 u3 a1 hprev.2 ha1
    have hm : ValidSP (d + 1) ((a3 + a0 + a1) * b) ⟨a1 * prev.p, a1 * prev.n⟩ :=
      validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_left a1 (a3 + a0))) hb ⟨hpv, hnv⟩
    refine ⟨⟨hm, by cases d <;> exact hb⟩, ?_⟩
    simp only [sRowMulAux, evalSimpRow, evalSP1, hpe, hne]; ring
  | 0, b, prev, s :: ss, hprev, ⟨hs, hss⟩, hb => by
    subst hss
    have h30 : (a3 + a0) * b < B :=
      lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right _ a1)) hb
    have ha1 : a1 * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left a1 _)) hb
    have hsum : (a3 + a0) * b + a1 * b < B := by rwa [← Nat.add_mul]
    have heq : (a3 + a0) * b + a1 * b = (a3 + a0 + a1) * b := by ring
    obtain ⟨hp1, hpe1⟩ := valid1_mulLin u0 u3 a3 a0 hs.1 h30
    obtain ⟨hn1, hne1⟩ := valid1_mulLin u0 u3 a3 a0 hs.2 h30
    obtain ⟨hp2, hpe2⟩ := valid1_scale u0 u3 a1 hprev.1 ha1
    obtain ⟨hn2, hne2⟩ := valid1_scale u0 u3 a1 hprev.2 ha1
    obtain ⟨hp3, hpe3⟩ := valid1_add u0 u3 hp1 hp2 hsum
    obtain ⟨hn3, hne3⟩ := valid1_add u0 u3 hn1 hn2 hsum
    obtain ⟨hp4, hpe4⟩ := valid1_scale u0 u3 a1 hs.1 ha1
    obtain ⟨hn4, hne4⟩ := valid1_scale u0 u3 a1 hs.2 ha1
    rw [heq] at hp3 hn3
    refine ⟨⟨⟨hp3, hn3⟩,
      ⟨validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_left a1 (a3 + a0))) hb ⟨hp4, hn4⟩, rfl⟩⟩,
      ?_⟩
    simp only [sRowMulAux, evalSimpRow, evalSP1, hpe3, hne3, hpe1, hne1, hpe2, hne2, hpe4, hne4]
    ring
  | d + 1, b, prev, s :: ss, hprev, ⟨hs, hss⟩, hb => by
    have h30 : (a3 + a0) * b < B :=
      lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right _ a1)) hb
    have ha1 : a1 * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left a1 _)) hb
    have hsum : (a3 + a0) * b + a1 * b < B := by rwa [← Nat.add_mul]
    have heq : (a3 + a0) * b + a1 * b = (a3 + a0 + a1) * b := by ring
    obtain ⟨hp1, hpe1⟩ := valid1_mulLin u0 u3 a3 a0 hs.1 h30
    obtain ⟨hn1, hne1⟩ := valid1_mulLin u0 u3 a3 a0 hs.2 h30
    obtain ⟨hp2, hpe2⟩ := valid1_scale u0 u3 a1 hprev.1 ha1
    obtain ⟨hn2, hne2⟩ := valid1_scale u0 u3 a1 hprev.2 ha1
    obtain ⟨hp3, hpe3⟩ := valid1_add u0 u3 hp1 hp2 hsum
    obtain ⟨hn3, hne3⟩ := valid1_add u0 u3 hn1 hn2 hsum
    rw [heq] at hp3 hn3
    obtain ⟨ihv, ihe⟩ := sRowMulAux_simp u0 u1 u3 a0 a1 a3 hs hss hb
    refine ⟨⟨⟨hp3, hn3⟩, ihv⟩, ?_⟩
    simp only [sRowMulAux, evalSimpRow, ihe]
    have hs1 : evalSP1 u0 u3 (d + 2) ⟨(a3 + a0 * B) * s.p + a1 * prev.p,
        (a3 + a0 * B) * s.n + a1 * prev.n⟩ =
        ((a3 : ℝ) * u3 + (a0 : ℝ) * u0) * evalSP1 u0 u3 (d + 1) s +
        (a1 : ℝ) * evalSP1 u0 u3 (d + 2) prev := by
      simp only [evalSP1, hpe3, hne3, hpe1, hne1, hpe2, hne2]; ring
    rw [hs1]; ring

private lemma sRowMul_simp (u0 u1 u3 : ℝ) (a0 a1 a3 : Nat) :
    ∀ {d b r}, ValidSimpRow d b r → (a3 + a0 + a1) * b < B →
      ValidSimpRow (d + 1) ((a3 + a0 + a1) * b) (sRowMul (a3 + a0 * B) a1 r) ∧
      evalSimpRow u0 u1 u3 (d + 1) (sRowMul (a3 + a0 * B) a1 r) =
        ((a3 : ℝ) * u3 + (a0 : ℝ) * u0 + (a1 : ℝ) * u1) * evalSimpRow u0 u1 u3 d r
  | _, _, [], _, hb => ⟨hb, by simp [sRowMul, evalSimpRow]⟩
  | 0, b, s :: ss, ⟨hs, hss⟩, hb => by
    subst hss
    have h30 : (a3 + a0) * b < B :=
      lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right _ a1)) hb
    have ha1 : a1 * b < B := lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_left a1 _)) hb
    obtain ⟨hp1, hpe1⟩ := valid1_mulLin u0 u3 a3 a0 hs.1 h30
    obtain ⟨hn1, hne1⟩ := valid1_mulLin u0 u3 a3 a0 hs.2 h30
    obtain ⟨hp2, hpe2⟩ := valid1_scale u0 u3 a1 hs.1 ha1
    obtain ⟨hn2, hne2⟩ := valid1_scale u0 u3 a1 hs.2 ha1
    refine ⟨⟨validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_right _ a1)) hb ⟨hp1, hn1⟩,
      ⟨validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_left a1 _)) hb ⟨hp2, hn2⟩, rfl⟩⟩, ?_⟩
    simp only [sRowMul, sRowMulAux, evalSimpRow, evalSP1, hpe1, hne1, hpe2, hne2]; ring
  | d + 1, b, s :: ss, ⟨hs, hss⟩, hb => by
    have h30 : (a3 + a0) * b < B :=
      lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right _ a1)) hb
    obtain ⟨hp1, hpe1⟩ := valid1_mulLin u0 u3 a3 a0 hs.1 h30
    obtain ⟨hn1, hne1⟩ := valid1_mulLin u0 u3 a3 a0 hs.2 h30
    obtain ⟨ihv, ihe⟩ := sRowMulAux_simp u0 u1 u3 a0 a1 a3 hs hss hb
    refine ⟨⟨validSP_mono (Nat.mul_le_mul_right b (Nat.le_add_right _ a1)) hb ⟨hp1, hn1⟩, ihv⟩, ?_⟩
    simp only [sRowMul, evalSimpRow, ihe]
    have hs1 : evalSP1 u0 u3 (d + 2) ⟨(a3 + a0 * B) * s.p, (a3 + a0 * B) * s.n⟩ =
        ((a3 : ℝ) * u3 + (a0 : ℝ) * u0) * evalSP1 u0 u3 (d + 1) s := by
      simp only [evalSP1, hpe1, hne1]; ring
    rw [hs1]; ring

private lemma sGridMulAux_simp (u0 u1 u2 u3 : ℝ) (a0 a1 a2 a3 : Nat) :
    ∀ {d b prevR g}, ValidSimpRow (d + 1) b prevR → ValidSimp d b g →
      (a0 + a1 + a2 + a3) * b < B →
      ValidSimp (d + 1) ((a0 + a1 + a2 + a3) * b) (sGridMulAux (a3 + a0 * B) a1 a2 prevR g) ∧
      evalSimp u0 u1 u2 u3 (d + 1) (sGridMulAux (a3 + a0 * B) a1 a2 prevR g) =
        (a2 : ℝ) * evalSimpRow u0 u1 u3 (d + 1) prevR +
        ((a0 : ℝ) * u0 + (a1 : ℝ) * u1 + (a2 : ℝ) * u2 + (a3 : ℝ) * u3) *
          evalSimp u0 u1 u2 u3 d g
  | d, b, prevR, [], hprev, _, hb => by
    have ha2 : a2 * b < B := by
      have : a2 ≤ a0 + a1 + a2 + a3 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right b this) hb
    obtain ⟨hv, he⟩ := rowScale_simp u0 u1 u3 a2 hprev ha2
    have hm := validSimpRow_mono (Nat.mul_le_mul_right b (by omega : a2 ≤ a0 + a1 + a2 + a3)) hb hv
    refine ⟨⟨hm, by cases d <;> exact hb⟩, ?_⟩
    simp only [sGridMulAux, evalSimp, he]; ring
  | 0, b, prevR, r :: rs, hprev, ⟨hr, hrs⟩, hb => by
    subst hrs
    have h301 : (a3 + a0 + a1) * b < B := by
      have : a3 + a0 + a1 ≤ a0 + a1 + a2 + a3 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right b this) hb
    have ha2 : a2 * b < B := by
      have : a2 ≤ a0 + a1 + a2 + a3 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right b this) hb
    have hsum : (a3 + a0 + a1) * b + a2 * b < B := by
      have heq : (a3 + a0 + a1) * b + a2 * b = (a0 + a1 + a2 + a3) * b := by ring
      rwa [heq]
    have heq : (a3 + a0 + a1) * b + a2 * b = (a0 + a1 + a2 + a3) * b := by ring
    obtain ⟨hv1, he1⟩ := sRowMul_simp u0 u1 u3 a0 a1 a3 hr h301
    obtain ⟨hv2, he2⟩ := rowScale_simp u0 u1 u3 a2 hprev ha2
    obtain ⟨hv3, he3⟩ := rowAdd_simp u0 u1 u3 hv1 hv2 hsum
    obtain ⟨hv4, he4⟩ := rowScale_simp u0 u1 u3 a2 hr ha2
    rw [heq] at hv3
    refine ⟨⟨hv3,
      ⟨validSimpRow_mono (Nat.mul_le_mul_right b (by omega : a2 ≤ a0 + a1 + a2 + a3)) hb hv4, rfl⟩⟩,
      ?_⟩
    simp only [sGridMulAux, evalSimp, he3, he1, he2, he4]; ring
  | d + 1, b, prevR, r :: rs, hprev, ⟨hr, hrs⟩, hb => by
    have h301 : (a3 + a0 + a1) * b < B := by
      have : a3 + a0 + a1 ≤ a0 + a1 + a2 + a3 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right b this) hb
    have ha2 : a2 * b < B := by
      have : a2 ≤ a0 + a1 + a2 + a3 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right b this) hb
    have hsum : (a3 + a0 + a1) * b + a2 * b < B := by
      have heq : (a3 + a0 + a1) * b + a2 * b = (a0 + a1 + a2 + a3) * b := by ring
      rwa [heq]
    have heq : (a3 + a0 + a1) * b + a2 * b = (a0 + a1 + a2 + a3) * b := by ring
    obtain ⟨hv1, he1⟩ := sRowMul_simp u0 u1 u3 a0 a1 a3 hr h301
    obtain ⟨hv2, he2⟩ := rowScale_simp u0 u1 u3 a2 hprev ha2
    obtain ⟨hv3, he3⟩ := rowAdd_simp u0 u1 u3 hv1 hv2 hsum
    rw [heq] at hv3
    obtain ⟨ihv, ihe⟩ := sGridMulAux_simp u0 u1 u2 u3 a0 a1 a2 a3 hr hrs hb
    refine ⟨⟨hv3, ihv⟩, ?_⟩
    simp only [sGridMulAux, evalSimp, he3, he1, he2, ihe]; ring

private lemma sGridMul_simp (u0 u1 u2 u3 : ℝ) (a0 a1 a2 a3 : Nat) :
    ∀ {d b g}, ValidSimp d b g → (a0 + a1 + a2 + a3) * b < B →
      ValidSimp (d + 1) ((a0 + a1 + a2 + a3) * b) (sGridMul a0 a1 a2 a3 g) ∧
      evalSimp u0 u1 u2 u3 (d + 1) (sGridMul a0 a1 a2 a3 g) =
        ((a0 : ℝ) * u0 + (a1 : ℝ) * u1 + (a2 : ℝ) * u2 + (a3 : ℝ) * u3) *
          evalSimp u0 u1 u2 u3 d g
  | _, _, [], _, hb => ⟨hb, by simp [sGridMul, evalSimp]⟩
  | 0, b, r :: rs, ⟨hr, hrs⟩, hb => by
    subst hrs
    have h301 : (a3 + a0 + a1) * b < B := by
      have : a3 + a0 + a1 ≤ a0 + a1 + a2 + a3 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right b this) hb
    have ha2 : a2 * b < B := by
      have : a2 ≤ a0 + a1 + a2 + a3 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right b this) hb
    obtain ⟨hv1, he1⟩ := sRowMul_simp u0 u1 u3 a0 a1 a3 hr h301
    obtain ⟨hv2, he2⟩ := rowScale_simp u0 u1 u3 a2 hr ha2
    refine ⟨⟨validSimpRow_mono
      (Nat.mul_le_mul_right b (by omega : a3 + a0 + a1 ≤ a0 + a1 + a2 + a3))
      hb hv1,
      ⟨validSimpRow_mono (Nat.mul_le_mul_right b (by omega : a2 ≤ a0 + a1 + a2 + a3)) hb hv2, rfl⟩⟩,
      ?_⟩
    simp only [sGridMul, sGridMulAux, evalSimp, he1, he2]; ring
  | d + 1, b, r :: rs, ⟨hr, hrs⟩, hb => by
    have h301 : (a3 + a0 + a1) * b < B := by
      have : a3 + a0 + a1 ≤ a0 + a1 + a2 + a3 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right b this) hb
    obtain ⟨hv1, he1⟩ := sRowMul_simp u0 u1 u3 a0 a1 a3 hr h301
    obtain ⟨ihv, ihe⟩ := sGridMulAux_simp u0 u1 u2 u3 a0 a1 a2 a3 hr hrs hb
    refine ⟨⟨validSimpRow_mono
      (Nat.mul_le_mul_right b (by omega : a3 + a0 + a1 ≤ a0 + a1 + a2 + a3))
      hb hv1, ihv⟩, ?_⟩
    simp only [sGridMul, evalSimp, he1, ihe]; ring

private lemma gridNeg_simp (u0 u1 u2 u3 : ℝ) :
    ∀ {d b g}, ValidSimp d b g →
      ValidSimp d b (gridNeg g) ∧
      evalSimp u0 u1 u2 u3 d (gridNeg g) = -evalSimp u0 u1 u2 u3 d g
  | _, _, [], h => ⟨h, by simp [gridNeg, evalSimp]⟩
  | 0, _, r :: rs, ⟨hr, hrs⟩ => by
    subst hrs
    obtain ⟨hv, he⟩ := rowNeg_simp u0 u1 u3 hr
    exact ⟨⟨hv, rfl⟩, by simp [gridNeg, evalSimp, he]⟩
  | d + 1, _, r :: rs, ⟨hr, hrs⟩ => by
    obtain ⟨hv, he⟩ := rowNeg_simp u0 u1 u3 hr
    obtain ⟨ihv, ihe⟩ := gridNeg_simp u0 u1 u2 u3 hrs
    exact ⟨⟨hv, ihv⟩, by simp only [gridNeg, evalSimp, he, ihe]; ring⟩

private lemma gridAdd_simp (u0 u1 u2 u3 : ℝ) :
    ∀ {d b1 b2 g1 g2}, ValidSimp d b1 g1 → ValidSimp d b2 g2 → b1 + b2 < B →
      ValidSimp d (b1 + b2) (gridAdd g1 g2) ∧
      evalSimp u0 u1 u2 u3 d (gridAdd g1 g2) =
        evalSimp u0 u1 u2 u3 d g1 + evalSimp u0 u1 u2 u3 d g2
  | _, _, _, [], g2, _, hg2, hb =>
    ⟨validSimp_mono (Nat.le_add_left _ _) hb hg2, by simp [gridAdd, evalSimp]⟩
  | 0, _, _, r1 :: rs1, [], ⟨hr1, hrs1⟩, _, hb => by
    subst hrs1
    exact ⟨⟨validSimpRow_mono (Nat.le_add_right _ _) hb hr1, rfl⟩, by simp [gridAdd, evalSimp]⟩
  | d + 1, _, _, r1 :: rs1, [], ⟨hr1, hrs1⟩, _, hb =>
    ⟨⟨validSimpRow_mono (Nat.le_add_right _ _) hb hr1,
      validSimp_mono (Nat.le_add_right _ _) hb hrs1⟩, by simp [gridAdd, evalSimp]⟩
  | 0, _, _, r1 :: rs1, r2 :: rs2, ⟨hr1, hrs1⟩, ⟨hr2, hrs2⟩, hb => by
    subst hrs1; subst hrs2
    obtain ⟨hv, he⟩ := rowAdd_simp u0 u1 u3 hr1 hr2 hb
    exact ⟨⟨hv, rfl⟩, by simp [gridAdd, evalSimp, he]⟩
  | d + 1, _, _, r1 :: rs1, r2 :: rs2, ⟨hr1, hrs1⟩, ⟨hr2, hrs2⟩, hb => by
    obtain ⟨hv, he⟩ := rowAdd_simp u0 u1 u3 hr1 hr2 hb
    obtain ⟨ihv, ihe⟩ := gridAdd_simp u0 u1 u2 u3 hrs1 hrs2 hb
    exact ⟨⟨hv, ihv⟩, by simp only [gridAdd, evalSimp, he, ihe]; ring⟩

private lemma gridSub_simp (u0 u1 u2 u3 : ℝ) :
    ∀ {d b1 b2 g1 g2}, ValidSimp d b1 g1 → ValidSimp d b2 g2 → b1 + b2 < B →
      ValidSimp d (b1 + b2) (gridSub g1 g2) ∧
      evalSimp u0 u1 u2 u3 d (gridSub g1 g2) =
        evalSimp u0 u1 u2 u3 d g1 - evalSimp u0 u1 u2 u3 d g2
  | _, _, _, [], g2, _, hg2, hb => by
    obtain ⟨hv, he⟩ := gridNeg_simp u0 u1 u2 u3 hg2
    exact ⟨validSimp_mono (Nat.le_add_left _ _) hb hv, by simp [gridSub, evalSimp, he]⟩
  | 0, _, _, r1 :: rs1, [], ⟨hr1, hrs1⟩, _, hb => by
    subst hrs1
    exact ⟨⟨validSimpRow_mono (Nat.le_add_right _ _) hb hr1, rfl⟩, by simp [gridSub, evalSimp]⟩
  | d + 1, _, _, r1 :: rs1, [], ⟨hr1, hrs1⟩, _, hb =>
    ⟨⟨validSimpRow_mono (Nat.le_add_right _ _) hb hr1,
      validSimp_mono (Nat.le_add_right _ _) hb hrs1⟩, by simp [gridSub, evalSimp]⟩
  | 0, _, _, r1 :: rs1, r2 :: rs2, ⟨hr1, hrs1⟩, ⟨hr2, hrs2⟩, hb => by
    subst hrs1; subst hrs2
    obtain ⟨hv, he⟩ := rowSub_simp u0 u1 u3 hr1 hr2 hb
    exact ⟨⟨hv, rfl⟩, by simp [gridSub, evalSimp, he]⟩
  | d + 1, _, _, r1 :: rs1, r2 :: rs2, ⟨hr1, hrs1⟩, ⟨hr2, hrs2⟩, hb => by
    obtain ⟨hv, he⟩ := rowSub_simp u0 u1 u3 hr1 hr2 hb
    obtain ⟨ihv, ihe⟩ := gridSub_simp u0 u1 u2 u3 hrs1 hrs2 hb
    exact ⟨⟨hv, ihv⟩, by simp only [gridSub, evalSimp, he, ihe]; ring⟩

private lemma gridScale_simp (u0 u1 u2 u3 : ℝ) (c : Nat) :
    ∀ {d b g}, ValidSimp d b g → c * b < B →
      ValidSimp d (c * b) (gridScale c g) ∧
      evalSimp u0 u1 u2 u3 d (gridScale c g) = (c : ℝ) * evalSimp u0 u1 u2 u3 d g
  | _, _, [], _, hb => ⟨by simp [gridScale, ValidSimp, hb], by simp [gridScale, evalSimp]⟩
  | 0, _, r :: rs, ⟨hr, hrs⟩, hb => by
    subst hrs
    obtain ⟨hv, he⟩ := rowScale_simp u0 u1 u3 c hr hb
    exact ⟨⟨hv, rfl⟩, by simp [gridScale, evalSimp, he]⟩
  | d + 1, _, r :: rs, ⟨hr, hrs⟩, hb => by
    obtain ⟨hv, he⟩ := rowScale_simp u0 u1 u3 c hr hb
    obtain ⟨ihv, ihe⟩ := gridScale_simp u0 u1 u2 u3 c hrs hb
    exact ⟨⟨hv, ihv⟩, by simp only [gridScale, evalSimp, he, ihe]; ring⟩

private lemma checkRow_simp_nonneg {u0 u1 u3 : ℝ} (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu3 : 0 ≤ u3) :
    ∀ {d b r}, d < 16 → ValidSimpRow d b r → checkRow r = true →
      0 ≤ evalSimpRow u0 u1 u3 d r
  | _, _, [], _, _, _ => by simp [evalSimpRow]
  | 0, _, s :: ss, hd, ⟨hs, hss⟩, hc => by
    subst hss
    unfold checkRow at hc
    split at hc
    · rename_i h4
      exact evalSP1_nonneg_of_c4 hu0 hu3 hd hs h4
    · simp at hc
  | d + 1, _, s :: ss, hd, ⟨hs, hss⟩, hc => by
    unfold checkRow at hc
    split at hc
    · rename_i h4
      have h1 := evalSP1_nonneg_of_c4 hu0 hu3 hd hs h4
      have h2 := checkRow_simp_nonneg hu0 hu1 hu3 (by omega) hss hc
      simp only [evalSimpRow]; nlinarith
    · simp at hc

private lemma checkGrid_simp_nonneg {u0 u1 u2 u3 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) :
    ∀ {d b g}, d < 16 → ValidSimp d b g → checkGrid g = true →
      0 ≤ evalSimp u0 u1 u2 u3 d g
  | _, _, [], _, _, _ => by simp [evalSimp]
  | 0, _, r :: rs, hd, ⟨hr, hrs⟩, hc => by
    subst hrs
    unfold checkGrid at hc
    split at hc
    · rename_i hcr
      exact checkRow_simp_nonneg hu0 hu1 hu3 hd hr hcr
    · simp at hc
  | d + 1, _, r :: rs, hd, ⟨hr, hrs⟩, hc => by
    unfold checkGrid at hc
    split at hc
    · rename_i hcr
      have h1 := checkRow_simp_nonneg hu0 hu1 hu3 hd hr hcr
      have h2 := checkGrid_simp_nonneg hu0 hu1 hu2 hu3 (by omega) hrs hc
      simp only [evalSimp]; nlinarith
    · simp at hc

private lemma gbOne_simp (u0 u1 u2 u3 : ℝ) :
    ValidSimp 0 gbOne.cap gbOne.g ∧ evalSimp u0 u1 u2 u3 0 gbOne.g = 1 := by
  refine ⟨⟨⟨⟨⟨le_rfl, B_gt_one⟩, ⟨Nat.zero_le 1, B_gt_one⟩⟩, rfl⟩, rfl⟩, ?_⟩
  simp [gbOne, evalSimp, evalSimpRow, evalSP1, evalHom1]

private lemma gbZero_simp (u0 u1 u2 u3 : ℝ) (d : Nat) :
    ValidSimp d gbZero.cap gbZero.g ∧ evalSimp u0 u1 u2 u3 d gbZero.g = 0 :=
  ⟨by simp [gbZero, ValidSimp, B_pos], by simp [gbZero, evalSimp]⟩

private lemma gbAdd_simp (u0 u1 u2 u3 : ℝ) {d : Nat} {a b : GridB} {va vb : ℝ}
    (ha : a.ok = true → ValidSimp d a.cap a.g ∧ evalSimp u0 u1 u2 u3 d a.g = va)
    (hb : b.ok = true → ValidSimp d b.cap b.g ∧ evalSimp u0 u1 u2 u3 d b.g = vb)
    (hok : (gbAdd a b).ok = true) :
    ValidSimp d (gbAdd a b).cap (gbAdd a b).g ∧
    evalSimp u0 u1 u2 u3 d (gbAdd a b).g = va + vb := by
  unfold gbAdd at hok ⊢
  obtain ⟨hab, hlt⟩ := bool_and_true hok
  obtain ⟨haok, hbok⟩ := bool_and_true hab
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hvb, heb⟩ := hb hbok
  obtain ⟨hv, he⟩ := gridAdd_simp u0 u1 u2 u3 hva hvb (nat_blt_true hlt)
  exact ⟨hv, by rw [he, hea, heb]⟩

private lemma gbSub_simp (u0 u1 u2 u3 : ℝ) {d : Nat} {a b : GridB} {va vb : ℝ}
    (ha : a.ok = true → ValidSimp d a.cap a.g ∧ evalSimp u0 u1 u2 u3 d a.g = va)
    (hb : b.ok = true → ValidSimp d b.cap b.g ∧ evalSimp u0 u1 u2 u3 d b.g = vb)
    (hok : (gbSub a b).ok = true) :
    ValidSimp d (gbSub a b).cap (gbSub a b).g ∧
    evalSimp u0 u1 u2 u3 d (gbSub a b).g = va - vb := by
  unfold gbSub at hok ⊢
  obtain ⟨hab, hlt⟩ := bool_and_true hok
  obtain ⟨haok, hbok⟩ := bool_and_true hab
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hvb, heb⟩ := hb hbok
  obtain ⟨hv, he⟩ := gridSub_simp u0 u1 u2 u3 hva hvb (nat_blt_true hlt)
  exact ⟨hv, by rw [he, hea, heb]⟩

private lemma gbScale_simp (u0 u1 u2 u3 : ℝ) (c : Nat) {d : Nat} {a : GridB} {va : ℝ}
    (ha : a.ok = true → ValidSimp d a.cap a.g ∧ evalSimp u0 u1 u2 u3 d a.g = va)
    (hok : (gbScale c a).ok = true) :
    ValidSimp d (gbScale c a).cap (gbScale c a).g ∧
    evalSimp u0 u1 u2 u3 d (gbScale c a).g = (c : ℝ) * va := by
  unfold gbScale at hok ⊢
  cases hc0 : Nat.beq c 0
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨haok, hlt⟩ := bool_and_true hok
    obtain ⟨hva, hea⟩ := ha haok
    obtain ⟨hv, he⟩ := gridScale_simp u0 u1 u2 u3 c hva (nat_blt_true hlt)
    exact ⟨hv, by rw [he, hea]⟩
  · have hcz : c = 0 := Nat.eq_of_beq_eq_true hc0
    subst hcz
    simp [evalSimp, ValidSimp, B_pos]

private lemma gbSimpMulLin_simp (u0 u1 u2 u3 : ℝ) (a0 a1 a2 a3 : Nat) {d : Nat}
    {a : GridB} {va : ℝ}
    (ha : a.ok = true → ValidSimp d a.cap a.g ∧ evalSimp u0 u1 u2 u3 d a.g = va)
    (hok : (gbSimpMulLin a0 a1 a2 a3 a).ok = true) :
    ValidSimp (d + 1) (gbSimpMulLin a0 a1 a2 a3 a).cap (gbSimpMulLin a0 a1 a2 a3 a).g ∧
    evalSimp u0 u1 u2 u3 (d + 1) (gbSimpMulLin a0 a1 a2 a3 a).g =
      ((a0 : ℝ) * u0 + (a1 : ℝ) * u1 + (a2 : ℝ) * u2 + (a3 : ℝ) * u3) * va := by
  unfold gbSimpMulLin at hok ⊢
  obtain ⟨haok, hlt⟩ := bool_and_true hok
  obtain ⟨hva, hea⟩ := ha haok
  obtain ⟨hv, he⟩ := sGridMul_simp u0 u1 u2 u3 a0 a1 a2 a3 hva (nat_blt_true hlt)
  exact ⟨hv, by rw [he, hea]⟩

private lemma gbSimpLift_simp {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1) :
    ∀ k {d : Nat} {a : GridB} {va : ℝ},
      (a.ok = true → ValidSimp d a.cap a.g ∧ evalSimp u0 u1 u2 u3 d a.g = va) →
      (gbSimpLift k a).ok = true →
      ValidSimp (d + k) (gbSimpLift k a).cap (gbSimpLift k a).g ∧
      evalSimp u0 u1 u2 u3 (d + k) (gbSimpLift k a).g = va
  | 0, _, _, _, ha, hok => by simpa [gbSimpLift] using ha hok
  | k + 1, d, a, va, ha, hok => by
    have h1 : (gbSimpMulLin 1 1 1 1 a).ok = true →
        ValidSimp (d + 1) (gbSimpMulLin 1 1 1 1 a).cap (gbSimpMulLin 1 1 1 1 a).g ∧
        evalSimp u0 u1 u2 u3 (d + 1) (gbSimpMulLin 1 1 1 1 a).g = va := by
      intro hm
      obtain ⟨hv, he⟩ := gbSimpMulLin_simp u0 u1 u2 u3 1 1 1 1 ha hm
      refine ⟨hv, ?_⟩
      rw [he]
      have h11 : ((1 : Nat) : ℝ) * u0 + ((1 : Nat) : ℝ) * u1 +
          ((1 : Nat) : ℝ) * u2 + ((1 : Nat) : ℝ) * u3 = 1 := by
        simp only [Nat.cast_one, one_mul]; linarith
      rw [h11, one_mul]
    have h2 := gbSimpLift_simp hsum k h1 hok
    have hd : d + 1 + k = d + (k + 1) := by omega
    simpa [gbSimpLift, hd] using h2

def tExpr (tk : Nat) (y0 y1 y2 : ℝ) : ℝ :=
  match tk with
  | 0 => 0
  | 1 => y0 + y1 - 1
  | 2 => y0 + y2 - 1
  | 3 => y1 + y2 - 1
  | 4 => y0
  | 5 => y1
  | _ => y2

lemma DTri_swap01 (s0 s1 s2 : Bool) (y0 y1 y2 t : ℝ) :
    DTri s1 s0 s2 y1 y0 y2 t = DTri s0 s1 s2 y0 y1 y2 t := by
  unfold DTri relTri payTri JVal
  cases s0 <;> cases s1 <;> cases s2 <;> simp <;> ring

lemma VTri_swap01 (s0 s1 s2 : Bool) (y0 y1 y2 t : ℝ) :
    VTri s1 s0 s2 y1 y0 y2 t = VTri s0 s1 s2 y0 y1 y2 t := by
  unfold VTri; ring

lemma DTri_swap12 (s0 s1 s2 : Bool) (y0 y1 y2 t : ℝ) :
    DTri s0 s2 s1 y0 y2 y1 t = DTri s0 s1 s2 y0 y1 y2 t := by
  unfold DTri relTri payTri JVal
  cases s0 <;> cases s1 <;> cases s2 <;> simp <;> ring

lemma VTri_swap12 (s0 s1 s2 : Bool) (y0 y1 y2 t : ℝ) :
    VTri s0 s2 s1 y0 y2 y1 t = VTri s0 s1 s2 y0 y1 y2 t := by
  unfold VTri; ring

lemma DTri_VTri_t_indep_false12 (s0 : Bool) (y0 y1 y2 t : ℝ) :
    DTri s0 false false y0 y1 y2 t = DTri s0 false false y0 y1 y2 0 ∧
    VTri s0 false false y0 y1 y2 t = VTri s0 false false y0 y1 y2 0 := by
  constructor
  · unfold DTri relTri payTri JVal gammaVal; cases s0 <;> simp
  · unfold VTri thetaBase; cases s0 <;> simp

lemma DTri_VTri_affine_t (s0 s1 s2 : Bool) (y0 y1 y2 tmin tmax t : ℝ)
    (hlo : tmin ≤ t) (hhi : t ≤ tmax)
    (hmin : VTri s0 s1 s2 y0 y1 y2 tmin ≤ DTri s0 s1 s2 y0 y1 y2 tmin)
    (hmax : VTri s0 s1 s2 y0 y1 y2 tmax ≤ DTri s0 s1 s2 y0 y1 y2 tmax) :
    VTri s0 s1 s2 y0 y1 y2 t ≤ DTri s0 s1 s2 y0 y1 y2 t := by
  let f : ℝ → ℝ := fun x => DTri s0 s1 s2 y0 y1 y2 x - VTri s0 s1 s2 y0 y1 y2 x
  have hlin : ∀ x : ℝ, f x = f 0 + (f 1 - f 0) * x := by
    intro x
    change DTri s0 s1 s2 y0 y1 y2 x - VTri s0 s1 s2 y0 y1 y2 x =
      (DTri s0 s1 s2 y0 y1 y2 0 - VTri s0 s1 s2 y0 y1 y2 0) +
      ((DTri s0 s1 s2 y0 y1 y2 1 - VTri s0 s1 s2 y0 y1 y2 1) -
       (DTri s0 s1 s2 y0 y1 y2 0 - VTri s0 s1 s2 y0 y1 y2 0)) * x
    unfold DTri VTri relTri payTri JVal
    cases s0 <;> cases s1 <;> cases s2 <;> simp <;> ring
  have hfmin : 0 ≤ f tmin := by change 0 ≤ DTri _ _ _ _ _ _ _ - VTri _ _ _ _ _ _ _; linarith
  have hfmax : 0 ≤ f tmax := by change 0 ≤ DTri _ _ _ _ _ _ _ - VTri _ _ _ _ _ _ _; linarith
  have hf : 0 ≤ f t := by
    rw [hlin tmin] at hfmin
    rw [hlin tmax] at hfmax
    rw [hlin t]
    by_cases hslope : 0 ≤ f 1 - f 0
    · nlinarith
    · nlinarith
  change 0 ≤ DTri s0 s1 s2 y0 y1 y2 t - VTri s0 s1 s2 y0 y1 y2 t at hf
  linarith

lemma bisect_01 {P : ℝ → ℝ → ℝ → Prop}
    {v00 v01 v02 v10 v11 v12 v20 v21 v22 v30 v31 v32 : ℝ}
    (ha : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * ((v00 + v10) / 2) + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * ((v01 + v11) / 2) + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * ((v02 + v12) / 2) + u2 * v22 + u3 * v32))
    (hb : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * ((v00 + v10) / 2) + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * ((v01 + v11) / 2) + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * ((v02 + v12) / 2) + u1 * v12 + u2 * v22 + u3 * v32)) :
    ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * v32) := by
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  rcases le_total u0 u1 with h | h
  · have := hb (2 * u0) (u1 - u0) u2 u3 (by linarith) (by linarith) hu2 hu3 (by linarith)
    convert this using 1 <;> ring
  · have := ha (u0 - u1) (2 * u1) u2 u3 (by linarith) (by linarith) hu2 hu3 (by linarith)
    convert this using 1 <;> ring

lemma bisect_02 {P : ℝ → ℝ → ℝ → Prop}
    {v00 v01 v02 v10 v11 v12 v20 v21 v22 v30 v31 v32 : ℝ}
    (ha : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * ((v00 + v20) / 2) + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * ((v01 + v21) / 2) + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * ((v02 + v22) / 2) + u3 * v32))
    (hb : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * ((v00 + v20) / 2) + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * ((v01 + v21) / 2) + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * ((v02 + v22) / 2) + u1 * v12 + u2 * v22 + u3 * v32)) :
    ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * v32) := by
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  rcases le_total u0 u2 with h | h
  · have := hb (2 * u0) u1 (u2 - u0) u3 (by linarith) hu1 (by linarith) hu3 (by linarith)
    convert this using 1 <;> ring
  · have := ha (u0 - u2) u1 (2 * u2) u3 (by linarith) hu1 (by linarith) hu3 (by linarith)
    convert this using 1 <;> ring

lemma bisect_03 {P : ℝ → ℝ → ℝ → Prop}
    {v00 v01 v02 v10 v11 v12 v20 v21 v22 v30 v31 v32 : ℝ}
    (ha : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * ((v00 + v30) / 2))
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * ((v01 + v31) / 2))
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * ((v02 + v32) / 2)))
    (hb : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * ((v00 + v30) / 2) + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * ((v01 + v31) / 2) + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * ((v02 + v32) / 2) + u1 * v12 + u2 * v22 + u3 * v32)) :
    ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * v32) := by
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  rcases le_total u0 u3 with h | h
  · have := hb (2 * u0) u1 u2 (u3 - u0) (by linarith) hu1 hu2 (by linarith) (by linarith)
    convert this using 1 <;> ring
  · have := ha (u0 - u3) u1 u2 (2 * u3) (by linarith) hu1 hu2 (by linarith) (by linarith)
    convert this using 1 <;> ring

lemma bisect_12 {P : ℝ → ℝ → ℝ → Prop}
    {v00 v01 v02 v10 v11 v12 v20 v21 v22 v30 v31 v32 : ℝ}
    (ha : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * ((v10 + v20) / 2) + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * ((v11 + v21) / 2) + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * ((v12 + v22) / 2) + u3 * v32))
    (hb : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * ((v10 + v20) / 2) + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * ((v11 + v21) / 2) + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * ((v12 + v22) / 2) + u2 * v22 + u3 * v32)) :
    ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * v32) := by
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  rcases le_total u1 u2 with h | h
  · have := hb u0 (2 * u1) (u2 - u1) u3 hu0 (by linarith) (by linarith) hu3 (by linarith)
    convert this using 1 <;> ring
  · have := ha u0 (u1 - u2) (2 * u2) u3 hu0 (by linarith) (by linarith) hu3 (by linarith)
    convert this using 1 <;> ring

lemma bisect_13 {P : ℝ → ℝ → ℝ → Prop}
    {v00 v01 v02 v10 v11 v12 v20 v21 v22 v30 v31 v32 : ℝ}
    (ha : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * ((v10 + v30) / 2))
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * ((v11 + v31) / 2))
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * ((v12 + v32) / 2)))
    (hb : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * ((v10 + v30) / 2) + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * ((v11 + v31) / 2) + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * ((v12 + v32) / 2) + u2 * v22 + u3 * v32)) :
    ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * v32) := by
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  rcases le_total u1 u3 with h | h
  · have := hb u0 (2 * u1) u2 (u3 - u1) hu0 (by linarith) hu2 (by linarith) (by linarith)
    convert this using 1 <;> ring
  · have := ha u0 (u1 - u3) u2 (2 * u3) hu0 (by linarith) hu2 (by linarith) (by linarith)
    convert this using 1 <;> ring

lemma bisect_23 {P : ℝ → ℝ → ℝ → Prop}
    {v00 v01 v02 v10 v11 v12 v20 v21 v22 v30 v31 v32 : ℝ}
    (ha : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * ((v20 + v30) / 2))
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * ((v21 + v31) / 2))
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * ((v22 + v32) / 2)))
    (hb : ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * ((v20 + v30) / 2) + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * ((v21 + v31) / 2) + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * ((v22 + v32) / 2) + u3 * v32)) :
    ∀ u0 u1 u2 u3 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
      P (u0 * v00 + u1 * v10 + u2 * v20 + u3 * v30)
        (u0 * v01 + u1 * v11 + u2 * v21 + u3 * v31)
        (u0 * v02 + u1 * v12 + u2 * v22 + u3 * v32) := by
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  rcases le_total u2 u3 with h | h
  · have := hb u0 u1 (2 * u2) (u3 - u2) hu0 hu1 (by linarith) (by linarith) (by linarith)
    convert this using 1 <;> ring
  · have := ha u0 u1 (u2 - u3) (2 * u3) hu0 hu1 (by linarith) (by linarith) (by linarith)
    convert this using 1 <;> ring

structure L4 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat

def L4.eval (u0 u1 u2 u3 : ℝ) (L : L4) : ℝ :=
  (L.v0 : ℝ) * u0 + (L.v1 : ℝ) * u1 + (L.v2 : ℝ) * u2 + (L.v3 : ℝ) * u3

def L4.subFrom (m : Nat) (L : L4) : L4 :=
  ⟨m - L.v0, m - L.v1, m - L.v2, m - L.v3⟩

def L4.lin26 (q : Nat) (L : L4) : L4 :=
  ⟨26 * L.v0 - 13 * q, 26 * L.v1 - 13 * q, 26 * L.v2 - 13 * q, 26 * L.v3 - 13 * q⟩

def L4.gam26 (q : Nat) (L : L4) : L4 :=
  ⟨25 * q - 26 * L.v0, 25 * q - 26 * L.v1, 25 * q - 26 * L.v2, 25 * q - 26 * L.v3⟩

def L4.neg32 (q : Nat) (L : L4) : L4 :=
  ⟨3 * q - 2 * L.v0, 3 * q - 2 * L.v1, 3 * q - 2 * L.v2, 3 * q - 2 * L.v3⟩

def L4.sumSub (q : Nat) (A B : L4) : L4 :=
  ⟨A.v0 + B.v0 - q, A.v1 + B.v1 - q, A.v2 + B.v2 - q, A.v3 + B.v3 - q⟩

def L4.leQ (q : Nat) (L : L4) : Bool :=
  Nat.ble L.v0 q && Nat.ble L.v1 q && Nat.ble L.v2 q && Nat.ble L.v3 q

def L4.inP1 (q : Nat) (L : L4) : Bool :=
  Nat.ble (13 * q) (26 * L.v0) && Nat.ble (26 * L.v0) (25 * q) &&
  Nat.ble (13 * q) (26 * L.v1) && Nat.ble (26 * L.v1) (25 * q) &&
  Nat.ble (13 * q) (26 * L.v2) && Nat.ble (26 * L.v2) (25 * q) &&
  Nat.ble (13 * q) (26 * L.v3) && Nat.ble (26 * L.v3) (25 * q)

def L4.sumGeQ (q : Nat) (A B : L4) : Bool :=
  Nat.ble q (A.v0 + B.v0) && Nat.ble q (A.v1 + B.v1) &&
  Nat.ble q (A.v2 + B.v2) && Nat.ble q (A.v3 + B.v3)

def gbSimpMulL4 (L : L4) (A : GridB) : GridB :=
  gbSimpMulLin L.v0 L.v1 L.v2 L.v3 A

def simpMulMu12 : Nat → Nat → L4 → GridB → GridB
  | 0, q, Y, A => gbScale (12 * q) (gbSimpLift 1 (gbSimpMulL4 Y A))
  | 1, q, Y, A =>
    let t1 := gbScale (12 * q) (gbSimpLift 1 (gbSimpMulL4 Y A))
    let t2 := gbSimpMulL4 (Y.subFrom q) (gbSimpMulL4 (Y.lin26 q) A)
    gbAdd t1 t2
  | 2, q, _, A => gbScale (12 * q * q) (gbSimpLift 2 A)
  | 3, q, Y, A => gbScale (18 * q) (gbSimpLift 1 (gbSimpMulL4 Y A))
  | _ + 4, q, Y, A => gbScale 12 (gbSimpMulL4 Y (gbSimpMulL4 (Y.subFrom (2 * q)) A))

def simpMulGam12 : Nat → Nat → L4 → GridB → GridB
  | 0, q, _, A => gbScale (12 * q) (gbSimpLift 1 A)
  | 1, q, Y, A => gbSimpMulL4 (Y.gam26 q) A
  | _ + 2, _, _, _ => gbZero

def simpJ144 (pa pc q : Nat) (Ya Yc T : L4) : GridB :=
  let muAC := simpMulMu12 pa q Ya (simpMulMu12 pc q Yc gbOne)
  if Nat.ble pa 1 && Nat.ble pc 1 then
    let gac := simpMulGam12 pc q Yc (simpMulGam12 pa q Ya gbOne)
    let cov := gbSub (gbScale q (gbSimpMulL4 T (gbSimpLift 1 gac)))
      (gbSimpMulL4 Ya (gbSimpMulL4 Yc gac))
    gbAdd muAC cov
  else muAC

def simpMuSum144 (pa pc q : Nat) (Ya Yc : L4) : GridB :=
  let ma := gbScale (12 * q * q) (gbSimpLift 2 (simpMulMu12 pa q Ya gbOne))
  let mc := gbScale (12 * q * q) (gbSimpLift 2 (simpMulMu12 pc q Yc gbOne))
  gbAdd ma mc

def simpPivotD (pa pc popp q : Nat) (Ya Yc Yopp T : L4) : GridB :=
  let j144 := simpJ144 pa pc q Ya Yc T
  let ms144 := simpMuSum144 pa pc q Ya Yc
  let relCore := gbSub ms144 j144
  let bn :=
    if Nat.ble popp 2 then
      gbScale 5546 (gbSimpMulL4 (Yopp.subFrom q) (gbSimpMulL4 (Yopp.subFrom q) relCore))
    else
      gbScale 2773 (gbSimpMulL4 Yopp (gbSimpMulL4 (Yopp.neg32 q) relCore))
  let pay144 := if Nat.ble popp 2 then gbSub ms144 (gbScale 2 j144) else j144
  let pay6 := gbSimpLift 1 (gbSimpMulL4 (Yopp.subFrom (2 * q)) pay144)
  let core6 := gbSub bn (gbScale (1227 * q) pay6)
  gbSimpMulL4 (Ya.subFrom (2 * q)) (gbSimpMulL4 (Yc.subFrom (2 * q)) core6)

def simpPivotV (pa pc q : Nat) (Ya Yc T : L4) : GridB :=
  if Nat.ble pa 2 && Nat.ble pc 2 then
    let cov2 := gbSub (gbScale q (gbSimpMulL4 T (gbSimpLift 1 gbOne)))
      (gbSimpMulL4 Ya (gbSimpMulL4 Yc gbOne))
    let va := gbSimpMulL4 Ya (gbSimpMulL4 (Ya.subFrom q) (gbSimpMulL4 (Ya.subFrom q) cov2))
    gbSimpMulL4 Yc (gbSimpMulL4 (Yc.subFrom q) (gbSimpMulL4 (Yc.subFrom q) va))
  else gbZero

def simpTL4 (tk q : Nat) (Y0 Y1 Y2 : L4) : L4 :=
  match tk with
  | 0 => ⟨0, 0, 0, 0⟩
  | 1 => L4.sumSub q Y0 Y1
  | 2 => L4.sumSub q Y0 Y2
  | 3 => L4.sumSub q Y1 Y2
  | 4 => Y0
  | 5 => Y1
  | _ => Y2

def simpBuildH (p0 p1 p2 tk q : Nat) (Y0 Y1 Y2 : L4) : GridB :=
  let T := simpTL4 tk q Y0 Y1 Y2
  let d0 := simpPivotD p1 p2 p0 q Y1 Y2 Y0 T
  let d1 := simpPivotD p2 p0 p1 q Y2 Y0 Y1 T
  let d2 := simpPivotD p0 p1 p2 q Y0 Y1 Y2 T
  let d11 := gbScale (25 * q ^ 3) (gbSimpLift 3 (gbAdd (gbAdd d0 d1) d2))
  let v0 := simpPivotV p1 p2 q Y1 Y2 T
  let v1 := simpPivotV p2 p0 q Y2 Y0 T
  let v2 := simpPivotV p0 p1 q Y0 Y1 T
  let v8 := gbAdd (gbAdd v0 v1) v2
  let v11 := gbScale (144 * 1227 * 2024)
    (gbSimpMulL4 (Y0.subFrom (2 * q))
      (gbSimpMulL4 (Y1.subFrom (2 * q)) (gbSimpMulL4 (Y2.subFrom (2 * q)) v8)))
  gbSub d11 v11

def simpSideOk (p0 p1 p2 tk q : Nat) (Y0 Y1 Y2 : L4) : Bool :=
  Nat.blt 0 q && Y0.leQ q && Y1.leQ q && Y2.leQ q &&
  (if Nat.beq p0 1 then Y0.inP1 q else true) &&
  (if Nat.beq p1 1 then Y1.inP1 q else true) &&
  (if Nat.beq p2 1 then Y2.inP1 q else true) &&
  (match tk with
   | 1 => L4.sumGeQ q Y0 Y1
   | 2 => L4.sumGeQ q Y0 Y2
   | 3 => L4.sumGeQ q Y1 Y2
   | _ => true)

def checkSimpH (p0 p1 p2 tk q : Nat) (Y0 Y1 Y2 : L4) : Bool :=
  if !simpSideOk p0 p1 p2 tk q Y0 Y1 Y2 then false
  else
    let res := simpBuildH p0 p1 p2 tk q Y0 Y1 Y2
    res.ok && checkGrid res.g

private lemma L4_leQ_spec {q : Nat} {L : L4} (h : L.leQ q = true) :
    L.v0 ≤ q ∧ L.v1 ≤ q ∧ L.v2 ≤ q ∧ L.v3 ≤ q := by
  unfold L4.leQ at h
  obtain ⟨h123, h3⟩ := bool_and_true h
  obtain ⟨h12, h2⟩ := bool_and_true h123
  obtain ⟨h0, h1⟩ := bool_and_true h12
  exact ⟨nat_ble_true h0, nat_ble_true h1, nat_ble_true h2, nat_ble_true h3⟩

private lemma L4_inP1_spec {q : Nat} {L : L4} (h : L.inP1 q = true) :
    (13 * q ≤ 26 * L.v0 ∧ 26 * L.v0 ≤ 25 * q) ∧
    (13 * q ≤ 26 * L.v1 ∧ 26 * L.v1 ≤ 25 * q) ∧
    (13 * q ≤ 26 * L.v2 ∧ 26 * L.v2 ≤ 25 * q) ∧
    (13 * q ≤ 26 * L.v3 ∧ 26 * L.v3 ≤ 25 * q) := by
  unfold L4.inP1 at h
  obtain ⟨h, h3b⟩ := bool_and_true h
  obtain ⟨h, h3a⟩ := bool_and_true h
  obtain ⟨h, h2b⟩ := bool_and_true h
  obtain ⟨h, h2a⟩ := bool_and_true h
  obtain ⟨h, h1b⟩ := bool_and_true h
  obtain ⟨h, h1a⟩ := bool_and_true h
  obtain ⟨h0a, h0b⟩ := bool_and_true h
  exact ⟨⟨nat_ble_true h0a, nat_ble_true h0b⟩, ⟨nat_ble_true h1a, nat_ble_true h1b⟩,
         ⟨nat_ble_true h2a, nat_ble_true h2b⟩, ⟨nat_ble_true h3a, nat_ble_true h3b⟩⟩

private lemma L4_sumGeQ_spec {q : Nat} {A B : L4} (h : L4.sumGeQ q A B = true) :
    q ≤ A.v0 + B.v0 ∧ q ≤ A.v1 + B.v1 ∧ q ≤ A.v2 + B.v2 ∧ q ≤ A.v3 + B.v3 := by
  unfold L4.sumGeQ at h
  obtain ⟨h123, h3⟩ := bool_and_true h
  obtain ⟨h12, h2⟩ := bool_and_true h123
  obtain ⟨h0, h1⟩ := bool_and_true h12
  exact ⟨nat_ble_true h0, nat_ble_true h1, nat_ble_true h2, nat_ble_true h3⟩

private lemma L4_eval_subFrom {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    {m : Nat} {L : L4} (h0 : L.v0 ≤ m) (h1 : L.v1 ≤ m) (h2 : L.v2 ≤ m) (h3 : L.v3 ≤ m) :
    (L.subFrom m).eval u0 u1 u2 u3 = (m : ℝ) - L.eval u0 u1 u2 u3 := by
  simp only [L4.eval, L4.subFrom, cast_sub_nat h0, cast_sub_nat h1, cast_sub_nat h2,
    cast_sub_nat h3]
  nlinarith

private lemma L4_eval_lin26 {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    {q : Nat} {L : L4}
    (h0 : 13 * q ≤ 26 * L.v0) (h1 : 13 * q ≤ 26 * L.v1)
    (h2 : 13 * q ≤ 26 * L.v2) (h3 : 13 * q ≤ 26 * L.v3) :
    (L.lin26 q).eval u0 u1 u2 u3 = 26 * L.eval u0 u1 u2 u3 - 13 * (q : ℝ) := by
  simp only [L4.eval, L4.lin26, cast_sub_nat h0, cast_sub_nat h1, cast_sub_nat h2,
    cast_sub_nat h3, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

private lemma L4_eval_gam26 {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    {q : Nat} {L : L4}
    (h0 : 26 * L.v0 ≤ 25 * q) (h1 : 26 * L.v1 ≤ 25 * q)
    (h2 : 26 * L.v2 ≤ 25 * q) (h3 : 26 * L.v3 ≤ 25 * q) :
    (L.gam26 q).eval u0 u1 u2 u3 = 25 * (q : ℝ) - 26 * L.eval u0 u1 u2 u3 := by
  simp only [L4.eval, L4.gam26, cast_sub_nat h0, cast_sub_nat h1, cast_sub_nat h2,
    cast_sub_nat h3, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

private lemma L4_eval_neg32 {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    {q : Nat} {L : L4} (hle : L.leQ q = true) :
    (L.neg32 q).eval u0 u1 u2 u3 = 3 * (q : ℝ) - 2 * L.eval u0 u1 u2 u3 := by
  obtain ⟨h0, h1, h2, h3⟩ := L4_leQ_spec hle
  simp only [L4.eval, L4.neg32,
    cast_sub_nat (by omega : 2 * L.v0 ≤ 3 * q), cast_sub_nat (by omega : 2 * L.v1 ≤ 3 * q),
    cast_sub_nat (by omega : 2 * L.v2 ≤ 3 * q), cast_sub_nat (by omega : 2 * L.v3 ≤ 3 * q),
    Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

private lemma L4_eval_sumSub {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    {q : Nat} {A B : L4} (hge : L4.sumGeQ q A B = true) :
    (L4.sumSub q A B).eval u0 u1 u2 u3 = A.eval u0 u1 u2 u3 + B.eval u0 u1 u2 u3 - (q : ℝ) := by
  obtain ⟨h0, h1, h2, h3⟩ := L4_sumGeQ_spec hge
  simp only [L4.eval, L4.sumSub, cast_sub_nat h0, cast_sub_nat h1, cast_sub_nat h2,
    cast_sub_nat h3, Nat.cast_add]
  nlinarith

private lemma gbSimpMulL4_spec {u0 u1 u2 u3 : ℝ} (L : L4) {d : Nat} {A : GridB} {va : ℝ}
    (hA : A.ok = true → ValidSimp d A.cap A.g ∧ evalSimp u0 u1 u2 u3 d A.g = va)
    (hok : (gbSimpMulL4 L A).ok = true) :
    ValidSimp (d + 1) (gbSimpMulL4 L A).cap (gbSimpMulL4 L A).g ∧
    evalSimp u0 u1 u2 u3 (d + 1) (gbSimpMulL4 L A).g = L.eval u0 u1 u2 u3 * va :=
  gbSimpMulLin_simp u0 u1 u2 u3 L.v0 L.v1 L.v2 L.v3 hA hok

private lemma simpMulMu12_spec {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    (p q : Nat) {Y : L4} {y : ℝ} (hY : Y.eval u0 u1 u2 u3 = (q : ℝ) * y)
    (hle : Y.leQ q = true) (hp1 : p = 1 → Y.inP1 q = true) (hp : InPiece p y)
    {d : Nat} {A : GridB} {va : ℝ}
    (hA : A.ok = true → ValidSimp d A.cap A.g ∧ evalSimp u0 u1 u2 u3 d A.g = va)
    (hok : (simpMulMu12 p q Y A).ok = true) :
    ValidSimp (d + 2) (simpMulMu12 p q Y A).cap (simpMulMu12 p q Y A).g ∧
    evalSimp u0 u1 u2 u3 (d + 2) (simpMulMu12 p q Y A).g =
      12 * (q : ℝ) ^ 2 * muVal (pieceSign p) y * va := by
  obtain ⟨h0, h1, h2, h3⟩ := L4_leQ_spec hle
  have hOM : (Y.subFrom q).eval u0 u1 u2 u3 = (q : ℝ) * (1 - y) := by
    rw [L4_eval_subFrom hsum h0 h1 h2 h3, hY]; ring
  have hTM : (Y.subFrom (2 * q)).eval u0 u1 u2 u3 = (q : ℝ) * (2 - y) := by
    rw [L4_eval_subFrom hsum (by omega) (by omega) (by omega) (by omega), hY]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  match p with
  | 0 =>
    simp only [simpMulMu12] at hok ⊢
    have hr := gbScale_simp u0 u1 u2 u3 (12 * q)
      (gbSimpLift_simp hsum 1 (gbSimpMulL4_spec Y hA)) hok
    have hd : d + 1 + 1 = d + 2 := by omega
    rw [hd] at hr
    refine ⟨hr.1, ?_⟩
    rw [hr.2, hY, pieceSign, muVal_P0 hp.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 1 =>
    simp only [simpMulMu12] at hok ⊢
    obtain ⟨⟨ha0, _⟩, ⟨ha1, _⟩, ⟨ha2, _⟩, ⟨ha3, _⟩⟩ := L4_inP1_spec (hp1 rfl)
    have hR : (Y.lin26 q).eval u0 u1 u2 u3 = (q : ℝ) * (26 * y - 13) := by
      rw [L4_eval_lin26 hsum ha0 ha1 ha2 ha3, hY]; ring
    let t1 := gbScale (12 * q) (gbSimpLift 1 (gbSimpMulL4 Y A))
    let t2 := gbSimpMulL4 (Y.subFrom q) (gbSimpMulL4 (Y.lin26 q) A)
    have ht1 : t1.ok = true → ValidSimp (d + 2) t1.cap t1.g ∧
        evalSimp u0 u1 u2 u3 (d + 2) t1.g = 12 * (q : ℝ) ^ 2 * y * va := by
      intro h
      have r0 := gbScale_simp u0 u1 u2 u3 (12 * q)
        (gbSimpLift_simp hsum 1 (gbSimpMulL4_spec Y hA)) h
      have hd : d + 1 + 1 = d + 2 := by omega
      rw [hd] at r0
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hY]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have ht2 : t2.ok = true → ValidSimp (d + 2) t2.cap t2.g ∧
        evalSimp u0 u1 u2 u3 (d + 2) t2.g = (q : ℝ) ^ 2 * (1 - y) * (26 * y - 13) * va := by
      intro h
      have r0 := gbSimpMulL4_spec (Y.subFrom q) (gbSimpMulL4_spec (Y.lin26 q) hA) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hOM, hR]; ring
    have hr := gbAdd_simp u0 u1 u2 u3 ht1 ht2 hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, pieceSign, muVal_P1 hp.1 hp.2]; ring
  | 2 =>
    simp only [simpMulMu12] at hok ⊢
    have hr := gbScale_simp u0 u1 u2 u3 (12 * q * q) (gbSimpLift_simp hsum 2 hA) hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, pieceSign, muVal_P2 hp.1]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 3 =>
    simp only [simpMulMu12] at hok ⊢
    have hr := gbScale_simp u0 u1 u2 u3 (18 * q)
      (gbSimpLift_simp hsum 1 (gbSimpMulL4_spec Y hA)) hok
    have hd : d + 1 + 1 = d + 2 := by omega
    rw [hd] at hr
    refine ⟨hr.1, ?_⟩
    rw [hr.2, hY, pieceSign, muVal_N0 hp.1 hp.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | _ + 4 =>
    simp only [simpMulMu12] at hok ⊢
    have hr := gbScale_simp u0 u1 u2 u3 12
      (gbSimpMulL4_spec Y (gbSimpMulL4_spec (Y.subFrom (2 * q)) hA)) hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, hY, hTM, pieceSign, muVal_N1 hp.1]; simp only [Nat.cast_ofNat]; ring

private lemma simpMulGam12_spec {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    (p q : Nat) {Y : L4} {y : ℝ} (hY : Y.eval u0 u1 u2 u3 = (q : ℝ) * y)
    (hp1 : p = 1 → Y.inP1 q = true) (hp : InPiece p y)
    {d : Nat} {A : GridB} {va : ℝ}
    (hA : A.ok = true → ValidSimp d A.cap A.g ∧ evalSimp u0 u1 u2 u3 d A.g = va)
    (hok : (simpMulGam12 p q Y A).ok = true) :
    ValidSimp (d + 1) (simpMulGam12 p q Y A).cap (simpMulGam12 p q Y A).g ∧
    evalSimp u0 u1 u2 u3 (d + 1) (simpMulGam12 p q Y A).g =
      12 * (q : ℝ) * gammaVal (pieceSign p) y * va := by
  match p with
  | 0 =>
    simp only [simpMulGam12] at hok ⊢
    have hr := gbScale_simp u0 u1 u2 u3 (12 * q) (gbSimpLift_simp hsum 1 hA) hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, pieceSign, gammaVal_P0 hp.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 1 =>
    simp only [simpMulGam12] at hok ⊢
    obtain ⟨⟨_, hb0⟩, ⟨_, hb1⟩, ⟨_, hb2⟩, ⟨_, hb3⟩⟩ := L4_inP1_spec (hp1 rfl)
    have hG : (Y.gam26 q).eval u0 u1 u2 u3 = (q : ℝ) * (25 - 26 * y) := by
      rw [L4_eval_gam26 hsum hb0 hb1 hb2 hb3, hY]; ring
    have hr := gbSimpMulL4_spec (Y.gam26 q) hA hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, hG, pieceSign, gammaVal_P1 hp.1 hp.2]; ring
  | 2 =>
    simp only [simpMulGam12] at hok ⊢
    have hr := gbZero_simp u0 u1 u2 u3 (d + 1)
    refine ⟨hr.1, ?_⟩
    rw [hr.2, pieceSign, gammaVal_P2 hp.1]; ring
  | _ + 3 =>
    simp only [simpMulGam12] at hok ⊢
    have hr := gbZero_simp u0 u1 u2 u3 (d + 1)
    refine ⟨hr.1, ?_⟩
    rw [hr.2, pieceSign]; simp [gammaVal]

private lemma gamma_zero_of_gt1 {p : Nat} {y : ℝ} (hgt : ¬ p ≤ 1) (hp : InPiece p y) :
    gammaVal (pieceSign p) y = 0 := by
  have : 2 ≤ p := by omega
  match p, this with
  | 2, _ => exact gammaVal_P2 hp.1
  | _ + 3, _ => simp [pieceSign, gammaVal]

private lemma simpJ144_spec {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    (pa pc q : Nat) {Ya Yc T : L4} {ya yc t : ℝ}
    (hYa : Ya.eval u0 u1 u2 u3 = (q : ℝ) * ya) (hYc : Yc.eval u0 u1 u2 u3 = (q : ℝ) * yc)
    (hT : T.eval u0 u1 u2 u3 = (q : ℝ) * t)
    (hlea : Ya.leQ q = true) (hlec : Yc.leQ q = true)
    (hpa1 : pa = 1 → Ya.inP1 q = true) (hpc1 : pc = 1 → Yc.inP1 q = true)
    (hpa : InPiece pa ya) (hpc : InPiece pc yc)
    (hok : (simpJ144 pa pc q Ya Yc T).ok = true) :
    ValidSimp 4 (simpJ144 pa pc q Ya Yc T).cap (simpJ144 pa pc q Ya Yc T).g ∧
    evalSimp u0 u1 u2 u3 4 (simpJ144 pa pc q Ya Yc T).g =
      144 * (q : ℝ) ^ 4 * JVal (pieceSign pa) (pieceSign pc) ya yc t := by
  unfold simpJ144 at hok ⊢
  dsimp only at hok ⊢
  let muAC := simpMulMu12 pa q Ya (simpMulMu12 pc q Yc gbOne)
  have hmuAC : muAC.ok = true → ValidSimp 4 muAC.cap muAC.g ∧
      evalSimp u0 u1 u2 u3 4 muAC.g =
        144 * (q : ℝ) ^ 4 * (muVal (pieceSign pa) ya * muVal (pieceSign pc) yc) := by
    intro h
    have r0 := simpMulMu12_spec hsum pa q hYa hlea hpa1 hpa
      (simpMulMu12_spec hsum pc q hYc hlec hpc1 hpc (fun _ => gbOne_simp u0 u1 u2 u3)) h
    refine ⟨r0.1, ?_⟩
    rw [r0.2]; ring
  cases hcond : (Nat.ble pa 1 && Nat.ble pc 1)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨hv, he⟩ := hmuAC hok
    refine ⟨hv, ?_⟩
    rw [he]
    unfold JVal
    have hgz : gammaVal (pieceSign pa) ya * gammaVal (pieceSign pc) yc = 0 := by
      cases h1 : Nat.ble pa 1
      · have hgt : ¬ pa ≤ 1 := by
          intro hle; have := Nat.ble_eq_true_of_le hle; rw [h1] at this; exact Bool.noConfusion this
        rw [gamma_zero_of_gt1 hgt hpa, zero_mul]
      · rw [h1, Bool.true_and] at hcond
        have hgt : ¬ pc ≤ 1 := by
          intro hle; have := Nat.ble_eq_true_of_le hle
          rw [hcond] at this; exact Bool.noConfusion this
        rw [gamma_zero_of_gt1 hgt hpc, mul_zero]
    rw [hgz]; ring
  · simp only [hcond, ↓reduceIte] at hok ⊢
    let gac := simpMulGam12 pc q Yc (simpMulGam12 pa q Ya gbOne)
    have hgac : gac.ok = true → ValidSimp 2 gac.cap gac.g ∧
        evalSimp u0 u1 u2 u3 2 gac.g =
          144 * (q : ℝ) ^ 2 * (gammaVal (pieceSign pa) ya * gammaVal (pieceSign pc) yc) := by
      intro h
      have r0 := simpMulGam12_spec hsum pc q hYc hpc1 hpc
        (simpMulGam12_spec hsum pa q hYa hpa1 hpa (fun _ => gbOne_simp u0 u1 u2 u3)) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2]; ring
    let cov := gbSub (gbScale q (gbSimpMulL4 T (gbSimpLift 1 gac)))
      (gbSimpMulL4 Ya (gbSimpMulL4 Yc gac))
    have hcov : cov.ok = true → ValidSimp 4 cov.cap cov.g ∧
        evalSimp u0 u1 u2 u3 4 cov.g =
          144 * (q : ℝ) ^ 4 * (gammaVal (pieceSign pa) ya * gammaVal (pieceSign pc) yc *
            (t - ya * yc)) := by
      intro h
      have r0 := gbSub_simp u0 u1 u2 u3
        (gbScale_simp u0 u1 u2 u3 q (gbSimpMulL4_spec T (gbSimpLift_simp hsum 1 hgac)))
        (gbSimpMulL4_spec Ya (gbSimpMulL4_spec Yc hgac)) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hT, hYa, hYc]; ring
    obtain ⟨hv, he⟩ := gbAdd_simp u0 u1 u2 u3 hmuAC hcov hok
    refine ⟨hv, ?_⟩
    rw [he]; unfold JVal; ring

private lemma simpMuSum144_spec {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    (pa pc q : Nat) {Ya Yc : L4} {ya yc : ℝ}
    (hYa : Ya.eval u0 u1 u2 u3 = (q : ℝ) * ya) (hYc : Yc.eval u0 u1 u2 u3 = (q : ℝ) * yc)
    (hlea : Ya.leQ q = true) (hlec : Yc.leQ q = true)
    (hpa1 : pa = 1 → Ya.inP1 q = true) (hpc1 : pc = 1 → Yc.inP1 q = true)
    (hpa : InPiece pa ya) (hpc : InPiece pc yc)
    (hok : (simpMuSum144 pa pc q Ya Yc).ok = true) :
    ValidSimp 4 (simpMuSum144 pa pc q Ya Yc).cap (simpMuSum144 pa pc q Ya Yc).g ∧
    evalSimp u0 u1 u2 u3 4 (simpMuSum144 pa pc q Ya Yc).g =
      144 * (q : ℝ) ^ 4 * (muVal (pieceSign pa) ya + muVal (pieceSign pc) yc) := by
  unfold simpMuSum144 at hok ⊢
  dsimp only at hok ⊢
  let ma := gbScale (12 * q * q) (gbSimpLift 2 (simpMulMu12 pa q Ya gbOne))
  let mc := gbScale (12 * q * q) (gbSimpLift 2 (simpMulMu12 pc q Yc gbOne))
  have hma : ma.ok = true → ValidSimp 4 ma.cap ma.g ∧
      evalSimp u0 u1 u2 u3 4 ma.g = 144 * (q : ℝ) ^ 4 * muVal (pieceSign pa) ya := by
    intro h
    have r0 := gbScale_simp u0 u1 u2 u3 (12 * q * q)
      (gbSimpLift_simp hsum 2 (simpMulMu12_spec hsum pa q hYa hlea hpa1 hpa
        (fun _ => gbOne_simp u0 u1 u2 u3))) h
    refine ⟨r0.1, ?_⟩
    rw [r0.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hmc : mc.ok = true → ValidSimp 4 mc.cap mc.g ∧
      evalSimp u0 u1 u2 u3 4 mc.g = 144 * (q : ℝ) ^ 4 * muVal (pieceSign pc) yc := by
    intro h
    have r0 := gbScale_simp u0 u1 u2 u3 (12 * q * q)
      (gbSimpLift_simp hsum 2 (simpMulMu12_spec hsum pc q hYc hlec hpc1 hpc
        (fun _ => gbOne_simp u0 u1 u2 u3))) h
    refine ⟨r0.1, ?_⟩
    rw [r0.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  obtain ⟨hv, he⟩ := gbAdd_simp u0 u1 u2 u3 hma hmc hok
  exact ⟨hv, by rw [he]; ring⟩

private lemma pieceSign_eq_ble2 (p : Nat) : pieceSign p = Nat.ble p 2 := by
  match p with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

private lemma simpPivotD_spec {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    (pa pc popp q : Nat) {Ya Yc Yopp T : L4} {ya yc yopp t : ℝ}
    (hYa : Ya.eval u0 u1 u2 u3 = (q : ℝ) * ya)
    (hYc : Yc.eval u0 u1 u2 u3 = (q : ℝ) * yc)
    (hYopp : Yopp.eval u0 u1 u2 u3 = (q : ℝ) * yopp)
    (hT : T.eval u0 u1 u2 u3 = (q : ℝ) * t)
    (hlea : Ya.leQ q = true) (hlec : Yc.leQ q = true) (hleopp : Yopp.leQ q = true)
    (hpa1 : pa = 1 → Ya.inP1 q = true) (hpc1 : pc = 1 → Yc.inP1 q = true)
    (hpa : InPiece pa ya) (hpc : InPiece pc yc)
    (hyopp1 : yopp ≤ 1)
    (hok : (simpPivotD pa pc popp q Ya Yc Yopp T).ok = true) :
    ValidSimp 8 (simpPivotD pa pc popp q Ya Yc Yopp T).cap
      (simpPivotD pa pc popp q Ya Yc Yopp T).g ∧
    evalSimp u0 u1 u2 u3 8 (simpPivotD pa pc popp q Ya Yc Yopp T).g =
      144 * 1227 * (q : ℝ) ^ 8 * ((2 - ya) * (2 - yc) * (2 - yopp)) *
        (relTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc yopp t -
         payTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc t) := by
  have h2opp : (2 : ℝ) - yopp ≠ 0 := by linarith
  obtain ⟨ha0, ha1, ha2, ha3⟩ := L4_leQ_spec hlea
  obtain ⟨hc0, hc1, hc2, hc3⟩ := L4_leQ_spec hlec
  obtain ⟨ho0, ho1, ho2, ho3⟩ := L4_leQ_spec hleopp
  have hOMo : (Yopp.subFrom q).eval u0 u1 u2 u3 = (q : ℝ) * (1 - yopp) := by
    rw [L4_eval_subFrom hsum ho0 ho1 ho2 ho3, hYopp]; ring
  have hTMa : (Ya.subFrom (2 * q)).eval u0 u1 u2 u3 = (q : ℝ) * (2 - ya) := by
    rw [L4_eval_subFrom hsum (by omega) (by omega) (by omega) (by omega), hYa]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hTMc : (Yc.subFrom (2 * q)).eval u0 u1 u2 u3 = (q : ℝ) * (2 - yc) := by
    rw [L4_eval_subFrom hsum (by omega) (by omega) (by omega) (by omega), hYc]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hTMo : (Yopp.subFrom (2 * q)).eval u0 u1 u2 u3 = (q : ℝ) * (2 - yopp) := by
    rw [L4_eval_subFrom hsum (by omega) (by omega) (by omega) (by omega), hYopp]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have h32o : (Yopp.neg32 q).eval u0 u1 u2 u3 = (q : ℝ) * (3 - 2 * yopp) := by
    rw [L4_eval_neg32 hsum hleopp, hYopp]; ring
  unfold simpPivotD at hok ⊢
  dsimp only at hok ⊢
  let j144 := simpJ144 pa pc q Ya Yc T
  let ms144 := simpMuSum144 pa pc q Ya Yc
  let relCore := gbSub ms144 j144
  have hj := simpJ144_spec hsum pa pc q hYa hYc hT hlea hlec hpa1 hpc1 hpa hpc
  have hms := simpMuSum144_spec hsum pa pc q hYa hYc hlea hlec hpa1 hpc1 hpa hpc
  have hrc : relCore.ok = true → ValidSimp 4 relCore.cap relCore.g ∧
      evalSimp u0 u1 u2 u3 4 relCore.g = 144 * (q : ℝ) ^ 4 *
        (muVal (pieceSign pa) ya + muVal (pieceSign pc) yc -
          JVal (pieceSign pa) (pieceSign pc) ya yc t) := by
    intro h
    obtain ⟨hv, he⟩ := gbSub_simp u0 u1 u2 u3 hms hj h
    exact ⟨hv, by rw [he]; ring⟩
  let bn := if Nat.ble popp 2 then
      gbScale 5546 (gbSimpMulL4 (Yopp.subFrom q) (gbSimpMulL4 (Yopp.subFrom q) relCore))
    else gbScale 2773 (gbSimpMulL4 Yopp (gbSimpMulL4 (Yopp.neg32 q) relCore))
  have hbn : bn.ok = true → ValidSimp 6 bn.cap bn.g ∧
      evalSimp u0 u1 u2 u3 6 bn.g = 144 * 1227 * (q : ℝ) ^ 6 * (2 - yopp) *
        relTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc yopp t := by
    intro h
    dsimp only [bn] at h ⊢
    rw [pieceSign_eq_ble2 popp]
    cases hb : Nat.ble popp 2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have r0 := gbScale_simp u0 u1 u2 u3 2773
        (gbSimpMulL4_spec Yopp (gbSimpMulL4_spec (Yopp.neg32 q) hrc)) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hYopp, h32o]
      simp only [relTri, budVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
      field_simp [h2opp]
    · simp only [hb, ↓reduceIte] at h ⊢
      have r0 := gbScale_simp u0 u1 u2 u3 5546
        (gbSimpMulL4_spec (Yopp.subFrom q) (gbSimpMulL4_spec (Yopp.subFrom q) hrc)) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hOMo]
      simp only [relTri, budVal, ↓reduceIte, Nat.cast_ofNat]
      field_simp [h2opp]; ring
  let pay144 := if Nat.ble popp 2 then gbSub ms144 (gbScale 2 j144) else j144
  have hpay144 : pay144.ok = true → ValidSimp 4 pay144.cap pay144.g ∧
      evalSimp u0 u1 u2 u3 4 pay144.g = 144 * (q : ℝ) ^ 4 *
        payTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc t := by
    intro h
    dsimp only [pay144] at h ⊢
    rw [pieceSign_eq_ble2 popp]
    cases hb : Nat.ble popp 2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hv, he⟩ := hj h
      refine ⟨hv, ?_⟩
      rw [he]; simp [payTri]
    · simp only [hb, ↓reduceIte] at h ⊢
      obtain ⟨hv, he⟩ := gbSub_simp u0 u1 u2 u3 hms (gbScale_simp u0 u1 u2 u3 2 hj) h
      refine ⟨hv, ?_⟩
      rw [he]; simp only [payTri, ↓reduceIte, Nat.cast_ofNat]; ring
  let pay6 := gbSimpLift 1 (gbSimpMulL4 (Yopp.subFrom (2 * q)) pay144)
  have hpay6 : pay6.ok = true → ValidSimp 6 pay6.cap pay6.g ∧
      evalSimp u0 u1 u2 u3 6 pay6.g = 144 * (q : ℝ) ^ 5 * (2 - yopp) *
        payTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc t := by
    intro h
    have r0 := gbSimpLift_simp hsum 1 (gbSimpMulL4_spec (Yopp.subFrom (2 * q)) hpay144) h
    refine ⟨r0.1, ?_⟩
    rw [r0.2, hTMo]; ring
  let core6 := gbSub bn (gbScale (1227 * q) pay6)
  have hcore6 : core6.ok = true → ValidSimp 6 core6.cap core6.g ∧
      evalSimp u0 u1 u2 u3 6 core6.g = 144 * 1227 * (q : ℝ) ^ 6 * (2 - yopp) *
        (relTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc yopp t -
         payTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc t) := by
    intro h
    obtain ⟨hv, he⟩ := gbSub_simp u0 u1 u2 u3 hbn (gbScale_simp u0 u1 u2 u3 (1227 * q) hpay6) h
    refine ⟨hv, ?_⟩
    rw [he]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have r0 := gbSimpMulL4_spec (Ya.subFrom (2 * q))
    (gbSimpMulL4_spec (Yc.subFrom (2 * q)) hcore6) hok
  refine ⟨r0.1, ?_⟩
  rw [r0.2, hTMa, hTMc]; ring

private lemma simpPivotV_spec {u0 u1 u2 u3 : ℝ} (hsum : u0 + u1 + u2 + u3 = 1)
    (pa pc q : Nat) {Ya Yc T : L4} {ya yc t : ℝ}
    (hYa : Ya.eval u0 u1 u2 u3 = (q : ℝ) * ya)
    (hYc : Yc.eval u0 u1 u2 u3 = (q : ℝ) * yc)
    (hT : T.eval u0 u1 u2 u3 = (q : ℝ) * t)
    (hlea : Ya.leQ q = true) (hlec : Yc.leQ q = true)
    (hok : (simpPivotV pa pc q Ya Yc T).ok = true) :
    ValidSimp 8 (simpPivotV pa pc q Ya Yc T).cap (simpPivotV pa pc q Ya Yc T).g ∧
    evalSimp u0 u1 u2 u3 8 (simpPivotV pa pc q Ya Yc T).g =
      (q : ℝ) ^ 8 * (thetaBase (pieceSign pa) ya * thetaBase (pieceSign pc) yc *
        (t - ya * yc)) := by
  obtain ⟨ha0, ha1, ha2, ha3⟩ := L4_leQ_spec hlea
  obtain ⟨hc0, hc1, hc2, hc3⟩ := L4_leQ_spec hlec
  have hOMa : (Ya.subFrom q).eval u0 u1 u2 u3 = (q : ℝ) * (1 - ya) := by
    rw [L4_eval_subFrom hsum ha0 ha1 ha2 ha3, hYa]; ring
  have hOMc : (Yc.subFrom q).eval u0 u1 u2 u3 = (q : ℝ) * (1 - yc) := by
    rw [L4_eval_subFrom hsum hc0 hc1 hc2 hc3, hYc]; ring
  unfold simpPivotV at hok ⊢
  cases hpp : (Nat.ble pa 2 && Nat.ble pc 2)
  · simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have htz : thetaBase (pieceSign pa) ya * thetaBase (pieceSign pc) yc = 0 := by
      rw [pieceSign_eq_ble2 pa, pieceSign_eq_ble2 pc]
      cases h1 : Nat.ble pa 2 <;> cases h2 : Nat.ble pc 2 <;> simp [h1, h2] at hpp <;>
        simp [thetaBase]
    have r0 := gbZero_simp u0 u1 u2 u3 8
    exact ⟨r0.1, by rw [r0.2, htz]; ring⟩
  · simp only [hpp, ↓reduceIte] at hok ⊢
    obtain ⟨hpa2, hpc2⟩ := bool_and_true hpp
    let cov2 := gbSub (gbScale q (gbSimpMulL4 T (gbSimpLift 1 gbOne)))
      (gbSimpMulL4 Ya (gbSimpMulL4 Yc gbOne))
    have hcov2 : cov2.ok = true → ValidSimp 2 cov2.cap cov2.g ∧
        evalSimp u0 u1 u2 u3 2 cov2.g = (q : ℝ) ^ 2 * (t - ya * yc) := by
      intro h
      have r0 := gbSub_simp u0 u1 u2 u3
        (gbScale_simp u0 u1 u2 u3 q
          (gbSimpMulL4_spec T (gbSimpLift_simp hsum 1 (fun _ => gbOne_simp u0 u1 u2 u3))))
        (gbSimpMulL4_spec Ya (gbSimpMulL4_spec Yc (fun _ => gbOne_simp u0 u1 u2 u3))) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hT, hYa, hYc]; ring
    let va := gbSimpMulL4 Ya (gbSimpMulL4 (Ya.subFrom q) (gbSimpMulL4 (Ya.subFrom q) cov2))
    have hva : va.ok = true → ValidSimp 5 va.cap va.g ∧
        evalSimp u0 u1 u2 u3 5 va.g = (q : ℝ) ^ 5 * (ya * (1 - ya) ^ 2) * (t - ya * yc) := by
      intro h
      have r0 := gbSimpMulL4_spec Ya
        (gbSimpMulL4_spec (Ya.subFrom q) (gbSimpMulL4_spec (Ya.subFrom q) hcov2)) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hYa, hOMa]; ring
    have r0 := gbSimpMulL4_spec Yc
      (gbSimpMulL4_spec (Yc.subFrom q) (gbSimpMulL4_spec (Yc.subFrom q) hva)) hok
    refine ⟨r0.1, ?_⟩
    rw [r0.2, hYc, hOMc, pieceSign_eq_ble2 pa, pieceSign_eq_ble2 pc, hpa2, hpc2]
    simp only [thetaBase, ↓reduceIte]; ring

theorem checkSimpH_sound (p0 p1 p2 tk q : Nat) (Y0 Y1 Y2 : L4)
    (hcert : checkSimpH p0 p1 p2 tk q Y0 Y1 Y2 = true)
    (u0 u1 u2 u3 : ℝ) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (hsum : u0 + u1 + u2 + u3 = 1)
    {y0 y1 y2 : ℝ}
    (hy0 : Y0.eval u0 u1 u2 u3 = (q : ℝ) * y0)
    (hy1 : Y1.eval u0 u1 u2 u3 = (q : ℝ) * y1)
    (hy2 : Y2.eval u0 u1 u2 u3 = (q : ℝ) * y2)
    (hp0 : InPiece p0 y0) (hp1 : InPiece p1 y1) (hp2 : InPiece p2 y2) :
    VTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) ≤
    DTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) := by
  unfold checkSimpH at hcert
  split at hcert
  · simp at hcert
  · rename_i hside0
    have hside : simpSideOk p0 p1 p2 tk q Y0 Y1 Y2 = true := by simpa using hside0
    unfold simpSideOk at hside
    obtain ⟨hside, htk_ok⟩ := bool_and_true hside
    obtain ⟨hside, hp2_ok⟩ := bool_and_true hside
    obtain ⟨hside, hp1_ok⟩ := bool_and_true hside
    obtain ⟨hside, hp0_ok⟩ := bool_and_true hside
    obtain ⟨hside, hle2⟩ := bool_and_true hside
    obtain ⟨hside, hle1⟩ := bool_and_true hside
    obtain ⟨hq_ok, hle0⟩ := bool_and_true hside
    have hq : 0 < q := nat_blt_true hq_ok
    have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hp0_1 : p0 = 1 → Y0.inP1 q = true := by intro e; subst e; simpa using hp0_ok
    have hp1_1 : p1 = 1 → Y1.inP1 q = true := by intro e; subst e; simpa using hp1_ok
    have hp2_1 : p2 = 1 → Y2.inP1 q = true := by intro e; subst e; simpa using hp2_ok
    have hy0_le : y0 ≤ 1 := by
      obtain ⟨a0, a1, a2, a3⟩ := L4_leQ_spec hle0
      have hle_q : Y0.eval u0 u1 u2 u3 ≤ (q : ℝ) := by
        unfold L4.eval
        have c0 : (Y0.v0 : ℝ) ≤ q := Nat.cast_le.mpr a0
        have c1 : (Y0.v1 : ℝ) ≤ q := Nat.cast_le.mpr a1
        have c2 : (Y0.v2 : ℝ) ≤ q := Nat.cast_le.mpr a2
        have c3 : (Y0.v3 : ℝ) ≤ q := Nat.cast_le.mpr a3
        nlinarith
      rw [hy0] at hle_q; nlinarith
    have hy1_le : y1 ≤ 1 := by
      obtain ⟨a0, a1, a2, a3⟩ := L4_leQ_spec hle1
      have hle_q : Y1.eval u0 u1 u2 u3 ≤ (q : ℝ) := by
        unfold L4.eval
        have c0 : (Y1.v0 : ℝ) ≤ q := Nat.cast_le.mpr a0
        have c1 : (Y1.v1 : ℝ) ≤ q := Nat.cast_le.mpr a1
        have c2 : (Y1.v2 : ℝ) ≤ q := Nat.cast_le.mpr a2
        have c3 : (Y1.v3 : ℝ) ≤ q := Nat.cast_le.mpr a3
        nlinarith
      rw [hy1] at hle_q; nlinarith
    have hy2_le : y2 ≤ 1 := by
      obtain ⟨a0, a1, a2, a3⟩ := L4_leQ_spec hle2
      have hle_q : Y2.eval u0 u1 u2 u3 ≤ (q : ℝ) := by
        unfold L4.eval
        have c0 : (Y2.v0 : ℝ) ≤ q := Nat.cast_le.mpr a0
        have c1 : (Y2.v1 : ℝ) ≤ q := Nat.cast_le.mpr a1
        have c2 : (Y2.v2 : ℝ) ≤ q := Nat.cast_le.mpr a2
        have c3 : (Y2.v3 : ℝ) ≤ q := Nat.cast_le.mpr a3
        nlinarith
      rw [hy2] at hle_q; nlinarith
    have hT : (simpTL4 tk q Y0 Y1 Y2).eval u0 u1 u2 u3 = (q : ℝ) * tExpr tk y0 y1 y2 := by
      match tk with
      | 0 => simp [simpTL4, tExpr, L4.eval]
      | 1 =>
        simp only [simpTL4, tExpr]
        rw [L4_eval_sumSub hsum htk_ok, hy0, hy1]; ring
      | 2 =>
        simp only [simpTL4, tExpr]
        rw [L4_eval_sumSub hsum htk_ok, hy0, hy2]; ring
      | 3 =>
        simp only [simpTL4, tExpr]
        rw [L4_eval_sumSub hsum htk_ok, hy1, hy2]; ring
      | 4 => simp only [simpTL4, tExpr]; exact hy0
      | 5 => simp only [simpTL4, tExpr]; exact hy1
      | _ + 6 => simp only [simpTL4, tExpr]; exact hy2
    obtain ⟨hok, hchk⟩ := bool_and_true hcert
    unfold simpBuildH at hok hchk
    dsimp only at hok hchk
    obtain ⟨h0a, h0b, h0c, h0d⟩ := L4_leQ_spec hle0
    obtain ⟨h1a, h1b, h1c, h1d⟩ := L4_leQ_spec hle1
    obtain ⟨h2a, h2b, h2c, h2d⟩ := L4_leQ_spec hle2
    have hTM0 : (Y0.subFrom (2 * q)).eval u0 u1 u2 u3 = (q : ℝ) * (2 - y0) := by
      rw [L4_eval_subFrom hsum (by omega) (by omega) (by omega) (by omega), hy0]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have hTM1 : (Y1.subFrom (2 * q)).eval u0 u1 u2 u3 = (q : ℝ) * (2 - y1) := by
      rw [L4_eval_subFrom hsum (by omega) (by omega) (by omega) (by omega), hy1]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have hTM2 : (Y2.subFrom (2 * q)).eval u0 u1 u2 u3 = (q : ℝ) * (2 - y2) := by
      rw [L4_eval_subFrom hsum (by omega) (by omega) (by omega) (by omega), hy2]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have hd0 := simpPivotD_spec hsum p1 p2 p0 q hy1 hy2 hy0 hT hle1 hle2 hle0
      hp1_1 hp2_1 hp1 hp2 hy0_le
    have hd1 := simpPivotD_spec hsum p2 p0 p1 q hy2 hy0 hy1 hT hle2 hle0 hle1
      hp2_1 hp0_1 hp2 hp0 hy1_le
    have hd2 := simpPivotD_spec hsum p0 p1 p2 q hy0 hy1 hy2 hT hle0 hle1 hle2
      hp0_1 hp1_1 hp0 hp1 hy2_le
    have hd11 := gbScale_simp u0 u1 u2 u3 (25 * q ^ 3)
      (gbSimpLift_simp hsum 3 (gbAdd_simp u0 u1 u2 u3 (gbAdd_simp u0 u1 u2 u3 hd0 hd1) hd2))
    have hv0 := simpPivotV_spec hsum p1 p2 q hy1 hy2 hT hle1 hle2
    have hv1 := simpPivotV_spec hsum p2 p0 q hy2 hy0 hT hle2 hle0
    have hv2 := simpPivotV_spec hsum p0 p1 q hy0 hy1 hT hle0 hle1
    have hv11 := gbScale_simp u0 u1 u2 u3 (144 * 1227 * 2024)
      (gbSimpMulL4_spec (Y0.subFrom (2 * q))
        (gbSimpMulL4_spec (Y1.subFrom (2 * q))
          (gbSimpMulL4_spec (Y2.subFrom (2 * q))
            (gbAdd_simp u0 u1 u2 u3 (gbAdd_simp u0 u1 u2 u3 hv0 hv1) hv2))))
    obtain ⟨hv, he⟩ := gbSub_simp u0 u1 u2 u3 hd11 hv11 hok
    have hnn := checkGrid_simp_nonneg hu0 hu1 hu2 hu3 (by omega) hv hchk
    rw [he, hTM0, hTM1, hTM2] at hnn
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnn
    have h20 : (0 : ℝ) < 2 - y0 := by linarith
    have h21 : (0 : ℝ) < 2 - y1 := by linarith
    have h22 : (0 : ℝ) < 2 - y2 := by linarith
    have hfac : (0 : ℝ) < 144 * 1227 * 25 * (q : ℝ) ^ 11 * ((2 - y0) * (2 - y1) * (2 - y2)) := by
      positivity
    have hident : 144 * 1227 * 25 * (q : ℝ) ^ 11 * ((2 - y0) * (2 - y1) * (2 - y2)) *
        (DTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) -
         VTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2)) =
        25 * (q : ℝ) ^ 3 *
          (144 * 1227 * (q : ℝ) ^ 8 * ((2 - y1) * (2 - y2) * (2 - y0)) *
            (relTri (pieceSign p1) (pieceSign p2) (pieceSign p0) y1 y2 y0 (tExpr tk y0 y1 y2) -
             payTri (pieceSign p1) (pieceSign p2) (pieceSign p0) y1 y2 (tExpr tk y0 y1 y2)) +
           144 * 1227 * (q : ℝ) ^ 8 * ((2 - y2) * (2 - y0) * (2 - y1)) *
            (relTri (pieceSign p2) (pieceSign p0) (pieceSign p1) y2 y0 y1 (tExpr tk y0 y1 y2) -
             payTri (pieceSign p2) (pieceSign p0) (pieceSign p1) y2 y0 (tExpr tk y0 y1 y2)) +
           144 * 1227 * (q : ℝ) ^ 8 * ((2 - y0) * (2 - y1) * (2 - y2)) *
            (relTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) -
             payTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 (tExpr tk y0 y1 y2))) -
        144 * 1227 * 2024 * ((q : ℝ) * (2 - y0) * ((q : ℝ) * (2 - y1) * ((q : ℝ) * (2 - y2) *
          ((q : ℝ) ^ 8 * (thetaBase (pieceSign p1) y1 * thetaBase (pieceSign p2) y2 *
            (tExpr tk y0 y1 y2 - y1 * y2)) +
           (q : ℝ) ^ 8 * (thetaBase (pieceSign p2) y2 * thetaBase (pieceSign p0) y0 *
            (tExpr tk y0 y1 y2 - y2 * y0)) +
           (q : ℝ) ^ 8 * (thetaBase (pieceSign p0) y0 * thetaBase (pieceSign p1) y1 *
            (tExpr tk y0 y1 y2 - y0 * y1)))))) := by
      unfold DTri VTri; ring
    nlinarith only [hnn, hfac, hident]

inductive Coord
  | c0
  | c1
  | c2

structure Deg3 where
  d0 : Nat
  d1 : Nat
  d2 : Nat

def Deg3.add (x y : Deg3) : Deg3 := ⟨x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2⟩

def unitDeg : Coord → Deg3
  | .c0 => ⟨1, 0, 0⟩
  | .c1 => ⟨0, 1, 0⟩
  | .c2 => ⟨0, 0, 1⟩

def scaleDeg (c : Coord) (k : Nat) : Deg3 :=
  match c with
  | .c0 => ⟨k, 0, 0⟩
  | .c1 => ⟨0, k, 0⟩
  | .c2 => ⟨0, 0, k⟩

def ValidBoxD (D : Deg3) (b : Nat) (g : List (List SP)) : Prop :=
  ValidBox D.d0 D.d1 D.d2 b g

def evalBoxD (a0 b0 a1 b1 a2 b2 : ℝ) (D : Deg3) (g : List (List SP)) : ℝ :=
  evalBox a0 b0 a1 b1 a2 b2 D.d0 D.d1 D.d2 g

def gbMulCoord : Coord → Nat → Nat → GridB → GridB
  | .c0, cb, ca, A => gbMul0 cb ca A
  | .c1, cb, ca, A => gbMul1 cb ca A
  | .c2, cb, ca, A => gbMul2 cb ca A

def gbBoxLiftC (c : Coord) : Nat → GridB → GridB
  | 0, A => A
  | k + 1, A => gbBoxLiftC c k (gbMulCoord c 1 1 A)

def boxAB (a0 b0 a1 b1 a2 b2 : ℝ) : Coord → ℝ × ℝ
  | .c0 => (a0, b0)
  | .c1 => (a1, b1)
  | .c2 => (a2, b2)

private lemma gbOne_boxD (a0 b0 a1 b1 a2 b2 : ℝ) :
    ValidBoxD ⟨0, 0, 0⟩ gbOne.cap gbOne.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 ⟨0, 0, 0⟩ gbOne.g = 1 :=
  gbOne_box a0 b0 a1 b1 a2 b2

private lemma gbAdd_boxD (a0 b0 a1 b1 a2 b2 : ℝ) {D : Deg3} {a b : GridB} {va vb : ℝ}
    (ha : a.ok = true → ValidBoxD D a.cap a.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D a.g = va)
    (hb : b.ok = true → ValidBoxD D b.cap b.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D b.g = vb)
    (hok : (gbAdd a b).ok = true) :
    ValidBoxD D (gbAdd a b).cap (gbAdd a b).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 D (gbAdd a b).g = va + vb :=
  gbAdd_box a0 b0 a1 b1 a2 b2 ha hb hok

private lemma gbSub_boxD (a0 b0 a1 b1 a2 b2 : ℝ) {D : Deg3} {a b : GridB} {va vb : ℝ}
    (ha : a.ok = true → ValidBoxD D a.cap a.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D a.g = va)
    (hb : b.ok = true → ValidBoxD D b.cap b.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D b.g = vb)
    (hok : (gbSub a b).ok = true) :
    ValidBoxD D (gbSub a b).cap (gbSub a b).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 D (gbSub a b).g = va - vb :=
  gbSub_box a0 b0 a1 b1 a2 b2 ha hb hok

private lemma gbScale_boxD (a0 b0 a1 b1 a2 b2 : ℝ) (c : Nat) {D : Deg3} {a : GridB} {va : ℝ}
    (ha : a.ok = true → ValidBoxD D a.cap a.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D a.g = va)
    (hok : (gbScale c a).ok = true) :
    ValidBoxD D (gbScale c a).cap (gbScale c a).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 D (gbScale c a).g = (c : ℝ) * va :=
  gbScale_box a0 b0 a1 b1 a2 b2 c ha hok

private lemma gbMulCoord_box (a0 b0 a1 b1 a2 b2 : ℝ) (c : Coord) (cb ca : Nat)
    {D : Deg3} {A : GridB} {va : ℝ}
    (hA : A.ok = true → ValidBoxD D A.cap A.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D A.g = va)
    (hok : (gbMulCoord c cb ca A).ok = true) :
    ValidBoxD (D.add (unitDeg c)) (gbMulCoord c cb ca A).cap (gbMulCoord c cb ca A).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 (D.add (unitDeg c)) (gbMulCoord c cb ca A).g =
      ((cb : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 + (ca : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1) *
        va := by
  cases c
  · exact gbMul0_box a0 b0 a1 b1 a2 b2 cb ca hA hok
  · exact gbMul1_box a0 b0 a1 b1 a2 b2 cb ca hA hok
  · exact gbMul2_box a0 b0 a1 b1 a2 b2 cb ca hA hok

private lemma gbBoxLiftC_box {a0 b0 a1 b1 a2 b2 : ℝ}
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 1) (c : Coord) :
    ∀ k {D : Deg3} {A : GridB} {va : ℝ},
      (A.ok = true → ValidBoxD D A.cap A.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D A.g = va) →
      (gbBoxLiftC c k A).ok = true →
      ValidBoxD (D.add (scaleDeg c k)) (gbBoxLiftC c k A).cap (gbBoxLiftC c k A).g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 (D.add (scaleDeg c k)) (gbBoxLiftC c k A).g = va
  | 0, D, A, va, hA, hok => by
    have hd : D.add (scaleDeg c 0) = D := by
      cases c <;> cases D <;> simp [Deg3.add, scaleDeg]
    rw [hd]
    exact hA hok
  | k + 1, D, A, va, hA, hok => by
    have hstep : (gbMulCoord c 1 1 A).ok = true →
        ValidBoxD (D.add (unitDeg c)) (gbMulCoord c 1 1 A).cap (gbMulCoord c 1 1 A).g ∧
        evalBoxD a0 b0 a1 b1 a2 b2 (D.add (unitDeg c)) (gbMulCoord c 1 1 A).g = va := by
      intro hm
      obtain ⟨hv, he⟩ := gbMulCoord_box a0 b0 a1 b1 a2 b2 c 1 1 hA hm
      refine ⟨hv, ?_⟩
      rw [he]
      have h11 : ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
          ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 = 1 := by
        cases c <;> simp only [boxAB, Nat.cast_one, one_mul] <;> linarith
      rw [h11, one_mul]
    have hrec := gbBoxLiftC_box h0 h1 h2 c k hstep hok
    have hd : (D.add (unitDeg c)).add (scaleDeg c k) = D.add (scaleDeg c (k + 1)) := by
      cases c <;> cases D <;> simp only [Deg3.add, unitDeg, scaleDeg] <;> congr 1 <;> omega
    rw [hd] at hrec
    exact hrec

def boxMulMu12 : Coord → Nat → Nat → Nat → Nat → GridB → GridB
  | c, 0, q, l, r, A => gbScale (12 * q) (gbMulCoord c 1 1 (gbMulCoord c l r A))
  | c, 1, q, l, r, A =>
    let t1 := gbScale (12 * q) (gbMulCoord c 1 1 (gbMulCoord c l r A))
    let t2 := gbMulCoord c (q - l) (q - r) (gbMulCoord c (26 * l - 13 * q) (26 * r - 13 * q) A)
    gbAdd t1 t2
  | c, 2, q, _, _, A => gbScale (12 * q * q) (gbBoxLiftC c 2 A)
  | c, 3, q, l, r, A => gbScale (18 * q) (gbMulCoord c 1 1 (gbMulCoord c l r A))
  | c, _ + 4, q, l, r, A => gbScale 12 (gbMulCoord c l r (gbMulCoord c (2 * q - l) (2 * q - r) A))

def boxMulGam12 : Coord → Nat → Nat → Nat → Nat → GridB → GridB
  | c, 0, q, _, _, A => gbScale (12 * q) (gbMulCoord c 1 1 A)
  | c, 1, q, l, r, A => gbMulCoord c (25 * q - 26 * l) (25 * q - 26 * r) A
  | _, _ + 2, _, _, _, _ => gbZero

def boxCovPos : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → GridB → GridB
  | 0, _, _, _, _, _, _, _, _ => gbZero
  | 1, q, l0, r0, l1, r1, _, _, A =>
    let t0 := gbMul0 l0 r0 (gbMul1 1 1 (gbMul2 1 1 A))
    let t1 := gbMul1 l1 r1 (gbMul0 1 1 (gbMul2 1 1 A))
    let tq := gbScale q (gbMul0 1 1 (gbMul1 1 1 (gbMul2 1 1 A)))
    gbScale q (gbSub (gbAdd t0 t1) tq)
  | 2, q, l0, r0, _, _, l2, r2, A =>
    let t0 := gbMul0 l0 r0 (gbMul1 1 1 (gbMul2 1 1 A))
    let t2 := gbMul2 l2 r2 (gbMul0 1 1 (gbMul1 1 1 A))
    let tq := gbScale q (gbMul0 1 1 (gbMul1 1 1 (gbMul2 1 1 A)))
    gbScale q (gbSub (gbAdd t0 t2) tq)
  | 3, q, _, _, l1, r1, l2, r2, A =>
    let t1 := gbMul1 l1 r1 (gbMul0 1 1 (gbMul2 1 1 A))
    let t2 := gbMul2 l2 r2 (gbMul0 1 1 (gbMul1 1 1 A))
    let tq := gbScale q (gbMul0 1 1 (gbMul1 1 1 (gbMul2 1 1 A)))
    gbScale q (gbSub (gbAdd t1 t2) tq)
  | 4, q, l0, r0, _, _, _, _, A => gbScale q (gbMul0 l0 r0 (gbMul1 1 1 (gbMul2 1 1 A)))
  | 5, q, _, _, l1, r1, _, _, A => gbScale q (gbMul1 l1 r1 (gbMul0 1 1 (gbMul2 1 1 A)))
  | _ + 6, q, _, _, _, _, l2, r2, A => gbScale q (gbMul2 l2 r2 (gbMul0 1 1 (gbMul1 1 1 A)))

def boxMulCov (ca cc copp : Coord) (tk q l0 r0 l1 r1 l2 r2 la ra lc rc : Nat) (A : GridB) : GridB :=
  let negT := gbMulCoord copp 1 1 (gbMulCoord ca la ra (gbMulCoord cc lc rc A))
  gbSub (boxCovPos tk q l0 r0 l1 r1 l2 r2 A) negT

def boxPivotD (ca cc copp : Coord) (pa pc popp tk q l0 r0 l1 r1 l2 r2
    la ra lc rc lo ro : Nat) : GridB :=
  let muAC := gbMulCoord copp 1 1 (boxMulMu12 ca pa q la ra (boxMulMu12 cc pc q lc rc gbOne))
  let j144 :=
    if Nat.ble pa 1 && Nat.ble pc 1 then
      let gac := boxMulGam12 cc pc q lc rc (boxMulGam12 ca pa q la ra gbOne)
      gbAdd muAC (boxMulCov ca cc copp tk q l0 r0 l1 r1 l2 r2 la ra lc rc gac)
    else muAC
  let ma := gbScale (12 * q * q) (gbMulCoord copp 1 1
    (gbBoxLiftC cc 2 (boxMulMu12 ca pa q la ra gbOne)))
  let mc := gbScale (12 * q * q) (gbMulCoord copp 1 1
    (gbBoxLiftC ca 2 (boxMulMu12 cc pc q lc rc gbOne)))
  let ms144 := gbAdd ma mc
  let relCore := gbSub ms144 j144
  let bn :=
    if Nat.ble popp 2 then
      gbScale 5546 (gbMulCoord copp (q - lo) (q - ro) (gbMulCoord copp (q - lo) (q - ro) relCore))
    else
      gbScale 2773
        (gbMulCoord copp lo ro (gbMulCoord copp (3 * q - 2 * lo) (3 * q - 2 * ro) relCore))
  let pay144 := if Nat.ble popp 2 then gbSub ms144 (gbScale 2 j144) else j144
  let pay223 := gbBoxLiftC copp 1 (gbMulCoord copp (2 * q - lo) (2 * q - ro) pay144)
  let core223 := gbSub bn (gbScale (1227 * q) pay223)
  gbMulCoord ca (2 * q - la) (2 * q - ra) (gbMulCoord cc (2 * q - lc) (2 * q - rc) core223)

def boxPivotV (ca cc copp : Coord) (pa pc tk q l0 r0 l1 r1 l2 r2 la ra lc rc : Nat) : GridB :=
  if Nat.ble pa 2 && Nat.ble pc 2 then
    let cov111 := boxMulCov ca cc copp tk q l0 r0 l1 r1 l2 r2 la ra lc rc gbOne
    let va := gbMulCoord ca la ra
      (gbMulCoord ca (q - la) (q - ra) (gbMulCoord ca (q - la) (q - ra) cov111))
    let vac := gbMulCoord cc lc rc
      (gbMulCoord cc (q - lc) (q - rc) (gbMulCoord cc (q - lc) (q - rc) va))
    gbBoxLiftC copp 3 vac
  else gbZero

def boxBuildH (p0 p1 p2 tk q l0 r0 l1 r1 l2 r2 : Nat) : GridB :=
  let d0 := boxPivotD .c1 .c2 .c0 p1 p2 p0 tk q l0 r0 l1 r1 l2 r2 l1 r1 l2 r2 l0 r0
  let d1 := boxPivotD .c2 .c0 .c1 p2 p0 p1 tk q l0 r0 l1 r1 l2 r2 l2 r2 l0 r0 l1 r1
  let d2 := boxPivotD .c0 .c1 .c2 p0 p1 p2 tk q l0 r0 l1 r1 l2 r2 l0 r0 l1 r1 l2 r2
  let d333 := gbAdd (gbAdd d0 d1) d2
  let hasV := (Nat.ble p1 2 && Nat.ble p2 2) ||
    (Nat.ble p2 2 && Nat.ble p0 2) || (Nat.ble p0 2 && Nat.ble p1 2)
  if !hasV then d333
  else
    let d555 := gbScale (25 * q ^ 3)
      (gbBoxLiftC .c0 2 (gbBoxLiftC .c1 2 (gbBoxLiftC .c2 2 d333)))
    let v0 := boxPivotV .c1 .c2 .c0 p1 p2 tk q l0 r0 l1 r1 l2 r2 l1 r1 l2 r2
    let v1 := boxPivotV .c2 .c0 .c1 p2 p0 tk q l0 r0 l1 r1 l2 r2 l2 r2 l0 r0
    let v2 := boxPivotV .c0 .c1 .c2 p0 p1 tk q l0 r0 l1 r1 l2 r2 l0 r0 l1 r1
    let v444 := gbAdd (gbAdd v0 v1) v2
    let v555 := gbScale (144 * 1227 * 2024)
      (gbMul0 (2 * q - l0) (2 * q - r0)
        (gbMul1 (2 * q - l1) (2 * q - r1) (gbMul2 (2 * q - l2) (2 * q - r2) v444)))
    gbSub d555 v555

def boxSideOk (p0 p1 p2 q l0 r0 l1 r1 l2 r2 : Nat) : Bool :=
  Nat.blt 0 q &&
  Nat.ble l0 r0 && Nat.ble r0 q &&
  Nat.ble l1 r1 && Nat.ble r1 q &&
  Nat.ble l2 r2 && Nat.ble r2 q &&
  (if Nat.beq p0 1 then Nat.ble (13 * q) (26 * l0) && Nat.ble (26 * r0) (25 * q) else true) &&
  (if Nat.beq p1 1 then Nat.ble (13 * q) (26 * l1) && Nat.ble (26 * r1) (25 * q) else true) &&
  (if Nat.beq p2 1 then Nat.ble (13 * q) (26 * l2) && Nat.ble (26 * r2) (25 * q) else true)

def checkBoxH (p0 p1 p2 tk q l0 r0 l1 r1 l2 r2 : Nat) : Bool :=
  if !boxSideOk p0 p1 p2 q l0 r0 l1 r1 l2 r2 then false
  else
    let res := boxBuildH p0 p1 p2 tk q l0 r0 l1 r1 l2 r2
    res.ok && checkGrid res.g

private lemma boxMulMu12_spec {a0 b0 a1 b1 a2 b2 : ℝ}
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 1)
    (c : Coord) (p q l r : Nat) {y : ℝ}
    (hlr : l ≤ r) (hrq : r ≤ q)
    (hp1 : p = 1 → 13 * q ≤ 26 * l ∧ 26 * r ≤ 25 * q)
    (hyab : (l : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
      (r : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 = (q : ℝ) * y)
    (hp : InPiece p y) {D : Deg3} {A : GridB} {va : ℝ}
    (hA : A.ok = true → ValidBoxD D A.cap A.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D A.g = va)
    (hok : (boxMulMu12 c p q l r A).ok = true) :
    ValidBoxD (D.add (scaleDeg c 2)) (boxMulMu12 c p q l r A).cap (boxMulMu12 c p q l r A).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 (D.add (scaleDeg c 2)) (boxMulMu12 c p q l r A).g =
      12 * (q : ℝ) ^ 2 * muVal (pieceSign p) y * va := by
  have hlq : l ≤ q := le_trans hlr hrq
  have hcab : (boxAB a0 b0 a1 b1 a2 b2 c).1 + (boxAB a0 b0 a1 b1 a2 b2 c).2 = 1 := by
    cases c <;> simp [boxAB] <;> assumption
  have h11 : ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
      ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 = 1 := by
    simp only [Nat.cast_one, one_mul]; linarith
  have hOM : ((q - l : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
      ((q - r : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 = (q : ℝ) * (1 - y) := by
    rw [cast_sub_nat hlq, cast_sub_nat hrq]; nlinarith only [hcab, hyab]
  have hTM : ((2 * q - l : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
      ((2 * q - r : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 = (q : ℝ) * (2 - y) := by
    rw [cast_sub_nat (by omega : l ≤ 2 * q), cast_sub_nat (by omega : r ≤ 2 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hcab, hyab]
  have hd2 : (D.add (unitDeg c)).add (unitDeg c) = D.add (scaleDeg c 2) := by
    cases c <;> cases D <;> simp only [Deg3.add, unitDeg, scaleDeg]
  match p with
  | 0 =>
    simp only [boxMulMu12] at hok ⊢
    have hr := gbScale_boxD a0 b0 a1 b1 a2 b2 (12 * q)
      (gbMulCoord_box a0 b0 a1 b1 a2 b2 c 1 1 (gbMulCoord_box a0 b0 a1 b1 a2 b2 c l r hA)) hok
    rw [hd2] at hr
    refine ⟨hr.1, ?_⟩
    rw [hr.2, h11, hyab, pieceSign, muVal_P0 hp.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 1 =>
    simp only [boxMulMu12] at hok ⊢
    have hp1c := hp1 rfl
    have hR : ((26 * l - 13 * q : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
        ((26 * r - 13 * q : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 =
        (q : ℝ) * (26 * y - 13) := by
      rw [cast_sub_nat hp1c.1, cast_sub_nat (by omega : 13 * q ≤ 26 * r)]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hcab, hyab]
    let D2 := D.add (scaleDeg c 2)
    let t1 := gbScale (12 * q) (gbMulCoord c 1 1 (gbMulCoord c l r A))
    let t2 := gbMulCoord c (q - l) (q - r) (gbMulCoord c (26 * l - 13 * q) (26 * r - 13 * q) A)
    have ht1 : t1.ok = true → ValidBoxD D2 t1.cap t1.g ∧
        evalBoxD a0 b0 a1 b1 a2 b2 D2 t1.g = 12 * (q : ℝ) ^ 2 * y * va := by
      intro h
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 (12 * q)
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 c 1 1 (gbMulCoord_box a0 b0 a1 b1 a2 b2 c l r hA)) h
      rw [hd2] at r0
      refine ⟨r0.1, ?_⟩
      rw [r0.2, h11, hyab]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have ht2 : t2.ok = true → ValidBoxD D2 t2.cap t2.g ∧
        evalBoxD a0 b0 a1 b1 a2 b2 D2 t2.g = (q : ℝ) ^ 2 * (1 - y) * (26 * y - 13) * va := by
      intro h
      have r0 := gbMulCoord_box a0 b0 a1 b1 a2 b2 c (q - l) (q - r)
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 c (26 * l - 13 * q) (26 * r - 13 * q) hA) h
      rw [hd2] at r0
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hOM, hR]; ring
    have hr := gbAdd_boxD a0 b0 a1 b1 a2 b2 ht1 ht2 hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, pieceSign, muVal_P1 hp.1 hp.2]; ring
  | 2 =>
    simp only [boxMulMu12] at hok ⊢
    have hr := gbScale_boxD a0 b0 a1 b1 a2 b2 (12 * q * q) (gbBoxLiftC_box h0 h1 h2 c 2 hA) hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, pieceSign, muVal_P2 hp.1]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 3 =>
    simp only [boxMulMu12] at hok ⊢
    have hr := gbScale_boxD a0 b0 a1 b1 a2 b2 (18 * q)
      (gbMulCoord_box a0 b0 a1 b1 a2 b2 c 1 1 (gbMulCoord_box a0 b0 a1 b1 a2 b2 c l r hA)) hok
    rw [hd2] at hr
    refine ⟨hr.1, ?_⟩
    rw [hr.2, h11, hyab, pieceSign, muVal_N0 hp.1 hp.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  | _ + 4 =>
    simp only [boxMulMu12] at hok ⊢
    have hr := gbScale_boxD a0 b0 a1 b1 a2 b2 12
      (gbMulCoord_box a0 b0 a1 b1 a2 b2 c l r
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 c (2 * q - l) (2 * q - r) hA)) hok
    rw [hd2] at hr
    refine ⟨hr.1, ?_⟩
    rw [hr.2, hyab, hTM, pieceSign, muVal_N1 hp.1]; simp only [Nat.cast_ofNat]; ring

private lemma boxMulGam12_spec {a0 b0 a1 b1 a2 b2 : ℝ}
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 1)
    (c : Coord) (p q l r : Nat) {y : ℝ} (hlr : l ≤ r)
    (hp1 : p = 1 → 13 * q ≤ 26 * l ∧ 26 * r ≤ 25 * q)
    (hyab : (l : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
      (r : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 = (q : ℝ) * y)
    (hp : InPiece p y) {D : Deg3} {A : GridB} {va : ℝ}
    (hA : A.ok = true → ValidBoxD D A.cap A.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D A.g = va)
    (hok : (boxMulGam12 c p q l r A).ok = true) :
    ValidBoxD (D.add (unitDeg c)) (boxMulGam12 c p q l r A).cap (boxMulGam12 c p q l r A).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 (D.add (unitDeg c)) (boxMulGam12 c p q l r A).g =
      12 * (q : ℝ) * gammaVal (pieceSign p) y * va := by
  have hcab : (boxAB a0 b0 a1 b1 a2 b2 c).1 + (boxAB a0 b0 a1 b1 a2 b2 c).2 = 1 := by
    cases c <;> simp [boxAB] <;> assumption
  have h11 : ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
      ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 = 1 := by
    simp only [Nat.cast_one, one_mul]; linarith
  match p with
  | 0 =>
    simp only [boxMulGam12] at hok ⊢
    have hr := gbScale_boxD a0 b0 a1 b1 a2 b2 (12 * q)
      (gbMulCoord_box a0 b0 a1 b1 a2 b2 c 1 1 hA) hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, h11, pieceSign, gammaVal_P0 hp.2]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  | 1 =>
    simp only [boxMulGam12] at hok ⊢
    have hp1c := hp1 rfl
    have hG : ((25 * q - 26 * l : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).2 +
        ((25 * q - 26 * r : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 c).1 =
        (q : ℝ) * (25 - 26 * y) := by
      rw [cast_sub_nat (by omega : 26 * l ≤ 25 * q), cast_sub_nat hp1c.2]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hcab, hyab]
    have hr := gbMulCoord_box a0 b0 a1 b1 a2 b2 c (25 * q - 26 * l) (25 * q - 26 * r) hA hok
    refine ⟨hr.1, ?_⟩
    rw [hr.2, hG, pieceSign, gammaVal_P1 hp.1 hp.2]; ring
  | 2 =>
    simp only [boxMulGam12] at hok ⊢
    have hr := gbZero_box a0 b0 a1 b1 a2 b2 (D.add (unitDeg c)).d0
      (D.add (unitDeg c)).d1 (D.add (unitDeg c)).d2
    refine ⟨hr.1, ?_⟩
    rw [evalBoxD, hr.2, pieceSign, gammaVal_P2 hp.1]; ring
  | _ + 3 =>
    simp only [boxMulGam12] at hok ⊢
    have hr := gbZero_box a0 b0 a1 b1 a2 b2 (D.add (unitDeg c)).d0
      (D.add (unitDeg c)).d1 (D.add (unitDeg c)).d2
    refine ⟨hr.1, ?_⟩
    rw [evalBoxD, hr.2, pieceSign]; simp [gammaVal]

private lemma boxMulCov_spec {a0 b0 a1 b1 a2 b2 y0 y1 y2 ya yc : ℝ}
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 1)
    (ca cc copp : Coord)
    (hperm : ((Deg3.add (unitDeg cc) (unitDeg ca)).add (unitDeg copp)) = ⟨1, 1, 1⟩)
    (tk q l0 r0 l1 r1 l2 r2 la ra lc rc : Nat)
    (hy0 : (l0 : ℝ) * b0 + (r0 : ℝ) * a0 = (q : ℝ) * y0)
    (hy1 : (l1 : ℝ) * b1 + (r1 : ℝ) * a1 = (q : ℝ) * y1)
    (hy2 : (l2 : ℝ) * b2 + (r2 : ℝ) * a2 = (q : ℝ) * y2)
    (hya : (la : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).2 +
      (ra : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).1 = (q : ℝ) * ya)
    (hyc : (lc : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).2 +
      (rc : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).1 = (q : ℝ) * yc)
    {D : Deg3} {A : GridB} {va : ℝ}
    (hA : A.ok = true → ValidBoxD D A.cap A.g ∧ evalBoxD a0 b0 a1 b1 a2 b2 D A.g = va)
    (hok : (boxMulCov ca cc copp tk q l0 r0 l1 r1 l2 r2 la ra lc rc A).ok = true) :
    ValidBoxD (D.add ⟨1, 1, 1⟩) (boxMulCov ca cc copp tk q l0 r0 l1 r1 l2 r2 la ra lc rc A).cap
      (boxMulCov ca cc copp tk q l0 r0 l1 r1 l2 r2 la ra lc rc A).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 (D.add ⟨1, 1, 1⟩)
      (boxMulCov ca cc copp tk q l0 r0 l1 r1 l2 r2 la ra lc rc A).g =
      (q : ℝ) ^ 2 * (tExpr tk y0 y1 y2 - ya * yc) * va := by
  have h10 : ((1 : Nat) : ℝ) * b0 + ((1 : Nat) : ℝ) * a0 = 1 := by
    simp only [Nat.cast_one, one_mul]; linarith
  have h11 : ((1 : Nat) : ℝ) * b1 + ((1 : Nat) : ℝ) * a1 = 1 := by
    simp only [Nat.cast_one, one_mul]; linarith
  have h12 : ((1 : Nat) : ℝ) * b2 + ((1 : Nat) : ℝ) * a2 = 1 := by
    simp only [Nat.cast_one, one_mul]; linarith
  have h1o : ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).2 +
      ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).1 = 1 := by
    cases copp <;> simp only [boxAB, Nat.cast_one, one_mul] <;> linarith
  have hd_neg : ((D.add (unitDeg cc)).add (unitDeg ca)).add (unitDeg copp) = D.add ⟨1, 1, 1⟩ := by
    cases D; cases ca <;> cases cc <;> cases copp <;> simp [Deg3.add, unitDeg] at hperm ⊢
  let t0g := gbMul0 l0 r0 (gbMul1 1 1 (gbMul2 1 1 A))
  let t1g := gbMul1 l1 r1 (gbMul0 1 1 (gbMul2 1 1 A))
  let t2g := gbMul2 l2 r2 (gbMul0 1 1 (gbMul1 1 1 A))
  let tqg := gbScale q (gbMul0 1 1 (gbMul1 1 1 (gbMul2 1 1 A)))
  let negT := gbMulCoord copp 1 1 (gbMulCoord ca la ra (gbMulCoord cc lc rc A))
  have ht0_spec : t0g.ok = true → ValidBoxD (D.add ⟨1, 1, 1⟩) t0g.cap t0g.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 (D.add ⟨1, 1, 1⟩) t0g.g = (q : ℝ) * y0 * va := by
    intro h
    have r0 := gbMul0_box a0 b0 a1 b1 a2 b2 l0 r0
      (gbMul1_box a0 b0 a1 b1 a2 b2 1 1 (gbMul2_box a0 b0 a1 b1 a2 b2 1 1 hA)) h
    refine ⟨r0.1, ?_⟩; change evalBox a0 b0 a1 b1 a2 b2 (D.d0 + 1) (D.d1 + 1) (D.d2 + 1) t0g.g = _
    rw [r0.2, hy0, h11, h12]; ring
  have ht1_spec : t1g.ok = true → ValidBoxD (D.add ⟨1, 1, 1⟩) t1g.cap t1g.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 (D.add ⟨1, 1, 1⟩) t1g.g = (q : ℝ) * y1 * va := by
    intro h
    have r0 := gbMul1_box a0 b0 a1 b1 a2 b2 l1 r1
      (gbMul0_box a0 b0 a1 b1 a2 b2 1 1 (gbMul2_box a0 b0 a1 b1 a2 b2 1 1 hA)) h
    refine ⟨r0.1, ?_⟩; change evalBox a0 b0 a1 b1 a2 b2 (D.d0 + 1) (D.d1 + 1) (D.d2 + 1) t1g.g = _
    rw [r0.2, hy1, h10, h12]; ring
  have ht2_spec : t2g.ok = true → ValidBoxD (D.add ⟨1, 1, 1⟩) t2g.cap t2g.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 (D.add ⟨1, 1, 1⟩) t2g.g = (q : ℝ) * y2 * va := by
    intro h
    have r0 := gbMul2_box a0 b0 a1 b1 a2 b2 l2 r2
      (gbMul0_box a0 b0 a1 b1 a2 b2 1 1 (gbMul1_box a0 b0 a1 b1 a2 b2 1 1 hA)) h
    refine ⟨r0.1, ?_⟩; change evalBox a0 b0 a1 b1 a2 b2 (D.d0 + 1) (D.d1 + 1) (D.d2 + 1) t2g.g = _
    rw [r0.2, hy2, h10, h11]; ring
  have htq_spec : tqg.ok = true → ValidBoxD (D.add ⟨1, 1, 1⟩) tqg.cap tqg.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 (D.add ⟨1, 1, 1⟩) tqg.g = (q : ℝ) * va := by
    intro h
    have r0 := gbScale_box a0 b0 a1 b1 a2 b2 q
      (gbMul0_box a0 b0 a1 b1 a2 b2 1 1
        (gbMul1_box a0 b0 a1 b1 a2 b2 1 1 (gbMul2_box a0 b0 a1 b1 a2 b2 1 1 hA))) h
    refine ⟨r0.1, ?_⟩; change evalBox a0 b0 a1 b1 a2 b2 (D.d0 + 1) (D.d1 + 1) (D.d2 + 1) tqg.g = _
    rw [r0.2, h10, h11, h12]; ring
  have hneg : negT.ok = true → ValidBoxD (D.add ⟨1, 1, 1⟩) negT.cap negT.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 (D.add ⟨1, 1, 1⟩) negT.g = (q : ℝ) ^ 2 * (ya * yc) * va := by
    intro h
    have r0 := gbMulCoord_box a0 b0 a1 b1 a2 b2 copp 1 1
      (gbMulCoord_box a0 b0 a1 b1 a2 b2 ca la ra
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 cc lc rc hA)) h
    rw [hd_neg] at r0
    refine ⟨r0.1, ?_⟩; rw [r0.2, h1o, hya, hyc]; ring
  have hpos : (boxCovPos tk q l0 r0 l1 r1 l2 r2 A).ok = true →
      ValidBoxD (D.add ⟨1, 1, 1⟩) (boxCovPos tk q l0 r0 l1 r1 l2 r2 A).cap
        (boxCovPos tk q l0 r0 l1 r1 l2 r2 A).g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 (D.add ⟨1, 1, 1⟩) (boxCovPos tk q l0 r0 l1 r1 l2 r2 A).g =
        (q : ℝ) ^ 2 * tExpr tk y0 y1 y2 * va := by
    intro hPok
    match tk with
    | 0 =>
      simp only [boxCovPos] at hPok ⊢
      have r0 := gbZero_box a0 b0 a1 b1 a2 b2 (D.add ⟨1, 1, 1⟩).d0
        (D.add ⟨1, 1, 1⟩).d1 (D.add ⟨1, 1, 1⟩).d2
      exact ⟨r0.1, by simp [evalBoxD, tExpr, r0.2]⟩
    | 1 =>
      simp only [boxCovPos] at hPok ⊢
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 q
        (gbSub_boxD a0 b0 a1 b1 a2 b2
          (gbAdd_boxD a0 b0 a1 b1 a2 b2 ht0_spec ht1_spec) htq_spec) hPok
      exact ⟨r0.1, by simp only [tExpr]; rw [r0.2]; ring⟩
    | 2 =>
      simp only [boxCovPos] at hPok ⊢
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 q
        (gbSub_boxD a0 b0 a1 b1 a2 b2
          (gbAdd_boxD a0 b0 a1 b1 a2 b2 ht0_spec ht2_spec) htq_spec) hPok
      exact ⟨r0.1, by simp only [tExpr]; rw [r0.2]; ring⟩
    | 3 =>
      simp only [boxCovPos] at hPok ⊢
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 q
        (gbSub_boxD a0 b0 a1 b1 a2 b2
          (gbAdd_boxD a0 b0 a1 b1 a2 b2 ht1_spec ht2_spec) htq_spec) hPok
      exact ⟨r0.1, by simp only [tExpr]; rw [r0.2]; ring⟩
    | 4 =>
      simp only [boxCovPos] at hPok ⊢
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 q ht0_spec hPok
      exact ⟨r0.1, by simp only [tExpr]; rw [r0.2]; ring⟩
    | 5 =>
      simp only [boxCovPos] at hPok ⊢
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 q ht1_spec hPok
      exact ⟨r0.1, by simp only [tExpr]; rw [r0.2]; ring⟩
    | _ + 6 =>
      simp only [boxCovPos] at hPok ⊢
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 q ht2_spec hPok
      exact ⟨r0.1, by simp only [tExpr]; rw [r0.2]; ring⟩
  unfold boxMulCov at hok ⊢
  dsimp only at hok ⊢
  obtain ⟨hv, he⟩ := gbSub_boxD a0 b0 a1 b1 a2 b2 hpos hneg hok
  exact ⟨hv, by rw [he]; ring⟩

private lemma boxPivotD_spec {a0 b0 a1 b1 a2 b2 y0 y1 y2 ya yc yopp : ℝ}
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 1)
    (ca cc copp : Coord)
    (hperm : ((Deg3.add (unitDeg cc) (unitDeg ca)).add (unitDeg copp)) = ⟨1, 1, 1⟩)
    (pa pc popp tk q l0 r0 l1 r1 l2 r2 la ra lc rc lo ro : Nat)
    (hlar : la ≤ ra) (hraq : ra ≤ q) (hlcr : lc ≤ rc) (hrcq : rc ≤ q)
    (hlor : lo ≤ ro) (hroq : ro ≤ q)
    (hpa1 : pa = 1 → 13 * q ≤ 26 * la ∧ 26 * ra ≤ 25 * q)
    (hpc1 : pc = 1 → 13 * q ≤ 26 * lc ∧ 26 * rc ≤ 25 * q)
    (hy0 : (l0 : ℝ) * b0 + (r0 : ℝ) * a0 = (q : ℝ) * y0)
    (hy1 : (l1 : ℝ) * b1 + (r1 : ℝ) * a1 = (q : ℝ) * y1)
    (hy2 : (l2 : ℝ) * b2 + (r2 : ℝ) * a2 = (q : ℝ) * y2)
    (hya : (la : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).2 +
      (ra : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).1 = (q : ℝ) * ya)
    (hyc : (lc : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).2 +
      (rc : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).1 = (q : ℝ) * yc)
    (hyo : (lo : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).2 +
      (ro : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).1 = (q : ℝ) * yopp)
    (hpa : InPiece pa ya) (hpc : InPiece pc yc) (hyo1 : yopp ≤ 1)
    (hok : (boxPivotD ca cc copp pa pc popp tk q l0 r0 l1 r1 l2 r2 la ra lc rc lo ro).ok =
      true) :
    ValidBoxD ⟨3, 3, 3⟩
      (boxPivotD ca cc copp pa pc popp tk q l0 r0 l1 r1 l2 r2 la ra lc rc lo ro).cap
      (boxPivotD ca cc copp pa pc popp tk q l0 r0 l1 r1 l2 r2 la ra lc rc lo ro).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 ⟨3, 3, 3⟩
      (boxPivotD ca cc copp pa pc popp tk q l0 r0 l1 r1 l2 r2 la ra lc rc lo ro).g =
      144 * 1227 * (q : ℝ) ^ 8 * ((2 - ya) * (2 - yc) * (2 - yopp)) *
        (relTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc yopp (tExpr tk y0 y1 y2) -
         payTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc (tExpr tk y0 y1 y2)) := by
  have h2opp : (2 : ℝ) - yopp ≠ 0 := by linarith
  have hlaq : la ≤ q := le_trans hlar hraq
  have hlcq : lc ≤ q := le_trans hlcr hrcq
  have hloq : lo ≤ q := le_trans hlor hroq
  have hcab_a : (boxAB a0 b0 a1 b1 a2 b2 ca).1 + (boxAB a0 b0 a1 b1 a2 b2 ca).2 = 1 := by
    cases ca <;> simp [boxAB] <;> assumption
  have hcab_c : (boxAB a0 b0 a1 b1 a2 b2 cc).1 + (boxAB a0 b0 a1 b1 a2 b2 cc).2 = 1 := by
    cases cc <;> simp [boxAB] <;> assumption
  have hcab_o : (boxAB a0 b0 a1 b1 a2 b2 copp).1 + (boxAB a0 b0 a1 b1 a2 b2 copp).2 = 1 := by
    cases copp <;> simp [boxAB] <;> assumption
  have h1o : ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).2 +
      ((1 : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).1 = 1 := by
    simp only [Nat.cast_one, one_mul]; linarith
  have hOMo : ((q - lo : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).2 +
      ((q - ro : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).1 = (q : ℝ) * (1 - yopp) := by
    rw [cast_sub_nat hloq, cast_sub_nat hroq]; nlinarith only [hcab_o, hyo]
  have hTMa : ((2 * q - la : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).2 +
      ((2 * q - ra : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).1 = (q : ℝ) * (2 - ya) := by
    rw [cast_sub_nat (by omega : la ≤ 2 * q), cast_sub_nat (by omega : ra ≤ 2 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hcab_a, hya]
  have hTMc : ((2 * q - lc : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).2 +
      ((2 * q - rc : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).1 = (q : ℝ) * (2 - yc) := by
    rw [cast_sub_nat (by omega : lc ≤ 2 * q), cast_sub_nat (by omega : rc ≤ 2 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hcab_c, hyc]
  have hTMo : ((2 * q - lo : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).2 +
      ((2 * q - ro : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).1 = (q : ℝ) * (2 - yopp) := by
    rw [cast_sub_nat (by omega : lo ≤ 2 * q), cast_sub_nat (by omega : ro ≤ 2 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hcab_o, hyo]
  have h32o : ((3 * q - 2 * lo : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).2 +
      ((3 * q - 2 * ro : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 copp).1 =
      (q : ℝ) * (3 - 2 * yopp) := by
    rw [cast_sub_nat (by omega : 2 * lo ≤ 3 * q), cast_sub_nat (by omega : 2 * ro ≤ 3 * q)]
    simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hcab_o, hyo]
  let D221 : Deg3 :=
    ((Deg3.add ⟨0, 0, 0⟩ (scaleDeg cc 2)).add (scaleDeg ca 2)).add (unitDeg copp)
  let D223 : Deg3 := (D221.add (unitDeg copp)).add (unitDeg copp)
  have hd_gac : ((Deg3.add ⟨0, 0, 0⟩ (unitDeg ca)).add (unitDeg cc)).add ⟨1, 1, 1⟩ = D221 := by
    cases ca <;> cases cc <;> cases copp <;> simp [D221, Deg3.add, unitDeg, scaleDeg] at hperm ⊢
  have hd_ma : ((Deg3.add ⟨0, 0, 0⟩ (scaleDeg ca 2)).add (scaleDeg cc 2)).add (unitDeg copp) =
      D221 := by
    cases ca <;> cases cc <;> cases copp <;> simp [D221, Deg3.add, unitDeg, scaleDeg] at hperm ⊢
  have hd_pay223 : (D221.add (unitDeg copp)).add (scaleDeg copp 1) = D223 := by
    cases ca <;> cases cc <;> cases copp <;>
      simp [D221, D223, Deg3.add, unitDeg, scaleDeg] at hperm ⊢
  have hd_d333 : (D223.add (unitDeg cc)).add (unitDeg ca) = ⟨3, 3, 3⟩ := by
    cases ca <;> cases cc <;> cases copp <;>
      simp [D221, D223, Deg3.add, unitDeg, scaleDeg] at hperm ⊢
  unfold boxPivotD at hok ⊢
  dsimp only at hok ⊢
  let muAC := gbMulCoord copp 1 1 (boxMulMu12 ca pa q la ra (boxMulMu12 cc pc q lc rc gbOne))
  have hmuAC : muAC.ok = true → ValidBoxD D221 muAC.cap muAC.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 D221 muAC.g =
        144 * (q : ℝ) ^ 4 * (muVal (pieceSign pa) ya * muVal (pieceSign pc) yc) := by
    intro h
    have r0 := gbMulCoord_box a0 b0 a1 b1 a2 b2 copp 1 1
      (boxMulMu12_spec h0 h1 h2 ca pa q la ra hlar hraq hpa1 hya hpa
        (boxMulMu12_spec h0 h1 h2 cc pc q lc rc hlcr hrcq hpc1 hyc hpc
          (fun _ => gbOne_boxD a0 b0 a1 b1 a2 b2))) h
    refine ⟨r0.1, ?_⟩; rw [r0.2, h1o]; ring
  let j144 := if Nat.ble pa 1 && Nat.ble pc 1 then
      gbAdd muAC (boxMulCov ca cc copp tk q l0 r0 l1 r1 l2 r2 la ra lc rc
        (boxMulGam12 cc pc q lc rc (boxMulGam12 ca pa q la ra gbOne)))
    else muAC
  have hj144 : j144.ok = true → ValidBoxD D221 j144.cap j144.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 D221 j144.g =
        144 * (q : ℝ) ^ 4 * JVal (pieceSign pa) (pieceSign pc) ya yc (tExpr tk y0 y1 y2) := by
    intro h
    dsimp only [j144] at h ⊢
    cases hcond : (Nat.ble pa 1 && Nat.ble pc 1)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hv, he⟩ := hmuAC h
      refine ⟨hv, ?_⟩; rw [he]; unfold JVal
      have hgz : gammaVal (pieceSign pa) ya * gammaVal (pieceSign pc) yc = 0 := by
        cases h1' : Nat.ble pa 1
        · have hgt : ¬ pa ≤ 1 := by
            intro hle; have := Nat.ble_eq_true_of_le hle; rw [h1'] at this
            exact Bool.noConfusion this
          rw [gamma_zero_of_gt1 hgt hpa, zero_mul]
        · rw [h1', Bool.true_and] at hcond
          have hgt : ¬ pc ≤ 1 := by
            intro hle; have := Nat.ble_eq_true_of_le hle; rw [hcond] at this
            exact Bool.noConfusion this
          rw [gamma_zero_of_gt1 hgt hpc, mul_zero]
      rw [hgz]; ring
    · simp only [hcond, ↓reduceIte] at h ⊢
      let cov := boxMulCov ca cc copp tk q l0 r0 l1 r1 l2 r2 la ra lc rc
        (boxMulGam12 cc pc q lc rc (boxMulGam12 ca pa q la ra gbOne))
      have hcov : cov.ok = true → ValidBoxD D221 cov.cap cov.g ∧
          evalBoxD a0 b0 a1 b1 a2 b2 D221 cov.g =
            144 * (q : ℝ) ^ 4 * (gammaVal (pieceSign pa) ya * gammaVal (pieceSign pc) yc *
              (tExpr tk y0 y1 y2 - ya * yc)) := by
        intro hc
        have r0 := boxMulCov_spec h0 h1 h2 ca cc copp hperm tk q l0 r0 l1 r1 l2 r2 la ra lc rc
          hy0 hy1 hy2 hya hyc
          (boxMulGam12_spec h0 h1 h2 cc pc q lc rc hlcr hpc1 hyc hpc
            (boxMulGam12_spec h0 h1 h2 ca pa q la ra hlar hpa1 hya hpa
              (fun _ => gbOne_boxD a0 b0 a1 b1 a2 b2))) hc
        rw [hd_gac] at r0
        exact ⟨r0.1, by rw [r0.2]; ring⟩
      obtain ⟨hv, he⟩ := gbAdd_boxD a0 b0 a1 b1 a2 b2 hmuAC hcov h
      exact ⟨hv, by rw [he]; unfold JVal; ring⟩
  let ma := gbScale (12 * q * q) (gbMulCoord copp 1 1
    (gbBoxLiftC cc 2 (boxMulMu12 ca pa q la ra gbOne)))
  let mc := gbScale (12 * q * q) (gbMulCoord copp 1 1
    (gbBoxLiftC ca 2 (boxMulMu12 cc pc q lc rc gbOne)))
  let ms144 := gbAdd ma mc
  have hms144 : ms144.ok = true → ValidBoxD D221 ms144.cap ms144.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 D221 ms144.g =
        144 * (q : ℝ) ^ 4 * (muVal (pieceSign pa) ya + muVal (pieceSign pc) yc) := by
    intro h
    have hma : ma.ok = true → ValidBoxD D221 ma.cap ma.g ∧
        evalBoxD a0 b0 a1 b1 a2 b2 D221 ma.g = 144 * (q : ℝ) ^ 4 * muVal (pieceSign pa) ya := by
      intro hm
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 (12 * q * q)
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 copp 1 1
          (gbBoxLiftC_box h0 h1 h2 cc 2
            (boxMulMu12_spec h0 h1 h2 ca pa q la ra hlar hraq hpa1 hya hpa
              (fun _ => gbOne_boxD a0 b0 a1 b1 a2 b2)))) hm
      rw [hd_ma] at r0
      refine ⟨r0.1, ?_⟩; rw [r0.2, h1o]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have hmc : mc.ok = true → ValidBoxD D221 mc.cap mc.g ∧
        evalBoxD a0 b0 a1 b1 a2 b2 D221 mc.g = 144 * (q : ℝ) ^ 4 * muVal (pieceSign pc) yc := by
      intro hm
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 (12 * q * q)
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 copp 1 1
          (gbBoxLiftC_box h0 h1 h2 ca 2
            (boxMulMu12_spec h0 h1 h2 cc pc q lc rc hlcr hrcq hpc1 hyc hpc
              (fun _ => gbOne_boxD a0 b0 a1 b1 a2 b2)))) hm
      refine ⟨r0.1, ?_⟩; rw [r0.2, h1o]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    obtain ⟨hv, he⟩ := gbAdd_boxD a0 b0 a1 b1 a2 b2 hma hmc h
    exact ⟨hv, by rw [he]; ring⟩
  let relCore := gbSub ms144 j144
  have hrc : relCore.ok = true → ValidBoxD D221 relCore.cap relCore.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 D221 relCore.g = 144 * (q : ℝ) ^ 4 *
        (muVal (pieceSign pa) ya + muVal (pieceSign pc) yc -
          JVal (pieceSign pa) (pieceSign pc) ya yc (tExpr tk y0 y1 y2)) := by
    intro h
    obtain ⟨hv, he⟩ := gbSub_boxD a0 b0 a1 b1 a2 b2 hms144 hj144 h
    exact ⟨hv, by rw [he]; ring⟩
  let bn := if Nat.ble popp 2 then
      gbScale 5546 (gbMulCoord copp (q - lo) (q - ro) (gbMulCoord copp (q - lo) (q - ro) relCore))
    else
      gbScale 2773
        (gbMulCoord copp lo ro (gbMulCoord copp (3 * q - 2 * lo) (3 * q - 2 * ro) relCore))
  have hbn : bn.ok = true → ValidBoxD D223 bn.cap bn.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 D223 bn.g =
        144 * 1227 * (q : ℝ) ^ 6 * (2 - yopp) *
          relTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc yopp (tExpr tk y0 y1 y2) := by
    intro h
    dsimp only [bn] at h ⊢
    rw [pieceSign_eq_ble2 popp]
    cases hb : Nat.ble popp 2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 2773
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 copp lo ro
          (gbMulCoord_box a0 b0 a1 b1 a2 b2 copp (3 * q - 2 * lo) (3 * q - 2 * ro) hrc)) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hyo, h32o]
      simp only [relTri, budVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
      field_simp [h2opp]
    · simp only [hb, ↓reduceIte] at h ⊢
      have r0 := gbScale_boxD a0 b0 a1 b1 a2 b2 5546
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 copp (q - lo) (q - ro)
          (gbMulCoord_box a0 b0 a1 b1 a2 b2 copp (q - lo) (q - ro) hrc)) h
      refine ⟨r0.1, ?_⟩
      rw [r0.2, hOMo]
      simp only [relTri, budVal, ↓reduceIte, Nat.cast_ofNat]
      field_simp [h2opp]; ring
  let pay144 := if Nat.ble popp 2 then gbSub ms144 (gbScale 2 j144) else j144
  have hpay144 : pay144.ok = true → ValidBoxD D221 pay144.cap pay144.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 D221 pay144.g = 144 * (q : ℝ) ^ 4 *
        payTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc (tExpr tk y0 y1 y2) := by
    intro h
    dsimp only [pay144] at h ⊢
    rw [pieceSign_eq_ble2 popp]
    cases hb : Nat.ble popp 2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hv, he⟩ := hj144 h
      exact ⟨hv, by rw [he]; simp [payTri]⟩
    · simp only [hb, ↓reduceIte] at h ⊢
      obtain ⟨hv, he⟩ := gbSub_boxD a0 b0 a1 b1 a2 b2 hms144
        (gbScale_boxD a0 b0 a1 b1 a2 b2 2 hj144) h
      exact ⟨hv, by rw [he]; simp only [payTri, ↓reduceIte, Nat.cast_ofNat]; ring⟩
  let pay223 := gbBoxLiftC copp 1 (gbMulCoord copp (2 * q - lo) (2 * q - ro) pay144)
  have hpay223 : pay223.ok = true → ValidBoxD D223 pay223.cap pay223.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 D223 pay223.g = 144 * (q : ℝ) ^ 5 * (2 - yopp) *
        payTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc (tExpr tk y0 y1 y2) := by
    intro h
    have r0 := gbBoxLiftC_box h0 h1 h2 copp 1
      (gbMulCoord_box a0 b0 a1 b1 a2 b2 copp (2 * q - lo) (2 * q - ro) hpay144) h
    rw [hd_pay223] at r0
    refine ⟨r0.1, ?_⟩
    rw [r0.2, hTMo]; ring
  let core223 := gbSub bn (gbScale (1227 * q) pay223)
  have hcore223 : core223.ok = true → ValidBoxD D223 core223.cap core223.g ∧
      evalBoxD a0 b0 a1 b1 a2 b2 D223 core223.g = 144 * 1227 * (q : ℝ) ^ 6 * (2 - yopp) *
        (relTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc yopp (tExpr tk y0 y1 y2) -
         payTri (pieceSign pa) (pieceSign pc) (pieceSign popp) ya yc (tExpr tk y0 y1 y2)) := by
    intro h
    obtain ⟨hv, he⟩ := gbSub_boxD a0 b0 a1 b1 a2 b2 hbn
      (gbScale_boxD a0 b0 a1 b1 a2 b2 (1227 * q) hpay223) h
    refine ⟨hv, ?_⟩
    rw [he]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have r0 := gbMulCoord_box a0 b0 a1 b1 a2 b2 ca (2 * q - la) (2 * q - ra)
    (gbMulCoord_box a0 b0 a1 b1 a2 b2 cc (2 * q - lc) (2 * q - rc) hcore223) hok
  rw [hd_d333] at r0
  refine ⟨r0.1, ?_⟩
  rw [r0.2, hTMa, hTMc]; ring

private lemma boxPivotV_spec {a0 b0 a1 b1 a2 b2 y0 y1 y2 ya yc : ℝ}
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 1)
    (ca cc copp : Coord)
    (hperm : ((Deg3.add (unitDeg cc) (unitDeg ca)).add (unitDeg copp)) = ⟨1, 1, 1⟩)
    (pa pc tk q l0 r0 l1 r1 l2 r2 la ra lc rc : Nat)
    (hlar : la ≤ ra) (hraq : ra ≤ q) (hlcr : lc ≤ rc) (hrcq : rc ≤ q)
    (hy0 : (l0 : ℝ) * b0 + (r0 : ℝ) * a0 = (q : ℝ) * y0)
    (hy1 : (l1 : ℝ) * b1 + (r1 : ℝ) * a1 = (q : ℝ) * y1)
    (hy2 : (l2 : ℝ) * b2 + (r2 : ℝ) * a2 = (q : ℝ) * y2)
    (hya : (la : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).2 +
      (ra : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).1 = (q : ℝ) * ya)
    (hyc : (lc : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).2 +
      (rc : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).1 = (q : ℝ) * yc)
    (hok : (boxPivotV ca cc copp pa pc tk q l0 r0 l1 r1 l2 r2 la ra lc rc).ok = true) :
    ValidBoxD ⟨4, 4, 4⟩
      (boxPivotV ca cc copp pa pc tk q l0 r0 l1 r1 l2 r2 la ra lc rc).cap
      (boxPivotV ca cc copp pa pc tk q l0 r0 l1 r1 l2 r2 la ra lc rc).g ∧
    evalBoxD a0 b0 a1 b1 a2 b2 ⟨4, 4, 4⟩
      (boxPivotV ca cc copp pa pc tk q l0 r0 l1 r1 l2 r2 la ra lc rc).g =
      (q : ℝ) ^ 8 * (thetaBase (pieceSign pa) ya * thetaBase (pieceSign pc) yc *
        (tExpr tk y0 y1 y2 - ya * yc)) := by
  have hlaq : la ≤ q := le_trans hlar hraq
  have hlcq : lc ≤ q := le_trans hlcr hrcq
  have hcab_a : (boxAB a0 b0 a1 b1 a2 b2 ca).1 + (boxAB a0 b0 a1 b1 a2 b2 ca).2 = 1 := by
    cases ca <;> simp [boxAB] <;> assumption
  have hcab_c : (boxAB a0 b0 a1 b1 a2 b2 cc).1 + (boxAB a0 b0 a1 b1 a2 b2 cc).2 = 1 := by
    cases cc <;> simp [boxAB] <;> assumption
  have hOMa : ((q - la : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).2 +
      ((q - ra : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 ca).1 = (q : ℝ) * (1 - ya) := by
    rw [cast_sub_nat hlaq, cast_sub_nat hraq]; nlinarith only [hcab_a, hya]
  have hOMc : ((q - lc : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).2 +
      ((q - rc : Nat) : ℝ) * (boxAB a0 b0 a1 b1 a2 b2 cc).1 = (q : ℝ) * (1 - yc) := by
    rw [cast_sub_nat hlcq, cast_sub_nat hrcq]; nlinarith only [hcab_c, hyc]
  have hd_v4 : ((((((((Deg3.add ⟨0, 0, 0⟩ ⟨1, 1, 1⟩).add (unitDeg ca)).add (unitDeg ca)).add
      (unitDeg ca)).add (unitDeg cc)).add (unitDeg cc)).add (unitDeg cc)).add
      (scaleDeg copp 3)) = ⟨4, 4, 4⟩ := by
    cases ca <;> cases cc <;> cases copp <;> simp [Deg3.add, unitDeg, scaleDeg] at hperm ⊢
  unfold boxPivotV at hok ⊢
  cases hpp : (Nat.ble pa 2 && Nat.ble pc 2)
  · simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have htz : thetaBase (pieceSign pa) ya * thetaBase (pieceSign pc) yc = 0 := by
      rw [pieceSign_eq_ble2 pa, pieceSign_eq_ble2 pc]
      cases h1' : Nat.ble pa 2 <;> cases h2' : Nat.ble pc 2 <;> simp [h1', h2'] at hpp <;>
        simp [thetaBase]
    have r0 := gbZero_box a0 b0 a1 b1 a2 b2 4 4 4
    exact ⟨r0.1, by rw [evalBoxD, r0.2, htz]; ring⟩
  · simp only [hpp, ↓reduceIte] at hok ⊢
    obtain ⟨hpa2, hpc2⟩ := bool_and_true hpp
    have rcov := boxMulCov_spec h0 h1 h2 ca cc copp hperm tk q l0 r0 l1 r1 l2 r2 la ra lc rc
      hy0 hy1 hy2 hya hyc (fun _ => gbOne_boxD a0 b0 a1 b1 a2 b2)
    have rva := gbMulCoord_box a0 b0 a1 b1 a2 b2 ca la ra
      (gbMulCoord_box a0 b0 a1 b1 a2 b2 ca (q - la) (q - ra)
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 ca (q - la) (q - ra) rcov))
    have rvac := gbMulCoord_box a0 b0 a1 b1 a2 b2 cc lc rc
      (gbMulCoord_box a0 b0 a1 b1 a2 b2 cc (q - lc) (q - rc)
        (gbMulCoord_box a0 b0 a1 b1 a2 b2 cc (q - lc) (q - rc) rva))
    have r0 := gbBoxLiftC_box h0 h1 h2 copp 3 rvac hok
    rw [hd_v4] at r0
    refine ⟨r0.1, ?_⟩
    rw [r0.2, hya, hOMa, hyc, hOMc, pieceSign_eq_ble2 pa, pieceSign_eq_ble2 pc, hpa2, hpc2]
    simp only [thetaBase, ↓reduceIte]; ring

theorem checkBoxH_sound (p0 p1 p2 tk q l0 r0 l1 r1 l2 r2 : Nat)
    (hcert : checkBoxH p0 p1 p2 tk q l0 r0 l1 r1 l2 r2 = true)
    {y0 y1 y2 : ℝ}
    (hy0l : (l0 : ℝ) / q ≤ y0) (hy0r : y0 ≤ (r0 : ℝ) / q)
    (hy1l : (l1 : ℝ) / q ≤ y1) (hy1r : y1 ≤ (r1 : ℝ) / q)
    (hy2l : (l2 : ℝ) / q ≤ y2) (hy2r : y2 ≤ (r2 : ℝ) / q)
    (hp0 : InPiece p0 y0) (hp1 : InPiece p1 y1) (hp2 : InPiece p2 y2) :
    VTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) ≤
    DTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) := by
  unfold checkBoxH at hcert
  split at hcert
  · simp at hcert
  · rename_i hside0
    have hside : boxSideOk p0 p1 p2 q l0 r0 l1 r1 l2 r2 = true := by simpa using hside0
    unfold boxSideOk at hside
    obtain ⟨hside, hp2_ok⟩ := bool_and_true hside
    obtain ⟨hside, hp1_ok⟩ := bool_and_true hside
    obtain ⟨hside, hp0_ok⟩ := bool_and_true hside
    obtain ⟨hside, hr2q_b⟩ := bool_and_true hside
    obtain ⟨hside, hl2r_b⟩ := bool_and_true hside
    obtain ⟨hside, hr1q_b⟩ := bool_and_true hside
    obtain ⟨hside, hl1r_b⟩ := bool_and_true hside
    obtain ⟨hside, hr0q_b⟩ := bool_and_true hside
    obtain ⟨hq_b, hl0r_b⟩ := bool_and_true hside
    have hq : 0 < q := nat_blt_true hq_b
    have hl0r : l0 ≤ r0 := nat_ble_true hl0r_b
    have hr0q : r0 ≤ q := nat_ble_true hr0q_b
    have hl1r : l1 ≤ r1 := nat_ble_true hl1r_b
    have hr1q : r1 ≤ q := nat_ble_true hr1q_b
    have hl2r : l2 ≤ r2 := nat_ble_true hl2r_b
    have hr2q : r2 ≤ q := nat_ble_true hr2q_b
    have hp0_1 : p0 = 1 → 13 * q ≤ 26 * l0 ∧ 26 * r0 ≤ 25 * q := by
      intro e; subst e
      have h' : Nat.ble (13 * q) (26 * l0) && Nat.ble (26 * r0) (25 * q) = true := by
        simpa using hp0_ok
      obtain ⟨a, b⟩ := bool_and_true h'; exact ⟨nat_ble_true a, nat_ble_true b⟩
    have hp1_1 : p1 = 1 → 13 * q ≤ 26 * l1 ∧ 26 * r1 ≤ 25 * q := by
      intro e; subst e
      have h' : Nat.ble (13 * q) (26 * l1) && Nat.ble (26 * r1) (25 * q) = true := by
        simpa using hp1_ok
      obtain ⟨a, b⟩ := bool_and_true h'; exact ⟨nat_ble_true a, nat_ble_true b⟩
    have hp2_1 : p2 = 1 → 13 * q ≤ 26 * l2 ∧ 26 * r2 ≤ 25 * q := by
      intro e; subst e
      have h' : Nat.ble (13 * q) (26 * l2) && Nat.ble (26 * r2) (25 * q) = true := by
        simpa using hp2_ok
      obtain ⟨a, b⟩ := bool_and_true h'; exact ⟨nat_ble_true a, nat_ble_true b⟩
    obtain ⟨a0, b0, ha0, hb0, hab0, hy0⟩ := exists_ab_of_interval hq hl0r hy0l hy0r
    obtain ⟨a1, b1, ha1, hb1, hab1, hy1⟩ := exists_ab_of_interval hq hl1r hy1l hy1r
    obtain ⟨a2, b2, ha2, hb2, hab2, hy2⟩ := exists_ab_of_interval hq hl2r hy2l hy2r
    have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hy0_le : y0 ≤ 1 := le_trans hy0r ((div_le_one hqp).mpr (Nat.cast_le.mpr hr0q))
    have hy1_le : y1 ≤ 1 := le_trans hy1r ((div_le_one hqp).mpr (Nat.cast_le.mpr hr1q))
    have hy2_le : y2 ≤ 1 := le_trans hy2r ((div_le_one hqp).mpr (Nat.cast_le.mpr hr2q))
    obtain ⟨hok, hchk⟩ := bool_and_true hcert
    unfold boxBuildH at hok hchk
    dsimp only at hok hchk
    have hTM0 : ((2 * q - l0 : Nat) : ℝ) * b0 + ((2 * q - r0 : Nat) : ℝ) * a0 =
        (q : ℝ) * (2 - y0) := by
      rw [cast_sub_nat (by omega : l0 ≤ 2 * q), cast_sub_nat (by omega : r0 ≤ 2 * q)]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hab0, hy0]
    have hTM1 : ((2 * q - l1 : Nat) : ℝ) * b1 + ((2 * q - r1 : Nat) : ℝ) * a1 =
        (q : ℝ) * (2 - y1) := by
      rw [cast_sub_nat (by omega : l1 ≤ 2 * q), cast_sub_nat (by omega : r1 ≤ 2 * q)]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hab1, hy1]
    have hTM2 : ((2 * q - l2 : Nat) : ℝ) * b2 + ((2 * q - r2 : Nat) : ℝ) * a2 =
        (q : ℝ) * (2 - y2) := by
      rw [cast_sub_nat (by omega : l2 ≤ 2 * q), cast_sub_nat (by omega : r2 ≤ 2 * q)]
      simp only [Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hab2, hy2]
    have hd0 := boxPivotD_spec hab0 hab1 hab2 .c1 .c2 .c0 rfl p1 p2 p0 tk q
      l0 r0 l1 r1 l2 r2 l1 r1 l2 r2 l0 r0 hl1r hr1q hl2r hr2q hl0r hr0q hp1_1 hp2_1
      hy0 hy1 hy2 hy1 hy2 hy0 hp1 hp2 hy0_le
    have hd1 := boxPivotD_spec hab0 hab1 hab2 .c2 .c0 .c1 rfl p2 p0 p1 tk q
      l0 r0 l1 r1 l2 r2 l2 r2 l0 r0 l1 r1 hl2r hr2q hl0r hr0q hl1r hr1q hp2_1 hp0_1
      hy0 hy1 hy2 hy2 hy0 hy1 hp2 hp0 hy1_le
    have hd2 := boxPivotD_spec hab0 hab1 hab2 .c0 .c1 .c2 rfl p0 p1 p2 tk q
      l0 r0 l1 r1 l2 r2 l0 r0 l1 r1 l2 r2 hl0r hr0q hl1r hr1q hl2r hr2q hp0_1 hp1_1
      hy0 hy1 hy2 hy0 hy1 hy2 hp0 hp1 hy2_le
    have hd333 := gbAdd_boxD a0 b0 a1 b1 a2 b2 (gbAdd_boxD a0 b0 a1 b1 a2 b2 hd0 hd1) hd2
    have h20 : (0 : ℝ) < 2 - y0 := by linarith only [hy0_le]
    have h21 : (0 : ℝ) < 2 - y1 := by linarith only [hy1_le]
    have h22 : (0 : ℝ) < 2 - y2 := by linarith only [hy2_le]
    cases hV : ((Nat.ble p1 2 && Nat.ble p2 2) ||
        (Nat.ble p2 2 && Nat.ble p0 2) || (Nat.ble p0 2 && Nat.ble p1 2))
    · simp only [hV, Bool.not_false, ↓reduceIte] at hok hchk
      obtain ⟨hv, he⟩ := hd333 hok
      have hnn := checkGrid_box_nonneg ha0 hb0 ha1 hb1 ha2 hb2 (by decide) hv hchk
      change 0 ≤ evalBoxD a0 b0 a1 b1 a2 b2 ⟨3, 3, 3⟩ _ at hnn
      rw [he] at hnn
      have hV0 : VTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2
          (tExpr tk y0 y1 y2) = 0 := by
        unfold VTri
        rw [pieceSign_eq_ble2 p0, pieceSign_eq_ble2 p1, pieceSign_eq_ble2 p2]
        cases b0' : Nat.ble p0 2 <;> cases b1' : Nat.ble p1 2 <;> cases b2' : Nat.ble p2 2 <;>
          simp [b0', b1', b2'] at hV <;> simp [thetaBase]
      have hfac : (0 : ℝ) < 144 * 1227 * (q : ℝ) ^ 8 * ((2 - y0) * (2 - y1) * (2 - y2)) := by
        positivity
      have hident : 144 * 1227 * (q : ℝ) ^ 8 * ((2 - y0) * (2 - y1) * (2 - y2)) *
          (DTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) -
           VTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2)) =
          144 * 1227 * (q : ℝ) ^ 8 * ((2 - y1) * (2 - y2) * (2 - y0)) *
            (relTri (pieceSign p1) (pieceSign p2) (pieceSign p0) y1 y2 y0 (tExpr tk y0 y1 y2) -
             payTri (pieceSign p1) (pieceSign p2) (pieceSign p0) y1 y2 (tExpr tk y0 y1 y2)) +
          144 * 1227 * (q : ℝ) ^ 8 * ((2 - y2) * (2 - y0) * (2 - y1)) *
            (relTri (pieceSign p2) (pieceSign p0) (pieceSign p1) y2 y0 y1 (tExpr tk y0 y1 y2) -
             payTri (pieceSign p2) (pieceSign p0) (pieceSign p1) y2 y0 (tExpr tk y0 y1 y2)) +
          144 * 1227 * (q : ℝ) ^ 8 * ((2 - y0) * (2 - y1) * (2 - y2)) *
            (relTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) -
             payTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 (tExpr tk y0 y1 y2)) := by
        rw [hV0]; unfold DTri; ring
      nlinarith only [hnn, hfac, hident]
    · simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok hchk
      have hd555 := gbScale_boxD a0 b0 a1 b1 a2 b2 (25 * q ^ 3)
        (gbBoxLiftC_box hab0 hab1 hab2 .c0 2
          (gbBoxLiftC_box hab0 hab1 hab2 .c1 2 (gbBoxLiftC_box hab0 hab1 hab2 .c2 2 hd333)))
      have hv0 := boxPivotV_spec hab0 hab1 hab2 .c1 .c2 .c0 rfl p1 p2 tk q
        l0 r0 l1 r1 l2 r2 l1 r1 l2 r2 hl1r hr1q hl2r hr2q hy0 hy1 hy2 hy1 hy2
      have hv1 := boxPivotV_spec hab0 hab1 hab2 .c2 .c0 .c1 rfl p2 p0 tk q
        l0 r0 l1 r1 l2 r2 l2 r2 l0 r0 hl2r hr2q hl0r hr0q hy0 hy1 hy2 hy2 hy0
      have hv2 := boxPivotV_spec hab0 hab1 hab2 .c0 .c1 .c2 rfl p0 p1 tk q
        l0 r0 l1 r1 l2 r2 l0 r0 l1 r1 hl0r hr0q hl1r hr1q hy0 hy1 hy2 hy0 hy1
      have hv444 := gbAdd_boxD a0 b0 a1 b1 a2 b2 (gbAdd_boxD a0 b0 a1 b1 a2 b2 hv0 hv1) hv2
      let v555 := gbScale (144 * 1227 * 2024)
        (gbMul0 (2 * q - l0) (2 * q - r0)
          (gbMul1 (2 * q - l1) (2 * q - r1)
            (gbMul2 (2 * q - l2) (2 * q - r2)
              (gbAdd (gbAdd
                (boxPivotV .c1 .c2 .c0 p1 p2 tk q l0 r0 l1 r1 l2 r2 l1 r1 l2 r2)
                (boxPivotV .c2 .c0 .c1 p2 p0 tk q l0 r0 l1 r1 l2 r2 l2 r2 l0 r0))
                (boxPivotV .c0 .c1 .c2 p0 p1 tk q l0 r0 l1 r1 l2 r2 l0 r0 l1 r1)))))
      have hv555 : v555.ok = true → ValidBoxD ⟨5, 5, 5⟩ v555.cap v555.g ∧
          evalBoxD a0 b0 a1 b1 a2 b2 ⟨5, 5, 5⟩ v555.g =
            144 * 1227 * 2024 * ((q : ℝ) * (2 - y0) * ((q : ℝ) * (2 - y1) * ((q : ℝ) * (2 - y2) *
              ((q : ℝ) ^ 8 * (thetaBase (pieceSign p1) y1 * thetaBase (pieceSign p2) y2 *
                (tExpr tk y0 y1 y2 - y1 * y2)) +
               (q : ℝ) ^ 8 * (thetaBase (pieceSign p2) y2 * thetaBase (pieceSign p0) y0 *
                (tExpr tk y0 y1 y2 - y2 * y0)) +
               (q : ℝ) ^ 8 * (thetaBase (pieceSign p0) y0 * thetaBase (pieceSign p1) y1 *
                (tExpr tk y0 y1 y2 - y0 * y1)))))) := by
        intro h
        have r0 := gbScale_box a0 b0 a1 b1 a2 b2 (144 * 1227 * 2024)
          (gbMul0_box a0 b0 a1 b1 a2 b2 (2 * q - l0) (2 * q - r0)
            (gbMul1_box a0 b0 a1 b1 a2 b2 (2 * q - l1) (2 * q - r1)
              (gbMul2_box a0 b0 a1 b1 a2 b2 (2 * q - l2) (2 * q - r2) hv444))) h
        refine ⟨r0.1, ?_⟩
        change evalBox a0 b0 a1 b1 a2 b2 5 5 5 v555.g = _
        rw [r0.2, hTM0, hTM1, hTM2]; simp only [Nat.cast_mul, Nat.cast_ofNat]
      obtain ⟨hv, he⟩ := gbSub_boxD a0 b0 a1 b1 a2 b2 hd555 hv555 hok
      dsimp only [Deg3.add, scaleDeg] at hv he
      have hnn := checkGrid_box_nonneg ha0 hb0 ha1 hb1 ha2 hb2 (by decide) hv hchk
      change 0 ≤ evalBoxD a0 b0 a1 b1 a2 b2 ⟨5, 5, 5⟩ _ at hnn
      rw [he] at hnn
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnn
      have hfac : (0 : ℝ) <
          144 * 1227 * 25 * (q : ℝ) ^ 11 * ((2 - y0) * (2 - y1) * (2 - y2)) := by
        positivity
      have hident : 144 * 1227 * 25 * (q : ℝ) ^ 11 * ((2 - y0) * (2 - y1) * (2 - y2)) *
          (DTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) -
           VTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2)) =
          25 * (q : ℝ) ^ 3 *
            (144 * 1227 * (q : ℝ) ^ 8 * ((2 - y1) * (2 - y2) * (2 - y0)) *
              (relTri (pieceSign p1) (pieceSign p2) (pieceSign p0) y1 y2 y0 (tExpr tk y0 y1 y2) -
               payTri (pieceSign p1) (pieceSign p2) (pieceSign p0) y1 y2 (tExpr tk y0 y1 y2)) +
             144 * 1227 * (q : ℝ) ^ 8 * ((2 - y2) * (2 - y0) * (2 - y1)) *
              (relTri (pieceSign p2) (pieceSign p0) (pieceSign p1) y2 y0 y1 (tExpr tk y0 y1 y2) -
               payTri (pieceSign p2) (pieceSign p0) (pieceSign p1) y2 y0 (tExpr tk y0 y1 y2)) +
             144 * 1227 * (q : ℝ) ^ 8 * ((2 - y0) * (2 - y1) * (2 - y2)) *
              (relTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 y2 (tExpr tk y0 y1 y2) -
               payTri (pieceSign p0) (pieceSign p1) (pieceSign p2) y0 y1 (tExpr tk y0 y1 y2))) -
          144 * 1227 * 2024 * ((q : ℝ) * (2 - y0) * ((q : ℝ) * (2 - y1) * ((q : ℝ) * (2 - y2) *
            ((q : ℝ) ^ 8 * (thetaBase (pieceSign p1) y1 * thetaBase (pieceSign p2) y2 *
              (tExpr tk y0 y1 y2 - y1 * y2)) +
             (q : ℝ) ^ 8 * (thetaBase (pieceSign p2) y2 * thetaBase (pieceSign p0) y0 *
              (tExpr tk y0 y1 y2 - y2 * y0)) +
             (q : ℝ) ^ 8 * (thetaBase (pieceSign p0) y0 * thetaBase (pieceSign p1) y1 *
              (tExpr tk y0 y1 y2 - y0 * y1)))))) := by
        unfold DTri VTri; ring
      nlinarith only [hnn, hfac, hident]

open Finset
open Boundless.Problems.Curated.ClusterLpGapCorrelationClustering

def symE {n : ℕ} (E : Fin n → Fin n → Bool) (u v : Fin n) : Bool :=
  if u < v then E u v else E v u

private lemma symE_of_lt {n : ℕ} (E : Fin n → Fin n → Bool) {u v : Fin n} (h : u < v) :
    symE E u v = E u v := by
  simp [symE, h]

private lemma symE_comm {n : ℕ} (E : Fin n → Fin n → Bool) {u v : Fin n} (h : u ≠ v) :
    symE E u v = symE E v u := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [symE, hlt, not_lt.mpr (le_of_lt hlt)]
  · simp [symE, hgt, not_lt.mpr (le_of_lt hgt)]

noncomputable def yPair {n : ℕ} (z : Finset (Fin n) → ℝ) (u v : Fin n) : ℝ :=
  ∑ S ∈ univ.filter (fun S => u ∈ S ∧ v ∈ S), z S

noncomputable def yTri {n : ℕ} (z : Finset (Fin n) → ℝ) (u v w : Fin n) : ℝ :=
  ∑ S ∈ univ.filter (fun S => u ∈ S ∧ v ∈ S ∧ w ∈ S), z S

private lemma yPair_comm {n : ℕ} (z : Finset (Fin n) → ℝ) (u v : Fin n) :
    yPair z u v = yPair z v u := by
  unfold yPair
  congr 1; ext S; simp [and_comm]

private lemma yTri_symm12 {n : ℕ} (z : Finset (Fin n) → ℝ) (u v w : Fin n) :
    yTri z u v w = yTri z v u w := by
  unfold yTri; congr 1; ext S; simp [and_left_comm]

private lemma yTri_symm23 {n : ℕ} (z : Finset (Fin n) → ℝ) (u v w : Fin n) :
    yTri z u v w = yTri z u w v := by
  unfold yTri; congr 1; ext S; simp [and_comm]

private lemma yPair_bounds {n : ℕ} {z : Finset (Fin n) → ℝ} (hz : Feasible z) (u v : Fin n) :
    0 ≤ yPair z u v ∧ yPair z u v ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun S _ => hz.1 S)
  · calc
      yPair z u v ≤ ∑ S ∈ univ.filter (fun S => u ∈ S), z S := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro S hS; simp only [mem_filter, mem_univ, true_and] at hS ⊢; exact hS.1
        · intro S _ _; exact hz.1 S
      _ = 1 := hz.2 u

private lemma yTri_nonneg {n : ℕ} {z : Finset (Fin n) → ℝ} (hz : Feasible z) (u v w : Fin n) :
    0 ≤ yTri z u v w :=
  Finset.sum_nonneg (fun S _ => hz.1 S)

private lemma yTri_le_pair12 {n : ℕ} {z : Finset (Fin n) → ℝ} (hz : Feasible z)
    (u v w : Fin n) : yTri z u v w ≤ yPair z u v := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS; simp only [mem_filter, mem_univ, true_and] at hS ⊢; exact ⟨hS.1, hS.2.1⟩
  · intro S _ _; exact hz.1 S

private lemma yTri_ge_sum_sub_one {n : ℕ} {z : Finset (Fin n) → ℝ} (hz : Feasible z)
    (u v w : Fin n) : yPair z u v + yPair z u w - 1 ≤ yTri z u v w := by
  have h1 : ∑ S ∈ univ.filter (fun S => u ∈ S),
      (if v ∈ S then z S else 0) = yPair z u v := by
    rw [Finset.sum_filter]; unfold yPair; rw [Finset.sum_filter]
    congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  have h2 : ∑ S ∈ univ.filter (fun S => u ∈ S),
      (if w ∈ S then z S else 0) = yPair z u w := by
    rw [Finset.sum_filter]; unfold yPair; rw [Finset.sum_filter]
    congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> simp [hu, hw]
  have h3 : ∑ S ∈ univ.filter (fun S => u ∈ S),
      (if v ∈ S ∧ w ∈ S then z S else 0) = yTri z u v w := by
    rw [Finset.sum_filter]; unfold yTri; rw [Finset.sum_filter]
    congr 1; ext S
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hu, hv, hw]
  have hle : ∑ S ∈ univ.filter (fun S => u ∈ S),
      ((if v ∈ S then z S else 0) + (if w ∈ S then z S else 0) -
       (if v ∈ S ∧ w ∈ S then z S else 0)) ≤
      ∑ S ∈ univ.filter (fun S => u ∈ S), z S := by
    apply Finset.sum_le_sum
    intro S _
    have hzs := hz.1 S
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hv, hw, hzs]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3, hz.2 u] at hle
  linarith

private lemma yTri_local_feas {n : ℕ} {z : Finset (Fin n) → ℝ} (hz : Feasible z)
    (u v w : Fin n) :
    max (max 0 (yPair z u v + yPair z u w - 1))
        (max (yPair z u v + yPair z v w - 1) (yPair z u w + yPair z v w - 1)) ≤ yTri z u v w ∧
    yTri z u v w ≤ min (yPair z u v) (min (yPair z u w) (yPair z v w)) := by
  constructor
  · apply max_le
    · exact max_le (yTri_nonneg hz u v w) (yTri_ge_sum_sub_one hz u v w)
    · apply max_le
      · rw [yPair_comm z u v, yTri_symm12 z u v w]; exact yTri_ge_sum_sub_one hz v u w
      · rw [yPair_comm z u w, yPair_comm z v w, yTri_symm23 z u v w, yTri_symm12 z u w v]
        exact yTri_ge_sum_sub_one hz w u v
  · refine le_min (yTri_le_pair12 hz u v w) (le_min ?_ ?_)
    · rw [yTri_symm23 z u v w]; exact yTri_le_pair12 hz u w v
    · rw [yTri_symm12 z u v w, yTri_symm23 z v u w]; exact yTri_le_pair12 hz v w u

private lemma exists_le_of_sum_mul_le {α : Type*} (s : Finset α) (w f : α → ℝ) (C : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hpos : 0 < ∑ a ∈ s, w a)
    (hle : ∑ a ∈ s, w a * f a ≤ (∑ a ∈ s, w a) * C) :
    ∃ a ∈ s, f a ≤ C := by
  by_contra hall
  push Not at hall
  have hgt : (∑ a ∈ s, w a) * C < ∑ a ∈ s, w a * f a := by
    rw [Finset.sum_mul]
    have hex : ∃ a ∈ s, 0 < w a := by
      by_contra hnone
      push Not at hnone
      have hz : ∑ a ∈ s, w a ≤ 0 := Finset.sum_nonpos hnone
      linarith
    obtain ⟨a0, ha0, hwa0⟩ := hex
    apply Finset.sum_lt_sum
    · intro a ha
      have := hw a ha; have := hall a ha; nlinarith
    · exact ⟨a0, ha0, by have := hall a0 ha0; nlinarith⟩
  linarith

def pairsOf {n : ℕ} (W : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (W ×ˢ W).filter (fun p => p.1 < p.2)

def costOn {n : ℕ} (W : Finset (Fin n)) (E : Fin n → Fin n → Bool) (c : Fin n → Fin n) : ℕ :=
  ((pairsOf W).filter (fun p =>
    (E p.1 p.2 = true ∧ c p.1 ≠ c p.2) ∨ (E p.1 p.2 = false ∧ c p.1 = c p.2))).card

noncomputable def kappaSum {n : ℕ} (W : Finset (Fin n)) (E : Fin n → Fin n → Bool)
    (z : Finset (Fin n) → ℝ) : ℝ :=
  ∑ p ∈ pairsOf W, kappaVal (E p.1 p.2) (yPair z p.1 p.2)

noncomputable def budSum {n : ℕ} (W : Finset (Fin n)) (E : Fin n → Fin n → Bool)
    (z : Finset (Fin n) → ℝ) : ℝ :=
  ∑ p ∈ pairsOf W, budVal (E p.1 p.2) (yPair z p.1 p.2)

private lemma costOn_univ {n : ℕ} (E : Fin n → Fin n → Bool) (c : Fin n → Fin n) :
    costOn univ E c = cost E c := by
  unfold costOn pairsOf cost
  congr 1; ext p; simp

private lemma costOn_split {n : ℕ} (W C : Finset (Fin n))
    (E : Fin n → Fin n → Bool) (cRest : Fin n → Fin n) (rep : Fin n)
    (hrep : rep ∈ C) (hcRest : ∀ v ∈ W \ C, cRest v ∈ W \ C) :
    let c' : Fin n → Fin n := fun v => if v ∈ C then rep else cRest v
    (costOn W E c' : ℝ) =
      (∑ p ∈ pairsOf W,
        if p.1 ∈ C ∨ p.2 ∈ C then
          if E p.1 p.2 then (if p.1 ∈ C ∧ p.2 ∈ C then (0 : ℝ) else 1)
          else (if p.1 ∈ C ∧ p.2 ∈ C then (1 : ℝ) else 0)
        else 0) + (costOn (W \ C) E cRest : ℝ) := by
  intro c'
  have hcast : ∀ (S : Finset (Fin n × Fin n)) (P : Fin n × Fin n → Prop) [DecidablePred P],
      ((S.filter P).card : ℝ) = ∑ p ∈ S, if P p then (1 : ℝ) else 0 := by
    intro S P _
    rw [Finset.sum_boole]
  unfold costOn
  rw [hcast, hcast]
  have hsub : pairsOf (W \ C) ⊆ pairsOf W := by
    intro p hp
    simp only [pairsOf, mem_filter, mem_product, mem_sdiff] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2⟩
  have hdisj : ∑ p ∈ pairsOf W, (if (E p.1 p.2 = true ∧ c' p.1 ≠ c' p.2) ∨
        (E p.1 p.2 = false ∧ c' p.1 = c' p.2) then (1 : ℝ) else 0) =
      (∑ p ∈ pairsOf W, if p.1 ∈ C ∨ p.2 ∈ C then
        (if (E p.1 p.2 = true ∧ c' p.1 ≠ c' p.2) ∨ (E p.1 p.2 = false ∧ c' p.1 = c' p.2)
         then (1 : ℝ) else 0) else 0) +
      (∑ p ∈ pairsOf W, if ¬(p.1 ∈ C ∨ p.2 ∈ C) then
        (if (E p.1 p.2 = true ∧ c' p.1 ≠ c' p.2) ∨ (E p.1 p.2 = false ∧ c' p.1 = c' p.2)
         then (1 : ℝ) else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _; by_cases h : p.1 ∈ C ∨ p.2 ∈ C <;> simp [h]
  rw [hdisj]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [pairsOf, mem_filter, mem_product] at hp
    by_cases h1 : p.1 ∈ C <;> by_cases h2 : p.2 ∈ C
    · have heq : c' p.1 = c' p.2 := by simp [c', h1, h2]
      cases hE : E p.1 p.2 <;> simp [h1, h2, heq]
    · have hne : c' p.1 ≠ c' p.2 := by
        simp only [c', h1, ↓reduceIte, h2]
        have hmem := hcRest p.2 (mem_sdiff.mpr ⟨hp.1.2, h2⟩)
        intro heq; rw [← heq] at hmem; exact (mem_sdiff.mp hmem).2 hrep
      cases hE : E p.1 p.2 <;> simp [h1, h2, hne]
    · have hne : c' p.1 ≠ c' p.2 := by
        simp only [c', h1, ↓reduceIte, h2]
        have hmem := hcRest p.1 (mem_sdiff.mpr ⟨hp.1.1, h1⟩)
        intro heq; rw [heq] at hmem; exact (mem_sdiff.mp hmem).2 hrep
      cases hE : E p.1 p.2 <;> simp [h1, h2, hne]
    · simp [h1, h2]
  · rw [← Finset.sum_filter]
    have hfilt : (pairsOf W).filter (fun p => ¬(p.1 ∈ C ∨ p.2 ∈ C)) = pairsOf (W \ C) := by
      ext p; simp only [pairsOf, mem_filter, mem_product, mem_sdiff, not_or]; tauto
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [pairsOf, mem_filter, mem_product, mem_sdiff] at hp
    simp [c', hp.1.1.2, hp.1.2.2]

private lemma sum_split_undecided {n : ℕ} (W C : Finset (Fin n)) (f : Fin n × Fin n → ℝ) :
    (∑ p ∈ pairsOf W, if p.1 ∈ C ∨ p.2 ∈ C then f p else 0) +
    (∑ p ∈ pairsOf (W \ C), f p) = ∑ p ∈ pairsOf W, f p := by
  have h1 : ∑ p ∈ pairsOf (W \ C), f p =
      ∑ p ∈ pairsOf W, if ¬(p.1 ∈ C ∨ p.2 ∈ C) then f p else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext p; simp only [pairsOf, mem_filter, mem_product, mem_sdiff, not_or]; tauto
  rw [h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _; by_cases h : p.1 ∈ C ∨ p.2 ∈ C <;> simp [h]

private lemma cluster_rounding_exists {n : ℕ} (E : Fin n → Fin n → Bool)
    (z : Finset (Fin n) → ℝ) (hz : Feasible z) :
    ∀ k (W : Finset (Fin n)), W.card ≤ k →
      ∃ c : Fin n → Fin n, (∀ v ∈ W, c v ∈ W) ∧ (costOn W E c : ℝ) ≤ kappaSum W E z := by
  intro k
  induction k with
  | zero =>
    intro W hW
    have hWe : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    subst hWe
    refine ⟨id, fun _ hv => absurd hv (notMem_empty _), ?_⟩
    simp [costOn, kappaSum, pairsOf]
  | succ k ih =>
    intro W hW
    by_cases hWe : W = ∅
    · subst hWe
      refine ⟨id, fun _ hv => absurd hv (notMem_empty _), ?_⟩
      simp [costOn, kappaSum, pairsOf]
    · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hWe
      let MW : Finset (Finset (Fin n)) := univ.filter (fun S => (S ∩ W).Nonempty)
      have hMW_pos : 0 < ∑ S ∈ MW, z S := by
        have h1 : (1 : ℝ) = ∑ S ∈ univ.filter (fun S => v0 ∈ S), z S := (hz.2 v0).symm
        have hle : ∑ S ∈ univ.filter (fun S => v0 ∈ S), z S ≤ ∑ S ∈ MW, z S := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro S hS
            simp only [MW, mem_filter, mem_univ, true_and] at hS ⊢
            exact ⟨v0, mem_inter.mpr ⟨hS, hv0⟩⟩
          · intro S _ _; exact hz.1 S
        linarith
      have hsub_ih : ∀ S ∈ MW, ∃ c : Fin n → Fin n,
          (∀ v ∈ W \ (S ∩ W), c v ∈ W \ (S ∩ W)) ∧
          (costOn (W \ (S ∩ W)) E c : ℝ) ≤ kappaSum (W \ (S ∩ W)) E z := by
        intro S hS
        have hne : (S ∩ W).Nonempty := (mem_filter.mp hS).2
        have hlt : (W \ (S ∩ W)).card < W.card := by
          obtain ⟨u, hu⟩ := hne
          have huW : u ∈ W := (mem_inter.mp hu).2
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨sdiff_subset, ?_⟩
          intro heq
          have : u ∈ W \ (S ∩ W) := heq.symm ▸ huW
          exact (mem_sdiff.mp this).2 hu
        exact ih (W \ (S ∩ W)) (by omega)
      choose cRest hcRest_mem hcRest_cost using hsub_ih
      have hrep_ex : ∀ S ∈ MW, ∃ u, u ∈ S ∩ W := fun S hS => (mem_filter.mp hS).2
      choose rep hrep using hrep_ex
      let cCand : (S : Finset (Fin n)) → S ∈ MW → (Fin n → Fin n) :=
        fun S hS v => if v ∈ S ∩ W then rep S hS else cRest S hS v
      let fCand : Finset (Fin n) → ℝ := fun S =>
        if hS : S ∈ MW then (costOn W E (cCand S hS) : ℝ) else 0
      have havg : ∑ S ∈ MW, z S * fCand S ≤ (∑ S ∈ MW, z S) * kappaSum W E z := by
        have hstep : ∀ S ∈ MW, z S * fCand S ≤
            z S * ((∑ p ∈ pairsOf W,
              if p.1 ∈ S ∨ p.2 ∈ S then
                if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
                else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)
              else 0) + kappaSum (W \ (S ∩ W)) E z) := by
          intro S hS
          have hzs := hz.1 S
          have hfc : fCand S = (costOn W E (cCand S hS) : ℝ) := dite_eq_left hS
          rw [hfc]
          have hsp := costOn_split W (S ∩ W) E (cRest S hS)
            (rep S hS) (hrep S hS) (hcRest_mem S hS)
          have hsum_eq : (∑ p ∈ pairsOf W,
              if p.1 ∈ S ∩ W ∨ p.2 ∈ S ∩ W then
                if E p.1 p.2 then (if p.1 ∈ S ∩ W ∧ p.2 ∈ S ∩ W then (0 : ℝ) else 1)
                else (if p.1 ∈ S ∩ W ∧ p.2 ∈ S ∩ W then (1 : ℝ) else 0)
              else 0) =
              (∑ p ∈ pairsOf W,
              if p.1 ∈ S ∨ p.2 ∈ S then
                if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
                else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)
              else 0) := by
            apply Finset.sum_congr rfl
            intro p hp
            simp only [pairsOf, mem_filter, mem_product] at hp
            simp [hp.1.1, hp.1.2]
          have hcost_le : (costOn W E (cCand S hS) : ℝ) ≤
              (∑ p ∈ pairsOf W,
                if p.1 ∈ S ∨ p.2 ∈ S then
                  if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
                  else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)
                else 0) + kappaSum (W \ (S ∩ W)) E z := by
            have := hcRest_cost S hS
            dsimp only [cCand]
            rw [hsp, hsum_eq]
            linarith
          exact mul_le_mul_of_nonneg_left hcost_le hzs
        have hsum_le := Finset.sum_le_sum hstep
        have hrhs : ∑ S ∈ MW, z S * ((∑ p ∈ pairsOf W,
            if p.1 ∈ S ∨ p.2 ∈ S then
              if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
              else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)
            else 0) + kappaSum (W \ (S ∩ W)) E z) = (∑ S ∈ MW, z S) * kappaSum W E z := by
          have hdiff : ∀ S ∈ MW,
              (∑ p ∈ pairsOf W,
                if p.1 ∈ S ∨ p.2 ∈ S then
                  if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
                  else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)
                else 0) + kappaSum (W \ (S ∩ W)) E z =
              kappaSum W E z + ∑ p ∈ pairsOf W,
                if p.1 ∈ S ∨ p.2 ∈ S then
                  (if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
                   else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)) -
                  kappaVal (E p.1 p.2) (yPair z p.1 p.2)
                else 0 := by
            intro S _
            have hks := sum_split_undecided W (S ∩ W)
              (fun p => kappaVal (E p.1 p.2) (yPair z p.1 p.2))
            have hks' : (∑ p ∈ pairsOf W, if p.1 ∈ S ∨ p.2 ∈ S then
                kappaVal (E p.1 p.2) (yPair z p.1 p.2) else 0) +
                kappaSum (W \ (S ∩ W)) E z = kappaSum W E z := by
              unfold kappaSum
              rw [← hks]
              congr 1
              apply Finset.sum_congr rfl
              intro p hp
              simp only [pairsOf, mem_filter, mem_product] at hp
              simp [hp.1.1, hp.1.2]
            have hsub : (∑ p ∈ pairsOf W,
                if p.1 ∈ S ∨ p.2 ∈ S then
                  (if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
                   else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)) -
                  kappaVal (E p.1 p.2) (yPair z p.1 p.2)
                else 0) =
                (∑ p ∈ pairsOf W,
                  if p.1 ∈ S ∨ p.2 ∈ S then
                    if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
                    else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)
                  else 0) -
                (∑ p ∈ pairsOf W, if p.1 ∈ S ∨ p.2 ∈ S then
                  kappaVal (E p.1 p.2) (yPair z p.1 p.2) else 0) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro p _; by_cases h : p.1 ∈ S ∨ p.2 ∈ S <;> simp [h]
            linarith
          rw [Finset.sum_congr rfl (fun S hS => by rw [hdiff S hS, mul_add])]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          have hzero : ∑ S ∈ MW, z S * ∑ p ∈ pairsOf W,
              (if p.1 ∈ S ∨ p.2 ∈ S then
                (if E p.1 p.2 then (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1)
                 else (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0)) -
                kappaVal (E p.1 p.2) (yPair z p.1 p.2)
              else 0) = 0 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_eq_zero
            intro p hp
            simp only [pairsOf, mem_filter, mem_product] at hp
            have hsum_u : ∑ S ∈ MW, (if p.1 ∈ S then z S else 0) = 1 := by
              rw [← hz.2 p.1]
              unfold MW
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro S _
              by_cases h1 : p.1 ∈ S
              · have hne : (S ∩ W).Nonempty := ⟨p.1, mem_inter.mpr ⟨h1, hp.1.1⟩⟩
                simp [h1, hne]
              · simp [h1]
            have hsum_v : ∑ S ∈ MW, (if p.2 ∈ S then z S else 0) = 1 := by
              rw [← hz.2 p.2]
              unfold MW
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro S _
              by_cases h2 : p.2 ∈ S
              · have hne : (S ∩ W).Nonempty := ⟨p.2, mem_inter.mpr ⟨h2, hp.1.2⟩⟩
                simp [h2, hne]
              · simp [h2]
            have hsum_uv : ∑ S ∈ MW, (if p.1 ∈ S ∧ p.2 ∈ S then z S else 0) = yPair z p.1 p.2 := by
              unfold MW yPair
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro S _
              by_cases h12 : p.1 ∈ S ∧ p.2 ∈ S
              · have hne : (S ∩ W).Nonempty := ⟨p.1, mem_inter.mpr ⟨h12.1, hp.1.1⟩⟩
                simp [h12, hne]
              · simp [h12]
            have hy1 := (yPair_bounds hz p.1 p.2).2
            have h2y : (2 : ℝ) - yPair z p.1 p.2 ≠ 0 := by linarith
            cases hE : E p.1 p.2
            · have hpt : ∀ S, z S * (if p.1 ∈ S ∨ p.2 ∈ S then
                  (if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℝ) else 0) -
                    kappaVal false (yPair z p.1 p.2) else 0) =
                  (if p.1 ∈ S ∧ p.2 ∈ S then z S else 0) -
                  kappaVal false (yPair z p.1 p.2) *
                    ((if p.1 ∈ S then z S else 0) + (if p.2 ∈ S then z S else 0) -
                     (if p.1 ∈ S ∧ p.2 ∈ S then z S else 0)) := by
                intro S
                by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2] <;> ring
              simp only [Bool.false_eq_true, ↓reduceIte]
              simp_rw [hpt]
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
                  Finset.sum_add_distrib, hsum_u, hsum_v, hsum_uv]
              simp [kappaVal]
              field_simp [h2y]; ring
            · have hpt : ∀ S, z S * (if p.1 ∈ S ∨ p.2 ∈ S then
                  (if p.1 ∈ S ∧ p.2 ∈ S then (0 : ℝ) else 1) -
                    kappaVal true (yPair z p.1 p.2) else 0) =
                  ((if p.1 ∈ S then z S else 0) + (if p.2 ∈ S then z S else 0) -
                   2 * (if p.1 ∈ S ∧ p.2 ∈ S then z S else 0)) -
                  kappaVal true (yPair z p.1 p.2) *
                    ((if p.1 ∈ S then z S else 0) + (if p.2 ∈ S then z S else 0) -
                     (if p.1 ∈ S ∧ p.2 ∈ S then z S else 0)) := by
                intro S
                by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2] <;> ring
              simp only [↓reduceIte]
              simp_rw [hpt]
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
                  Finset.sum_add_distrib, hsum_u, hsum_v, hsum_uv]
              simp [kappaVal]
              field_simp [h2y]; ring
          rw [hzero, add_zero]
        linarith
      obtain ⟨S0, hS0, hle0⟩ := exists_le_of_sum_mul_le MW z fCand (kappaSum W E z)
        (fun S _ => hz.1 S) hMW_pos havg
      refine ⟨cCand S0 hS0, ?_, ?_⟩
      · intro v hv
        dsimp only [cCand]
        split
        · exact (mem_inter.mp (hrep S0 hS0)).2
        · rename_i hnot
          exact (mem_sdiff.mp (hcRest_mem S0 hS0 v (mem_sdiff.mpr ⟨hv, hnot⟩))).1
      · simpa [fCand, hS0] using hle0

noncomputable def prodWt {n : ℕ} (U : Finset (Fin n)) (p : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  (∏ v ∈ A, p v) * (∏ v ∈ U \ A, (1 - p v))

private lemma real_prod_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (hf a (mem_insert_self a s))
      (ih (fun x hx => hf x (mem_insert_of_mem hx)))

private lemma prodWt_nonneg {n : ℕ} (U : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ v ∈ U, 0 ≤ p v ∧ p v ≤ 1) {A : Finset (Fin n)} (hA : A ⊆ U) :
    0 ≤ prodWt U p A := by
  unfold prodWt
  apply mul_nonneg
  · exact real_prod_nonneg A p (fun v hv => (hp v (hA hv)).1)
  · exact real_prod_nonneg (U \ A) (fun v => 1 - p v)
      (fun v hv => by linarith [(hp v (mem_sdiff.mp hv).1).2])

private lemma sum_prodWt {n : ℕ} (p : Fin n → ℝ) :
    ∀ (U : Finset (Fin n)), ∑ A ∈ U.powerset, prodWt U p A = 1 := by
  intro U
  induction U using Finset.induction_on with
  | empty => simp [prodWt]
  | @insert a s ha ih =>
    have hpow : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) :=
      Finset.powerset_insert s a
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro B hB1 hB2
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB2
      exact ha (Finset.mem_powerset.mp hB1 (mem_insert_self a C))
    rw [hpow, Finset.sum_union hdisj]
    have h1 : ∑ A ∈ s.powerset, prodWt (insert a s) p A =
        (1 - p a) * ∑ A ∈ s.powerset, prodWt s p A := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have hsdiff : insert a s \ A = insert a (s \ A) := by
        ext x; simp only [mem_sdiff, mem_insert]; constructor
        · rintro ⟨rfl | hxs, hxA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxs, hxA⟩
        · rintro (rfl | ⟨hxs, hxA⟩)
          · exact ⟨Or.inl rfl, haA⟩
          · exact ⟨Or.inr hxs, hxA⟩
      have ha_ns : a ∉ s \ A := fun h => ha (mem_sdiff.mp h).1
      unfold prodWt
      rw [hsdiff, Finset.prod_insert ha_ns]; ring
    have h2 : ∑ A ∈ s.powerset.image (insert a), prodWt (insert a s) p A =
        p a * ∑ A ∈ s.powerset, prodWt s p A := by
      rw [Finset.sum_image (by
        intro A hA B hB heq
        have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [mem_insert] at hx
        by_cases hxa : x = a
        · subst hxa; simp [haA, haB]
        · simpa [hxa] using hx)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have hsdiff : insert a s \ insert a A = s \ A := by
        ext x; simp only [mem_sdiff, mem_insert]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa]
      unfold prodWt
      rw [Finset.prod_insert haA, hsdiff]; ring
    rw [h1, h2, ih]; ring

private lemma sum_prodWt_subset {n : ℕ} (U K : Finset (Fin n)) (hKU : K ⊆ U) (p : Fin n → ℝ) :
    ∑ A ∈ U.powerset, (if K ⊆ A then prodWt U p A else 0) = ∏ v ∈ K, p v := by
  rw [← Finset.sum_filter]
  have hbij : U.powerset.filter (fun A => K ⊆ A) = (U \ K).powerset.image (fun B => K ∪ B) := by
    ext A
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hAU, hKA⟩
      refine ⟨A \ K, ?_, ?_⟩
      · intro x hx; exact mem_sdiff.mpr ⟨hAU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      · exact Finset.union_sdiff_of_subset hKA
    · rintro ⟨B, hBUK, rfl⟩
      refine ⟨Finset.union_subset hKU (Subset.trans hBUK sdiff_subset), subset_union_left⟩
  rw [hbij, Finset.sum_image (by
    intro B1 hB1 B2 hB2 heq
    have hd1 : Disjoint K B1 := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hB1)
    have hd2 : Disjoint K B2 := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hB2)
    ext x
    have hx := Finset.ext_iff.mp heq x
    simp only [mem_union] at hx
    by_cases hxK : x ∈ K
    · have h1 : x ∉ B1 := Finset.disjoint_left.mp hd1 hxK
      have h2 : x ∉ B2 := Finset.disjoint_left.mp hd2 hxK
      simp [h1, h2]
    · simpa [hxK] using hx)]
  have hfac : ∀ B ∈ (U \ K).powerset, prodWt U p (K ∪ B) = (∏ v ∈ K, p v) * prodWt (U \ K) p B := by
    intro B hB
    have hBUK : B ⊆ U \ K := mem_powerset.mp hB
    have hdisj : Disjoint K B := disjoint_sdiff_self_right.mono_right hBUK
    have hsdiff : U \ (K ∪ B) = (U \ K) \ B := by
      ext x; simp only [mem_sdiff, mem_union]; tauto
    unfold prodWt
    rw [Finset.prod_union hdisj, hsdiff]; ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_prodWt, mul_one]

private lemma sum_prodWt_mem {n : ℕ} (U : Finset (Fin n)) (p : Fin n → ℝ)
    {v : Fin n} (hv : v ∈ U) :
    ∑ A ∈ U.powerset, (if v ∈ A then prodWt U p A else 0) = p v := by
  have h := sum_prodWt_subset U {v} (singleton_subset_iff.mpr hv) p
  simpa using h

private lemma sum_prodWt_mem2 {n : ℕ} (U : Finset (Fin n)) (p : Fin n → ℝ)
    {v w : Fin n} (hv : v ∈ U) (hw : w ∈ U) (hvw : v ≠ w) :
    ∑ A ∈ U.powerset, (if v ∈ A ∧ w ∈ A then prodWt U p A else 0) = p v * p w := by
  have h := sum_prodWt_subset U {v, w} (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption) p
  have heq : ∀ A : Finset (Fin n), ({v, w} ⊆ A) ↔ (v ∈ A ∧ w ∈ A) := by
    intro A; simp [insert_subset_iff]
  simp_rw [heq] at h
  rw [Finset.prod_pair hvw] at h
  exact h

noncomputable def coinP {n : ℕ} (E : Fin n → Fin n → Bool) (z : Finset (Fin n) → ℝ)
    (u : Fin n) (S : Finset (Fin n)) (v : Fin n) : ℝ :=
  muVal (symE E u v) (yPair z u v) +
  gammaVal (symE E u v) (yPair z u v) * ((if v ∈ S then (1 : ℝ) else 0) - yPair z u v)

private lemma coinP_bounds {n : ℕ} (E : Fin n → Fin n → Bool) (z : Finset (Fin n) → ℝ)
    (hz : Feasible z) (u : Fin n) (S : Finset (Fin n)) (v : Fin n) :
    0 ≤ coinP E z u S v ∧ coinP E z u S v ≤ 1 := by
  have hy := yPair_bounds hz u v
  unfold coinP
  have h := coin_bounds (symE E u v) hy.1 hy.2 (decide (v ∈ S))
  by_cases hv : v ∈ S <;> simpa [hv] using h

private lemma sum_z_coinP {n : ℕ} (E : Fin n → Fin n → Bool) (z : Finset (Fin n) → ℝ)
    (hz : Feasible z) (u v : Fin n) :
    ∑ S ∈ univ.filter (fun S => u ∈ S), z S * coinP E z u S v =
    muVal (symE E u v) (yPair z u v) := by
  unfold coinP
  have h1 : ∑ S ∈ univ.filter (fun S => u ∈ S),
      z S * ((if v ∈ S then (1 : ℝ) else 0) - yPair z u v) = 0 := by
    have hsplit : ∀ S, z S * ((if v ∈ S then (1 : ℝ) else 0) - yPair z u v) =
        (if v ∈ S then z S else 0) - yPair z u v * z S := by
      intro S; by_cases hv : v ∈ S <;> simp [hv] <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz.2 u]
    have h2 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if v ∈ S then z S else 0) = yPair z u v := by
      rw [Finset.sum_filter]; unfold yPair; rw [Finset.sum_filter]
      congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    rw [h2]; ring
  have hpt : ∀ S, z S * (muVal (symE E u v) (yPair z u v) +
      gammaVal (symE E u v) (yPair z u v) * ((if v ∈ S then (1 : ℝ) else 0) - yPair z u v)) =
      muVal (symE E u v) (yPair z u v) * z S +
      gammaVal (symE E u v) (yPair z u v) *
        (z S * ((if v ∈ S then (1 : ℝ) else 0) - yPair z u v)) := by
    intro S; ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz.2 u, h1]; ring

private lemma sum_z_coinP_mul {n : ℕ} (E : Fin n → Fin n → Bool) (z : Finset (Fin n) → ℝ)
    (hz : Feasible z) (u v w : Fin n) :
    ∑ S ∈ univ.filter (fun S => u ∈ S), z S * (coinP E z u S v * coinP E z u S w) =
    JVal (symE E u v) (symE E u w) (yPair z u v) (yPair z u w) (yTri z u v w) := by
  let mv := muVal (symE E u v) (yPair z u v)
  let mw := muVal (symE E u w) (yPair z u w)
  let gv := gammaVal (symE E u v) (yPair z u v)
  let gw := gammaVal (symE E u w) (yPair z u w)
  let yv := yPair z u v
  let yw := yPair z u w
  have hAv : ∑ S ∈ univ.filter (fun S => u ∈ S),
      z S * ((if v ∈ S then (1 : ℝ) else 0) - yv) = 0 := by
    have hs : ∀ S, z S * ((if v ∈ S then (1 : ℝ) else 0) - yv) =
        (if v ∈ S then z S else 0) - yv * z S := by
      intro S; by_cases hv : v ∈ S <;> simp [hv] <;> ring
    simp_rw [hs]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz.2 u]
    have h2 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if v ∈ S then z S else 0) = yv := by
      rw [Finset.sum_filter]; unfold yv yPair; rw [Finset.sum_filter]
      congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    rw [h2]; ring
  have hAw : ∑ S ∈ univ.filter (fun S => u ∈ S),
      z S * ((if w ∈ S then (1 : ℝ) else 0) - yw) = 0 := by
    have hs : ∀ S, z S * ((if w ∈ S then (1 : ℝ) else 0) - yw) =
        (if w ∈ S then z S else 0) - yw * z S := by
      intro S; by_cases hw : w ∈ S <;> simp [hw] <;> ring
    simp_rw [hs]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz.2 u]
    have h2 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if w ∈ S then z S else 0) = yw := by
      rw [Finset.sum_filter]; unfold yw yPair; rw [Finset.sum_filter]
      congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> simp [hu, hw]
    rw [h2]; ring
  have hAvw : ∑ S ∈ univ.filter (fun S => u ∈ S),
      z S * (((if v ∈ S then (1 : ℝ) else 0) - yv) * ((if w ∈ S then (1 : ℝ) else 0) - yw)) =
      yTri z u v w - yv * yw := by
    have hs : ∀ S, z S * (((if v ∈ S then (1 : ℝ) else 0) - yv) *
        ((if w ∈ S then (1 : ℝ) else 0) - yw)) =
        (if v ∈ S ∧ w ∈ S then z S else 0) - yw * (if v ∈ S then z S else 0) -
        yv * (if w ∈ S then z S else 0) + (yv * yw) * z S := by
      intro S; by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hv, hw] <;> ring
    simp_rw [hs]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hz.2 u]
    have h1 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if v ∈ S ∧ w ∈ S then z S else 0) =
        yTri z u v w := by
      rw [Finset.sum_filter]; unfold yTri; rw [Finset.sum_filter]
      congr 1; ext S
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hu, hv, hw]
    have h2 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if v ∈ S then z S else 0) = yv := by
      rw [Finset.sum_filter]; unfold yv yPair; rw [Finset.sum_filter]
      congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    have h3 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if w ∈ S then z S else 0) = yw := by
      rw [Finset.sum_filter]; unfold yw yPair; rw [Finset.sum_filter]
      congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> simp [hu, hw]
    rw [h1, h2, h3]; ring
  have hexp : ∀ S, z S * (coinP E z u S v * coinP E z u S w) =
      (mv * mw) * z S +
      (mv * gw) * (z S * ((if w ∈ S then (1 : ℝ) else 0) - yw)) +
      (mw * gv) * (z S * ((if v ∈ S then (1 : ℝ) else 0) - yv)) +
      (gv * gw) * (z S * (((if v ∈ S then (1 : ℝ) else 0) - yv) *
        ((if w ∈ S then (1 : ℝ) else 0) - yw))) := by
    intro S; unfold coinP; dsimp only [mv, mw, gv, gw, yv, yw]; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hz.2 u, hAw, hAv, hAvw]
  unfold JVal; dsimp only [mv, mw, gv, gw, yv, yw]; ring

def triplesOf {n : ℕ} (W : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
  (W ×ˢ (W ×ˢ W)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

private lemma sum_u_pair_decomp {n : ℕ} (W : Finset (Fin n))
    (f : Fin n → Fin n → Fin n → ℝ) (_hfsym : ∀ u v w, f u v w = f u w v)
    (g : Fin n → Fin n → ℝ) (_hgsym : ∀ u v, g u v = g v u) :
    ∑ u ∈ W, ∑ p ∈ pairsOf W,
      (if p.1 = u ∨ p.2 = u then g p.1 p.2 else f u p.1 p.2) =
    (∑ t ∈ triplesOf W,
      (f t.1 t.2.1 t.2.2 + f t.2.1 t.1 t.2.2 + f t.2.2 t.1 t.2.1)) +
    (∑ p ∈ pairsOf W, 2 * g p.1 p.2) := by
  have hsplit : ∑ u ∈ W, ∑ p ∈ pairsOf W,
      (if p.1 = u ∨ p.2 = u then g p.1 p.2 else f u p.1 p.2) =
      (∑ u ∈ W, ∑ p ∈ pairsOf W, if p.1 = u ∨ p.2 = u then 0 else f u p.1 p.2) +
      (∑ u ∈ W, ∑ p ∈ pairsOf W, if p.1 = u ∨ p.2 = u then g p.1 p.2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _; by_cases h : p.1 = u ∨ p.2 = u <;> simp [h]
  rw [hsplit]
  congr 1
  · have h3 : ∑ u ∈ W, ∑ p ∈ pairsOf W, (if p.1 = u ∨ p.2 = u then 0 else f u p.1 p.2) =
        (∑ u ∈ W, ∑ p ∈ pairsOf W, if u < p.1 then f u p.1 p.2 else 0) +
        (∑ u ∈ W, ∑ p ∈ pairsOf W, if p.1 < u ∧ u < p.2 then f u p.1 p.2 else 0) +
        (∑ u ∈ W, ∑ p ∈ pairsOf W, if p.2 < u then f u p.1 p.2 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p hp
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2
      rcases lt_trichotomy u p.1 with h1 | rfl | h1
      · have h2 : ¬(p.1 = u ∨ p.2 = u) := by
          rintro (rfl | rfl)
          · exact lt_irrefl _ h1
          · exact lt_irrefl _ (lt_trans h1 hlt)
        have h3' : ¬(p.1 < u ∧ u < p.2) := by rintro ⟨ha, _⟩; exact lt_asymm h1 ha
        have h4 : ¬(p.2 < u) := not_lt.mpr (le_of_lt (lt_trans h1 hlt))
        simp [h1, h2, h3', h4]
      · simp [not_lt.mpr (le_of_lt hlt)]
      · rcases lt_trichotomy u p.2 with h2 | rfl | h2
        · have hne : ¬(p.1 = u ∨ p.2 = u) := by
            rintro (rfl | rfl); exact lt_irrefl _ h1; exact lt_irrefl _ h2
          simp [hne, not_lt.mpr (le_of_lt h1), h1, h2, not_lt.mpr (le_of_lt h2)]
        · simp [not_lt.mpr (le_of_lt h1)]
        · have hne : ¬(p.1 = u ∨ p.2 = u) := by
            rintro (rfl | rfl); exact lt_irrefl _ h1; exact lt_irrefl _ h2
          simp [hne, not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2), h2]
    rw [h3, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [← Finset.sum_product']
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun x _ => (x.1, x.2.1, x.2.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_product, pairsOf, triplesOf] at hx ⊢
          exact ⟨⟨hx.1.1, hx.1.2.1.1, hx.1.2.1.2⟩, hx.2, hx.1.2.2⟩
        · intro x _ y _ h; cases x; cases y; simp at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · intro t ht
          simp only [triplesOf, mem_filter, mem_product] at ht
          refine ⟨(t.1, (t.2.1, t.2.2)), ?_, rfl⟩
          simp only [mem_filter, mem_product, pairsOf]
          exact ⟨⟨ht.1.1, ⟨ht.1.2.1, ht.1.2.2⟩, ht.2.2⟩, ht.2.1⟩
        · intro _ _; rfl
      · rw [← Finset.sum_product', ← Finset.sum_filter]
        refine Finset.sum_bij (fun x _ => (x.2.1, x.1, x.2.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_product, pairsOf, triplesOf] at hx ⊢
          exact ⟨⟨hx.1.2.1.1, hx.1.1, hx.1.2.1.2⟩, hx.2.1, hx.2.2⟩
        · intro x _ y _ h
          rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
          simp at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · intro t ht
          simp only [triplesOf, mem_filter, mem_product] at ht
          refine ⟨(t.2.1, (t.1, t.2.2)), ?_, rfl⟩
          simp only [mem_filter, mem_product, pairsOf]
          exact ⟨⟨ht.1.2.1, ⟨ht.1.1, ht.1.2.2⟩, lt_trans ht.2.1 ht.2.2⟩, ht.2.1, ht.2.2⟩
        · intro _ _; rfl
    · rw [← Finset.sum_product', ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => (x.2.1, x.2.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_product, pairsOf, triplesOf] at hx ⊢
        exact ⟨⟨hx.1.2.1.1, hx.1.2.1.2, hx.1.1⟩, hx.1.2.2, hx.2⟩
      · intro x _ y _ h
        rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
        simp at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · intro t ht
        simp only [triplesOf, mem_filter, mem_product] at ht
        refine ⟨(t.2.2, (t.1, t.2.1)), ?_, rfl⟩
        simp only [mem_filter, mem_product, pairsOf]
        exact ⟨⟨ht.1.2.2, ⟨ht.1.1, ht.1.2.1⟩, ht.2.1⟩, ht.2.2⟩
      · intro _ _; rfl
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [pairsOf, mem_filter, mem_product] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp.2
    have hsum2 : ∑ u ∈ W, (if p.1 = u ∨ p.2 = u then g p.1 p.2 else 0) =
        ∑ u ∈ ({p.1, p.2} : Finset (Fin n)), g p.1 p.2 := by
      rw [← Finset.sum_filter]
      congr 1; ext u; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl); exact ⟨hp.1.1, Or.inl rfl⟩; exact ⟨hp.1.2, Or.inr rfl⟩
    rw [hsum2, Finset.sum_pair hne]; ring

private lemma variance_nonneg {n : ℕ} (W : Finset (Fin n)) (E : Fin n → Fin n → Bool)
    (z : Finset (Fin n) → ℝ) (hz : Feasible z) :
    0 ≤ (∑ t ∈ triplesOf W,
          VTri (E t.2.1 t.2.2) (E t.1 t.2.2) (E t.1 t.2.1)
            (yPair z t.2.1 t.2.2) (yPair z t.1 t.2.2) (yPair z t.1 t.2.1)
            (yTri z t.1 t.2.1 t.2.2)) +
        (∑ p ∈ pairsOf W, VPair (E p.1 p.2) (yPair z p.1 p.2)) := by
  let Z : Fin n → Finset (Fin n) → ℝ := fun u S =>
    ∑ v ∈ W.erase u,
      thetaBase (symE E u v) (yPair z u v) * ((if v ∈ S then (1 : ℝ) else 0) - yPair z u v)
  have hnonneg : 0 ≤ (1012 / 25 : ℝ) *
      ∑ u ∈ W, ∑ S ∈ univ.filter (fun S => u ∈ S), z S * (Z u S) ^ 2 := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg; intro u _
    apply Finset.sum_nonneg; intro S _
    exact mul_nonneg (hz.1 S) (sq_nonneg _)
  have hterm : ∀ u ∈ W, ∑ S ∈ univ.filter (fun S => u ∈ S), z S * (Z u S) ^ 2 =
      ∑ v ∈ W.erase u, ∑ w ∈ W.erase u,
        thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
        (if v = w then yPair z u v * (1 - yPair z u v)
         else yTri z u v w - yPair z u v * yPair z u w) := by
    intro u _
    have hsq : ∀ S, z S * (Z u S) ^ 2 =
        ∑ v ∈ W.erase u, ∑ w ∈ W.erase u,
          thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
          (z S * (((if v ∈ S then (1 : ℝ) else 0) - yPair z u v) *
                  ((if w ∈ S then (1 : ℝ) else 0) - yPair z u w))) := by
      intro S
      unfold Z
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [← Finset.mul_sum]
    congr 1
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte]
      have hs : ∀ S, z S * (((if v ∈ S then (1 : ℝ) else 0) - yPair z u v) *
          ((if v ∈ S then (1 : ℝ) else 0) - yPair z u v)) =
          (1 - 2 * yPair z u v) * (if v ∈ S then z S else 0) + (yPair z u v) ^ 2 * z S := by
        intro S; by_cases hv : v ∈ S <;> simp [hv] <;> ring
      simp_rw [hs]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz.2 u]
      have h2 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if v ∈ S then z S else 0) = yPair z u v := by
        rw [Finset.sum_filter]; unfold yPair; rw [Finset.sum_filter]
        congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
      rw [h2]; ring
    · simp only [hvw, ↓reduceIte]
      have hs : ∀ S, z S * (((if v ∈ S then (1 : ℝ) else 0) - yPair z u v) *
          ((if w ∈ S then (1 : ℝ) else 0) - yPair z u w)) =
          (if v ∈ S ∧ w ∈ S then z S else 0) - yPair z u w * (if v ∈ S then z S else 0) -
          yPair z u v * (if w ∈ S then z S else 0) + (yPair z u v * yPair z u w) * z S := by
        intro S; by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hv, hw] <;> ring
      simp_rw [hs]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hz.2 u]
      have h1 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if v ∈ S ∧ w ∈ S then z S else 0) =
          yTri z u v w := by
        rw [Finset.sum_filter]; unfold yTri; rw [Finset.sum_filter]
        congr 1; ext S
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hu, hv, hw]
      have h2 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if v ∈ S then z S else 0) = yPair z u v := by
        rw [Finset.sum_filter]; unfold yPair; rw [Finset.sum_filter]
        congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
      have h3 : ∑ S ∈ univ.filter (fun S => u ∈ S), (if w ∈ S then z S else 0) = yPair z u w := by
        rw [Finset.sum_filter]; unfold yPair; rw [Finset.sum_filter]
        congr 1; ext S; by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> simp [hu, hw]
      rw [h1, h2, h3]; ring
  have hgroup : (1012 / 25 : ℝ) *
      ∑ u ∈ W, ∑ S ∈ univ.filter (fun S => u ∈ S), z S * (Z u S) ^ 2 =
      (∑ t ∈ triplesOf W,
        VTri (E t.2.1 t.2.2) (E t.1 t.2.2) (E t.1 t.2.1)
          (yPair z t.2.1 t.2.2) (yPair z t.1 t.2.2) (yPair z t.1 t.2.1)
          (yTri z t.1 t.2.1 t.2.2)) +
      (∑ p ∈ pairsOf W, VPair (E p.1 p.2) (yPair z p.1 p.2)) := by
    rw [Finset.sum_congr rfl hterm]
    let f : Fin n → Fin n → Fin n → ℝ := fun u v w =>
      2 * (1012 / 25 : ℝ) *
        (thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
         (yTri z u v w - yPair z u v * yPair z u w))
    let g : Fin n → Fin n → ℝ := fun u v =>
      (1012 / 25 : ℝ) * (thetaBase (symE E u v) (yPair z u v)) ^ 2 *
        yPair z u v * (1 - yPair z u v)
    have hinner : ∀ u ∈ W,
        (1012 / 25 : ℝ) * (∑ v ∈ W.erase u, ∑ w ∈ W.erase u,
          thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
          (if v = w then yPair z u v * (1 - yPair z u v)
           else yTri z u v w - yPair z u v * yPair z u w)) =
        ∑ p ∈ pairsOf W, if p.1 = u ∨ p.2 = u then g p.1 p.2 else f u p.1 p.2 := by
      intro u hu
      have hdiag : ∑ v ∈ W.erase u, ∑ w ∈ W.erase u,
          thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
          (if v = w then yPair z u v * (1 - yPair z u v)
           else yTri z u v w - yPair z u v * yPair z u w) =
          (∑ v ∈ W.erase u, (thetaBase (symE E u v) (yPair z u v)) ^ 2 *
            yPair z u v * (1 - yPair z u v)) +
          (∑ p ∈ pairsOf (W.erase u), 2 *
            (thetaBase (symE E u p.1) (yPair z u p.1) * thetaBase (symE E u p.2) (yPair z u p.2) *
             (yTri z u p.1 p.2 - yPair z u p.1 * yPair z u p.2))) := by
        have h1 : ∀ v ∈ W.erase u, ∑ w ∈ W.erase u,
            thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
            (if v = w then yPair z u v * (1 - yPair z u v)
             else yTri z u v w - yPair z u v * yPair z u w) =
            ((thetaBase (symE E u v) (yPair z u v)) ^ 2 * yPair z u v * (1 - yPair z u v)) +
            (∑ w ∈ W.erase u, if v < w then
              thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
              (yTri z u v w - yPair z u v * yPair z u w) else 0) +
            (∑ w ∈ W.erase u, if w < v then
              thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
              (yTri z u v w - yPair z u v * yPair z u w) else 0) := by
          intro v hv
          have hadd : ∑ w ∈ W.erase u,
              thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
              (if v = w then yPair z u v * (1 - yPair z u v)
               else yTri z u v w - yPair z u v * yPair z u w) =
              (∑ w ∈ W.erase u, if v = w then
                (thetaBase (symE E u v) (yPair z u v)) ^ 2 * yPair z u v * (1 - yPair z u v)
                else 0) +
              (∑ w ∈ W.erase u, if v < w then
                thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
                (yTri z u v w - yPair z u v * yPair z u w) else 0) +
              (∑ w ∈ W.erase u, if w < v then
                thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
                (yTri z u v w - yPair z u v * yPair z u w) else 0) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro w _
            rcases lt_trichotomy v w with hlt | rfl | hgt
            · simp [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt)]
            · simp; ring
            · simp [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt)]
          rw [hadd]
          congr 2
          rw [Finset.sum_ite_eq (W.erase u) v]
          simp [hv]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [add_assoc]; congr 1
        have hswap : (∑ v ∈ W.erase u, ∑ w ∈ W.erase u, if w < v then
            thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
            (yTri z u v w - yPair z u v * yPair z u w) else 0) =
            (∑ v ∈ W.erase u, ∑ w ∈ W.erase u, if v < w then
            thetaBase (symE E u v) (yPair z u v) * thetaBase (symE E u w) (yPair z u w) *
            (yTri z u v w - yPair z u v * yPair z u w) else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          apply Finset.sum_congr rfl; intro w _
          by_cases hvw : v < w
          · simp only [hvw, ↓reduceIte, yTri_symm23 z u w v]; ring
          · simp [hvw]
        rw [hswap, ← two_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        have hmul_ite : ∀ p : Fin n × Fin n,
            2 * (if p.1 < p.2 then
              thetaBase (symE E u p.1) (yPair z u p.1) * thetaBase (symE E u p.2) (yPair z u p.2) *
              (yTri z u p.1 p.2 - yPair z u p.1 * yPair z u p.2) else 0) =
            if p.1 < p.2 then 2 *
              (thetaBase (symE E u p.1) (yPair z u p.1) * thetaBase (symE E u p.2) (yPair z u p.2) *
              (yTri z u p.1 p.2 - yPair z u p.1 * yPair z u p.2)) else 0 := by
          intro p; by_cases h : p.1 < p.2 <;> simp [h]
        simp_rw [hmul_ite, ← Finset.sum_filter]
        rfl
      rw [hdiag, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hpair_split : ∑ p ∈ pairsOf W, (if p.1 = u ∨ p.2 = u then g p.1 p.2 else f u p.1 p.2) =
          (∑ p ∈ pairsOf W, if p.1 = u ∨ p.2 = u then g p.1 p.2 else 0) +
          (∑ p ∈ pairsOf W, if ¬(p.1 = u ∨ p.2 = u) then f u p.1 p.2 else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p _
        by_cases h : p.1 = u ∨ p.2 = u <;> simp [h]
      rw [hpair_split]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun v hv => if u < v then (u, v) else (v, u)) ?_ ?_ ?_ ?_
        · intro v hv
          obtain ⟨hvu, hvW⟩ := mem_erase.mp hv
          simp only [pairsOf, mem_filter, mem_product]
          rcases lt_or_gt_of_ne hvu with hlt | hgt
          · simp [not_lt.mpr (le_of_lt hlt), hvW, hu, hlt]
          · simp [hgt, hvW, hu]
        · intro v1 hv1 v2 hv2 heq
          obtain ⟨hv1u, _⟩ := mem_erase.mp hv1
          obtain ⟨hv2u, _⟩ := mem_erase.mp hv2
          rcases lt_or_gt_of_ne hv1u with h1 | h1 <;> rcases lt_or_gt_of_ne hv2u with h2 | h2
          · simp only [not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2),
              ↓reduceIte, Prod.mk.injEq] at heq
            exact heq.1
          · simp only [not_lt.mpr (le_of_lt h1), h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact absurd heq.1 hv1u
          · simp only [h1, not_lt.mpr (le_of_lt h2), ↓reduceIte, Prod.mk.injEq] at heq
            exact absurd heq.1.symm hv2u
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact heq.2
        · intro p hp
          simp only [pairsOf, mem_filter, mem_product] at hp
          rcases hp.2 with rfl | rfl
          · refine ⟨p.2, mem_erase.mpr ⟨ne_of_gt hp.1.2, hp.1.1.2⟩, ?_⟩
            simp [hp.1.2]
          · refine ⟨p.1, mem_erase.mpr ⟨ne_of_lt hp.1.2, hp.1.1.1⟩, ?_⟩
            simp [not_lt.mpr (le_of_lt hp.1.2)]
        · intro v hv
          obtain ⟨hvu, _⟩ := mem_erase.mp hv
          dsimp only [g]
          rcases lt_or_gt_of_ne hvu with hlt | hgt
          · simp only [not_lt.mpr (le_of_lt hlt), ↓reduceIte, symE_comm E hvu, yPair_comm z v u]
            ring
          · simp only [hgt, ↓reduceIte]; ring
      · rw [← Finset.sum_filter]
        have hfilt : (pairsOf W).filter (fun p => ¬(p.1 = u ∨ p.2 = u)) = pairsOf (W.erase u) := by
          ext p; simp only [pairsOf, mem_filter, mem_product, mem_erase, not_or]; tauto
        rw [hfilt]
        apply Finset.sum_congr rfl; intro p _
        dsimp only [f]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hinner]
    rw [sum_u_pair_decomp W f (by
      intro u v w; dsimp only [f]; rw [yTri_symm23 z u v w]; ring)
      g (by
      intro u v; by_cases huv : u = v
      · subst huv; rfl
      · dsimp only [g]; rw [symE_comm E huv, yPair_comm z u v])]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      simp only [triplesOf, mem_filter, mem_product] at ht
      have h12 : t.1 < t.2.1 := ht.2.1
      have h23 : t.2.1 < t.2.2 := ht.2.2
      have h13 : t.1 < t.2.2 := lt_trans h12 h23
      dsimp only [f]
      unfold VTri
      rw [symE_of_lt E h12, symE_of_lt E h13, symE_of_lt E h23,
          symE_comm E (ne_of_gt h12), symE_of_lt E h12,
          symE_comm E (ne_of_gt h13), symE_of_lt E h13,
          symE_comm E (ne_of_gt h23), symE_of_lt E h23,
          yPair_comm z t.2.1 t.1, yPair_comm z t.2.2 t.1, yPair_comm z t.2.2 t.2.1,
          yTri_symm12 z t.2.1 t.1 t.2.2,
          yTri_symm23 z t.2.2 t.1 t.2.1, yTri_symm12 z t.2.2 t.2.1 t.1,
          yTri_symm23 z t.2.1 t.2.2 t.1, yTri_symm12 z t.2.1 t.1 t.2.2]
      ring
    · apply Finset.sum_congr rfl
      intro p hp
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2
      dsimp only [g]; unfold VPair
      rw [symE_of_lt E hlt]; ring
  linarith

private lemma pivot_rounding_exists {n : ℕ} (E : Fin n → Fin n → Bool)
    (z : Finset (Fin n) → ℝ) (hz : Feasible z)
    (hlocal : ∀ s0 s1 s2 y0 y1 y2 t,
      0 ≤ y0 → y0 ≤ 1 → 0 ≤ y1 → y1 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 →
      max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t →
      t ≤ min y0 (min y1 y2) →
      VTri s0 s1 s2 y0 y1 y2 t ≤ DTri s0 s1 s2 y0 y1 y2 t) :
    ∀ k (W : Finset (Fin n)), W.card ≤ k →
      ∃ c : Fin n → Fin n, (∀ v ∈ W, c v ∈ W) ∧ (costOn W E c : ℝ) ≤ budSum W E z := by
  intro k
  induction k with
  | zero =>
    intro W hW
    have hWe : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    subst hWe
    refine ⟨id, fun _ hv => absurd hv (notMem_empty _), ?_⟩
    simp [costOn, budSum, pairsOf]
  | succ k ih =>
    intro W hW
    by_cases hWe : W = ∅
    · subst hWe
      refine ⟨id, fun _ hv => absurd hv (notMem_empty _), ?_⟩
      simp [costOn, budSum, pairsOf]
    · have hWcard_pos : (0 : ℝ) < (W.card : ℝ) := by
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWe))
      have hsub_ih : ∀ (u : Fin n), u ∈ W → ∀ (A : Finset (Fin n)), A ⊆ W.erase u →
          ∃ c : Fin n → Fin n,
            (∀ v ∈ W \ insert u A, c v ∈ W \ insert u A) ∧
            (costOn (W \ insert u A) E c : ℝ) ≤ budSum (W \ insert u A) E z := by
        intro u hu A _
        have hlt : (W \ insert u A).card < W.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨sdiff_subset, ?_⟩
          intro heq
          have : u ∈ W \ insert u A := heq.symm ▸ hu
          exact (mem_sdiff.mp this).2 (mem_insert_self u A)
        exact ih (W \ insert u A) (by omega)
      choose cRest hcRest_mem hcRest_cost using hsub_ih
      let idx : Finset (Fin n × Finset (Fin n) × Finset (Fin n)) :=
        W.biUnion (fun u =>
          (univ.filter (fun S => u ∈ S)).biUnion (fun S =>
            (W.erase u).powerset.image (fun A => (u, S, A))))
      let wt : Fin n × Finset (Fin n) × Finset (Fin n) → ℝ := fun x =>
        z x.2.1 * prodWt (W.erase x.1) (coinP E z x.1 x.2.1) x.2.2
      let cCand : (x : Fin n × Finset (Fin n) × Finset (Fin n)) → x ∈ idx → (Fin n → Fin n) :=
        fun x hx v =>
          have hx' : x.1 ∈ W ∧ x.2.2 ⊆ W.erase x.1 := by
            simp only [idx, mem_biUnion, mem_filter, mem_univ, true_and, mem_image,
              mem_powerset] at hx
            obtain ⟨u, hu, S, _, A, hA, heq⟩ := hx
            cases heq; exact ⟨hu, hA⟩
          if v ∈ insert x.1 x.2.2 then x.1 else cRest x.1 hx'.1 x.2.2 hx'.2 v
      let fCand : Fin n × Finset (Fin n) × Finset (Fin n) → ℝ := fun x =>
        if hx : x ∈ idx then (costOn W E (cCand x hx) : ℝ) else 0
      have hsum_idx : ∀ (G : Fin n × Finset (Fin n) × Finset (Fin n) → ℝ),
          ∑ x ∈ idx, G x =
          ∑ u ∈ W, ∑ S ∈ univ.filter (fun S => u ∈ S), ∑ A ∈ (W.erase u).powerset, G (u, S, A) := by
        intro G
        unfold idx
        rw [Finset.sum_biUnion (by
          intro u1 _ u2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_biUnion, mem_image] at hx1 hx2
          obtain ⟨_, _, _, _, heq1⟩ := hx1; obtain ⟨_, _, _, _, heq2⟩ := hx2
          rw [← heq1] at heq2; simp only [Prod.mk.injEq] at heq2
          exact hne heq2.1.symm)]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_biUnion (by
          intro S1 _ S2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_image] at hx1 hx2
          obtain ⟨_, _, heq1⟩ := hx1; obtain ⟨_, _, heq2⟩ := hx2
          rw [← heq1] at heq2; simp only [Prod.mk.injEq] at heq2
          exact hne heq2.2.1.symm)]
        apply Finset.sum_congr rfl; intro S _
        rw [Finset.sum_image (by intro A1 _ A2 _ h; simp only [Prod.mk.injEq] at h; exact h.2.2)]
      have hwt_nonneg : ∀ x ∈ idx, 0 ≤ wt x := by
        intro x hx
        simp only [idx, mem_biUnion, mem_filter, mem_univ, true_and, mem_image,
          mem_powerset] at hx
        obtain ⟨u, _, S, _, A, hA, rfl⟩ := hx
        exact mul_nonneg (hz.1 S)
          (prodWt_nonneg (W.erase u) (coinP E z u S)
            (fun v _ => coinP_bounds E z hz u S v) hA)
      have hwt_sum : ∑ x ∈ idx, wt x = (W.card : ℝ) := by
        rw [hsum_idx]
        have h1 : ∀ u ∈ W, ∑ S ∈ univ.filter (fun S => u ∈ S),
            ∑ A ∈ (W.erase u).powerset, wt (u, S, A) = 1 := by
          intro u _
          have h2 : ∀ S ∈ univ.filter (fun S => u ∈ S),
              ∑ A ∈ (W.erase u).powerset, wt (u, S, A) = z S := by
            intro S _
            dsimp only [wt]
            rw [← Finset.mul_sum, sum_prodWt, mul_one]
          rw [Finset.sum_congr rfl h2, hz.2 u]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hround_nonneg :
          0 ≤ ∑ u ∈ W, ∑ S ∈ univ.filter (fun S => u ∈ S), ∑ A ∈ (W.erase u).powerset,
            wt (u, S, A) * (∑ p ∈ pairsOf W,
              if p.1 ∈ insert u A ∨ p.2 ∈ insert u A then
                budVal (E p.1 p.2) (yPair z p.1 p.2) -
                (if E p.1 p.2 then (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (0 : ℝ) else 1)
                 else (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (1 : ℝ) else 0))
              else 0) := by
        have hinnerA : ∀ u ∈ W, ∀ S ∈ univ.filter (fun S => u ∈ S),
            ∑ A ∈ (W.erase u).powerset,
              prodWt (W.erase u) (coinP E z u S) A * (∑ p ∈ pairsOf W,
                if p.1 ∈ insert u A ∨ p.2 ∈ insert u A then
                  budVal (E p.1 p.2) (yPair z p.1 p.2) -
                  (if E p.1 p.2 then (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (0 : ℝ) else 1)
                   else (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (1 : ℝ) else 0))
                else 0) =
            ∑ p ∈ pairsOf W,
              if p.1 = u ∨ p.2 = u then
                let other := if p.1 = u then p.2 else p.1
                budVal (E p.1 p.2) (yPair z p.1 p.2) -
                (if E p.1 p.2 then 1 - coinP E z u S other else coinP E z u S other)
              else
                (coinP E z u S p.1 + coinP E z u S p.2 - coinP E z u S p.1 * coinP E z u S p.2) *
                  budVal (E p.1 p.2) (yPair z p.1 p.2) -
                (if E p.1 p.2 then
                  coinP E z u S p.1 + coinP E z u S p.2 -
                    2 * (coinP E z u S p.1 * coinP E z u S p.2)
                 else coinP E z u S p.1 * coinP E z u S p.2) := by
          intro u hu S _
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p hp
          simp only [pairsOf, mem_filter, mem_product] at hp
          have h12ne : p.1 ≠ p.2 := ne_of_lt hp.2
          by_cases hpu : p.1 = u ∨ p.2 = u
          · simp only [hpu, ↓reduceIte]
            rcases hpu with rfl | rfl
            · simp only [↓reduceIte]
              have h2e : p.2 ∈ W.erase p.1 := mem_erase.mpr ⟨h12ne.symm, hp.1.2⟩
              have hsum1 := sum_prodWt (coinP E z p.1 S) (W.erase p.1)
              have hsum2 := sum_prodWt_mem (W.erase p.1) (coinP E z p.1 S) h2e
              have hpt : ∀ A ∈ (W.erase p.1).powerset,
                  prodWt (W.erase p.1) (coinP E z p.1 S) A *
                  (if p.1 ∈ insert p.1 A ∨ p.2 ∈ insert p.1 A then
                    budVal (E p.1 p.2) (yPair z p.1 p.2) -
                    (if E p.1 p.2 then
                      (if p.1 ∈ insert p.1 A ∧ p.2 ∈ insert p.1 A then (0 : ℝ) else 1)
                     else
                      (if p.1 ∈ insert p.1 A ∧ p.2 ∈ insert p.1 A then (1 : ℝ) else 0))
                   else 0) =
                  budVal (E p.1 p.2) (yPair z p.1 p.2) * prodWt (W.erase p.1) (coinP E z p.1 S) A -
                  (if E p.1 p.2 then
                    prodWt (W.erase p.1) (coinP E z p.1 S) A -
                    (if p.2 ∈ A then prodWt (W.erase p.1) (coinP E z p.1 S) A else 0)
                   else
                    (if p.2 ∈ A then prodWt (W.erase p.1) (coinP E z p.1 S) A else 0)) := by
                intro A _
                cases hE : E p.1 p.2 <;> by_cases h2A : p.2 ∈ A <;>
                  simp [h12ne.symm, h2A] <;> ring
              rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
              cases hE : E p.1 p.2
              · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsum2]; ring
              · simp only [↓reduceIte]; rw [Finset.sum_sub_distrib, hsum1, hsum2]; ring
            · simp only [h12ne, ↓reduceIte]
              have h1e : p.1 ∈ W.erase p.2 := mem_erase.mpr ⟨h12ne, hp.1.1⟩
              have hsum1 := sum_prodWt (coinP E z p.2 S) (W.erase p.2)
              have hsum2 := sum_prodWt_mem (W.erase p.2) (coinP E z p.2 S) h1e
              have hpt : ∀ A ∈ (W.erase p.2).powerset,
                  prodWt (W.erase p.2) (coinP E z p.2 S) A *
                  (if p.1 ∈ insert p.2 A ∨ p.2 ∈ insert p.2 A then
                    budVal (E p.1 p.2) (yPair z p.1 p.2) -
                    (if E p.1 p.2 then
                      (if p.1 ∈ insert p.2 A ∧ p.2 ∈ insert p.2 A then (0 : ℝ) else 1)
                     else
                      (if p.1 ∈ insert p.2 A ∧ p.2 ∈ insert p.2 A then (1 : ℝ) else 0))
                   else 0) =
                  budVal (E p.1 p.2) (yPair z p.1 p.2) * prodWt (W.erase p.2) (coinP E z p.2 S) A -
                  (if E p.1 p.2 then
                    prodWt (W.erase p.2) (coinP E z p.2 S) A -
                    (if p.1 ∈ A then prodWt (W.erase p.2) (coinP E z p.2 S) A else 0)
                   else
                    (if p.1 ∈ A then prodWt (W.erase p.2) (coinP E z p.2 S) A else 0)) := by
                intro A _
                cases hE : E p.1 p.2 <;> by_cases h1A : p.1 ∈ A <;>
                  simp [h12ne, h1A] <;> ring
              rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
              cases hE : E p.1 p.2
              · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsum2]; ring
              · simp only [↓reduceIte]; rw [Finset.sum_sub_distrib, hsum1, hsum2]; ring
          · simp only [hpu, ↓reduceIte]
            push Not at hpu
            have h1e : p.1 ∈ W.erase u := mem_erase.mpr ⟨hpu.1, hp.1.1⟩
            have h2e : p.2 ∈ W.erase u := mem_erase.mpr ⟨hpu.2, hp.1.2⟩
            have hsum1 := sum_prodWt_mem (W.erase u) (coinP E z u S) h1e
            have hsum2 := sum_prodWt_mem (W.erase u) (coinP E z u S) h2e
            have hsum12 := sum_prodWt_mem2 (W.erase u) (coinP E z u S) h1e h2e h12ne
            have hpt : ∀ A ∈ (W.erase u).powerset,
                prodWt (W.erase u) (coinP E z u S) A *
                (if p.1 ∈ insert u A ∨ p.2 ∈ insert u A then
                  budVal (E p.1 p.2) (yPair z p.1 p.2) -
                  (if E p.1 p.2 then (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (0 : ℝ) else 1)
                   else (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (1 : ℝ) else 0))
                 else 0) =
                budVal (E p.1 p.2) (yPair z p.1 p.2) *
                  ((if p.1 ∈ A then prodWt (W.erase u) (coinP E z u S) A else 0) +
                   (if p.2 ∈ A then prodWt (W.erase u) (coinP E z u S) A else 0) -
                   (if p.1 ∈ A ∧ p.2 ∈ A then prodWt (W.erase u) (coinP E z u S) A else 0)) -
                (if E p.1 p.2 then
                  (if p.1 ∈ A then prodWt (W.erase u) (coinP E z u S) A else 0) +
                  (if p.2 ∈ A then prodWt (W.erase u) (coinP E z u S) A else 0) -
                  2 * (if p.1 ∈ A ∧ p.2 ∈ A then prodWt (W.erase u) (coinP E z u S) A else 0)
                 else
                  (if p.1 ∈ A ∧ p.2 ∈ A then prodWt (W.erase u) (coinP E z u S) A else 0)) := by
              intro A _
              cases hE : E p.1 p.2 <;> by_cases h1A : p.1 ∈ A <;> by_cases h2A : p.2 ∈ A <;>
                simp [hpu.1, hpu.2, h1A, h2A] <;> ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum1, hsum2, hsum12]
            cases hE : E p.1 p.2
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsum12]; ring
            · simp only [↓reduceIte]
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                  hsum1, hsum2, hsum12]; ring
        have hinnerS : ∀ u ∈ W,
            ∑ S ∈ univ.filter (fun S => u ∈ S), ∑ A ∈ (W.erase u).powerset,
              wt (u, S, A) * (∑ p ∈ pairsOf W,
                if p.1 ∈ insert u A ∨ p.2 ∈ insert u A then
                  budVal (E p.1 p.2) (yPair z p.1 p.2) -
                  (if E p.1 p.2 then (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (0 : ℝ) else 1)
                   else (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (1 : ℝ) else 0))
                else 0) =
            ∑ p ∈ pairsOf W,
              if p.1 = u ∨ p.2 = u then
                budVal (E p.1 p.2) (yPair z p.1 p.2) -
                (if E p.1 p.2 then 1 - muVal (E p.1 p.2) (yPair z p.1 p.2)
                 else muVal (E p.1 p.2) (yPair z p.1 p.2))
              else
                relTri (symE E u p.1) (symE E u p.2) (E p.1 p.2)
                  (yPair z u p.1) (yPair z u p.2) (yPair z p.1 p.2) (yTri z u p.1 p.2) -
                payTri (symE E u p.1) (symE E u p.2) (E p.1 p.2)
                  (yPair z u p.1) (yPair z u p.2) (yTri z u p.1 p.2) := by
          intro u hu
          have h1 : ∀ S ∈ univ.filter (fun S => u ∈ S),
              ∑ A ∈ (W.erase u).powerset, wt (u, S, A) * (∑ p ∈ pairsOf W,
                if p.1 ∈ insert u A ∨ p.2 ∈ insert u A then
                  budVal (E p.1 p.2) (yPair z p.1 p.2) -
                  (if E p.1 p.2 then (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (0 : ℝ) else 1)
                   else (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (1 : ℝ) else 0))
                else 0) =
              z S * (∑ p ∈ pairsOf W,
                if p.1 = u ∨ p.2 = u then
                  let other := if p.1 = u then p.2 else p.1
                  budVal (E p.1 p.2) (yPair z p.1 p.2) -
                  (if E p.1 p.2 then 1 - coinP E z u S other else coinP E z u S other)
                else
                  (coinP E z u S p.1 + coinP E z u S p.2 - coinP E z u S p.1 * coinP E z u S p.2) *
                    budVal (E p.1 p.2) (yPair z p.1 p.2) -
                  (if E p.1 p.2 then
                    coinP E z u S p.1 + coinP E z u S p.2 -
                      2 * (coinP E z u S p.1 * coinP E z u S p.2)
                   else coinP E z u S p.1 * coinP E z u S p.2)) := by
            intro S hS
            dsimp only [wt]
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum, hinnerA u hu S hS]
          rw [Finset.sum_congr rfl h1]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p hp
          have hlt : p.1 < p.2 := (mem_filter.mp hp).2
          have hne : p.1 ≠ p.2 := ne_of_lt hlt
          by_cases hpu : p.1 = u ∨ p.2 = u
          · simp only [hpu, ↓reduceIte]
            rcases hpu with rfl | rfl
            · simp only [↓reduceIte]
              have hm := sum_z_coinP E z hz p.1 p.2
              rw [symE_of_lt E hlt] at hm
              cases hE : E p.1 p.2
              · rw [hE] at hm
                simp only [Bool.false_eq_true, ↓reduceIte]
                simp_rw [mul_sub]
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2 p.1, one_mul, hm]
              · rw [hE] at hm
                simp only [↓reduceIte]
                have hpt : ∀ S, z S * (budVal true (yPair z p.1 p.2) - (1 - coinP E z p.1 S p.2)) =
                    (budVal true (yPair z p.1 p.2) - 1) * z S + z S * coinP E z p.1 S p.2 := by
                  intro S; ring
                simp_rw [hpt]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz.2 p.1, hm]; ring
            · simp only [hne, ↓reduceIte]
              have hm := sum_z_coinP E z hz p.2 p.1
              rw [symE_comm E hne.symm, symE_of_lt E hlt, yPair_comm z p.2 p.1] at hm
              cases hE : E p.1 p.2
              · rw [hE] at hm
                simp only [Bool.false_eq_true, ↓reduceIte]
                simp_rw [mul_sub]
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2 p.2, one_mul, hm]
              · rw [hE] at hm
                simp only [↓reduceIte]
                have hpt : ∀ S, z S * (budVal true (yPair z p.1 p.2) - (1 - coinP E z p.2 S p.1)) =
                    (budVal true (yPair z p.1 p.2) - 1) * z S + z S * coinP E z p.2 S p.1 := by
                  intro S; ring
                simp_rw [hpt]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz.2 p.2, hm]; ring
          · simp only [hpu, ↓reduceIte]
            have hm1 := sum_z_coinP E z hz u p.1
            have hm2 := sum_z_coinP E z hz u p.2
            have hj := sum_z_coinP_mul E z hz u p.1 p.2
            cases hE : E p.1 p.2
            · simp only [Bool.false_eq_true, ↓reduceIte, relTri, payTri]
              have hpt : ∀ S, z S * ((coinP E z u S p.1 + coinP E z u S p.2 -
                  coinP E z u S p.1 * coinP E z u S p.2) * budVal false (yPair z p.1 p.2) -
                  coinP E z u S p.1 * coinP E z u S p.2) =
                  budVal false (yPair z p.1 p.2) * (z S * coinP E z u S p.1) +
                  budVal false (yPair z p.1 p.2) * (z S * coinP E z u S p.2) -
                  (budVal false (yPair z p.1 p.2) + 1) *
                    (z S * (coinP E z u S p.1 * coinP E z u S p.2)) := by
                intro S; ring
              simp_rw [hpt]
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hm1, hm2, hj]; ring
            · simp only [↓reduceIte, relTri, payTri]
              have hpt : ∀ S, z S * ((coinP E z u S p.1 + coinP E z u S p.2 -
                  coinP E z u S p.1 * coinP E z u S p.2) * budVal true (yPair z p.1 p.2) -
                  (coinP E z u S p.1 + coinP E z u S p.2 -
                    2 * (coinP E z u S p.1 * coinP E z u S p.2))) =
                  (budVal true (yPair z p.1 p.2) - 1) * (z S * coinP E z u S p.1) +
                  (budVal true (yPair z p.1 p.2) - 1) * (z S * coinP E z u S p.2) -
                  (budVal true (yPair z p.1 p.2) - 2) *
                    (z S * (coinP E z u S p.1 * coinP E z u S p.2)) := by
                intro S; ring
              simp_rw [hpt]
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hm1, hm2, hj]; ring
        rw [Finset.sum_congr rfl hinnerS]
        let fD : Fin n → Fin n → Fin n → ℝ := fun u v w =>
          relTri (symE E u v) (symE E u w) (symE E v w)
            (yPair z u v) (yPair z u w) (yPair z v w) (yTri z u v w) -
          payTri (symE E u v) (symE E u w) (symE E v w)
            (yPair z u v) (yPair z u w) (yTri z u v w)
        let gD : Fin n → Fin n → ℝ := fun u v =>
          budVal (symE E u v) (yPair z u v) -
          (if symE E u v then 1 - muVal (symE E u v) (yPair z u v)
           else muVal (symE E u v) (yPair z u v))
        have hrew : ∑ u ∈ W, ∑ p ∈ pairsOf W,
            (if p.1 = u ∨ p.2 = u then
              budVal (E p.1 p.2) (yPair z p.1 p.2) -
              (if E p.1 p.2 then 1 - muVal (E p.1 p.2) (yPair z p.1 p.2)
               else muVal (E p.1 p.2) (yPair z p.1 p.2))
             else
              relTri (symE E u p.1) (symE E u p.2) (E p.1 p.2)
                (yPair z u p.1) (yPair z u p.2) (yPair z p.1 p.2) (yTri z u p.1 p.2) -
              payTri (symE E u p.1) (symE E u p.2) (E p.1 p.2)
                (yPair z u p.1) (yPair z u p.2) (yTri z u p.1 p.2)) =
            ∑ u ∈ W, ∑ p ∈ pairsOf W,
              if p.1 = u ∨ p.2 = u then gD p.1 p.2 else fD u p.1 p.2 := by
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro p hp
          have hlt : p.1 < p.2 := (mem_filter.mp hp).2
          dsimp only [gD, fD]; rw [symE_of_lt E hlt]
        rw [hrew, sum_u_pair_decomp W fD (by
          intro u v w; dsimp only [fD]; unfold relTri payTri JVal
          by_cases hvw : v = w
          · subst hvw; rfl
          · rw [symE_comm E hvw, yPair_comm z v w, yTri_symm23 z u v w]
            cases symE E w v <;> simp <;> ring)
          gD (by
          intro u v; by_cases huv : u = v
          · subst huv; rfl
          · dsimp only [gD]; rw [symE_comm E huv, yPair_comm z u v])]
        have hDgeV_tri : ∑ t ∈ triplesOf W,
            VTri (E t.2.1 t.2.2) (E t.1 t.2.2) (E t.1 t.2.1)
              (yPair z t.2.1 t.2.2) (yPair z t.1 t.2.2) (yPair z t.1 t.2.1)
              (yTri z t.1 t.2.1 t.2.2) ≤
            ∑ t ∈ triplesOf W,
              (fD t.1 t.2.1 t.2.2 + fD t.2.1 t.1 t.2.2 + fD t.2.2 t.1 t.2.1) := by
          apply Finset.sum_le_sum
          intro t ht
          simp only [triplesOf, mem_filter, mem_product] at ht
          have h12 : t.1 < t.2.1 := ht.2.1
          have h23 : t.2.1 < t.2.2 := ht.2.2
          have h13 : t.1 < t.2.2 := lt_trans h12 h23
          have heqD : fD t.1 t.2.1 t.2.2 + fD t.2.1 t.1 t.2.2 + fD t.2.2 t.1 t.2.1 =
              DTri (E t.2.1 t.2.2) (E t.1 t.2.2) (E t.1 t.2.1)
                (yPair z t.2.1 t.2.2) (yPair z t.1 t.2.2) (yPair z t.1 t.2.1)
                (yTri z t.1 t.2.1 t.2.2) := by
            dsimp only [fD]; unfold DTri relTri payTri JVal
            rw [symE_of_lt E h12, symE_of_lt E h13, symE_of_lt E h23,
                symE_comm E (ne_of_gt h12), symE_of_lt E h12,
                symE_comm E (ne_of_gt h13), symE_of_lt E h13,
                symE_comm E (ne_of_gt h23), symE_of_lt E h23,
                yPair_comm z t.2.1 t.1, yPair_comm z t.2.2 t.1, yPair_comm z t.2.2 t.2.1,
                yTri_symm12 z t.2.1 t.1 t.2.2,
                yTri_symm23 z t.2.2 t.1 t.2.1, yTri_symm12 z t.2.2 t.2.1 t.1,
                yTri_symm23 z t.2.1 t.2.2 t.1, yTri_symm12 z t.2.1 t.1 t.2.2]
            cases E t.2.1 t.2.2 <;> cases E t.1 t.2.2 <;> cases E t.1 t.2.1 <;> simp <;> ring
          rw [heqD]
          have hb0 := yPair_bounds hz t.2.1 t.2.2
          have hb1 := yPair_bounds hz t.1 t.2.2
          have hb2 := yPair_bounds hz t.1 t.2.1
          have hlf := yTri_local_feas hz t.2.2 t.2.1 t.1
          rw [yPair_comm z t.2.2 t.2.1, yPair_comm z t.2.2 t.1, yPair_comm z t.2.1 t.1,
              yTri_symm12 z t.2.2 t.2.1 t.1, yTri_symm23 z t.2.1 t.2.2 t.1,
              yTri_symm12 z t.2.1 t.1 t.2.2] at hlf
          exact hlocal _ _ _ _ _ _ _ hb0.1 hb0.2 hb1.1 hb1.2 hb2.1 hb2.2 hlf.1 hlf.2
        have hDgeV_pair : ∑ p ∈ pairsOf W, VPair (E p.1 p.2) (yPair z p.1 p.2) ≤
            ∑ p ∈ pairsOf W, 2 * gD p.1 p.2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hlt : p.1 < p.2 := (mem_filter.mp hp).2
          have hb := yPair_bounds hz p.1 p.2
          have hlp := local_pair_ineq (E p.1 p.2) hb.1 hb.2
          have h2g : 2 * gD p.1 p.2 = DPair (E p.1 p.2) (yPair z p.1 p.2) := by
            dsimp only [gD]; unfold DPair; rw [symE_of_lt E hlt]
          rw [h2g]; exact hlp
        have hvar := variance_nonneg W E z hz
        linarith
      have havg : ∑ x ∈ idx, wt x * fCand x ≤ (∑ x ∈ idx, wt x) * budSum W E z := by
        have hle_pt : ∀ x ∈ idx, wt x * fCand x ≤
            wt x * (budSum W E z - ∑ p ∈ pairsOf W,
              if p.1 ∈ insert x.1 x.2.2 ∨ p.2 ∈ insert x.1 x.2.2 then
                budVal (E p.1 p.2) (yPair z p.1 p.2) -
                (if E p.1 p.2 then
                  (if p.1 ∈ insert x.1 x.2.2 ∧ p.2 ∈ insert x.1 x.2.2 then (0 : ℝ) else 1)
                 else
                  (if p.1 ∈ insert x.1 x.2.2 ∧ p.2 ∈ insert x.1 x.2.2 then (1 : ℝ) else 0))
              else 0) := by
          intro x hx
          have hw := hwt_nonneg x hx
          have hfc : fCand x = (costOn W E (cCand x hx) : ℝ) := dite_eq_left hx
          rw [hfc]
          have hx' : x.1 ∈ W ∧ x.2.2 ⊆ W.erase x.1 := by
            simp only [idx, mem_biUnion, mem_filter, mem_univ, true_and, mem_image,
              mem_powerset] at hx
            obtain ⟨u, hu, S, _, A, hA, heq⟩ := hx
            cases heq; exact ⟨hu, hA⟩
          have hsp := costOn_split W (insert x.1 x.2.2) E
            (cRest x.1 hx'.1 x.2.2 hx'.2) x.1 (mem_insert_self _ _)
            (hcRest_mem x.1 hx'.1 x.2.2 hx'.2)
          have hih := hcRest_cost x.1 hx'.1 x.2.2 hx'.2
          have hbs := sum_split_undecided W (insert x.1 x.2.2)
            (fun p => budVal (E p.1 p.2) (yPair z p.1 p.2))
          have hsub : (∑ p ∈ pairsOf W,
              if p.1 ∈ insert x.1 x.2.2 ∨ p.2 ∈ insert x.1 x.2.2 then
                budVal (E p.1 p.2) (yPair z p.1 p.2) -
                (if E p.1 p.2 then
                  (if p.1 ∈ insert x.1 x.2.2 ∧ p.2 ∈ insert x.1 x.2.2 then (0 : ℝ) else 1)
                 else
                  (if p.1 ∈ insert x.1 x.2.2 ∧ p.2 ∈ insert x.1 x.2.2 then (1 : ℝ) else 0))
              else 0) =
              (∑ p ∈ pairsOf W, if p.1 ∈ insert x.1 x.2.2 ∨ p.2 ∈ insert x.1 x.2.2 then
                budVal (E p.1 p.2) (yPair z p.1 p.2) else 0) -
              (∑ p ∈ pairsOf W, if p.1 ∈ insert x.1 x.2.2 ∨ p.2 ∈ insert x.1 x.2.2 then
                (if E p.1 p.2 then
                  (if p.1 ∈ insert x.1 x.2.2 ∧ p.2 ∈ insert x.1 x.2.2 then (0 : ℝ) else 1)
                 else
                  (if p.1 ∈ insert x.1 x.2.2 ∧ p.2 ∈ insert x.1 x.2.2 then (1 : ℝ) else 0))
               else 0) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro p _
            split_ifs <;> ring
          apply mul_le_mul_of_nonneg_left _ hw
          dsimp only [cCand]
          unfold budSum at hih ⊢
          rw [hsp, hsub]
          linarith only [hih, hbs]
        have h1 := Finset.sum_le_sum hle_pt
        have h2 : ∑ x ∈ idx, wt x * (budSum W E z - ∑ p ∈ pairsOf W,
            if p.1 ∈ insert x.1 x.2.2 ∨ p.2 ∈ insert x.1 x.2.2 then
              budVal (E p.1 p.2) (yPair z p.1 p.2) -
              (if E p.1 p.2 then
                (if p.1 ∈ insert x.1 x.2.2 ∧ p.2 ∈ insert x.1 x.2.2 then (0 : ℝ) else 1)
               else
                (if p.1 ∈ insert x.1 x.2.2 ∧ p.2 ∈ insert x.1 x.2.2 then (1 : ℝ) else 0))
            else 0) =
            (∑ x ∈ idx, wt x) * budSum W E z -
            ∑ u ∈ W, ∑ S ∈ univ.filter (fun S => u ∈ S), ∑ A ∈ (W.erase u).powerset,
              wt (u, S, A) * (∑ p ∈ pairsOf W,
                if p.1 ∈ insert u A ∨ p.2 ∈ insert u A then
                  budVal (E p.1 p.2) (yPair z p.1 p.2) -
                  (if E p.1 p.2 then (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (0 : ℝ) else 1)
                   else (if p.1 ∈ insert u A ∧ p.2 ∈ insert u A then (1 : ℝ) else 0))
                else 0) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          congr 1
          exact hsum_idx _
        linarith
      obtain ⟨x0, hx0, hle0⟩ := exists_le_of_sum_mul_le idx wt fCand (budSum W E z)
        hwt_nonneg (by rw [hwt_sum]; exact hWcard_pos) havg
      refine ⟨cCand x0 hx0, ?_, ?_⟩
      · intro v hv
        have hx' : x0.1 ∈ W ∧ x0.2.2 ⊆ W.erase x0.1 := by
          simp only [idx, mem_biUnion, mem_filter, mem_univ, true_and, mem_image,
            mem_powerset] at hx0
          obtain ⟨u, hu, S, _, A, hA, heq⟩ := hx0
          cases heq; exact ⟨hu, hA⟩
        dsimp only [cCand]
        split
        · exact hx'.1
        · rename_i hnot
          exact (mem_sdiff.mp (hcRest_mem x0.1 hx'.1 x0.2.2 hx'.2 v (mem_sdiff.mpr ⟨hv, hnot⟩))).1
      · simpa [fCand, hx0] using hle0

theorem upper_from_local_tri
    (hlocal : ∀ s0 s1 s2 y0 y1 y2 t,
      0 ≤ y0 → y0 ≤ 1 → 0 ≤ y1 → y1 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 →
      max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t →
      t ≤ min y0 (min y1 y2) →
      VTri s0 s1 s2 y0 y1 y2 t ≤ DTri s0 s1 s2 y0 y1 y2 t) :
    Upper := by
  intro n E z hz
  obtain ⟨cC, _, hcC⟩ := cluster_rounding_exists E z hz n univ (by simp)
  obtain ⟨cP, _, hcP⟩ := pivot_rounding_exists E z hz hlocal n univ (by simp)
  have hcombo : (2773 / 4000 : ℝ) * kappaSum univ E z + (1227 / 4000 : ℝ) * budSum univ E z =
      (13865 / 10000 : ℝ) * lpCost E z := by
    unfold kappaSum budSum lpCost
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    have hpairs : pairsOf (univ : Finset (Fin n)) =
        univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
      unfold pairsOf; rw [Finset.univ_product_univ]
    rw [hpairs]
    apply Finset.sum_congr rfl
    intro p _
    have hy1 := (yPair_bounds hz p.1 p.2).2
    have hid := budget_combo_identity (E p.1 p.2) hy1
    have hsep : (if E p.1 p.2 then sep z p.1 p.2 else 1 - sep z p.1 p.2) =
        lpVal (E p.1 p.2) (yPair z p.1 p.2) := by
      unfold sep yPair lpVal
      cases E p.1 p.2 <;> simp
    rw [hsep, hid]
  rw [costOn_univ] at hcC hcP
  by_cases hle : cost E cC ≤ cost E cP
  · refine ⟨cC, ?_⟩
    have hleR : (cost E cC : ℝ) ≤ (cost E cP : ℝ) := Nat.cast_le.mpr hle
    nlinarith
  · refine ⟨cP, ?_⟩
    have hleR : (cost E cP : ℝ) ≤ (cost E cC : ℝ) := Nat.cast_le.mpr (le_of_not_ge hle)
    nlinarith


private lemma tri_swap01 {s0 s1 s2 : Bool} {y0 y1 y2 t : ℝ}
    (h : 0 ≤ y1 → y1 ≤ 1 → 0 ≤ y0 → y0 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 →
      max (max 0 (y1 + y0 - 1)) (max (y1 + y2 - 1) (y0 + y2 - 1)) ≤ t →
      t ≤ min y1 (min y0 y2) →
      VTri s1 s0 s2 y1 y0 y2 t ≤ DTri s1 s0 s2 y1 y0 y2 t)
    (h0l : 0 ≤ y0) (h0r : y0 ≤ 1) (h1l : 0 ≤ y1) (h1r : y1 ≤ 1)
    (h2l : 0 ≤ y2) (h2r : y2 ≤ 1)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri s0 s1 s2 y0 y1 y2 t ≤ DTri s0 s1 s2 y0 y1 y2 t := by
  rw [← VTri_swap01, ← DTri_swap01]
  refine h h1l h1r h0l h0r h2l h2r ?_ ?_
  · simp only [max_le_iff] at hlo ⊢
    exact ⟨⟨hlo.1.1, by linarith [hlo.1.2]⟩, hlo.2.2, hlo.2.1⟩
  · simp only [le_min_iff] at hhi ⊢
    exact ⟨hhi.2.1, hhi.1, hhi.2.2⟩

private lemma tri_swap12 {s0 s1 s2 : Bool} {y0 y1 y2 t : ℝ}
    (h : 0 ≤ y0 → y0 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 → 0 ≤ y1 → y1 ≤ 1 →
      max (max 0 (y0 + y2 - 1)) (max (y0 + y1 - 1) (y2 + y1 - 1)) ≤ t →
      t ≤ min y0 (min y2 y1) →
      VTri s0 s2 s1 y0 y2 y1 t ≤ DTri s0 s2 s1 y0 y2 y1 t)
    (h0l : 0 ≤ y0) (h0r : y0 ≤ 1) (h1l : 0 ≤ y1) (h1r : y1 ≤ 1)
    (h2l : 0 ≤ y2) (h2r : y2 ≤ 1)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri s0 s1 s2 y0 y1 y2 t ≤ DTri s0 s1 s2 y0 y1 y2 t := by
  rw [← VTri_swap12, ← DTri_swap12]
  refine h h0l h0r h2l h2r h1l h1r ?_ ?_
  · simp only [max_le_iff] at hlo ⊢
    exact ⟨⟨hlo.1.1, hlo.2.1⟩, hlo.1.2, by linarith [hlo.2.2]⟩
  · simp only [le_min_iff] at hhi ⊢
    exact ⟨hhi.1, hhi.2.2, hhi.2.1⟩

private lemma split_pos {y : ℝ} (hl : 0 ≤ y) (hr : y ≤ 1) :
    InPiece 0 y ∨ InPiece 1 y ∨ InPiece 2 y := by
  rcases le_total y (1 / 2 : ℝ) with h1 | h1
  · exact Or.inl ⟨hl, h1⟩
  · rcases le_total y (25 / 26 : ℝ) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h2, hr⟩)

private lemma split_neg {y : ℝ} (hl : 0 ≤ y) (hr : y ≤ 1) :
    InPiece 3 y ∨ InPiece 4 y := by
  rcases le_total y (1 / 2 : ℝ) with h1 | h1
  · exact Or.inl ⟨hl, h1⟩
  · exact Or.inr ⟨h1, hr⟩

private lemma dispatch_t {s0 s1 s2 : Bool} {y0 y1 y2 t : ℝ}
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2))
    (h0 : y1 + y2 - 1 ≤ y0 → y0 + y2 - 1 ≤ y1 → y0 + y1 - 1 ≤ y2 →
      y0 + y1 - 1 ≤ 0 → y0 + y2 - 1 ≤ 0 → y1 + y2 - 1 ≤ 0 →
      VTri s0 s1 s2 y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri s0 s1 s2 y0 y1 y2 (tExpr 0 y0 y1 y2))
    (h1 : y1 + y2 - 1 ≤ y0 → y0 + y2 - 1 ≤ y1 → y0 + y1 - 1 ≤ y2 →
      0 ≤ y0 + y1 - 1 → y2 ≤ y1 → y2 ≤ y0 →
      VTri s0 s1 s2 y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri s0 s1 s2 y0 y1 y2 (tExpr 1 y0 y1 y2))
    (h2 : y1 + y2 - 1 ≤ y0 → y0 + y2 - 1 ≤ y1 → y0 + y1 - 1 ≤ y2 →
      0 ≤ y0 + y2 - 1 → y1 ≤ y2 → y1 ≤ y0 →
      VTri s0 s1 s2 y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri s0 s1 s2 y0 y1 y2 (tExpr 2 y0 y1 y2))
    (h3 : y1 + y2 - 1 ≤ y0 → y0 + y2 - 1 ≤ y1 → y0 + y1 - 1 ≤ y2 →
      0 ≤ y1 + y2 - 1 → y0 ≤ y2 → y0 ≤ y1 →
      VTri s0 s1 s2 y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri s0 s1 s2 y0 y1 y2 (tExpr 3 y0 y1 y2))
    (h4 : y1 + y2 - 1 ≤ y0 → y0 + y2 - 1 ≤ y1 → y0 + y1 - 1 ≤ y2 →
      y0 ≤ y1 → y0 ≤ y2 →
      VTri s0 s1 s2 y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri s0 s1 s2 y0 y1 y2 (tExpr 4 y0 y1 y2))
    (h5 : y1 + y2 - 1 ≤ y0 → y0 + y2 - 1 ≤ y1 → y0 + y1 - 1 ≤ y2 →
      y1 ≤ y0 → y1 ≤ y2 →
      VTri s0 s1 s2 y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri s0 s1 s2 y0 y1 y2 (tExpr 5 y0 y1 y2))
    (h6 : y1 + y2 - 1 ≤ y0 → y0 + y2 - 1 ≤ y1 → y0 + y1 - 1 ≤ y2 →
      y2 ≤ y0 → y2 ≤ y1 →
      VTri s0 s1 s2 y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri s0 s1 s2 y0 y1 y2 (tExpr 6 y0 y1 y2)) :
    VTri s0 s1 s2 y0 y1 y2 t ≤ DTri s0 s1 s2 y0 y1 y2 t := by
  have htr : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤
      min y0 (min y1 y2) := le_trans hlo hhi
  simp only [max_le_iff, le_min_iff] at htr
  have htri0 : y1 + y2 - 1 ≤ y0 := htr.1.2.2
  have htri1 : y0 + y2 - 1 ≤ y1 := htr.2.1.2.1
  have htri2 : y0 + y1 - 1 ≤ y2 := htr.2.2.1.2
  refine DTri_VTri_affine_t s0 s1 s2 y0 y1 y2 _ _ t hlo hhi ?_ ?_
  · rcases max_choice (max (0 : ℝ) (y0 + y1 - 1))
        (max (y0 + y2 - 1) (y1 + y2 - 1)) with hm1 | hm1
    · rw [hm1]
      have hge : max (y0 + y2 - 1) (y1 + y2 - 1) ≤ max (0 : ℝ) (y0 + y1 - 1) := by
        rw [← hm1]; exact le_max_right _ _
      rcases max_choice (0 : ℝ) (y0 + y1 - 1) with hm2 | hm2
      · rw [hm2] at hge ⊢
        have h01 : y0 + y1 - 1 ≤ 0 := by rw [← hm2]; exact le_max_right _ _
        simp only [max_le_iff] at hge
        exact h0 htri0 htri1 htri2 h01 hge.1 hge.2
      · rw [hm2] at hge ⊢
        have h01 : 0 ≤ y0 + y1 - 1 := by rw [← hm2]; exact le_max_left _ _
        simp only [max_le_iff] at hge
        exact h1 htri0 htri1 htri2 h01 (by linarith) (by linarith)
    · rw [hm1]
      have hge : max (0 : ℝ) (y0 + y1 - 1) ≤ max (y0 + y2 - 1) (y1 + y2 - 1) := by
        rw [← hm1]; exact le_max_left _ _
      rcases max_choice (y0 + y2 - 1) (y1 + y2 - 1) with hm2 | hm2
      · rw [hm2] at hge ⊢
        have h12 : y1 + y2 - 1 ≤ y0 + y2 - 1 := by rw [← hm2]; exact le_max_right _ _
        simp only [max_le_iff] at hge
        exact h2 htri0 htri1 htri2 hge.1 (by linarith) (by linarith)
      · rw [hm2] at hge ⊢
        have h02 : y0 + y2 - 1 ≤ y1 + y2 - 1 := by rw [← hm2]; exact le_max_left _ _
        simp only [max_le_iff] at hge
        exact h3 htri0 htri1 htri2 hge.1 (by linarith) (by linarith)
  · rcases min_choice y0 (min y1 y2) with hm1 | hm1
    · rw [hm1]
      have hle : y0 ≤ min y1 y2 := by rw [← hm1]; exact min_le_right _ _
      simp only [le_min_iff] at hle
      exact h4 htri0 htri1 htri2 hle.1 hle.2
    · rw [hm1]
      have hle : min y1 y2 ≤ y0 := by rw [← hm1]; exact min_le_left _ _
      rcases min_choice y1 y2 with hm2 | hm2
      · rw [hm2] at hle ⊢
        have h12 : y1 ≤ y2 := by rw [← hm2]; exact min_le_right _ _
        exact h5 htri0 htri1 htri2 hle h12
      · rw [hm2] at hle ⊢
        have h21 : y2 ≤ y1 := by rw [← hm2]; exact min_le_left _ _
        exact h6 htri0 htri1 htri2 hle h21

private theorem cert_box_0 :
    checkBoxH 0 0 0 0 2 0 1 0 1 0 1 = true := rfl

private theorem cert_box_1 :
    checkBoxH 0 0 0 1 2 0 1 0 1 0 1 = true := rfl

private theorem cert_simp_0 :
    checkSimpH 0 0 0 4 4
      ⟨0, 0, 0, 1⟩
      ⟨0, 0, 2, 1⟩
      ⟨0, 2, 2, 1⟩ = true := rfl

private theorem cert_simp_1 :
    checkSimpH 0 0 0 4 16
      ⟨4, 0, 0, 5⟩
      ⟨4, 0, 8, 5⟩
      ⟨4, 8, 8, 5⟩ = true := rfl

private theorem cert_simp_2 :
    checkSimpH 0 0 0 4 16
      ⟨5, 0, 0, 6⟩
      ⟨5, 0, 8, 6⟩
      ⟨5, 8, 8, 6⟩ = true := rfl

private theorem cert_simp_3 :
    checkSimpH 0 0 0 4 8
      ⟨3, 0, 0, 4⟩
      ⟨3, 0, 4, 4⟩
      ⟨3, 4, 4, 4⟩ = true := rfl

private theorem cert_simp_4 :
    checkSimpH 0 0 0 4 4
      ⟨0, 0, 0, 1⟩
      ⟨0, 2, 2, 1⟩
      ⟨0, 0, 2, 1⟩ = true := rfl

private theorem cert_simp_5 :
    checkSimpH 0 0 0 4 16
      ⟨4, 0, 0, 5⟩
      ⟨4, 8, 8, 5⟩
      ⟨4, 0, 8, 5⟩ = true := rfl

private theorem cert_simp_6 :
    checkSimpH 0 0 0 4 16
      ⟨5, 0, 0, 6⟩
      ⟨5, 8, 8, 6⟩
      ⟨5, 0, 8, 6⟩ = true := rfl

private theorem cert_simp_7 :
    checkSimpH 0 0 0 4 8
      ⟨3, 0, 0, 4⟩
      ⟨3, 4, 4, 4⟩
      ⟨3, 0, 4, 4⟩ = true := rfl

private theorem cert_box_2 :
    checkBoxH 0 0 1 0 52 0 13 0 26 26 50 = true := rfl

private theorem cert_box_3 :
    checkBoxH 0 0 1 0 8 2 3 0 4 4 6 = true := rfl

private theorem cert_box_4 :
    checkBoxH 0 0 1 0 8 3 4 0 4 4 5 = true := rfl

private theorem cert_box_5 :
    checkBoxH 0 0 1 1 2 1 1 1 1 1 1 = true := rfl

private theorem cert_box_6 :
    checkBoxH 0 0 1 2 26 0 13 0 13 13 25 = true := rfl

private theorem cert_box_7 :
    checkBoxH 0 0 1 4 52 0 13 0 26 26 50 = true := rfl

private theorem cert_box_8 :
    checkBoxH 0 0 1 4 52 13 26 13 26 26 50 = true := rfl

private theorem cert_box_9 :
    checkBoxH 0 0 1 6 2 1 1 1 1 1 1 = true := rfl

private theorem cert_box_10 :
    checkBoxH 0 0 2 0 26 0 1 0 1 25 26 = true := rfl

private theorem cert_box_11 :
    checkBoxH 0 0 2 2 26 0 13 0 13 25 26 = true := rfl

private theorem cert_box_12 :
    checkBoxH 0 0 2 4 26 0 13 0 13 25 26 = true := rfl

private theorem cert_box_13 :
    checkBoxH 0 1 1 0 2 0 1 1 1 1 1 = true := rfl

private theorem cert_box_14 :
    checkBoxH 0 1 1 1 26 13 13 13 25 13 13 = true := rfl

private theorem cert_box_15 :
    checkBoxH 0 1 1 3 26 0 13 13 19 13 25 = true := rfl

private theorem cert_box_16 :
    checkBoxH 0 1 1 3 26 6 13 19 22 13 20 = true := rfl

private theorem cert_box_17 :
    checkBoxH 0 1 1 3 26 9 13 22 25 13 17 = true := rfl

private theorem cert_simp_8 :
    checkSimpH 0 1 1 4 26
      ⟨0, 12, 12, 13⟩
      ⟨13, 13, 25, 13⟩
      ⟨13, 25, 13, 13⟩ = true := rfl

private theorem cert_simp_9 :
    checkSimpH 0 1 1 4 26
      ⟨12, 12, 13, 13⟩
      ⟨13, 25, 13, 25⟩
      ⟨25, 13, 13, 13⟩ = true := rfl

private theorem cert_simp_10 :
    checkSimpH 0 1 1 4 26
      ⟨12, 13, 13, 13⟩
      ⟨13, 13, 13, 25⟩
      ⟨25, 13, 25, 13⟩ = true := rfl

private theorem cert_simp_11 :
    checkSimpH 0 1 1 4 26
      ⟨12, 12, 13, 13⟩
      ⟨13, 25, 25, 25⟩
      ⟨25, 13, 13, 14⟩ = true := rfl

private theorem cert_simp_12 :
    checkSimpH 0 1 1 4 26
      ⟨12, 13, 13, 13⟩
      ⟨13, 13, 25, 25⟩
      ⟨25, 25, 13, 14⟩ = true := rfl

private theorem cert_simp_13 :
    checkSimpH 0 1 1 4 26
      ⟨12, 13, 13, 13⟩
      ⟨13, 13, 14, 25⟩
      ⟨25, 25, 25, 14⟩ = true := rfl

private theorem cert_box_18 :
    checkBoxH 0 1 1 5 26 13 13 13 13 13 25 = true := rfl

private theorem cert_box_19 :
    checkBoxH 0 1 2 2 26 13 13 13 13 25 26 = true := rfl

private theorem cert_box_20 :
    checkBoxH 0 1 2 3 26 12 13 13 14 25 26 = true := rfl

private theorem cert_box_21 :
    checkBoxH 0 1 2 4 26 12 13 13 14 25 26 = true := rfl

private theorem cert_box_22 :
    checkBoxH 0 1 2 5 26 13 13 13 13 25 26 = true := rfl

private theorem cert_box_23 :
    checkBoxH 1 1 1 0 2 1 1 1 1 1 1 = true := rfl

private theorem cert_simp_14 :
    checkSimpH 1 1 1 1 26
      ⟨13, 13, 25, 16⟩
      ⟨13, 25, 13, 16⟩
      ⟨13, 13, 13, 16⟩ = true := rfl

private theorem cert_simp_15 :
    checkSimpH 1 1 1 1 52
      ⟨32, 26, 50, 35⟩
      ⟨32, 50, 26, 35⟩
      ⟨32, 26, 26, 35⟩ = true := rfl

private theorem cert_simp_16 :
    checkSimpH 1 1 1 1 52
      ⟨35, 26, 50, 38⟩
      ⟨35, 50, 26, 38⟩
      ⟨35, 26, 26, 38⟩ = true := rfl

private theorem cert_simp_17 :
    checkSimpH 1 1 1 1 26
      ⟨19, 13, 25, 25⟩
      ⟨19, 25, 13, 25⟩
      ⟨19, 13, 13, 25⟩ = true := rfl

private theorem cert_simp_18 :
    checkSimpH 1 1 1 1 26
      ⟨13, 25, 25, 25⟩
      ⟨25, 13, 25, 25⟩
      ⟨13, 13, 24, 25⟩ = true := rfl

private theorem cert_simp_19 :
    checkSimpH 1 1 1 1 26
      ⟨13, 25, 25, 25⟩
      ⟨25, 13, 14, 25⟩
      ⟨13, 13, 13, 24⟩ = true := rfl

private theorem cert_simp_20 :
    checkSimpH 1 1 1 1 26
      ⟨13, 14, 25, 25⟩
      ⟨25, 25, 14, 25⟩
      ⟨13, 13, 13, 24⟩ = true := rfl

private theorem cert_simp_21 :
    checkSimpH 1 1 1 4 26
      ⟨13, 13, 13, 24⟩
      ⟨13, 14, 25, 25⟩
      ⟨25, 25, 14, 25⟩ = true := rfl

private theorem cert_simp_22 :
    checkSimpH 1 1 1 4 26
      ⟨13, 13, 13, 24⟩
      ⟨13, 25, 25, 25⟩
      ⟨25, 13, 14, 25⟩ = true := rfl

private theorem cert_simp_23 :
    checkSimpH 1 1 1 4 26
      ⟨13, 13, 24, 25⟩
      ⟨13, 25, 25, 25⟩
      ⟨25, 13, 25, 25⟩ = true := rfl

private theorem cert_simp_24 :
    checkSimpH 1 1 1 4 26
      ⟨13, 13, 13, 25⟩
      ⟨13, 13, 25, 25⟩
      ⟨13, 25, 13, 25⟩ = true := rfl

private theorem cert_box_24 :
    checkBoxH 1 1 2 1 26 25 25 25 25 25 25 = true := rfl

private theorem cert_box_25 :
    checkBoxH 1 1 2 2 26 13 16 13 16 25 26 = true := rfl

private theorem cert_box_26 :
    checkBoxH 1 1 2 2 26 16 19 15 19 25 26 = true := rfl

private theorem cert_box_27 :
    checkBoxH 1 1 2 2 26 19 22 18 22 25 26 = true := rfl

private theorem cert_box_28 :
    checkBoxH 1 1 2 2 26 22 25 21 25 25 26 = true := rfl

private theorem cert_box_29 :
    checkBoxH 1 1 2 4 26 13 16 13 17 25 26 = true := rfl

private theorem cert_box_30 :
    checkBoxH 1 1 2 4 26 16 19 16 20 25 26 = true := rfl

private theorem cert_box_31 :
    checkBoxH 1 1 2 4 26 19 22 19 23 25 26 = true := rfl

private theorem cert_box_32 :
    checkBoxH 1 1 2 4 26 22 25 22 25 25 26 = true := rfl

private theorem cert_box_33 :
    checkBoxH 1 1 2 6 26 25 25 25 25 25 25 = true := rfl

private theorem cert_box_34 :
    checkBoxH 1 2 2 1 26 25 25 25 26 25 25 = true := rfl

private theorem cert_box_35 :
    checkBoxH 1 2 2 3 26 24 25 25 26 25 26 = true := rfl

private theorem cert_box_36 :
    checkBoxH 1 2 2 4 26 24 25 25 26 25 26 = true := rfl

private theorem cert_box_37 :
    checkBoxH 1 2 2 5 26 25 25 25 25 25 26 = true := rfl

private theorem cert_box_38 :
    checkBoxH 2 2 2 1 26 25 26 25 26 25 26 = true := rfl

private theorem cert_box_39 :
    checkBoxH 2 2 2 4 26 25 26 25 26 25 26 = true := rfl

private theorem cert_box_40 :
    checkBoxH 0 0 3 0 2 0 1 0 1 0 1 = true := rfl

private theorem cert_box_41 :
    checkBoxH 0 0 3 1 2 0 1 0 1 0 1 = true := rfl

private theorem cert_box_42 :
    checkBoxH 0 0 3 2 2 0 1 0 1 0 1 = true := rfl

private theorem cert_simp_25 :
    checkSimpH 0 0 3 4 2
      ⟨0, 0, 0, 1⟩
      ⟨0, 0, 1, 1⟩
      ⟨0, 1, 1, 1⟩ = true := rfl

private theorem cert_simp_26 :
    checkSimpH 0 0 3 4 2
      ⟨0, 0, 0, 1⟩
      ⟨0, 1, 1, 1⟩
      ⟨0, 0, 1, 1⟩ = true := rfl

private theorem cert_simp_27 :
    checkSimpH 0 0 3 6 2
      ⟨0, 0, 1, 1⟩
      ⟨0, 1, 1, 1⟩
      ⟨0, 0, 0, 1⟩ = true := rfl

private theorem cert_simp_28 :
    checkSimpH 0 0 3 6 2
      ⟨0, 1, 1, 1⟩
      ⟨0, 0, 1, 1⟩
      ⟨0, 0, 0, 1⟩ = true := rfl

private theorem cert_box_43 :
    checkBoxH 0 0 4 0 2 0 1 0 1 1 2 = true := rfl

private theorem cert_box_44 :
    checkBoxH 0 0 4 1 2 0 1 0 1 1 2 = true := rfl

private theorem cert_box_45 :
    checkBoxH 0 0 4 2 2 0 1 0 1 1 2 = true := rfl

private theorem cert_box_46 :
    checkBoxH 0 0 4 4 2 0 1 0 1 1 2 = true := rfl

private theorem cert_box_47 :
    checkBoxH 0 0 4 6 2 1 1 1 1 1 1 = true := rfl

private theorem cert_box_48 :
    checkBoxH 0 1 3 0 104 0 13 52 100 0 52 = true := rfl

private theorem cert_box_49 :
    checkBoxH 0 1 3 0 8 1 2 4 7 1 4 = true := rfl

private theorem cert_box_50 :
    checkBoxH 0 1 3 0 4 1 2 2 3 1 2 = true := rfl

private theorem cert_box_51 :
    checkBoxH 0 1 3 0 26 0 1 13 25 0 1 = true := rfl

private theorem cert_simp_29 :
    checkSimpH 0 1 3 0 26
      ⟨0, 1, 13, 13⟩
      ⟨13, 25, 13, 13⟩
      ⟨0, 1, 0, 13⟩ = true := rfl

private theorem cert_simp_30 :
    checkSimpH 0 1 3 0 26
      ⟨0, 1, 1, 7⟩
      ⟨13, 25, 25, 19⟩
      ⟨0, 0, 1, 0⟩ = true := rfl

private theorem cert_simp_31 :
    checkSimpH 0 1 3 0 26
      ⟨0, 7, 1, 10⟩
      ⟨13, 19, 25, 16⟩
      ⟨0, 0, 1, 0⟩ = true := rfl

private theorem cert_simp_32 :
    checkSimpH 0 1 3 0 104
      ⟨0, 40, 4, 43⟩
      ⟨52, 64, 100, 61⟩
      ⟨0, 0, 4, 0⟩ = true := rfl

private theorem cert_simp_33 :
    checkSimpH 0 1 3 0 104
      ⟨0, 43, 4, 46⟩
      ⟨52, 61, 100, 58⟩
      ⟨0, 0, 4, 0⟩ = true := rfl

private theorem cert_simp_34 :
    checkSimpH 0 1 3 0 52
      ⟨0, 23, 2, 26⟩
      ⟨26, 29, 50, 26⟩
      ⟨0, 0, 2, 0⟩ = true := rfl

private theorem cert_simp_35 :
    checkSimpH 0 1 3 1 26
      ⟨1, 13, 13, 13⟩
      ⟨25, 13, 25, 25⟩
      ⟨1, 13, 12, 13⟩ = true := rfl

private theorem cert_simp_36 :
    checkSimpH 0 1 3 1 26
      ⟨1, 1, 13, 13⟩
      ⟨25, 25, 13, 25⟩
      ⟨0, 1, 13, 12⟩ = true := rfl

private theorem cert_simp_37 :
    checkSimpH 0 1 3 1 208
      ⟨8, 56, 20, 104⟩
      ⟨200, 152, 188, 200⟩
      ⟨0, 0, 13, 96⟩ = true := rfl

private theorem cert_simp_38 :
    checkSimpH 0 1 3 1 208
      ⟨56, 80, 20, 104⟩
      ⟨152, 128, 188, 200⟩
      ⟨0, 0, 13, 96⟩ = true := rfl

private theorem cert_simp_39 :
    checkSimpH 0 1 3 1 208
      ⟨80, 86, 20, 104⟩
      ⟨128, 122, 188, 200⟩
      ⟨0, 0, 13, 96⟩ = true := rfl

private theorem cert_simp_40 :
    checkSimpH 0 1 3 1 208
      ⟨86, 92, 20, 104⟩
      ⟨122, 116, 188, 200⟩
      ⟨0, 0, 13, 96⟩ = true := rfl

private theorem cert_simp_41 :
    checkSimpH 0 1 3 1 208
      ⟨92, 104, 20, 104⟩
      ⟨116, 104, 188, 200⟩
      ⟨0, 0, 13, 96⟩ = true := rfl

private theorem cert_simp_42 :
    checkSimpH 0 1 3 1 208
      ⟨20, 104, 32, 104⟩
      ⟨188, 104, 176, 200⟩
      ⟨13, 0, 26, 96⟩ = true := rfl

private theorem cert_simp_43 :
    checkSimpH 0 1 3 1 104
      ⟨16, 52, 28, 52⟩
      ⟨88, 52, 76, 100⟩
      ⟨13, 0, 26, 48⟩ = true := rfl

private theorem cert_simp_44 :
    checkSimpH 0 1 3 1 52
      ⟨14, 26, 26, 26⟩
      ⟨38, 26, 26, 50⟩
      ⟨13, 0, 26, 24⟩ = true := rfl

private theorem cert_box_52 :
    checkBoxH 0 1 3 2 2 1 1 1 1 1 1 = true := rfl

private theorem cert_box_53 :
    checkBoxH 0 1 3 3 26 0 7 19 25 1 7 = true := rfl

private theorem cert_box_54 :
    checkBoxH 0 1 3 3 26 0 13 13 25 7 13 = true := rfl

private theorem cert_box_55 :
    checkBoxH 0 1 3 4 104 0 13 52 100 0 52 = true := rfl

private theorem cert_box_56 :
    checkBoxH 0 1 3 4 104 13 26 52 100 13 52 = true := rfl

private theorem cert_box_57 :
    checkBoxH 0 1 3 4 208 52 65 104 200 52 104 = true := rfl

private theorem cert_box_58 :
    checkBoxH 0 1 3 4 208 65 78 104 200 65 104 = true := rfl

private theorem cert_box_59 :
    checkBoxH 0 1 3 4 208 78 91 104 200 78 104 = true := rfl

private theorem cert_box_60 :
    checkBoxH 0 1 3 4 208 91 104 104 200 91 104 = true := rfl

private theorem cert_box_61 :
    checkBoxH 0 1 3 5 2 1 1 1 1 1 1 = true := rfl

private theorem cert_simp_45 :
    checkSimpH 0 1 3 6 26
      ⟨0, 12, 13, 13⟩
      ⟨13, 25, 13, 13⟩
      ⟨0, 12, 0, 13⟩ = true := rfl

private theorem cert_simp_46 :
    checkSimpH 0 1 3 6 26
      ⟨12, 13, 13, 13⟩
      ⟨25, 13, 13, 25⟩
      ⟨12, 0, 13, 12⟩ = true := rfl

private theorem cert_box_62 :
    checkBoxH 0 1 3 6 26 12 13 13 25 12 13 = true := rfl

private theorem cert_simp_47 :
    checkSimpH 0 1 3 6 26
      ⟨0, 0, 1, 12⟩
      ⟨13, 25, 25, 25⟩
      ⟨0, 0, 0, 12⟩ = true := rfl

private theorem cert_simp_48 :
    checkSimpH 0 1 3 6 26
      ⟨0, 1, 12, 13⟩
      ⟨13, 25, 25, 25⟩
      ⟨0, 0, 12, 12⟩ = true := rfl

private theorem cert_simp_49 :
    checkSimpH 0 1 3 6 52
      ⟨0, 1, 26, 26⟩
      ⟨26, 38, 26, 50⟩
      ⟨0, 0, 0, 24⟩ = true := rfl

private theorem cert_simp_50 :
    checkSimpH 0 1 3 6 104
      ⟨2, 3, 52, 52⟩
      ⟨76, 88, 52, 100⟩
      ⟨0, 0, 0, 48⟩ = true := rfl

private theorem cert_simp_51 :
    checkSimpH 0 1 3 6 104
      ⟨3, 4, 28, 52⟩
      ⟨88, 100, 76, 100⟩
      ⟨0, 0, 0, 48⟩ = true := rfl

private theorem cert_simp_52 :
    checkSimpH 0 1 3 6 104
      ⟨3, 28, 40, 52⟩
      ⟨88, 76, 64, 100⟩
      ⟨0, 0, 0, 48⟩ = true := rfl

private theorem cert_simp_53 :
    checkSimpH 0 1 3 6 104
      ⟨3, 40, 43, 52⟩
      ⟨88, 64, 61, 100⟩
      ⟨0, 0, 0, 48⟩ = true := rfl

private theorem cert_simp_54 :
    checkSimpH 0 1 3 6 104
      ⟨3, 43, 46, 52⟩
      ⟨88, 61, 58, 100⟩
      ⟨0, 0, 0, 48⟩ = true := rfl

private theorem cert_simp_55 :
    checkSimpH 0 1 3 6 104
      ⟨3, 46, 52, 52⟩
      ⟨88, 58, 52, 100⟩
      ⟨0, 0, 0, 48⟩ = true := rfl

private theorem cert_box_63 :
    checkBoxH 0 1 4 0 26 0 13 13 25 13 26 = true := rfl

private theorem cert_box_64 :
    checkBoxH 0 1 4 1 26 0 13 13 25 13 26 = true := rfl

private theorem cert_box_65 :
    checkBoxH 0 1 4 2 26 0 13 13 25 13 26 = true := rfl

private theorem cert_box_66 :
    checkBoxH 0 1 4 3 26 0 13 13 25 13 26 = true := rfl

private theorem cert_box_67 :
    checkBoxH 0 1 4 4 26 0 13 13 25 13 26 = true := rfl

private theorem cert_box_68 :
    checkBoxH 0 1 4 5 26 0 13 13 25 13 26 = true := rfl

private theorem cert_box_69 :
    checkBoxH 0 1 4 6 26 13 13 13 25 13 13 = true := rfl

private theorem cert_box_70 :
    checkBoxH 0 2 3 0 26 0 1 25 26 0 1 = true := rfl

private theorem cert_box_71 :
    checkBoxH 0 2 3 1 104 0 13 100 104 0 13 = true := rfl

private theorem cert_box_72 :
    checkBoxH 0 2 3 1 104 13 26 100 104 9 26 = true := rfl

private theorem cert_box_73 :
    checkBoxH 0 2 3 1 104 26 39 100 104 22 39 = true := rfl

private theorem cert_box_74 :
    checkBoxH 0 2 3 1 104 39 52 100 104 35 52 = true := rfl

private theorem cert_box_75 :
    checkBoxH 0 2 3 3 104 0 13 100 104 0 17 = true := rfl

private theorem cert_box_76 :
    checkBoxH 0 2 3 3 104 13 26 100 104 13 30 = true := rfl

private theorem cert_box_77 :
    checkBoxH 0 2 3 3 104 26 39 100 104 26 43 = true := rfl

private theorem cert_box_78 :
    checkBoxH 0 2 3 3 104 39 52 100 104 39 52 = true := rfl

private theorem cert_box_79 :
    checkBoxH 0 2 3 4 104 0 13 100 104 0 17 = true := rfl

private theorem cert_box_80 :
    checkBoxH 0 2 3 4 104 13 26 100 104 13 30 = true := rfl

private theorem cert_box_81 :
    checkBoxH 0 2 3 4 104 26 39 100 104 26 43 = true := rfl

private theorem cert_box_82 :
    checkBoxH 0 2 3 4 104 39 52 100 104 39 52 = true := rfl

private theorem cert_box_83 :
    checkBoxH 0 2 3 6 104 0 13 100 104 0 13 = true := rfl

private theorem cert_box_84 :
    checkBoxH 0 2 3 6 104 13 26 100 104 9 26 = true := rfl

private theorem cert_box_85 :
    checkBoxH 0 2 3 6 104 26 39 100 104 22 39 = true := rfl

private theorem cert_box_86 :
    checkBoxH 0 2 3 6 104 39 52 100 104 35 52 = true := rfl

private theorem cert_box_87 :
    checkBoxH 0 2 4 1 26 0 13 25 26 13 26 = true := rfl

private theorem cert_box_88 :
    checkBoxH 0 2 4 3 26 0 13 25 26 13 26 = true := rfl

private theorem cert_box_89 :
    checkBoxH 0 2 4 4 26 0 13 25 26 13 26 = true := rfl

private theorem cert_box_90 :
    checkBoxH 0 2 4 6 26 0 13 25 26 13 26 = true := rfl

private theorem cert_box_91 :
    checkBoxH 1 1 3 0 2 1 1 1 1 0 1 = true := rfl

private theorem cert_simp_56 :
    checkSimpH 1 1 3 1 26
      ⟨13, 13, 13, 25⟩
      ⟨13, 13, 25, 13⟩
      ⟨0, 13, 12, 12⟩ = true := rfl

private theorem cert_box_92 :
    checkBoxH 1 1 3 1 26 13 19 13 25 12 13 = true := rfl

private theorem cert_box_93 :
    checkBoxH 1 1 3 1 26 19 25 13 19 12 13 = true := rfl

private theorem cert_box_94 :
    checkBoxH 1 1 3 1 26 13 19 13 25 12 13 = true := rfl

private theorem cert_box_95 :
    checkBoxH 1 1 3 1 52 38 50 26 38 25 26 = true := rfl

private theorem cert_box_96 :
    checkBoxH 1 1 3 1 26 13 19 19 25 12 13 = true := rfl

private theorem cert_box_97 :
    checkBoxH 1 1 3 1 26 19 25 13 20 12 13 = true := rfl

private theorem cert_box_98 :
    checkBoxH 1 1 3 2 26 13 25 13 13 13 13 = true := rfl

private theorem cert_box_99 :
    checkBoxH 1 1 3 4 26 13 13 13 25 13 13 = true := rfl

private theorem cert_simp_57 :
    checkSimpH 1 1 3 6 26
      ⟨13, 13, 13, 25⟩
      ⟨13, 13, 25, 13⟩
      ⟨0, 13, 12, 12⟩ = true := rfl

private theorem cert_box_100 :
    checkBoxH 1 1 3 6 26 13 19 13 25 12 13 = true := rfl

private theorem cert_box_101 :
    checkBoxH 1 1 3 6 26 19 25 13 19 12 13 = true := rfl

private theorem cert_box_102 :
    checkBoxH 1 1 3 6 26 13 19 13 25 12 13 = true := rfl

private theorem cert_box_103 :
    checkBoxH 1 1 3 6 52 38 50 26 38 25 26 = true := rfl

private theorem cert_box_104 :
    checkBoxH 1 1 3 6 26 13 19 19 25 12 13 = true := rfl

private theorem cert_box_105 :
    checkBoxH 1 1 3 6 26 19 25 13 20 12 13 = true := rfl

private theorem cert_box_106 :
    checkBoxH 1 1 4 0 26 13 25 13 25 13 26 = true := rfl

private theorem cert_box_107 :
    checkBoxH 1 1 4 1 26 13 25 13 25 13 26 = true := rfl

private theorem cert_box_108 :
    checkBoxH 1 1 4 2 26 13 25 13 25 13 26 = true := rfl

private theorem cert_box_109 :
    checkBoxH 1 1 4 4 26 13 25 13 25 13 26 = true := rfl

private theorem cert_box_110 :
    checkBoxH 1 1 4 6 26 13 16 13 25 13 16 = true := rfl

private theorem cert_box_111 :
    checkBoxH 1 1 4 6 26 16 19 13 25 13 19 = true := rfl

private theorem cert_box_112 :
    checkBoxH 1 1 4 6 26 19 25 13 25 13 25 = true := rfl

private theorem cert_box_113 :
    checkBoxH 1 2 3 1 26 13 14 25 26 12 13 = true := rfl

private theorem cert_box_114 :
    checkBoxH 1 2 3 3 26 13 13 25 26 13 13 = true := rfl

private theorem cert_box_115 :
    checkBoxH 1 2 3 4 26 13 13 25 26 13 13 = true := rfl

private theorem cert_box_116 :
    checkBoxH 1 2 3 6 26 13 14 25 26 12 13 = true := rfl

private theorem cert_box_117 :
    checkBoxH 1 2 4 1 26 13 25 25 26 13 26 = true := rfl

private theorem cert_box_118 :
    checkBoxH 1 2 4 2 26 13 25 25 26 13 26 = true := rfl

private theorem cert_box_119 :
    checkBoxH 1 2 4 3 26 13 25 25 26 13 26 = true := rfl

private theorem cert_box_120 :
    checkBoxH 1 2 4 4 26 13 25 25 26 13 26 = true := rfl

private theorem cert_box_121 :
    checkBoxH 1 2 4 5 26 13 25 25 26 13 26 = true := rfl

private theorem cert_box_122 :
    checkBoxH 1 2 4 6 26 13 25 25 26 13 26 = true := rfl

private theorem cert_box_123 :
    checkBoxH 2 2 4 1 26 25 26 25 26 13 26 = true := rfl

private theorem cert_box_124 :
    checkBoxH 2 2 4 2 26 25 26 25 26 13 26 = true := rfl

private theorem cert_box_125 :
    checkBoxH 2 2 4 4 26 25 26 25 26 13 26 = true := rfl

private theorem cert_box_126 :
    checkBoxH 2 2 4 6 26 25 26 25 26 13 26 = true := rfl

private theorem cert_box_127 :
    checkBoxH 0 3 3 0 2 0 1 0 1 0 1 = true := rfl

private theorem cert_box_128 :
    checkBoxH 0 3 4 0 2 0 1 0 1 1 2 = true := rfl

private theorem cert_box_129 :
    checkBoxH 0 4 4 0 2 0 1 1 2 1 2 = true := rfl

private theorem cert_box_130 :
    checkBoxH 1 3 3 0 26 13 25 0 13 0 13 = true := rfl

private theorem cert_box_131 :
    checkBoxH 1 3 4 0 26 13 25 0 13 13 26 = true := rfl

private theorem cert_box_132 :
    checkBoxH 1 4 4 0 26 13 25 13 26 13 26 = true := rfl

private theorem cert_box_133 :
    checkBoxH 2 3 3 0 26 25 26 0 13 0 13 = true := rfl

private theorem cert_box_134 :
    checkBoxH 2 3 4 0 26 25 26 0 13 13 26 = true := rfl

private theorem cert_box_135 :
    checkBoxH 2 4 4 0 26 25 26 13 26 13 26 = true := rfl

private theorem cert_box_136 :
    checkBoxH 3 3 3 0 2 0 1 0 1 0 1 = true := rfl

private theorem cert_box_137 :
    checkBoxH 3 3 4 0 2 0 1 0 1 1 2 = true := rfl

private theorem cert_box_138 :
    checkBoxH 3 4 4 0 2 0 1 1 2 1 2 = true := rfl

private theorem cert_box_139 :
    checkBoxH 4 4 4 0 2 1 2 1 2 1 2 = true := rfl

private lemma leaf_0 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 0) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 0) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 0) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 0) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
  refine bisect_03 ?_ ?_
  ·
    intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    refine checkSimpH_sound 0 0 0 4 4
      ⟨0, 0, 0, 1⟩
      ⟨0, 0, 2, 1⟩
      ⟨0, 2, 2, 1⟩ cert_simp_0
      u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
  ·
    refine bisect_03 ?_ ?_
    ·
      refine bisect_03 ?_ ?_
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 0 0 0 4 16
          ⟨4, 0, 0, 5⟩
          ⟨4, 0, 8, 5⟩
          ⟨4, 8, 8, 5⟩ cert_simp_1
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 0 0 0 4 16
          ⟨5, 0, 0, 6⟩
          ⟨5, 0, 8, 6⟩
          ⟨5, 8, 8, 6⟩ cert_simp_2
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ·
      intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      refine checkSimpH_sound 0 0 0 4 8
        ⟨3, 0, 0, 4⟩
        ⟨3, 0, 4, 4⟩
        ⟨3, 4, 4, 4⟩ cert_simp_3
        u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_1 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 0) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 0) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 0) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 0) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
  refine bisect_03 ?_ ?_
  ·
    intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    refine checkSimpH_sound 0 0 0 4 4
      ⟨0, 0, 0, 1⟩
      ⟨0, 2, 2, 1⟩
      ⟨0, 0, 2, 1⟩ cert_simp_4
      u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
  ·
    refine bisect_03 ?_ ?_
    ·
      refine bisect_03 ?_ ?_
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 0 0 0 4 16
          ⟨4, 0, 0, 5⟩
          ⟨4, 8, 8, 5⟩
          ⟨4, 0, 8, 5⟩ cert_simp_5
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 0 0 0 4 16
          ⟨5, 0, 0, 6⟩
          ⟨5, 8, 8, 6⟩
          ⟨5, 0, 8, 6⟩ cert_simp_6
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ·
      intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      refine checkSimpH_sound 0 0 0 4 8
        ⟨3, 0, 0, 4⟩
        ⟨3, 4, 4, 4⟩
        ⟨3, 0, 4, 4⟩ cert_simp_7
        u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_2 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (6 / 13 : ℝ) +
      u2 * (6 / 13 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (6 / 13 : ℝ) + u2 * (6 / 13 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 1 4 26
    ⟨0, 12, 12, 13⟩
    ⟨13, 13, 25, 13⟩
    ⟨13, 25, 13, 13⟩ cert_simp_8
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_3 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (6 / 13 : ℝ) + u1 * (6 / 13 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (6 / 13 : ℝ) + u1 * (6 / 13 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 1 4 26
    ⟨12, 12, 13, 13⟩
    ⟨13, 25, 13, 25⟩
    ⟨25, 13, 13, 13⟩ cert_simp_9
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_4 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (6 / 13 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (6 / 13 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 1 4 26
    ⟨12, 13, 13, 13⟩
    ⟨13, 13, 13, 25⟩
    ⟨25, 13, 25, 13⟩ cert_simp_10
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_5 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (6 / 13 : ℝ) + u1 * (6 / 13 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (7 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (6 / 13 : ℝ) + u1 * (6 / 13 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (7 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 1 4 26
    ⟨12, 12, 13, 13⟩
    ⟨13, 25, 25, 25⟩
    ⟨25, 13, 13, 14⟩ cert_simp_11
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_6 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (6 / 13 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (7 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (6 / 13 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (7 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 1 4 26
    ⟨12, 13, 13, 13⟩
    ⟨13, 13, 25, 25⟩
    ⟨25, 25, 13, 14⟩ cert_simp_12
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_7 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (6 / 13 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (7 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (6 / 13 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (7 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 1 4 26
    ⟨12, 13, 13, 13⟩
    ⟨13, 13, 14, 25⟩
    ⟨25, 25, 25, 14⟩ cert_simp_13
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_8 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
  refine bisect_03 ?_ ?_
  ·
    refine bisect_03 ?_ ?_
    ·
      intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      refine checkSimpH_sound 1 1 1 1 26
        ⟨13, 13, 25, 16⟩
        ⟨13, 25, 13, 16⟩
        ⟨13, 13, 13, 16⟩ cert_simp_14
        u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ·
      refine bisect_03 ?_ ?_
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 1 1 1 1 52
          ⟨32, 26, 50, 35⟩
          ⟨32, 50, 26, 35⟩
          ⟨32, 26, 26, 35⟩ cert_simp_15
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 1 1 1 1 52
          ⟨35, 26, 50, 38⟩
          ⟨35, 50, 26, 38⟩
          ⟨35, 26, 26, 38⟩ cert_simp_16
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
  ·
    intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    refine checkSimpH_sound 1 1 1 1 26
      ⟨19, 13, 25, 25⟩
      ⟨19, 25, 13, 25⟩
      ⟨19, 13, 13, 25⟩ cert_simp_17
      u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_9 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x1 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (12 / 13 : ℝ) + u3 * (25 / 26 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (12 / 13 : ℝ) + u3 * (25 / 26 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 1 1 26
    ⟨13, 25, 25, 25⟩
    ⟨25, 13, 25, 25⟩
    ⟨13, 13, 24, 25⟩ cert_simp_18
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_10 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x1 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (12 / 13 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (12 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 1 1 26
    ⟨13, 25, 25, 25⟩
    ⟨25, 13, 14, 25⟩
    ⟨13, 13, 13, 24⟩ cert_simp_19
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_11 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (7 / 13 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x1 := u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (12 / 13 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 1 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (7 / 13 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (12 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 1 1 26
    ⟨13, 14, 25, 25⟩
    ⟨25, 25, 14, 25⟩
    ⟨13, 13, 13, 24⟩ cert_simp_20
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_12 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (12 / 13 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (7 / 13 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (12 / 13 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (7 / 13 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 1 4 26
    ⟨13, 13, 13, 24⟩
    ⟨13, 14, 25, 25⟩
    ⟨25, 25, 14, 25⟩ cert_simp_21
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_13 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (12 / 13 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (12 / 13 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (7 / 13 : ℝ) + u3 * (25 / 26 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 1 4 26
    ⟨13, 13, 13, 24⟩
    ⟨13, 25, 25, 25⟩
    ⟨25, 13, 14, 25⟩ cert_simp_22
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_14 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (12 / 13 : ℝ) + u3 * (25 / 26 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (12 / 13 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 1 4 26
    ⟨13, 13, 24, 25⟩
    ⟨13, 25, 25, 25⟩
    ⟨25, 13, 25, 25⟩ cert_simp_23
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_15 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 1 4 26
    ⟨13, 13, 13, 25⟩
    ⟨13, 13, 25, 25⟩
    ⟨13, 25, 13, 25⟩ cert_simp_24
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_16 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 0 3 4 2
    ⟨0, 0, 0, 1⟩
    ⟨0, 0, 1, 1⟩
    ⟨0, 1, 1, 1⟩ cert_simp_25
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_17 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 4 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 4 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 4 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 0 3 4 2
    ⟨0, 0, 0, 1⟩
    ⟨0, 1, 1, 1⟩
    ⟨0, 0, 1, 1⟩ cert_simp_26
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_18 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 0 3 6 2
    ⟨0, 0, 1, 1⟩
    ⟨0, 1, 1, 1⟩
    ⟨0, 0, 0, 1⟩ cert_simp_27
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_19 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 0 3 6 2
    ⟨0, 1, 1, 1⟩
    ⟨0, 0, 1, 1⟩
    ⟨0, 0, 0, 1⟩ cert_simp_28
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_20 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) +
      u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 0 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 0 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 0 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 0 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) + u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 3 0 26
    ⟨0, 1, 13, 13⟩
    ⟨13, 25, 13, 13⟩
    ⟨0, 1, 0, 13⟩ cert_simp_29
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_21 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) +
      u2 * (1 / 26 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 26 : ℝ) + u3 * (0 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 0 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 0 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 0 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 0 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) + u2 * (1 / 26 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 26 : ℝ) + u3 * (0 : ℝ))
  refine bisect_13 ?_ ?_
  ·
    intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    refine checkSimpH_sound 0 1 3 0 26
      ⟨0, 1, 1, 7⟩
      ⟨13, 25, 25, 19⟩
      ⟨0, 0, 1, 0⟩ cert_simp_30
      u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
  ·
    refine bisect_13 ?_ ?_
    ·
      intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      refine checkSimpH_sound 0 1 3 0 26
        ⟨0, 7, 1, 10⟩
        ⟨13, 19, 25, 16⟩
        ⟨0, 0, 1, 0⟩ cert_simp_31
        u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ·
      refine bisect_13 ?_ ?_
      ·
        refine bisect_13 ?_ ?_
        ·
          intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          refine checkSimpH_sound 0 1 3 0 104
            ⟨0, 40, 4, 43⟩
            ⟨52, 64, 100, 61⟩
            ⟨0, 0, 4, 0⟩ cert_simp_32
            u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
            (by unfold L4.eval; push_cast; ring)
            (by unfold L4.eval; push_cast; ring)
            (by unfold L4.eval; push_cast; ring)
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ·
          intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          refine checkSimpH_sound 0 1 3 0 104
            ⟨0, 43, 4, 46⟩
            ⟨52, 61, 100, 58⟩
            ⟨0, 0, 4, 0⟩ cert_simp_33
            u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
            (by unfold L4.eval; push_cast; ring)
            (by unfold L4.eval; push_cast; ring)
            (by unfold L4.eval; push_cast; ring)
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 0 1 3 0 52
          ⟨0, 23, 2, 26⟩
          ⟨26, 29, 50, 26⟩
          ⟨0, 0, 2, 0⟩ cert_simp_34
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_22 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (1 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (6 / 13 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (6 / 13 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 3 1 26
    ⟨1, 13, 13, 13⟩
    ⟨25, 13, 25, 25⟩
    ⟨1, 13, 12, 13⟩ cert_simp_35
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_23 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 26 : ℝ) + u1 * (1 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (6 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 26 : ℝ) + u1 * (1 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (6 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 3 1 26
    ⟨1, 1, 13, 13⟩
    ⟨25, 25, 13, 25⟩
    ⟨0, 1, 13, 12⟩ cert_simp_36
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_24 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (6 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (6 / 13 : ℝ))
  refine bisect_02 ?_ ?_
  ·
    refine bisect_02 ?_ ?_
    ·
      refine bisect_02 ?_ ?_
      ·
        refine bisect_01 ?_ ?_
        ·
          intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          refine checkSimpH_sound 0 1 3 1 208
            ⟨8, 56, 20, 104⟩
            ⟨200, 152, 188, 200⟩
            ⟨0, 0, 13, 96⟩ cert_simp_37
            u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
            (by unfold L4.eval; push_cast; ring)
            (by unfold L4.eval; push_cast; ring)
            (by unfold L4.eval; push_cast; ring)
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ·
          refine bisect_01 ?_ ?_
          ·
            intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
            refine checkSimpH_sound 0 1 3 1 208
              ⟨56, 80, 20, 104⟩
              ⟨152, 128, 188, 200⟩
              ⟨0, 0, 13, 96⟩ cert_simp_38
              u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
              (by unfold L4.eval; push_cast; ring)
              (by unfold L4.eval; push_cast; ring)
              (by unfold L4.eval; push_cast; ring)
              ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
              ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
              ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ·
            refine bisect_01 ?_ ?_
            ·
              refine bisect_01 ?_ ?_
              ·
                intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
                refine checkSimpH_sound 0 1 3 1 208
                  ⟨80, 86, 20, 104⟩
                  ⟨128, 122, 188, 200⟩
                  ⟨0, 0, 13, 96⟩ cert_simp_39
                  u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
                  (by unfold L4.eval; push_cast; ring)
                  (by unfold L4.eval; push_cast; ring)
                  (by unfold L4.eval; push_cast; ring)
                  ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                    by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                  ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                    by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                  ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                    by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
              ·
                intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
                refine checkSimpH_sound 0 1 3 1 208
                  ⟨86, 92, 20, 104⟩
                  ⟨122, 116, 188, 200⟩
                  ⟨0, 0, 13, 96⟩ cert_simp_40
                  u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
                  (by unfold L4.eval; push_cast; ring)
                  (by unfold L4.eval; push_cast; ring)
                  (by unfold L4.eval; push_cast; ring)
                  ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                    by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                  ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                    by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                  ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                    by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ·
              intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
              refine checkSimpH_sound 0 1 3 1 208
                ⟨92, 104, 20, 104⟩
                ⟨116, 104, 188, 200⟩
                ⟨0, 0, 13, 96⟩ cert_simp_41
                u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
                (by unfold L4.eval; push_cast; ring)
                (by unfold L4.eval; push_cast; ring)
                (by unfold L4.eval; push_cast; ring)
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 0 1 3 1 208
          ⟨20, 104, 32, 104⟩
          ⟨188, 104, 176, 200⟩
          ⟨13, 0, 26, 96⟩ cert_simp_42
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ·
      intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      refine checkSimpH_sound 0 1 3 1 104
        ⟨16, 52, 28, 52⟩
        ⟨88, 52, 76, 100⟩
        ⟨13, 0, 26, 48⟩ cert_simp_43
        u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
  ·
    intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    refine checkSimpH_sound 0 1 3 1 52
      ⟨14, 26, 26, 26⟩
      ⟨38, 26, 26, 50⟩
      ⟨13, 0, 26, 24⟩ cert_simp_44
      u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_25 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (6 / 13 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (6 / 13 : ℝ) +
      u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (6 / 13 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (6 / 13 : ℝ) + u2 * (0 : ℝ) + u3 * (1 / 2 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 3 6 26
    ⟨0, 12, 13, 13⟩
    ⟨13, 25, 13, 13⟩
    ⟨0, 12, 0, 13⟩ cert_simp_45
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_26 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (6 / 13 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (6 / 13 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (6 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (6 / 13 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (25 / 26 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (6 / 13 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (6 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 3 6 26
    ⟨12, 13, 13, 13⟩
    ⟨25, 13, 13, 25⟩
    ⟨12, 0, 13, 12⟩ cert_simp_46
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_27 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (1 / 26 : ℝ) + u3 * (6 / 13 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (0 : ℝ) + u3 * (6 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (1 / 26 : ℝ) + u3 * (6 / 13 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (0 : ℝ) + u3 * (6 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 3 6 26
    ⟨0, 0, 1, 12⟩
    ⟨13, 25, 25, 25⟩
    ⟨0, 0, 0, 12⟩ cert_simp_47
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_28 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) +
      u2 * (6 / 13 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (6 / 13 : ℝ) + u3 * (6 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) + u2 * (6 / 13 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (6 / 13 : ℝ) + u3 * (6 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 0 1 3 6 26
    ⟨0, 1, 12, 13⟩
    ⟨13, 25, 25, 25⟩
    ⟨0, 0, 12, 12⟩ cert_simp_48
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_29 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (0 : ℝ) +
      u2 * (0 : ℝ) + u3 * (6 / 13 : ℝ)
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (0 : ℝ) + u1 * (1 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (25 / 26 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (0 : ℝ) + u1 * (0 : ℝ) + u2 * (0 : ℝ) + u3 * (6 / 13 : ℝ))
  refine bisect_01 ?_ ?_
  ·
    intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    refine checkSimpH_sound 0 1 3 6 52
      ⟨0, 1, 26, 26⟩
      ⟨26, 38, 26, 50⟩
      ⟨0, 0, 0, 24⟩ cert_simp_49
      u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      (by unfold L4.eval; push_cast; ring)
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
        by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
  ·
    refine bisect_01 ?_ ?_
    ·
      intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
      refine checkSimpH_sound 0 1 3 6 104
        ⟨2, 3, 52, 52⟩
        ⟨76, 88, 52, 100⟩
        ⟨0, 0, 0, 48⟩ cert_simp_50
        u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        (by unfold L4.eval; push_cast; ring)
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
          by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ·
      refine bisect_12 ?_ ?_
      ·
        intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
        refine checkSimpH_sound 0 1 3 6 104
          ⟨3, 4, 28, 52⟩
          ⟨88, 100, 76, 100⟩
          ⟨0, 0, 0, 48⟩ cert_simp_51
          u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          (by unfold L4.eval; push_cast; ring)
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
            by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
      ·
        refine bisect_12 ?_ ?_
        ·
          intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
          refine checkSimpH_sound 0 1 3 6 104
            ⟨3, 28, 40, 52⟩
            ⟨88, 76, 64, 100⟩
            ⟨0, 0, 0, 48⟩ cert_simp_52
            u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
            (by unfold L4.eval; push_cast; ring)
            (by unfold L4.eval; push_cast; ring)
            (by unfold L4.eval; push_cast; ring)
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
              by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
        ·
          refine bisect_12 ?_ ?_
          ·
            refine bisect_12 ?_ ?_
            ·
              intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
              refine checkSimpH_sound 0 1 3 6 104
                ⟨3, 40, 43, 52⟩
                ⟨88, 64, 61, 100⟩
                ⟨0, 0, 0, 48⟩ cert_simp_53
                u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
                (by unfold L4.eval; push_cast; ring)
                (by unfold L4.eval; push_cast; ring)
                (by unfold L4.eval; push_cast; ring)
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
            ·
              intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
              refine checkSimpH_sound 0 1 3 6 104
                ⟨3, 43, 46, 52⟩
                ⟨88, 61, 58, 100⟩
                ⟨0, 0, 0, 48⟩ cert_simp_54
                u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
                (by unfold L4.eval; push_cast; ring)
                (by unfold L4.eval; push_cast; ring)
                (by unfold L4.eval; push_cast; ring)
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
                ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                  by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
          ·
            intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
            refine checkSimpH_sound 0 1 3 6 104
              ⟨3, 46, 52, 52⟩
              ⟨88, 58, 52, 100⟩
              ⟨0, 0, 0, 48⟩ cert_simp_55
              u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
              (by unfold L4.eval; push_cast; ring)
              (by unfold L4.eval; push_cast; ring)
              (by unfold L4.eval; push_cast; ring)
              ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
              ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
              ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
                by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_30 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (6 / 13 : ℝ) + u3 * (6 / 13 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 1 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (6 / 13 : ℝ) + u3 * (6 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 3 1 26
    ⟨13, 13, 13, 25⟩
    ⟨13, 13, 25, 13⟩
    ⟨0, 13, 12, 12⟩ cert_simp_56
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma leaf_31 : ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    let x0 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ)
    let x1 := u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ)
    let x2 := u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) +
      u2 * (6 / 13 : ℝ) + u3 * (6 / 13 : ℝ)
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) := by
  let P : ℝ → ℝ → ℝ → Prop := fun x0 x1 x2 =>
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2) ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) x0 x1 x2 (tExpr 6 x0 x1 x2)
  change ∀ u0 u1 u2 u3 : ℝ,
    0 ≤ u0 → 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u0 + u1 + u2 + u3 = 1 →
    P (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (1 / 2 : ℝ) + u3 * (25 / 26 : ℝ))
      (u0 * (1 / 2 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (25 / 26 : ℝ) + u3 * (1 / 2 : ℝ))
      (u0 * (0 : ℝ) + u1 * (1 / 2 : ℝ) + u2 * (6 / 13 : ℝ) + u3 * (6 / 13 : ℝ))
  intro u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
  refine checkSimpH_sound 1 1 3 6 26
    ⟨13, 13, 13, 25⟩
    ⟨13, 13, 25, 13⟩
    ⟨0, 13, 12, 12⟩ cert_simp_57
    u0 u1 u2 u3 hu0 hu1 hu2 hu3 hsum
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    (by unfold L4.eval; push_cast; ring)
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩
    ⟨by linarith only [hu0, hu1, hu2, hu3, hsum],
      by linarith only [hu0, hu1, hu2, hu3, hsum]⟩

private lemma case_0 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 0 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 0) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 0) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 0 0 0 2 0 1 0 1 0 1 cert_box_0
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_1 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 0 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 0) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 0) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 0 0 1 2 0 1 0 1 0 1 cert_box_1
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_2 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 0 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 0) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 0) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y1 - y2) ((0 : ℝ)) with _hsp0 | _hsp0
  ·
    let b0 : ℝ := 1 - 2 * y2
    let b1 : ℝ := -2 * y1 + 2 * y2
    let b2 : ℝ := -2 * y0 + 2 * y1
    let b3 : ℝ := 2 * y0
    have he0 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (0 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (0 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_0 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf
  ·
    let b0 : ℝ := 1 - 2 * y1
    let b1 : ℝ := 2 * y1 - 2 * y2
    let b2 : ℝ := -2 * y0 + 2 * y2
    let b3 : ℝ := 2 * y0
    have he0 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (0 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (0 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_1 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf

private lemma case_3 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  rcases le_total (y0) ((1 / 4 : ℝ)) with _hsp0 | _hsp0
  ·
    exact checkBoxH_sound 0 0 1 0 52 0 13 0 26 26 50 cert_box_2
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hp0 hp1 hp2
  ·
    rcases le_total (y0) ((3 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 0 1 0 8 2 3 0 4 4 6 cert_box_3
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 0 1 0 8 3 4 0 4 4 5 cert_box_4
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_4 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  exact checkBoxH_sound 0 0 1 1 2 1 1 1 1 1 1 cert_box_5
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_5 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  exact checkBoxH_sound 0 0 1 2 26 0 13 0 13 13 25 cert_box_6
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_6 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  rcases le_total (y0) ((1 / 4 : ℝ)) with _hsp0 | _hsp0
  ·
    exact checkBoxH_sound 0 0 1 4 52 0 13 0 26 26 50 cert_box_7
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hp0 hp1 hp2
  ·
    exact checkBoxH_sound 0 0 1 4 52 13 26 13 26 26 50 cert_box_8
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hp0 hp1 hp2

private lemma case_7 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  exact checkBoxH_sound 0 0 1 6 2 1 1 1 1 1 1 cert_box_9
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_8 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 0 2 0 26 0 1 0 1 25 26 cert_box_10
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_9 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_10 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 0 2 2 26 0 13 0 13 25 26 cert_box_11
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_11 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 0 2 4 26 0 13 0 13 25 26 cert_box_12
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_12 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_13 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  exact checkBoxH_sound 0 1 1 0 2 0 1 1 1 1 1 cert_box_13
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_14 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  exact checkBoxH_sound 0 1 1 1 26 13 13 13 25 13 13 cert_box_14
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_15 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  rcases le_total (y1) ((19 / 26 : ℝ)) with _hsp0 | _hsp0
  ·
    exact checkBoxH_sound 0 1 1 3 26 0 13 13 19 13 25 cert_box_15
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hp0 hp1 hp2
  ·
    rcases le_total (y1) ((11 / 13 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 1 1 3 26 6 13 19 22 13 20 cert_box_16
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 1 1 3 26 9 13 22 25 13 17 cert_box_17
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_16 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  rcases le_total (y1 + y2) ((19 / 13 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (12 * y0 + y2) ((13 / 2 : ℝ)) with _hsp1 | _hsp1
    ·
      rcases le_total (12 * y0 + y1 + y2) ((7 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := (7 / 6 : ℝ) - 2 * y0 - (1 / 6 : ℝ) * y1 - (1 / 6 : ℝ) * y2
        let b1 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y2
        let b2 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1
        let b3 : ℝ := 2 + 2 * y0 - 2 * y1 - 2 * y2
        have he0 : b0 * (0 : ℝ) + b1 * (6 / 13 : ℝ) +
            b2 * (6 / 13 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_2 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        let b0 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y2
        let b1 : ℝ := (169 / 12 : ℝ) - 26 * y0 - (13 / 6 : ℝ) * y2
        let b2 : ℝ := (19 / 6 : ℝ) - (13 / 6 : ℝ) * y1 - (13 / 6 : ℝ) * y2
        let b3 : ℝ := -(91 / 6 : ℝ) + 26 * y0 + (13 / 6 : ℝ) * y1 + (13 / 6 : ℝ) * y2
        have he0 : b0 * (6 / 13 : ℝ) + b1 * (6 / 13 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_3 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
    ·
      let b0 : ℝ := 13 - 26 * y0
      let b1 : ℝ := (19 / 6 : ℝ) - (13 / 6 : ℝ) * y1 - (13 / 6 : ℝ) * y2
      let b2 : ℝ := -(169 / 12 : ℝ) + 26 * y0 + (13 / 6 : ℝ) * y2
      let b3 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1
      have he0 : b0 * (6 / 13 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he1 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he2 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (25 / 26 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
        dsimp only [b0, b1, b2, b3]; ring
      have hlf := leaf_4 b0 b1 b2 b3
        (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
        (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
        (by dsimp only [b0, b1, b2, b3]; ring)
      dsimp only at hlf
      rw [he0, he1, he2] at hlf
      exact hlf
  ·
    rcases le_total (12 * y0 - y1) ((131 / 26 : ℝ)) with _hsp1 | _hsp1
    ·
      let b0 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y1
      let b1 : ℝ := (131 / 12 : ℝ) - 26 * y0 + (13 / 6 : ℝ) * y1
      let b2 : ℝ := 26 + 26 * y0 - 26 * y1 - 26 * y2
      let b3 : ℝ := -38 + 26 * y1 + 26 * y2
      have he0 : b0 * (6 / 13 : ℝ) + b1 * (6 / 13 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
          b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he2 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (7 / 13 : ℝ) = y2 := by
        dsimp only [b0, b1, b2, b3]; ring
      have hlf := leaf_5 b0 b1 b2 b3
        (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
        (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
        (by dsimp only [b0, b1, b2, b3]; ring)
      dsimp only at hlf
      rw [he0, he1, he2] at hlf
      exact hlf
    ·
      rcases le_total (11 * y1 + 12 * y2) ((443 / 26 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := 13 - 26 * y0
        let b1 : ℝ := -(131 / 12 : ℝ) + 26 * y0 - (13 / 6 : ℝ) * y1
        let b2 : ℝ := (443 / 12 : ℝ) - (143 / 6 : ℝ) * y1 - 26 * y2
        let b3 : ℝ := -38 + 26 * y1 + 26 * y2
        have he0 : b0 * (6 / 13 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (25 / 26 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (7 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_6 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        let b0 : ℝ := 13 - 26 * y0
        let b1 : ℝ := 26 + 26 * y0 - 26 * y1 - 26 * y2
        let b2 : ℝ := -(443 / 11 : ℝ) + 26 * y1 + (312 / 11 : ℝ) * y2
        let b3 : ℝ := (25 / 11 : ℝ) - (26 / 11 : ℝ) * y2
        have he0 : b0 * (6 / 13 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (7 / 13 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (25 / 26 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (7 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_7 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf

private lemma case_17 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  exact checkBoxH_sound 0 1 1 5 26 13 13 13 13 13 25 cert_box_18
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_18 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_19 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_20 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 2 2 26 13 13 13 13 25 26 cert_box_19
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_21 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 2 3 26 12 13 13 14 25 26 cert_box_20
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_22 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 2 4 26 12 13 13 14 25 26 cert_box_21
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_23 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 2 5 26 13 13 13 13 25 26 cert_box_22
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_24 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_25 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_26 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_27 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_28 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_29 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_30 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  exact checkBoxH_sound 1 1 1 0 2 1 1 1 1 1 1 cert_box_23
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_31 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  rcases le_total (y0 + y1 - y2) ((25 / 26 : ℝ)) with _hsp0 | _hsp0
  ·
    let b0 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y0 - (13 / 6 : ℝ) * y1 + (13 / 6 : ℝ) * y2
    let b1 : ℝ := (13 / 6 : ℝ) * y1 - (13 / 6 : ℝ) * y2
    let b2 : ℝ := (13 / 6 : ℝ) * y0 - (13 / 6 : ℝ) * y2
    let b3 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y2
    have he0 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_8 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf
  ·
    rcases le_total (11 * y0 + 11 * y1 - 12 * y2) ((131 / 13 : ℝ)) with _hsp1 | _hsp1
    ·
      let b0 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y0
      let b1 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y1
      let b2 : ℝ := -25 + 26 * y0 + 26 * y1 - 26 * y2
      let b3 : ℝ := (131 / 6 : ℝ) - (143 / 6 : ℝ) * y0 - (143 / 6 : ℝ) * y1 + 26 * y2
      have he0 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
          b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y0 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he1 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he2 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (12 / 13 : ℝ) + b3 * (25 / 26 : ℝ) = y2 := by
        dsimp only [b0, b1, b2, b3]; ring
      have hlf := leaf_9 b0 b1 b2 b3
        (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
        (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
        (by dsimp only [b0, b1, b2, b3]; ring)
      dsimp only at hlf
      rw [he0, he1, he2] at hlf
      exact hlf
    ·
      rcases le_total (11 * y0 + 12 * y1 - 12 * y2) ((287 / 26 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y0
        let b1 : ℝ := (287 / 12 : ℝ) - (143 / 6 : ℝ) * y0 - 26 * y1 + 26 * y2
        let b2 : ℝ := -(262 / 11 : ℝ) + 26 * y0 + 26 * y1 - (312 / 11 : ℝ) * y2
        let b3 : ℝ := -(13 / 11 : ℝ) + (26 / 11 : ℝ) * y2
        have he0 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (7 / 13 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (12 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_10 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        let b0 : ℝ := 26 - 26 * y0 - 26 * y1 + 26 * y2
        let b1 : ℝ := -(287 / 11 : ℝ) + 26 * y0 + (312 / 11 : ℝ) * y1 - (312 / 11 : ℝ) * y2
        let b2 : ℝ := (25 / 11 : ℝ) - (26 / 11 : ℝ) * y1
        let b3 : ℝ := -(13 / 11 : ℝ) + (26 / 11 : ℝ) * y2
        have he0 : b0 * (1 / 2 : ℝ) + b1 * (7 / 13 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (25 / 26 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (7 / 13 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (12 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_11 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf

private lemma case_32 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (25 / 26 : ℝ) := hp2
  rcases le_total (y0 - y1 - y2) ((-(25) / 26 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (12 * y0 - 11 * y1 - 11 * y2) ((-(131) / 13 : ℝ)) with _hsp1 | _hsp1
    ·
      rcases le_total (12 * y0 - 11 * y1 - 12 * y2) ((-(287) / 26 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := 26 + 26 * y0 - 26 * y1 - 26 * y2
        let b1 : ℝ := -(287 / 11 : ℝ) - (312 / 11 : ℝ) * y0 + 26 * y1 + (312 / 11 : ℝ) * y2
        let b2 : ℝ := (25 / 11 : ℝ) - (26 / 11 : ℝ) * y2
        let b3 : ℝ := -(13 / 11 : ℝ) + (26 / 11 : ℝ) * y0
        have he0 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (12 / 13 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (7 / 13 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (25 / 26 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (7 / 13 : ℝ) + b3 * (25 / 26 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_12 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        let b0 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y1
        let b1 : ℝ := (287 / 12 : ℝ) + 26 * y0 - (143 / 6 : ℝ) * y1 - 26 * y2
        let b2 : ℝ := -(262 / 11 : ℝ) - (312 / 11 : ℝ) * y0 + 26 * y1 + 26 * y2
        let b3 : ℝ := -(13 / 11 : ℝ) + (26 / 11 : ℝ) * y0
        have he0 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (12 / 13 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (7 / 13 : ℝ) + b3 * (25 / 26 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_13 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
    ·
      let b0 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y1
      let b1 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y2
      let b2 : ℝ := -25 - 26 * y0 + 26 * y1 + 26 * y2
      let b3 : ℝ := (131 / 6 : ℝ) + 26 * y0 - (143 / 6 : ℝ) * y1 - (143 / 6 : ℝ) * y2
      have he0 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (12 / 13 : ℝ) + b3 * (25 / 26 : ℝ) = y0 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
          b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he2 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y2 := by
        dsimp only [b0, b1, b2, b3]; ring
      have hlf := leaf_14 b0 b1 b2 b3
        (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
        (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
        (by dsimp only [b0, b1, b2, b3]; ring)
      dsimp only at hlf
      rw [he0, he1, he2] at hlf
      exact hlf
  ·
    let b0 : ℝ := (25 / 12 : ℝ) + (13 / 6 : ℝ) * y0 - (13 / 6 : ℝ) * y1 - (13 / 6 : ℝ) * y2
    let b1 : ℝ := -(13 / 6 : ℝ) * y0 + (13 / 6 : ℝ) * y2
    let b2 : ℝ := -(13 / 6 : ℝ) * y0 + (13 / 6 : ℝ) * y1
    let b3 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y0
    have he0 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_15 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf

private lemma case_33 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_34 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 1 2 1 26 25 25 25 25 25 25 cert_box_24
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_35 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((8 / 13 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 1 1 2 2 26 13 16 13 16 25 26 cert_box_25
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 1 1 2 2 26 16 19 15 19 25 26 cert_box_26
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    rcases le_total (y0) ((11 / 13 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 1 1 2 2 26 19 22 18 22 25 26 cert_box_27
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 1 1 2 2 26 22 25 21 25 25 26 cert_box_28
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_36 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((8 / 13 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 1 1 2 4 26 13 16 13 17 25 26 cert_box_29
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 1 1 2 4 26 16 19 16 20 25 26 cert_box_30
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    rcases le_total (y0) ((11 / 13 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 1 1 2 4 26 19 22 19 23 25 26 cert_box_31
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 1 1 2 4 26 22 25 22 25 25 26 cert_box_32
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_37 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 1 2 6 26 25 25 25 25 25 25 cert_box_33
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_38 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_39 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 2 1 26 25 25 25 26 25 25 cert_box_34
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_40 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 2 3 26 24 25 25 26 25 26 cert_box_35
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_41 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 2 4 26 24 25 25 26 25 26 cert_box_36
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_42 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 2 5 26 25 25 25 25 25 26 cert_box_37
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_43 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_44 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 2 2 2 1 26 25 26 25 26 25 26 cert_box_38
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_45 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 2) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (25 / 26 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 2 2 2 4 26 25 26 25 26 25 26 cert_box_39
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_46 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 0 3 0 2 0 1 0 1 0 1 cert_box_40
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_47 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 0 3 1 2 0 1 0 1 0 1 cert_box_41
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_48 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 0 3 2 2 0 1 0 1 0 1 cert_box_42
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_49 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y1 - y2) ((0 : ℝ)) with _hsp0 | _hsp0
  ·
    let b0 : ℝ := 1 - 2 * y2
    let b1 : ℝ := -2 * y1 + 2 * y2
    let b2 : ℝ := -2 * y0 + 2 * y1
    let b3 : ℝ := 2 * y0
    have he0 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (0 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (0 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_16 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf
  ·
    let b0 : ℝ := 1 - 2 * y1
    let b1 : ℝ := 2 * y1 - 2 * y2
    let b2 : ℝ := -2 * y0 + 2 * y2
    let b3 : ℝ := 2 * y0
    have he0 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (0 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (0 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_17 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf

private lemma case_50 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0 - y1) ((0 : ℝ)) with _hsp0 | _hsp0
  ·
    let b0 : ℝ := 1 - 2 * y1
    let b1 : ℝ := -2 * y0 + 2 * y1
    let b2 : ℝ := 2 * y0 - 2 * y2
    let b3 : ℝ := 2 * y2
    have he0 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (0 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (0 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_18 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf
  ·
    let b0 : ℝ := 1 - 2 * y0
    let b1 : ℝ := 2 * y0 - 2 * y1
    let b2 : ℝ := 2 * y1 - 2 * y2
    let b3 : ℝ := 2 * y2
    have he0 : b0 * (0 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
        b2 * (0 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_19 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf

private lemma case_51 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 0 4 0 2 0 1 0 1 1 2 cert_box_43
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_52 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 0 4 1 2 0 1 0 1 1 2 cert_box_44
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_53 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 0 4 2 2 0 1 0 1 1 2 cert_box_45
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_54 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 0 4 4 2 0 1 0 1 1 2 cert_box_46
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_55 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 0 4 6 2 1 1 1 1 1 1 cert_box_47
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_56 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0 - y2) ((0 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((1 / 4 : ℝ)) with _hsp1 | _hsp1
    ·
      rcases le_total (y0) ((1 / 8 : ℝ)) with _hsp2 | _hsp2
      ·
        exact checkBoxH_sound 0 1 3 0 104 0 13 52 100 0 52 cert_box_48
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
      ·
        exact checkBoxH_sound 0 1 3 0 8 1 2 4 7 1 4 cert_box_49
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 1 3 0 4 1 2 2 3 1 2 cert_box_50
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    rcases le_total (12 * y0 - y1) ((-(1) / 2 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 1 3 0 26 0 1 13 25 0 1 cert_box_51
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      rcases le_total (y1 - 12 * y2) ((1 / 2 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := 2 - 2 * y0 - 2 * y1
        let b1 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1
        let b2 : ℝ := 2 * y0 - 2 * y2
        let b3 : ℝ := (1 / 12 : ℝ) - (1 / 6 : ℝ) * y1 + 2 * y2
        have he0 : b0 * (0 : ℝ) + b1 * (1 / 26 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (0 : ℝ) + b1 * (1 / 26 : ℝ) +
            b2 * (0 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_20 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        let b0 : ℝ := 2 - 2 * y0 - 2 * y1
        let b1 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1 - 26 * y2
        let b2 : ℝ := 26 * y2
        let b3 : ℝ := (1 / 12 : ℝ) + 2 * y0 - (1 / 6 : ℝ) * y1
        have he0 : b0 * (0 : ℝ) + b1 * (1 / 26 : ℝ) +
            b2 * (1 / 26 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
            b2 * (1 / 26 : ℝ) + b3 * (0 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_21 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf

private lemma case_57 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (11 * y0 - y1 - 12 * y2) ((-(1) : ℝ)) with _hsp0 | _hsp0
  ·
    let b0 : ℝ := (13 / 12 : ℝ) - (13 / 6 : ℝ) * y0
    let b1 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y1
    let b2 : ℝ := 26 * y0 - 26 * y2
    let b3 : ℝ := -(13 / 6 : ℝ) - (143 / 6 : ℝ) * y0 + (13 / 6 : ℝ) * y1 + 26 * y2
    have he0 : b0 * (1 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he1 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
      dsimp only [b0, b1, b2, b3]; ring
    have he2 : b0 * (1 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
        b2 * (6 / 13 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
      dsimp only [b0, b1, b2, b3]; ring
    have hlf := leaf_22 b0 b1 b2 b3
      (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
      (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
      (by dsimp only [b0, b1, b2, b3]; ring)
    dsimp only at hlf
    rw [he0, he1, he2] at hlf
    exact hlf
  ·
    rcases le_total (12 * y0 - y1 - 12 * y2) ((-(1) / 2 : ℝ)) with _hsp1 | _hsp1
    ·
      let b0 : ℝ := (13 / 6 : ℝ) + (143 / 6 : ℝ) * y0 - (13 / 6 : ℝ) * y1 - 26 * y2
      let b1 : ℝ := -(13 / 12 : ℝ) - 26 * y0 + (13 / 6 : ℝ) * y1 + 26 * y2
      let b2 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y1
      let b3 : ℝ := -(13 / 6 : ℝ) + (13 / 6 : ℝ) * y0 + (13 / 6 : ℝ) * y1
      have he0 : b0 * (1 / 26 : ℝ) + b1 * (1 / 26 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he1 : b0 * (25 / 26 : ℝ) + b1 * (25 / 26 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he2 : b0 * (0 : ℝ) + b1 * (1 / 26 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (6 / 13 : ℝ) = y2 := by
        dsimp only [b0, b1, b2, b3]; ring
      have hlf := leaf_23 b0 b1 b2 b3
        (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
        (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
        (by dsimp only [b0, b1, b2, b3]; ring)
      dsimp only at hlf
      rw [he0, he1, he2] at hlf
      exact hlf
    ·
      let b0 : ℝ := (13 / 12 : ℝ) - (13 / 6 : ℝ) * y0
      let b1 : ℝ := (1 / 12 : ℝ) + 2 * y0 - (1 / 6 : ℝ) * y1 - 2 * y2
      let b2 : ℝ := 2 - 2 * y0 - 2 * y1 + 2 * y2
      let b3 : ℝ := -(13 / 6 : ℝ) + (13 / 6 : ℝ) * y0 + (13 / 6 : ℝ) * y1
      have he0 : b0 * (1 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he1 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (6 / 13 : ℝ) = y2 := by
        dsimp only [b0, b1, b2, b3]; ring
      have hlf := leaf_24 b0 b1 b2 b3
        (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
        (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
        (by dsimp only [b0, b1, b2, b3]; ring)
      dsimp only at hlf
      rw [he0, he1, he2] at hlf
      exact hlf

private lemma case_58 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 1 3 2 2 1 1 1 1 1 1 cert_box_52
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_59 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y2) ((7 / 26 : ℝ)) with _hsp0 | _hsp0
  ·
    exact checkBoxH_sound 0 1 3 3 26 0 7 19 25 1 7 cert_box_53
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hp0 hp1 hp2
  ·
    exact checkBoxH_sound 0 1 3 3 26 0 13 13 25 7 13 cert_box_54
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hp0 hp1 hp2

private lemma case_60 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0) ((1 / 4 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((1 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 1 3 4 104 0 13 52 100 0 52 cert_box_55
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 1 3 4 104 13 26 52 100 13 52 cert_box_56
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    rcases le_total (y0) ((3 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      rcases le_total (y0) ((5 / 16 : ℝ)) with _hsp2 | _hsp2
      ·
        exact checkBoxH_sound 0 1 3 4 208 52 65 104 200 52 104 cert_box_57
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
      ·
        exact checkBoxH_sound 0 1 3 4 208 65 78 104 200 65 104 cert_box_58
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
    ·
      rcases le_total (y0) ((7 / 16 : ℝ)) with _hsp2 | _hsp2
      ·
        exact checkBoxH_sound 0 1 3 4 208 78 91 104 200 78 104 cert_box_59
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
      ·
        exact checkBoxH_sound 0 1 3 4 208 91 104 104 200 91 104 cert_box_60
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2

private lemma case_61 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 1 3 5 2 1 1 1 1 1 1 cert_box_61
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_62 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y1 - y2) ((1 / 2 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (12 * y0 + y1) ((13 / 2 : ℝ)) with _hsp1 | _hsp1
    ·
      let b0 : ℝ := (13 / 12 : ℝ) - 2 * y0 - (1 / 6 : ℝ) * y1
      let b1 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1
      let b2 : ℝ := 2 * y0 - 2 * y2
      let b3 : ℝ := 1 - 2 * y1 + 2 * y2
      have he0 : b0 * (0 : ℝ) + b1 * (6 / 13 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
          b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he2 : b0 * (0 : ℝ) + b1 * (6 / 13 : ℝ) +
          b2 * (0 : ℝ) + b3 * (1 / 2 : ℝ) = y2 := by
        dsimp only [b0, b1, b2, b3]; ring
      have hlf := leaf_25 b0 b1 b2 b3
        (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
        (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
        (by dsimp only [b0, b1, b2, b3]; ring)
      dsimp only at hlf
      rw [he0, he1, he2] at hlf
      exact hlf
    ·
      rcases le_total (y1 + 12 * y2) ((13 / 2 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := 13 - 26 * y0
        let b1 : ℝ := (13 / 12 : ℝ) - (1 / 6 : ℝ) * y1 - 2 * y2
        let b2 : ℝ := 1 - 2 * y1 + 2 * y2
        let b3 : ℝ := -(169 / 12 : ℝ) + 26 * y0 + (13 / 6 : ℝ) * y1
        have he0 : b0 * (6 / 13 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (25 / 26 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (6 / 13 : ℝ) + b1 * (0 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (6 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_26 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        exact checkBoxH_sound 0 1 3 6 26 12 13 13 25 12 13 cert_box_62
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
  ·
    rcases le_total (12 * y0 - y1 - 11 * y2) ((-(1) / 2 : ℝ)) with _hsp1 | _hsp1
    ·
      let b0 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y1
      let b1 : ℝ := -(13 / 12 : ℝ) - 26 * y0 + (13 / 6 : ℝ) * y1 + (143 / 6 : ℝ) * y2
      let b2 : ℝ := 26 * y0 - 26 * y2
      let b3 : ℝ := (13 / 6 : ℝ) * y2
      have he0 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
          b2 * (1 / 26 : ℝ) + b3 * (6 / 13 : ℝ) = y0 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
          b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
        dsimp only [b0, b1, b2, b3]; ring
      have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
          b2 * (0 : ℝ) + b3 * (6 / 13 : ℝ) = y2 := by
        dsimp only [b0, b1, b2, b3]; ring
      have hlf := leaf_27 b0 b1 b2 b3
        (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
        (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
        (by dsimp only [b0, b1, b2, b3]; ring)
      dsimp only at hlf
      rw [he0, he1, he2] at hlf
      exact hlf
    ·
      rcases le_total (12 * y0 - y1 - 12 * y2) ((-(1) / 2 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := (25 / 12 : ℝ) - (13 / 6 : ℝ) * y1
        let b1 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1 - (13 / 6 : ℝ) * y2
        let b2 : ℝ := -(13 / 12 : ℝ) - 26 * y0 + (13 / 6 : ℝ) * y1 + 26 * y2
        let b3 : ℝ := (13 / 12 : ℝ) + 26 * y0 - (13 / 6 : ℝ) * y1 - (143 / 6 : ℝ) * y2
        have he0 : b0 * (0 : ℝ) + b1 * (1 / 26 : ℝ) +
            b2 * (6 / 13 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
            b2 * (6 / 13 : ℝ) + b3 * (6 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_28 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        let b0 : ℝ := 2 - 2 * y0 - 2 * y1 + 2 * y2
        let b1 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1 - (13 / 6 : ℝ) * y2
        let b2 : ℝ := (1 / 12 : ℝ) + 2 * y0 - (1 / 6 : ℝ) * y1 - 2 * y2
        let b3 : ℝ := (13 / 6 : ℝ) * y2
        have he0 : b0 * (0 : ℝ) + b1 * (1 / 26 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (1 / 2 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (25 / 26 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (0 : ℝ) + b1 * (0 : ℝ) +
            b2 * (0 : ℝ) + b3 * (6 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_29 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf

private lemma case_63 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 4 0 26 0 13 13 25 13 26 cert_box_63
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_64 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 4 1 26 0 13 13 25 13 26 cert_box_64
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_65 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 4 2 26 0 13 13 25 13 26 cert_box_65
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_66 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 4 3 26 0 13 13 25 13 26 cert_box_66
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_67 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 4 4 26 0 13 13 25 13 26 cert_box_67
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_68 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 4 5 26 0 13 13 25 13 26 cert_box_68
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_69 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 1 4 6 26 13 13 13 25 13 13 cert_box_69
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_70 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 2 3 0 26 0 1 25 26 0 1 cert_box_70
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_71 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0) ((1 / 4 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((1 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 2 3 1 104 0 13 100 104 0 13 cert_box_71
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 2 3 1 104 13 26 100 104 9 26 cert_box_72
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    rcases le_total (y0) ((3 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 2 3 1 104 26 39 100 104 22 39 cert_box_73
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 2 3 1 104 39 52 100 104 35 52 cert_box_74
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_72 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_73 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0) ((1 / 4 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((1 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 2 3 3 104 0 13 100 104 0 17 cert_box_75
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 2 3 3 104 13 26 100 104 13 30 cert_box_76
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    rcases le_total (y0) ((3 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 2 3 3 104 26 39 100 104 26 43 cert_box_77
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 2 3 3 104 39 52 100 104 39 52 cert_box_78
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_74 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0) ((1 / 4 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((1 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 2 3 4 104 0 13 100 104 0 17 cert_box_79
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 2 3 4 104 13 26 100 104 13 30 cert_box_80
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    rcases le_total (y0) ((3 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 2 3 4 104 26 39 100 104 26 43 cert_box_81
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 2 3 4 104 39 52 100 104 39 52 cert_box_82
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_75 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_76 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0) ((1 / 4 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((1 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 2 3 6 104 0 13 100 104 0 13 cert_box_83
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 2 3 6 104 13 26 100 104 9 26 cert_box_84
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    rcases le_total (y0) ((3 / 8 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 0 2 3 6 104 26 39 100 104 22 39 cert_box_85
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 0 2 3 6 104 39 52 100 104 35 52 cert_box_86
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_77 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_78 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 2 4 1 26 0 13 25 26 13 26 cert_box_87
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_79 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_80 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 2 4 3 26 0 13 25 26 13 26 cert_box_88
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_81 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 2 4 4 26 0 13 25 26 13 26 cert_box_89
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_82 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_83 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 2 4 6 26 0 13 25 26 13 26 cert_box_90
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_84 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 1 1 3 0 2 1 1 1 1 0 1 cert_box_91
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_85 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0 + y1) ((19 / 13 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y1 + 12 * y2) ((13 / 2 : ℝ)) with _hsp1 | _hsp1
    ·
      rcases le_total (y0 + y1 + 12 * y2) ((7 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := (7 / 6 : ℝ) - (1 / 6 : ℝ) * y0 - (1 / 6 : ℝ) * y1 - 2 * y2
        let b1 : ℝ := 2 - 2 * y0 - 2 * y1 + 2 * y2
        let b2 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1
        let b3 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y0
        have he0 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (0 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (6 / 13 : ℝ) + b3 * (6 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_30 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp3 | _hsp3
        ·
          exact checkBoxH_sound 1 1 3 1 26 13 19 13 25 12 13 cert_box_92
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            hp0 hp1 hp2
        ·
          exact checkBoxH_sound 1 1 3 1 26 19 25 13 19 12 13 cert_box_93
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            hp0 hp1 hp2
    ·
      rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp2 | _hsp2
      ·
        exact checkBoxH_sound 1 1 3 1 26 13 19 13 25 12 13 cert_box_94
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
      ·
        exact checkBoxH_sound 1 1 3 1 52 38 50 26 38 25 26 cert_box_95
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
  ·
    rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 1 1 3 1 26 13 19 19 25 12 13 cert_box_96
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 1 1 3 1 26 19 25 13 20 12 13 cert_box_97
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_86 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 1 1 3 2 26 13 25 13 13 13 13 cert_box_98
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_87 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 1 1 3 4 26 13 13 13 25 13 13 cert_box_99
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_88 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  rcases le_total (y0 + y1) ((19 / 13 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y1 + 12 * y2) ((13 / 2 : ℝ)) with _hsp1 | _hsp1
    ·
      rcases le_total (y0 + y1 + 12 * y2) ((7 : ℝ)) with _hsp2 | _hsp2
      ·
        let b0 : ℝ := (7 / 6 : ℝ) - (1 / 6 : ℝ) * y0 - (1 / 6 : ℝ) * y1 - 2 * y2
        let b1 : ℝ := 2 - 2 * y0 - 2 * y1 + 2 * y2
        let b2 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y1
        let b3 : ℝ := -(13 / 12 : ℝ) + (13 / 6 : ℝ) * y0
        have he0 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (1 / 2 : ℝ) + b3 * (25 / 26 : ℝ) = y0 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he1 : b0 * (1 / 2 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (25 / 26 : ℝ) + b3 * (1 / 2 : ℝ) = y1 := by
          dsimp only [b0, b1, b2, b3]; ring
        have he2 : b0 * (0 : ℝ) + b1 * (1 / 2 : ℝ) +
            b2 * (6 / 13 : ℝ) + b3 * (6 / 13 : ℝ) = y2 := by
          dsimp only [b0, b1, b2, b3]; ring
        have hlf := leaf_31 b0 b1 b2 b3
          (by dsimp only [b0]; linarith) (by dsimp only [b1]; linarith)
          (by dsimp only [b2]; linarith) (by dsimp only [b3]; linarith)
          (by dsimp only [b0, b1, b2, b3]; ring)
        dsimp only at hlf
        rw [he0, he1, he2] at hlf
        exact hlf
      ·
        rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp3 | _hsp3
        ·
          exact checkBoxH_sound 1 1 3 6 26 13 19 13 25 12 13 cert_box_100
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            hp0 hp1 hp2
        ·
          exact checkBoxH_sound 1 1 3 6 26 19 25 13 19 12 13 cert_box_101
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            hp0 hp1 hp2
    ·
      rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp2 | _hsp2
      ·
        exact checkBoxH_sound 1 1 3 6 26 13 19 13 25 12 13 cert_box_102
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
      ·
        exact checkBoxH_sound 1 1 3 6 52 38 50 26 38 25 26 cert_box_103
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          hp0 hp1 hp2
  ·
    rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 1 1 3 6 26 13 19 19 25 12 13 cert_box_104
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 1 1 3 6 26 19 25 13 20 12 13 cert_box_105
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2

private lemma case_89 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 1 4 0 26 13 25 13 25 13 26 cert_box_106
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_90 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 1 4 1 26 13 25 13 25 13 26 cert_box_107
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_91 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 1 4 2 26 13 25 13 25 13 26 cert_box_108
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_92 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 1 4 4 26 13 25 13 25 13 26 cert_box_109
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_93 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (25 / 26 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  rcases le_total (y0) ((19 / 26 : ℝ)) with _hsp0 | _hsp0
  ·
    rcases le_total (y0) ((8 / 13 : ℝ)) with _hsp1 | _hsp1
    ·
      exact checkBoxH_sound 1 1 4 6 26 13 16 13 25 13 16 cert_box_110
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
    ·
      exact checkBoxH_sound 1 1 4 6 26 16 19 13 25 13 19 cert_box_111
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        hp0 hp1 hp2
  ·
    exact checkBoxH_sound 1 1 4 6 26 19 25 13 25 13 25 cert_box_112
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hp0 hp1 hp2

private lemma case_94 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_95 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 1 2 3 1 26 13 14 25 26 12 13 cert_box_113
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_96 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_97 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 1 2 3 3 26 13 13 25 26 13 13 cert_box_114
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_98 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 1 2 3 4 26 13 13 25 26 13 13 cert_box_115
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_99 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_100 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 1 2 3 6 26 13 14 25 26 12 13 cert_box_116
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_101 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_102 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 4 1 26 13 25 25 26 13 26 cert_box_117
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_103 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 4 2 26 13 25 25 26 13 26 cert_box_118
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_104 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y1 + y2 - 1)
    (_hge01 : y0 ≤ y2)
    (_hge02 : y0 ≤ y1)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 3 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 3 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 4 3 26 13 25 25 26 13 26 cert_box_119
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_105 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 4 4 26 13 25 25 26 13 26 cert_box_120
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_106 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y1 ≤ y0)
    (_hle2 : y1 ≤ y2)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 5 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 5 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 4 5 26 13 25 25 26 13 26 cert_box_121
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_107 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 2 4 6 26 13 25 25 26 13 26 cert_box_122
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_108 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_109 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_110 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_111 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_112 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  linarith

private lemma case_113 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_h01 : y0 + y1 - 1 ≤ 0)
    (_h02 : y0 + y2 - 1 ≤ 0)
    (_h12 : y1 + y2 - 1 ≤ 0)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  linarith

private lemma case_114 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y1 - 1)
    (_hge02 : y2 ≤ y1)
    (_hge12 : y2 ≤ y0)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 1 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 2 2 4 1 26 25 26 25 26 13 26 cert_box_123
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_115 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hge0 : 0 ≤ y0 + y2 - 1)
    (_hge01 : y1 ≤ y2)
    (_hge12 : y1 ≤ y0)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 2 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 2 2 4 2 26 25 26 25 26 13 26 cert_box_124
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_116 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle1 : y0 ≤ y1)
    (_hle2 : y0 ≤ y2)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 4 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 2 2 4 4 26 25 26 25 26 13 26 cert_box_125
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_117 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (_htri0 : y1 + y2 - 1 ≤ y0)
    (_htri1 : y0 + y2 - 1 ≤ y1)
    (_htri2 : y0 + y1 - 1 ≤ y2)
    (_hle0 : y2 ≤ y0)
    (_hle1 : y2 ≤ y1)
    : VTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 (tExpr 6 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (25 / 26 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 2 2 4 6 26 25 26 25 26 13 26 cert_box_126
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_118 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 3 y1) (hp2 : InPiece 3 y2)
    : VTri (pieceSign 0) (pieceSign 3) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 3) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 0 3 3 0 2 0 1 0 1 0 1 cert_box_127
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_119 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 3 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 0) (pieceSign 3) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 3) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 3 4 0 2 0 1 0 1 1 2 cert_box_128
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_120 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 4 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 0) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 0) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 0 4 4 0 2 0 1 1 2 1 2 cert_box_129
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_121 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 3 y1) (hp2 : InPiece 3 y2)
    : VTri (pieceSign 1) (pieceSign 3) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 3) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 1 3 3 0 26 13 25 0 13 0 13 cert_box_130
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_122 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 3 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 1) (pieceSign 3) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 3) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 3 4 0 26 13 25 0 13 13 26 cert_box_131
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_123 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 4 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 1) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 1) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (25 / 26 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 1 4 4 0 26 13 25 13 26 13 26 cert_box_132
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_124 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 3 y1) (hp2 : InPiece 3 y2)
    : VTri (pieceSign 2) (pieceSign 3) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 3) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 2 3 3 0 26 25 26 0 13 0 13 cert_box_133
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_125 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 3 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 2) (pieceSign 3) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 3) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 2 3 4 0 26 25 26 0 13 13 26 cert_box_134
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_126 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 4 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 2) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 2) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (25 / 26 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 2 4 4 0 26 25 26 13 26 13 26 cert_box_135
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_127 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 3 y0) (hp1 : InPiece 3 y1) (hp2 : InPiece 3 y2)
    : VTri (pieceSign 3) (pieceSign 3) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 3) (pieceSign 3) (pieceSign 3) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (0 : ℝ) ≤ y2 ∧ y2 ≤ (1 / 2 : ℝ) := hp2
  exact checkBoxH_sound 3 3 3 0 2 0 1 0 1 0 1 cert_box_136
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_128 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 3 y0) (hp1 : InPiece 3 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 3) (pieceSign 3) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 3) (pieceSign 3) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (0 : ℝ) ≤ y1 ∧ y1 ≤ (1 / 2 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 3 3 4 0 2 0 1 0 1 1 2 cert_box_137
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_129 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 3 y0) (hp1 : InPiece 4 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 3) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 3) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (0 : ℝ) ≤ y0 ∧ y0 ≤ (1 / 2 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 3 4 4 0 2 0 1 1 2 1 2 cert_box_138
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma case_130 {y0 y1 y2 : ℝ}
    (hp0 : InPiece 4 y0) (hp1 : InPiece 4 y1) (hp2 : InPiece 4 y2)
    : VTri (pieceSign 4) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) ≤
      DTri (pieceSign 4) (pieceSign 4) (pieceSign 4) y0 y1 y2 (tExpr 0 y0 y1 y2) := by
  have _hp0 : (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ (1 : ℝ) := hp0
  have _hp1 : (1 / 2 : ℝ) ≤ y1 ∧ y1 ≤ (1 : ℝ) := hp1
  have _hp2 : (1 / 2 : ℝ) ≤ y2 ∧ y2 ≤ (1 : ℝ) := hp2
  exact checkBoxH_sound 4 4 4 0 2 1 2 1 2 1 2 cert_box_139
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith)
    hp0 hp1 hp2

private lemma box_P0_P0_P0 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 0 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 0) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 0) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_0 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_1 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_1 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01, ← VTri_swap12, ← DTri_swap12]
    exact case_1 hp1 hp2 hp0 (by linarith) (by linarith) htri0 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_2 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_2 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12, ← VTri_swap01, ← DTri_swap01]
    exact case_2 hp2 hp0 hp1 htri2 (by linarith) (by linarith) ha hb

private lemma box_P0_P0_P1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 1 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 1) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_3 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_4 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_5 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_5 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_6 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_6 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_7 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P0_P0_P2 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 2 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 2) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_8 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_9 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_10 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_10 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_11 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_11 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_12 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P0_P1_P1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 1) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_13 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_14 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_14 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_15 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_16 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_17 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_17 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb

private lemma box_P0_P1_P2 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 2) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_18 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_19 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_20 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_21 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_22 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_23 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_24 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P0_P2_P2 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 2) (pieceSign 2) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_25 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_26 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_26 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_27 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_28 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_29 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_29 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb

private lemma box_P1_P1_P1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 1 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 1) y0 y1 y2 t ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 1) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_30 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_31 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_31 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01, ← VTri_swap12, ← DTri_swap12]
    exact case_31 hp1 hp2 hp0 (by linarith) (by linarith) htri0 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_32 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_32 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12, ← VTri_swap01, ← DTri_swap01]
    exact case_32 hp2 hp0 hp1 htri2 (by linarith) (by linarith) ha hb

private lemma box_P1_P1_P2 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 2 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 t ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 2) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_33 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_34 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_35 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_35 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_36 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_36 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_37 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P1_P2_P2 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 t ≤
    DTri (pieceSign 1) (pieceSign 2) (pieceSign 2) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_38 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_39 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_39 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_40 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_41 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_42 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_42 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb

private lemma box_P2_P2_P2 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 2 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 2) (pieceSign 2) (pieceSign 2) y0 y1 y2 t ≤
    DTri (pieceSign 2) (pieceSign 2) (pieceSign 2) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_43 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_44 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12]
    exact case_44 hp0 hp2 hp1 (by linarith) htri2 htri1 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01, ← VTri_swap12, ← DTri_swap12]
    exact case_44 hp1 hp2 hp0 (by linarith) (by linarith) htri0 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_45 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_45 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap12, ← DTri_swap12, ← VTri_swap01, ← DTri_swap01]
    exact case_45 hp2 hp0 hp1 htri2 (by linarith) (by linarith) ha hb

private lemma box_P0_P0_N0 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 3 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 3) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_46 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_47 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_48 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_48 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_49 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_49 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_50 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P0_P0_N1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 0 y1) (hp2 : InPiece 4 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 0) (pieceSign 4) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_51 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_52 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_53 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_53 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_54 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_54 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_55 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P0_P1_N0 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 3) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_56 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_57 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_58 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_59 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_60 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_61 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_62 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P0_P1_N1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 1) (pieceSign 4) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_63 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_64 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_65 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_66 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_67 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_68 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_69 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P0_P2_N0 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 2) (pieceSign 3) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_70 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_71 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_72 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_73 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_74 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_75 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_76 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P0_P2_N1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 0 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 t ≤
    DTri (pieceSign 0) (pieceSign 2) (pieceSign 4) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_77 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_78 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_79 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_80 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_81 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_82 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_83 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P1_P1_N0 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 3 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 t ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 3) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_84 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_85 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_86 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_86 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_87 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_87 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_88 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P1_P1_N1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 1 y1) (hp2 : InPiece 4 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 t ≤
    DTri (pieceSign 1) (pieceSign 1) (pieceSign 4) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_89 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_90 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_91 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_91 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_92 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_92 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_93 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P1_P2_N0 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 t ≤
    DTri (pieceSign 1) (pieceSign 2) (pieceSign 3) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_94 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_95 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_96 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_97 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_98 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_99 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_100 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P1_P2_N1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 1 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 t ≤
    DTri (pieceSign 1) (pieceSign 2) (pieceSign 4) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_101 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_102 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_103 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_104 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_105 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_106 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_107 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P2_P2_N0 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 3 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 t ≤
    DTri (pieceSign 2) (pieceSign 2) (pieceSign 3) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_108 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_109 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_110 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_110 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_111 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_111 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_112 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma box_P2_P2_N1 {y0 y1 y2 t : ℝ}
    (hp0 : InPiece 2 y0) (hp1 : InPiece 2 y1) (hp2 : InPiece 4 y2)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 t ≤
    DTri (pieceSign 2) (pieceSign 2) (pieceSign 4) y0 y1 y2 t := by
  refine dispatch_t hlo hhi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro htri0 htri1 htri2 ha hb hc
    exact case_113 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_114 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    exact case_115 hp0 hp1 hp2 htri0 htri1 htri2 ha hb hc
  · intro htri0 htri1 htri2 ha hb hc
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_115 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb hc
  · intro htri0 htri1 htri2 ha hb
    exact case_116 hp0 hp1 hp2 htri0 htri1 htri2 ha hb
  · intro htri0 htri1 htri2 ha hb
    dsimp only [tExpr]
    rw [← VTri_swap01, ← DTri_swap01]
    exact case_116 hp1 hp0 hp2 htri1 htri0 (by linarith) ha hb
  · intro htri0 htri1 htri2 ha hb
    exact case_117 hp0 hp1 hp2 htri0 htri1 htri2 ha hb

private lemma local_tri_ppp {y0 y1 y2 t : ℝ}
    (h0l : 0 ≤ y0) (h0r : y0 ≤ 1) (h1l : 0 ≤ y1) (h1r : y1 ≤ 1)
    (h2l : 0 ≤ y2) (h2r : y2 ≤ 1)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri true true true y0 y1 y2 t ≤ DTri true true true y0 y1 y2 t := by
  rcases split_pos h0l h0r with hp0 | hp0 | hp0 <;>
  rcases split_pos h1l h1r with hp1 | hp1 | hp1 <;>
  rcases split_pos h2l h2r with hp2 | hp2 | hp2
  · exact box_P0_P0_P0 hp0 hp1 hp2 hlo hhi
  · exact box_P0_P0_P1 hp0 hp1 hp2 hlo hhi
  · exact box_P0_P0_P2 hp0 hp1 hp2 hlo hhi
  ·
    refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    exact box_P0_P0_P1 hp0 hp2 hp1 hlo hhi
  · exact box_P0_P1_P1 hp0 hp1 hp2 hlo hhi
  · exact box_P0_P1_P2 hp0 hp1 hp2 hlo hhi
  ·
    refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    exact box_P0_P0_P2 hp0 hp2 hp1 hlo hhi
  ·
    refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    exact box_P0_P1_P2 hp0 hp2 hp1 hlo hhi
  · exact box_P0_P2_P2 hp0 hp1 hp2 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    refine tri_swap12 ?_ h1l h1r h0l h0r h2l h2r hlo hhi
    intro h1l h1r h2l h2r h0l h0r hlo hhi
    exact box_P0_P0_P1 hp1 hp2 hp0 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    exact box_P0_P1_P1 hp1 hp0 hp2 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    exact box_P0_P1_P2 hp1 hp0 hp2 hlo hhi
  ·
    refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    refine tri_swap01 ?_ h0l h0r h2l h2r h1l h1r hlo hhi
    intro h2l h2r h0l h0r h1l h1r hlo hhi
    exact box_P0_P1_P1 hp2 hp0 hp1 hlo hhi
  · exact box_P1_P1_P1 hp0 hp1 hp2 hlo hhi
  · exact box_P1_P1_P2 hp0 hp1 hp2 hlo hhi
  ·
    refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    refine tri_swap01 ?_ h0l h0r h2l h2r h1l h1r hlo hhi
    intro h2l h2r h0l h0r h1l h1r hlo hhi
    exact box_P0_P1_P2 hp2 hp0 hp1 hlo hhi
  ·
    refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    exact box_P1_P1_P2 hp0 hp2 hp1 hlo hhi
  · exact box_P1_P2_P2 hp0 hp1 hp2 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    refine tri_swap12 ?_ h1l h1r h0l h0r h2l h2r hlo hhi
    intro h1l h1r h2l h2r h0l h0r hlo hhi
    exact box_P0_P0_P2 hp1 hp2 hp0 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    refine tri_swap12 ?_ h1l h1r h0l h0r h2l h2r hlo hhi
    intro h1l h1r h2l h2r h0l h0r hlo hhi
    exact box_P0_P1_P2 hp1 hp2 hp0 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    exact box_P0_P2_P2 hp1 hp0 hp2 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    refine tri_swap12 ?_ h1l h1r h0l h0r h2l h2r hlo hhi
    intro h1l h1r h2l h2r h0l h0r hlo hhi
    refine tri_swap01 ?_ h1l h1r h2l h2r h0l h0r hlo hhi
    intro h2l h2r h1l h1r h0l h0r hlo hhi
    exact box_P0_P1_P2 hp2 hp1 hp0 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    refine tri_swap12 ?_ h1l h1r h0l h0r h2l h2r hlo hhi
    intro h1l h1r h2l h2r h0l h0r hlo hhi
    exact box_P1_P1_P2 hp1 hp2 hp0 hlo hhi
  ·
    refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    exact box_P1_P2_P2 hp1 hp0 hp2 hlo hhi
  ·
    refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    refine tri_swap01 ?_ h0l h0r h2l h2r h1l h1r hlo hhi
    intro h2l h2r h0l h0r h1l h1r hlo hhi
    exact box_P0_P2_P2 hp2 hp0 hp1 hlo hhi
  ·
    refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    refine tri_swap01 ?_ h0l h0r h2l h2r h1l h1r hlo hhi
    intro h2l h2r h0l h0r h1l h1r hlo hhi
    exact box_P1_P2_P2 hp2 hp0 hp1 hlo hhi
  · exact box_P2_P2_P2 hp0 hp1 hp2 hlo hhi

private lemma local_tri_ppn {y0 y1 y2 t : ℝ}
    (h0l : 0 ≤ y0) (h0r : y0 ≤ 1) (h1l : 0 ≤ y1) (h1r : y1 ≤ 1)
    (h2l : 0 ≤ y2) (h2r : y2 ≤ 1)
    (hlo : max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t)
    (hhi : t ≤ min y0 (min y1 y2)) :
    VTri true true false y0 y1 y2 t ≤ DTri true true false y0 y1 y2 t := by
  rcases split_pos h0l h0r with hp0 | hp0 | hp0 <;>
  rcases split_pos h1l h1r with hp1 | hp1 | hp1 <;>
  rcases split_neg h2l h2r with hp2 | hp2
  · exact box_P0_P0_N0 hp0 hp1 hp2 hlo hhi
  · exact box_P0_P0_N1 hp0 hp1 hp2 hlo hhi
  · exact box_P0_P1_N0 hp0 hp1 hp2 hlo hhi
  · exact box_P0_P1_N1 hp0 hp1 hp2 hlo hhi
  · exact box_P0_P2_N0 hp0 hp1 hp2 hlo hhi
  · exact box_P0_P2_N1 hp0 hp1 hp2 hlo hhi
  · refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro _ _ _ _ _ _ hlo' hhi'
    exact box_P0_P1_N0 hp1 hp0 hp2 hlo' hhi'
  · refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro _ _ _ _ _ _ hlo' hhi'
    exact box_P0_P1_N1 hp1 hp0 hp2 hlo' hhi'
  · exact box_P1_P1_N0 hp0 hp1 hp2 hlo hhi
  · exact box_P1_P1_N1 hp0 hp1 hp2 hlo hhi
  · exact box_P1_P2_N0 hp0 hp1 hp2 hlo hhi
  · exact box_P1_P2_N1 hp0 hp1 hp2 hlo hhi
  · refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro _ _ _ _ _ _ hlo' hhi'
    exact box_P0_P2_N0 hp1 hp0 hp2 hlo' hhi'
  · refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro _ _ _ _ _ _ hlo' hhi'
    exact box_P0_P2_N1 hp1 hp0 hp2 hlo' hhi'
  · refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro _ _ _ _ _ _ hlo' hhi'
    exact box_P1_P2_N0 hp1 hp0 hp2 hlo' hhi'
  · refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro _ _ _ _ _ _ hlo' hhi'
    exact box_P1_P2_N1 hp1 hp0 hp2 hlo' hhi'
  · exact box_P2_P2_N0 hp0 hp1 hp2 hlo hhi
  · exact box_P2_P2_N1 hp0 hp1 hp2 hlo hhi

private lemma local_tri_pnn {y0 y1 y2 t : ℝ}
    (h0l : 0 ≤ y0) (h0r : y0 ≤ 1) (h1l : 0 ≤ y1) (h1r : y1 ≤ 1)
    (h2l : 0 ≤ y2) (h2r : y2 ≤ 1) :
    VTri true false false y0 y1 y2 t ≤ DTri true false false y0 y1 y2 t := by
  have ⟨hd, hv⟩ := DTri_VTri_t_indep_false12 true y0 y1 y2 t
  rw [hd, hv]
  rcases split_pos h0l h0r with hp0 | hp0 | hp0 <;>
  rcases split_neg h1l h1r with hp1 | hp1 <;>
  rcases split_neg h2l h2r with hp2 | hp2
  · exact case_118 hp0 hp1 hp2
  · exact case_119 hp0 hp1 hp2
  · rw [← VTri_swap12, ← DTri_swap12]
    exact case_119 hp0 hp2 hp1
  · exact case_120 hp0 hp1 hp2
  · exact case_121 hp0 hp1 hp2
  · exact case_122 hp0 hp1 hp2
  · rw [← VTri_swap12, ← DTri_swap12]
    exact case_122 hp0 hp2 hp1
  · exact case_123 hp0 hp1 hp2
  · exact case_124 hp0 hp1 hp2
  · exact case_125 hp0 hp1 hp2
  · rw [← VTri_swap12, ← DTri_swap12]
    exact case_125 hp0 hp2 hp1
  · exact case_126 hp0 hp1 hp2

private lemma local_tri_nnn {y0 y1 y2 t : ℝ}
    (h0l : 0 ≤ y0) (h0r : y0 ≤ 1) (h1l : 0 ≤ y1) (h1r : y1 ≤ 1)
    (h2l : 0 ≤ y2) (h2r : y2 ≤ 1) :
    VTri false false false y0 y1 y2 t ≤ DTri false false false y0 y1 y2 t := by
  have ⟨hd, hv⟩ := DTri_VTri_t_indep_false12 false y0 y1 y2 t
  rw [hd, hv]
  rcases split_neg h0l h0r with hp0 | hp0 <;>
  rcases split_neg h1l h1r with hp1 | hp1 <;>
  rcases split_neg h2l h2r with hp2 | hp2
  · exact case_127 hp0 hp1 hp2
  · exact case_128 hp0 hp1 hp2
  · rw [← VTri_swap12, ← DTri_swap12]
    exact case_128 hp0 hp2 hp1
  · exact case_129 hp0 hp1 hp2
  · rw [← VTri_swap01, ← DTri_swap01, ← VTri_swap12, ← DTri_swap12]
    exact case_128 hp1 hp2 hp0
  · rw [← VTri_swap01, ← DTri_swap01]
    exact case_129 hp1 hp0 hp2
  · rw [← VTri_swap12, ← DTri_swap12, ← VTri_swap01, ← DTri_swap01]
    exact case_129 hp2 hp0 hp1
  · exact case_130 hp0 hp1 hp2


theorem local_tri_ineq :
    ∀ s0 s1 s2 y0 y1 y2 t,
      0 ≤ y0 → y0 ≤ 1 → 0 ≤ y1 → y1 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 →
      max (max 0 (y0 + y1 - 1)) (max (y0 + y2 - 1) (y1 + y2 - 1)) ≤ t →
      t ≤ min y0 (min y1 y2) →
      VTri s0 s1 s2 y0 y1 y2 t ≤ DTri s0 s1 s2 y0 y1 y2 t := by
  intro s0 s1 s2 y0 y1 y2 t h0l h0r h1l h1r h2l h2r hlo hhi
  cases s0 <;> cases s1 <;> cases s2
  · exact local_tri_nnn h0l h0r h1l h1r h2l h2r
  · refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    refine tri_swap01 ?_ h0l h0r h2l h2r h1l h1r hlo hhi
    intro h2l h2r h0l h0r h1l h1r _ _
    exact local_tri_pnn h2l h2r h0l h0r h1l h1r
  · refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r _ _
    exact local_tri_pnn h1l h1r h0l h0r h2l h2r
  · refine tri_swap01 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h1l h1r h0l h0r h2l h2r hlo hhi
    refine tri_swap12 ?_ h1l h1r h0l h0r h2l h2r hlo hhi
    intro h1l h1r h2l h2r h0l h0r hlo hhi
    exact local_tri_ppn h1l h1r h2l h2r h0l h0r hlo hhi
  · exact local_tri_pnn h0l h0r h1l h1r h2l h2r
  · refine tri_swap12 ?_ h0l h0r h1l h1r h2l h2r hlo hhi
    intro h0l h0r h2l h2r h1l h1r hlo hhi
    exact local_tri_ppn h0l h0r h2l h2r h1l h1r hlo hhi
  · exact local_tri_ppn h0l h0r h1l h1r h2l h2r hlo hhi
  · exact local_tri_ppp h0l h0r h1l h1r h2l h2r hlo hhi

end T4Proof

theorem BR.solution :
    Boundless.Problems.Curated.ClusterLpGapCorrelationClustering.Upper :=
  T4Proof.upper_from_local_tri T4Proof.local_tri_ineq
