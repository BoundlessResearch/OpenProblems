import Boundless.Problems.Curated.StrictSeparationNc2OMonotoneStrictSubsetO
import Mathlib

namespace CPLX0450
open DriveCurated.Batch267.TC1326

def evalG {α : Type} (F : List α → GateOp → α) : List α → List GateOp → List α
  | acc, [] => acc
  | acc, g :: gs => evalG F (acc ++ [F acc g]) gs

def Fb (acc : List Bool) : GateOp → Bool
  | .const v => v
  | .copy u => acc.getD u false
  | .notG u => !(acc.getD u false)
  | .andG u v => acc.getD u false && acc.getD v false
  | .orG u v => acc.getD u false || acc.getD v false

def Fd (acc : List Nat) : GateOp → Nat
  | .const _ => 0
  | .copy u => acc.getD u 0 + 1
  | .notG u => acc.getD u 0 + 1
  | .andG u v => max (acc.getD u 0) (acc.getD v 0) + 1
  | .orG u v => max (acc.getD u 0) (acc.getD v 0) + 1

theorem listGetDBool_eq (l : List Bool) (i : Nat) : listGetDBool l i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [listGetDBool]
  | cons b bs ih => cases i <;> simp [listGetDBool, ih]

theorem listGetDNat_eq (l : List Nat) (i : Nat) : listGetDNat l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [listGetDNat]
  | cons b bs ih => cases i <;> simp [listGetDNat, ih]

theorem evalGatesAux_eq (acc : List Bool) (gs : List GateOp) :
    evalGatesAux acc gs = evalG Fb acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    rw [evalG, ← ih]
    cases g <;> simp [evalGatesAux, Fb, listGetDBool_eq]

theorem runDepthsAux_eq (acc : List Nat) (gs : List GateOp) :
    runDepthsAux acc gs = evalG Fd acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    rw [evalG, ← ih]
    cases g <;> simp [runDepthsAux, Fd, listGetDNat_eq, maxNat] <;> rfl

theorem evalG_append {α : Type} (F : List α → GateOp → α) (acc : List α) (a b : List GateOp) :
    evalG F acc (a ++ b) = evalG F (evalG F acc a) b := by
  induction a generalizing acc with
  | nil => rfl
  | cons g gs ih => simp [evalG, ih]

theorem evalG_prefix {α : Type} (F : List α → GateOp → α) (acc : List α) (gs : List GateOp) :
    ∃ t, evalG F acc gs = acc ++ t ∧ t.length = gs.length := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp [evalG]⟩
  | cons g gs ih =>
    obtain ⟨t, ht, hl⟩ := ih (acc ++ [F acc g])
    exact ⟨F acc g :: t, by simp [evalG, ht], by simp [hl]⟩

theorem evalG_length {α : Type} (F : List α → GateOp → α) (acc : List α) (gs : List GateOp) :
    (evalG F acc gs).length = acc.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := evalG_prefix F acc gs
  simp [ht, hl]

theorem getD_append_lt {α : Type} (l t : List α) (i : Nat) (d : α) (h : i < l.length) :
    (l ++ t).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem evalG_keep {α : Type} (F : List α → GateOp → α) (acc : List α) (gs : List GateOp)
    (i : Nat) (d : α) (h : i < acc.length) : (evalG F acc gs).getD i d = acc.getD i d := by
  obtain ⟨t, ht, _⟩ := evalG_prefix F acc gs
  rw [ht, getD_append_lt _ _ _ _ h]

def LocalF {α : Type} (F : List α → GateOp → α) (d : α) : Prop :=
  ∀ (l1 l2 : List α) (g : GateOp) (bound : Nat), ValidGateOp bound g →
    (∀ u, u < bound → l1.getD u d = l2.getD u d) → F l1 g = F l2 g

theorem localFb : LocalF Fb false := by
  intro l1 l2 g bound hv h
  cases g with
  | const v => rfl
  | copy u => simp only [Fb, h u hv]
  | notG u => simp only [Fb, h u hv]
  | andG u v => simp only [Fb, h u hv.1, h v hv.2]
  | orG u v => simp only [Fb, h u hv.1, h v hv.2]

theorem localFd : LocalF Fd 0 := by
  intro l1 l2 g bound hv h
  cases g with
  | const v => rfl
  | copy u => simp only [Fd, h u hv]
  | notG u => simp only [Fd, h u hv]
  | andG u v => simp only [Fd, h u hv.1, h v hv.2]
  | orG u v => simp only [Fd, h u hv.1, h v hv.2]

/-- Self-consistency: every gate wire equals the gate function applied to the final wire list. -/
theorem evalG_self {α : Type} (F : List α → GateOp → α) (d : α) (hF : LocalF F d)
    (acc : List α) (gs : List GateOp) (hv : ValidGates acc.length gs)
    (p : Nat) (hp : p < gs.length) :
    (evalG F acc gs).getD (acc.length + p) d =
      F (evalG F acc gs) (gs.getD p (.const false)) := by
  induction gs generalizing acc p with
  | nil => simp at hp
  | cons g gs ih =>
    have hv' : ValidGates (acc ++ [F acc g]).length gs := by
      simpa using hv.2
    cases p with
    | zero =>
      simp only [evalG, List.getD_cons_zero, Nat.add_zero]
      have hlen : acc.length < (acc ++ [F acc g]).length := by simp
      rw [evalG_keep F _ gs _ d hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      apply hF acc _ g acc.length hv.1
      intro u hu
      rw [evalG_keep F _ gs _ d (by simp; omega), getD_append_lt _ _ _ _ hu]
    | succ p =>
      simp only [evalG, List.getD_cons_succ]
      have := ih (acc ++ [F acc g]) hv' p (by simpa using hp)
      simpa [Nat.add_assoc, Nat.add_comm 1 p] using this

theorem validGates_append (s : Nat) (a b : List GateOp) :
    ValidGates s (a ++ b) ↔ ValidGates s a ∧ ValidGates (s + a.length) b := by
  induction a generalizing s with
  | nil => simp [ValidGates]
  | cons g gs ih =>
    simp only [List.cons_append, ValidGates, ih, List.length_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by simpa [Nat.add_assoc, Nat.add_comm 1] using h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by simpa [Nat.add_assoc, Nat.add_comm 1] using h3⟩

/-- Concatenation of `N` uniform blocks of length `L`. -/
def blocks {α : Type} (N : Nat) (f : Nat → List α) : List α :=
  ((List.range N).map f).flatten

theorem blocks_succ {α : Type} (N : Nat) (f : Nat → List α) :
    blocks (N + 1) f = blocks N f ++ f N := by
  simp [blocks, List.range_succ]

theorem blocks_length {α : Type} (N L : Nat) (f : Nat → List α) (hf : ∀ q, q < N → (f q).length = L) :
    (blocks N f).length = N * L := by
  induction N with
  | zero => simp [blocks]
  | succ N ih =>
    rw [blocks_succ, List.length_append, ih (fun q hq => hf q (by omega)), hf N (by omega)]
    ring

theorem blocks_getD {α : Type} (N L : Nat) (f : Nat → List α) (hf : ∀ q, q < N → (f q).length = L)
    (q p : Nat) (hq : q < N) (hp : p < L) (d : α) :
    (blocks N f).getD (q * L + p) d = (f q).getD p d := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [blocks_succ]
    have hlen := blocks_length N L f (fun q hq => hf q (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
    · rw [getD_append_lt _ _ _ _ (by rw [hlen]; nlinarith)]
      exact ih (fun q hq => hf q (by omega)) hq
    · subst hq
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hlen]; omega)]
      rw [hlen]; simp

theorem blocks_valid (N L s : Nat) (f : Nat → List GateOp) (hf : ∀ q, q < N → (f q).length = L)
    (hv : ∀ q, q < N → ValidGates (s + q * L) (f q)) : ValidGates s (blocks N f) := by
  induction N with
  | zero => simp [blocks, ValidGates]
  | succ N ih =>
    rw [blocks_succ, validGates_append]
    refine ⟨ih (fun q hq => hf q (by omega)) (fun q hq => hv q (by omega)), ?_⟩
    rw [blocks_length N L f (fun q hq => hf q (by omega))]
    exact hv N (by omega)

theorem blocks_mem {α : Type} (N : Nat) (f : Nat → List α) (x : α) :
    x ∈ blocks N f ↔ ∃ q, q < N ∧ x ∈ f q := by
  simp [blocks, List.mem_flatten]

theorem isMono_iff (gs : List GateOp) : IsMonotoneGates gs ↔ ∀ g ∈ gs, IsMonotoneOp g := by
  induction gs with
  | nil => simp [IsMonotoneGates]
  | cons g gs ih => simp [IsMonotoneGates, ih]

theorem allLt_iff (b : Nat) (ws : List Nat) : AllLt b ws ↔ ∀ w ∈ ws, w < b := by
  induction ws with
  | nil => simp [AllLt]
  | cons g gs ih => simp [AllLt, ih]

end CPLX0450

namespace CPLX0450
open DriveCurated.Batch267.TC1326

/-! ## Layout of the monotone layer -/

def Wd (K : Nat) : Nat := (K + 1) * 2
def Dsz (n K : Nat) : Nat := (n + 1) * Wd K

/-- offset (relative to `n`) of DP table `i`, row `r`, entry `t`, gate `b`. -/
def dpOff (n K i r t b : Nat) : Nat := i * Dsz n K + (r * Wd K + (t * 2 + b))

def dpPair (n K i r t : Nat) : List GateOp :=
  match r, t with
  | 0, t => [.const (decide (t = 0)), .const (decide (t = 0))]
  | _ + 1, 0 => [.const true, .const true]
  | r' + 1, t' + 1 =>
    [if r' = i then .const false else .andG r' (n + dpOff n K i r' t' 1),
     .orG (n + dpOff n K i r' (t' + 1) 1) (n + dpOff n K i (r' + 1) (t' + 1) 0)]

def dpAll (n K : Nat) : List GateOp :=
  blocks (n + 1) (fun i => blocks (n + 1) (fun r => blocks (K + 1) (fun t => dpPair n K i r t)))

theorem dpPair_length (n K i r t : Nat) : (dpPair n K i r t).length = 2 := by
  unfold dpPair; split <;> rfl

theorem dpRow_length (n K i r : Nat) :
    (blocks (K + 1) (fun t => dpPair n K i r t)).length = Wd K :=
  blocks_length _ _ _ (fun t _ => dpPair_length n K i r t)

theorem dpTab_length (n K i : Nat) :
    (blocks (n + 1) (fun r => blocks (K + 1) (fun t => dpPair n K i r t))).length = Dsz n K :=
  blocks_length _ _ _ (fun r _ => dpRow_length n K i r)

theorem dpAll_length (n K : Nat) : (dpAll n K).length = (n + 1) * Dsz n K :=
  blocks_length _ _ _ (fun i _ => dpTab_length n K i)

theorem dpAll_getD (n K i r t b : Nat) (hi : i ≤ n) (hr : r ≤ n) (ht : t ≤ K) (hb : b < 2) :
    (dpAll n K).getD (dpOff n K i r t b) (.const false) = (dpPair n K i r t).getD b (.const false) := by
  unfold dpAll dpOff
  rw [blocks_getD _ _ _ (fun i _ => dpTab_length n K i) i _ (by omega)
    (by unfold Dsz; have : t * 2 + b < Wd K := by unfold Wd; omega
        nlinarith)]
  rw [blocks_getD _ _ _ (fun r _ => dpRow_length n K i r) r _ (by omega)
    (by unfold Wd; omega)]
  rw [blocks_getD _ _ _ (fun t _ => dpPair_length n K i r t) t _ (by omega) hb]

theorem dpOff_lt (n K i r t b : Nat) (hi : i ≤ n) (hr : r ≤ n) (ht : t ≤ K) (hb : b < 2) :
    dpOff n K i r t b < (n + 1) * Dsz n K := by
  have h2 : r * Wd K + (t * 2 + b) < Dsz n K := by
    unfold Dsz Wd
    have h1 : t * 2 + b < (K + 1) * 2 := by omega
    have : r * ((K + 1) * 2) + (K + 1) * 2 ≤ (n + 1) * ((K + 1) * 2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h3 : (i + 1) * Dsz n K ≤ (n + 1) * Dsz n K := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h3
  unfold dpOff
  omega

theorem dpAll_valid (n K : Nat) : ValidGates n (dpAll n K) := by
  unfold dpAll
  apply blocks_valid _ _ _ _ (fun i _ => dpTab_length n K i)
  intro i hi
  apply blocks_valid _ _ _ _ (fun r _ => dpRow_length n K i r)
  intro r hr
  apply blocks_valid _ _ _ _ (fun t _ => dpPair_length n K i r t)
  intro t ht
  match r, t with
  | 0, t => simp [dpPair, ValidGates, ValidGateOp]
  | _ + 1, 0 => simp [dpPair, ValidGates, ValidGateOp]
  | r' + 1, t' + 1 =>
    have hW : (r' + 1) * Wd K = r' * Wd K + Wd K := by ring
    have hW2 : Wd K = (K + 1) * 2 := rfl
    simp only [dpPair, ValidGates, ValidGateOp, dpOff]
    refine ⟨?_, ⟨?_, ?_⟩, trivial⟩
    · split_ifs with hri
      · trivial
      · rw [hW]
        constructor <;> omega
    · rw [hW]; omega
    · rw [hW]; omega

/-- number of true bits among positions `< r`, excluding position `i`. -/
def cnt (xs : List Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => cnt xs i r + (if r ≠ i ∧ xs.getD r false = true then 1 else 0)

theorem cnt_rel (xs : List Bool) (n i : Nat) (hi : i < n) :
    ∀ r, r ≤ n → cnt xs i r + (if i < r ∧ xs.getD i false = true then 1 else 0) = cnt xs n r := by
  intro r
  induction r with
  | zero => intro _; simp [cnt]
  | succ r ih =>
    intro hr
    have h := ih (by omega)
    simp only [cnt]
    have hrn : r ≠ n := by omega
    by_cases hri : r = i
    · subst hri
      have h1 : ¬ r < r := lt_irrefl _
      have h2 : r < r + 1 := by omega
      cases hb : xs.getD r false <;> simp only [hb] at h ⊢ <;> simp [h2, hrn] at h ⊢ <;> omega
    · have e1 : (i < r + 1) ↔ (i < r) := by omega
      simp only [e1]
      cases hb : xs.getD r false <;> cases hbi : xs.getD i false <;>
        simp only [hbi] at h ⊢ <;> simp [hri, hrn] at h ⊢ <;> omega

theorem cnt_neg (xs : List Bool) (n i : Nat) (hi : i < n) :
    decide (cnt xs n n ≤ cnt xs i n) = !(xs.getD i false) := by
  have h := cnt_rel xs n i hi n le_rfl
  cases hx : xs.getD i false <;> simp only [hx] at h ⊢ <;> simp [hi] at h ⊢ <;> omega

end CPLX0450

namespace CPLX0450
open DriveCurated.Batch267.TC1326

/-! ## Dual-rail blocks -/

def Ssz (s : Nat) : Nat := s * 2 + 1

def bPos (n K s k p : Nat) : Nat := n + ((n + 1) * Dsz n K + (k * Ssz s + p))

def Pw (n K s k u : Nat) : Nat := if u < n then u else bPos n K s k ((u - n) * 2 + 0)
def Nw (n K s k u : Nat) : Nat :=
  if u < n then n + dpOff n K u n k 1 else bPos n K s k ((u - n) * 2 + 1)

def dualPair (n K s k : Nat) : GateOp → List GateOp
  | .const v => [.const v, .const (!v)]
  | .copy u => [.copy (Pw n K s k u), .copy (Nw n K s k u)]
  | .notG u => [.copy (Nw n K s k u), .copy (Pw n K s k u)]
  | .andG u v => [.andG (Pw n K s k u) (Pw n K s k v), .orG (Nw n K s k u) (Nw n K s k v)]
  | .orG u v => [.orG (Pw n K s k u) (Pw n K s k v), .andG (Nw n K s k u) (Nw n K s k v)]

def dualAll (n K : Nat) (gs : List GateOp) (k : Nat) : List GateOp :=
  blocks gs.length (fun p => dualPair n K gs.length k (gs.getD p (.const false)))

def blk (n K : Nat) (gs : List GateOp) (out k : Nat) : List GateOp :=
  dualAll n K gs k ++ [.andG (n + dpOff n K n n k 1) (Pw n K gs.length k out)]

def monoGates (n K : Nat) (gs : List GateOp) (out : Nat) : List GateOp :=
  dpAll n K ++ blocks K (fun k => blk n K gs out k)

def Apos (n K s k : Nat) : Nat := bPos n K s k (s * 2)
def Bpos (n K k : Nat) : Nat := n + dpOff n K n n (k + 1) 1

def outW (n K s : Nat) : List Nat := blocks K (fun k => [Apos n K s k, Bpos n K k])

theorem dualPair_length (n K s k : Nat) (g : GateOp) : (dualPair n K s k g).length = 2 := by
  cases g <;> rfl

theorem dualAll_length (n K : Nat) (gs : List GateOp) (k : Nat) :
    (dualAll n K gs k).length = gs.length * 2 :=
  blocks_length _ _ _ (fun _ _ => dualPair_length _ _ _ _ _)

theorem blk_length (n K : Nat) (gs : List GateOp) (out k : Nat) :
    (blk n K gs out k).length = Ssz gs.length := by
  simp [blk, dualAll_length, Ssz]

theorem monoGates_length (n K : Nat) (gs : List GateOp) (out : Nat) :
    (monoGates n K gs out).length = (n + 1) * Dsz n K + K * Ssz gs.length := by
  simp only [monoGates, List.length_append, dpAll_length]
  rw [blocks_length _ _ _ (fun k _ => blk_length n K gs out k)]

theorem validGates_getD (s : Nat) (gs : List GateOp) (hv : ValidGates s gs) (p : Nat)
    (hp : p < gs.length) : ValidGateOp (s + p) (gs.getD p (.const false)) := by
  induction gs generalizing s p with
  | nil => simp at hp
  | cons g gs ih =>
    cases p with
    | zero => simpa using hv.1
    | succ p =>
      have := ih (s + 1) hv.2 p (by simpa using hp)
      simpa [Nat.add_assoc, Nat.add_comm 1 p] using this

theorem Pw_lt (n K s k u p : Nat) (hu : u < n + p) :
    Pw n K s k u < n + ((n + 1) * Dsz n K + (k * Ssz s + p * 2)) := by
  unfold Pw bPos
  split
  · omega
  · generalize (n + 1) * Dsz n K = A
    generalize k * Ssz s = B
    omega

theorem Nw_lt (n K s k u p : Nat) (hu : u < n + p) (hk : k ≤ K) :
    Nw n K s k u < n + ((n + 1) * Dsz n K + (k * Ssz s + p * 2)) := by
  unfold Nw bPos
  split
  · have := dpOff_lt n K u n k 1 (by omega) le_rfl hk (by omega)
    omega
  · generalize (n + 1) * Dsz n K = A
    generalize k * Ssz s = B
    omega

theorem dualPair_valid (n K s k p : Nat) (g : GateOp) (hk : k ≤ K)
    (hg : ValidGateOp (n + p) g) :
    ValidGates (n + ((n + 1) * Dsz n K + (k * Ssz s + p * 2))) (dualPair n K s k g) := by
  have hP := fun u (hu : u < n + p) => Pw_lt n K s k u p hu
  have hN := fun u (hu : u < n + p) => Nw_lt n K s k u p hu hk
  cases g with
  | const v => simp [dualPair, ValidGates, ValidGateOp]
  | copy u =>
    simp only [dualPair, ValidGates, ValidGateOp] at hg ⊢
    exact ⟨hP u hg, by have := hN u hg; omega, trivial⟩
  | notG u =>
    simp only [dualPair, ValidGates, ValidGateOp] at hg ⊢
    exact ⟨hN u hg, by have := hP u hg; omega, trivial⟩
  | andG u v =>
    simp only [dualPair, ValidGates, ValidGateOp] at hg ⊢
    refine ⟨⟨hP u hg.1, hP v hg.2⟩, ⟨?_, ?_⟩, trivial⟩
    · have := hN u hg.1; omega
    · have := hN v hg.2; omega
  | orG u v =>
    simp only [dualPair, ValidGates, ValidGateOp] at hg ⊢
    refine ⟨⟨hP u hg.1, hP v hg.2⟩, ⟨?_, ?_⟩, trivial⟩
    · have := hN u hg.1; omega
    · have := hN v hg.2; omega

theorem blk_valid (n K : Nat) (gs : List GateOp) (out k : Nat) (hk : k ≤ K)
    (hgs : ValidGates n gs) (hout : out < n + gs.length) :
    ValidGates (n + ((n + 1) * Dsz n K + k * Ssz gs.length)) (blk n K gs out k) := by
  unfold blk
  rw [validGates_append]
  constructor
  · unfold dualAll
    apply blocks_valid _ _ _ _ (fun p _ => dualPair_length _ _ _ _ _)
    intro p hp
    have := dualPair_valid n K gs.length k p (gs.getD p (.const false)) hk
      (validGates_getD n gs hgs p hp)
    simpa [Nat.add_assoc] using this
  · rw [dualAll_length]
    simp only [ValidGates, ValidGateOp, and_true]
    constructor
    · have := dpOff_lt n K n n k 1 le_rfl le_rfl hk (by omega)
      omega
    · have := Pw_lt n K gs.length k out gs.length hout
      simpa [Nat.add_assoc] using this

theorem monoGates_valid (n K : Nat) (gs : List GateOp) (out : Nat)
    (hgs : ValidGates n gs) (hout : out < n + gs.length) :
    ValidGates n (monoGates n K gs out) := by
  unfold monoGates
  rw [validGates_append]
  refine ⟨dpAll_valid n K, ?_⟩
  apply blocks_valid _ _ _ _ (fun k _ => blk_length n K gs out k)
  intro k hk
  rw [dpAll_length]
  have := blk_valid n K gs out k (by omega) hgs hout
  simpa [Nat.add_assoc] using this

theorem monoGates_mono (n K : Nat) (gs : List GateOp) (out : Nat) :
    IsMonotoneGates (monoGates n K gs out) := by
  rw [isMono_iff]
  intro g hg
  simp only [monoGates, List.mem_append, dpAll, blocks_mem] at hg
  rcases hg with ⟨i, _, r, _, t, _, hg⟩ | ⟨k, _, hg⟩
  · unfold dpPair at hg
    split at hg
    · simp at hg; subst hg; trivial
    · simp at hg; subst hg; trivial
    · simp at hg
      rcases hg with h | rfl
      · split at h <;> subst h <;> trivial
      · trivial
  · simp only [blk, dualAll, List.mem_append, blocks_mem, List.mem_singleton] at hg
    rcases hg with ⟨p, _, hg⟩ | rfl
    · generalize gs.getD p (.const false) = g0 at hg
      cases g0 <;> simp [dualPair] at hg <;> rcases hg with rfl | rfl <;> trivial
    · trivial

/-! ## Semantics of the monotone layer -/

section Sem
variable (n K : Nat) (gs : List GateOp) (out : Nat) (xs : List Bool)

abbrev ev : List Bool := evalG Fb xs (monoGates n K gs out)

theorem ev_gate (hx : xs.length = n) (hgs : ValidGates n gs) (hout : out < n + gs.length)
    (p : Nat) (hp : p < (monoGates n K gs out).length) :
    (ev n K gs out xs).getD (n + p) false =
      Fb (ev n K gs out xs) ((monoGates n K gs out).getD p (.const false)) := by
  have := evalG_self Fb false localFb xs (monoGates n K gs out)
    (by rw [hx]; exact monoGates_valid n K gs out hgs hout) p hp
  rw [hx] at this
  exact this

theorem ev_input (hx : xs.length = n) (u : Nat) (hu : u < n) :
    (ev n K gs out xs).getD u false = xs.getD u false :=
  evalG_keep Fb xs _ u false (by omega)

theorem mono_getD_dp (i r t b : Nat) (hi : i ≤ n) (hr : r ≤ n) (ht : t ≤ K) (hb : b < 2) :
    (monoGates n K gs out).getD (dpOff n K i r t b) (.const false) =
      (dpPair n K i r t).getD b (.const false) := by
  unfold monoGates
  rw [getD_append_lt _ _ _ _ (by rw [dpAll_length]; exact dpOff_lt n K i r t b hi hr ht hb)]
  exact dpAll_getD n K i r t b hi hr ht hb

theorem mono_getD_blk (k q : Nat) (hk : k < K) (hq : q < Ssz gs.length) :
    (monoGates n K gs out).getD ((n + 1) * Dsz n K + (k * Ssz gs.length + q)) (.const false) =
      (blk n K gs out k).getD q (.const false) := by
  unfold monoGates
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [dpAll_length]; omega)]
  rw [dpAll_length, Nat.add_sub_cancel_left]
  have := blocks_getD K (Ssz gs.length) (fun k => blk n K gs out k)
    (fun k _ => blk_length n K gs out k) k q hk hq (.const false)
  simpa [List.getD_eq_getElem?_getD] using this

theorem step_bool (c t : Nat) (b : Bool) (P : Prop) [Decidable P] (hP : P ↔ b = true) :
    (decide (t + 1 ≤ c) || (b && decide (t ≤ c))) = decide (t + 1 ≤ c + if P then 1 else 0) := by
  cases b
  · have hn : ¬ P := by simpa using hP
    simp [hn]
  · have hp : P := by simpa using hP
    by_cases h2 : t ≤ c
    · simp [hp, h2]
    · simp [hp, h2]; omega

theorem dp_val (hx : xs.length = n) (hgs : ValidGates n gs) (hout : out < n + gs.length)
    (i : Nat) (hi : i ≤ n) : ∀ r, r ≤ n → ∀ t, t ≤ K →
    (ev n K gs out xs).getD (n + dpOff n K i r t 1) false = decide (t ≤ cnt xs i r) := by
  have hML := monoGates_length n K gs out
  have gate : ∀ r t b, r ≤ n → t ≤ K → b < 2 →
      (ev n K gs out xs).getD (n + dpOff n K i r t b) false =
        Fb (ev n K gs out xs) ((dpPair n K i r t).getD b (.const false)) := by
    intro r t b hr ht hb
    rw [ev_gate n K gs out xs hx hgs hout _ (by
      have := dpOff_lt n K i r t b hi hr ht hb; rw [hML]; omega)]
    rw [mono_getD_dp n K gs out i r t b hi hr ht hb]
  intro r
  induction r with
  | zero =>
    intro _ t ht
    rw [gate 0 t 1 (by omega) ht (by omega)]
    simp [dpPair, Fb, cnt]
  | succ r ih =>
    intro hr t ht
    cases t with
    | zero =>
      rw [gate (r + 1) 0 1 hr ht (by omega)]
      simp [dpPair, Fb]
    | succ t =>
      rw [gate (r + 1) (t + 1) 1 hr ht (by omega)]
      simp only [dpPair, List.getD_cons_succ, List.getD_cons_zero, Fb]
      rw [ih (by omega) (t + 1) ht, gate (r + 1) (t + 1) 0 hr ht (by omega)]
      simp only [dpPair, List.getD_cons_zero]
      have hxr := ev_input n K gs out xs hx r (by omega)
      have ih2 := ih (by omega) t (by omega)
      simp only [cnt]
      split
      · rename_i hri
        simp [Fb, hri]
      · rename_i hri
        simp only [Fb]
        rw [hxr, ih2]
        exact step_bool _ _ _ _ ⟨fun h => h.2, fun h => ⟨hri, h⟩⟩

end Sem

end CPLX0450

namespace CPLX0450
open DriveCurated.Batch267.TC1326

theorem cnt_le (xs : List Bool) (i : Nat) : ∀ r, cnt xs i r ≤ r := by
  intro r
  induction r with
  | zero => simp [cnt]
  | succ r ih => simp only [cnt]; split <;> omega

section Sem2
variable (n K : Nat) (gs : List GateOp) (out : Nat) (xs : List Bool)

theorem blk_getD_pair (k p b : Nat) (hp : p < gs.length) (hb : b < 2) :
    (blk n K gs out k).getD (p * 2 + b) (.const false) =
      (dualPair n K gs.length k (gs.getD p (.const false))).getD b (.const false) := by
  unfold blk
  rw [getD_append_lt _ _ _ _ (by rw [dualAll_length]; omega)]
  unfold dualAll
  exact blocks_getD _ _ _ (fun p _ => dualPair_length _ _ _ _ _) p b hp hb _

theorem blk_getD_last (k : Nat) :
    (blk n K gs out k).getD (gs.length * 2) (.const false) =
      .andG (n + dpOff n K n n k 1) (Pw n K gs.length k out) := by
  unfold blk
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [dualAll_length]), dualAll_length]
  simp

theorem ev_blk (hx : xs.length = n) (hgs : ValidGates n gs) (hout : out < n + gs.length)
    (k q : Nat) (hk : k < K) (hq : q < Ssz gs.length) :
    (ev n K gs out xs).getD (bPos n K gs.length k q) false =
      Fb (ev n K gs out xs) ((blk n K gs out k).getD q (.const false)) := by
  unfold bPos
  rw [ev_gate n K gs out xs hx hgs hout]
  · rw [mono_getD_blk n K gs out k q hk hq]
  · rw [monoGates_length]
    have : k * Ssz gs.length + Ssz gs.length ≤ K * Ssz gs.length := by
      have : (k + 1) * Ssz gs.length ≤ K * Ssz gs.length := Nat.mul_le_mul_right _ hk
      nlinarith
    omega

theorem dual_val (hx : xs.length = n) (hgs : ValidGates n gs) (hout : out < n + gs.length)
    (hnK : n < K) :
    ∀ w, w < n + gs.length →
      (ev n K gs out xs).getD (Pw n K gs.length (cnt xs n n) w) false =
        (evalG Fb xs gs).getD w false ∧
      (ev n K gs out xs).getD (Nw n K gs.length (cnt xs n n) w) false =
        !(evalG Fb xs gs).getD w false := by
  have hwtn : cnt xs n n ≤ n := cnt_le xs n n
  intro w
  induction w using Nat.strong_induction_on with
  | _ w IH =>
  intro hw
  by_cases hwn : w < n
  · simp only [Pw, Nw, hwn, ↓reduceIte]
    rw [ev_input n K gs out xs hx w hwn,
      dp_val n K gs out xs hx hgs hout w (by omega) n le_rfl (cnt xs n n) (by omega),
      cnt_neg xs n w hwn, evalG_keep Fb xs gs w false (by omega)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, w = n + p := ⟨w - n, by omega⟩
    have hp : p < gs.length := by omega
    have hPw : Pw n K gs.length (cnt xs n n) (n + p) = bPos n K gs.length (cnt xs n n) (p * 2 + 0) := by
      simp [Pw]
    have hNw : Nw n K gs.length (cnt xs n n) (n + p) = bPos n K gs.length (cnt xs n n) (p * 2 + 1) := by
      simp [Nw]
    have hC := evalG_self Fb false localFb xs gs (by rw [hx]; exact hgs) p hp
    rw [hx] at hC
    rw [hPw, hNw, hC,
      ev_blk n K gs out xs hx hgs hout (cnt xs n n) (p * 2 + 0) (by omega) (by unfold Ssz; omega),
      ev_blk n K gs out xs hx hgs hout (cnt xs n n) (p * 2 + 1) (by omega) (by unfold Ssz; omega),
      blk_getD_pair n K gs out (cnt xs n n) p 0 hp (by omega),
      blk_getD_pair n K gs out (cnt xs n n) p 1 hp (by omega)]
    have hv := validGates_getD n gs hgs p hp
    generalize gs.getD p (.const false) = g at hv ⊢
    cases g with
    | const v => simp [dualPair, Fb]
    | copy u =>
      have := IH u (by simp [ValidGateOp] at hv; omega) (by simp [ValidGateOp] at hv; omega)
      simp only [dualPair, List.getD_cons_zero, List.getD_cons_succ, Fb]
      exact ⟨this.1, this.2⟩
    | notG u =>
      have := IH u (by simp [ValidGateOp] at hv; omega) (by simp [ValidGateOp] at hv; omega)
      simp only [dualPair, List.getD_cons_zero, List.getD_cons_succ, Fb]
      rw [this.1, this.2]; simp
    | andG u v =>
      simp only [ValidGateOp] at hv
      have h1 := IH u (by omega) (by omega)
      have h2 := IH v (by omega) (by omega)
      simp only [dualPair, List.getD_cons_zero, List.getD_cons_succ, Fb]
      rw [h1.1, h1.2, h2.1, h2.2]; simp
    | orG u v =>
      simp only [ValidGateOp] at hv
      have h1 := IH u (by omega) (by omega)
      have h2 := IH v (by omega) (by omega)
      simp only [dualPair, List.getD_cons_zero, List.getD_cons_succ, Fb]
      rw [h1.1, h1.2, h2.1, h2.2]; simp

theorem A_val (hx : xs.length = n) (hgs : ValidGates n gs) (hout : out < n + gs.length)
    (k : Nat) (hk : k < K) :
    (ev n K gs out xs).getD (Apos n K gs.length k) false =
      (decide (k ≤ cnt xs n n) && (ev n K gs out xs).getD (Pw n K gs.length k out) false) := by
  unfold Apos
  rw [ev_blk n K gs out xs hx hgs hout k (gs.length * 2) hk (by unfold Ssz; omega), blk_getD_last]
  simp only [Fb]
  rw [dp_val n K gs out xs hx hgs hout n le_rfl n le_rfl k (by omega)]

theorem B_val (hx : xs.length = n) (hgs : ValidGates n gs) (hout : out < n + gs.length)
    (k : Nat) (hk : k < K) :
    (ev n K gs out xs).getD (Bpos n K k) false = decide (k + 1 ≤ cnt xs n n) :=
  dp_val n K gs out xs hx hgs hout n le_rfl n le_rfl (k + 1) (by omega)

end Sem2

theorem outW_length (n K s : Nat) : (outW n K s).length = K * 2 :=
  blocks_length _ _ _ (fun _ _ => rfl)

theorem map_getD (l : List Nat) (f : Nat → Bool) (i : Nat) (h : i < l.length) :
    (l.map f).getD i false = f (l.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]

theorem outW_getD (n K s k b : Nat) (hk : k < K) (hb : b < 2) :
    (outW n K s).getD (k * 2 + b) 0 = [Apos n K s k, Bpos n K k].getD b 0 :=
  blocks_getD K 2 (fun k => [Apos n K s k, Bpos n K k]) (fun _ _ => rfl) k b hk hb 0

/-! ## OR selection -/

def orRange (f : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => false
  | N + 1 => orRange f s N || f (s + N)

theorem orRange_congr (f g : Nat → Bool) (s N : Nat) (h : ∀ k, s ≤ k → k < s + N → f k = g k) :
    orRange f s N = orRange g s N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [orRange]
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (s + N) (by omega) (by omega)]

theorem orRange_add (f : Nat → Bool) (s a b : Nat) :
    orRange f s (a + b) = (orRange f s a || orRange f (s + a) b) := by
  induction b with
  | zero => simp [orRange]
  | succ b ih =>
    rw [← Nat.add_assoc, orRange, ih, orRange, Bool.or_assoc, Nat.add_assoc]

theorem orRange_select (y : Nat → Bool) (w : Nat) :
    ∀ N, w < N → orRange (fun k => decide (k ≤ w) && y k && !decide (k + 1 ≤ w)) 0 N = y w := by
  have hz : ∀ M, M ≤ w →
      orRange (fun k => decide (k ≤ w) && y k && !decide (k + 1 ≤ w)) 0 M = false := by
    intro M
    induction M with
    | zero => intro _; rfl
    | succ M ihM =>
      intro hM
      simp only [orRange, Nat.zero_add]
      rw [ihM (by omega)]
      have : M + 1 ≤ w := hM
      simp [this]
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro h
    simp only [orRange, Nat.zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · rw [ih h]
      have : ¬ N ≤ w := by omega
      simp [this]
    · rw [← h, hz w le_rfl]
      simp

/-! ## Top circuit: leaves and balanced OR tree -/

def sz : Nat → Nat
  | 0 => 1
  | h + 1 => sz h + sz h + 1

theorem sz_pos (h : Nat) : 1 ≤ sz h := by cases h <;> simp [sz]

theorem sz_eq (h : Nat) : sz h + 1 = 2 ^ (h + 1) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [sz, pow_succ] at ih ⊢; omega

def tree (m : Nat) : Nat → Nat → Nat → List GateOp
  | 0, _, s => [.copy (m + (s * 2 + 1))]
  | h + 1, base, s =>
    tree m h base s ++ tree m h (base + sz h) (s + 2 ^ h) ++
      [.orG (base + sz h - 1) (base + sz h + sz h - 1)]

theorem tree_length (m : Nat) : ∀ h base s, (tree m h base s).length = sz h := by
  intro h
  induction h with
  | zero => intro _ _; rfl
  | succ h ih =>
    intro base s
    simp only [tree, List.length_append, ih, List.length_cons, List.length_nil, sz]

theorem tree_valid (m : Nat) : ∀ h base s, (∀ k, s ≤ k → k < s + 2 ^ h → m + (k * 2 + 1) < base) →
    ValidGates base (tree m h base s) := by
  intro h
  induction h with
  | zero =>
    intro base s hl
    simp only [tree, ValidGates, ValidGateOp]
    exact ⟨hl s le_rfl (by simp), trivial⟩
  | succ h ih =>
    intro base s hl
    have hsz := sz_pos h
    simp only [tree]
    simp only [validGates_append, List.length_append, tree_length]
    refine ⟨⟨ih base s (fun k h1 h2 => hl k h1 (by rw [pow_succ]; omega)),
      ih (base + sz h) (s + 2 ^ h) (fun k h1 h2 => by
        have := hl k (by omega) (by rw [pow_succ]; omega); omega)⟩, ?_⟩
    simp only [ValidGates, ValidGateOp, and_true]
    constructor <;> omega

theorem getD_snoc {α : Type} (l : List α) (x d : α) (i : Nat) (hi : i = l.length) :
    (l ++ [x]).getD i d = x := by
  subst hi; simp [List.getD_eq_getElem?_getD]

theorem tree_val (m : Nat) : ∀ h base s (acc : List Bool), acc.length = base →
    (∀ k, s ≤ k → k < s + 2 ^ h → m + (k * 2 + 1) < base) →
    (evalG Fb acc (tree m h base s)).getD (base + sz h - 1) false =
      orRange (fun k => acc.getD (m + (k * 2 + 1)) false) s (2 ^ h) := by
  intro h
  induction h with
  | zero =>
    intro base s acc hlen hl
    simp only [tree, evalG]
    rw [getD_snoc _ _ _ _ (by simp only [sz]; omega)]
    simp [Fb, orRange]
  | succ h ih =>
    intro base s acc hlen hl
    have hsz := sz_pos h
    have hl' : ∀ k, s ≤ k → k < s + 2 ^ h → m + (k * 2 + 1) < base :=
      fun k h1 h2 => hl k h1 (by rw [pow_succ]; omega)
    have hl'' : ∀ k, s + 2 ^ h ≤ k → k < s + 2 ^ h + 2 ^ h → m + (k * 2 + 1) < base :=
      fun k h1 h2 => hl k (by omega) (by rw [pow_succ]; omega)
    have hl1 : (evalG Fb acc (tree m h base s)).length = base + sz h := by
      rw [evalG_length, tree_length, hlen]
    have hl2 : (evalG Fb (evalG Fb acc (tree m h base s)) (tree m h (base + sz h) (s + 2 ^ h))).length
        = base + sz h + sz h := by rw [evalG_length, tree_length, hl1]
    simp only [tree]
    rw [evalG_append, evalG_append]
    simp only [evalG]
    rw [getD_snoc _ _ _ _ (by rw [hl2]; simp only [sz]; omega)]
    simp only [Fb]
    rw [evalG_keep Fb (evalG Fb acc (tree m h base s)) (tree m h (base + sz h) (s + 2 ^ h))
          (base + sz h - 1) false (by rw [hl1]; omega)]
    rw [ih base s acc hlen hl',
      ih (base + sz h) (s + 2 ^ h) _ hl1 (fun k h1 h2 => by have := hl'' k h1 h2; omega)]
    rw [orRange_congr (fun k => (evalG Fb acc (tree m h base s)).getD (m + (k * 2 + 1)) false)
        (fun k => acc.getD (m + (k * 2 + 1)) false) (s + 2 ^ h) (2 ^ h) (fun k h1 h2 =>
          evalG_keep Fb acc _ _ false (by rw [hlen]; exact hl'' k h1 h2))]
    rw [pow_succ, Nat.mul_two, orRange_add]

theorem tree_dep (m : Nat) : ∀ h base s (acc : List Nat) (d0 : Nat), acc.length = base →
    (∀ k, s ≤ k → k < s + 2 ^ h → m + (k * 2 + 1) < base) →
    (∀ k, s ≤ k → k < s + 2 ^ h → acc.getD (m + (k * 2 + 1)) 0 ≤ d0) →
    (evalG Fd acc (tree m h base s)).getD (base + sz h - 1) 0 ≤ d0 + h + 1 := by
  intro h
  induction h with
  | zero =>
    intro base s acc d0 hlen hl hd
    simp only [tree, evalG]
    rw [getD_snoc _ _ _ _ (by simp only [sz]; omega)]
    simp only [Fd]
    have := hd s le_rfl (by simp)
    omega
  | succ h ih =>
    intro base s acc d0 hlen hl hd
    have hsz := sz_pos h
    have hl' : ∀ k, s ≤ k → k < s + 2 ^ h → m + (k * 2 + 1) < base :=
      fun k h1 h2 => hl k h1 (by rw [pow_succ]; omega)
    have hl'' : ∀ k, s + 2 ^ h ≤ k → k < s + 2 ^ h + 2 ^ h → m + (k * 2 + 1) < base :=
      fun k h1 h2 => hl k (by omega) (by rw [pow_succ]; omega)
    have hd' : ∀ k, s ≤ k → k < s + 2 ^ h → acc.getD (m + (k * 2 + 1)) 0 ≤ d0 :=
      fun k h1 h2 => hd k h1 (by rw [pow_succ]; omega)
    have hd'' : ∀ k, s + 2 ^ h ≤ k → k < s + 2 ^ h + 2 ^ h →
        (evalG Fd acc (tree m h base s)).getD (m + (k * 2 + 1)) 0 ≤ d0 := by
      intro k h1 h2
      rw [evalG_keep Fd acc _ _ 0 (by rw [hlen]; exact hl'' k h1 h2)]
      exact hd k (by omega) (by rw [pow_succ]; omega)
    have hl1 : (evalG Fd acc (tree m h base s)).length = base + sz h := by
      rw [evalG_length, tree_length, hlen]
    have hl2 : (evalG Fd (evalG Fd acc (tree m h base s)) (tree m h (base + sz h) (s + 2 ^ h))).length
        = base + sz h + sz h := by rw [evalG_length, tree_length, hl1]
    simp only [tree]
    rw [evalG_append, evalG_append]
    simp only [evalG]
    rw [getD_snoc _ _ _ _ (by rw [hl2]; simp only [sz]; omega)]
    simp only [Fd]
    rw [evalG_keep Fd (evalG Fd acc (tree m h base s)) (tree m h (base + sz h) (s + 2 ^ h))
          (base + sz h - 1) 0 (by rw [hl1]; omega)]
    have v1 := ih base s acc d0 hlen hl' hd'
    have v2 := ih (base + sz h) (s + 2 ^ h) _ d0 hl1
      (fun k h1 h2 => by have := hl'' k h1 h2; omega) hd''
    have := max_le v1 v2
    omega

end CPLX0450

namespace CPLX0450
open DriveCurated.Batch267.TC1326

def leafGates (K : Nat) : List GateOp :=
  blocks K (fun k => [.notG (k * 2 + 1), .andG (k * 2) (K * 2 + (k * 2 + 0))])

def topGates (h : Nat) : List GateOp :=
  leafGates (2 ^ h) ++ tree (2 ^ h * 2) h (2 ^ h * 2 + 2 ^ h * 2) 0

def topOut (h : Nat) : Nat := 2 ^ h * 2 + 2 ^ h * 2 + sz h - 1

theorem leafGates_length (K : Nat) : (leafGates K).length = K * 2 :=
  blocks_length _ _ _ (fun _ _ => rfl)

theorem leafGates_getD (K k b : Nat) (hk : k < K) (hb : b < 2) :
    (leafGates K).getD (k * 2 + b) (.const false) =
      [GateOp.notG (k * 2 + 1), .andG (k * 2) (K * 2 + (k * 2 + 0))].getD b (.const false) :=
  blocks_getD K 2 (fun k => [GateOp.notG (k * 2 + 1), .andG (k * 2) (K * 2 + (k * 2 + 0))])
    (fun _ _ => rfl) k b hk hb _

theorem leafGates_valid (K : Nat) : ValidGates (K * 2) (leafGates K) := by
  unfold leafGates
  apply blocks_valid K 2 _ _ (fun _ _ => rfl)
  intro k hk
  simp only [ValidGates, ValidGateOp, and_true]
  refine ⟨by omega, by omega, by omega⟩

theorem topGates_length (h : Nat) : (topGates h).length = 2 ^ h * 2 + sz h := by
  simp [topGates, leafGates_length, tree_length]

theorem topGates_valid (h : Nat) : ValidGates (2 ^ h * 2) (topGates h) := by
  unfold topGates
  rw [validGates_append, leafGates_length]
  exact ⟨leafGates_valid _, tree_valid _ h _ 0 (fun k _ hk => by omega)⟩

theorem top_val (h : Nat) (inp : List Bool) (hlen : inp.length = 2 ^ h * 2) :
    (evalG Fb inp (topGates h)).getD (topOut h) false =
      orRange (fun k => inp.getD (k * 2) false && !inp.getD (k * 2 + 1) false) 0 (2 ^ h) := by
  unfold topGates topOut
  rw [evalG_append]
  have hv : ValidGates inp.length (leafGates (2 ^ h)) := by rw [hlen]; exact leafGates_valid _
  have hl1 : (evalG Fb inp (leafGates (2 ^ h))).length = 2 ^ h * 2 + 2 ^ h * 2 := by
    rw [evalG_length, hlen, leafGates_length]
  rw [tree_val (2 ^ h * 2) h _ 0 _ hl1 (fun k _ hk => by omega)]
  apply orRange_congr
  intro k _ hk
  have hk' : k < 2 ^ h := by omega
  have s1 := evalG_self Fb false localFb inp _ hv (k * 2 + 1) (by rw [leafGates_length]; omega)
  have s0 := evalG_self Fb false localFb inp _ hv (k * 2 + 0) (by rw [leafGates_length]; omega)
  rw [hlen, leafGates_getD _ k 1 hk' (by omega)] at s1
  rw [hlen, leafGates_getD _ k 0 hk' (by omega)] at s0
  rw [s1]
  simp only [List.getD_cons_succ, List.getD_cons_zero, Fb] at s0 ⊢
  rw [s0, evalG_keep Fb inp (leafGates (2 ^ h)) (k * 2) false (by omega),
    evalG_keep Fb inp (leafGates (2 ^ h)) (k * 2 + 1) false (by omega)]

theorem repZeroNat_length (m : Nat) : (repZeroNat m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [repZeroNat, ih]

theorem repZeroNat_getD (m i : Nat) : (repZeroNat m).getD i 0 = 0 := by
  induction m generalizing i with
  | zero => simp [repZeroNat]
  | succ m ih =>
    cases i with
    | zero => simp [repZeroNat]
    | succ i => simp [repZeroNat]; simpa using ih i

theorem top_dep (h : Nat) :
    (evalG Fd (repZeroNat (2 ^ h * 2)) (topGates h)).getD (topOut h) 0 ≤ 2 + h + 1 := by
  unfold topGates topOut
  rw [evalG_append]
  have hlen := repZeroNat_length (2 ^ h * 2)
  have hv : ValidGates (repZeroNat (2 ^ h * 2)).length (leafGates (2 ^ h)) := by
    rw [hlen]; exact leafGates_valid _
  have hl1 : (evalG Fd (repZeroNat (2 ^ h * 2)) (leafGates (2 ^ h))).length =
      2 ^ h * 2 + 2 ^ h * 2 := by
    rw [evalG_length, hlen, leafGates_length]
  apply tree_dep (2 ^ h * 2) h _ 0 _ 2 hl1 (fun k _ hk => by omega)
  intro k _ hk
  have hk' : k < 2 ^ h := by omega
  have s1 := evalG_self Fd 0 localFd _ _ hv (k * 2 + 1) (by rw [leafGates_length]; omega)
  have s0 := evalG_self Fd 0 localFd _ _ hv (k * 2 + 0) (by rw [leafGates_length]; omega)
  rw [hlen, leafGates_getD _ k 1 hk' (by omega)] at s1
  rw [hlen, leafGates_getD _ k 0 hk' (by omega)] at s0
  rw [s1]
  simp only [List.getD_cons_succ, List.getD_cons_zero, Fd] at s0 ⊢
  rw [s0, evalG_keep Fd _ (leafGates (2 ^ h)) (k * 2) 0 (by rw [hlen]; omega),
    evalG_keep Fd _ (leafGates (2 ^ h)) (k * 2 + 1) 0 (by rw [hlen]; omega),
    repZeroNat_getD, repZeroNat_getD]
  simp

theorem bitLenFuel_spec : ∀ f v, v ≤ f →
    v < 2 ^ (bitLenFuel v f) ∧ 2 ^ (bitLenFuel v f) ≤ max 1 (2 * v) := by
  intro f
  induction f with
  | zero =>
    intro v hv
    have : v = 0 := by omega
    subst this; simp [bitLenFuel]
  | succ f ih =>
    intro v hv
    cases v with
    | zero => simp [bitLenFuel]
    | succ m =>
      simp only [bitLenFuel]
      have := ih ((m + 1) / 2) (by omega)
      rw [Nat.add_comm 1, pow_succ]
      have hm : max 1 (2 * ((m + 1) / 2)) ≤ m + 1 := by
        apply max_le <;> omega
      constructor
      · omega
      · have : 2 ^ bitLenFuel ((m + 1) / 2) f ≤ m + 1 := le_trans this.2 hm
        have h2 : 2 * (m + 1) ≤ max 1 (2 * (m + 1)) := le_max_right _ _
        omega

theorem bitLen_spec (n : Nat) :
    n + 2 < 2 ^ bitLen (n + 2) ∧ 2 ^ bitLen (n + 2) ≤ 2 * (n + 2) := by
  have := bitLenFuel_spec (n + 2 + 1) (n + 2) (by omega)
  refine ⟨this.1, ?_⟩
  have h := this.2
  unfold bitLen
  rw [max_eq_right (by omega)] at h
  exact h

theorem size_bound (n K s c d : Nat) (hK2 : K ≤ 2 * (n + 2)) (hsize : s ≤ c * (n + 2) ^ d) :
    (n + 1) * ((n + 1) * ((K + 1) * 2)) + K * (s * 2 + 1) + K * 2 ≤
      (12 + 4 * c) * (n + 2) ^ (d + 3) := by
  generalize hN : n + 2 = N at hK2 hsize ⊢
  have hN2 : 2 ≤ N := by omega
  have p3 : N ^ 3 ≤ N ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have p1 : N ^ (d + 1) ≤ N ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have p0 : N ^ 1 ≤ N ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : (n + 1) * ((n + 1) * ((K + 1) * 2)) ≤ 6 * N ^ 3 := by
    have e1 : n + 1 ≤ N := by omega
    have e2 : (K + 1) * 2 ≤ 6 * N := by omega
    calc (n + 1) * ((n + 1) * ((K + 1) * 2)) ≤ N * (N * (6 * N)) :=
          Nat.mul_le_mul e1 (Nat.mul_le_mul e1 e2)
      _ = 6 * N ^ 3 := by ring
  have hB : K * s ≤ 2 * (N * s) := by
    calc K * s ≤ (2 * N) * s := Nat.mul_le_mul_right _ hK2
      _ = 2 * (N * s) := by ring
  have hC' : N * s ≤ c * N ^ (d + 1) := by
    calc N * s ≤ N * (c * N ^ d) := Nat.mul_le_mul_left _ hsize
      _ = c * N ^ (d + 1) := by ring
  have hC'' : c * N ^ (d + 1) ≤ c * N ^ (d + 3) := Nat.mul_le_mul_left _ p1
  have e3 : K * (s * 2 + 1) = 2 * (K * s) + K := by ring
  have e4 : (12 + 4 * c) * N ^ (d + 3) = 12 * N ^ (d + 3) + 4 * (c * N ^ (d + 3)) := by ring
  rw [e3, e4]
  simp only [pow_one] at p0
  omega

section Main
open DriveCurated.Batch267.TC1326

theorem pPoly_sub (L : List Bool → Prop) (hL : InPPoly L) : InNC2CompMonotone L := by
  obtain ⟨c, d, hc, hd, hP⟩ := hL
  refine ⟨12 + 4 * c, d + 3, 8, 1, 4, by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro n
  obtain ⟨C, hsize, hC⟩ := hP n
  obtain ⟨hK1, hK2⟩ := bitLen_spec n
  generalize hh : bitLen (n + 2) = h at hK1 hK2
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; simp at hK1
    · exact h0
  have hnK : n < 2 ^ h := by omega
  let M : MultiMonotoneCircuit n :=
    { gates := monoGates n (2 ^ h) C.gates C.outWire
      outWires := outW n (2 ^ h) C.gates.length
      hValid := monoGates_valid n _ C.gates C.outWire C.hValid C.hOut
      hMono := monoGates_mono n _ C.gates C.outWire
      hOuts := by
        rw [allLt_iff, monoGates_length]
        intro w hw
        simp only [outW, blocks_mem, List.mem_cons, List.mem_nil_iff, or_false] at hw
        obtain ⟨k, hk, hw⟩ := hw
        rcases hw with rfl | rfl
        · unfold Apos bPos
          have : k * Ssz C.gates.length + Ssz C.gates.length ≤ 2 ^ h * Ssz C.gates.length := by
            have := Nat.mul_le_mul_right (Ssz C.gates.length) hk
            rw [Nat.succ_mul] at this; exact this
          unfold Ssz at this ⊢
          omega
        · unfold Bpos
          have := dpOff_lt n (2 ^ h) n n (k + 1) 1 le_rfl le_rfl (by omega) (by omega)
          omega }
  let T : SingleCircuit (2 ^ h * 2) :=
    { gates := topGates h
      outWire := topOut h
      hValid := topGates_valid h
      hOut := by
        rw [topGates_length]; unfold topOut; have := sz_pos h; omega }
  refine ⟨2 ^ h * 2, M, T, outW_length _ _ _, ?_, ?_, ?_, ?_⟩
  · -- size of the monotone layer
    show (monoGates n (2 ^ h) C.gates C.outWire).length + 2 ^ h * 2 ≤ _
    rw [monoGates_length]
    unfold Dsz Wd Ssz
    exact size_bound n (2 ^ h) C.gates.length c d hK2 hsize
  · -- size of the top circuit
    show (topGates h).length ≤ _
    rw [topGates_length, pow_one]
    have := sz_eq h
    rw [pow_succ] at this
    omega
  · -- depth of the top circuit
    show listGetDNat (runDepthsAux (repZeroNat (2 ^ h * 2)) (topGates h)) (topOut h) ≤ _
    rw [listGetDNat_eq, runDepthsAux_eq]
    have := top_dep h
    nlinarith
  · -- correctness
    intro xs hxl
    rw [hC xs hxl]
    show listGetDBool (evalGatesAux xs C.gates) C.outWire = true ↔
      listGetDBool (evalGatesAux (evalMulti M xs) (topGates h)) (topOut h) = true
    have hinp : evalMulti M xs =
        (outW n (2 ^ h) C.gates.length).map
          (fun w => (ev n (2 ^ h) C.gates C.outWire xs).getD w false) := by
      simp only [evalMulti, M, evalGatesAux_eq, listGetDBool_eq]
    have hinpl : (evalMulti M xs).length = 2 ^ h * 2 := by
      rw [hinp, List.length_map, outW_length]
    rw [listGetDBool_eq, listGetDBool_eq, evalGatesAux_eq, evalGatesAux_eq,
      top_val h _ hinpl]
    have hsel := orRange_select
      (fun k => (ev n (2 ^ h) C.gates C.outWire xs).getD (Pw n (2 ^ h) C.gates.length k C.outWire) false)
      (cnt xs n n) (2 ^ h) (by have := cnt_le xs n n; omega)
    have hcongr := orRange_congr
      (fun k => (evalMulti M xs).getD (k * 2) false && !(evalMulti M xs).getD (k * 2 + 1) false)
      (fun k => decide (k ≤ cnt xs n n) &&
        (ev n (2 ^ h) C.gates C.outWire xs).getD (Pw n (2 ^ h) C.gates.length k C.outWire) false &&
        !decide (k + 1 ≤ cnt xs n n)) 0 (2 ^ h) (by
          intro k _ hk
          have hk' : k < 2 ^ h := by omega
          have hm := fun i (hi : i < 2 ^ h * 2) => map_getD (outW n (2 ^ h) C.gates.length)
            (fun w => (ev n (2 ^ h) C.gates C.outWire xs).getD w false) i
            (by rw [outW_length]; exact hi)
          have g0 : (evalMulti M xs).getD (k * 2) false =
              (ev n (2 ^ h) C.gates C.outWire xs).getD (Apos n (2 ^ h) C.gates.length k) false := by
            rw [hinp, hm (k * 2) (by omega)]
            have := outW_getD n (2 ^ h) C.gates.length k 0 hk' (by omega)
            simp only [Nat.add_zero, List.getD_cons_zero] at this
            rw [this]
          have g1 : (evalMulti M xs).getD (k * 2 + 1) false =
              (ev n (2 ^ h) C.gates C.outWire xs).getD (Bpos n (2 ^ h) k) false := by
            rw [hinp, hm (k * 2 + 1) (by omega)]
            rw [outW_getD n (2 ^ h) C.gates.length k 1 hk' (by omega)]
            rfl
          rw [g0, g1, A_val n _ C.gates C.outWire xs hxl C.hValid C.hOut k hk',
            B_val n _ C.gates C.outWire xs hxl C.hValid C.hOut k hk'])
    rw [hcongr, hsel]
    rw [(dual_val n (2 ^ h) C.gates C.outWire xs hxl C.hValid C.hOut hnK C.outWire C.hOut).1]

end Main

end CPLX0450

open DriveCurated.Batch267.TC1326 in
theorem BR.solution : ¬ NC2CompMonotoneStrictSubPPoly := by
  rintro ⟨_, L, hP, hN⟩
  exact hN (CPLX0450.pPoly_sub L hP)
