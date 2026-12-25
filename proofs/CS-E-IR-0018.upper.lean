import Boundless.Problems.Curated.SuperpermutationSix

namespace BR.SuperpermSixUpper

/-! A superpermutation of length 872 on the symbols `0, …, 5`: one of the length-872
superpermutations of Houston type, with symbols shifted down by one. -/

def wN0 : List Nat := [0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 5, 1, 2, 3, 4, 0, 1, 5, 2, 3, 4, 0, 1, 2, 5, 3, 4, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 0, 4, 5, 1, 2, 3, 0, 4, 1, 5, 2, 3, 0, 4, 1, 2, 5, 3, 0, 4, 1, 2, 3, 5, 0, 4, 1, 2, 3, 0, 5, 4, 1, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 4, 2, 5, 3, 0, 1, 4, 2, 3, 5, 0, 1, 4, 2, 3, 0, 5, 1]

def wN1 : List Nat := [4, 2, 3, 0, 1, 5, 4, 2, 3, 0, 1, 2, 4, 5, 3, 0, 2, 1, 4, 5, 0, 3, 2, 1, 4, 5, 0, 2, 3, 1, 4, 5, 0, 2, 1, 3, 4, 5, 0, 2, 1, 4, 3, 5, 0, 2, 1, 4, 5, 3, 0, 2, 4, 1, 5, 0, 3, 2, 4, 1, 5, 0, 2, 3, 4, 1, 5, 0, 2, 4, 3, 1, 5, 0, 2, 4, 1, 3, 5, 0, 2, 4, 1, 5, 3, 0, 2, 4, 5, 1, 3, 0, 2, 4, 5, 3, 1, 0, 2, 4]

def wN2 : List Nat := [5, 3, 0, 1, 2, 4, 3, 5, 0, 1, 2, 4, 3, 0, 5, 1, 2, 4, 3, 0, 1, 5, 2, 4, 3, 0, 1, 2, 5, 4, 3, 0, 1, 2, 0, 3, 4, 5, 1, 0, 2, 3, 5, 4, 1, 0, 2, 5, 3, 4, 1, 0, 2, 5, 4, 3, 1, 0, 2, 5, 4, 1, 3, 0, 2, 5, 4, 1, 0, 3, 2, 5, 4, 1, 0, 2, 3, 5, 1, 4, 0, 2, 5, 3, 1, 4, 0, 2, 5, 1, 3, 4, 0, 2, 5, 1, 4, 3, 0, 2]

def wN3 : List Nat := [5, 1, 4, 0, 3, 2, 5, 1, 4, 0, 2, 3, 5, 1, 0, 4, 2, 3, 1, 5, 0, 4, 2, 3, 1, 0, 5, 4, 2, 3, 1, 0, 4, 5, 2, 3, 1, 0, 4, 2, 5, 3, 1, 0, 4, 2, 3, 5, 1, 0, 2, 4, 3, 5, 1, 0, 2, 3, 4, 5, 1, 0, 3, 2, 4, 5, 1, 0, 3, 4, 2, 5, 1, 0, 3, 4, 5, 2, 1, 0, 3, 5, 4, 2, 1, 0, 3, 5, 2, 4, 1, 0, 5, 3, 2, 4, 1, 0, 5, 2]

def wN4 : List Nat := [3, 4, 1, 0, 5, 2, 4, 3, 1, 0, 5, 2, 4, 1, 3, 0, 5, 2, 4, 1, 0, 3, 5, 2, 1, 4, 0, 5, 3, 2, 1, 4, 0, 5, 2, 3, 1, 4, 0, 5, 2, 1, 3, 4, 0, 5, 2, 1, 4, 3, 0, 5, 2, 1, 4, 0, 3, 5, 2, 1, 0, 4, 3, 2, 5, 1, 0, 4, 3, 2, 1, 5, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 4, 3, 5, 2, 1, 0, 3, 4, 5, 1]

def wN5 : List Nat := [2, 0, 3, 4, 1, 5, 2, 0, 3, 4, 1, 2, 5, 0, 3, 4, 1, 2, 0, 5, 3, 4, 1, 2, 0, 3, 5, 4, 1, 2, 0, 3, 1, 4, 5, 2, 0, 3, 1, 4, 2, 5, 0, 3, 1, 4, 2, 0, 5, 3, 1, 4, 2, 0, 3, 5, 1, 4, 2, 0, 3, 1, 5, 4, 2, 0, 3, 1, 2, 4, 5, 0, 3, 1, 2, 4, 0, 5, 3, 1, 2, 4, 0, 3, 5, 1, 2, 4, 0, 3, 1, 5, 2, 4, 0, 3, 1, 2, 5, 4]

def wN6 : List Nat := [0, 3, 1, 2, 0, 4, 5, 3, 1, 2, 0, 4, 3, 5, 1, 2, 0, 4, 3, 1, 5, 2, 0, 4, 3, 1, 2, 5, 0, 4, 3, 1, 2, 0, 5, 4, 3, 1, 2, 0, 1, 3, 4, 5, 2, 0, 1, 3, 4, 2, 5, 0, 1, 3, 4, 2, 0, 5, 1, 3, 4, 2, 0, 1, 5, 3, 4, 2, 1, 0, 5, 3, 4, 2, 1, 5, 0, 3, 4, 2, 1, 5, 3, 0, 4, 2, 1, 3, 5, 0, 4, 2, 1, 3, 0, 5, 4, 2, 1, 3]

def wN7 : List Nat := [0, 4, 5, 2, 1, 3, 0, 4, 2, 5, 1, 3, 0, 4, 2, 1, 5, 3, 4, 0, 2, 1, 5, 4, 3, 0, 2, 1, 5, 4, 0, 3, 2, 1, 5, 4, 0, 2, 3, 1, 5, 4, 0, 2, 1, 3, 5, 4, 0, 2, 1, 5, 3, 4, 2, 0, 1, 3, 5, 4, 2, 0, 1, 3, 2, 4, 5, 0, 1, 3, 2, 4, 0, 5, 1, 3, 2, 4, 0, 1, 5, 3, 2, 4, 0, 1, 3, 5, 2, 4, 0, 1, 3, 2, 5, 4, 0, 1, 3, 2]

def wN8 : List Nat := [0, 4, 5, 1, 3, 2, 0, 4, 1, 5, 3, 2, 0, 4, 1, 3, 5, 2, 0, 4, 1, 3, 2, 5, 0, 4, 1, 3, 2, 0, 5, 4, 1, 3, 2, 0, 1, 4, 5, 3, 2, 0, 1, 4, 3, 5, 2, 0, 1, 4, 3, 2, 5, 0, 1, 4, 3, 2, 0, 5, 1, 4, 3, 2, 0, 1, 5, 4, 3, 2, 0, 1]

def wN : List Nat := wN0 ++ wN1 ++ wN2 ++ wN3 ++ wN4 ++ wN5 ++ wN6 ++ wN7 ++ wN8

theorem wN_length : wN.length = 872 := by decide +kernel

theorem wN_lt : ∀ x ∈ wN, x < 6 := by decide +kernel

/-- Bijective base-7 code of a word over `0, …, 5` (digit `x + 1` for symbol `x`). -/
def code : List Nat → Nat
  | [] => 0
  | x :: l => (x + 1) + 7 * code l

/-- Bit mask of the codes of the length-≤6 prefixes of all suffixes of a word. -/
def mask : List Nat → Nat
  | [] => 0
  | x :: l => mask l ||| 2 ^ code ((x :: l).take 6)

theorem code_inj : ∀ l m : List Nat, (∀ x ∈ l, x < 6) → (∀ x ∈ m, x < 6) →
    code l = code m → l = m
  | [], [], _, _, _ => rfl
  | [], y :: m, _, _, h => by simp [code] at h; omega
  | x :: l, [], _, _, h => by simp [code] at h
  | x :: l, y :: m, hl, hm, h => by
    have hx := hl x (by simp)
    have hy := hm y (by simp)
    simp only [code] at h
    have h1 : x = y := by omega
    have h2 : code l = code m := by omega
    subst h1
    rw [code_inj l m (fun z hz => hl z (by simp [hz])) (fun z hz => hm z (by simp [hz])) h2]

theorem mem_mask : ∀ l : List Nat, ∀ k, (mask l).testBit k = true →
    ∃ s, s <:+ l ∧ code (s.take 6) = k
  | [], k, h => by simp [mask] at h
  | x :: l, k, h => by
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · obtain ⟨s, hs, hc⟩ := mem_mask l k h
      exact ⟨s, hs.trans (List.suffix_cons x l), hc⟩
    · exact ⟨x :: l, List.suffix_refl _, of_decide_eq_true h⟩

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem keyM : ∀ a ∈ List.range 6, ∀ b ∈ List.range 6, b ≠ a →
    ∀ c ∈ List.range 6, c ≠ a → c ≠ b →
    ∀ d ∈ List.range 6, d ≠ a → d ≠ b → d ≠ c →
    ∀ e ∈ List.range 6, e ≠ a → e ≠ b → e ≠ c → e ≠ d →
    ∀ f ∈ List.range 6, f ≠ a → f ≠ b → f ≠ c → f ≠ d → f ≠ e →
    (mask wN).testBit (code [a, b, c, d, e, f]) = true := by
  decide +kernel

theorem perm_infix (p : List Nat) (hp : ∀ x ∈ p, x < 6)
    (h : (mask wN).testBit (code p) = true) : p <:+: wN := by
  obtain ⟨s, hs, hc⟩ := mem_mask wN (code p) h
  have hs6 : ∀ x ∈ s.take 6, x < 6 := fun x hx =>
    wN_lt x (hs.subset (List.take_subset 6 s hx))
  have heq : s.take 6 = p := code_inj _ _ hs6 hp hc
  rw [← heq]
  exact (List.take_prefix 6 s).isInfix.trans hs.isInfix

/-- Reading a natural number as a symbol of `Fin 6`. -/
def toFin (k : Nat) : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩

theorem toFin_val (x : Fin 6) : toFin x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- The superpermutation as a word over `Fin 6`. -/
def w : List (Fin 6) := wN.map toFin

end BR.SuperpermSixUpper

open Boundless.Problems.Curated.SuperpermutationSix BR.SuperpermSixUpper in
theorem BR.solution : Upper := by
  refine ⟨w, by simp [w, wN_length], ?_⟩
  show ∀ p : List (Fin 6), p.Nodup → p.length = 6 → p <:+: wN.map toFin
  intro p hnd hl
  match p, hnd, hl with
  | [a, b, c, d, e, f], hnd, _ =>
    simp only [List.nodup_cons, List.mem_cons, not_or,
      List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true] at hnd
    obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩,
      hef⟩ := hnd
    have v : ∀ x y : Fin 6, x ≠ y → y.val ≠ x.val := fun x y h h' => h (Fin.ext h'.symm)
    have r : ∀ x : Fin 6, x.val ∈ List.range 6 := fun x => List.mem_range.2 x.isLt
    have hb := keyM a.val (r a) b.val (r b) (v _ _ hab) c.val (r c) (v _ _ hac) (v _ _ hbc)
      d.val (r d) (v _ _ had) (v _ _ hbd) (v _ _ hcd)
      e.val (r e) (v _ _ hae) (v _ _ hbe) (v _ _ hce) (v _ _ hde)
      f.val (r f) (v _ _ haf) (v _ _ hbf) (v _ _ hcf) (v _ _ hdf) (v _ _ hef)
    have h := perm_infix _ (by simp [a.isLt, b.isLt, c.isLt, d.isLt, e.isLt, f.isLt]) hb
    have hm := h.map toFin
    simpa only [List.map_cons, List.map_nil, toFin_val] using hm
