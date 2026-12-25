import Boundless.Problems.Curated.PancakeNumberTwenty

namespace PancakeLowerProof
open Boundless.Problems.Curated.PancakeNumberTwenty

def bad (a b : ℕ) : ℕ := if (a + 1 == b || b + 1 == a) then 0 else 1

theorem bad_comm (a b : ℕ) : bad a b = bad b a := by
  unfold bad; rw [Bool.or_comm]

theorem bad_le (a b : ℕ) : bad a b ≤ 1 := by unfold bad; split <;> omega

def cg : List ℕ → ℕ
  | a :: b :: l => bad a b + cg (b :: l)
  | _ => 0

theorem cg_mid (A : List ℕ) (a b : ℕ) (B : List ℕ) :
    cg (A ++ a :: b :: B) = cg (A ++ [a]) + bad a b + cg (b :: B) := by
  induction A with
  | nil => simp [cg]
  | cons x A ih =>
    cases A with
    | nil => simp [cg]; omega
    | cons y A =>
      simp only [List.cons_append] at ih ⊢
      simp only [cg]
      rw [ih]; omega

theorem cg_reverse (A : List ℕ) : cg A.reverse = cg A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    cases A with
    | nil => rfl
    | cons y A =>
      have h := cg_mid A.reverse y x []
      simp only [List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append] at ih ⊢
      rw [h, ih]
      simp only [cg]
      rw [bad_comm]; omega

theorem cg_app (A : List ℕ) (hA : A ≠ []) (b : ℕ) (B : List ℕ) :
    cg (A ++ b :: B) = cg A + bad (A.getLast hA) b + cg (b :: B) := by
  have hA' := List.dropLast_concat_getLast hA
  have h := cg_mid A.dropLast (A.getLast hA) b B
  have e : A.dropLast ++ A.getLast hA :: b :: B = A ++ b :: B := by
    conv_rhs => rw [← hA']
    simp
  rw [e, hA'] at h
  exact h

theorem cg_flip (t : List ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < t.length) :
    cg t ≤ cg ((t.take k).reverse ++ t.drop k) + 1 := by
  have hA : t.take k ≠ [] := by
    intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · subst h; simp at hk
  obtain ⟨b, B, hB⟩ : ∃ b B, t.drop k = b :: B := by
    cases h : t.drop k with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons b B => exact ⟨b, B, rfl⟩
  have hrev : (t.take k).reverse ≠ [] := by simpa using hA
  have e1 := cg_app (t.take k) hA b B
  have e2 := cg_app ((t.take k).reverse) hrev b B
  rw [cg_reverse] at e2
  have ht : t = t.take k ++ b :: B := by rw [← hB, List.take_append_drop]
  rw [hB, e2]
  conv_lhs => rw [ht, e1]
  have := bad_le ((t.take k).getLast hA) b
  omega

def srt : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

theorem srt_eq : sorted 20 = srt := by decide

def gapsL (s : List ℕ) : ℕ := cg (s ++ [21])

theorem gapsL_flip (s : List ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ s.length) :
    gapsL s ≤ gapsL (Boundless.Problems.Curated.PancakeNumberTwenty.flip k s) + 1 := by
  unfold gapsL Boundless.Problems.Curated.PancakeNumberTwenty.flip
  have h := cg_flip (s ++ [21]) k hk1 (by simp; omega)
  rw [List.take_append_of_le_length hk, List.drop_append_of_le_length hk] at h
  simpa [List.append_assoc] using h

theorem flip_length (s : List ℕ) (k : ℕ) (hk : k ≤ s.length) : (Boundless.Problems.Curated.PancakeNumberTwenty.flip k s).length = s.length := by
  unfold Boundless.Problems.Curated.PancakeNumberTwenty.flip; simp; omega


theorem gap_bound : ∀ m s, s.length = 20 → SortableIn 20 m s → gapsL s ≤ m := by
  intro m
  induction m with
  | zero =>
    intro s _ h
    simp only [SortableIn] at h
    subst h
    decide
  | succ m ih =>
    intro s hl h
    simp only [SortableIn] at h
    rcases h with h | ⟨k, hk1, hk2, hs⟩
    · subst h
      have h0 : gapsL (sorted 20) = 0 := by decide
      omega
    · have hl' : (Boundless.Problems.Curated.PancakeNumberTwenty.flip k s).length = 20 := by
        rw [flip_length s k (by omega), hl]
      have h2 := ih _ hl' hs
      have hg := gapsL_flip s k hk1 (by omega)
      omega

theorem cg_split (X : List ℕ) (hX : X ≠ []) (R : List ℕ) :
    cg (X ++ R ++ [21]) = cg X + bad (X.getLast hX) (R.headD 21) + cg (R ++ [21]) := by
  cases R with
  | nil => simpa using cg_app X hX 21 []
  | cons b B => simpa using cg_app X hX b (B ++ [21])

def scan (f : List ℕ → ℕ → Bool) (m top g : ℕ) : List ℕ → List ℕ → Bool
  | _, [] => false
  | rev, a :: r =>
    (Nat.ble (g - bad a (r.headD 21) + bad top (r.headD 21)) m &&
      f ((a :: rev) ++ r) (g - bad a (r.headD 21) + bad top (r.headD 21))) ||
    scan f m top g (a :: rev) r

def search : ℕ → List ℕ → ℕ → Bool
  | 0, s, _ => s == srt
  | m+1, s, g => s == srt || scan (search m) m (s.headD 0) g [] s

theorem scan_complete (f : List ℕ → ℕ → Bool) (m : ℕ) (s : List ℕ) :
    ∀ rest rev, rev.reverse ++ rest = s →
      ∀ k, rev.length + 1 ≤ k → k ≤ rev.length + rest.length →
        gapsL (Boundless.Problems.Curated.PancakeNumberTwenty.flip k s) ≤ m →
        f (Boundless.Problems.Curated.PancakeNumberTwenty.flip k s)
          (gapsL (Boundless.Problems.Curated.PancakeNumberTwenty.flip k s)) = true →
        scan f m (s.headD 0) (gapsL s) rev rest = true := by
  intro rest
  induction rest with
  | nil => intro rev _ k h1 h2; simp at h2; omega
  | cons a r ih =>
    intro rev hs k h1 h2 hg hf
    by_cases hk : k = rev.length + 1
    · subst hk
      have hflip : Boundless.Problems.Curated.PancakeNumberTwenty.flip (rev.length + 1) s
          = (a :: rev) ++ r := by
        subst hs
        unfold Boundless.Problems.Curated.PancakeNumberTwenty.flip
        simp [List.take_append, List.drop_append, List.take_of_length_le]
      have hX : rev.reverse ++ [a] ≠ [] := by simp
      have hY : a :: rev ≠ [] := by simp
      have e1 := cg_split (rev.reverse ++ [a]) hX r
      have e2 := cg_split (a :: rev) hY r
      have hc : cg (a :: rev) = cg (rev.reverse ++ [a]) := by
        rw [← cg_reverse]; simp
      have hl1 : (rev.reverse ++ [a]).getLast hX = a := by simp
      have hl2 : (a :: rev).getLast hY = s.headD 0 := by
        subst hs
        rcases List.eq_nil_or_concat rev with h | ⟨L, x, rfl⟩
        · subst h; simp
        · rw [List.getLast_cons (by simp)]; simp
      have hgs : gapsL s = cg (rev.reverse ++ [a]) + bad a (r.headD 21) + cg (r ++ [21]) := by
        unfold gapsL; rw [← hs]; rw [hl1] at e1; simpa [List.append_assoc] using e1
      have hgf : gapsL ((a :: rev) ++ r) = cg (rev.reverse ++ [a]) + bad (s.headD 0) (r.headD 21)
          + cg (r ++ [21]) := by
        unfold gapsL; rw [hl2, hc] at e2; simpa [List.append_assoc] using e2
      rw [hflip] at hg hf
      have hval : gapsL s - bad a (r.headD 21) + bad (s.headD 0) (r.headD 21)
          = gapsL ((a :: rev) ++ r) := by omega
      simp only [scan, hval, hf, Bool.and_true, Bool.or_eq_true, Nat.ble_eq]
      left; exact hg
    · have := ih (a :: rev) (by rw [← hs]; simp) k (by simp; omega) (by simp at h2 ⊢; omega) hg hf
      simp only [scan, this, Bool.or_true]

theorem sound2 : ∀ m s, s.length = 20 → SortableIn 20 m s → search m s (gapsL s) = true := by
  intro m
  induction m with
  | zero =>
    intro s _ h
    simp only [SortableIn] at h
    subst h
    decide
  | succ m ih =>
    intro s hl h
    simp only [SortableIn] at h
    rcases h with h | ⟨k, hk1, hk2, hs⟩
    · subst h
      rw [srt_eq]; simp [search]
    · have hl' : (Boundless.Problems.Curated.PancakeNumberTwenty.flip k s).length = 20 := by
        rw [flip_length s k (by omega), hl]
      have hsc := scan_complete (search m) m s s [] (by simp) k (by simp; omega) (by simp; omega)
        (gap_bound m _ hl' hs) (ih _ hl' hs)
      simp only [search, hsc, Bool.or_true]

theorem leaf (m : ℕ) (s : List ℕ) (hl : s.length = 20) (h : search m s (gapsL s) = false) :
    ¬ SortableIn 20 m s := by
  intro hs
  have := sound2 m s hl hs
  rw [h] at this
  exact Bool.false_ne_true this

theorem not_sortable_succ (m : ℕ) (s : List ℕ) (h0 : s ≠ srt)
    (h : ∀ k, 1 ≤ k → k ≤ 20 →
      ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip k s)) :
    ¬ SortableIn 20 (m + 1) s := by
  intro hs
  simp only [SortableIn] at hs
  rcases hs with hs | ⟨k, hk1, hk2, hk⟩
  · rw [srt_eq] at hs; exact h0 hs
  · exact h k hk1 hk2 hk

def s0 : List ℕ := [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19]

theorem s0_stack : IsStack 20 s0 := by
  unfold IsStack; decide +kernel

theorem not_sortable_succ20 (m : ℕ) (s : List ℕ) (h0 : s ≠ srt)
    (h1 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 1 s)) (h2 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 2 s)) (h3 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 3 s)) (h4 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 4 s)) (h5 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 5 s)) (h6 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 6 s)) (h7 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 7 s)) (h8 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 8 s)) (h9 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 9 s)) (h10 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 10 s)) (h11 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 11 s)) (h12 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 12 s)) (h13 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 13 s)) (h14 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 14 s)) (h15 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 15 s)) (h16 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 16 s)) (h17 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 17 s)) (h18 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 18 s)) (h19 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 19 s)) (h20 : ¬ SortableIn 20 m (Boundless.Problems.Curated.PancakeNumberTwenty.flip 20 s)) :
    ¬ SortableIn 20 (m + 1) s := by
  apply not_sortable_succ m s h0
  intro k hk1 hk2
  match k, hk1, hk2 with
  | 1, _, _ => exact h1
  | 2, _, _ => exact h2
  | 3, _, _ => exact h3
  | 4, _, _ => exact h4
  | 5, _, _ => exact h5
  | 6, _, _ => exact h6
  | 7, _, _ => exact h7
  | 8, _, _ => exact h8
  | 9, _, _ => exact h9
  | 10, _, _ => exact h10
  | 11, _, _ => exact h11
  | 12, _, _ => exact h12
  | 13, _, _ => exact h13
  | 14, _, _ => exact h14
  | 15, _, _ => exact h15
  | 16, _, _ => exact h16
  | 17, _, _ => exact h17
  | 18, _, _ => exact h18
  | 19, _, _ => exact h19
  | 20, _, _ => exact h20
  | 0, h, _ => exact absurd h (by decide)
  | n + 21, _, h => exact absurd h (by omega)

theorem c1 : ¬ SortableIn 20 20 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c2 : ¬ SortableIn 20 20 [15,9,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c3 : ¬ SortableIn 20 20 [13,15,9,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c4 : ¬ SortableIn 20 20 [5,13,15,9,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c5 : ¬ SortableIn 20 20 [11,5,13,15,9,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c6 : ¬ SortableIn 20 20 [3,11,5,13,15,9,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c7 : ¬ SortableIn 20 20 [14,3,11,5,13,15,9,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c8 : ¬ SortableIn 20 20 [12,14,3,11,5,13,15,9,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c9 : ¬ SortableIn 20 20 [2,12,14,3,11,5,13,15,9,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c11 : ¬ SortableIn 20 19 [16,2,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c12 : ¬ SortableIn 20 19 [2,16,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c13 : ¬ SortableIn 20 19 [12,2,16,14,3,11,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c14 : ¬ SortableIn 20 19 [14,12,2,16,3,11,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c15 : ¬ SortableIn 20 19 [3,14,12,2,16,11,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c16 : ¬ SortableIn 20 19 [11,3,14,12,2,16,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c17 : ¬ SortableIn 20 19 [5,11,3,14,12,2,16,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c19 : ¬ SortableIn 20 18 [13,5,11,3,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c20 : ¬ SortableIn 20 18 [5,13,11,3,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c21 : ¬ SortableIn 20 18 [11,5,13,3,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c23 : ¬ SortableIn 20 17 [3,11,5,13,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c24 : ¬ SortableIn 20 17 [11,3,5,13,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c25 : ¬ SortableIn 20 17 [5,11,3,13,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c26 : ¬ SortableIn 20 17 [13,5,11,3,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c27 : ¬ SortableIn 20 17 [14,13,5,11,3,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c29 : ¬ SortableIn 20 16 [12,14,13,5,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c30 : ¬ SortableIn 20 16 [14,12,13,5,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c31 : ¬ SortableIn 20 16 [13,14,12,5,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c33 : ¬ SortableIn 20 15 [5,13,14,12,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c34 : ¬ SortableIn 20 15 [13,5,14,12,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c35 : ¬ SortableIn 20 15 [14,13,5,12,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c36 : ¬ SortableIn 20 15 [12,14,13,5,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c37 : ¬ SortableIn 20 15 [11,12,14,13,5,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c38 : ¬ SortableIn 20 15 [3,11,12,14,13,5,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c39 : ¬ SortableIn 20 15 [2,3,11,12,14,13,5,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c40 : ¬ SortableIn 20 15 [16,2,3,11,12,14,13,5,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c41 : ¬ SortableIn 20 15 [15,16,2,3,11,12,14,13,5,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c42 : ¬ SortableIn 20 15 [9,15,16,2,3,11,12,14,13,5,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c43 : ¬ SortableIn 20 15 [8,9,15,16,2,3,11,12,14,13,5,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c44 : ¬ SortableIn 20 15 [20,8,9,15,16,2,3,11,12,14,13,5,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c45 : ¬ SortableIn 20 15 [18,20,8,9,15,16,2,3,11,12,14,13,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c46 : ¬ SortableIn 20 15 [6,18,20,8,9,15,16,2,3,11,12,14,13,5,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c47 : ¬ SortableIn 20 15 [1,6,18,20,8,9,15,16,2,3,11,12,14,13,5,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c48 : ¬ SortableIn 20 15 [10,1,6,18,20,8,9,15,16,2,3,11,12,14,13,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c49 : ¬ SortableIn 20 15 [4,10,1,6,18,20,8,9,15,16,2,3,11,12,14,13,5,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c50 : ¬ SortableIn 20 15 [17,4,10,1,6,18,20,8,9,15,16,2,3,11,12,14,13,5,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c51 : ¬ SortableIn 20 15 [7,17,4,10,1,6,18,20,8,9,15,16,2,3,11,12,14,13,5,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c52 : ¬ SortableIn 20 15 [19,7,17,4,10,1,6,18,20,8,9,15,16,2,3,11,12,14,13,5] :=
  leaf _ _ rfl (by decide +kernel)

theorem c32 : ¬ SortableIn 20 16 [5,13,14,12,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52

theorem c53 : ¬ SortableIn 20 16 [11,5,13,14,12,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c54 : ¬ SortableIn 20 16 [3,11,5,13,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c55 : ¬ SortableIn 20 16 [2,3,11,5,13,14,12,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c56 : ¬ SortableIn 20 16 [16,2,3,11,5,13,14,12,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c57 : ¬ SortableIn 20 16 [15,16,2,3,11,5,13,14,12,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c58 : ¬ SortableIn 20 16 [9,15,16,2,3,11,5,13,14,12,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c59 : ¬ SortableIn 20 16 [8,9,15,16,2,3,11,5,13,14,12,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c60 : ¬ SortableIn 20 16 [20,8,9,15,16,2,3,11,5,13,14,12,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c61 : ¬ SortableIn 20 16 [18,20,8,9,15,16,2,3,11,5,13,14,12,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c62 : ¬ SortableIn 20 16 [6,18,20,8,9,15,16,2,3,11,5,13,14,12,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c63 : ¬ SortableIn 20 16 [1,6,18,20,8,9,15,16,2,3,11,5,13,14,12,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c64 : ¬ SortableIn 20 16 [10,1,6,18,20,8,9,15,16,2,3,11,5,13,14,12,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c65 : ¬ SortableIn 20 16 [4,10,1,6,18,20,8,9,15,16,2,3,11,5,13,14,12,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c66 : ¬ SortableIn 20 16 [17,4,10,1,6,18,20,8,9,15,16,2,3,11,5,13,14,12,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c67 : ¬ SortableIn 20 16 [7,17,4,10,1,6,18,20,8,9,15,16,2,3,11,5,13,14,12,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c68 : ¬ SortableIn 20 16 [19,7,17,4,10,1,6,18,20,8,9,15,16,2,3,11,5,13,14,12] :=
  leaf _ _ rfl (by decide +kernel)

theorem c28 : ¬ SortableIn 20 17 [12,14,13,5,11,3,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c29 c30 c31 c32 c53 c54 c55 c56 c57 c58 c59 c60 c61 c62 c63 c64 c65 c66 c67 c68

theorem c69 : ¬ SortableIn 20 17 [2,12,14,13,5,11,3,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c70 : ¬ SortableIn 20 17 [16,2,12,14,13,5,11,3,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c71 : ¬ SortableIn 20 17 [15,16,2,12,14,13,5,11,3,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c72 : ¬ SortableIn 20 17 [9,15,16,2,12,14,13,5,11,3,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c73 : ¬ SortableIn 20 17 [8,9,15,16,2,12,14,13,5,11,3,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c74 : ¬ SortableIn 20 17 [20,8,9,15,16,2,12,14,13,5,11,3,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c75 : ¬ SortableIn 20 17 [18,20,8,9,15,16,2,12,14,13,5,11,3,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c76 : ¬ SortableIn 20 17 [6,18,20,8,9,15,16,2,12,14,13,5,11,3,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c77 : ¬ SortableIn 20 17 [1,6,18,20,8,9,15,16,2,12,14,13,5,11,3,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c79 : ¬ SortableIn 20 16 [10,1,6,18,20,8,9,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c80 : ¬ SortableIn 20 16 [1,10,6,18,20,8,9,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c81 : ¬ SortableIn 20 16 [6,1,10,18,20,8,9,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c82 : ¬ SortableIn 20 16 [18,6,1,10,20,8,9,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c83 : ¬ SortableIn 20 16 [20,18,6,1,10,8,9,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c84 : ¬ SortableIn 20 16 [8,20,18,6,1,10,9,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c85 : ¬ SortableIn 20 16 [9,8,20,18,6,1,10,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c86 : ¬ SortableIn 20 16 [15,9,8,20,18,6,1,10,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c87 : ¬ SortableIn 20 16 [16,15,9,8,20,18,6,1,10,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c88 : ¬ SortableIn 20 16 [2,16,15,9,8,20,18,6,1,10,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c89 : ¬ SortableIn 20 16 [12,2,16,15,9,8,20,18,6,1,10,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c90 : ¬ SortableIn 20 16 [14,12,2,16,15,9,8,20,18,6,1,10,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c91 : ¬ SortableIn 20 16 [13,14,12,2,16,15,9,8,20,18,6,1,10,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c93 : ¬ SortableIn 20 15 [5,13,14,12,2,16,15,9,8,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c94 : ¬ SortableIn 20 15 [13,5,14,12,2,16,15,9,8,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c95 : ¬ SortableIn 20 15 [14,13,5,12,2,16,15,9,8,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c96 : ¬ SortableIn 20 15 [12,14,13,5,2,16,15,9,8,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c97 : ¬ SortableIn 20 15 [2,12,14,13,5,16,15,9,8,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c98 : ¬ SortableIn 20 15 [16,2,12,14,13,5,15,9,8,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c99 : ¬ SortableIn 20 15 [15,16,2,12,14,13,5,9,8,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c100 : ¬ SortableIn 20 15 [9,15,16,2,12,14,13,5,8,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c101 : ¬ SortableIn 20 15 [8,9,15,16,2,12,14,13,5,20,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c102 : ¬ SortableIn 20 15 [20,8,9,15,16,2,12,14,13,5,18,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c103 : ¬ SortableIn 20 15 [18,20,8,9,15,16,2,12,14,13,5,6,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c104 : ¬ SortableIn 20 15 [6,18,20,8,9,15,16,2,12,14,13,5,1,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c105 : ¬ SortableIn 20 15 [1,6,18,20,8,9,15,16,2,12,14,13,5,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c106 : ¬ SortableIn 20 15 [10,1,6,18,20,8,9,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c107 : ¬ SortableIn 20 15 [11,10,1,6,18,20,8,9,15,16,2,12,14,13,5,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c108 : ¬ SortableIn 20 15 [3,11,10,1,6,18,20,8,9,15,16,2,12,14,13,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c109 : ¬ SortableIn 20 15 [4,3,11,10,1,6,18,20,8,9,15,16,2,12,14,13,5,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c110 : ¬ SortableIn 20 15 [17,4,3,11,10,1,6,18,20,8,9,15,16,2,12,14,13,5,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c111 : ¬ SortableIn 20 15 [7,17,4,3,11,10,1,6,18,20,8,9,15,16,2,12,14,13,5,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c112 : ¬ SortableIn 20 15 [19,7,17,4,3,11,10,1,6,18,20,8,9,15,16,2,12,14,13,5] :=
  leaf _ _ rfl (by decide +kernel)

theorem c92 : ¬ SortableIn 20 16 [5,13,14,12,2,16,15,9,8,20,18,6,1,10,11,3,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c93 c94 c95 c96 c97 c98 c99 c100 c101 c102 c103 c104 c105 c106 c107 c108 c109 c110 c111 c112

theorem c113 : ¬ SortableIn 20 16 [11,5,13,14,12,2,16,15,9,8,20,18,6,1,10,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c114 : ¬ SortableIn 20 16 [3,11,5,13,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c115 : ¬ SortableIn 20 16 [4,3,11,5,13,14,12,2,16,15,9,8,20,18,6,1,10,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c116 : ¬ SortableIn 20 16 [17,4,3,11,5,13,14,12,2,16,15,9,8,20,18,6,1,10,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c117 : ¬ SortableIn 20 16 [7,17,4,3,11,5,13,14,12,2,16,15,9,8,20,18,6,1,10,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c118 : ¬ SortableIn 20 16 [19,7,17,4,3,11,5,13,14,12,2,16,15,9,8,20,18,6,1,10] :=
  leaf _ _ rfl (by decide +kernel)

theorem c78 : ¬ SortableIn 20 17 [10,1,6,18,20,8,9,15,16,2,12,14,13,5,11,3,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c79 c80 c81 c82 c83 c84 c85 c86 c87 c88 c89 c90 c91 c92 c113 c114 c115 c116 c117 c118

theorem c119 : ¬ SortableIn 20 17 [4,10,1,6,18,20,8,9,15,16,2,12,14,13,5,11,3,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c120 : ¬ SortableIn 20 17 [17,4,10,1,6,18,20,8,9,15,16,2,12,14,13,5,11,3,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c121 : ¬ SortableIn 20 17 [7,17,4,10,1,6,18,20,8,9,15,16,2,12,14,13,5,11,3,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c122 : ¬ SortableIn 20 17 [19,7,17,4,10,1,6,18,20,8,9,15,16,2,12,14,13,5,11,3] :=
  leaf _ _ rfl (by decide +kernel)

theorem c22 : ¬ SortableIn 20 18 [3,11,5,13,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c23 c24 c25 c26 c27 c28 c69 c70 c71 c72 c73 c74 c75 c76 c77 c78 c119 c120 c121 c122

theorem c124 : ¬ SortableIn 20 17 [14,3,11,5,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c125 : ¬ SortableIn 20 17 [3,14,11,5,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c126 : ¬ SortableIn 20 17 [11,3,14,5,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c128 : ¬ SortableIn 20 16 [5,11,3,14,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c129 : ¬ SortableIn 20 16 [11,5,3,14,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c130 : ¬ SortableIn 20 16 [3,11,5,14,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c131 : ¬ SortableIn 20 16 [14,3,11,5,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c132 : ¬ SortableIn 20 16 [13,14,3,11,5,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c133 : ¬ SortableIn 20 16 [12,13,14,3,11,5,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c134 : ¬ SortableIn 20 16 [2,12,13,14,3,11,5,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c135 : ¬ SortableIn 20 16 [16,2,12,13,14,3,11,5,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c136 : ¬ SortableIn 20 16 [15,16,2,12,13,14,3,11,5,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c137 : ¬ SortableIn 20 16 [9,15,16,2,12,13,14,3,11,5,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c138 : ¬ SortableIn 20 16 [8,9,15,16,2,12,13,14,3,11,5,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c139 : ¬ SortableIn 20 16 [20,8,9,15,16,2,12,13,14,3,11,5,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c141 : ¬ SortableIn 20 15 [18,20,8,9,15,16,2,12,13,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c142 : ¬ SortableIn 20 15 [20,18,8,9,15,16,2,12,13,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c143 : ¬ SortableIn 20 15 [8,20,18,9,15,16,2,12,13,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c144 : ¬ SortableIn 20 15 [9,8,20,18,15,16,2,12,13,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c145 : ¬ SortableIn 20 15 [15,9,8,20,18,16,2,12,13,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c146 : ¬ SortableIn 20 15 [16,15,9,8,20,18,2,12,13,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c147 : ¬ SortableIn 20 15 [2,16,15,9,8,20,18,12,13,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c148 : ¬ SortableIn 20 15 [12,2,16,15,9,8,20,18,13,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c149 : ¬ SortableIn 20 15 [13,12,2,16,15,9,8,20,18,14,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c150 : ¬ SortableIn 20 15 [14,13,12,2,16,15,9,8,20,18,3,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c151 : ¬ SortableIn 20 15 [3,14,13,12,2,16,15,9,8,20,18,11,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c152 : ¬ SortableIn 20 15 [11,3,14,13,12,2,16,15,9,8,20,18,5,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c153 : ¬ SortableIn 20 15 [5,11,3,14,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c154 : ¬ SortableIn 20 15 [6,5,11,3,14,13,12,2,16,15,9,8,20,18,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c155 : ¬ SortableIn 20 15 [1,6,5,11,3,14,13,12,2,16,15,9,8,20,18,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c156 : ¬ SortableIn 20 15 [10,1,6,5,11,3,14,13,12,2,16,15,9,8,20,18,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c157 : ¬ SortableIn 20 15 [4,10,1,6,5,11,3,14,13,12,2,16,15,9,8,20,18,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c158 : ¬ SortableIn 20 15 [17,4,10,1,6,5,11,3,14,13,12,2,16,15,9,8,20,18,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c159 : ¬ SortableIn 20 15 [7,17,4,10,1,6,5,11,3,14,13,12,2,16,15,9,8,20,18,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c160 : ¬ SortableIn 20 15 [19,7,17,4,10,1,6,5,11,3,14,13,12,2,16,15,9,8,20,18] :=
  leaf _ _ rfl (by decide +kernel)

theorem c140 : ¬ SortableIn 20 16 [18,20,8,9,15,16,2,12,13,14,3,11,5,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c141 c142 c143 c144 c145 c146 c147 c148 c149 c150 c151 c152 c153 c154 c155 c156 c157 c158 c159 c160

theorem c161 : ¬ SortableIn 20 16 [6,18,20,8,9,15,16,2,12,13,14,3,11,5,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c162 : ¬ SortableIn 20 16 [1,6,18,20,8,9,15,16,2,12,13,14,3,11,5,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c164 : ¬ SortableIn 20 15 [10,1,6,18,20,8,9,15,16,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c165 : ¬ SortableIn 20 15 [1,10,6,18,20,8,9,15,16,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c166 : ¬ SortableIn 20 15 [6,1,10,18,20,8,9,15,16,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c167 : ¬ SortableIn 20 15 [18,6,1,10,20,8,9,15,16,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c168 : ¬ SortableIn 20 15 [20,18,6,1,10,8,9,15,16,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c169 : ¬ SortableIn 20 15 [8,20,18,6,1,10,9,15,16,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c170 : ¬ SortableIn 20 15 [9,8,20,18,6,1,10,15,16,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c171 : ¬ SortableIn 20 15 [15,9,8,20,18,6,1,10,16,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c172 : ¬ SortableIn 20 15 [16,15,9,8,20,18,6,1,10,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c173 : ¬ SortableIn 20 15 [2,16,15,9,8,20,18,6,1,10,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c174 : ¬ SortableIn 20 15 [12,2,16,15,9,8,20,18,6,1,10,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c175 : ¬ SortableIn 20 15 [13,12,2,16,15,9,8,20,18,6,1,10,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c176 : ¬ SortableIn 20 15 [14,13,12,2,16,15,9,8,20,18,6,1,10,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c177 : ¬ SortableIn 20 15 [3,14,13,12,2,16,15,9,8,20,18,6,1,10,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c178 : ¬ SortableIn 20 15 [11,3,14,13,12,2,16,15,9,8,20,18,6,1,10,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c179 : ¬ SortableIn 20 15 [5,11,3,14,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c180 : ¬ SortableIn 20 15 [4,5,11,3,14,13,12,2,16,15,9,8,20,18,6,1,10,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c181 : ¬ SortableIn 20 15 [17,4,5,11,3,14,13,12,2,16,15,9,8,20,18,6,1,10,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c182 : ¬ SortableIn 20 15 [7,17,4,5,11,3,14,13,12,2,16,15,9,8,20,18,6,1,10,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c183 : ¬ SortableIn 20 15 [19,7,17,4,5,11,3,14,13,12,2,16,15,9,8,20,18,6,1,10] :=
  leaf _ _ rfl (by decide +kernel)

theorem c163 : ¬ SortableIn 20 16 [10,1,6,18,20,8,9,15,16,2,12,13,14,3,11,5,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c164 c165 c166 c167 c168 c169 c170 c171 c172 c173 c174 c175 c176 c177 c178 c179 c180 c181 c182 c183

theorem c184 : ¬ SortableIn 20 16 [4,10,1,6,18,20,8,9,15,16,2,12,13,14,3,11,5,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c185 : ¬ SortableIn 20 16 [17,4,10,1,6,18,20,8,9,15,16,2,12,13,14,3,11,5,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c186 : ¬ SortableIn 20 16 [7,17,4,10,1,6,18,20,8,9,15,16,2,12,13,14,3,11,5,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c187 : ¬ SortableIn 20 16 [19,7,17,4,10,1,6,18,20,8,9,15,16,2,12,13,14,3,11,5] :=
  leaf _ _ rfl (by decide +kernel)

theorem c127 : ¬ SortableIn 20 17 [5,11,3,14,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c128 c129 c130 c131 c132 c133 c134 c135 c136 c137 c138 c139 c140 c161 c162 c163 c184 c185 c186 c187

theorem c188 : ¬ SortableIn 20 17 [13,5,11,3,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c189 : ¬ SortableIn 20 17 [12,13,5,11,3,14,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c190 : ¬ SortableIn 20 17 [2,12,13,5,11,3,14,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c191 : ¬ SortableIn 20 17 [16,2,12,13,5,11,3,14,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c192 : ¬ SortableIn 20 17 [15,16,2,12,13,5,11,3,14,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c193 : ¬ SortableIn 20 17 [9,15,16,2,12,13,5,11,3,14,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c194 : ¬ SortableIn 20 17 [8,9,15,16,2,12,13,5,11,3,14,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c195 : ¬ SortableIn 20 17 [20,8,9,15,16,2,12,13,5,11,3,14,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c196 : ¬ SortableIn 20 17 [18,20,8,9,15,16,2,12,13,5,11,3,14,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c197 : ¬ SortableIn 20 17 [6,18,20,8,9,15,16,2,12,13,5,11,3,14,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c198 : ¬ SortableIn 20 17 [1,6,18,20,8,9,15,16,2,12,13,5,11,3,14,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c199 : ¬ SortableIn 20 17 [10,1,6,18,20,8,9,15,16,2,12,13,5,11,3,14,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c200 : ¬ SortableIn 20 17 [4,10,1,6,18,20,8,9,15,16,2,12,13,5,11,3,14,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c201 : ¬ SortableIn 20 17 [17,4,10,1,6,18,20,8,9,15,16,2,12,13,5,11,3,14,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c202 : ¬ SortableIn 20 17 [7,17,4,10,1,6,18,20,8,9,15,16,2,12,13,5,11,3,14,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c203 : ¬ SortableIn 20 17 [19,7,17,4,10,1,6,18,20,8,9,15,16,2,12,13,5,11,3,14] :=
  leaf _ _ rfl (by decide +kernel)

theorem c123 : ¬ SortableIn 20 18 [14,3,11,5,13,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c124 c125 c126 c127 c188 c189 c190 c191 c192 c193 c194 c195 c196 c197 c198 c199 c200 c201 c202 c203

theorem c204 : ¬ SortableIn 20 18 [12,14,3,11,5,13,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c205 : ¬ SortableIn 20 18 [2,12,14,3,11,5,13,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c206 : ¬ SortableIn 20 18 [16,2,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c207 : ¬ SortableIn 20 18 [15,16,2,12,14,3,11,5,13,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c208 : ¬ SortableIn 20 18 [9,15,16,2,12,14,3,11,5,13,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c209 : ¬ SortableIn 20 18 [8,9,15,16,2,12,14,3,11,5,13,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c210 : ¬ SortableIn 20 18 [20,8,9,15,16,2,12,14,3,11,5,13,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c211 : ¬ SortableIn 20 18 [18,20,8,9,15,16,2,12,14,3,11,5,13,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c212 : ¬ SortableIn 20 18 [6,18,20,8,9,15,16,2,12,14,3,11,5,13,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c213 : ¬ SortableIn 20 18 [1,6,18,20,8,9,15,16,2,12,14,3,11,5,13,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c214 : ¬ SortableIn 20 18 [10,1,6,18,20,8,9,15,16,2,12,14,3,11,5,13,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c215 : ¬ SortableIn 20 18 [4,10,1,6,18,20,8,9,15,16,2,12,14,3,11,5,13,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c216 : ¬ SortableIn 20 18 [17,4,10,1,6,18,20,8,9,15,16,2,12,14,3,11,5,13,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c217 : ¬ SortableIn 20 18 [7,17,4,10,1,6,18,20,8,9,15,16,2,12,14,3,11,5,13,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c218 : ¬ SortableIn 20 18 [19,7,17,4,10,1,6,18,20,8,9,15,16,2,12,14,3,11,5,13] :=
  leaf _ _ rfl (by decide +kernel)

theorem c18 : ¬ SortableIn 20 19 [13,5,11,3,14,12,2,16,15,9,8,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c19 c20 c21 c22 c123 c204 c205 c206 c207 c208 c209 c210 c211 c212 c213 c214 c215 c216 c217 c218

theorem c219 : ¬ SortableIn 20 19 [15,13,5,11,3,14,12,2,16,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c220 : ¬ SortableIn 20 19 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c221 : ¬ SortableIn 20 19 [8,9,15,13,5,11,3,14,12,2,16,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c222 : ¬ SortableIn 20 19 [20,8,9,15,13,5,11,3,14,12,2,16,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c223 : ¬ SortableIn 20 19 [18,20,8,9,15,13,5,11,3,14,12,2,16,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c224 : ¬ SortableIn 20 19 [6,18,20,8,9,15,13,5,11,3,14,12,2,16,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c225 : ¬ SortableIn 20 19 [1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c226 : ¬ SortableIn 20 19 [10,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c228 : ¬ SortableIn 20 18 [4,10,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c229 : ¬ SortableIn 20 18 [10,4,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c230 : ¬ SortableIn 20 18 [1,10,4,6,18,20,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c231 : ¬ SortableIn 20 18 [6,1,10,4,18,20,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c232 : ¬ SortableIn 20 18 [18,6,1,10,4,20,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c233 : ¬ SortableIn 20 18 [20,18,6,1,10,4,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c234 : ¬ SortableIn 20 18 [8,20,18,6,1,10,4,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c235 : ¬ SortableIn 20 18 [9,8,20,18,6,1,10,4,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c236 : ¬ SortableIn 20 18 [15,9,8,20,18,6,1,10,4,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c238 : ¬ SortableIn 20 17 [13,15,9,8,20,18,6,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c239 : ¬ SortableIn 20 17 [15,13,9,8,20,18,6,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c240 : ¬ SortableIn 20 17 [9,15,13,8,20,18,6,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c241 : ¬ SortableIn 20 17 [8,9,15,13,20,18,6,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c242 : ¬ SortableIn 20 17 [20,8,9,15,13,18,6,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c243 : ¬ SortableIn 20 17 [18,20,8,9,15,13,6,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c244 : ¬ SortableIn 20 17 [6,18,20,8,9,15,13,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c245 : ¬ SortableIn 20 17 [1,6,18,20,8,9,15,13,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c246 : ¬ SortableIn 20 17 [10,1,6,18,20,8,9,15,13,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c247 : ¬ SortableIn 20 17 [4,10,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c248 : ¬ SortableIn 20 17 [5,4,10,1,6,18,20,8,9,15,13,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c249 : ¬ SortableIn 20 17 [11,5,4,10,1,6,18,20,8,9,15,13,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c250 : ¬ SortableIn 20 17 [3,11,5,4,10,1,6,18,20,8,9,15,13,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c252 : ¬ SortableIn 20 16 [14,3,11,5,4,10,1,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c253 : ¬ SortableIn 20 16 [3,14,11,5,4,10,1,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c254 : ¬ SortableIn 20 16 [11,3,14,5,4,10,1,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c255 : ¬ SortableIn 20 16 [5,11,3,14,4,10,1,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c256 : ¬ SortableIn 20 16 [4,5,11,3,14,10,1,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c257 : ¬ SortableIn 20 16 [10,4,5,11,3,14,1,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c258 : ¬ SortableIn 20 16 [1,10,4,5,11,3,14,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c259 : ¬ SortableIn 20 16 [6,1,10,4,5,11,3,14,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c260 : ¬ SortableIn 20 16 [18,6,1,10,4,5,11,3,14,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c261 : ¬ SortableIn 20 16 [20,18,6,1,10,4,5,11,3,14,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c262 : ¬ SortableIn 20 16 [8,20,18,6,1,10,4,5,11,3,14,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c263 : ¬ SortableIn 20 16 [9,8,20,18,6,1,10,4,5,11,3,14,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c265 : ¬ SortableIn 20 15 [15,9,8,20,18,6,1,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c266 : ¬ SortableIn 20 15 [9,15,8,20,18,6,1,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c267 : ¬ SortableIn 20 15 [8,9,15,20,18,6,1,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c268 : ¬ SortableIn 20 15 [20,8,9,15,18,6,1,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c269 : ¬ SortableIn 20 15 [18,20,8,9,15,6,1,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c270 : ¬ SortableIn 20 15 [6,18,20,8,9,15,1,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c271 : ¬ SortableIn 20 15 [1,6,18,20,8,9,15,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c272 : ¬ SortableIn 20 15 [10,1,6,18,20,8,9,15,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c273 : ¬ SortableIn 20 15 [4,10,1,6,18,20,8,9,15,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c274 : ¬ SortableIn 20 15 [5,4,10,1,6,18,20,8,9,15,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c275 : ¬ SortableIn 20 15 [11,5,4,10,1,6,18,20,8,9,15,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c276 : ¬ SortableIn 20 15 [3,11,5,4,10,1,6,18,20,8,9,15,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c277 : ¬ SortableIn 20 15 [14,3,11,5,4,10,1,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c278 : ¬ SortableIn 20 15 [13,14,3,11,5,4,10,1,6,18,20,8,9,15,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c279 : ¬ SortableIn 20 15 [12,13,14,3,11,5,4,10,1,6,18,20,8,9,15,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c281 : ¬ SortableIn 20 14 [2,12,13,14,3,11,5,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c282 : ¬ SortableIn 20 14 [12,2,13,14,3,11,5,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c283 : ¬ SortableIn 20 14 [13,12,2,14,3,11,5,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c284 : ¬ SortableIn 20 14 [14,13,12,2,3,11,5,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c285 : ¬ SortableIn 20 14 [3,14,13,12,2,11,5,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c286 : ¬ SortableIn 20 14 [11,3,14,13,12,2,5,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c287 : ¬ SortableIn 20 14 [5,11,3,14,13,12,2,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c288 : ¬ SortableIn 20 14 [4,5,11,3,14,13,12,2,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c289 : ¬ SortableIn 20 14 [10,4,5,11,3,14,13,12,2,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c290 : ¬ SortableIn 20 14 [1,10,4,5,11,3,14,13,12,2,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c291 : ¬ SortableIn 20 14 [6,1,10,4,5,11,3,14,13,12,2,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c292 : ¬ SortableIn 20 14 [18,6,1,10,4,5,11,3,14,13,12,2,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c293 : ¬ SortableIn 20 14 [20,18,6,1,10,4,5,11,3,14,13,12,2,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c294 : ¬ SortableIn 20 14 [8,20,18,6,1,10,4,5,11,3,14,13,12,2,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c295 : ¬ SortableIn 20 14 [9,8,20,18,6,1,10,4,5,11,3,14,13,12,2,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c296 : ¬ SortableIn 20 14 [15,9,8,20,18,6,1,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c297 : ¬ SortableIn 20 14 [16,15,9,8,20,18,6,1,10,4,5,11,3,14,13,12,2,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c298 : ¬ SortableIn 20 14 [17,16,15,9,8,20,18,6,1,10,4,5,11,3,14,13,12,2,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c299 : ¬ SortableIn 20 14 [7,17,16,15,9,8,20,18,6,1,10,4,5,11,3,14,13,12,2,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c300 : ¬ SortableIn 20 14 [19,7,17,16,15,9,8,20,18,6,1,10,4,5,11,3,14,13,12,2] :=
  leaf _ _ rfl (by decide +kernel)

theorem c280 : ¬ SortableIn 20 15 [2,12,13,14,3,11,5,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c281 c282 c283 c284 c285 c286 c287 c288 c289 c290 c291 c292 c293 c294 c295 c296 c297 c298 c299 c300

theorem c301 : ¬ SortableIn 20 15 [16,2,12,13,14,3,11,5,4,10,1,6,18,20,8,9,15,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c302 : ¬ SortableIn 20 15 [17,16,2,12,13,14,3,11,5,4,10,1,6,18,20,8,9,15,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c303 : ¬ SortableIn 20 15 [7,17,16,2,12,13,14,3,11,5,4,10,1,6,18,20,8,9,15,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c304 : ¬ SortableIn 20 15 [19,7,17,16,2,12,13,14,3,11,5,4,10,1,6,18,20,8,9,15] :=
  leaf _ _ rfl (by decide +kernel)

theorem c264 : ¬ SortableIn 20 16 [15,9,8,20,18,6,1,10,4,5,11,3,14,13,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c265 c266 c267 c268 c269 c270 c271 c272 c273 c274 c275 c276 c277 c278 c279 c280 c301 c302 c303 c304

theorem c305 : ¬ SortableIn 20 16 [13,15,9,8,20,18,6,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c306 : ¬ SortableIn 20 16 [12,13,15,9,8,20,18,6,1,10,4,5,11,3,14,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c307 : ¬ SortableIn 20 16 [2,12,13,15,9,8,20,18,6,1,10,4,5,11,3,14,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c308 : ¬ SortableIn 20 16 [16,2,12,13,15,9,8,20,18,6,1,10,4,5,11,3,14,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c309 : ¬ SortableIn 20 16 [17,16,2,12,13,15,9,8,20,18,6,1,10,4,5,11,3,14,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c310 : ¬ SortableIn 20 16 [7,17,16,2,12,13,15,9,8,20,18,6,1,10,4,5,11,3,14,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c311 : ¬ SortableIn 20 16 [19,7,17,16,2,12,13,15,9,8,20,18,6,1,10,4,5,11,3,14] :=
  leaf _ _ rfl (by decide +kernel)

theorem c251 : ¬ SortableIn 20 17 [14,3,11,5,4,10,1,6,18,20,8,9,15,13,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c252 c253 c254 c255 c256 c257 c258 c259 c260 c261 c262 c263 c264 c305 c306 c307 c308 c309 c310 c311

theorem c312 : ¬ SortableIn 20 17 [12,14,3,11,5,4,10,1,6,18,20,8,9,15,13,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c313 : ¬ SortableIn 20 17 [2,12,14,3,11,5,4,10,1,6,18,20,8,9,15,13,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c314 : ¬ SortableIn 20 17 [16,2,12,14,3,11,5,4,10,1,6,18,20,8,9,15,13,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c315 : ¬ SortableIn 20 17 [17,16,2,12,14,3,11,5,4,10,1,6,18,20,8,9,15,13,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c316 : ¬ SortableIn 20 17 [7,17,16,2,12,14,3,11,5,4,10,1,6,18,20,8,9,15,13,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c317 : ¬ SortableIn 20 17 [19,7,17,16,2,12,14,3,11,5,4,10,1,6,18,20,8,9,15,13] :=
  leaf _ _ rfl (by decide +kernel)

theorem c237 : ¬ SortableIn 20 18 [13,15,9,8,20,18,6,1,10,4,5,11,3,14,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c238 c239 c240 c241 c242 c243 c244 c245 c246 c247 c248 c249 c250 c251 c312 c313 c314 c315 c316 c317

theorem c318 : ¬ SortableIn 20 18 [5,13,15,9,8,20,18,6,1,10,4,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c320 : ¬ SortableIn 20 17 [11,5,13,15,9,8,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c321 : ¬ SortableIn 20 17 [5,11,13,15,9,8,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c322 : ¬ SortableIn 20 17 [13,5,11,15,9,8,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c323 : ¬ SortableIn 20 17 [15,13,5,11,9,8,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c324 : ¬ SortableIn 20 17 [9,15,13,5,11,8,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c325 : ¬ SortableIn 20 17 [8,9,15,13,5,11,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c326 : ¬ SortableIn 20 17 [20,8,9,15,13,5,11,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c327 : ¬ SortableIn 20 17 [18,20,8,9,15,13,5,11,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c328 : ¬ SortableIn 20 17 [6,18,20,8,9,15,13,5,11,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c330 : ¬ SortableIn 20 16 [1,6,18,20,8,9,15,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c331 : ¬ SortableIn 20 16 [6,1,18,20,8,9,15,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c332 : ¬ SortableIn 20 16 [18,6,1,20,8,9,15,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c333 : ¬ SortableIn 20 16 [20,18,6,1,8,9,15,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c334 : ¬ SortableIn 20 16 [8,20,18,6,1,9,15,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c335 : ¬ SortableIn 20 16 [9,8,20,18,6,1,15,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c336 : ¬ SortableIn 20 16 [15,9,8,20,18,6,1,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c337 : ¬ SortableIn 20 16 [13,15,9,8,20,18,6,1,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c338 : ¬ SortableIn 20 16 [5,13,15,9,8,20,18,6,1,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c339 : ¬ SortableIn 20 16 [11,5,13,15,9,8,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c340 : ¬ SortableIn 20 16 [10,11,5,13,15,9,8,20,18,6,1,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c341 : ¬ SortableIn 20 16 [4,10,11,5,13,15,9,8,20,18,6,1,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c342 : ¬ SortableIn 20 16 [3,4,10,11,5,13,15,9,8,20,18,6,1,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c343 : ¬ SortableIn 20 16 [14,3,4,10,11,5,13,15,9,8,20,18,6,1,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c345 : ¬ SortableIn 20 15 [12,14,3,4,10,11,5,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c346 : ¬ SortableIn 20 15 [14,12,3,4,10,11,5,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c347 : ¬ SortableIn 20 15 [3,14,12,4,10,11,5,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c348 : ¬ SortableIn 20 15 [4,3,14,12,10,11,5,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c349 : ¬ SortableIn 20 15 [10,4,3,14,12,11,5,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c350 : ¬ SortableIn 20 15 [11,10,4,3,14,12,5,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c352 : ¬ SortableIn 20 14 [5,11,10,4,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c353 : ¬ SortableIn 20 14 [11,5,10,4,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c355 : ¬ SortableIn 20 13 [10,11,5,4,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c356 : ¬ SortableIn 20 13 [11,10,5,4,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c357 : ¬ SortableIn 20 13 [5,11,10,4,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c358 : ¬ SortableIn 20 13 [4,5,11,10,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c359 : ¬ SortableIn 20 13 [3,4,5,11,10,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c360 : ¬ SortableIn 20 13 [14,3,4,5,11,10,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c361 : ¬ SortableIn 20 13 [12,14,3,4,5,11,10,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c362 : ¬ SortableIn 20 13 [13,12,14,3,4,5,11,10,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c363 : ¬ SortableIn 20 13 [15,13,12,14,3,4,5,11,10,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c364 : ¬ SortableIn 20 13 [9,15,13,12,14,3,4,5,11,10,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c365 : ¬ SortableIn 20 13 [8,9,15,13,12,14,3,4,5,11,10,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c366 : ¬ SortableIn 20 13 [20,8,9,15,13,12,14,3,4,5,11,10,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c367 : ¬ SortableIn 20 13 [18,20,8,9,15,13,12,14,3,4,5,11,10,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c368 : ¬ SortableIn 20 13 [6,18,20,8,9,15,13,12,14,3,4,5,11,10,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c369 : ¬ SortableIn 20 13 [1,6,18,20,8,9,15,13,12,14,3,4,5,11,10,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c370 : ¬ SortableIn 20 13 [2,1,6,18,20,8,9,15,13,12,14,3,4,5,11,10,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c371 : ¬ SortableIn 20 13 [16,2,1,6,18,20,8,9,15,13,12,14,3,4,5,11,10,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c372 : ¬ SortableIn 20 13 [17,16,2,1,6,18,20,8,9,15,13,12,14,3,4,5,11,10,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c373 : ¬ SortableIn 20 13 [7,17,16,2,1,6,18,20,8,9,15,13,12,14,3,4,5,11,10,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c374 : ¬ SortableIn 20 13 [19,7,17,16,2,1,6,18,20,8,9,15,13,12,14,3,4,5,11,10] :=
  leaf _ _ rfl (by decide +kernel)

theorem c354 : ¬ SortableIn 20 14 [10,11,5,4,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c355 c356 c357 c358 c359 c360 c361 c362 c363 c364 c365 c366 c367 c368 c369 c370 c371 c372 c373 c374

theorem c375 : ¬ SortableIn 20 14 [4,10,11,5,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c376 : ¬ SortableIn 20 14 [3,4,10,11,5,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c377 : ¬ SortableIn 20 14 [14,3,4,10,11,5,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c378 : ¬ SortableIn 20 14 [12,14,3,4,10,11,5,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c379 : ¬ SortableIn 20 14 [13,12,14,3,4,10,11,5,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c380 : ¬ SortableIn 20 14 [15,13,12,14,3,4,10,11,5,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c381 : ¬ SortableIn 20 14 [9,15,13,12,14,3,4,10,11,5,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c382 : ¬ SortableIn 20 14 [8,9,15,13,12,14,3,4,10,11,5,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c383 : ¬ SortableIn 20 14 [20,8,9,15,13,12,14,3,4,10,11,5,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c384 : ¬ SortableIn 20 14 [18,20,8,9,15,13,12,14,3,4,10,11,5,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c385 : ¬ SortableIn 20 14 [6,18,20,8,9,15,13,12,14,3,4,10,11,5,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c386 : ¬ SortableIn 20 14 [1,6,18,20,8,9,15,13,12,14,3,4,10,11,5,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c387 : ¬ SortableIn 20 14 [2,1,6,18,20,8,9,15,13,12,14,3,4,10,11,5,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c388 : ¬ SortableIn 20 14 [16,2,1,6,18,20,8,9,15,13,12,14,3,4,10,11,5,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c389 : ¬ SortableIn 20 14 [17,16,2,1,6,18,20,8,9,15,13,12,14,3,4,10,11,5,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c390 : ¬ SortableIn 20 14 [7,17,16,2,1,6,18,20,8,9,15,13,12,14,3,4,10,11,5,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c391 : ¬ SortableIn 20 14 [19,7,17,16,2,1,6,18,20,8,9,15,13,12,14,3,4,10,11,5] :=
  leaf _ _ rfl (by decide +kernel)

theorem c351 : ¬ SortableIn 20 15 [5,11,10,4,3,14,12,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c352 c353 c354 c375 c376 c377 c378 c379 c380 c381 c382 c383 c384 c385 c386 c387 c388 c389 c390 c391

theorem c392 : ¬ SortableIn 20 15 [13,5,11,10,4,3,14,12,15,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c393 : ¬ SortableIn 20 15 [15,13,5,11,10,4,3,14,12,9,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c394 : ¬ SortableIn 20 15 [9,15,13,5,11,10,4,3,14,12,8,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c395 : ¬ SortableIn 20 15 [8,9,15,13,5,11,10,4,3,14,12,20,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c396 : ¬ SortableIn 20 15 [20,8,9,15,13,5,11,10,4,3,14,12,18,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c397 : ¬ SortableIn 20 15 [18,20,8,9,15,13,5,11,10,4,3,14,12,6,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c398 : ¬ SortableIn 20 15 [6,18,20,8,9,15,13,5,11,10,4,3,14,12,1,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c399 : ¬ SortableIn 20 15 [1,6,18,20,8,9,15,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c400 : ¬ SortableIn 20 15 [2,1,6,18,20,8,9,15,13,5,11,10,4,3,14,12,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c401 : ¬ SortableIn 20 15 [16,2,1,6,18,20,8,9,15,13,5,11,10,4,3,14,12,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c402 : ¬ SortableIn 20 15 [17,16,2,1,6,18,20,8,9,15,13,5,11,10,4,3,14,12,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c403 : ¬ SortableIn 20 15 [7,17,16,2,1,6,18,20,8,9,15,13,5,11,10,4,3,14,12,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c404 : ¬ SortableIn 20 15 [19,7,17,16,2,1,6,18,20,8,9,15,13,5,11,10,4,3,14,12] :=
  leaf _ _ rfl (by decide +kernel)

theorem c344 : ¬ SortableIn 20 16 [12,14,3,4,10,11,5,13,15,9,8,20,18,6,1,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c345 c346 c347 c348 c349 c350 c351 c392 c393 c394 c395 c396 c397 c398 c399 c400 c401 c402 c403 c404

theorem c405 : ¬ SortableIn 20 16 [2,12,14,3,4,10,11,5,13,15,9,8,20,18,6,1,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c406 : ¬ SortableIn 20 16 [16,2,12,14,3,4,10,11,5,13,15,9,8,20,18,6,1,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c407 : ¬ SortableIn 20 16 [17,16,2,12,14,3,4,10,11,5,13,15,9,8,20,18,6,1,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c408 : ¬ SortableIn 20 16 [7,17,16,2,12,14,3,4,10,11,5,13,15,9,8,20,18,6,1,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c409 : ¬ SortableIn 20 16 [19,7,17,16,2,12,14,3,4,10,11,5,13,15,9,8,20,18,6,1] :=
  leaf _ _ rfl (by decide +kernel)

theorem c329 : ¬ SortableIn 20 17 [1,6,18,20,8,9,15,13,5,11,10,4,3,14,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c330 c331 c332 c333 c334 c335 c336 c337 c338 c339 c340 c341 c342 c343 c344 c405 c406 c407 c408 c409

theorem c410 : ¬ SortableIn 20 17 [10,1,6,18,20,8,9,15,13,5,11,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c411 : ¬ SortableIn 20 17 [4,10,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c412 : ¬ SortableIn 20 17 [3,4,10,1,6,18,20,8,9,15,13,5,11,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c414 : ¬ SortableIn 20 16 [14,3,4,10,1,6,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c415 : ¬ SortableIn 20 16 [3,14,4,10,1,6,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c416 : ¬ SortableIn 20 16 [4,3,14,10,1,6,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c417 : ¬ SortableIn 20 16 [10,4,3,14,1,6,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c418 : ¬ SortableIn 20 16 [1,10,4,3,14,6,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c419 : ¬ SortableIn 20 16 [6,1,10,4,3,14,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c420 : ¬ SortableIn 20 16 [18,6,1,10,4,3,14,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c421 : ¬ SortableIn 20 16 [20,18,6,1,10,4,3,14,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c422 : ¬ SortableIn 20 16 [8,20,18,6,1,10,4,3,14,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c424 : ¬ SortableIn 20 15 [9,8,20,18,6,1,10,4,3,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c425 : ¬ SortableIn 20 15 [8,9,20,18,6,1,10,4,3,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c426 : ¬ SortableIn 20 15 [20,8,9,18,6,1,10,4,3,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c427 : ¬ SortableIn 20 15 [18,20,8,9,6,1,10,4,3,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c428 : ¬ SortableIn 20 15 [6,18,20,8,9,1,10,4,3,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c429 : ¬ SortableIn 20 15 [1,6,18,20,8,9,10,4,3,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c430 : ¬ SortableIn 20 15 [10,1,6,18,20,8,9,4,3,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c431 : ¬ SortableIn 20 15 [4,10,1,6,18,20,8,9,3,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c432 : ¬ SortableIn 20 15 [3,4,10,1,6,18,20,8,9,14,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c433 : ¬ SortableIn 20 15 [14,3,4,10,1,6,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c434 : ¬ SortableIn 20 15 [15,14,3,4,10,1,6,18,20,8,9,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c435 : ¬ SortableIn 20 15 [13,15,14,3,4,10,1,6,18,20,8,9,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c436 : ¬ SortableIn 20 15 [5,13,15,14,3,4,10,1,6,18,20,8,9,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c437 : ¬ SortableIn 20 15 [11,5,13,15,14,3,4,10,1,6,18,20,8,9,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c438 : ¬ SortableIn 20 15 [12,11,5,13,15,14,3,4,10,1,6,18,20,8,9,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c439 : ¬ SortableIn 20 15 [2,12,11,5,13,15,14,3,4,10,1,6,18,20,8,9,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c440 : ¬ SortableIn 20 15 [16,2,12,11,5,13,15,14,3,4,10,1,6,18,20,8,9,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c441 : ¬ SortableIn 20 15 [17,16,2,12,11,5,13,15,14,3,4,10,1,6,18,20,8,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c442 : ¬ SortableIn 20 15 [7,17,16,2,12,11,5,13,15,14,3,4,10,1,6,18,20,8,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c443 : ¬ SortableIn 20 15 [19,7,17,16,2,12,11,5,13,15,14,3,4,10,1,6,18,20,8,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c423 : ¬ SortableIn 20 16 [9,8,20,18,6,1,10,4,3,14,15,13,5,11,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c424 c425 c426 c427 c428 c429 c430 c431 c432 c433 c434 c435 c436 c437 c438 c439 c440 c441 c442 c443

theorem c445 : ¬ SortableIn 20 15 [15,9,8,20,18,6,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c446 : ¬ SortableIn 20 15 [9,15,8,20,18,6,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c447 : ¬ SortableIn 20 15 [8,9,15,20,18,6,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c448 : ¬ SortableIn 20 15 [20,8,9,15,18,6,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c449 : ¬ SortableIn 20 15 [18,20,8,9,15,6,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c450 : ¬ SortableIn 20 15 [6,18,20,8,9,15,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c451 : ¬ SortableIn 20 15 [1,6,18,20,8,9,15,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c452 : ¬ SortableIn 20 15 [10,1,6,18,20,8,9,15,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c453 : ¬ SortableIn 20 15 [4,10,1,6,18,20,8,9,15,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c455 : ¬ SortableIn 20 14 [3,4,10,1,6,18,20,8,9,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c456 : ¬ SortableIn 20 14 [4,3,10,1,6,18,20,8,9,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c457 : ¬ SortableIn 20 14 [10,4,3,1,6,18,20,8,9,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c458 : ¬ SortableIn 20 14 [1,10,4,3,6,18,20,8,9,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c459 : ¬ SortableIn 20 14 [6,1,10,4,3,18,20,8,9,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c460 : ¬ SortableIn 20 14 [18,6,1,10,4,3,20,8,9,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c461 : ¬ SortableIn 20 14 [20,18,6,1,10,4,3,8,9,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c462 : ¬ SortableIn 20 14 [8,20,18,6,1,10,4,3,9,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c463 : ¬ SortableIn 20 14 [9,8,20,18,6,1,10,4,3,15,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c464 : ¬ SortableIn 20 14 [15,9,8,20,18,6,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c465 : ¬ SortableIn 20 14 [14,15,9,8,20,18,6,1,10,4,3,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c466 : ¬ SortableIn 20 14 [13,14,15,9,8,20,18,6,1,10,4,3,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c467 : ¬ SortableIn 20 14 [5,13,14,15,9,8,20,18,6,1,10,4,3,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c468 : ¬ SortableIn 20 14 [11,5,13,14,15,9,8,20,18,6,1,10,4,3,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c469 : ¬ SortableIn 20 14 [12,11,5,13,14,15,9,8,20,18,6,1,10,4,3,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c470 : ¬ SortableIn 20 14 [2,12,11,5,13,14,15,9,8,20,18,6,1,10,4,3,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c471 : ¬ SortableIn 20 14 [16,2,12,11,5,13,14,15,9,8,20,18,6,1,10,4,3,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c472 : ¬ SortableIn 20 14 [17,16,2,12,11,5,13,14,15,9,8,20,18,6,1,10,4,3,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c473 : ¬ SortableIn 20 14 [7,17,16,2,12,11,5,13,14,15,9,8,20,18,6,1,10,4,3,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c474 : ¬ SortableIn 20 14 [19,7,17,16,2,12,11,5,13,14,15,9,8,20,18,6,1,10,4,3] :=
  leaf _ _ rfl (by decide +kernel)

theorem c454 : ¬ SortableIn 20 15 [3,4,10,1,6,18,20,8,9,15,14,13,5,11,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c455 c456 c457 c458 c459 c460 c461 c462 c463 c464 c465 c466 c467 c468 c469 c470 c471 c472 c473 c474

theorem c475 : ¬ SortableIn 20 15 [14,3,4,10,1,6,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c476 : ¬ SortableIn 20 15 [13,14,3,4,10,1,6,18,20,8,9,15,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c477 : ¬ SortableIn 20 15 [5,13,14,3,4,10,1,6,18,20,8,9,15,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c478 : ¬ SortableIn 20 15 [11,5,13,14,3,4,10,1,6,18,20,8,9,15,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c479 : ¬ SortableIn 20 15 [12,11,5,13,14,3,4,10,1,6,18,20,8,9,15,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c481 : ¬ SortableIn 20 14 [2,12,11,5,13,14,3,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c482 : ¬ SortableIn 20 14 [12,2,11,5,13,14,3,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c483 : ¬ SortableIn 20 14 [11,12,2,5,13,14,3,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c484 : ¬ SortableIn 20 14 [5,11,12,2,13,14,3,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c485 : ¬ SortableIn 20 14 [13,5,11,12,2,14,3,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c486 : ¬ SortableIn 20 14 [14,13,5,11,12,2,3,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c487 : ¬ SortableIn 20 14 [3,14,13,5,11,12,2,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c488 : ¬ SortableIn 20 14 [4,3,14,13,5,11,12,2,10,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c489 : ¬ SortableIn 20 14 [10,4,3,14,13,5,11,12,2,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c490 : ¬ SortableIn 20 14 [1,10,4,3,14,13,5,11,12,2,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c491 : ¬ SortableIn 20 14 [6,1,10,4,3,14,13,5,11,12,2,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c492 : ¬ SortableIn 20 14 [18,6,1,10,4,3,14,13,5,11,12,2,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c493 : ¬ SortableIn 20 14 [20,18,6,1,10,4,3,14,13,5,11,12,2,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c494 : ¬ SortableIn 20 14 [8,20,18,6,1,10,4,3,14,13,5,11,12,2,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c495 : ¬ SortableIn 20 14 [9,8,20,18,6,1,10,4,3,14,13,5,11,12,2,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c496 : ¬ SortableIn 20 14 [15,9,8,20,18,6,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c497 : ¬ SortableIn 20 14 [16,15,9,8,20,18,6,1,10,4,3,14,13,5,11,12,2,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c498 : ¬ SortableIn 20 14 [17,16,15,9,8,20,18,6,1,10,4,3,14,13,5,11,12,2,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c499 : ¬ SortableIn 20 14 [7,17,16,15,9,8,20,18,6,1,10,4,3,14,13,5,11,12,2,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c500 : ¬ SortableIn 20 14 [19,7,17,16,15,9,8,20,18,6,1,10,4,3,14,13,5,11,12,2] :=
  leaf _ _ rfl (by decide +kernel)

theorem c480 : ¬ SortableIn 20 15 [2,12,11,5,13,14,3,4,10,1,6,18,20,8,9,15,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c481 c482 c483 c484 c485 c486 c487 c488 c489 c490 c491 c492 c493 c494 c495 c496 c497 c498 c499 c500

theorem c501 : ¬ SortableIn 20 15 [16,2,12,11,5,13,14,3,4,10,1,6,18,20,8,9,15,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c502 : ¬ SortableIn 20 15 [17,16,2,12,11,5,13,14,3,4,10,1,6,18,20,8,9,15,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c503 : ¬ SortableIn 20 15 [7,17,16,2,12,11,5,13,14,3,4,10,1,6,18,20,8,9,15,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c504 : ¬ SortableIn 20 15 [19,7,17,16,2,12,11,5,13,14,3,4,10,1,6,18,20,8,9,15] :=
  leaf _ _ rfl (by decide +kernel)

theorem c444 : ¬ SortableIn 20 16 [15,9,8,20,18,6,1,10,4,3,14,13,5,11,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c445 c446 c447 c448 c449 c450 c451 c452 c453 c454 c475 c476 c477 c478 c479 c480 c501 c502 c503 c504

theorem c505 : ¬ SortableIn 20 16 [13,15,9,8,20,18,6,1,10,4,3,14,5,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c506 : ¬ SortableIn 20 16 [5,13,15,9,8,20,18,6,1,10,4,3,14,11,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c507 : ¬ SortableIn 20 16 [11,5,13,15,9,8,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c508 : ¬ SortableIn 20 16 [12,11,5,13,15,9,8,20,18,6,1,10,4,3,14,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c509 : ¬ SortableIn 20 16 [2,12,11,5,13,15,9,8,20,18,6,1,10,4,3,14,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c510 : ¬ SortableIn 20 16 [16,2,12,11,5,13,15,9,8,20,18,6,1,10,4,3,14,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c511 : ¬ SortableIn 20 16 [17,16,2,12,11,5,13,15,9,8,20,18,6,1,10,4,3,14,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c512 : ¬ SortableIn 20 16 [7,17,16,2,12,11,5,13,15,9,8,20,18,6,1,10,4,3,14,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c513 : ¬ SortableIn 20 16 [19,7,17,16,2,12,11,5,13,15,9,8,20,18,6,1,10,4,3,14] :=
  leaf _ _ rfl (by decide +kernel)

theorem c413 : ¬ SortableIn 20 17 [14,3,4,10,1,6,18,20,8,9,15,13,5,11,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c414 c415 c416 c417 c418 c419 c420 c421 c422 c423 c444 c505 c506 c507 c508 c509 c510 c511 c512 c513

theorem c514 : ¬ SortableIn 20 17 [12,14,3,4,10,1,6,18,20,8,9,15,13,5,11,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c515 : ¬ SortableIn 20 17 [2,12,14,3,4,10,1,6,18,20,8,9,15,13,5,11,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c516 : ¬ SortableIn 20 17 [16,2,12,14,3,4,10,1,6,18,20,8,9,15,13,5,11,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c517 : ¬ SortableIn 20 17 [17,16,2,12,14,3,4,10,1,6,18,20,8,9,15,13,5,11,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c518 : ¬ SortableIn 20 17 [7,17,16,2,12,14,3,4,10,1,6,18,20,8,9,15,13,5,11,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c519 : ¬ SortableIn 20 17 [19,7,17,16,2,12,14,3,4,10,1,6,18,20,8,9,15,13,5,11] :=
  leaf _ _ rfl (by decide +kernel)

theorem c319 : ¬ SortableIn 20 18 [11,5,13,15,9,8,20,18,6,1,10,4,3,14,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c320 c321 c322 c323 c324 c325 c326 c327 c328 c329 c410 c411 c412 c413 c514 c515 c516 c517 c518 c519

theorem c520 : ¬ SortableIn 20 18 [3,11,5,13,15,9,8,20,18,6,1,10,4,14,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c521 : ¬ SortableIn 20 18 [14,3,11,5,13,15,9,8,20,18,6,1,10,4,12,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c522 : ¬ SortableIn 20 18 [12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,2,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c523 : ¬ SortableIn 20 18 [2,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c524 : ¬ SortableIn 20 18 [16,2,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c525 : ¬ SortableIn 20 18 [17,16,2,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c526 : ¬ SortableIn 20 18 [7,17,16,2,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c527 : ¬ SortableIn 20 18 [19,7,17,16,2,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4] :=
  leaf _ _ rfl (by decide +kernel)

theorem c227 : ¬ SortableIn 20 19 [4,10,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c228 c229 c230 c231 c232 c233 c234 c235 c236 c237 c318 c319 c520 c521 c522 c523 c524 c525 c526 c527

theorem c528 : ¬ SortableIn 20 19 [17,4,10,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c529 : ¬ SortableIn 20 19 [7,17,4,10,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c530 : ¬ SortableIn 20 19 [19,7,17,4,10,1,6,18,20,8,9,15,13,5,11,3,14,12,2,16] :=
  leaf _ _ rfl (by decide +kernel)

theorem c10 : ¬ SortableIn 20 20 [16,2,12,14,3,11,5,13,15,9,8,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c11 c12 c13 c14 c15 c16 c17 c18 c219 c220 c221 c222 c223 c224 c225 c226 c227 c528 c529 c530

theorem c532 : ¬ SortableIn 20 19 [8,16,2,12,14,3,11,5,13,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c533 : ¬ SortableIn 20 19 [16,8,2,12,14,3,11,5,13,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c534 : ¬ SortableIn 20 19 [2,16,8,12,14,3,11,5,13,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c535 : ¬ SortableIn 20 19 [12,2,16,8,14,3,11,5,13,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c536 : ¬ SortableIn 20 19 [14,12,2,16,8,3,11,5,13,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c537 : ¬ SortableIn 20 19 [3,14,12,2,16,8,11,5,13,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c538 : ¬ SortableIn 20 19 [11,3,14,12,2,16,8,5,13,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c539 : ¬ SortableIn 20 19 [5,11,3,14,12,2,16,8,13,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c540 : ¬ SortableIn 20 19 [13,5,11,3,14,12,2,16,8,15,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c541 : ¬ SortableIn 20 19 [15,13,5,11,3,14,12,2,16,8,9,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c542 : ¬ SortableIn 20 19 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c543 : ¬ SortableIn 20 19 [20,9,15,13,5,11,3,14,12,2,16,8,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c544 : ¬ SortableIn 20 19 [18,20,9,15,13,5,11,3,14,12,2,16,8,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c545 : ¬ SortableIn 20 19 [6,18,20,9,15,13,5,11,3,14,12,2,16,8,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c546 : ¬ SortableIn 20 19 [1,6,18,20,9,15,13,5,11,3,14,12,2,16,8,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c547 : ¬ SortableIn 20 19 [10,1,6,18,20,9,15,13,5,11,3,14,12,2,16,8,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c548 : ¬ SortableIn 20 19 [4,10,1,6,18,20,9,15,13,5,11,3,14,12,2,16,8,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c549 : ¬ SortableIn 20 19 [17,4,10,1,6,18,20,9,15,13,5,11,3,14,12,2,16,8,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c550 : ¬ SortableIn 20 19 [7,17,4,10,1,6,18,20,9,15,13,5,11,3,14,12,2,16,8,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c551 : ¬ SortableIn 20 19 [19,7,17,4,10,1,6,18,20,9,15,13,5,11,3,14,12,2,16,8] :=
  leaf _ _ rfl (by decide +kernel)

theorem c531 : ¬ SortableIn 20 20 [8,16,2,12,14,3,11,5,13,15,9,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c532 c533 c534 c535 c536 c537 c538 c539 c540 c541 c542 c543 c544 c545 c546 c547 c548 c549 c550 c551

theorem c553 : ¬ SortableIn 20 19 [20,8,16,2,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c554 : ¬ SortableIn 20 19 [8,20,16,2,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c555 : ¬ SortableIn 20 19 [16,8,20,2,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c556 : ¬ SortableIn 20 19 [2,16,8,20,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c557 : ¬ SortableIn 20 19 [12,2,16,8,20,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c558 : ¬ SortableIn 20 19 [14,12,2,16,8,20,3,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c559 : ¬ SortableIn 20 19 [3,14,12,2,16,8,20,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c560 : ¬ SortableIn 20 19 [11,3,14,12,2,16,8,20,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c561 : ¬ SortableIn 20 19 [5,11,3,14,12,2,16,8,20,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c562 : ¬ SortableIn 20 19 [13,5,11,3,14,12,2,16,8,20,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c563 : ¬ SortableIn 20 19 [15,13,5,11,3,14,12,2,16,8,20,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c564 : ¬ SortableIn 20 19 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c565 : ¬ SortableIn 20 19 [18,9,15,13,5,11,3,14,12,2,16,8,20,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c566 : ¬ SortableIn 20 19 [6,18,9,15,13,5,11,3,14,12,2,16,8,20,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c567 : ¬ SortableIn 20 19 [1,6,18,9,15,13,5,11,3,14,12,2,16,8,20,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c568 : ¬ SortableIn 20 19 [10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c569 : ¬ SortableIn 20 19 [4,10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c570 : ¬ SortableIn 20 19 [17,4,10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c571 : ¬ SortableIn 20 19 [7,17,4,10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c573 : ¬ SortableIn 20 18 [19,7,17,4,10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c574 : ¬ SortableIn 20 18 [7,19,17,4,10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c575 : ¬ SortableIn 20 18 [17,7,19,4,10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c576 : ¬ SortableIn 20 18 [4,17,7,19,10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c577 : ¬ SortableIn 20 18 [10,4,17,7,19,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c578 : ¬ SortableIn 20 18 [1,10,4,17,7,19,6,18,9,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c579 : ¬ SortableIn 20 18 [6,1,10,4,17,7,19,18,9,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c580 : ¬ SortableIn 20 18 [18,6,1,10,4,17,7,19,9,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c581 : ¬ SortableIn 20 18 [9,18,6,1,10,4,17,7,19,15,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c582 : ¬ SortableIn 20 18 [15,9,18,6,1,10,4,17,7,19,13,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c583 : ¬ SortableIn 20 18 [13,15,9,18,6,1,10,4,17,7,19,5,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c584 : ¬ SortableIn 20 18 [5,13,15,9,18,6,1,10,4,17,7,19,11,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c585 : ¬ SortableIn 20 18 [11,5,13,15,9,18,6,1,10,4,17,7,19,3,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c586 : ¬ SortableIn 20 18 [3,11,5,13,15,9,18,6,1,10,4,17,7,19,14,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c587 : ¬ SortableIn 20 18 [14,3,11,5,13,15,9,18,6,1,10,4,17,7,19,12,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c588 : ¬ SortableIn 20 18 [12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19,2,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c589 : ¬ SortableIn 20 18 [2,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19,16,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c590 : ¬ SortableIn 20 18 [16,2,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19,8,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c591 : ¬ SortableIn 20 18 [8,16,2,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c592 : ¬ SortableIn 20 18 [20,8,16,2,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c572 : ¬ SortableIn 20 19 [19,7,17,4,10,1,6,18,9,15,13,5,11,3,14,12,2,16,8,20] :=
  not_sortable_succ20 _ _ (by decide)
    c573 c574 c575 c576 c577 c578 c579 c580 c581 c582 c583 c584 c585 c586 c587 c588 c589 c590 c591 c592

theorem c552 : ¬ SortableIn 20 20 [20,8,16,2,12,14,3,11,5,13,15,9,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c553 c554 c555 c556 c557 c558 c559 c560 c561 c562 c563 c564 c565 c566 c567 c568 c569 c570 c571 c572

theorem c593 : ¬ SortableIn 20 20 [18,20,8,16,2,12,14,3,11,5,13,15,9,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c594 : ¬ SortableIn 20 20 [6,18,20,8,16,2,12,14,3,11,5,13,15,9,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c596 : ¬ SortableIn 20 19 [1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c597 : ¬ SortableIn 20 19 [6,1,18,20,8,16,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c598 : ¬ SortableIn 20 19 [18,6,1,20,8,16,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c599 : ¬ SortableIn 20 19 [20,18,6,1,8,16,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c600 : ¬ SortableIn 20 19 [8,20,18,6,1,16,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c602 : ¬ SortableIn 20 18 [16,8,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c603 : ¬ SortableIn 20 18 [8,16,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c604 : ¬ SortableIn 20 18 [20,8,16,18,6,1,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c605 : ¬ SortableIn 20 18 [18,20,8,16,6,1,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c606 : ¬ SortableIn 20 18 [6,18,20,8,16,1,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c607 : ¬ SortableIn 20 18 [1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c608 : ¬ SortableIn 20 18 [2,1,6,18,20,8,16,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c609 : ¬ SortableIn 20 18 [12,2,1,6,18,20,8,16,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c610 : ¬ SortableIn 20 18 [14,12,2,1,6,18,20,8,16,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c611 : ¬ SortableIn 20 18 [3,14,12,2,1,6,18,20,8,16,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c612 : ¬ SortableIn 20 18 [11,3,14,12,2,1,6,18,20,8,16,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c613 : ¬ SortableIn 20 18 [5,11,3,14,12,2,1,6,18,20,8,16,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c615 : ¬ SortableIn 20 17 [13,5,11,3,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c616 : ¬ SortableIn 20 17 [5,13,11,3,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c617 : ¬ SortableIn 20 17 [11,5,13,3,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c619 : ¬ SortableIn 20 16 [3,11,5,13,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c620 : ¬ SortableIn 20 16 [11,3,5,13,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c621 : ¬ SortableIn 20 16 [5,11,3,13,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c622 : ¬ SortableIn 20 16 [13,5,11,3,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c623 : ¬ SortableIn 20 16 [14,13,5,11,3,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c625 : ¬ SortableIn 20 15 [12,14,13,5,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c626 : ¬ SortableIn 20 15 [14,12,13,5,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c627 : ¬ SortableIn 20 15 [13,14,12,5,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c629 : ¬ SortableIn 20 14 [5,13,14,12,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c630 : ¬ SortableIn 20 14 [13,5,14,12,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c631 : ¬ SortableIn 20 14 [14,13,5,12,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c632 : ¬ SortableIn 20 14 [12,14,13,5,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c633 : ¬ SortableIn 20 14 [11,12,14,13,5,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c634 : ¬ SortableIn 20 14 [3,11,12,14,13,5,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c635 : ¬ SortableIn 20 14 [2,3,11,12,14,13,5,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c636 : ¬ SortableIn 20 14 [1,2,3,11,12,14,13,5,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c637 : ¬ SortableIn 20 14 [6,1,2,3,11,12,14,13,5,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c638 : ¬ SortableIn 20 14 [18,6,1,2,3,11,12,14,13,5,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c639 : ¬ SortableIn 20 14 [20,18,6,1,2,3,11,12,14,13,5,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c640 : ¬ SortableIn 20 14 [8,20,18,6,1,2,3,11,12,14,13,5,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c641 : ¬ SortableIn 20 14 [16,8,20,18,6,1,2,3,11,12,14,13,5,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c642 : ¬ SortableIn 20 14 [15,16,8,20,18,6,1,2,3,11,12,14,13,5,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c643 : ¬ SortableIn 20 14 [9,15,16,8,20,18,6,1,2,3,11,12,14,13,5,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c644 : ¬ SortableIn 20 14 [10,9,15,16,8,20,18,6,1,2,3,11,12,14,13,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c645 : ¬ SortableIn 20 14 [4,10,9,15,16,8,20,18,6,1,2,3,11,12,14,13,5,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c646 : ¬ SortableIn 20 14 [17,4,10,9,15,16,8,20,18,6,1,2,3,11,12,14,13,5,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c647 : ¬ SortableIn 20 14 [7,17,4,10,9,15,16,8,20,18,6,1,2,3,11,12,14,13,5,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c648 : ¬ SortableIn 20 14 [19,7,17,4,10,9,15,16,8,20,18,6,1,2,3,11,12,14,13,5] :=
  leaf _ _ rfl (by decide +kernel)

theorem c628 : ¬ SortableIn 20 15 [5,13,14,12,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c629 c630 c631 c632 c633 c634 c635 c636 c637 c638 c639 c640 c641 c642 c643 c644 c645 c646 c647 c648

theorem c649 : ¬ SortableIn 20 15 [11,5,13,14,12,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c650 : ¬ SortableIn 20 15 [3,11,5,13,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c651 : ¬ SortableIn 20 15 [2,3,11,5,13,14,12,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c652 : ¬ SortableIn 20 15 [1,2,3,11,5,13,14,12,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c653 : ¬ SortableIn 20 15 [6,1,2,3,11,5,13,14,12,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c654 : ¬ SortableIn 20 15 [18,6,1,2,3,11,5,13,14,12,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c655 : ¬ SortableIn 20 15 [20,18,6,1,2,3,11,5,13,14,12,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c656 : ¬ SortableIn 20 15 [8,20,18,6,1,2,3,11,5,13,14,12,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c657 : ¬ SortableIn 20 15 [16,8,20,18,6,1,2,3,11,5,13,14,12,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c658 : ¬ SortableIn 20 15 [15,16,8,20,18,6,1,2,3,11,5,13,14,12,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c659 : ¬ SortableIn 20 15 [9,15,16,8,20,18,6,1,2,3,11,5,13,14,12,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c660 : ¬ SortableIn 20 15 [10,9,15,16,8,20,18,6,1,2,3,11,5,13,14,12,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c661 : ¬ SortableIn 20 15 [4,10,9,15,16,8,20,18,6,1,2,3,11,5,13,14,12,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c662 : ¬ SortableIn 20 15 [17,4,10,9,15,16,8,20,18,6,1,2,3,11,5,13,14,12,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c663 : ¬ SortableIn 20 15 [7,17,4,10,9,15,16,8,20,18,6,1,2,3,11,5,13,14,12,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c664 : ¬ SortableIn 20 15 [19,7,17,4,10,9,15,16,8,20,18,6,1,2,3,11,5,13,14,12] :=
  leaf _ _ rfl (by decide +kernel)

theorem c624 : ¬ SortableIn 20 16 [12,14,13,5,11,3,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c625 c626 c627 c628 c649 c650 c651 c652 c653 c654 c655 c656 c657 c658 c659 c660 c661 c662 c663 c664

theorem c665 : ¬ SortableIn 20 16 [2,12,14,13,5,11,3,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c666 : ¬ SortableIn 20 16 [1,2,12,14,13,5,11,3,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c667 : ¬ SortableIn 20 16 [6,1,2,12,14,13,5,11,3,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c668 : ¬ SortableIn 20 16 [18,6,1,2,12,14,13,5,11,3,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c669 : ¬ SortableIn 20 16 [20,18,6,1,2,12,14,13,5,11,3,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c670 : ¬ SortableIn 20 16 [8,20,18,6,1,2,12,14,13,5,11,3,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c671 : ¬ SortableIn 20 16 [16,8,20,18,6,1,2,12,14,13,5,11,3,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c672 : ¬ SortableIn 20 16 [15,16,8,20,18,6,1,2,12,14,13,5,11,3,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c673 : ¬ SortableIn 20 16 [9,15,16,8,20,18,6,1,2,12,14,13,5,11,3,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c675 : ¬ SortableIn 20 15 [10,9,15,16,8,20,18,6,1,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c676 : ¬ SortableIn 20 15 [9,10,15,16,8,20,18,6,1,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c677 : ¬ SortableIn 20 15 [15,9,10,16,8,20,18,6,1,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c678 : ¬ SortableIn 20 15 [16,15,9,10,8,20,18,6,1,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c679 : ¬ SortableIn 20 15 [8,16,15,9,10,20,18,6,1,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c680 : ¬ SortableIn 20 15 [20,8,16,15,9,10,18,6,1,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c681 : ¬ SortableIn 20 15 [18,20,8,16,15,9,10,6,1,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c682 : ¬ SortableIn 20 15 [6,18,20,8,16,15,9,10,1,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c683 : ¬ SortableIn 20 15 [1,6,18,20,8,16,15,9,10,2,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c684 : ¬ SortableIn 20 15 [2,1,6,18,20,8,16,15,9,10,12,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c685 : ¬ SortableIn 20 15 [12,2,1,6,18,20,8,16,15,9,10,14,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c686 : ¬ SortableIn 20 15 [14,12,2,1,6,18,20,8,16,15,9,10,13,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c687 : ¬ SortableIn 20 15 [13,14,12,2,1,6,18,20,8,16,15,9,10,5,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c688 : ¬ SortableIn 20 15 [5,13,14,12,2,1,6,18,20,8,16,15,9,10,11,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c689 : ¬ SortableIn 20 15 [11,5,13,14,12,2,1,6,18,20,8,16,15,9,10,3,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c690 : ¬ SortableIn 20 15 [3,11,5,13,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c691 : ¬ SortableIn 20 15 [4,3,11,5,13,14,12,2,1,6,18,20,8,16,15,9,10,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c692 : ¬ SortableIn 20 15 [17,4,3,11,5,13,14,12,2,1,6,18,20,8,16,15,9,10,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c693 : ¬ SortableIn 20 15 [7,17,4,3,11,5,13,14,12,2,1,6,18,20,8,16,15,9,10,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c694 : ¬ SortableIn 20 15 [19,7,17,4,3,11,5,13,14,12,2,1,6,18,20,8,16,15,9,10] :=
  leaf _ _ rfl (by decide +kernel)

theorem c674 : ¬ SortableIn 20 16 [10,9,15,16,8,20,18,6,1,2,12,14,13,5,11,3,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c675 c676 c677 c678 c679 c680 c681 c682 c683 c684 c685 c686 c687 c688 c689 c690 c691 c692 c693 c694

theorem c695 : ¬ SortableIn 20 16 [4,10,9,15,16,8,20,18,6,1,2,12,14,13,5,11,3,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c696 : ¬ SortableIn 20 16 [17,4,10,9,15,16,8,20,18,6,1,2,12,14,13,5,11,3,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c697 : ¬ SortableIn 20 16 [7,17,4,10,9,15,16,8,20,18,6,1,2,12,14,13,5,11,3,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c698 : ¬ SortableIn 20 16 [19,7,17,4,10,9,15,16,8,20,18,6,1,2,12,14,13,5,11,3] :=
  leaf _ _ rfl (by decide +kernel)

theorem c618 : ¬ SortableIn 20 17 [3,11,5,13,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c619 c620 c621 c622 c623 c624 c665 c666 c667 c668 c669 c670 c671 c672 c673 c674 c695 c696 c697 c698

theorem c700 : ¬ SortableIn 20 16 [14,3,11,5,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c701 : ¬ SortableIn 20 16 [3,14,11,5,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c702 : ¬ SortableIn 20 16 [11,3,14,5,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c704 : ¬ SortableIn 20 15 [5,11,3,14,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c705 : ¬ SortableIn 20 15 [11,5,3,14,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c706 : ¬ SortableIn 20 15 [3,11,5,14,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c707 : ¬ SortableIn 20 15 [14,3,11,5,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c708 : ¬ SortableIn 20 15 [13,14,3,11,5,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c709 : ¬ SortableIn 20 15 [12,13,14,3,11,5,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c710 : ¬ SortableIn 20 15 [2,12,13,14,3,11,5,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c711 : ¬ SortableIn 20 15 [1,2,12,13,14,3,11,5,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c712 : ¬ SortableIn 20 15 [6,1,2,12,13,14,3,11,5,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c713 : ¬ SortableIn 20 15 [18,6,1,2,12,13,14,3,11,5,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c714 : ¬ SortableIn 20 15 [20,18,6,1,2,12,13,14,3,11,5,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c715 : ¬ SortableIn 20 15 [8,20,18,6,1,2,12,13,14,3,11,5,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c716 : ¬ SortableIn 20 15 [16,8,20,18,6,1,2,12,13,14,3,11,5,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c717 : ¬ SortableIn 20 15 [15,16,8,20,18,6,1,2,12,13,14,3,11,5,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c718 : ¬ SortableIn 20 15 [9,15,16,8,20,18,6,1,2,12,13,14,3,11,5,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c719 : ¬ SortableIn 20 15 [10,9,15,16,8,20,18,6,1,2,12,13,14,3,11,5,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c720 : ¬ SortableIn 20 15 [4,10,9,15,16,8,20,18,6,1,2,12,13,14,3,11,5,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c721 : ¬ SortableIn 20 15 [17,4,10,9,15,16,8,20,18,6,1,2,12,13,14,3,11,5,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c722 : ¬ SortableIn 20 15 [7,17,4,10,9,15,16,8,20,18,6,1,2,12,13,14,3,11,5,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c723 : ¬ SortableIn 20 15 [19,7,17,4,10,9,15,16,8,20,18,6,1,2,12,13,14,3,11,5] :=
  leaf _ _ rfl (by decide +kernel)

theorem c703 : ¬ SortableIn 20 16 [5,11,3,14,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c704 c705 c706 c707 c708 c709 c710 c711 c712 c713 c714 c715 c716 c717 c718 c719 c720 c721 c722 c723

theorem c724 : ¬ SortableIn 20 16 [13,5,11,3,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c725 : ¬ SortableIn 20 16 [12,13,5,11,3,14,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c726 : ¬ SortableIn 20 16 [2,12,13,5,11,3,14,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c727 : ¬ SortableIn 20 16 [1,2,12,13,5,11,3,14,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c728 : ¬ SortableIn 20 16 [6,1,2,12,13,5,11,3,14,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c729 : ¬ SortableIn 20 16 [18,6,1,2,12,13,5,11,3,14,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c730 : ¬ SortableIn 20 16 [20,18,6,1,2,12,13,5,11,3,14,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c731 : ¬ SortableIn 20 16 [8,20,18,6,1,2,12,13,5,11,3,14,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c732 : ¬ SortableIn 20 16 [16,8,20,18,6,1,2,12,13,5,11,3,14,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c733 : ¬ SortableIn 20 16 [15,16,8,20,18,6,1,2,12,13,5,11,3,14,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c734 : ¬ SortableIn 20 16 [9,15,16,8,20,18,6,1,2,12,13,5,11,3,14,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c735 : ¬ SortableIn 20 16 [10,9,15,16,8,20,18,6,1,2,12,13,5,11,3,14,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c736 : ¬ SortableIn 20 16 [4,10,9,15,16,8,20,18,6,1,2,12,13,5,11,3,14,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c737 : ¬ SortableIn 20 16 [17,4,10,9,15,16,8,20,18,6,1,2,12,13,5,11,3,14,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c738 : ¬ SortableIn 20 16 [7,17,4,10,9,15,16,8,20,18,6,1,2,12,13,5,11,3,14,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c739 : ¬ SortableIn 20 16 [19,7,17,4,10,9,15,16,8,20,18,6,1,2,12,13,5,11,3,14] :=
  leaf _ _ rfl (by decide +kernel)

theorem c699 : ¬ SortableIn 20 17 [14,3,11,5,13,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c700 c701 c702 c703 c724 c725 c726 c727 c728 c729 c730 c731 c732 c733 c734 c735 c736 c737 c738 c739

theorem c740 : ¬ SortableIn 20 17 [12,14,3,11,5,13,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c741 : ¬ SortableIn 20 17 [2,12,14,3,11,5,13,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c742 : ¬ SortableIn 20 17 [1,2,12,14,3,11,5,13,6,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c743 : ¬ SortableIn 20 17 [6,1,2,12,14,3,11,5,13,18,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c744 : ¬ SortableIn 20 17 [18,6,1,2,12,14,3,11,5,13,20,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c745 : ¬ SortableIn 20 17 [20,18,6,1,2,12,14,3,11,5,13,8,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c746 : ¬ SortableIn 20 17 [8,20,18,6,1,2,12,14,3,11,5,13,16,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c747 : ¬ SortableIn 20 17 [16,8,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c748 : ¬ SortableIn 20 17 [15,16,8,20,18,6,1,2,12,14,3,11,5,13,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c749 : ¬ SortableIn 20 17 [9,15,16,8,20,18,6,1,2,12,14,3,11,5,13,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c750 : ¬ SortableIn 20 17 [10,9,15,16,8,20,18,6,1,2,12,14,3,11,5,13,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c751 : ¬ SortableIn 20 17 [4,10,9,15,16,8,20,18,6,1,2,12,14,3,11,5,13,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c752 : ¬ SortableIn 20 17 [17,4,10,9,15,16,8,20,18,6,1,2,12,14,3,11,5,13,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c753 : ¬ SortableIn 20 17 [7,17,4,10,9,15,16,8,20,18,6,1,2,12,14,3,11,5,13,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c754 : ¬ SortableIn 20 17 [19,7,17,4,10,9,15,16,8,20,18,6,1,2,12,14,3,11,5,13] :=
  leaf _ _ rfl (by decide +kernel)

theorem c614 : ¬ SortableIn 20 18 [13,5,11,3,14,12,2,1,6,18,20,8,16,15,9,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c615 c616 c617 c618 c699 c740 c741 c742 c743 c744 c745 c746 c747 c748 c749 c750 c751 c752 c753 c754

theorem c755 : ¬ SortableIn 20 18 [15,13,5,11,3,14,12,2,1,6,18,20,8,16,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c756 : ¬ SortableIn 20 18 [9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c757 : ¬ SortableIn 20 18 [10,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c759 : ¬ SortableIn 20 17 [4,10,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c760 : ¬ SortableIn 20 17 [10,4,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c761 : ¬ SortableIn 20 17 [9,10,4,15,13,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c762 : ¬ SortableIn 20 17 [15,9,10,4,13,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c764 : ¬ SortableIn 20 16 [13,15,9,10,4,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c765 : ¬ SortableIn 20 16 [15,13,9,10,4,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c766 : ¬ SortableIn 20 16 [9,15,13,10,4,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c767 : ¬ SortableIn 20 16 [10,9,15,13,4,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c768 : ¬ SortableIn 20 16 [4,10,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c769 : ¬ SortableIn 20 16 [5,4,10,9,15,13,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c770 : ¬ SortableIn 20 16 [11,5,4,10,9,15,13,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c772 : ¬ SortableIn 20 15 [3,11,5,4,10,9,15,13,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c773 : ¬ SortableIn 20 15 [11,3,5,4,10,9,15,13,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c774 : ¬ SortableIn 20 15 [5,11,3,4,10,9,15,13,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c775 : ¬ SortableIn 20 15 [4,5,11,3,10,9,15,13,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c776 : ¬ SortableIn 20 15 [10,4,5,11,3,9,15,13,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c777 : ¬ SortableIn 20 15 [9,10,4,5,11,3,15,13,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c778 : ¬ SortableIn 20 15 [15,9,10,4,5,11,3,13,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c779 : ¬ SortableIn 20 15 [13,15,9,10,4,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c780 : ¬ SortableIn 20 15 [14,13,15,9,10,4,5,11,3,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c781 : ¬ SortableIn 20 15 [12,14,13,15,9,10,4,5,11,3,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c782 : ¬ SortableIn 20 15 [2,12,14,13,15,9,10,4,5,11,3,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c783 : ¬ SortableIn 20 15 [1,2,12,14,13,15,9,10,4,5,11,3,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c784 : ¬ SortableIn 20 15 [6,1,2,12,14,13,15,9,10,4,5,11,3,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c785 : ¬ SortableIn 20 15 [18,6,1,2,12,14,13,15,9,10,4,5,11,3,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c786 : ¬ SortableIn 20 15 [20,18,6,1,2,12,14,13,15,9,10,4,5,11,3,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c787 : ¬ SortableIn 20 15 [8,20,18,6,1,2,12,14,13,15,9,10,4,5,11,3,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c788 : ¬ SortableIn 20 15 [16,8,20,18,6,1,2,12,14,13,15,9,10,4,5,11,3,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c789 : ¬ SortableIn 20 15 [17,16,8,20,18,6,1,2,12,14,13,15,9,10,4,5,11,3,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c790 : ¬ SortableIn 20 15 [7,17,16,8,20,18,6,1,2,12,14,13,15,9,10,4,5,11,3,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c791 : ¬ SortableIn 20 15 [19,7,17,16,8,20,18,6,1,2,12,14,13,15,9,10,4,5,11,3] :=
  leaf _ _ rfl (by decide +kernel)

theorem c771 : ¬ SortableIn 20 16 [3,11,5,4,10,9,15,13,14,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c772 c773 c774 c775 c776 c777 c778 c779 c780 c781 c782 c783 c784 c785 c786 c787 c788 c789 c790 c791

theorem c793 : ¬ SortableIn 20 15 [14,3,11,5,4,10,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c794 : ¬ SortableIn 20 15 [3,14,11,5,4,10,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c795 : ¬ SortableIn 20 15 [11,3,14,5,4,10,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c796 : ¬ SortableIn 20 15 [5,11,3,14,4,10,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c797 : ¬ SortableIn 20 15 [4,5,11,3,14,10,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c798 : ¬ SortableIn 20 15 [10,4,5,11,3,14,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c800 : ¬ SortableIn 20 14 [9,10,4,5,11,3,14,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c801 : ¬ SortableIn 20 14 [10,9,4,5,11,3,14,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c802 : ¬ SortableIn 20 14 [4,10,9,5,11,3,14,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c803 : ¬ SortableIn 20 14 [5,4,10,9,11,3,14,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c804 : ¬ SortableIn 20 14 [11,5,4,10,9,3,14,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c805 : ¬ SortableIn 20 14 [3,11,5,4,10,9,14,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c806 : ¬ SortableIn 20 14 [14,3,11,5,4,10,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c807 : ¬ SortableIn 20 14 [15,14,3,11,5,4,10,9,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c808 : ¬ SortableIn 20 14 [13,15,14,3,11,5,4,10,9,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c809 : ¬ SortableIn 20 14 [12,13,15,14,3,11,5,4,10,9,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c810 : ¬ SortableIn 20 14 [2,12,13,15,14,3,11,5,4,10,9,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c811 : ¬ SortableIn 20 14 [1,2,12,13,15,14,3,11,5,4,10,9,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c812 : ¬ SortableIn 20 14 [6,1,2,12,13,15,14,3,11,5,4,10,9,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c813 : ¬ SortableIn 20 14 [18,6,1,2,12,13,15,14,3,11,5,4,10,9,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c815 : ¬ SortableIn 20 13 [20,18,6,1,2,12,13,15,14,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c816 : ¬ SortableIn 20 13 [18,20,6,1,2,12,13,15,14,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c817 : ¬ SortableIn 20 13 [6,18,20,1,2,12,13,15,14,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c818 : ¬ SortableIn 20 13 [1,6,18,20,2,12,13,15,14,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c819 : ¬ SortableIn 20 13 [2,1,6,18,20,12,13,15,14,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c820 : ¬ SortableIn 20 13 [12,2,1,6,18,20,13,15,14,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c821 : ¬ SortableIn 20 13 [13,12,2,1,6,18,20,15,14,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c822 : ¬ SortableIn 20 13 [15,13,12,2,1,6,18,20,14,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c823 : ¬ SortableIn 20 13 [14,15,13,12,2,1,6,18,20,3,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c824 : ¬ SortableIn 20 13 [3,14,15,13,12,2,1,6,18,20,11,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c825 : ¬ SortableIn 20 13 [11,3,14,15,13,12,2,1,6,18,20,5,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c826 : ¬ SortableIn 20 13 [5,11,3,14,15,13,12,2,1,6,18,20,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c827 : ¬ SortableIn 20 13 [4,5,11,3,14,15,13,12,2,1,6,18,20,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c828 : ¬ SortableIn 20 13 [10,4,5,11,3,14,15,13,12,2,1,6,18,20,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c829 : ¬ SortableIn 20 13 [9,10,4,5,11,3,14,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c830 : ¬ SortableIn 20 13 [8,9,10,4,5,11,3,14,15,13,12,2,1,6,18,20,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c831 : ¬ SortableIn 20 13 [16,8,9,10,4,5,11,3,14,15,13,12,2,1,6,18,20,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c832 : ¬ SortableIn 20 13 [17,16,8,9,10,4,5,11,3,14,15,13,12,2,1,6,18,20,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c833 : ¬ SortableIn 20 13 [7,17,16,8,9,10,4,5,11,3,14,15,13,12,2,1,6,18,20,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c834 : ¬ SortableIn 20 13 [19,7,17,16,8,9,10,4,5,11,3,14,15,13,12,2,1,6,18,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c814 : ¬ SortableIn 20 14 [20,18,6,1,2,12,13,15,14,3,11,5,4,10,9,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c815 c816 c817 c818 c819 c820 c821 c822 c823 c824 c825 c826 c827 c828 c829 c830 c831 c832 c833 c834

theorem c835 : ¬ SortableIn 20 14 [8,20,18,6,1,2,12,13,15,14,3,11,5,4,10,9,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c836 : ¬ SortableIn 20 14 [16,8,20,18,6,1,2,12,13,15,14,3,11,5,4,10,9,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c837 : ¬ SortableIn 20 14 [17,16,8,20,18,6,1,2,12,13,15,14,3,11,5,4,10,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c838 : ¬ SortableIn 20 14 [7,17,16,8,20,18,6,1,2,12,13,15,14,3,11,5,4,10,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c839 : ¬ SortableIn 20 14 [19,7,17,16,8,20,18,6,1,2,12,13,15,14,3,11,5,4,10,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c799 : ¬ SortableIn 20 15 [9,10,4,5,11,3,14,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c800 c801 c802 c803 c804 c805 c806 c807 c808 c809 c810 c811 c812 c813 c814 c835 c836 c837 c838 c839

theorem c841 : ¬ SortableIn 20 14 [15,9,10,4,5,11,3,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c842 : ¬ SortableIn 20 14 [9,15,10,4,5,11,3,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c843 : ¬ SortableIn 20 14 [10,9,15,4,5,11,3,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c844 : ¬ SortableIn 20 14 [4,10,9,15,5,11,3,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c845 : ¬ SortableIn 20 14 [5,4,10,9,15,11,3,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c846 : ¬ SortableIn 20 14 [11,5,4,10,9,15,3,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c847 : ¬ SortableIn 20 14 [3,11,5,4,10,9,15,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c848 : ¬ SortableIn 20 14 [14,3,11,5,4,10,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c849 : ¬ SortableIn 20 14 [13,14,3,11,5,4,10,9,15,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c850 : ¬ SortableIn 20 14 [12,13,14,3,11,5,4,10,9,15,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c851 : ¬ SortableIn 20 14 [2,12,13,14,3,11,5,4,10,9,15,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c852 : ¬ SortableIn 20 14 [1,2,12,13,14,3,11,5,4,10,9,15,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c853 : ¬ SortableIn 20 14 [6,1,2,12,13,14,3,11,5,4,10,9,15,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c854 : ¬ SortableIn 20 14 [18,6,1,2,12,13,14,3,11,5,4,10,9,15,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c855 : ¬ SortableIn 20 14 [20,18,6,1,2,12,13,14,3,11,5,4,10,9,15,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c857 : ¬ SortableIn 20 13 [8,20,18,6,1,2,12,13,14,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c858 : ¬ SortableIn 20 13 [20,8,18,6,1,2,12,13,14,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c859 : ¬ SortableIn 20 13 [18,20,8,6,1,2,12,13,14,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c860 : ¬ SortableIn 20 13 [6,18,20,8,1,2,12,13,14,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c861 : ¬ SortableIn 20 13 [1,6,18,20,8,2,12,13,14,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c862 : ¬ SortableIn 20 13 [2,1,6,18,20,8,12,13,14,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c863 : ¬ SortableIn 20 13 [12,2,1,6,18,20,8,13,14,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c864 : ¬ SortableIn 20 13 [13,12,2,1,6,18,20,8,14,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c865 : ¬ SortableIn 20 13 [14,13,12,2,1,6,18,20,8,3,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c866 : ¬ SortableIn 20 13 [3,14,13,12,2,1,6,18,20,8,11,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c867 : ¬ SortableIn 20 13 [11,3,14,13,12,2,1,6,18,20,8,5,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c868 : ¬ SortableIn 20 13 [5,11,3,14,13,12,2,1,6,18,20,8,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c869 : ¬ SortableIn 20 13 [4,5,11,3,14,13,12,2,1,6,18,20,8,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c870 : ¬ SortableIn 20 13 [10,4,5,11,3,14,13,12,2,1,6,18,20,8,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c871 : ¬ SortableIn 20 13 [9,10,4,5,11,3,14,13,12,2,1,6,18,20,8,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c872 : ¬ SortableIn 20 13 [15,9,10,4,5,11,3,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c873 : ¬ SortableIn 20 13 [16,15,9,10,4,5,11,3,14,13,12,2,1,6,18,20,8,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c874 : ¬ SortableIn 20 13 [17,16,15,9,10,4,5,11,3,14,13,12,2,1,6,18,20,8,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c875 : ¬ SortableIn 20 13 [7,17,16,15,9,10,4,5,11,3,14,13,12,2,1,6,18,20,8,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c876 : ¬ SortableIn 20 13 [19,7,17,16,15,9,10,4,5,11,3,14,13,12,2,1,6,18,20,8] :=
  leaf _ _ rfl (by decide +kernel)

theorem c856 : ¬ SortableIn 20 14 [8,20,18,6,1,2,12,13,14,3,11,5,4,10,9,15,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c857 c858 c859 c860 c861 c862 c863 c864 c865 c866 c867 c868 c869 c870 c871 c872 c873 c874 c875 c876

theorem c877 : ¬ SortableIn 20 14 [16,8,20,18,6,1,2,12,13,14,3,11,5,4,10,9,15,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c878 : ¬ SortableIn 20 14 [17,16,8,20,18,6,1,2,12,13,14,3,11,5,4,10,9,15,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c879 : ¬ SortableIn 20 14 [7,17,16,8,20,18,6,1,2,12,13,14,3,11,5,4,10,9,15,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c880 : ¬ SortableIn 20 14 [19,7,17,16,8,20,18,6,1,2,12,13,14,3,11,5,4,10,9,15] :=
  leaf _ _ rfl (by decide +kernel)

theorem c840 : ¬ SortableIn 20 15 [15,9,10,4,5,11,3,14,13,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c841 c842 c843 c844 c845 c846 c847 c848 c849 c850 c851 c852 c853 c854 c855 c856 c877 c878 c879 c880

theorem c881 : ¬ SortableIn 20 15 [13,15,9,10,4,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c882 : ¬ SortableIn 20 15 [12,13,15,9,10,4,5,11,3,14,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c883 : ¬ SortableIn 20 15 [2,12,13,15,9,10,4,5,11,3,14,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c884 : ¬ SortableIn 20 15 [1,2,12,13,15,9,10,4,5,11,3,14,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c885 : ¬ SortableIn 20 15 [6,1,2,12,13,15,9,10,4,5,11,3,14,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c886 : ¬ SortableIn 20 15 [18,6,1,2,12,13,15,9,10,4,5,11,3,14,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c887 : ¬ SortableIn 20 15 [20,18,6,1,2,12,13,15,9,10,4,5,11,3,14,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c888 : ¬ SortableIn 20 15 [8,20,18,6,1,2,12,13,15,9,10,4,5,11,3,14,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c889 : ¬ SortableIn 20 15 [16,8,20,18,6,1,2,12,13,15,9,10,4,5,11,3,14,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c890 : ¬ SortableIn 20 15 [17,16,8,20,18,6,1,2,12,13,15,9,10,4,5,11,3,14,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c891 : ¬ SortableIn 20 15 [7,17,16,8,20,18,6,1,2,12,13,15,9,10,4,5,11,3,14,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c892 : ¬ SortableIn 20 15 [19,7,17,16,8,20,18,6,1,2,12,13,15,9,10,4,5,11,3,14] :=
  leaf _ _ rfl (by decide +kernel)

theorem c792 : ¬ SortableIn 20 16 [14,3,11,5,4,10,9,15,13,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c793 c794 c795 c796 c797 c798 c799 c840 c881 c882 c883 c884 c885 c886 c887 c888 c889 c890 c891 c892

theorem c893 : ¬ SortableIn 20 16 [12,14,3,11,5,4,10,9,15,13,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c894 : ¬ SortableIn 20 16 [2,12,14,3,11,5,4,10,9,15,13,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c895 : ¬ SortableIn 20 16 [1,2,12,14,3,11,5,4,10,9,15,13,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c896 : ¬ SortableIn 20 16 [6,1,2,12,14,3,11,5,4,10,9,15,13,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c897 : ¬ SortableIn 20 16 [18,6,1,2,12,14,3,11,5,4,10,9,15,13,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c898 : ¬ SortableIn 20 16 [20,18,6,1,2,12,14,3,11,5,4,10,9,15,13,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c899 : ¬ SortableIn 20 16 [8,20,18,6,1,2,12,14,3,11,5,4,10,9,15,13,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c900 : ¬ SortableIn 20 16 [16,8,20,18,6,1,2,12,14,3,11,5,4,10,9,15,13,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c901 : ¬ SortableIn 20 16 [17,16,8,20,18,6,1,2,12,14,3,11,5,4,10,9,15,13,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c902 : ¬ SortableIn 20 16 [7,17,16,8,20,18,6,1,2,12,14,3,11,5,4,10,9,15,13,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c903 : ¬ SortableIn 20 16 [19,7,17,16,8,20,18,6,1,2,12,14,3,11,5,4,10,9,15,13] :=
  leaf _ _ rfl (by decide +kernel)

theorem c763 : ¬ SortableIn 20 17 [13,15,9,10,4,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c764 c765 c766 c767 c768 c769 c770 c771 c792 c893 c894 c895 c896 c897 c898 c899 c900 c901 c902 c903

theorem c904 : ¬ SortableIn 20 17 [5,13,15,9,10,4,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c906 : ¬ SortableIn 20 16 [11,5,13,15,9,10,4,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c907 : ¬ SortableIn 20 16 [5,11,13,15,9,10,4,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c908 : ¬ SortableIn 20 16 [13,5,11,15,9,10,4,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c909 : ¬ SortableIn 20 16 [15,13,5,11,9,10,4,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c910 : ¬ SortableIn 20 16 [9,15,13,5,11,10,4,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c911 : ¬ SortableIn 20 16 [10,9,15,13,5,11,4,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c912 : ¬ SortableIn 20 16 [4,10,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c913 : ¬ SortableIn 20 16 [3,4,10,9,15,13,5,11,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c915 : ¬ SortableIn 20 15 [14,3,4,10,9,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c916 : ¬ SortableIn 20 15 [3,14,4,10,9,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c917 : ¬ SortableIn 20 15 [4,3,14,10,9,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c918 : ¬ SortableIn 20 15 [10,4,3,14,9,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c920 : ¬ SortableIn 20 14 [9,10,4,3,14,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c921 : ¬ SortableIn 20 14 [10,9,4,3,14,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c922 : ¬ SortableIn 20 14 [4,10,9,3,14,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c923 : ¬ SortableIn 20 14 [3,4,10,9,14,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c924 : ¬ SortableIn 20 14 [14,3,4,10,9,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c925 : ¬ SortableIn 20 14 [15,14,3,4,10,9,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c926 : ¬ SortableIn 20 14 [13,15,14,3,4,10,9,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c927 : ¬ SortableIn 20 14 [5,13,15,14,3,4,10,9,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c928 : ¬ SortableIn 20 14 [11,5,13,15,14,3,4,10,9,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c929 : ¬ SortableIn 20 14 [12,11,5,13,15,14,3,4,10,9,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c930 : ¬ SortableIn 20 14 [2,12,11,5,13,15,14,3,4,10,9,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c931 : ¬ SortableIn 20 14 [1,2,12,11,5,13,15,14,3,4,10,9,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c932 : ¬ SortableIn 20 14 [6,1,2,12,11,5,13,15,14,3,4,10,9,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c933 : ¬ SortableIn 20 14 [18,6,1,2,12,11,5,13,15,14,3,4,10,9,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c935 : ¬ SortableIn 20 13 [20,18,6,1,2,12,11,5,13,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c936 : ¬ SortableIn 20 13 [18,20,6,1,2,12,11,5,13,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c937 : ¬ SortableIn 20 13 [6,18,20,1,2,12,11,5,13,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c938 : ¬ SortableIn 20 13 [1,6,18,20,2,12,11,5,13,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c939 : ¬ SortableIn 20 13 [2,1,6,18,20,12,11,5,13,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c940 : ¬ SortableIn 20 13 [12,2,1,6,18,20,11,5,13,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c941 : ¬ SortableIn 20 13 [11,12,2,1,6,18,20,5,13,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c942 : ¬ SortableIn 20 13 [5,11,12,2,1,6,18,20,13,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c943 : ¬ SortableIn 20 13 [13,5,11,12,2,1,6,18,20,15,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c944 : ¬ SortableIn 20 13 [15,13,5,11,12,2,1,6,18,20,14,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c945 : ¬ SortableIn 20 13 [14,15,13,5,11,12,2,1,6,18,20,3,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c946 : ¬ SortableIn 20 13 [3,14,15,13,5,11,12,2,1,6,18,20,4,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c947 : ¬ SortableIn 20 13 [4,3,14,15,13,5,11,12,2,1,6,18,20,10,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c948 : ¬ SortableIn 20 13 [10,4,3,14,15,13,5,11,12,2,1,6,18,20,9,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c949 : ¬ SortableIn 20 13 [9,10,4,3,14,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c950 : ¬ SortableIn 20 13 [8,9,10,4,3,14,15,13,5,11,12,2,1,6,18,20,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c951 : ¬ SortableIn 20 13 [16,8,9,10,4,3,14,15,13,5,11,12,2,1,6,18,20,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c952 : ¬ SortableIn 20 13 [17,16,8,9,10,4,3,14,15,13,5,11,12,2,1,6,18,20,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c953 : ¬ SortableIn 20 13 [7,17,16,8,9,10,4,3,14,15,13,5,11,12,2,1,6,18,20,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c954 : ¬ SortableIn 20 13 [19,7,17,16,8,9,10,4,3,14,15,13,5,11,12,2,1,6,18,20] :=
  leaf _ _ rfl (by decide +kernel)

theorem c934 : ¬ SortableIn 20 14 [20,18,6,1,2,12,11,5,13,15,14,3,4,10,9,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c935 c936 c937 c938 c939 c940 c941 c942 c943 c944 c945 c946 c947 c948 c949 c950 c951 c952 c953 c954

theorem c955 : ¬ SortableIn 20 14 [8,20,18,6,1,2,12,11,5,13,15,14,3,4,10,9,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c956 : ¬ SortableIn 20 14 [16,8,20,18,6,1,2,12,11,5,13,15,14,3,4,10,9,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c957 : ¬ SortableIn 20 14 [17,16,8,20,18,6,1,2,12,11,5,13,15,14,3,4,10,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c958 : ¬ SortableIn 20 14 [7,17,16,8,20,18,6,1,2,12,11,5,13,15,14,3,4,10,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c959 : ¬ SortableIn 20 14 [19,7,17,16,8,20,18,6,1,2,12,11,5,13,15,14,3,4,10,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c919 : ¬ SortableIn 20 15 [9,10,4,3,14,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c920 c921 c922 c923 c924 c925 c926 c927 c928 c929 c930 c931 c932 c933 c934 c955 c956 c957 c958 c959

theorem c961 : ¬ SortableIn 20 14 [15,9,10,4,3,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c962 : ¬ SortableIn 20 14 [9,15,10,4,3,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c963 : ¬ SortableIn 20 14 [10,9,15,4,3,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c964 : ¬ SortableIn 20 14 [4,10,9,15,3,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c966 : ¬ SortableIn 20 13 [3,4,10,9,15,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c967 : ¬ SortableIn 20 13 [4,3,10,9,15,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c968 : ¬ SortableIn 20 13 [10,4,3,9,15,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c969 : ¬ SortableIn 20 13 [9,10,4,3,15,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c970 : ¬ SortableIn 20 13 [15,9,10,4,3,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c971 : ¬ SortableIn 20 13 [14,15,9,10,4,3,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c972 : ¬ SortableIn 20 13 [13,14,15,9,10,4,3,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c973 : ¬ SortableIn 20 13 [5,13,14,15,9,10,4,3,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c974 : ¬ SortableIn 20 13 [11,5,13,14,15,9,10,4,3,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c975 : ¬ SortableIn 20 13 [12,11,5,13,14,15,9,10,4,3,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c976 : ¬ SortableIn 20 13 [2,12,11,5,13,14,15,9,10,4,3,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c977 : ¬ SortableIn 20 13 [1,2,12,11,5,13,14,15,9,10,4,3,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c978 : ¬ SortableIn 20 13 [6,1,2,12,11,5,13,14,15,9,10,4,3,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c979 : ¬ SortableIn 20 13 [18,6,1,2,12,11,5,13,14,15,9,10,4,3,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c980 : ¬ SortableIn 20 13 [20,18,6,1,2,12,11,5,13,14,15,9,10,4,3,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c981 : ¬ SortableIn 20 13 [8,20,18,6,1,2,12,11,5,13,14,15,9,10,4,3,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c982 : ¬ SortableIn 20 13 [16,8,20,18,6,1,2,12,11,5,13,14,15,9,10,4,3,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c983 : ¬ SortableIn 20 13 [17,16,8,20,18,6,1,2,12,11,5,13,14,15,9,10,4,3,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c984 : ¬ SortableIn 20 13 [7,17,16,8,20,18,6,1,2,12,11,5,13,14,15,9,10,4,3,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c985 : ¬ SortableIn 20 13 [19,7,17,16,8,20,18,6,1,2,12,11,5,13,14,15,9,10,4,3] :=
  leaf _ _ rfl (by decide +kernel)

theorem c965 : ¬ SortableIn 20 14 [3,4,10,9,15,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c966 c967 c968 c969 c970 c971 c972 c973 c974 c975 c976 c977 c978 c979 c980 c981 c982 c983 c984 c985

theorem c986 : ¬ SortableIn 20 14 [14,3,4,10,9,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c987 : ¬ SortableIn 20 14 [13,14,3,4,10,9,15,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c988 : ¬ SortableIn 20 14 [5,13,14,3,4,10,9,15,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c989 : ¬ SortableIn 20 14 [11,5,13,14,3,4,10,9,15,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c990 : ¬ SortableIn 20 14 [12,11,5,13,14,3,4,10,9,15,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c991 : ¬ SortableIn 20 14 [2,12,11,5,13,14,3,4,10,9,15,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c992 : ¬ SortableIn 20 14 [1,2,12,11,5,13,14,3,4,10,9,15,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c993 : ¬ SortableIn 20 14 [6,1,2,12,11,5,13,14,3,4,10,9,15,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c994 : ¬ SortableIn 20 14 [18,6,1,2,12,11,5,13,14,3,4,10,9,15,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c995 : ¬ SortableIn 20 14 [20,18,6,1,2,12,11,5,13,14,3,4,10,9,15,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c996 : ¬ SortableIn 20 14 [8,20,18,6,1,2,12,11,5,13,14,3,4,10,9,15,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c997 : ¬ SortableIn 20 14 [16,8,20,18,6,1,2,12,11,5,13,14,3,4,10,9,15,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c998 : ¬ SortableIn 20 14 [17,16,8,20,18,6,1,2,12,11,5,13,14,3,4,10,9,15,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c999 : ¬ SortableIn 20 14 [7,17,16,8,20,18,6,1,2,12,11,5,13,14,3,4,10,9,15,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1000 : ¬ SortableIn 20 14 [19,7,17,16,8,20,18,6,1,2,12,11,5,13,14,3,4,10,9,15] :=
  leaf _ _ rfl (by decide +kernel)

theorem c960 : ¬ SortableIn 20 15 [15,9,10,4,3,14,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c961 c962 c963 c964 c965 c986 c987 c988 c989 c990 c991 c992 c993 c994 c995 c996 c997 c998 c999 c1000

theorem c1001 : ¬ SortableIn 20 15 [13,15,9,10,4,3,14,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1002 : ¬ SortableIn 20 15 [5,13,15,9,10,4,3,14,11,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1003 : ¬ SortableIn 20 15 [11,5,13,15,9,10,4,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1004 : ¬ SortableIn 20 15 [12,11,5,13,15,9,10,4,3,14,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1005 : ¬ SortableIn 20 15 [2,12,11,5,13,15,9,10,4,3,14,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1006 : ¬ SortableIn 20 15 [1,2,12,11,5,13,15,9,10,4,3,14,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1007 : ¬ SortableIn 20 15 [6,1,2,12,11,5,13,15,9,10,4,3,14,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1008 : ¬ SortableIn 20 15 [18,6,1,2,12,11,5,13,15,9,10,4,3,14,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1009 : ¬ SortableIn 20 15 [20,18,6,1,2,12,11,5,13,15,9,10,4,3,14,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1010 : ¬ SortableIn 20 15 [8,20,18,6,1,2,12,11,5,13,15,9,10,4,3,14,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1011 : ¬ SortableIn 20 15 [16,8,20,18,6,1,2,12,11,5,13,15,9,10,4,3,14,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1012 : ¬ SortableIn 20 15 [17,16,8,20,18,6,1,2,12,11,5,13,15,9,10,4,3,14,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1013 : ¬ SortableIn 20 15 [7,17,16,8,20,18,6,1,2,12,11,5,13,15,9,10,4,3,14,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1014 : ¬ SortableIn 20 15 [19,7,17,16,8,20,18,6,1,2,12,11,5,13,15,9,10,4,3,14] :=
  leaf _ _ rfl (by decide +kernel)

theorem c914 : ¬ SortableIn 20 16 [14,3,4,10,9,15,13,5,11,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c915 c916 c917 c918 c919 c960 c1001 c1002 c1003 c1004 c1005 c1006 c1007 c1008 c1009 c1010 c1011 c1012 c1013 c1014

theorem c1015 : ¬ SortableIn 20 16 [12,14,3,4,10,9,15,13,5,11,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1016 : ¬ SortableIn 20 16 [2,12,14,3,4,10,9,15,13,5,11,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1017 : ¬ SortableIn 20 16 [1,2,12,14,3,4,10,9,15,13,5,11,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1018 : ¬ SortableIn 20 16 [6,1,2,12,14,3,4,10,9,15,13,5,11,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1019 : ¬ SortableIn 20 16 [18,6,1,2,12,14,3,4,10,9,15,13,5,11,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1020 : ¬ SortableIn 20 16 [20,18,6,1,2,12,14,3,4,10,9,15,13,5,11,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1021 : ¬ SortableIn 20 16 [8,20,18,6,1,2,12,14,3,4,10,9,15,13,5,11,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1022 : ¬ SortableIn 20 16 [16,8,20,18,6,1,2,12,14,3,4,10,9,15,13,5,11,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1023 : ¬ SortableIn 20 16 [17,16,8,20,18,6,1,2,12,14,3,4,10,9,15,13,5,11,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1024 : ¬ SortableIn 20 16 [7,17,16,8,20,18,6,1,2,12,14,3,4,10,9,15,13,5,11,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1025 : ¬ SortableIn 20 16 [19,7,17,16,8,20,18,6,1,2,12,14,3,4,10,9,15,13,5,11] :=
  leaf _ _ rfl (by decide +kernel)

theorem c905 : ¬ SortableIn 20 17 [11,5,13,15,9,10,4,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c906 c907 c908 c909 c910 c911 c912 c913 c914 c1015 c1016 c1017 c1018 c1019 c1020 c1021 c1022 c1023 c1024 c1025

theorem c1026 : ¬ SortableIn 20 17 [3,11,5,13,15,9,10,4,14,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1027 : ¬ SortableIn 20 17 [14,3,11,5,13,15,9,10,4,12,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1028 : ¬ SortableIn 20 17 [12,14,3,11,5,13,15,9,10,4,2,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1029 : ¬ SortableIn 20 17 [2,12,14,3,11,5,13,15,9,10,4,1,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1030 : ¬ SortableIn 20 17 [1,2,12,14,3,11,5,13,15,9,10,4,6,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1031 : ¬ SortableIn 20 17 [6,1,2,12,14,3,11,5,13,15,9,10,4,18,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1032 : ¬ SortableIn 20 17 [18,6,1,2,12,14,3,11,5,13,15,9,10,4,20,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1033 : ¬ SortableIn 20 17 [20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,8,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1034 : ¬ SortableIn 20 17 [8,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,16,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1035 : ¬ SortableIn 20 17 [16,8,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1036 : ¬ SortableIn 20 17 [17,16,8,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1037 : ¬ SortableIn 20 17 [7,17,16,8,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1038 : ¬ SortableIn 20 17 [19,7,17,16,8,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4] :=
  leaf _ _ rfl (by decide +kernel)

theorem c758 : ¬ SortableIn 20 18 [4,10,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c759 c760 c761 c762 c763 c904 c905 c1026 c1027 c1028 c1029 c1030 c1031 c1032 c1033 c1034 c1035 c1036 c1037 c1038

theorem c1039 : ¬ SortableIn 20 18 [17,4,10,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1040 : ¬ SortableIn 20 18 [7,17,4,10,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1041 : ¬ SortableIn 20 18 [19,7,17,4,10,9,15,13,5,11,3,14,12,2,1,6,18,20,8,16] :=
  leaf _ _ rfl (by decide +kernel)

theorem c601 : ¬ SortableIn 20 19 [16,8,20,18,6,1,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c602 c603 c604 c605 c606 c607 c608 c609 c610 c611 c612 c613 c614 c755 c756 c757 c758 c1039 c1040 c1041

theorem c1042 : ¬ SortableIn 20 19 [2,16,8,20,18,6,1,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1043 : ¬ SortableIn 20 19 [12,2,16,8,20,18,6,1,14,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1044 : ¬ SortableIn 20 19 [14,12,2,16,8,20,18,6,1,3,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1045 : ¬ SortableIn 20 19 [3,14,12,2,16,8,20,18,6,1,11,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1046 : ¬ SortableIn 20 19 [11,3,14,12,2,16,8,20,18,6,1,5,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1047 : ¬ SortableIn 20 19 [5,11,3,14,12,2,16,8,20,18,6,1,13,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1048 : ¬ SortableIn 20 19 [13,5,11,3,14,12,2,16,8,20,18,6,1,15,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1049 : ¬ SortableIn 20 19 [15,13,5,11,3,14,12,2,16,8,20,18,6,1,9,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1050 : ¬ SortableIn 20 19 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1051 : ¬ SortableIn 20 19 [10,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1052 : ¬ SortableIn 20 19 [4,10,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1053 : ¬ SortableIn 20 19 [17,4,10,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1054 : ¬ SortableIn 20 19 [7,17,4,10,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1055 : ¬ SortableIn 20 19 [19,7,17,4,10,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1] :=
  leaf _ _ rfl (by decide +kernel)

theorem c595 : ¬ SortableIn 20 20 [1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c596 c597 c598 c599 c600 c601 c1042 c1043 c1044 c1045 c1046 c1047 c1048 c1049 c1050 c1051 c1052 c1053 c1054 c1055

theorem c1057 : ¬ SortableIn 20 19 [10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1058 : ¬ SortableIn 20 19 [1,10,6,18,20,8,16,2,12,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1059 : ¬ SortableIn 20 19 [6,1,10,18,20,8,16,2,12,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1060 : ¬ SortableIn 20 19 [18,6,1,10,20,8,16,2,12,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1061 : ¬ SortableIn 20 19 [20,18,6,1,10,8,16,2,12,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1062 : ¬ SortableIn 20 19 [8,20,18,6,1,10,16,2,12,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1063 : ¬ SortableIn 20 19 [16,8,20,18,6,1,10,2,12,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1064 : ¬ SortableIn 20 19 [2,16,8,20,18,6,1,10,12,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1065 : ¬ SortableIn 20 19 [12,2,16,8,20,18,6,1,10,14,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1066 : ¬ SortableIn 20 19 [14,12,2,16,8,20,18,6,1,10,3,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1067 : ¬ SortableIn 20 19 [3,14,12,2,16,8,20,18,6,1,10,11,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1068 : ¬ SortableIn 20 19 [11,3,14,12,2,16,8,20,18,6,1,10,5,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1069 : ¬ SortableIn 20 19 [5,11,3,14,12,2,16,8,20,18,6,1,10,13,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1070 : ¬ SortableIn 20 19 [13,5,11,3,14,12,2,16,8,20,18,6,1,10,15,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1071 : ¬ SortableIn 20 19 [15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,9,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1072 : ¬ SortableIn 20 19 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1073 : ¬ SortableIn 20 19 [4,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1074 : ¬ SortableIn 20 19 [17,4,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1075 : ¬ SortableIn 20 19 [7,17,4,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1076 : ¬ SortableIn 20 19 [19,7,17,4,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1056 : ¬ SortableIn 20 20 [10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c1057 c1058 c1059 c1060 c1061 c1062 c1063 c1064 c1065 c1066 c1067 c1068 c1069 c1070 c1071 c1072 c1073 c1074 c1075 c1076

theorem c1077 : ¬ SortableIn 20 20 [4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1079 : ¬ SortableIn 20 19 [17,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1080 : ¬ SortableIn 20 19 [4,17,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1081 : ¬ SortableIn 20 19 [10,4,17,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1082 : ¬ SortableIn 20 19 [1,10,4,17,6,18,20,8,16,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1083 : ¬ SortableIn 20 19 [6,1,10,4,17,18,20,8,16,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1084 : ¬ SortableIn 20 19 [18,6,1,10,4,17,20,8,16,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1085 : ¬ SortableIn 20 19 [20,18,6,1,10,4,17,8,16,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1086 : ¬ SortableIn 20 19 [8,20,18,6,1,10,4,17,16,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1087 : ¬ SortableIn 20 19 [16,8,20,18,6,1,10,4,17,2,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1088 : ¬ SortableIn 20 19 [2,16,8,20,18,6,1,10,4,17,12,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1089 : ¬ SortableIn 20 19 [12,2,16,8,20,18,6,1,10,4,17,14,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1090 : ¬ SortableIn 20 19 [14,12,2,16,8,20,18,6,1,10,4,17,3,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1091 : ¬ SortableIn 20 19 [3,14,12,2,16,8,20,18,6,1,10,4,17,11,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1092 : ¬ SortableIn 20 19 [11,3,14,12,2,16,8,20,18,6,1,10,4,17,5,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1093 : ¬ SortableIn 20 19 [5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,13,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1094 : ¬ SortableIn 20 19 [13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,15,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1095 : ¬ SortableIn 20 19 [15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,9,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1096 : ¬ SortableIn 20 19 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1097 : ¬ SortableIn 20 19 [7,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1098 : ¬ SortableIn 20 19 [19,7,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1078 : ¬ SortableIn 20 20 [17,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c1079 c1080 c1081 c1082 c1083 c1084 c1085 c1086 c1087 c1088 c1089 c1090 c1091 c1092 c1093 c1094 c1095 c1096 c1097 c1098

theorem c1100 : ¬ SortableIn 20 19 [7,17,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1101 : ¬ SortableIn 20 19 [17,7,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1102 : ¬ SortableIn 20 19 [4,17,7,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1103 : ¬ SortableIn 20 19 [10,4,17,7,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1104 : ¬ SortableIn 20 19 [1,10,4,17,7,6,18,20,8,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1105 : ¬ SortableIn 20 19 [6,1,10,4,17,7,18,20,8,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1106 : ¬ SortableIn 20 19 [18,6,1,10,4,17,7,20,8,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1107 : ¬ SortableIn 20 19 [20,18,6,1,10,4,17,7,8,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1108 : ¬ SortableIn 20 19 [8,20,18,6,1,10,4,17,7,16,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1109 : ¬ SortableIn 20 19 [16,8,20,18,6,1,10,4,17,7,2,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1110 : ¬ SortableIn 20 19 [2,16,8,20,18,6,1,10,4,17,7,12,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1111 : ¬ SortableIn 20 19 [12,2,16,8,20,18,6,1,10,4,17,7,14,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1112 : ¬ SortableIn 20 19 [14,12,2,16,8,20,18,6,1,10,4,17,7,3,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1113 : ¬ SortableIn 20 19 [3,14,12,2,16,8,20,18,6,1,10,4,17,7,11,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1114 : ¬ SortableIn 20 19 [11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,5,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1115 : ¬ SortableIn 20 19 [5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,13,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1116 : ¬ SortableIn 20 19 [13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,15,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1117 : ¬ SortableIn 20 19 [15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,9,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1118 : ¬ SortableIn 20 19 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1119 : ¬ SortableIn 20 19 [19,9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1099 : ¬ SortableIn 20 20 [7,17,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9,19] :=
  not_sortable_succ20 _ _ (by decide)
    c1100 c1101 c1102 c1103 c1104 c1105 c1106 c1107 c1108 c1109 c1110 c1111 c1112 c1113 c1114 c1115 c1116 c1117 c1118 c1119

theorem c1121 : ¬ SortableIn 20 19 [19,7,17,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1122 : ¬ SortableIn 20 19 [7,19,17,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1123 : ¬ SortableIn 20 19 [17,7,19,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1124 : ¬ SortableIn 20 19 [4,17,7,19,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1125 : ¬ SortableIn 20 19 [10,4,17,7,19,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1126 : ¬ SortableIn 20 19 [1,10,4,17,7,19,6,18,20,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1127 : ¬ SortableIn 20 19 [6,1,10,4,17,7,19,18,20,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1128 : ¬ SortableIn 20 19 [18,6,1,10,4,17,7,19,20,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1129 : ¬ SortableIn 20 19 [20,18,6,1,10,4,17,7,19,8,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1130 : ¬ SortableIn 20 19 [8,20,18,6,1,10,4,17,7,19,16,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1131 : ¬ SortableIn 20 19 [16,8,20,18,6,1,10,4,17,7,19,2,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1132 : ¬ SortableIn 20 19 [2,16,8,20,18,6,1,10,4,17,7,19,12,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1133 : ¬ SortableIn 20 19 [12,2,16,8,20,18,6,1,10,4,17,7,19,14,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1134 : ¬ SortableIn 20 19 [14,12,2,16,8,20,18,6,1,10,4,17,7,19,3,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1135 : ¬ SortableIn 20 19 [3,14,12,2,16,8,20,18,6,1,10,4,17,7,19,11,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1136 : ¬ SortableIn 20 19 [11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19,5,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1137 : ¬ SortableIn 20 19 [5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19,13,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1138 : ¬ SortableIn 20 19 [13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19,15,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1139 : ¬ SortableIn 20 19 [15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19,9] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1140 : ¬ SortableIn 20 19 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  leaf _ _ rfl (by decide +kernel)

theorem c1120 : ¬ SortableIn 20 20 [19,7,17,4,10,1,6,18,20,8,16,2,12,14,3,11,5,13,15,9] :=
  not_sortable_succ20 _ _ (by decide)
    c1121 c1122 c1123 c1124 c1125 c1126 c1127 c1128 c1129 c1130 c1131 c1132 c1133 c1134 c1135 c1136 c1137 c1138 c1139 c1140

theorem c0 : ¬ SortableIn 20 21 [9,15,13,5,11,3,14,12,2,16,8,20,18,6,1,10,4,17,7,19] :=
  not_sortable_succ20 _ _ (by decide)
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c531 c552 c593 c594 c595 c1056 c1077 c1078 c1099 c1120

theorem s0_hard : ¬ SortableIn 20 21 s0 := c0

end PancakeLowerProof

theorem BR.solution : Boundless.Problems.Curated.PancakeNumberTwenty.Lower := fun h =>
  PancakeLowerProof.s0_hard (h PancakeLowerProof.s0 PancakeLowerProof.s0_stack)
