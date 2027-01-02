import Boundless.Problems.Curated.TightnessOfTheCubicUpperBoundOnMaximalRepe
import Lean
import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

-- === Words.lean ===

namespace Cubic
open DriveCurated.Batch271.DB1105
open List
abbrev Word := List Nat
abbrev powW := repeatList

theorem pow_add (r s : Nat) (w : Word) : powW (r+s) w = powW r w ++ powW s w := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih => simp only [Nat.succ_add, repeatList, ih, List.append_assoc]

theorem pow_len (r : Nat) (w : Word) : (powW r w).length = r * w.length := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih => simp [repeatList, ih, Nat.succ_mul, Nat.add_comm]

theorem pow_count (r : Nat) (w : Word) (a : Nat) : (powW r w).count a = r * w.count a := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih => simp [repeatList, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_pow {r : Nat} {w : Word} {a : Nat} (h : a ∈ powW r w) : a ∈ w := by
  induction r with
  | zero => simp [repeatList] at h
  | succ r ih =>
    rcases List.mem_append.mp h with hm | hm
    · exact hm
    · exact ih hm

theorem pow_prefix {r s : Nat} (h : r ≤ s) (w : Word) : powW r w <+: powW s w := by
  refine ⟨powW (s-r) w, ?_⟩
  rw [← pow_add, Nat.add_sub_of_le h]

theorem pow_suffix {r s : Nat} (h : r ≤ s) (w : Word) : powW r w <:+ powW s w := by
  refine ⟨powW (s-r) w, ?_⟩
  rw [← pow_add, Nat.sub_add_cancel h]

theorem infix_count {p w : Word} (h : p <:+: w) (a : Nat) : p.count a ≤ w.count a := by
  obtain ⟨l, r, hr⟩ := h
  rw [← hr, List.count_append, List.count_append]
  omega

theorem infix_avoid_split {p l r : Word} {a : Nat} (hn : p ≠ []) (ha : a ∉ p)
    (hf : p <:+: l ++ [a] ++ r) : p <:+: l ∨ p <:+: r := by
  rw [List.infix_iff_getElem?] at hf
  obtain ⟨k, hk, hget⟩ := hf
  by_cases hleft : k+p.length ≤ l.length
  · left
    apply List.infix_iff_getElem?.2
    refine ⟨k, by omega, fun i hi => ?_⟩
    have h := hget i hi
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega)] at h
    exact h
  · by_cases hright : l.length < k
    · right
      apply List.infix_iff_getElem?.2
      refine ⟨k-(l.length+1), by simp at hk; omega, fun i hi => ?_⟩
      have h := hget i hi
      rw [List.getElem?_append_right (by simp; omega)] at h
      have heq : i+k-(l++[a]).length = i+(k-(l.length+1)) := by simp; omega
      rwa [heq] at h
    · have hi : l.length-k < p.length := by omega
      have h := hget (l.length-k) hi
      have heq : l.length-k+k = l.length := by omega
      rw [heq, List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)] at h
      simp at h
      exact False.elim (ha (h ▸ List.getElem_mem hi))

-- A factor avoiding the separator is confined to one gap of repeated blocks.
theorem avoid_pow_gap (k : Nat) (l : Word) (a : Nat) {p : Word}
    (hn : p ≠ []) (ha : a ∉ p) (hf : p <:+: powW k (l ++ [a] ++ l)) : p <:+: l ++ l := by
  -- prove the stronger assertion for words with an initial l followed by k copies
  have general : ∀ k : Nat, p <:+: l ++ powW k (l ++ [a] ++ l) → p <:+: l ++ l := by
    intro k
    induction k with
    | zero =>
      intro h
      simp [repeatList] at h
      exact h.trans (List.prefix_append l l).isInfix
    | succ k ih =>
      intro h
      have h' : p <:+: (l++l) ++ [a] ++ (l ++ powW k (l++[a]++l)) := by
        simpa only [repeatList, List.append_assoc] using h
      rcases infix_avoid_split hn ha h' with h0 | h1
      · exact h0
      · exact ih h1
  exact general k (hf.trans (List.suffix_append l _).isInfix)

def tower (t : Nat) : Nat → Word
  | 0 => [0]
  | i+1 => powW t (tower t i) ++ [i+1] ++ powW t (tower t i)

theorem tower_mem_le {t i a : Nat} (h : a ∈ tower t i) : a ≤ i := by
  induction i with
  | zero => simpa [tower] using h
  | succ i ih =>
    simp only [tower, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact Nat.le_trans (ih (mem_pow h)) (Nat.le_succ _)
    · omega
    · exact Nat.le_trans (ih (mem_pow h)) (Nat.le_succ _)

theorem tower_nonempty (t i : Nat) : tower t i ≠ [] := by
  cases i <;> simp [tower, List.append_eq_nil_iff]

theorem tower_len (t i : Nat) : (tower t (i+1)).length = 2*t*(tower t i).length+1 := by
  simp [tower, pow_len, Nat.mul_assoc]
  omega

theorem tower_len_lb {t : Nat} (ht : 0 < t) (i : Nat) : i+1 ≤ (tower t i).length := by
  induction i with
  | zero => simp [tower]
  | succ i ih =>
    rw [tower_len]
    have h := Nat.mul_le_mul_right (tower t i).length (show 1 ≤ 2*t by omega)
    simp at h
    omega

theorem tower_top_count (t i : Nat) : (tower t i).count i = 1 := by
  cases i with
  | zero => rfl
  | succ i =>
    have h : i+1 ∉ tower t i := fun h => by have := tower_mem_le h; omega
    simp [tower, List.count_append, pow_count, List.count_eq_zero.mpr h]

theorem tower_power_prefix {t i m H : Nat} (hm : m ≤ t) (hi : i < H) (ht : 0 < t) :
    powW m (tower t i) <+: tower t H := by
  induction H with
  | zero => omega
  | succ H ih =>
    have h : tower t H <+: tower t (H+1) := by
      have hp : powW 1 (tower t H) <+: powW t (tower t H) := pow_prefix (by omega) _
      simp [repeatList] at hp
      exact hp.trans (by rw [tower.eq_2, List.append_assoc]; exact List.prefix_append _ _)
    by_cases he : i = H
    · subst H
      exact (pow_prefix hm _).trans (by rw [tower.eq_2, List.append_assoc]; exact List.prefix_append _ _)
    · exact (ih (by omega)).trans h

theorem tower_power_suffix {t i m H : Nat} (hm : m ≤ t) (hi : i < H) (ht : 0 < t) :
    powW m (tower t i) <:+ tower t H := by
  induction H with
  | zero => omega
  | succ H ih =>
    have h : tower t H <:+ tower t (H+1) := by
      have hp : powW 1 (tower t H) <:+ powW t (tower t H) := pow_suffix (by omega) _
      simp [repeatList] at hp
      exact hp.trans (List.suffix_append _ _)
    by_cases he : i = H
    · subst H
      exact (pow_suffix hm _).trans (List.suffix_append _ _)
    · exact (ih (by omega)).trans h

theorem tower_pow_free {q t : Nat} (ht : 0 < t) (hqt : 2*t < q) :
    ∀ i k : Nat, k ≤ 2*t → IsPowerFree q (powW k (tower t i)) := by
  intro i
  induction i with
  | zero =>
    intro k hk ⟨pre,w,suf,hn,he⟩
    have hlen : 0 < w.length := by cases w <;> simp_all
    have h := congrArg List.length he
    simp [pow_len, tower] at h
    have hmul := Nat.mul_le_mul_left q (show 1 ≤ w.length by omega)
    simp at hmul
    omega
  | succ i ih =>
    intro k hk ⟨pre,w,suf,hn,he⟩
    have hf : powW q w <:+: powW k (tower t (i+1)) := ⟨pre,suf,by simpa [List.append_assoc] using he.symm⟩
    have ha : i+1 ∉ w := by
      intro h
      have hc := infix_count hf (i+1)
      rw [pow_count, pow_count, tower_top_count, Nat.mul_one] at hc
      have hpos := List.count_pos_iff.mpr h
      have hmul := Nat.mul_le_mul_left q (show 1 ≤ w.count (i+1) by omega)
      simp at hmul
      omega
    have hne : powW q w ≠ [] := by
      intro he0
      have hh := congrArg List.length he0
      rw [pow_len] at hh
      simp only [List.length_nil, Nat.mul_eq_zero] at hh
      rcases hh with h | h
      · omega
      · exact hn (List.length_eq_zero_iff.mp h)
    have h := avoid_pow_gap k (powW t (tower t i)) (i+1) hne (fun h => ha (mem_pow h)) hf
    rw [←pow_add, ←Nat.two_mul] at h
    obtain ⟨pre',suf',he'⟩ := h
    exact ih (2*t) (by omega) ⟨pre',w,suf',by exact hn,by simpa [List.append_assoc] using he'.symm⟩

end Cubic

-- === Build.lean ===

namespace Cubic
open DriveCurated.Batch271.DB1105
open List

theorem prefix_take_eq {p s : Word} (h : p <+: s) : s.take p.length = p := by
  obtain ⟨r, hr⟩ := h
  rw [← hr, List.take_append_of_le_length (by omega), List.take_length]

theorem extract_middle (l p r : Word) : extractSub (l ++ p ++ r) l.length p.length = p := by
  simp [extractSub, List.drop_append_of_le_length, List.take_append_of_le_length]

theorem infix_extract {p s : Word} (h : p <:+: s) : ∃ a, a+p.length ≤ s.length ∧ extractSub s a p.length = p := by
  obtain ⟨l,r,h⟩ := h
  refine ⟨l.length, ?_, ?_⟩
  · rw [←h]; simp
  · rw [← h]; exact extract_middle _ _ _

theorem free_infix {p s : Word} {q : Nat} (h : IsPowerFree q s) (hf : p <:+: s) :
    IsPowerFree q p := by
  rintro ⟨l,w,r,hn,he⟩
  have hh : powW q w <:+: p := ⟨l,r,he.symm⟩
  obtain ⟨l',r',he'⟩ := hh.trans hf
  exact h ⟨l',w,r',hn,he'.symm⟩

theorem join_free {l r : Word} {q a : Nat} (hq : 2 ≤ q)
    (hl : IsPowerFree q l) (hr : IsPowerFree q r) (hla : a ∉ l) (hra : a ∉ r) :
    IsPowerFree q (l ++ [a] ++ r) := by
  rintro ⟨pre,w,suf,hn,he⟩
  have hf : powW q w <:+: l++[a]++r := ⟨pre,suf,he.symm⟩
  have ha : a ∉ w := by
    intro h
    have hc := infix_count hf a
    rw [pow_count, List.count_append, List.count_append,
      List.count_eq_zero.mpr hla, List.count_eq_zero.mpr hra] at hc
    simp at hc
    have hp := List.count_pos_iff.mpr h
    have hmul := Nat.mul_le_mul_left q (show 1 ≤ w.count a by omega)
    simp at hmul
    omega
  have hn' : powW q w ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [pow_len] at hlen
    simp [Nat.mul_eq_zero, hn, show q ≠ 0 by omega] at hlen
  rcases infix_avoid_split hn' (fun h => ha (mem_pow h)) hf with h | h
  · obtain ⟨l',r',he'⟩ := h
    exact hl ⟨l',w,r',hn,he'.symm⟩
  · obtain ⟨l',r',he'⟩ := h
    exact hr ⟨l',w,r',hn,he'.symm⟩

theorem empty_free {q : Nat} (hq : 2 ≤ q) : IsPowerFree q [] := by
  rintro ⟨pre,w,suf,hn,h⟩
  have hl := congrArg List.length h
  simp only [List.length_nil, List.length_append, pow_len] at hl
  have hpos : 0 < w.length := Nat.pos_of_ne_zero (fun hz => hn (List.length_eq_zero_iff.mp hz))
  have hmul := Nat.mul_pos (show 0 < q by omega) hpos
  omega

theorem tower_free {q t : Nat} (ht : 0 < t) (hqt : 2*t < q) (H : Nat) :
    IsPowerFree q (tower t H) := by
  simpa [repeatList] using tower_pow_free ht hqt H 1 (by omega)

def dropPart (W : Word) (a : Nat) := W.drop a
def takePart (W : Word) (b : Nat) := W.take (W.length-b)
def tag (H a j : Nat) := H+4*a+1+j

def whole (t H : Nat) : Nat → Word
  | 0 => tower t H
  | a+1 =>
    let W := tower t H
    whole t H a ++ [tag H a 0] ++ dropPart W a ++ [tag H a 1] ++
      [tag H a 2] ++ takePart W a ++ [tag H a 3]

theorem drop_mem_le {t H a x : Nat} (h : x ∈ dropPart (tower t H) a) : x ≤ H :=
  tower_mem_le ((List.drop_suffix a (tower t H)).isInfix.mem h)

theorem take_mem_le {t H a x : Nat} (h : x ∈ takePart (tower t H) a) : x ≤ H :=
  tower_mem_le ((List.take_prefix _ _).isInfix.mem h)

theorem whole_mem_le {t H n x : Nat} (h : x ∈ whole t H n) : x ≤ H+4*n := by
  induction n with
  | zero =>
    simp only [whole, Nat.mul_zero, Nat.add_zero]
    exact tower_mem_le h
  | succ n ih =>
    simp only [whole, List.mem_append, List.mem_singleton] at h
    rcases h with (((((h|h)|h)|h)|h)|h)|h
    · have := ih h; omega
    · simp only [tag] at h; omega
    · have := drop_mem_le h; omega
    · simp only [tag] at h; omega
    · simp only [tag] at h; omega
    · have := take_mem_le h; omega
    · simp only [tag] at h; omega

theorem whole_free {q t : Nat} (ht : 0 < t) (hqt : 2*t < q) (H n : Nat) :
    IsPowerFree q (whole t H n) := by
  have hq : 2 ≤ q := by omega
  have hW := tower_free ht hqt H
  induction n with
  | zero => exact hW
  | succ n ih =>
    let W := tower t H
    let p := dropPart W n
    let r := takePart W n
    have hpf : IsPowerFree q p := free_infix hW (List.drop_suffix _ _).isInfix
    have hrf : IsPowerFree q r := free_infix hW (List.take_prefix _ _).isInfix
    have h0 : IsPowerFree q (whole t H n ++ [tag H n 0] ++ p) :=
      join_free hq ih hpf (fun h => by have := whole_mem_le h; dsimp [tag] at this; omega)
        (fun h => by have := drop_mem_le h; dsimp [tag] at this; omega)
    have h1 : IsPowerFree q (whole t H n ++ [tag H n 0] ++ p ++ [tag H n 1]) := by
      simpa using join_free (a := tag H n 1) hq h0 (empty_free hq)
        (by simp only [List.mem_append,List.mem_singleton,not_or]; refine ⟨⟨?_,?_⟩,?_⟩
            · intro h; have := whole_mem_le h; dsimp [tag] at this; omega
            · simp [tag]
            · intro h; have := drop_mem_le h; dsimp [tag] at this; omega)
        (by simp)
    have h2 : IsPowerFree q (whole t H n ++ [tag H n 0] ++ p ++ [tag H n 1] ++ [tag H n 2] ++ r) := by
      apply join_free hq h1 hrf
      · simp only [List.mem_append,List.mem_singleton,not_or]
        refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
        · intro h; have := whole_mem_le h; dsimp [tag] at this; omega
        · simp [tag]
        · intro h; have := drop_mem_le h; dsimp [tag] at this; omega
        · simp [tag]
      · intro h; have := take_mem_le h; dsimp [tag] at this; omega
    have h3 := join_free (a := tag H n 3) hq h2 (empty_free hq)
      (by simp only [List.mem_append,List.mem_singleton,not_or]
          refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
          · intro h; have := whole_mem_le h; dsimp [tag] at this; omega
          · simp [tag]
          · intro h; have := drop_mem_le h; dsimp [tag] at this; omega
          · simp [tag]
          · simp [tag]
          · intro h; have := take_mem_le h; dsimp [tag] at this; omega)
      (by simp)
    simpa [whole, W, p, r] using h3

theorem whole_prefix (t H : Nat) {a b : Nat} (h : a ≤ b) : whole t H a <+: whole t H b := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    subst a
    exact ⟨[], by simp⟩
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; exact ⟨[],by simp⟩
    · exact (ih (by omega)).trans (by rw [whole.eq_2]; simp only [List.append_assoc]; exact List.prefix_append _ _)

theorem seed_prefix (t H n : Nat) : tower t H <+: whole t H n := whole_prefix t H (a:=0) (Nat.zero_le n)

theorem drop_block {t H a n : Nat} (ha : a < n) :
    [tag H a 0] ++ dropPart (tower t H) a <:+: whole t H n := by
  have h : [tag H a 0] ++ dropPart (tower t H) a <:+: whole t H (a+1) := by
    refine ⟨whole t H a, [tag H a 1] ++ [tag H a 2] ++ takePart (tower t H) a ++ [tag H a 3], ?_⟩
    simp only [whole.eq_2, List.append_assoc]
  exact h.trans (whole_prefix t H (by omega)).isInfix

theorem take_block {t H a n : Nat} (ha : a < n) :
    takePart (tower t H) a ++ [tag H a 3] <:+: whole t H n := by
  have h : takePart (tower t H) a ++ [tag H a 3] <:+: whole t H (a+1) := by
    refine ⟨whole t H a ++ [tag H a 0] ++ dropPart (tower t H) a ++ [tag H a 1] ++ [tag H a 2], [], ?_⟩
    simp only [whole.eq_2, List.append_assoc, List.append_nil]
  exact h.trans (whole_prefix t H (by omega)).isInfix

theorem concat_append (x y : List Word) : concatLists (x++y) = concatLists x++concatLists y := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [concatLists, ih, List.append_assoc]

theorem aux_append (pref : Word) (x y : List Word) :
    ValidLZ77FactorsAux pref (x++y) ↔
      ValidLZ77FactorsAux pref x ∧ ValidLZ77FactorsAux (pref++concatLists x) y := by
  induction x generalizing pref with
  | nil => simp [ValidLZ77FactorsAux, concatLists]
  | cons a x ih =>
    simp only [List.cons_append, ValidLZ77FactorsAux, ih, concatLists, List.append_assoc, and_assoc]

theorem lz_append {S F : Word} {fs : List Word}
    (h : ValidLZ77 S fs)
    (hv : F.length = 1 ∨ (1 ≤ F.length ∧ ∃ j, j < S.length ∧ extractSub (S++F) j F.length = F)) :
    ValidLZ77 (S++F) (fs++[F]) := by
  refine ⟨by rw [concat_append, h.1]; simp [concatLists], ?_⟩
  rw [aux_append, h.1]
  exact ⟨h.2, by simpa [ValidLZ77FactorsAux] using hv⟩

theorem lz_lit {S : Word} {fs : List Word} (h : ValidLZ77 S fs) (a : Nat) :
    ValidLZ77 (S++[a]) (fs++[[a]]) := lz_append h (Or.inl rfl)

theorem lz_copy {S F : Word} {fs : List Word} (h : ValidLZ77 S fs)
    (hF : F ≠ []) (hin : F <:+: S) : ValidLZ77 (S++F) (fs++[F]) := by
  obtain ⟨j,hj,hget⟩ := infix_extract hin
  have hlen : 1 ≤ F.length := by cases F <;> simp_all
  apply lz_append h
  right
  refine ⟨hlen,j,by omega,?_⟩
  rw [extractSub, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  exact hget

theorem lz_repeat {t : Nat} {W : Word} {fs : List Word} (ht : 0 < t)
    (hn : W ≠ []) (h : ValidLZ77 W fs) :
    ∃ fs', ValidLZ77 (powW t W) fs' ∧ fs'.length ≤ fs.length+1 := by
  by_cases h1 : t=1
  · subst t; exact ⟨fs,by simpa [repeatList] using h,by omega⟩
  · have he : W++powW (t-1) W = powW t W := by
      have hh := pow_add 1 (t-1) W
      rw [show 1+(t-1)=t by omega] at hh
      simpa [repeatList] using hh.symm
    have hlen : 1 ≤ W.length := by cases W <;> simp_all
    refine ⟨fs++[powW (t-1) W], ?_, by simp⟩
    rw [←he]
    apply lz_append h
    right
    refine ⟨?_,0,by omega,?_⟩
    · rw [pow_len]
      exact Nat.mul_pos (by omega) (by omega)
    · rw [he]
      simpa [extractSub] using prefix_take_eq (pow_prefix (show t-1 ≤ t by omega) W)

theorem tower_lz {t : Nat} (ht : 0 < t) : ∀ i, ∃ fs, ValidLZ77 (tower t i) fs ∧ fs.length ≤ 3*i+1 := by
  intro i
  induction i with
  | zero => exact ⟨[[0]],by simp [ValidLZ77, tower, concatLists, ValidLZ77FactorsAux],by decide⟩
  | succ i ih =>
    obtain ⟨fs,hfs,hc⟩ := ih
    obtain ⟨fs',hf',hc'⟩ := lz_repeat ht (tower_nonempty t i) hfs
    let W := powW t (tower t i)
    have hn : W ≠ [] := by
      intro he
      have hh := congrArg List.length he
      have h0 := tower_nonempty t i
      simp only [W, pow_len, List.length_nil, Nat.mul_eq_zero, List.length_eq_zero_iff] at hh
      exact hh.elim (fun h => by omega) h0
    have hh := lz_copy (lz_lit hf' (i+1)) hn (List.prefix_append W [i+1]).isInfix
    exact ⟨fs'++[[i+1]]++[W],hh,by simp; omega⟩

theorem whole_lz {t : Nat} (ht : 0 < t) (H n : Nat) (hn : n ≤ (tower t H).length) :
    ∃ fs, ValidLZ77 (whole t H n) fs ∧ 6*n ≤ fs.length ∧ fs.length ≤ 3*H+1+6*n := by
  induction n with
  | zero =>
    obtain ⟨fs,hfs,h⟩ := tower_lz ht H
    exact ⟨fs,hfs,by omega,by omega⟩
  | succ n ih =>
    obtain ⟨fs,hfs,hlo,hhi⟩ := ih (by omega)
    let W := tower t H
    let p := dropPart W n
    let r := takePart W n
    have hp : p ≠ [] := by simp [p,dropPart,List.drop_eq_nil_iff,W]; omega
    have hr : r ≠ [] := by
      intro he
      have h := congrArg List.length he
      simp [r,takePart,List.length_take,W] at h
      omega
    have hW : W <:+: whole t H n := (seed_prefix t H n).isInfix
    have h0 := lz_lit hfs (tag H n 0)
    have h1 := lz_copy h0 hp ((List.drop_suffix n W).isInfix.trans (hW.trans (List.prefix_append _ _).isInfix))
    have h2 := lz_lit (lz_lit h1 (tag H n 1)) (tag H n 2)
    have h3 := lz_copy h2 hr ((List.take_prefix (W.length-n) W).isInfix.trans (hW.trans
      ((List.prefix_append (whole t H n) _).isInfix.trans
      ((List.prefix_append _ _).isInfix.trans ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix)))))
    have h4 := lz_lit h3 (tag H n 3)
    refine ⟨_,h4,?_ ,?_⟩ <;> simp <;> omega

end Cubic

-- === Repeats.lean ===

namespace Cubic
open DriveCurated.Batch271.DB1105
open List

def slice (W : Word) (a b : Nat) : Word := (W.drop a).take (W.length-a-b)

theorem slice_len (W : Word) (a b : Nat) :
    (slice W a b).length = W.length-a-b := by simp [slice, List.length_take, List.length_drop]

theorem slice_decomp (W : Word) (a b : Nat) (hab : a+b ≤ W.length) :
    W.take a ++ slice W a b ++ W.drop (W.length-b) = W := by
  unfold slice
  have he : a+(W.length-a-b)=W.length-b := by omega
  rw [List.append_assoc, ←he, ←List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem slice_drop_decomp (W : Word) (a b : Nat) (hab : a+b ≤ W.length) :
    slice W a b ++ W.drop (W.length-b) = W.drop a := by
  unfold slice
  have he : a+(W.length-a-b)=W.length-b := by omega
  rw [←he, ←List.drop_drop, List.take_append_drop]

theorem slice_take_decomp (W : Word) (a b : Nat) (hab : a+b ≤ W.length) :
    W.take a ++ slice W a b = W.take (W.length-b) := by
  unfold slice
  have he : a+(W.length-a-b)=W.length-b := by omega
  rw [List.take_drop, he]
  have heq : min a (W.length-b) = a := Nat.min_eq_left (by omega)
  have htake := List.take_take (l:=W) (i:=a) (j:=W.length-b)
  rw [heq] at htake
  rw [←htake,List.take_append_drop]

theorem slice_isInfix (W : Word) (a b : Nat) : slice W a b <:+: W :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem slice_prefix_drop {W V : Word} {a b : Nat} (h : W <+: V) (hab : a+b ≤ W.length) :
    slice W a b <+: V.drop a := by
  obtain ⟨r,hr⟩ := h
  refine ⟨W.drop (W.length-b)++r,?_⟩
  rw [←List.append_assoc, slice_drop_decomp W a b hab, ←List.drop_append_of_le_length (by omega), hr]

theorem slice_suffix_take {W V : Word} {a b : Nat} (h : W <:+ V) (hab : a+b ≤ W.length) :
    slice W a b <:+ V.take (V.length-b) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l++W.take a,?_⟩
  rw [List.append_assoc, slice_take_decomp W a b hab, ←hl]
  rw [List.length_append, List.take_append]
  rw [List.take_of_length_le (l:=l) (by omega)]
  have he : l.length+W.length-b-l.length = W.length-b := by omega
  rw [he]

theorem prefix_has_next {p w : Word} (hp : p <+: w) (hlt : p.length < w.length) :
    ∃ x, x ∈ w ∧ p++[x] <+: w := by
  obtain ⟨r,hr⟩ := hp
  cases r with
  | nil =>
    simp at hr
    rw [←hr] at hlt
    omega
  | cons x r =>
    refine ⟨x,?_,⟨r,?_⟩⟩
    · rw [←hr]; simp
    · simpa [List.append_assoc] using hr

theorem suffix_has_prev {p w : Word} (hp : p <:+ w) (hlt : p.length < w.length) :
    ∃ x, x ∈ w ∧ [x]++p <:+ w := by
  obtain ⟨l,hl⟩ := hp
  have hn : l ≠ [] := by
    intro he
    subst l
    simp at hl
    rw [←hl] at hlt
    omega
  have ex : ∀ l : Word, l ≠ [] → ∃ l' x, l = l' ++ [x] := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro _
      by_cases he : l = []
      · subst l; exact ⟨[],a,rfl⟩
      · obtain ⟨l',x,hx⟩ := ih he
        exact ⟨a::l',x,by rw [hx]; rfl⟩
  obtain ⟨l',x,hl'⟩ := ex l hn
  refine ⟨x,?_,⟨l',?_⟩⟩
  · rw [←hl,hl']; simp
  · simpa [hl',List.append_assoc] using hl

theorem opt_eq_get? (S : Word) (i : Nat) : listGetOpt S i = S[i]? := by
  induction S generalizing i with
  | nil => simp [listGetOpt]
  | cons x xs ih => cases i <;> simp [listGetOpt, ih]

theorem context_occurrence {S P : Word} {x y : Nat} (hf : [x]++P++[y] <:+: S) :
    ∃ i, 0 < i ∧ i+P.length < S.length ∧ S[i-1]? = some x ∧
      S[i+P.length]? = some y ∧ extractSub S i P.length = P ∧
      (∀ j, j<P.length → S[i+j]? = P[j]?) := by
  obtain ⟨l,r,h⟩ := hf
  refine ⟨l.length+1,by omega,?_,?_,?_,?_,?_⟩
  · rw [←h]; simp; omega
  · rw [←h]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
    simp
  · rw [←h]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    have he : l.length+1+P.length-l.length = 1+P.length := by omega
    rw [he, Nat.add_comm 1 P.length]
    change (x :: (P++[y]))[P.length+1]? = some y
    simp [List.getElem?_concat_length]
  · rw [←h]
    have he : l ++ ([x]++P++[y]) ++ r = (l++[x])++P++([y]++r) := by simp [List.append_assoc]
    rw [he]
    simpa only [List.length_append, List.length_singleton] using extract_middle (l++[x]) P ([y]++r)
  · intro j hj
    rw [←h]
    have he : l ++ ([x]++P++[y]) ++ r = ((l++[x])++P)++([y]++r) := by simp [List.append_assoc]
    rw [he,List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by simp)]
    simp

theorem maximal_of_contexts {S P : Word} {a b c d : Nat} (hP : P ≠ [])
    (hl : a ≠ c) (hr : b ≠ d) (h1 : [a]++P++[b] <:+: S) (h2 : [c]++P++[d] <:+: S) :
    IsMaximalRepeat S P := by
  obtain ⟨i,hi,hiN,hiL,hiR,hiP,hiGet⟩ := context_occurrence h1
  obtain ⟨j,hj,hjN,hjL,hjR,hjP,hjGet⟩ := context_occurrence h2
  have hij : i ≠ j := by intro he; rw [he,hjL] at hiL; exact hl (Option.some.inj hiL).symm
  have hlen : 1 ≤ P.length := Nat.pos_of_ne_zero (fun h => hP (List.length_eq_zero_iff.mp h))
  have heq : ∀ z, z<P.length → listGetOpt S (i+z) = listGetOpt S (j+z) := by
    intro z hz
    rw [opt_eq_get?,opt_eq_get?,hiGet z hz,hjGet z hz]
  have hL : listGetOpt S (i-1) ≠ listGetOpt S (j-1) := by
    rw [opt_eq_get?,opt_eq_get?,hiL,hjL]; simpa
  have hR : listGetOpt S (i+P.length) ≠ listGetOpt S (j+P.length) := by
    rw [opt_eq_get?,opt_eq_get?,hiR,hjR]; simpa
  by_cases hlt : i<j
  · exact ⟨i,j,⟨hlen,hlt,by omega,heq,Or.inr hL,hR⟩,hiP⟩
  · exact ⟨j,i,⟨hlen,by omega,by omega,fun z hz => (heq z hz).symm,Or.inr hL.symm,hR.symm⟩,hjP⟩

theorem tower_power_len_lt {t i H m : Nat} (ht : 0 < t) (hi : i < H) (hm : m ≤ t) :
    (powW m (tower t i)).length < (tower t H).length := by
  have hh : (powW m (tower t i)).length < (tower t (i+1)).length := by
    rw [tower_len,pow_len]
    have h := Nat.mul_le_mul_right (tower t i).length hm
    rw [Nat.mul_assoc]
    omega
  by_cases he : i+1=H
  · simpa [he] using hh
  · have hp := tower_power_prefix (t:=t) (i:=i+1) (m:=1) (H:=H) (by omega) (by omega) ht
    simp [repeatList] at hp
    exact Nat.lt_of_lt_of_le hh hp.length_le

theorem slice_max_repeat {t H n i m a b : Nat} (ht : 0 < t) (hi : i < H)
    (hm : m ≤ t) (ha : a<n) (hb : b<n) (hab : a+b < (powW m (tower t i)).length) :
    IsMaximalRepeat (whole t H n) (slice (powW m (tower t i)) a b) := by
  let W := powW m (tower t i)
  let V := tower t H
  let P := slice W a b
  change a+b<W.length at hab
  have hP : P ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp only [P,slice_len,List.length_nil] at h
    omega
  have hV : W.length < V.length := tower_power_len_lt ht hi hm
  have hp : P <+: V.drop a := slice_prefix_drop (tower_power_prefix hm hi ht) (by omega : a+b≤W.length)
  have hs : P <:+ V.take (V.length-b) := slice_suffix_take (tower_power_suffix hm hi ht) (by omega : a+b≤W.length)
  obtain ⟨x,hx,hxp⟩ := prefix_has_next hp (by simp [P,slice_len,List.length_drop]; omega)
  obtain ⟨y,hy,hys⟩ := suffix_has_prev hs (by simp [P,slice_len,List.length_take]; omega)
  have hxle : x≤H := tower_mem_le ((List.drop_suffix a V).isInfix.mem hx)
  have hyle : y≤H := tower_mem_le ((List.take_prefix (V.length-b) V).isInfix.mem hy)
  have h1 : [tag H a 0]++P++[x] <:+: whole t H n := by
    obtain ⟨r,hr⟩ := hxp
    have hf : [tag H a 0]++P++[x] <+: [tag H a 0]++dropPart V a :=
      ⟨r,by simp only [dropPart,←hr,List.append_assoc]⟩
    exact hf.isInfix.trans (drop_block ha)
  have h2 : [y]++P++[tag H b 3] <:+: whole t H n := by
    obtain ⟨l,hl⟩ := hys
    have hf : [y]++P++[tag H b 3] <:+ takePart V b++[tag H b 3] :=
      ⟨l,by simp only [takePart,←hl,List.append_assoc]⟩
    exact hf.isInfix.trans (take_block hb)
  apply maximal_of_contexts hP (a:=tag H a 0) (b:=x) (c:=y) (d:=tag H b 3) (by unfold tag; omega) (by unfold tag; omega) h1 h2

end Cubic

-- === Count.lean ===

namespace Cubic
open DriveCurated.Batch271.DB1105
open List

theorem pow_first {m : Nat} {w : Word} (hm : 0 < m) : w <+: powW m w := by
  have h := pow_prefix (r:=1) (s:=m) (by omega) w
  simpa [repeatList] using h

theorem pow_last {m : Nat} {w : Word} (hm : 0 < m) : w <:+ powW m w := by
  have h := pow_suffix (r:=1) (s:=m) (by omega) w
  simpa [repeatList] using h

theorem pow_top_mem_le {t i m x : Nat} (h : x ∈ powW m (tower t i)) : x ≤ i := tower_mem_le (mem_pow h)

theorem prefix_idx {p w : Word} {x : Nat} (h : p <+: w) (hx : x ∈ p) :
    w.idxOf x = p.idxOf x := by
  obtain ⟨r,hr⟩ := h
  rw [←hr,List.idxOf_append,if_pos hx]

theorem suffix_drop_take {p w : Word} (h : p <:+ w) {b : Nat} (hb : b ≤ p.length) :
    w.drop (w.length-b) = p.drop (p.length-b) := by
  obtain ⟨l,hl⟩ := h
  rw [←hl,List.length_append]
  have he : l.length+p.length-b = l.length+(p.length-b) := by omega
  rw [he,List.drop_append]
  simp

theorem tower_cut_properties {t i m a b : Nat} (ht : 0 < t) (hm : 0<m)
    (ha : a ≤ (powW t (tower t i)).length) (hb : b ≤ (powW t (tower t i)).length) :
    let P := slice (powW m (tower t (i+1))) a b
    (∀ x ∈ P, x ≤ i+1) ∧ P.count (i+1) = m ∧
      P.idxOf (i+1) + a = (powW t (tower t i)).length := by
  intro P
  let A := powW t (tower t i)
  let W := powW m (tower t (i+1))
  change a ≤ A.length at ha
  change b ≤ A.length at hb
  have hA : i+1 ∉ A := fun h => by have := tower_mem_le (mem_pow h); omega
  have hpre : A++[i+1] <+: W := by
    apply List.IsPrefix.trans ?_ (pow_first hm)
    exact List.prefix_append _ _
  have hpreA : A <+: W := (List.prefix_append _ _).trans hpre
  have hsuf : A <:+ W := (show A <:+ tower t (i+1) from List.suffix_append _ _).trans (pow_last hm)
  have hWlen : 2*A.length+1 ≤ W.length := by
    have h := (pow_first (w:=tower t (i+1)) hm).length_le
    change (tower t (i+1)).length ≤ W.length at h
    have he : (tower t (i+1)).length = 2*A.length+1 := by simp [tower,A]; omega
    omega
  have hab : a+b≤W.length := by omega
  have hdec := slice_decomp W a b hab
  change W.take a ++ P ++ W.drop (W.length-b)=W at hdec
  have hleft : i+1 ∉ W.take a := by
    obtain ⟨r,hr⟩ := hpreA
    rw [←hr,List.take_append_of_le_length ha]
    exact fun h=> hA ((List.take_prefix a A).isInfix.mem h)
  have hright : i+1 ∉ W.drop (W.length-b) := by
    rw [suffix_drop_take hsuf hb]
    exact fun h=> hA ((List.drop_suffix _ A).isInfix.mem h)
  have hcnt : P.count (i+1) = m := by
    have h := congrArg (List.count (i+1)) hdec
    rw [List.count_append,List.count_append,List.count_eq_zero.mpr hleft,List.count_eq_zero.mpr hright,
      pow_count,tower_top_count] at h
    simpa using h
  have hidx : W.idxOf (i+1) = A.length := by
    rw [prefix_idx hpre (by simp),List.idxOf_append,if_neg hA]
    simp
  have hmem : i+1 ∈ P := List.count_pos_iff.mp (by omega)
  have hidx' : W.idxOf (i+1) = P.idxOf (i+1)+a := by
    rw [←hdec,List.idxOf_append,if_pos (by simp [hmem]),List.idxOf_append,if_neg hleft,
      List.length_take,Nat.min_eq_left (by omega)]
  refine ⟨?_,hcnt,?_⟩
  · intro x hx
    exact pow_top_mem_le ((slice_isInfix W a b).mem hx)
  · exact hidx'.symm.trans hidx

abbrev Witness (t n : Nat) := Fin n × Fin t × Fin n × Fin n
def candidate {t n : Nat} (i : Witness t n) :=
  slice (powW (i.2.1.val+1) (tower t (n+1+i.1.val))) i.2.2.1.val i.2.2.2.val

theorem cut_bounds {t n : Nat} (ht : 0<t) (i : Witness t n) :
    i.2.2.1.val ≤ (powW t (tower t (n+i.1.val))).length ∧
    i.2.2.2.val ≤ (powW t (tower t (n+i.1.val))).length := by
  have h := tower_len_lb ht (n+i.1.val)
  rw [pow_len]
  have hh := Nat.mul_le_mul_right (tower t (n+i.1.val)).length (show 1≤t by omega)
  simp only [one_mul] at hh
  have ha := i.2.2.1.isLt
  have hb := i.2.2.2.isLt
  omega

theorem candidate_props {t n : Nat} (ht : 0<t) (i : Witness t n) :
    (∀ x ∈ candidate i, x≤n+1+i.1.val) ∧
    (candidate i).count (n+1+i.1.val)=i.2.1.val+1 ∧
    (candidate i).idxOf (n+1+i.1.val)+i.2.2.1.val = (powW t (tower t (n+i.1.val))).length := by
  have := tower_cut_properties (i:=n+i.1.val) (m:=i.2.1.val+1) ht (by omega) (cut_bounds ht i).1 (cut_bounds ht i).2
  simpa only [candidate,Nat.add_right_comm n 1 i.1.val] using this

theorem candidate_injective {t n : Nat} (ht : 0<t) : Function.Injective (@candidate t n) := by
  intro p r h
  have hp := candidate_props ht p
  have hr := candidate_props ht r
  have hpM : n+1+p.1.val ∈ candidate p := List.count_pos_iff.mp (by rw [hp.2.1]; omega)
  have hrM : n+1+r.1.val ∈ candidate r := List.count_pos_iff.mp (by rw [hr.2.1]; omega)
  have hPR := hr.1 _ (h ▸ hpM)
  have hRP := hp.1 _ (h.symm ▸ hrM)
  have hi : p.1.val = r.1.val := by omega
  have hc := congrArg (List.count (n+1+p.1.val)) h
  rw [hp.2.1,hi,hr.2.1] at hc
  have hm : p.2.1.val = r.2.1.val := by omega
  have hidx := hp.2.2
  rw [h,hi] at hidx
  have ha : p.2.2.1.val = r.2.2.1.val := by have := hr.2.2; omega
  have hlen := congrArg List.length h
  simp only [candidate,slice_len,pow_len,hi,hm,ha] at hlen
  have hh : ∀ i : Witness t n, i.2.2.1.val+i.2.2.2.val ≤
      (i.2.1.val+1)*(tower t (n+1+i.1.val)).length := by
    intro i
    have hb := cut_bounds ht i
    have htow := tower_len (t:=t) (i:=n+i.1.val)
    rw [show n+1+i.1.val=n+i.1.val+1 by omega,htow]
    have hmul := Nat.mul_le_mul_right (2*t*(tower t (n+i.1.val)).length+1) (show 1 ≤ i.2.1.val + 1 by omega)
    simp only [one_mul] at hmul
    simp only [pow_len] at hb
    simp only [Nat.mul_assoc] at hmul ⊢
    omega
  have hpL := hh p
  have hrL := hh r
  rw [hi,hm,ha] at hpL
  have hb : p.2.2.2.val = r.2.2.2.val := by omega
  exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hm) (Prod.ext (Fin.ext ha) (Fin.ext hb)))

theorem candidate_max_repeat {t n : Nat} (ht : 0<t) (i : Witness t n) :
    IsMaximalRepeat (whole t (2*n+1) n) (candidate i) := by
  have hi := i.1.isLt
  have hm := i.2.1.isLt
  have hcut := cut_bounds ht i
  have hlen := tower_len t (n+i.1.val)
  rw [Nat.mul_assoc] at hlen
  have hh := Nat.mul_le_mul_right (tower t (n+i.1.val+1)).length (show 1 ≤ i.2.1.val + 1 by omega)
  simp only [one_mul] at hh
  simp only [pow_len] at hcut
  unfold candidate
  rw [show n+1+i.1.val = n+i.1.val+1 by omega]
  apply slice_max_repeat ht (by omega) (by omega) i.2.2.1.isLt i.2.2.2.isLt
  rw [pow_len]
  omega

theorem allDistinct_of_nodup {α : Type} {L : List α} (h : L.Nodup) : AllDistinct L := by
  induction L with
  | nil => exact .nil
  | cons x xs ih => exact .cons (List.nodup_cons.mp h).1 (ih (List.nodup_cons.mp h).2)

theorem repeats_many {q t n : Nat} (ht : 0<t) (hqt : 2*t<q) :
    ∃ (fs repeats : List Word), IsPowerFree q (whole t (2*n+1) n) ∧
      ValidLZ77 (whole t (2*n+1) n) fs ∧ 6*n≤fs.length ∧ fs.length≤12*n+4 ∧
      AllDistinct repeats ∧ (∀ P ∈ repeats, IsMaximalRepeat (whole t (2*n+1) n) P) ∧
      repeats.length = t*n^3 := by
  classical
  obtain ⟨fs,hfs,hlo,hhi⟩ := whole_lz ht (2*n+1) n (by have := tower_len_lb ht (2*n+1); omega)
  let S : Finset Word := Finset.univ.image (@candidate t n)
  have hcard : S.card = t*n^3 := by
    rw [Finset.card_image_of_injective _ (candidate_injective ht), Finset.card_univ]
    simp [Witness, Fintype.card_prod]
    ring
  refine ⟨fs,S.toList,whole_free ht hqt _ _,hfs,hlo,by omega,
    allDistinct_of_nodup S.nodup_toList,?_,by simpa using hcard⟩
  intro P hp
  have hmem : P ∈ S := Finset.mem_toList.mp hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
  exact candidate_max_repeat ht i

end Cubic

-- === Solution.lean ===

section BR_Export
open DriveCurated.Batch271.DB1105
open Cubic

/-- The low-power regime admits a uniform cubic lower bound, including q = 3.
    The catalogue's factorization need not be greedy, exactly as in the source. -/
theorem BR.solution : DB1105_TightMaxRepeatsLowPowers := by
  refine ⟨1,16384,by decide,by decide,?_⟩
  intro q z0 hq
  let t := (q-1)/2
  let n := q+z0+1
  have ht : 0<t := by dsimp [t]; omega
  have hqt : 2*t<q := by dsimp [t]; omega
  have hq4 : q≤4*t := by dsimp [t]; omega
  have hn : 1≤n := by dsimp [n]; omega
  obtain ⟨fs,reps,hfree,hvalid,hlo,hhi,hdist,hreps,hcount⟩ := repeats_many (n:=n) ht hqt
  refine ⟨fs.length,by dsimp [n] at hlo; omega,by dsimp [n] at hlo; omega,
    whole t (2*n+1) n,fs,reps,hfree,hvalid,rfl,hdist,hreps,?_⟩
  have hz : fs.length≤16*n := by omega
  have hp := Nat.pow_le_pow_left hz 3
  have hp' := Nat.mul_le_mul_left q hp
  have hq' := Nat.mul_le_mul_right ((16*n)^3) hq4
  have he : 4*t*(16*n)^3=16384*(t*n^3) := by ring
  rw [hcount]
  calc
    1*q*fs.length^3 = q*fs.length^3 := by simp
    _ ≤ q*(16*n)^3 := hp'
    _ ≤ 4*t*(16*n)^3 := hq'
    _ = 16384*(t*n^3) := he
  -- the displayed target uses the reverse inequality notation

end BR_Export
