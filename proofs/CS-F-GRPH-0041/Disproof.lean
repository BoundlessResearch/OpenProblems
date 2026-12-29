import Boundless.Problems.Curated.UnfriendlyPartitionCountable
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Boundless.Problems.Curated.UnfriendlyPartitionCountable

namespace UPCSol

/-! Parameters: `m k` and `b k` with `b 0 = 0`, `m 0 = 1`,
`b (k+1) = 2 (4 m k + 1)^2`, `m (k+1) = 1 + (k+1) b (k+1)`. -/

def mb : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => (1 + (k + 1) * (2 * (4 * (mb k).1 + 1) ^ 2), 2 * (4 * (mb k).1 + 1) ^ 2)

def m (k : ℕ) : ℕ := (mb k).1
def b (k : ℕ) : ℕ := (mb k).2

lemma m_zero : m 0 = 1 := rfl
lemma b_zero : b 0 = 0 := rfl
lemma b_succ (k : ℕ) : b (k + 1) = 2 * (4 * m k + 1) ^ 2 := rfl
lemma m_eq (k : ℕ) : m k = 1 + k * b k := by
  cases k with
  | zero => rfl
  | succ k => rfl

lemma m_pos (k : ℕ) : 1 ≤ m k := by rw [m_eq]; omega

lemma b_even (k : ℕ) : b k % 2 = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [b_succ]; omega

lemma b_le (k : ℕ) (hk : 1 ≤ k) : b k + 1 ≤ m k := by
  rw [m_eq]; nlinarith

lemma m_lt_succ (k : ℕ) : m k < m (k + 1) := by
  have h1 : m (k + 1) = 1 + (k + 1) * b (k + 1) := m_eq _
  rw [b_succ] at h1
  nlinarith [m_pos k]

lemma m_mono {j k : ℕ} (h : j ≤ k) : m j ≤ m k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (m_lt_succ _).le

/-! Blocks of vertices. -/

inductive Blk : Type
  | T : ℕ → Blk
  | D : ℕ → Blk
  | S : ℕ → Blk
  | D' : ℕ → Blk
  | S' : ℕ → Blk
  | X : ℕ → Blk
  | P : ℕ → ℕ → ℕ → Blk
  | R : ℕ → ℕ → ℕ → Blk
  | U : ℕ → ℕ → Blk
  | U' : ℕ → ℕ → Blk
  deriving DecidableEq, Countable

open Blk

/-- valid output index of cell `(j,k)` -/
def okP (j k i : ℕ) : Prop := j < k ∧ i < 4 * m (k - 1) + 1

instance (j k i : ℕ) : Decidable (okP j k i) := by unfold okP; infer_instance

def sz : Blk → ℕ
  | T k => 8 * m k
  | D k => 4 * m k
  | S k => 4 * m k
  | D' k => 3 * m k
  | S' k => 3 * m k
  | X k => 8 * m k
  | P j k i => if okP j k i then 1 else 0
  | R j k i => if okP j k i then 8 * m (k - 1) + 1 else 0
  | U j k => if j < k then b k else 0
  | U' j k => if j < k then b k else 0

/-- One-directional edge list between blocks. -/
def E : Blk → Blk → Prop
  | T k, D k' => k = k'
  | T j, R j' _ _ => j = j'
  | D k, D' k' => k = k'
  | D k, S k' => k = k'
  | D k, U _ k' => k = k'
  | S k, U _ k' => k = k'
  | S k, S' k' => k = k'
  | S k, X k' => k = k'
  | D' k, U' _ k' => k = k'
  | S' k, U' _ k' => k = k'
  | X k, P j k' _ => j = k ∧ k' = k + 1
  | U j k, P j' k' _ => j = j' ∧ (k' = k ∨ k' = k + 1)
  | U j k, R j' k' _ => j = j' ∧ k' = k
  | U' j k, P j' k' _ => j = j' ∧ (k' = k ∨ k' = k + 1)
  | U' j k, R j' k' _ => j = j' ∧ k' = k
  | P j k i, R j' k' i' => j = j' ∧ k = k' ∧ i = i'
  | _, _ => False

def badj (a a' : Blk) : Prop := E a a' ∨ E a' a

lemma E_irrefl (a : Blk) : ¬ E a a := by
  cases a <;> simp [E]

abbrev V : Type := Σ a : Blk, Fin (sz a)

def G : SimpleGraph V where
  Adj v w := badj v.1 w.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact E_irrefl _ h⟩

lemma G_adj (v w : V) : G.Adj v w ↔ badj v.1 w.1 := Iff.rfl

instance : Countable V := inferInstance

section count

variable (c : V → Bool)

open Classical in
noncomputable def cnt (a : Blk) (x : Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin (sz a) => c ⟨a, i⟩ = x)).card

lemma cnt_add (a : Blk) (x : Bool) : cnt c a x + cnt c a (!x) = sz a := by
  classical
  unfold cnt
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (sz a))))
    (fun i : Fin (sz a) => c ⟨a, i⟩ = x)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  convert this using 3
  ext i
  cases c ⟨a, i⟩ <;> cases x <;> simp

lemma cnt_le (a : Blk) (x : Bool) : cnt c a x ≤ sz a := by
  have := cnt_add c a x; omega

lemma cnt_mono (a : Blk) (x : Bool) (h : ∀ i : Fin (sz a), c ⟨a, i⟩ = x) :
    cnt c a x = sz a := by
  classical
  unfold cnt
  rw [Finset.filter_true_of_mem (fun i _ => h i)]
  simp

lemma cnt_mono' (a : Blk) (x : Bool) (h : ∀ i : Fin (sz a), c ⟨a, i⟩ = x) :
    cnt c a (!x) = 0 := by
  have h1 := cnt_add c a x
  rw [cnt_mono c a x h] at h1
  omega

lemma cnt_mono'' (a : Blk) (x : Bool) (h : ∀ i : Fin (sz a), c ⟨a, i⟩ = !x) :
    cnt c a x = 0 := by
  have := cnt_mono' c a (!x) h
  rwa [Bool.not_not] at this

/-- The core counting lemma: at a vertex `v` of an unfriendly colouring, the same-coloured
neighbours in the blocks `Ls` are at most the opposite-coloured neighbours in `Lo`, provided
every block of `Ls` is adjacent to `v`'s block and `Lo` contains every adjacent nonempty block. -/
lemma core (hc : Unfriendly G c) (v : V) (Ls Lo : Finset Blk)
    (hs : ∀ a ∈ Ls, badj v.1 a) (ho : ∀ a, badj v.1 a → 0 < sz a → a ∈ Lo) :
    ∑ a ∈ Ls, cnt c a (c v) ≤ ∑ a ∈ Lo, cnt c a (!c v) := by
  classical
  have h := hc v
  let Fs : Finset V := Ls.sigma (fun a => Finset.univ.filter (fun i : Fin (sz a) => c ⟨a, i⟩ = c v))
  let Fo : Finset V := Lo.sigma (fun a => Finset.univ.filter (fun i : Fin (sz a) => c ⟨a, i⟩ = !c v))
  have h1 : (Fs.card : Cardinal) ≤ Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} := by
    rw [← Cardinal.mk_coe_finset, ← Finset.coe_sort_coe]
    show Cardinal.mk ((↑Fs : Set V)) ≤ Cardinal.mk ({w | G.Adj v w ∧ c w = c v} : Set V)
    apply Cardinal.mk_le_mk_of_subset
    intro w hw
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Fs] at hw
    exact ⟨hs _ hw.1, hw.2⟩
  have h2 : Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v} ≤ (Fo.card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset, ← Finset.coe_sort_coe]
    show Cardinal.mk ({w | G.Adj v w ∧ c w ≠ c v} : Set V) ≤ Cardinal.mk ((↑Fo : Set V))
    apply Cardinal.mk_le_mk_of_subset
    intro w hw
    obtain ⟨hadj, hcol⟩ := hw
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Fo]
    refine ⟨ho _ hadj (Fin.pos w.2), ?_⟩
    revert hcol
    cases c w <;> cases c v <;> simp
  have h3 : (Fs.card : Cardinal) ≤ (Fo.card : Cardinal) := h1.trans (h.trans h2)
  have h4 : Fs.card ≤ Fo.card := by exact_mod_cast h3
  simpa [Fs, Fo, Finset.card_sigma, cnt] using h4

end count

/-! Finite neighbourhood descriptions. -/

def Uimg (k : ℕ) : Finset Blk := (Finset.range k).image (fun j => U j k)
def U'img (k : ℕ) : Finset Blk := (Finset.range k).image (fun j => U' j k)
def Pimg (j k : ℕ) : Finset Blk := (Finset.range (4 * m (k - 1) + 1)).image (fun i => P j k i)
def Rimg (j k : ℕ) : Finset Blk := (Finset.range (4 * m (k - 1) + 1)).image (fun i => R j k i)

lemma U_pos {j k : ℕ} (h : 0 < sz (U j k)) : j < k := by
  by_contra h'; simp [sz, h'] at h
lemma U'_pos {j k : ℕ} (h : 0 < sz (U' j k)) : j < k := by
  by_contra h'; simp [sz, h'] at h
lemma P_pos {j k i : ℕ} (h : 0 < sz (P j k i)) : okP j k i := by
  by_contra h'; simp [sz, h'] at h
lemma R_pos {j k i : ℕ} (h : 0 < sz (R j k i)) : okP j k i := by
  by_contra h'; simp [sz, h'] at h

lemma sum_Uimg (k : ℕ) (f : Blk → ℕ) : ∑ a ∈ Uimg k, f a = ∑ j ∈ Finset.range k, f (U j k) := by
  unfold Uimg; rw [Finset.sum_image]; intro x _ y _ h; simpa using h
lemma sum_U'img (k : ℕ) (f : Blk → ℕ) : ∑ a ∈ U'img k, f a = ∑ j ∈ Finset.range k, f (U' j k) := by
  unfold U'img; rw [Finset.sum_image]; intro x _ y _ h; simpa using h
lemma sum_Pimg (j k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ Pimg j k, f a = ∑ i ∈ Finset.range (4 * m (k - 1) + 1), f (P j k i) := by
  unfold Pimg; rw [Finset.sum_image]; intro x _ y _ h; simpa using h
lemma sum_Rimg (j k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ Rimg j k, f a = ∑ i ∈ Finset.range (4 * m (k - 1) + 1), f (R j k i) := by
  unfold Rimg; rw [Finset.sum_image]; intro x _ y _ h; simpa using h

lemma sz_Uimg (k : ℕ) : ∑ a ∈ Uimg k, sz a = k * b k := by
  rw [sum_Uimg]
  rw [Finset.sum_congr rfl (g := fun _ => b k)]
  · simp
  · intro j hj; simp at hj; simp [sz, hj]
lemma sz_U'img (k : ℕ) : ∑ a ∈ U'img k, sz a = k * b k := by
  rw [sum_U'img]
  rw [Finset.sum_congr rfl (g := fun _ => b k)]
  · simp
  · intro j hj; simp at hj; simp [sz, hj]
lemma sz_Pimg {j k : ℕ} (hjk : j < k) : ∑ a ∈ Pimg j k, sz a = 4 * m (k - 1) + 1 := by
  rw [sum_Pimg]
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro i hi; simp at hi; simp [sz, okP, hi, hjk]
lemma sz_Rimg {j k : ℕ} (hjk : j < k) :
    ∑ a ∈ Rimg j k, sz a = (4 * m (k - 1) + 1) * (8 * m (k - 1) + 1) := by
  rw [sum_Rimg]
  rw [Finset.sum_congr rfl (g := fun _ => 8 * m (k - 1) + 1)]
  · simp
  · intro i hi; simp at hi; simp [sz, okP, hi, hjk]

lemma disj_PR (j k : ℕ) : Disjoint (Pimg j k) (Rimg j k) := by
  rw [Finset.disjoint_left]; intro a ha hb
  simp [Pimg, Rimg] at ha hb
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨i', _, h⟩ := hb
  cases h

lemma sz_cell {j k : ℕ} (hjk : j < k) :
    ∑ a ∈ Pimg j k ∪ Rimg j k, sz a = b k := by
  rw [Finset.sum_union (disj_PR j k), sz_Pimg hjk, sz_Rimg hjk]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, b_succ]
  ring

lemma sum_cnt_le (c : V → Bool) (L : Finset Blk) (y : Bool) :
    ∑ a ∈ L, cnt c a y ≤ ∑ a ∈ L, sz a :=
  Finset.sum_le_sum (fun a _ => cnt_le c a y)

lemma sum_cnt_add (c : V → Bool) (L : Finset Blk) (y : Bool) :
    ∑ a ∈ L, cnt c a y + ∑ a ∈ L, cnt c a (!y) = ∑ a ∈ L, sz a := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => cnt_add c a y)


/-! Generic consequences of the core lemma. -/

def Mono (c : V → Bool) (a : Blk) (x : Bool) : Prop := ∀ i : Fin (sz a), c ⟨a, i⟩ = x

lemma strict (c : V → Bool) (hc : Unfriendly G c) (v : V) (L : Finset Blk)
    (hs : ∀ a ∈ L, badj v.1 a) (ho : ∀ a, badj v.1 a → 0 < sz a → a ∈ L)
    (hodd : (∑ a ∈ L, sz a) % 2 = 1) :
    ∑ a ∈ L, cnt c a (c v) < ∑ a ∈ L, cnt c a (!c v) := by
  have h1 := core c hc v L L hs ho
  have h2 := sum_cnt_add c L (c v)
  omega

lemma odd_mono (c : V → Bool) (hc : Unfriendly G c) (a : Blk) (L : Finset Blk)
    (hs : ∀ a' ∈ L, badj a a') (ho : ∀ a', badj a a' → 0 < sz a' → a' ∈ L)
    (hodd : (∑ a' ∈ L, sz a') % 2 = 1) (i i' : Fin (sz a)) :
    c ⟨a, i⟩ = c ⟨a, i'⟩ := by
  by_contra hne
  have h1 := strict c hc ⟨a, i⟩ L hs ho hodd
  have h2 := strict c hc ⟨a, i'⟩ L hs ho hodd
  have : c ⟨a, i'⟩ = !c ⟨a, i⟩ := by
    revert hne; cases c ⟨a, i⟩ <;> cases c ⟨a, i'⟩ <;> simp
  rw [this, Bool.not_not] at h2
  omega

/-! Neighbourhoods of the diagonal blocks. -/

def ND (k : ℕ) : Finset Blk := insert (T k) (insert (D' k) (insert (S k) (Uimg k)))
def NS (k : ℕ) : Finset Blk := insert (D k) (insert (S' k) (insert (X k) (Uimg k)))
def ND' (k : ℕ) : Finset Blk := insert (D k) (U'img k)
def NS' (k : ℕ) : Finset Blk := insert (S k) (U'img k)
def NX (k : ℕ) : Finset Blk := insert (S k) (Pimg k (k + 1))

lemma ND_adj (k : ℕ) : ∀ a ∈ ND k, badj (D k) a := by
  intro a ha
  simp only [ND, Uimg, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with rfl | rfl | rfl | ⟨j, _, rfl⟩ <;> simp [badj, E]
lemma ND_cov (k : ℕ) : ∀ a, badj (D k) a → 0 < sz a → a ∈ ND k := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [ND, Uimg] <;> try omega
  case U j k' => subst h; exact ⟨U_pos hp, rfl⟩

lemma NS_adj (k : ℕ) : ∀ a ∈ NS k, badj (S k) a := by
  intro a ha
  simp only [NS, Uimg, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with rfl | rfl | rfl | ⟨j, _, rfl⟩ <;> simp [badj, E]
lemma NS_cov (k : ℕ) : ∀ a, badj (S k) a → 0 < sz a → a ∈ NS k := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [NS, Uimg] <;> try omega
  case U j k' => subst h; exact ⟨U_pos hp, rfl⟩

lemma ND'_adj (k : ℕ) : ∀ a ∈ ND' k, badj (D' k) a := by
  intro a ha
  simp only [ND', U'img, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with rfl | ⟨j, _, rfl⟩ <;> simp [badj, E]
lemma ND'_cov (k : ℕ) : ∀ a, badj (D' k) a → 0 < sz a → a ∈ ND' k := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [ND', U'img] <;> try omega
  case U' j k' => subst h; exact ⟨U'_pos hp, rfl⟩

lemma NS'_adj (k : ℕ) : ∀ a ∈ NS' k, badj (S' k) a := by
  intro a ha
  simp only [NS', U'img, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with rfl | ⟨j, _, rfl⟩ <;> simp [badj, E]
lemma NS'_cov (k : ℕ) : ∀ a, badj (S' k) a → 0 < sz a → a ∈ NS' k := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [NS', U'img] <;> try omega
  case U' j k' => subst h; exact ⟨U'_pos hp, rfl⟩

lemma NX_adj (k : ℕ) : ∀ a ∈ NX k, badj (X k) a := by
  intro a ha
  simp only [NX, Pimg, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with rfl | ⟨j, _, rfl⟩ <;> simp [badj, E]
lemma NX_cov (k : ℕ) : ∀ a, badj (X k) a → 0 < sz a → a ∈ NX k := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [NX, Pimg] <;> try omega
  case P j k' i =>
    obtain ⟨rfl, rfl⟩ := h
    have := P_pos hp
    simpa [okP] using this.2

lemma sz_ND (k : ℕ) : ∑ a ∈ ND k, sz a = 16 * m k - 1 := by
  unfold ND
  rw [Finset.sum_insert (by simp [Uimg]), Finset.sum_insert (by simp [Uimg]),
    Finset.sum_insert (by simp [Uimg]), sz_Uimg]
  have := m_eq k
  simp only [sz]
  omega

lemma sz_NS (k : ℕ) : ∑ a ∈ NS k, sz a = 16 * m k - 1 := by
  unfold NS
  rw [Finset.sum_insert (by simp [Uimg]), Finset.sum_insert (by simp [Uimg]),
    Finset.sum_insert (by simp [Uimg]), sz_Uimg]
  have := m_eq k
  simp only [sz]
  omega


lemma sum_ND (k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ ND k, f a = f (T k) + f (D' k) + f (S k) + ∑ a ∈ Uimg k, f a := by
  unfold ND
  rw [Finset.sum_insert (by simp [Uimg]), Finset.sum_insert (by simp [Uimg]),
    Finset.sum_insert (by simp [Uimg])]
  ring
lemma sum_NS (k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ NS k, f a = f (D k) + f (S' k) + f (X k) + ∑ a ∈ Uimg k, f a := by
  unfold NS
  rw [Finset.sum_insert (by simp [Uimg]), Finset.sum_insert (by simp [Uimg]),
    Finset.sum_insert (by simp [Uimg])]
  ring
lemma sum_ND' (k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ ND' k, f a = f (D k) + ∑ a ∈ U'img k, f a := by
  unfold ND'; rw [Finset.sum_insert (by simp [U'img])]
lemma sum_NS' (k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ NS' k, f a = f (S k) + ∑ a ∈ U'img k, f a := by
  unfold NS'; rw [Finset.sum_insert (by simp [U'img])]
lemma sum_NX (k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ NX k, f a = f (S k) + ∑ a ∈ Pimg k (k + 1), f a := by
  unfold NX; rw [Finset.sum_insert (by simp [Pimg])]

lemma sum_cnt_Uimg_le (c : V → Bool) (k : ℕ) (y : Bool) :
    ∑ a ∈ Uimg k, cnt c a y ≤ m k - 1 := by
  have h1 := sum_cnt_le c (Uimg k) y
  rw [sz_Uimg] at h1
  have := m_eq k
  omega
lemma sum_cnt_U'img_le (c : V → Bool) (k : ℕ) (y : Bool) :
    ∑ a ∈ U'img k, cnt c a y ≤ m k - 1 := by
  have h1 := sum_cnt_le c (U'img k) y
  rw [sz_U'img] at h1
  have := m_eq k
  omega

/-! Lemma 1: the diagonal. -/

section diag

variable (c : V → Bool) (hc : Unfriendly G c)

lemma szD_pos (k : ℕ) : 0 < sz (D k) := by simp only [sz]; have := m_pos k; omega
lemma szS_pos (k : ℕ) : 0 < sz (S k) := by simp only [sz]; have := m_pos k; omega

/-- colour of `D k` and of `S k` -/
def colD (k : ℕ) : Bool := c ⟨D k, ⟨0, szD_pos k⟩⟩
def colS (k : ℕ) : Bool := c ⟨S k, ⟨0, szS_pos k⟩⟩

include hc

lemma D_mono (k : ℕ) : Mono c (D k) (colD c k) := by
  intro i
  apply odd_mono c hc (D k) (ND k) (ND_adj k) (ND_cov k)
  rw [sz_ND]; have := m_pos k; omega

lemma S_mono (k : ℕ) : Mono c (S k) (colS c k) := by
  intro i
  apply odd_mono c hc (S k) (NS k) (NS_adj k) (NS_cov k)
  rw [sz_NS]; have := m_pos k; omega

lemma D'_mono (k : ℕ) : Mono c (D' k) (!colD c k) := by
  intro i
  by_contra hne
  have hv : c ⟨D' k, i⟩ = colD c k := by
    revert hne; cases c ⟨D' k, i⟩ <;> cases colD c k <;> simp
  have h := core c hc ⟨D' k, i⟩ {D k} (ND' k)
    (by intro a ha; simp at ha; subst ha; simp [badj, E]) (ND'_cov k)
  rw [Finset.sum_singleton, sum_ND', hv, cnt_mono c _ _ (D_mono c hc k),
    cnt_mono' c _ _ (D_mono c hc k)] at h
  have := sum_cnt_U'img_le c k (!colD c k)
  simp only [sz] at h
  have := m_pos k
  omega

lemma S'_mono (k : ℕ) : Mono c (S' k) (!colS c k) := by
  intro i
  by_contra hne
  have hv : c ⟨S' k, i⟩ = colS c k := by
    revert hne; cases c ⟨S' k, i⟩ <;> cases colS c k <;> simp
  have h := core c hc ⟨S' k, i⟩ {S k} (NS' k)
    (by intro a ha; simp at ha; subst ha; simp [badj, E]) (NS'_cov k)
  rw [Finset.sum_singleton, sum_NS', hv, cnt_mono c _ _ (S_mono c hc k),
    cnt_mono' c _ _ (S_mono c hc k)] at h
  have := sum_cnt_U'img_le c k (!colS c k)
  simp only [sz] at h
  have := m_pos k
  omega

end diag

lemma sum_cnt_of_mono (c : V → Bool) (L : Finset Blk) (y : Bool) (h : ∀ a ∈ L, Mono c a y) :
    ∑ a ∈ L, cnt c a y = ∑ a ∈ L, sz a :=
  Finset.sum_congr rfl (fun a ha => cnt_mono c a y (h a ha))

lemma sum_cnt_of_mono' (c : V → Bool) (L : Finset Blk) (y : Bool) (h : ∀ a ∈ L, Mono c a y) :
    ∑ a ∈ L, cnt c a (!y) = 0 :=
  Finset.sum_eq_zero (fun a ha => cnt_mono' c a y (h a ha))

lemma sz_Pimg_succ (k : ℕ) : ∑ a ∈ Pimg k (k + 1), sz a = 4 * m k + 1 := by
  have := sz_Pimg (j := k) (k := k + 1) (by omega)
  simpa using this

/-! Lemma 2. -/

section test

variable (c : V → Bool) (hc : Unfriendly G c)
include hc

lemma X_mono (k : ℕ) (x : Bool) (hP : ∀ a ∈ Pimg k (k + 1), Mono c a x) :
    Mono c (X k) (!x) := by
  intro t
  by_contra hne
  have hv : c ⟨X k, t⟩ = x := by
    revert hne; cases c ⟨X k, t⟩ <;> cases x <;> simp
  have h := core c hc ⟨X k, t⟩ (Pimg k (k + 1)) (NX k)
    (fun a ha => NX_adj k a (by simp [NX, ha])) (NX_cov k)
  rw [sum_NX, hv, sum_cnt_of_mono c _ x hP, sum_cnt_of_mono' c _ x hP, sz_Pimg_succ] at h
  have := cnt_le c (S k) (!x)
  simp only [sz] at this
  omega

lemma test1 (k : ℕ) (x : Bool) (hP : ∀ a ∈ Pimg k (k + 1), Mono c a x) :
    colS c k = x := by
  by_contra hne
  have hv : colS c k = !x := by
    revert hne; cases colS c k <;> cases x <;> simp
  have hX := X_mono c hc k x hP
  have h := core c hc ⟨S k, ⟨0, szS_pos k⟩⟩ {X k} (NS k)
    (by intro a ha; simp at ha; subst ha; simp [badj, E]) (NS_cov k)
  rw [Finset.sum_singleton, sum_NS] at h
  have hv' : c ⟨S k, ⟨0, szS_pos k⟩⟩ = !x := hv
  rw [hv', Bool.not_not, cnt_mono c _ _ hX, cnt_mono'' c _ _ hX] at h
  have h1 := cnt_le c (D k) x
  have h2 := cnt_le c (S' k) x
  have h3 := sum_cnt_Uimg_le c k x
  simp only [sz] at h h1 h2
  have := m_pos k
  omega

lemma test2 (k : ℕ) (hT : Mono c (T k) (!colS c k)) : colD c k = colS c k := by
  by_contra hne
  have hv : colD c k = !colS c k := by
    revert hne; cases colD c k <;> cases colS c k <;> simp
  have h := core c hc ⟨D k, ⟨0, szD_pos k⟩⟩ {T k} (ND k)
    (by intro a ha; simp at ha; subst ha; simp [badj, E]) (ND_cov k)
  rw [Finset.sum_singleton, sum_ND] at h
  have hv' : c ⟨D k, ⟨0, szD_pos k⟩⟩ = !colS c k := hv
  rw [hv', Bool.not_not, cnt_mono c _ _ hT, cnt_mono'' c _ _ hT,
    cnt_mono c _ _ (S_mono c hc k)] at h
  have h2 := cnt_le c (D' k) (colS c k)
  have h3 := sum_cnt_Uimg_le c k (colS c k)
  simp only [sz] at h h2
  have := m_pos k
  omega

lemma test3 (k : ℕ) (hyes : colD c k = colS c k) :
    cnt c (T k) (colS c k) < cnt c (T k) (!colS c k) := by
  have h := core c hc ⟨D k, ⟨0, szD_pos k⟩⟩ (ND k) (ND k) (ND_adj k) (ND_cov k)
  rw [sum_ND, sum_ND] at h
  have hv' : c ⟨D k, ⟨0, szD_pos k⟩⟩ = colS c k := hyes
  rw [hv'] at h
  have hD' := D'_mono c hc k
  rw [hyes] at hD'
  rw [cnt_mono c _ _ (S_mono c hc k), cnt_mono' c _ _ (S_mono c hc k),
    cnt_mono c _ _ hD'] at h
  have e1 := cnt_mono' c _ _ hD'
  rw [Bool.not_not] at e1
  rw [e1] at h
  have h3 := sum_cnt_Uimg_le c k (!colS c k)
  simp only [sz] at h
  have := m_pos k
  omega

end test

/-! Neighbourhoods inside the rows. -/

def W (j k : ℕ) : Finset Blk := (Pimg j k ∪ Rimg j k) ∪ Pimg j (k + 1)
def NU (j k : ℕ) : Finset Blk := insert (D k) (insert (S k) (W j k))
def NU' (j k : ℕ) : Finset Blk := insert (D' k) (insert (S' k) (W j k))
def NR (j k i : ℕ) : Finset Blk := insert (T j) (insert (U j k) (insert (U' j k) {P j k i}))

lemma disj_W (j k : ℕ) : Disjoint (Pimg j k ∪ Rimg j k) (Pimg j (k + 1)) := by
  rw [Finset.disjoint_left]; intro a ha hb
  simp [Pimg, Rimg] at ha hb
  obtain ⟨i', _, rfl⟩ := hb
  rcases ha with ⟨i, _, h⟩ | ⟨i, _, h⟩ <;> simp at h

lemma sum_W (j k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ W j k, f a = ∑ a ∈ Pimg j k ∪ Rimg j k, f a + ∑ a ∈ Pimg j (k + 1), f a := by
  unfold W; rw [Finset.sum_union (disj_W j k)]

lemma sz_W {j k : ℕ} (hjk : j < k) : ∑ a ∈ W j k, sz a = b k + (4 * m k + 1) := by
  rw [sum_W, sz_cell hjk]
  have := sz_Pimg (j := j) (k := k + 1) (by omega)
  simpa using this

lemma sum_NU (j k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ NU j k, f a = f (D k) + f (S k) + ∑ a ∈ W j k, f a := by
  unfold NU
  rw [Finset.sum_insert (by simp [W, Pimg, Rimg]), Finset.sum_insert (by simp [W, Pimg, Rimg])]
  ring
lemma sum_NU' (j k : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ NU' j k, f a = f (D' k) + f (S' k) + ∑ a ∈ W j k, f a := by
  unfold NU'
  rw [Finset.sum_insert (by simp [W, Pimg, Rimg]), Finset.sum_insert (by simp [W, Pimg, Rimg])]
  ring
lemma sum_NR (j k i : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ NR j k i, f a = f (T j) + f (U j k) + f (U' j k) + f (P j k i) := by
  unfold NR
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  ring

lemma NU_adj (j k : ℕ) : ∀ a ∈ NU j k, badj (U j k) a := by
  intro a ha
  simp only [NU, W, Pimg, Rimg, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range] at ha
  rcases ha with rfl | rfl | ((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) <;> simp [badj, E]
lemma NU_cov (j k : ℕ) : ∀ a, badj (U j k) a → 0 < sz a → a ∈ NU j k := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [NU, W, Pimg, Rimg] <;> try omega
  case P j' k' i =>
    have := P_pos hp
    unfold okP at this
    obtain ⟨rfl, rfl | rfl⟩ := h
    · left; exact ⟨by omega, rfl, rfl⟩
    · right; simpa using this.2
  case R j' k' i =>
    have := R_pos hp
    unfold okP at this
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, rfl, rfl⟩
lemma NU'_adj (j k : ℕ) : ∀ a ∈ NU' j k, badj (U' j k) a := by
  intro a ha
  simp only [NU', W, Pimg, Rimg, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range] at ha
  rcases ha with rfl | rfl | ((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) <;> simp [badj, E]
lemma NU'_cov (j k : ℕ) : ∀ a, badj (U' j k) a → 0 < sz a → a ∈ NU' j k := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [NU', W, Pimg, Rimg] <;> try omega
  case P j' k' i =>
    have := P_pos hp
    unfold okP at this
    obtain ⟨rfl, rfl | rfl⟩ := h
    · left; exact ⟨by omega, rfl, rfl⟩
    · right; simpa using this.2
  case R j' k' i =>
    have := R_pos hp
    unfold okP at this
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, rfl, rfl⟩

lemma NR_adj (j k i : ℕ) : ∀ a ∈ NR j k i, badj (R j k i) a := by
  intro a ha
  simp only [NR, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> simp [badj, E]
lemma NR_cov (j k i : ℕ) : ∀ a, badj (R j k i) a → 0 < sz a → a ∈ NR j k i := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [NR] <;> omega


def NP1 (j i : ℕ) : Finset Blk := insert (R j (j + 1) i) (insert (U j (j + 1)) (insert (U' j (j + 1)) {X j}))
def NP2 (j k i : ℕ) : Finset Blk :=
  insert (R j k i) (insert (U j k) (insert (U' j k) (insert (U j (k - 1)) {U' j (k - 1)})))

lemma NP1_adj (j i : ℕ) : ∀ a ∈ NP1 j i, badj (P j (j + 1) i) a := by
  intro a ha
  simp only [NP1, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> simp [badj, E]
lemma NP1_cov (j i : ℕ) : ∀ a, badj (P j (j + 1) i) a → 0 < sz a → a ∈ NP1 j i := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [NP1]
  case U j' k' =>
    have := U_pos hp
    omega
  case U' j' k' =>
    have := U'_pos hp
    omega
  all_goals omega

lemma NP2_adj {j k : ℕ} (i : ℕ) (hk : j + 1 < k) : ∀ a ∈ NP2 j k i, badj (P j k i) a := by
  intro a ha
  simp only [NP2, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [badj, E] <;> omega
lemma NP2_cov {j k : ℕ} (i : ℕ) (hk : j + 1 < k) :
    ∀ a, badj (P j k i) a → 0 < sz a → a ∈ NP2 j k i := by
  intro a h hp
  cases a <;> simp [badj, E] at h <;> simp [NP2] <;> omega

lemma sum_NP1 (j i : ℕ) (f : Blk → ℕ) :
    ∑ a ∈ NP1 j i, f a = f (R j (j + 1) i) + f (U j (j + 1)) + f (U' j (j + 1)) + f (X j) := by
  unfold NP1
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  ring
lemma sum_NP2 {j k : ℕ} (i : ℕ) (hk : j + 1 < k) (f : Blk → ℕ) :
    ∑ a ∈ NP2 j k i, f a =
      f (R j k i) + f (U j k) + f (U' j k) + f (U j (k - 1)) + f (U' j (k - 1)) := by
  unfold NP2
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring


lemma b_pos {k : ℕ} (hk : 1 ≤ k) : 0 < b k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [b_succ]; positivity

lemma szU_pos {j k : ℕ} (h : j < k) : 0 < sz (U j k) := by
  simp only [sz, h, ite_true]; exact b_pos (by omega)

lemma szU_le (j k : ℕ) : sz (U j k) ≤ b k := by
  simp only [sz]; split_ifs <;> omega
lemma szU'_le (j k : ℕ) : sz (U' j k) ≤ b k := by
  simp only [sz]; split_ifs <;> omega

lemma b_le' (k : ℕ) : b k ≤ m k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [b_zero, m_zero]
  · have := b_le k hk; omega

lemma cnt_pair (c : V → Bool) (a1 a2 : Blk) (x : Bool) (h1 : Mono c a1 x) (h2 : Mono c a2 (!x))
    (hsz : sz a1 = sz a2) (y : Bool) : cnt c a1 y + cnt c a2 y = sz a1 := by
  by_cases hy : y = x
  · subst hy; rw [cnt_mono c _ _ h1, cnt_mono'' c _ _ h2]; omega
  · have : y = !x := by cases y <;> cases x <;> simp_all
    subst this; rw [cnt_mono' c _ _ h1, cnt_mono c _ _ h2]; omega

lemma bool_strict_eq (q : Bool → ℕ) (a a' : Bool) (h : q a < q (!a)) (h' : q a' < q (!a')) :
    a = a' := by
  cases a <;> cases a' <;> simp_all <;> omega

lemma sum_pair_UU (j k : ℕ) (f : Blk → ℕ) : ∑ a ∈ ({U j k, U' j k} : Finset Blk), f a = f (U j k) + f (U' j k) :=
  Finset.sum_pair (by simp)

section switch

variable (c : V → Bool) (hc : Unfriendly G c)
include hc

lemma no_U_strict {j k : ℕ} (hjk : j < k) (hno : colD c k ≠ colS c k) (t : Fin (sz (U j k))) :
    ∑ a ∈ W j k, cnt c a (c ⟨U j k, t⟩) < ∑ a ∈ W j k, cnt c a (!c ⟨U j k, t⟩) := by
  have hodd : (∑ a ∈ NU j k, sz a) % 2 = 1 := by
    rw [sum_NU, sz_W hjk]; simp only [sz]; have := b_even k; omega
  have h := strict c hc ⟨U j k, t⟩ (NU j k) (NU_adj j k) (NU_cov j k) hodd
  rw [sum_NU, sum_NU] at h
  have hS : Mono c (S k) (!colD c k) := by
    have := S_mono c hc k
    have e : colS c k = !colD c k := by
      revert hno; cases colD c k <;> cases colS c k <;> simp
    rwa [e] at this
  have p1 := cnt_pair c (D k) (S k) _ (D_mono c hc k) hS rfl (c ⟨U j k, t⟩)
  have p2 := cnt_pair c (D k) (S k) _ (D_mono c hc k) hS rfl (!c ⟨U j k, t⟩)
  omega

lemma no_U'_strict {j k : ℕ} (hjk : j < k) (hno : colD c k ≠ colS c k) (t : Fin (sz (U' j k))) :
    ∑ a ∈ W j k, cnt c a (c ⟨U' j k, t⟩) < ∑ a ∈ W j k, cnt c a (!c ⟨U' j k, t⟩) := by
  have hodd : (∑ a ∈ NU' j k, sz a) % 2 = 1 := by
    rw [sum_NU', sz_W hjk]; simp only [sz]; have := b_even k; omega
  have h := strict c hc ⟨U' j k, t⟩ (NU' j k) (NU'_adj j k) (NU'_cov j k) hodd
  rw [sum_NU', sum_NU'] at h
  have hS' : Mono c (S' k) (colD c k) := by
    have := S'_mono c hc k
    have e : colS c k = !colD c k := by
      revert hno; cases colD c k <;> cases colS c k <;> simp
    rwa [e, Bool.not_not] at this
  have p1 := cnt_pair c (S' k) (D' k) _ hS' (D'_mono c hc k) rfl (c ⟨U' j k, t⟩)
  have p2 := cnt_pair c (S' k) (D' k) _ hS' (D'_mono c hc k) rfl (!c ⟨U' j k, t⟩)
  omega

lemma no_UU_mono {j k : ℕ} (hjk : j < k) (hno : colD c k ≠ colS c k) :
    ∃ z, Mono c (U j k) z ∧ Mono c (U' j k) z ∧
      ∑ a ∈ W j k, cnt c a z < ∑ a ∈ W j k, cnt c a (!z) := by
  refine ⟨c ⟨U j k, ⟨0, szU_pos hjk⟩⟩, ?_, ?_, no_U_strict c hc hjk hno _⟩
  · intro t
    exact bool_strict_eq (fun y => ∑ a ∈ W j k, cnt c a y) _ _
      (no_U_strict c hc hjk hno t) (no_U_strict c hc hjk hno _)
  · intro t
    exact bool_strict_eq (fun y => ∑ a ∈ W j k, cnt c a y) _ _
      (no_U'_strict c hc hjk hno t) (no_U_strict c hc hjk hno _)

lemma cell_mono {j k : ℕ} (hjk : j < k) (z : Bool) (hU : Mono c (U j k) z)
    (hU' : Mono c (U' j k) z) : ∀ a ∈ Pimg j k ∪ Rimg j k, Mono c a (!z) := by
  have hbk : b k = 2 * (4 * m (k - 1) + 1) ^ 2 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [b_succ]
  have hszU : sz (U j k) = b k := by simp [sz, hjk]
  have hszU' : sz (U' j k) = b k := by simp [sz, hjk]
  have hm' := m_pos (k - 1)
  intro a ha
  simp only [Pimg, Rimg, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · -- an output
    intro t
    by_contra hne
    have hv : c ⟨P j k i, t⟩ = z := by
      revert hne; cases c ⟨P j k i, t⟩ <;> cases z <;> simp
    have hok : okP j k i := ⟨hjk, hi⟩
    rcases Nat.lt_or_ge (j + 1) k with hk | hk
    · have h := core c hc ⟨P j k i, t⟩ {U j k, U' j k} (NP2 j k i)
        (fun a ha => NP2_adj i hk a (by simp at ha; rcases ha with rfl | rfl <;> simp [NP2]))
        (NP2_cov i hk)
      rw [sum_pair_UU, sum_NP2 i hk, hv, cnt_mono c _ _ hU, cnt_mono c _ _ hU',
        cnt_mono' c _ _ hU, cnt_mono' c _ _ hU'] at h
      have e1 := cnt_le c (R j k i) (!z)
      have e2 := cnt_le c (U j (k - 1)) (!z)
      have e3 := cnt_le c (U' j (k - 1)) (!z)
      have e4 := szU_le j (k - 1)
      have e5 := szU'_le j (k - 1)
      have e6 := b_le (k - 1) (by omega)
      have e7 : sz (R j k i) = 8 * m (k - 1) + 1 := by simp [sz, hok]
      rw [hszU, hszU', hbk] at h
      nlinarith
    · have hk' : k = j + 1 := by omega
      subst hk'
      have h := core c hc ⟨P j (j + 1) i, t⟩ {U j (j + 1), U' j (j + 1)} (NP1 j i)
        (fun a ha => NP1_adj j i a (by simp at ha; rcases ha with rfl | rfl <;> simp [NP1]))
        (NP1_cov j i)
      rw [sum_pair_UU, sum_NP1, hv, cnt_mono c _ _ hU, cnt_mono c _ _ hU',
        cnt_mono' c _ _ hU, cnt_mono' c _ _ hU'] at h
      have e1 := cnt_le c (R j (j + 1) i) (!z)
      have e2 := cnt_le c (X j) (!z)
      have e7 : sz (R j (j + 1) i) = 8 * m j + 1 := by simp [sz, hok]
      have e8 : sz (X j) = 8 * m j := rfl
      rw [hszU, hszU', hbk] at h
      simp only [Nat.add_sub_cancel] at h e7 hm'
      nlinarith
  · -- a reader
    intro t
    by_contra hne
    have hv : c ⟨R j k i, t⟩ = z := by
      revert hne; cases c ⟨R j k i, t⟩ <;> cases z <;> simp
    have h := core c hc ⟨R j k i, t⟩ {U j k, U' j k} (NR j k i)
      (fun a ha => NR_adj j k i a (by simp at ha; rcases ha with rfl | rfl <;> simp [NR]))
      (NR_cov j k i)
    rw [sum_pair_UU, sum_NR, hv, cnt_mono c _ _ hU, cnt_mono c _ _ hU',
      cnt_mono' c _ _ hU, cnt_mono' c _ _ hU'] at h
    have e1 := cnt_le c (T j) (!z)
    have e2 := cnt_le c (P j k i) (!z)
    have e3 : sz (P j k i) ≤ 1 := by simp only [sz]; split_ifs <;> omega
    have e4 : sz (T j) = 8 * m j := rfl
    have e5 := m_mono (show j ≤ k - 1 by omega)
    rw [hszU, hszU', hbk] at h
    nlinarith

lemma switch_no {j k : ℕ} (hjk : j < k) (hno : colD c k ≠ colS c k) :
    ∃ w, (∀ a ∈ Pimg j k ∪ Rimg j k, Mono c a w) ∧
      ∀ y, (∀ a ∈ Pimg j (k + 1), Mono c a y) → w = y := by
  obtain ⟨z, hU, hU', hQ⟩ := no_UU_mono c hc hjk hno
  have hcell := cell_mono c hc hjk z hU hU'
  refine ⟨!z, hcell, ?_⟩
  intro y hy
  by_contra hne
  have hyz : y = z := by revert hne; cases y <;> cases z <;> simp
  subst hyz
  rw [sum_W, sum_W] at hQ
  have a1 : ∑ a ∈ Pimg j k ∪ Rimg j k, cnt c a y = 0 := by
    have := sum_cnt_of_mono' c _ (!y) hcell; rwa [Bool.not_not] at this
  have a2 := sum_cnt_of_mono c _ (!y) hcell
  have a3 := sum_cnt_of_mono c _ y hy
  have a4 := sum_cnt_of_mono' c _ y hy
  rw [a1, a2, a3, a4, sz_cell hjk] at hQ
  have := sz_Pimg (j := j) (k := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at this
  have := b_le k (by omega)
  omega

lemma yes_U {j k : ℕ} (hjk : j < k) (hyes : colD c k = colS c k) :
    Mono c (U j k) (!colS c k) ∧ Mono c (U' j k) (colS c k) := by
  have hD : Mono c (D k) (colS c k) := by rw [← hyes]; exact D_mono c hc k
  have hS := S_mono c hc k
  have hD' : Mono c (D' k) (!colS c k) := by rw [← hyes]; exact D'_mono c hc k
  have hS' := S'_mono c hc k
  have hW := sum_cnt_le c (W j k)
  rw [sz_W hjk] at hW
  have hb := b_le k (by omega)
  constructor
  · intro t
    by_contra hne
    have hv : c ⟨U j k, t⟩ = colS c k := by
      revert hne; cases c ⟨U j k, t⟩ <;> cases colS c k <;> simp
    have h := core c hc ⟨U j k, t⟩ {D k, S k} (NU j k)
      (fun a ha => NU_adj j k a (by simp at ha; rcases ha with rfl | rfl <;> simp [NU]))
      (NU_cov j k)
    rw [Finset.sum_pair (by simp), sum_NU, hv, cnt_mono c _ _ hD, cnt_mono c _ _ hS,
      cnt_mono' c _ _ hD, cnt_mono' c _ _ hS] at h
    have := hW (!colS c k)
    simp only [sz] at h
    omega
  · intro t
    by_contra hne
    have hv : c ⟨U' j k, t⟩ = !colS c k := by
      revert hne; cases c ⟨U' j k, t⟩ <;> cases colS c k <;> simp
    have h := core c hc ⟨U' j k, t⟩ {D' k, S' k} (NU' j k)
      (fun a ha => NU'_adj j k a (by simp at ha; rcases ha with rfl | rfl <;> simp [NU']))
      (NU'_cov j k)
    rw [Finset.sum_pair (by simp), sum_NU', hv, cnt_mono c _ _ hD', cnt_mono c _ _ hS',
      Bool.not_not, cnt_mono'' c _ _ hD', cnt_mono'' c _ _ hS'] at h
    have := hW (colS c k)
    simp only [sz] at h
    have := m_pos k
    omega

lemma switch_yes {j k : ℕ} (hjk : j < k) (hyes : colD c k = colS c k) (w : Bool)
    (hmaj : cnt c (T j) (!w) < cnt c (T j) w) : ∀ a ∈ Pimg j k, Mono c a w := by
  obtain ⟨hU, hU'⟩ := yes_U c hc hjk hyes
  have hszU : sz (U j k) = b k := by simp [sz, hjk]
  have hszU' : sz (U' j k) = b k := by simp [sz, hjk]
  have pair : ∀ y, cnt c (U' j k) y + cnt c (U j k) y = b k := by
    intro y
    have := cnt_pair c (U' j k) (U j k) _ hU' hU (by rw [hszU, hszU']) y
    rwa [hszU'] at this
  have hT := cnt_add c (T j) w
  have hTs : sz (T j) = 8 * m j := rfl
  -- readers of every valid output take colour `!w`
  have hR : ∀ i, i < 4 * m (k - 1) + 1 → Mono c (R j k i) (!w) := by
    intro i hi t
    by_contra hne
    have hv : c ⟨R j k i, t⟩ = w := by
      revert hne; cases c ⟨R j k i, t⟩ <;> cases w <;> simp
    have h := core c hc ⟨R j k i, t⟩ (NR j k i) (NR j k i) (NR_adj j k i) (NR_cov j k i)
    rw [sum_NR, sum_NR, hv] at h
    have p1 := pair w
    have p2 := pair (!w)
    have hP := cnt_add c (P j k i) w
    have hPs : sz (P j k i) = 1 := by simp [sz, okP, hjk, hi]
    omega
  intro a ha
  simp only [Pimg, Finset.mem_image, Finset.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  have hRi := hR i hi
  have hRs : sz (R j k i) = 8 * m (k - 1) + 1 := by simp [sz, okP, hjk, hi]
  intro t
  by_contra hne
  have hv : c ⟨P j k i, t⟩ = !w := by
    revert hne; cases c ⟨P j k i, t⟩ <;> cases w <;> simp
  rcases Nat.lt_or_ge (j + 1) k with hk | hk
  · have h := core c hc ⟨P j k i, t⟩ (NP2 j k i) (NP2 j k i) (NP2_adj i hk) (NP2_cov i hk)
    rw [sum_NP2 i hk, sum_NP2 i hk, hv, Bool.not_not, cnt_mono c _ _ hRi, cnt_mono'' c _ _ hRi] at h
    have p1 := pair w
    have p2 := pair (!w)
    have e2 := cnt_le c (U j (k - 1)) w
    have e3 := cnt_le c (U' j (k - 1)) w
    have e4 := szU_le j (k - 1)
    have e5 := szU'_le j (k - 1)
    have e6 := b_le (k - 1) (by omega)
    omega
  · have hk' : k = j + 1 := by omega
    subst hk'
    have h := core c hc ⟨P j (j + 1) i, t⟩ (NP1 j i) (NP1 j i) (NP1_adj j i) (NP1_cov j i)
    rw [sum_NP1, sum_NP1, hv, Bool.not_not, cnt_mono c _ _ hRi, cnt_mono'' c _ _ hRi] at h
    have p1 := pair w
    have p2 := pair (!w)
    have e2 := cnt_le c (X j) w
    have e8 : sz (X j) = 8 * m j := rfl
    simp only [Nat.add_sub_cancel] at hRs
    omega

end switch

/-! The terminals and the main lemma. -/

section main

variable (c : V → Bool) (hc : Unfriendly G c)
include hc

lemma terminal (k : ℕ) (x : Bool) (hR : ∀ l, k < l → ∀ a ∈ Rimg k l, Mono c a x)
    (t : Fin (sz (T k))) : c ⟨T k, t⟩ ≠ x := by
  intro hv
  have h := hc ⟨T k, t⟩
  have hpos : ∀ n : ℕ, 0 < sz (R k (k + 1 + n) 0) := by
    intro n
    have : k < k + 1 + n := by omega
    simp [sz, okP, this]
  let f : ℕ → {w : V // G.Adj ⟨T k, t⟩ w ∧ c w = c ⟨T k, t⟩} := fun n =>
    ⟨⟨R k (k + 1 + n) 0, ⟨0, hpos n⟩⟩, by
      refine ⟨by simp [G_adj, badj, E], ?_⟩
      rw [hv]
      apply hR (k + 1 + n) (by omega)
      simp [Rimg]⟩
  have hf : Function.Injective f := by
    intro n n' hnn
    have := congrArg (fun w => w.1.1) hnn
    simp [f] at this
    exact this
  have h1 : Cardinal.aleph0 ≤ Cardinal.mk {w : V // G.Adj ⟨T k, t⟩ w ∧ c w = c ⟨T k, t⟩} := by
    rw [← Cardinal.mk_nat]; exact Cardinal.mk_le_of_injective hf
  classical
  let Fd : Finset V := (Finset.univ : Finset (Fin (sz (D k)))).image (fun i => (⟨D k, i⟩ : V))
  have h2 : Cardinal.mk {w : V // G.Adj ⟨T k, t⟩ w ∧ c w ≠ c ⟨T k, t⟩} ≤ (Fd.card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset, ← Finset.coe_sort_coe]
    show Cardinal.mk ({w | G.Adj ⟨T k, t⟩ w ∧ c w ≠ c ⟨T k, t⟩} : Set V) ≤ Cardinal.mk ((↑Fd : Set V))
    apply Cardinal.mk_le_mk_of_subset
    rintro ⟨a, i⟩ ⟨hadj, hcol⟩
    rw [G_adj] at hadj
    cases a <;> simp [badj, E] at hadj
    case D k' =>
      subst hadj
      simp [Fd]
    case R j' l i' =>
      subst hadj
      exfalso
      have hok := R_pos (Fin.pos i)
      apply hcol
      rw [hv]
      exact hR l hok.1 (R k l i') (by simp [Rimg]; have := hok.2; omega) i
  have h3 := h1.trans (h.trans h2)
  exact absurd h3 (not_le.mpr (Cardinal.natCast_lt_aleph0))

def Yes (k : ℕ) : Prop := colD c k = colS c k

lemma yes_imp (k : ℕ) (hy : Yes c k) : ∀ l, k < l → ¬ Yes c l := by
  intro l hl hyl
  classical
  have hex : ∃ l, k < l ∧ Yes c l := ⟨l, hl, hyl⟩
  let l0 := Nat.find hex
  have hl0 : k < l0 ∧ Yes c l0 := Nat.find_spec hex
  have hmin : ∀ q, q < l0 → ¬ (k < q ∧ Yes c q) := fun q hq => Nat.find_min hex hq
  set x := colS c k with hx
  have hmaj : cnt c (T k) (!(!x)) < cnt c (T k) (!x) := by
    rw [Bool.not_not]; exact test3 c hc k hy
  have hl0P := switch_yes c hc hl0.1 hl0.2 (!x) hmaj
  have key : ∀ n q, q + n = l0 → k < q → ∀ a ∈ Pimg k q, Mono c a (!x) := by
    intro n
    induction n with
    | zero => intro q hq _; simp at hq; subst hq; exact hl0P
    | succ n ih =>
      intro q hq hkq
      have hnext := ih (q + 1) (by omega) (by omega)
      have hno : colD c q ≠ colS c q := by
        intro hyq; exact hmin q (by omega) ⟨hkq, hyq⟩
      obtain ⟨w, hcell, hw⟩ := switch_no c hc hkq hno
      have := hw (!x) hnext
      subst this
      intro a ha
      exact hcell a (Finset.mem_union_left _ ha)
  have hP := key (l0 - (k + 1)) (k + 1) (by omega) (by omega)
  have := test1 c hc k (!x) hP
  rw [← hx] at this
  cases x <;> simp at this

lemma imp_yes (k : ℕ) (hno : ∀ l, k < l → ¬ Yes c l) : Yes c k := by
  have h : ∀ l, k < l → ∃ w, (∀ a ∈ Pimg k l ∪ Rimg k l, Mono c a w) ∧
      ∀ y, (∀ a ∈ Pimg k (l + 1), Mono c a y) → w = y :=
    fun l hl => switch_no c hc hl (hno l hl)
  choose! w hw1 hw2 using h
  have hconst : ∀ n, w (k + 1 + n) = w (k + 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      symm
      apply hw2 (k + 1 + n) (by omega)
      intro a ha
      have := hw1 (k + 1 + (n + 1)) (by omega) a
        (Finset.mem_union_left _ (by simpa [Nat.add_assoc] using ha))
      exact this
  have hP : ∀ a ∈ Pimg k (k + 1), Mono c a (w (k + 1)) :=
    fun a ha => hw1 (k + 1) (by omega) a (Finset.mem_union_left _ ha)
  have hS := test1 c hc k _ hP
  have hR : ∀ l, k < l → ∀ a ∈ Rimg k l, Mono c a (colS c k) := by
    intro l hl a ha
    have e := hconst (l - (k + 1))
    rw [show k + 1 + (l - (k + 1)) = l by omega] at e
    rw [hS, ← e]
    exact hw1 l hl a (Finset.mem_union_right _ ha)
  apply test2 c hc k
  intro t
  have := terminal c hc k (colS c k) hR t
  revert this; cases c ⟨T k, t⟩ <;> cases colS c k <;> simp

theorem no_unfriendly : False := by
  have key : ∀ k, Yes c k ↔ ∀ l, k < l → ¬ Yes c l :=
    fun k => ⟨yes_imp c hc k, imp_yes c hc k⟩
  by_cases h : ∃ k, Yes c k
  · obtain ⟨k, hk⟩ := h
    have h1 := (key k).1 hk
    have h2 : Yes c (k + 1) := (key (k + 1)).2 (fun l hl => h1 l (by omega))
    exact h1 (k + 1) (by omega) h2
  · simp only [not_exists] at h
    exact h 0 ((key 0).2 (fun l _ => h l))

end main

end UPCSol

theorem BR.solution : ¬ Boundless.Problems.Curated.UnfriendlyPartitionCountable.Goal := by
  intro hG
  obtain ⟨c, hc⟩ := hG UPCSol.V UPCSol.G
  exact UPCSol.no_unfriendly c hc
