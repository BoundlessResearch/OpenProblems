/-
Linear-query nonnegative submodular maximization with a knapsack.

A deterministic branching algorithm. Build many disjoint extensions of the
current set at decreasing prices, and recurse on each. Compare against an
unfilled extension, crediting the price of all the work done elsewhere.
A separate bounded search replaces the large items by cheap representatives.

The query accounting is explicit. In particular, a decision based on a
whole table of marginals costs a linear number of queries, not one query.
-/
import Boundless.Problems.Curated.LinearQueryKnapsackSubmodularQuarter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

open Boundless.Problems.Curated.LinearQueryKnapsackSubmodularQuarter
open Finset

namespace PriceSearch
noncomputable section
open Classical

variable {n : ℕ}
abbrev S (n : ℕ) := Finset (Fin n)
abbrev F (n : ℕ) := S n → ℝ
abbrev C (n : ℕ) := Fin n → ℝ
abbrev OK {n : ℕ} := @IsNonnegSubmodular n

/-- Bounded adaptive reads, in continuation form. -/
def Reads {α : Type} (d : ℕ) (a : F n → α) : Prop :=
  ∀ k (next : α → QTree n k), ∃ T : QTree n (k+d), ∀ f, T.eval f = (next (a f)).eval f

section
variable {α β : Type} {d d' : ℕ} {a : F n → α}

lemma Reads.pure (x : α) : Reads 0 (fun _ : F n => x) :=
  fun _ next => ⟨next x, fun _ => rfl⟩

lemma Reads.ask (x : S n) : Reads 1 (fun f : F n => f x) :=
  fun _ next => ⟨.query x next, fun _ => rfl⟩

lemma Reads.map (ha : Reads d a) (g : α → β) : Reads d (fun f => g (a f)) :=
  fun k next => ha k (fun z => next (g z))

lemma Reads.bind (ha : Reads d a) (g : α → F n → β) (hg : ∀ x, Reads d' (g x)) :
    Reads (d + d') (fun f => g (a f) f) := by
  intro k next
  choose R hR using fun x => hg x k next
  rw [Nat.add_comm d, ← Nat.add_assoc]
  obtain ⟨T,hT⟩ := ha (k+d') R
  exact ⟨T, fun f => (hT f).trans (hR _ f)⟩

lemma Reads.pair {b : F n → β} (ha : Reads d a) (hb : Reads d' b) :
    Reads (d + d') (fun f => (a f, b f)) :=
  ha.bind (fun x f => (x,b f)) (fun x => hb.map (Prod.mk x))

lemma Reads.le (ha : Reads d a) (h : d ≤ d') : Reads d' a := by
  induction d', h using Nat.le_induction with
  | base => exact ha
  | succ l _ ih =>
    intro k next
    obtain ⟨T,ht⟩ := ih k next
    exact ⟨.query ∅ (fun _ => T), fun f => ht f⟩

lemma Reads.table {ι : Type} [Fintype ι] [Inhabited α]
    (g : ι → F n → α) (hg : ∀ i, Reads d (g i)) :
    Reads (Fintype.card ι * d) (fun f i => g i f) := by
  suffices ∀ s : Finset ι, Reads (s.card*d)
      (fun (f : F n) i => if i ∈ s then g i f else default) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Reads.pure (n := n) (fun _ : ι => (default : α)))
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    have e : (fun (f : F n) j => if j ∈ insert i s then g j f else default) =
        fun (f : F n) => Function.update (fun j => if j ∈ s then g j f else default) i (g i f) := by
      funext f j
      by_cases h : j = i
      · subst j; simp
      · simp [h]
    rw [e]
    exact (ih.pair (hg i)).map (fun p => Function.update p.1 i p.2)

lemma Reads.loop {ι : Type} (l : List ι) (b : α) (step : ι → α → F n → α)
    (h : ∀ e x, Reads d (step e x)) :
    Reads (l.length*d) (fun f => l.foldl (fun x e => step e x f) b) := by
  induction l generalizing b with
  | nil => simpa using (Reads.pure (n := n) b)
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm]
    exact (h i b).bind (fun x f => l.foldl (fun z e => step e z f) x) ih

variable {ι : Type} [Fintype ι]

def top [Nonempty ι] (v : ι → ℝ) : ι :=
  (Finset.exists_max_image univ v univ_nonempty).choose

lemma top_le [Nonempty ι] (v : ι → ℝ) (i : ι) : v i ≤ v (top v) :=
  (Finset.exists_max_image univ v univ_nonempty).choose_spec.2 i (mem_univ i)

def best [Nonempty ι] (b : ι → S n) (f : F n) : S n := b (top fun i => f (b i))

lemma best_le [Nonempty ι] (b : ι → S n) (f : F n) (i : ι) : f (b i) ≤ f (best b f) :=
  top_le (fun j => f (b j)) i

lemma readBest [Nonempty ι] (b : ι → F n → S n) (hb : ∀ i, Reads d (b i)) :
    Reads (Fintype.card ι*d + Fintype.card ι) (fun f => best (fun i => b i f) f) := by
  apply (Reads.table b hb).bind (fun v f => best v f)
  intro v
  have h := Reads.table (fun i (f : F n) => f (v i)) (fun i => Reads.ask _)
  rw [mul_one] at h
  exact h.map (fun y => v (top y))

/-- Diminishing returns and a disjoint-extensions inequality. -/
def gain (f : F n) (x : S n) (e : Fin n) := f (insert e x) - f x

variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

lemma dr (hf : OK f) (h : x ⊆ y) (he : e ∉ y) : gain f y e ≤ gain f x e := by
  have a : insert e x ∪ y = insert e y := by rw [insert_union, union_eq_right.mpr h]
  have b : insert e x ∩ y = x := by rw [insert_inter_of_notMem he, inter_eq_left.mpr h]
  have z := hf.2 (insert e x) y
  rw [a,b] at z; unfold gain; linarith

lemma subadd (hf : OK f) (x y : S n) : f (x ∪ y) ≤ f x + f y :=
  (le_add_of_nonneg_right (hf.1 _)).trans (hf.2 x y)

lemma g_single (hf : OK f) (he : e ∉ x) : gain f x e ≤ f {e} := by
  have h := dr hf (empty_subset x) he
  change _ ≤ f (insert e ∅)
  unfold gain at *; linarith [hf.1 ∅]

lemma g_union (hf : OK f) (x y : S n) (e : Fin n) :
    f (insert e (x ∪ y)) ≤ f (x ∪ y) + max 0 (gain f x e) := by
  by_cases h : e ∈ x ∪ y
  · rw [insert_eq_of_mem h]; exact le_add_of_nonneg_right (le_max_left _ _)
  have b := (dr hf subset_union_left h).trans (le_max_right 0 _)
  unfold gain at *; linarith

omit [Fintype ι] in
lemma average (hf : OK f) (s : Finset ι) (z : S n) (A : ι → S n)
    (ha : ∀ i ∈ s, z ⊆ A i) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ∩ A j ⊆ z) :
    ((s.card : ℝ)-1) * f z ≤ ∑ i ∈ s, f (A i) := by
  suffices f (z ∪ s.biUnion A) + ((s.card : ℝ)-1)*f z ≤ ∑ i ∈ s, f (A i) from
    (le_add_of_nonneg_left (hf.1 _)).trans this
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := ha i (mem_insert_self _ _)
    have eq : A i ∩ (z ∪ s.biUnion A) = z := by
      apply Subset.antisymm _ (subset_inter hi' subset_union_left)
      intro u hu
      obtain ⟨h1,h2⟩ := mem_inter.mp hu
      rcases mem_union.mp h2 with h | h
      · exact h
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h
      exact hd i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
        (mem_inter.mpr ⟨h1,hj'⟩)
    have step := hf.2 (A i) (z ∪ s.biUnion A)
    rw [eq, union_left_comm] at step
    specialize ih (fun j h => ha _ (mem_insert_of_mem h))
      (fun j h k g => hd _ (mem_insert_of_mem h) _ (mem_insert_of_mem g))
    rw [sum_insert hi, card_insert_of_notMem hi, biUnion_insert, Nat.cast_add, Nat.cast_one]
    linarith

/-- Comparison scale V is only used in the analysis. -/
structure Param (c : C n) (B : ℝ) : Prop where
  pos : 0 < B
  cp : ∀ e, 0 < c e
  cb : ∀ e, c e ≤ B

structure Upper (c : C n) (B : ℝ) (f : F n) (V : ℝ) : Prop extends Param c B where
  good : OK f
  vp : 0 < V
  bound : ∀ x, cost c x ≤ B → f x ≤ V

@[simp] lemma cost_zero (c : C n) : cost c ∅ = 0 := sum_empty

lemma c_add (c : C n) (he : e ∉ x) : cost c (insert e x) = c e + cost c x := sum_insert he

lemma c_nonneg (hc : Param c B) (x : S n) : 0 ≤ cost c x :=
  sum_nonneg fun i _ => (hc.cp i).le

lemma c_mono (hc : Param c B) (h : x ⊆ y) : cost c x ≤ cost c y :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (hc.cp i).le)

lemma single (h : Upper c B f V) (i : Fin n) : f {i} ≤ V :=
  h.bound _ (by simpa [cost] using h.cb i)

end

section
variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

/- A common oracle sweep for both the scale estimate and the priced extensions. -/

variable {m : ℕ}
abbrev Bags (n m : ℕ) := Fin m → S n

def taken (A : Bags n m) := univ.biUnion A

def addTo (A : Bags n m) (i : Fin m) (e : Fin n) := Function.update A i (insert e (A i))

def delta (f : F n) (s : S n) (A : Bags n m) := ∑ i, (f (A i) - f s)

def load (c : C n) (s : S n) (A : Bags n m) := ∑ i, (cost c (A i) - cost c s)

def separate (s : S n) (A : Bags n m) := ∀ i j, i ≠ j → A i ∩ A j ⊆ s

variable {A : Bags n m} {i j : Fin m}

lemma in_taken (A : Bags n m) (i : Fin m) : A i ⊆ taken A :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩

lemma taken_add (A : Bags n m) (i : Fin m) (e : Fin n) :
    taken (addTo A i e) = insert e (taken A) := by
  ext u
  simp only [taken, mem_biUnion, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j = i
    · subst j; simp only [addTo,Function.update_self,mem_insert] at hj
      exact hj.imp_right fun g => ⟨i,g⟩
    · rw [addTo,Function.update_of_ne h] at hj; exact Or.inr ⟨j,hj⟩
  · rintro (rfl | ⟨j,hj⟩)
    · exact ⟨i, by simp [addTo]⟩
    · refine ⟨j, ?_⟩
      by_cases h : j = i
      · subst j; simp [addTo,hj]
      · simpa [addTo,h] using hj

lemma grow (A : Bags n m) (i : Fin m) (e : Fin n) (j : Fin m) : A j ⊆ addTo A i e j := by
  by_cases h : j = i
  · subst j; simp [addTo]
  · simp [addTo,h]

lemma sep_add {s : S n} (ha : separate s A) (he : e ∉ taken A) (i : Fin m) :
    separate s (addTo A i e) := by
  intro j k h u hu
  have hn (l : Fin m) : e ∉ A l := fun h' => he (in_taken A l h')
  obtain ⟨hj,hk⟩ := mem_inter.mp hu
  apply ha j k h
  by_cases hj' : j = i
  · subst j; simp only [addTo,Function.update_self,mem_insert] at hj
    rw [addTo, Function.update_of_ne (Ne.symm h)] at hk
    exact mem_inter.mpr ⟨hj.resolve_left (by rintro rfl; exact hn _ hk), hk⟩
  rw [addTo,Function.update_of_ne hj'] at hj
  by_cases hk' : k = i
  · subst k; simp only [addTo,Function.update_self,mem_insert] at hk
    exact mem_inter.mpr ⟨hj,hk.resolve_left (by rintro rfl; exact hn _ hj)⟩
  rw [addTo,Function.update_of_ne hk'] at hk
  exact mem_inter.mpr ⟨hj,hk⟩

lemma sum_edit (v : S n → ℝ) (A : Bags n m) (i : Fin m) (e : Fin n) :
    ∑ j, v (addTo A i e j) = (∑ j, v (A j)) + (v (insert e (A i)) - v (A i)) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single i]
  · simp [addTo]
  · intro j _ hj; simp [addTo,hj]
  · simp

lemma delta_add (f : F n) (s : S n) (A : Bags n m) (i : Fin m) (e : Fin n) :
    delta f s (addTo A i e) = delta f s A + gain f (A i) e := by
  unfold delta gain
  rw [sum_edit (fun x => f x - f s)]; ring

lemma load_add (c : C n) (s : S n) (i : Fin m) (he : e ∉ taken A) :
    load c s (addTo A i e) = load c s A + c e := by
  unfold load
  rw [sum_edit (fun x => cost c x - cost c s), c_add c (show e ∉ A i from fun h => he (in_taken A i h))]
  ring

structure Rule (n m : ℕ) where
  accept : Fin n → Prop
  live : Bags n m → Fin m → Prop
  price : Bags n m → Fin n → (Fin m → ℝ) → ℝ

def fee (R : Rule n m) (f : F n) (A : Bags n m) (e : Fin n) := R.price A e fun i => f (A i)

def takeStep (R : Rule n m) (A : Bags n m) (e : Fin n) (v g : Fin m → ℝ) : Bags n m :=
  let L := univ.filter (fun i => R.live A i)
  if h : R.accept e ∧ e ∉ taken A ∧ L.Nonempty then
    let i := (exists_max_image L g h.2.2).choose
    if R.price A e v ≤ g i then addTo A i e else A
  else A

def step (R : Rule n m) (e : Fin n) (A : Bags n m) (f : F n) :=
  takeStep R A e (fun i => f (A i)) (fun i => gain f (A i) e)

def sweep (R : Rule n m) (A : Bags n m) (f : F n) :=
  (univ : S n).toList.foldl (fun X e => step R e X f) A

lemma readSweep (R : Rule n m) (A : Bags n m) : Reads (n*(m+m)) (sweep R A) := by
  have h (e : Fin n) (X : Bags n m) : Reads (m+m) (step R e X) := by
    have table (Y : Bags n m) : Reads m (fun (f : F n) i => f (Y i)) := by
      simpa using Reads.table (fun i (f : F n) => f (Y i)) (fun i => Reads.ask _)
    exact ((table X).pair (table (fun i => insert e (X i)))).map
      (fun p => takeStep R X e p.1 (fun j => p.2 j - p.1 j))
  have z := Reads.loop (univ : S n).toList A (step R) h
  simp only [length_toList, card_univ, Fintype.card_fin] at z
  exact z

structure Add (R : Rule n m) (f : F n) (A : Bags n m) (e : Fin n) (i : Fin m) : Prop where
  accept : R.accept e
  fresh : e ∉ taken A
  live : R.live A i
  priced : fee R f A e ≤ gain f (A i) e
  high : ∀ j, R.live A j → gain f (A j) e ≤ gain f (A i) e

def Seen (R : Rule n m) (f : F n) (A : Bags n m) (e : Fin n) : Prop :=
  R.accept e → e ∉ taken A → ∀ j, R.live A j → gain f (A j) e ≤ fee R f A e

lemma step_cases (R : Rule n m) (f : F n) (A : Bags n m) (e : Fin n) :
    (step R e A f = A ∧ Seen R f A e) ∨ ∃ i, step R e A f = addTo A i e ∧ Add R f A e i := by
  let L := univ.filter (fun i => R.live A i)
  by_cases h : R.accept e ∧ e ∉ taken A ∧ L.Nonempty
  · let g := fun i => gain f (A i) e
    let i := (exists_max_image L g h.2.2).choose
    have hs : i ∈ L ∧ ∀ j ∈ L, g j ≤ g i := (exists_max_image L g h.2.2).choose_spec
    have hm (j) (hj : R.live A j) : gain f (A j) e ≤ gain f (A i) e :=
      hs.2 j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    unfold step takeStep
    dsimp only
    rw [dite_eq_left h]
    split
    · rename_i hh
      exact Or.inr ⟨i, rfl, h.1, h.2.1, (mem_filter.mp hs.1).2, hh, hm⟩
    · rename_i hh
      exact Or.inl ⟨rfl, fun _ _ j hj => (hm j hj).trans (le_of_not_ge hh)⟩
  · have hs : Seen R f A e := by
      intro a z j hj
      exact False.elim (h ⟨a,z,j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
    left; exact ⟨by unfold step takeStep; dsimp only; rw [dite_eq_right h], hs⟩

/-- Sweep invariant plus persistence of all rejections. -/
lemma sweep_rule (R : Rule n m) (f : F n) (hf : OK f) (P : Bags n m → Prop)
    (A : Bags n m) (ha : P A)
    (advance : ∀ X e i, P X → Add R f X e i → P (addTo X i e) ∧
      (∀ j, R.live (addTo X i e) j → R.live X j) ∧
      ∀ u, fee R f X u ≤ fee R f (addTo X i e) u) :
    P (sweep R A f) ∧ ∀ u, Seen R f (sweep R A f) u := by
  suffices ∀ l : List (Fin n), ∀ Y : Bags n m, P Y →
      let Z := l.foldl (fun X e => step R e X f) Y
      P Z ∧ ∀ u, (u ∈ l ∨ Seen R f Y u) → Seen R f Z u by
    obtain ⟨b,hh⟩ := this (univ : S n).toList A ha
    exact ⟨b,fun u => hh u (Or.inl (by simp))⟩
  intro l
  induction l with
  | nil => exact fun Y h => ⟨h, fun u hu => hu.resolve_left (by simp)⟩
  | cons e l ih =>
    intro X hx
    simp only [List.foldl_cons, List.mem_cons]
    rcases step_cases R f X e with ⟨he,hs⟩ | ⟨i,he,hadd⟩
    · rw [he]
      obtain ⟨a,b⟩ := ih X hx
      refine ⟨a, fun u hu => b u ?_⟩
      rcases hu with (rfl|h)|h
      · exact Or.inr hs
      · exact Or.inl h
      · exact Or.inr h
    rw [he]
    obtain ⟨a,b,c⟩ := advance _ _ _ hx hadd
    obtain ⟨q,y⟩ := ih _ a
    refine ⟨q, fun u hu => y u ?_⟩
    by_cases hl : u ∈ l
    · exact Or.inl hl
    right
    intro acc hn j hj
    rw [taken_add, mem_insert,not_or] at hn
    have old := (hu.resolve_left (not_or.mpr ⟨hn.1,hl⟩)) acc hn.2 j (b j hj)
    have nz : u ∉ addTo X i e j := fun h => (not_or.mpr hn)
      (mem_insert.mp (taken_add X i e ▸ in_taken _ j h))
    exact (dr hf (grow X i e j) nz).trans (old.trans (c u))

end

section
variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

/- Price credit and the comparison at an unfilled bin. -/

variable {m : ℕ} {A : Bags n m} {s : S n} {i j : Fin m} {p w u : ℝ}

def Credit (f : F n) (c : C n) (s : S n) (p : ℝ) (A : Bags n m) (j : Fin m) : Prop :=
  ∀ T ⊆ taken A, f (A j ∪ T) ≤ f s + delta f s A +
    p * (cost c T + (cost c (A j) - cost c s) - load c s A)

lemma empty_credit (hc : Param c B) (hp : 0 ≤ p) (s : S n) (j : Fin m) :
    Credit f c s p (fun _ => s) j := by
  intro T hT
  have h : T ⊆ s := by
    intro a ha; obtain ⟨_,_,hh⟩ := mem_biUnion.mp (hT ha); exact hh
  simp only [union_eq_left.mpr h, delta, load, sub_self, sum_const_zero, add_zero, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg hp (c_nonneg hc T))

lemma more_credit (hf : OK f) (hc : Param c B) (hp : 0 ≤ p) (he : e ∉ taken A)
    (hprice : p * c e ≤ gain f (A i) e) (hmax : gain f (A j) e ≤ gain f (A i) e)
    (h : Credit f c s p A j) : Credit f c s p (addTo A i e) j := by
  intro T hT
  rw [taken_add] at hT
  have hsub : T.erase e ⊆ taken A := by
    intro a ha
    exact (mem_insert.mp (hT (mem_of_mem_erase ha))).resolve_left (ne_of_mem_erase ha)
  have bound := h _ hsub
  have gn := mul_nonneg hp (hc.cp e).le
  have g0 : max 0 (gain f (A j) e) ≤ gain f (A i) e := max_le (gn.trans hprice) hmax
  have hb := (g_union hf (A j) (T.erase e) e).trans (add_le_add le_rfl g0)
  rw [delta_add, load_add c s i he]
  by_cases eq : j = i
  · subst j
    rw [show addTo A i e i = insert e (A i) by simp [addTo],
      c_add c (show e ∉ A i from fun h' => he (in_taken _ i h')),insert_union]
    have same : insert e (A i ∪ T) = insert e (A i ∪ T.erase e) := by
      ext a; by_cases ha : a = e <;> simp [ha]
    rw [same]
    linarith only [hb, bound, mul_le_mul_of_nonneg_left (c_mono hc (erase_subset e T)) hp]
  rw [show addTo A i e j = A j from Function.update_of_ne eq _ _]
  by_cases et : e ∈ T
  · have hh : A j ∪ T = insert e (A j ∪ T.erase e) := by
      ext a; by_cases ha : a = e <;> simp [ha, et]
    have ct : cost c T = c e + cost c (T.erase e) := by
      rw [← c_add c (notMem_erase _ _),insert_erase et]
    rw [hh,ct]
    linarith only [hb, bound]
  · rw [erase_eq_of_notMem et] at bound; linarith only [bound,hprice]

/-- Missing items pay the last completed sweep's price; taken items pay
    only the lower price used for the credit. -/
lemma compare_bin (hf : OK f) (hc : Param c B) (hp : 0 ≤ p) (hpu : p ≤ u)
    (h : Credit f c s p A j) (T : S n)
    (miss : ∀ e ∈ T, e ∉ taken A → gain f (A j) e ≤ u * c e) :
    f (A j ∪ T) ≤ f s + delta f s A +
      p * (cost c (A j) - cost c s - load c s A) + u * cost c T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hs : T ⊆ taken A
    · linarith only [h T hs, mul_le_mul_of_nonneg_right hpu (c_nonneg hc T)]
    obtain ⟨e,he,hn⟩ := not_subset.mp hs
    have hx := ih _ (erase_ssubset he) (fun a ha => miss _ (mem_of_mem_erase ha))
    have b := (g_union hf (A j) (T.erase e) e).trans
      (add_le_add le_rfl (max_le (mul_nonneg (hp.trans hpu) (hc.cp e).le) (miss e he hn)))
    have eq : insert e (A j ∪ T.erase e) = A j ∪ T := by
      ext a; by_cases ha : a = e <;> simp [ha,he]
    rw [eq] at b
    have ct : cost c T = c e + cost c (T.erase e) := by
      rw [← c_add c (notMem_erase _ _),insert_erase he]
    rw [ct]; linarith

lemma compare_many (hf : OK f) (s T : S n) (A : Bags n m) (ha : ∀ i, s ⊆ A i)
    (hd : separate s A) (L : Finset (Fin m)) :
    ((L.card : ℝ)-1) * f (s ∪ T) ≤ ∑ j ∈ L, f (A j ∪ T) := by
  apply average hf L _ (fun j => A j ∪ T)
  · exact fun i _ => union_subset_union (ha i) (Subset.refl _)
  · intro i _ k _ h u hu
    obtain ⟨a,b⟩ := mem_inter.mp hu
    rcases mem_union.mp a with a|a
    · rcases mem_union.mp b with b|b
      · exact mem_union.mpr (Or.inl (hd i k h (mem_inter.mpr ⟨a,b⟩)))
      · exact mem_union.mpr (Or.inr b)
    · exact mem_union.mpr (Or.inr a)

/- One pass on two bins estimates the scale to within a constant.
   It is not necessary to recover a feasible set in this pass. -/

def mass (f : F n) (A : Bags n 2) := ∑ i, f (A i)

def probe (c : C n) (B : ℝ) : Rule n 2 where
  accept _ := True
  live _ _ := True
  price _ e v := ((∑ i, v i) / B) * c e

def sample (c : C n) (B : ℝ) (f : F n) := sweep (probe c B) (fun _ => ∅) f

def scale (c : C n) (B : ℝ) (f : F n) := 2 * mass f (sample c B f)

lemma readScale (c : C n) (B : ℝ) (hn : 0 < n) : Reads (6*n) (scale c B) := by
  have h : Reads (n*(2+2)) (sample c B) := readSweep _ _
  have h' (A : Bags n 2) : Reads 2 (fun f => 2 * mass f A) := by
    have hh := Reads.table (fun i (f : F n) => f (A i)) (fun i => Reads.ask _)
    rw [mul_one,Fintype.card_fin] at hh
    exact hh.map (fun v => 2 * ∑ i, v i)
  exact (h.bind (fun A f => 2 * mass f A) h').le (by omega)

lemma mass_nn (hf : OK f) (A : Bags n 2) : 0 ≤ mass f A := sum_nonneg fun _ _ => hf.1 _

lemma mass_add (f : F n) (A : Bags n 2) (i : Fin 2) (e : Fin n) :
    mass f (addTo A i e) = mass f A + gain f (A i) e := sum_edit f A i e

/-- Once mass exceeds 4V the remaining tails together cost at most B. -/
def SmallTail (c : C n) (B V : ℝ) (f : F n) (A : Bags n 2) : Prop :=
  mass f A ≤ 4*V ∨ ∃ T : Bags n 2, (∀ i, T i ⊆ A i) ∧ (∑ j, cost c (T j)) ≤ B ∧
    mass f A ≤ 5*V + mass f T ∧ (4*V/B) * (∑ j, cost c (T j)) ≤ mass f T

lemma tail_step (h : Upper c B f V) {A : Bags n 2} {i : Fin 2} (ht : SmallTail c B V f A)
    (ad : Add (probe c B) f A e i) : SmallTail c B V f (addTo A i e) := by
  have hm : mass f A / B * c e ≤ gain f (A i) e := ad.priced
  have he : e ∉ A i := fun hh => ad.fresh (in_taken _ _ hh)
  have hmax := (g_single h.good he).trans (single h e)
  by_cases hs : mass f A ≤ 4*V
  · right
    refine ⟨fun _ => ∅, fun _ => empty_subset _, by simpa using h.pos.le, ?_, ?_⟩
    · rw [mass_add]; linarith [mass_nn h.good (fun _ => ∅)]
    · simpa using mass_nn h.good (fun _ => ∅)
  obtain ⟨T,sub,small,upper,lower⟩ := ht.resolve_left hs
  have et : e ∉ T i := fun hh => he (sub i hh)
  have hg := dr h.good (sub i) he
  have hc := h.toParam
  have hmt : mass f T ≤ 2*V := by
    have hle : ∀ j, cost c (T j) ≤ B := fun j => (single_le_sum
      (f := fun k => cost c (T k)) (fun _ _ => c_nonneg hc _) (mem_univ j)).trans small
    unfold mass; rw [Fin.sum_univ_two]; linarith [h.bound _ (hle 0), h.bound _ (hle 1)]
  have hct : (∑ j, cost c (addTo T i e j)) = (∑ j, cost c (T j)) + c e := by
    rw [sum_edit (cost c), c_add c et]; ring
  have lb : 4*V/B * (∑ j, cost c (addTo T i e j)) ≤ mass f (addTo T i e) := by
    rw [hct,mul_add,mass_add]
    exact add_le_add lower ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_of_not_ge hs) h.pos.le) (h.cp e).le).trans (hm.trans hg))
  right
  refine ⟨addTo T i e, ?_, ?_, ?_, lb⟩
  · intro j
    by_cases hj : j = i
    · subst j; simpa [addTo] using (insert_subset_insert e (sub i))
    · simpa [addTo,hj] using sub j
  · have mub : mass f (addTo T i e) ≤ 3*V := by
      rw [mass_add]; linarith [(g_single h.good et).trans (single h e)]
    apply le_of_mul_le_mul_left _ (div_pos (mul_pos (by norm_num : (0:ℝ)<4) h.vp) h.pos)
    rw [div_mul_cancel₀ _ h.pos.ne']; linarith [h.vp]
  · rw [mass_add, mass_add]; linarith

end

section
variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

lemma scale_bounds (h : Upper c B f V) (O : S n) (hb : cost c O ≤ B) :
    f O ≤ 2 * scale c B f ∧ scale c B f ≤ 14*V := by
  let P (A : Bags n 2) := separate ∅ A ∧ (∀ j, Credit f c ∅ 0 A j) ∧ SmallTail c B V f A
  have hc := h.toParam
  have start : P (fun _ => ∅) := by
    refine ⟨fun _ _ _ => by simp, empty_credit hc le_rfl ∅, Or.inl ?_⟩
    have := h.bound ∅ (by simpa using h.pos.le)
    simp [mass]; linarith [h.vp]
  have stepP (A : Bags n 2) (e : Fin n) (i : Fin 2) (ha : P A) (ad : Add (probe c B) f A e i) :
      P (addTo A i e) ∧ (∀ j, (probe c B).live (addTo A i e) j → (probe c B).live A j) ∧
        ∀ u, fee (probe c B) f A u ≤ fee (probe c B) f (addTo A i e) u := by
    have nn : 0 ≤ gain f (A i) e := (mul_nonneg
      (div_nonneg (mass_nn h.good A) h.pos.le) (h.cp e).le).trans ad.priced
    refine ⟨⟨sep_add ha.1 ad.fresh i, fun j => more_credit h.good hc le_rfl ad.fresh
      (by simpa using nn) (ad.high j trivial) (ha.2.1 j), tail_step h ha.2.2 ad⟩, fun _ _ => trivial, ?_⟩
    intro u
    change mass f A / B * c u ≤ mass f (addTo A i e) / B * c u
    rw [mass_add]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right nn) h.pos.le) (h.cp u).le
  let A := sample c B f
  obtain ⟨⟨sep,bank,tail⟩, miss⟩ : P A ∧ ∀ u, Seen (probe c B) f A u :=
    sweep_rule (probe c B) f h.good P _ start stepP
  change f O ≤ 2 * (2 * mass f A) ∧ 2 * mass f A ≤ 14*V
  constructor
  · have hj (j : Fin 2) : f (A j ∪ O) ≤ 2 * mass f A := by
      have hu := div_nonneg (mass_nn h.good A) h.pos.le
      have a := compare_bin h.good hc le_rfl hu (bank j) O (fun e _ hn => miss e trivial hn j trivial)
      have hd : delta f ∅ A = mass f A - 2 * f ∅ := by simp [delta, mass, sum_sub_distrib]
      rw [hd] at a
      have hpay := mul_le_mul_of_nonneg_left hb hu
      rw [div_mul_cancel₀ _ h.pos.ne'] at hpay
      linarith [h.good.1 ∅]
    have ht := compare_many h.good ∅ O A (fun _ => empty_subset _) sep univ
    simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat, empty_union, Fin.sum_univ_two] at ht
    linarith [hj 0,hj 1]
  · rcases tail with ht | ⟨T,_,hT,ht,_⟩
    · linarith [h.vp]
    have a (i : Fin 2) := h.bound (T i) ((single_le_sum (f := fun j => cost c (T j))
      (fun _ _ => c_nonneg hc _) (mem_univ i)).trans hT)
    have b : mass f T ≤ 2*V := by unfold mass; rw [Fin.sum_univ_two]; linarith [a 0,a 1]
    linarith

/- The small-item procedure. The base set s is shared; only additions must
   be disjoint. All costs below are measured relative to the original slack z. -/

variable {m : ℕ}

def room (c : C n) (z : ℝ) (s a : S n) := cost c a - cost c s < z / 9870

def free (c : C n) (z : ℝ) (s : S n) (A : Bags n m) := load c s A < z + z/9870

def light (c : C n) (z : ℝ) (e : Fin n) := c e ≤ z / 10000000

def tariff (c : C n) (z : ℝ) (s : S n) (p : ℝ) : Rule n m where
  accept := light c z
  live A j := free c z s A ∧ room c z s (A j)
  price _ e _ := p * c e

variable {s T : S n} {z p D : ℝ} {A : Bags n m}

def Miss (f : F n) (c : C n) (s : S n) (z p : ℝ) (A : Bags n m) :=
  ∀ j, room c z s (A j) → ∀ e, light c z e → e ∉ taken A → gain f (A j) e ≤ p*c e

structure Account (f : F n) (c : C n) (s : S n) (z p : ℝ) (A : Bags n m) : Prop where
  ext : ∀ j, s ⊆ A j
  sep : separate s A
  cap : ∀ j, cost c (A j) - cost c s ≤ z/9800
  total : load c s A ≤ z + 2*(z/9870)
  gain0 : 0 ≤ delta f s A
  paid : p * load c s A ≤ delta f s A
  bank : ∀ j, room c z s (A j) → ∀ q, 0 ≤ q → q ≤ p → Credit f c s q A j

lemma Account.lower (a : Account f c s z p A) (hc : Param c B) {q : ℝ} (hq : q ≤ p) :
    Account f c s z q A where
  ext := a.ext
  sep := a.sep
  cap := a.cap
  total := a.total
  gain0 := a.gain0
  paid := (mul_le_mul_of_nonneg_right hq (show 0 ≤ load c s A from
    sum_nonneg fun i _ => sub_nonneg.mpr (c_mono hc (a.ext i)))).trans a.paid
  bank := fun j hj t ht h => a.bank j hj t ht (h.trans hq)

lemma firstAccount (hc : Param c B) (hz : 0 < z) (s : S n) (f : F n) (p : ℝ) :
    Account f c s z p (fun _ : Fin m => s) where
  ext := fun _ => Subset.refl _
  sep := fun _ _ _ => inter_subset_left
  cap := fun _ => by linarith
  total := by simp [load]; linarith
  gain0 := by simp [delta]
  paid := by simp [delta,load]
  bank := fun j _ _ hq _ => empty_credit hc hq _ j

lemma room_back (hc : Param c B) {i j : Fin m} (h : room c z s (addTo A i e j)) :
    room c z s (A j) := by
  unfold room at *; exact lt_of_le_of_lt (sub_le_sub (c_mono hc (grow A i e j)) le_rfl) h

lemma nextAccount (hf : OK f) (hc : Param c B) (hz : 0 < z) (hp : 0 ≤ p)
    (a : Account f c s z p A) {i : Fin m} (ad : Add (tariff c z s p) f A e i) :
    Account f c s z p (addTo A i e) := by
  have he : c e ≤ z/10000000 := ad.accept
  have hd : load c s A < z + z/9870 := ad.live.1
  have hi : cost c (A i) - cost c s < z/9870 := ad.live.2
  have hg : p*c e ≤ gain f (A i) e := ad.priced
  refine ⟨fun j => (a.ext j).trans (grow A i e j), sep_add a.sep ad.fresh i, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j; simp only [addTo,Function.update_self]
      rw [c_add c (show e ∉ A i from fun h' => ad.fresh (in_taken A i h'))]; linarith
    · rw [addTo,Function.update_of_ne h]; exact a.cap _
  · rw [load_add _ _ _ ad.fresh]; linarith
  · rw [delta_add]; exact add_nonneg a.gain0 ((mul_nonneg hp (hc.cp e).le).trans hg)
  · rw [delta_add,load_add _ _ _ ad.fresh,mul_add]; exact add_le_add a.paid hg
  · intro j hj q hq hqp
    have h := room_back hc hj
    exact more_credit hf hc hq ad.fresh ((mul_le_mul_of_nonneg_right hqp (hc.cp e).le).trans hg)
      (ad.high j ⟨hd,h⟩) (a.bank j h q hq hqp)

lemma oneSweep (hf : OK f) (hc : Param c B) (hz : 0 < z) (hp : 0 ≤ p)
    (a : Account f c s z p A) (b : V ≤ p*z ∨ Miss f c s z (p+D) A) :
    let X := sweep (tariff c z s p) A f
    Account f c s z p X ∧ (V ≤ p*z ∨ Miss f c s z (p+D) X) ∧
      (free c z s X → Miss f c s z p X) := by
  let P (Y : Bags n m) := Account f c s z p Y ∧ (V ≤ p*z ∨ Miss f c s z (p+D) Y)
  have stepP (Y : Bags n m) (e : Fin n) (i : Fin m) (h : P Y)
      (ad : Add (tariff c z s p) f Y e i) : P (addTo Y i e) ∧
        (∀ j, (tariff c z s p).live (addTo Y i e) j → (tariff c z s p).live Y j) ∧
        ∀ u, fee (tariff c z s p) f Y u ≤ fee (tariff c z s p) f (addTo Y i e) u := by
    refine ⟨⟨nextAccount hf hc hz hp h.1 ad, ?_⟩,
      fun _ hj => ⟨ad.live.1,room_back hc hj.2⟩, fun _ => le_rfl⟩
    refine h.2.imp_right ?_
    intro hm j hj u hu hn
    have nz : u ∉ addTo Y i e j := fun g => hn (in_taken _ _ g)
    rw [taken_add,mem_insert,not_or] at hn
    exact (dr hf (grow Y i e j) nz).trans (hm j (room_back hc hj) u hu hn.2)
  obtain ⟨a',b'⟩ := sweep_rule (tariff c z s p) f hf P A ⟨a,b⟩ stepP
  exact ⟨a'.1,a'.2,fun h j hj e he hn => b' e he hn j ⟨h,hj⟩⟩

end

section
variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

variable {m : ℕ} {s T : S n} {z p D : ℝ} {A : Bags n m}

/-- Descend in equal price decrements, stopping as soon as sufficient
    volume has been bought, or after the zero-price pass. -/
def descend (c : C n) (s : S n) (z D : ℝ) : ℕ → Bags n m → F n → Bags n m
  | 0, X, f => sweep (tariff c z s 0) X f
  | k+1, X, f =>
    let Y := sweep (tariff c z s ((↑k+1)*D)) X f
    if free c z s Y then descend c s z D k Y f else Y

lemma readDescend (c : C n) (s : S n) (z D : ℝ) (k : ℕ) (X : Bags n m) :
    Reads ((k+1)*(n*(m+m))) (descend c s z D k X) := by
  induction k generalizing X with
  | zero =>
    rw [zero_add,one_mul]; exact readSweep (tariff c z s 0) X
  | succ k ih =>
    rw [Nat.succ_mul, add_comm]
    apply (readSweep (tariff c z s ((↑k+1)*D)) X).bind
      (fun Y f => if free c z s Y then descend c s z D k Y f else Y)
    intro Y
    by_cases h : free c z s Y
    · simp only [ite_eq_left h]; exact ih Y
    · simp only [ite_eq_right h]; exact (Reads.pure Y).le (Nat.zero_le _)

lemma finish (hf : OK f) (hc : Param c B) (hz : 0 < z) (hD : 0 ≤ D) (k : ℕ)
    (a : Account f c s z (k*D) A) (b : V ≤ k*D*z ∨ Miss f c s z (k*D+D) A) :
    let X := descend c s z D k A f
    ∃ p, 0 ≤ p ∧ Account f c s z p X ∧ (V ≤ delta f s X ∨
      (Miss f c s z (p+D) X ∧ (p = 0 ∨ ¬ free c z s X))) := by
  have done (p : ℝ) (hp : 0 ≤ p) (Y : Bags n m) (ay : Account f c s z p Y)
      (by' : V ≤ p*z ∨ Miss f c s z (p+D) Y) (hy : ¬ free c z s Y) :
      V ≤ delta f s Y ∨ (Miss f c s z (p+D) Y ∧ (p = 0 ∨ ¬ free c z s Y)) := by
    rcases by' with h | h
    · unfold free at hy
      exact Or.inl ((h.trans (mul_le_mul_of_nonneg_left (show z ≤ load c s Y by linarith) hp)).trans ay.paid)
    · exact Or.inr ⟨h,Or.inr hy⟩
  induction k generalizing A with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at a b
    obtain ⟨h1,h2,h3⟩ := oneSweep hf hc hz le_rfl a b
    let Y := sweep (tariff c z s 0) A f
    refine ⟨0, le_rfl, h1, ?_⟩
    by_cases hy : free c z s Y
    · refine Or.inr ⟨?_,Or.inl rfl⟩
      intro j hj e he hn
      exact (h3 hy j hj e he hn).trans (mul_le_mul_of_nonneg_right (by linarith) (hc.cp e).le)
    exact done 0 le_rfl Y h1 h2 hy
  | succ k ih =>
    rw [Nat.cast_succ] at a b
    let p := ((k:ℝ)+1)*D
    let Y := sweep (tariff c z s p) A f
    have hp : 0 ≤ p := by unfold p; positivity
    obtain ⟨h1,h2,h3⟩ := oneSweep hf hc hz hp a b
    simp only [descend]
    split
    · rename_i hy
      apply ih (h1.lower hc (by dsimp [p]; linarith))
      right; rw [show (k:ℝ)*D+D = p by dsimp [p]; ring]; exact h3 hy
    · rename_i hy
      exact ⟨p,hp,h1,done p hp Y h1 h2 hy⟩

lemma manyRooms (hm : m = 10000) (hc : Param c B) (hz : 0 < z)
    (a : Account f c s z p A) :
    100 ≤ (univ.filter fun j => room c z s (A j)).card := by
  let bad := univ.filter fun j => ¬ room c z s (A j)
  have h1 : (bad.card:ℝ)*(z/9870) ≤ load c s A := by
    have h : (∑ _j ∈ bad, z/9870) ≤ ∑ j ∈ bad, (cost c (A j) - cost c s) := by
      apply sum_le_sum
      intro i hi
      exact le_of_not_gt (mem_filter.mp hi).2
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      sub_nonneg.mpr (c_mono hc (a.ext i))))
  have bound : bad.card ≤ 9872 := by
    have g : (bad.card:ℝ) ≤ 9872 := by
      apply le_of_mul_le_mul_right _ hz
      linarith [a.total]
    exact_mod_cast g
  have he := card_filter_add_card_filter_not (s := univ) (fun j => room c z s (A j))
  rw [card_univ, Fintype.card_fin] at he
  unfold bad at bound; omega

/-- The bill of one extension. The other bins have already paid for the
    entire comparator budget when descent is stopped at a positive price. -/
lemma bill (hm : m = 10000) (h : Upper c B f V) (hz : 0 < z)
    (hD : 0 ≤ D) (herr : D*z ≤ 3/10000*V) (hp : 0 ≤ p) (a : Account f c s z p A)
    (b : V ≤ delta f s A ∨ (Miss f c s z (p+D) A ∧ (p=0 ∨ ¬ free c z s A)))
    (ht : cost c T ≤ z) (ht' : cost c T ≤ B) (hl : ∀ e ∈ T, light c z e) :
    99/100 * f (s ∪ T) - f s - 3/10000*V ≤ delta f s A := by
  rcases b with big | ⟨miss,stop⟩
  · linarith [subadd h.good s T, h.bound T ht', h.good.1 s, h.vp]
  let L := univ.filter fun j => room c z s (A j)
  let W := f s + delta f s A + 3/10000*V
  have hi (j : Fin m) (hj : j ∈ L) : f (A j ∪ T) ≤ W := by
    have roomj := (mem_filter.mp hj).2
    have hb := compare_bin h.good h.toParam hp (show p ≤ p+D by linarith)
      (a.bank j roomj p hp le_rfl) T (fun e he => miss _ roomj e (hl e he))
    have adjust : p * (cost c (A j) - cost c s - load c s A + z) ≤ 0 := by
      rcases stop with rfl | hh
      · simp
      unfold free at hh; unfold room at roomj
      exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
    unfold W
    linarith only [hb,adjust,herr,mul_le_mul_of_nonneg_left ht (add_nonneg hp hD)]
  have few : (100 : ℝ) ≤ L.card := by exact_mod_cast manyRooms hm h.toParam hz a
  have hlb := (compare_many h.good s T A a.ext a.sep L).trans (sum_le_sum hi)
  rw [sum_const,nsmul_eq_mul] at hlb
  have hh : 99/100 * f (s ∪ T) ≤ W := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < L.card by linarith)
    linarith only [hlb,mul_le_mul_of_nonneg_right few (h.good.1 (s ∪ T))]
  unfold W at hh; linarith

/-- Keep the two finite loop bounds symbolic during verification. In
    particular a kernel need not unfold 100000 applications of descend. -/
structure Rates where
  passes : ℕ
  rounds : ℕ
  np : passes = 100000
  nr : rounds = 9800

variable (rates : Rates)

/-- Common starting price M / z, with 100000 decrements. -/
def choices (c : C n) (z M : ℝ) (s : S n) (f : F n) : Bags n m :=
  descend c s z (M/z/100000) rates.passes (fun _ => s) f

lemma readChoices (c : C n) (z M : ℝ) (s : S n) :
    Reads (100001*(n*(m+m))) (choices rates (m := m) c z M s) := by
  have e : 100001 = rates.passes + 1 := by rw [rates.np]
  rw [e]
  exact readDescend c s z (M/z/100000) rates.passes (fun _ => s)

lemma choices_spec (hm : m = 10000) (h : Upper c B f V) (s : S n)
    (hz : 0 < z) {M : ℝ} (hM : V ≤ M) (hM' : M ≤ 28*V) (ht : cost c T ≤ z)
    (ht' : cost c T ≤ B) (hl : ∀ e ∈ T, light c z e) :
    let X := choices rates (m := m) c z M s f
    (∀ j, cost c (X j) - cost c s ≤ z/9800) ∧
    99/100 * f (s ∪ T) - f s - 3/10000*V ≤ delta f s X ∧
    9999 * f (s ∪ T) ≤ ∑ j, f (X j ∪ T) := by
  let D := M/z/100000
  have hD : 0 ≤ D := div_nonneg (div_nonneg (h.vp.le.trans hM) hz.le) (by norm_num)
  have eq : D*z = M/100000 := by dsimp [D]; rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hz.ne']
  have hstart : V ≤ (rates.passes : ℝ)*D*z := by rw [rates.np]; push_cast; linarith
  obtain ⟨p,hp,a,b⟩ := finish (m := m) h.good h.toParam hz hD rates.passes
    (firstAccount h.toParam hz s f _) (Or.inl hstart)
  refine ⟨a.cap, bill hm h hz hD (by linarith [h.vp]) hp a b ht ht' hl, ?_⟩
  have hmany := compare_many h.good s T _ a.ext a.sep univ
  rw [card_univ,Fintype.card_fin,show (m : ℝ)-1=9999 by rw [hm]; norm_num] at hmany
  exact hmany

end

section
variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

/- Take the best leaf, not a sampled leaf. The average is used only in
   the mathematical certificate. Neither O nor its value is an input. -/

variable (rates : Rates) {m : ℕ} [NeZero m] {s T : S n} {z M : ℝ}

def fan (m : ℕ) [NeZero m] (c : C n) (z M : ℝ) : ℕ → S n → F n → S n
  | 0, s, _ => s
  | t+1, s, f => best (fun i : Fin m => fan m c z M t (choices rates c z M s f i) f) f

lemma readFan (m : ℕ) [NeZero m] (t : ℕ) : ∃ K : ℕ, ∀ {n : ℕ}, 0 < n →
    ∀ (c : C n) (z M : ℝ) (s : S n), Reads (K*n) (fan rates m c z M t s) := by
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    intro n _ c z M s
    rw [zero_mul]; exact Reads.pure s
  | succ t ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨100001*(m+m) + m*L + m, ?_⟩
    intro n hn c z M s
    have hb (X : Bags n m) := readBest (fun i => fan rates m c z M t (X i)) (fun _ => hL hn _ _ _ _)
    have r := (readChoices rates (m := m) c z M s).bind
      (fun X f => best (fun i => fan rates m c z M t (X i) f) f) hb
    rw [Fintype.card_fin] at r
    have k : 100001 * (n * (m + m)) + (m * (L * n) + m) ≤ (100001 * (m + m) + m * L + m) * n := by
      nlinarith [Nat.le_mul_of_pos_right m hn]
    exact r.le k

def value (t : ℕ) (V a b : ℝ) : ℝ :=
  (9999/10000 : ℝ)^t * (a + t*(99/1000000)*b) - t*(3/100000000)*V

lemma fan_bound (hm : m = 10000) (h : Upper c B f V) (hz : 0 < z) (hM : V ≤ M) (hM' : M ≤ 28*V)
    (ht : cost c T ≤ z) (ht' : cost c T ≤ B) (hl : ∀ e ∈ T, light c z e) (t : ℕ) (s : S n) :
    cost c (fan rates m c z M t s f) ≤ cost c s + t*(z/9800) ∧
    value t V (f s) (f (s ∪ T)) ≤ f (fan rates m c z M t s f) := by
  induction t generalizing s with
  | zero => simp [fan,value]
  | succ t ih =>
    let X := choices rates (m := m) c z M s f
    let Y := fun i : Fin m => fan rates m c z M t (X i) f
    obtain ⟨cap,progress,protect⟩ := choices_spec rates hm h s hz hM hM' ht ht' hl
    change 99/100*f (s ∪ T) - f s - 3/10000*V ≤ delta f s X at progress
    change 9999 * f (s ∪ T) ≤ ∑ i, f (X i ∪ T) at protect
    change cost c (best Y f) ≤ _ ∧ _ ≤ f (best Y f)
    have ha (i : Fin m) : cost c (Y i) ≤ cost c s + (↑(t+1 : ℕ) : ℝ)*(z/9800) := by
      rw [Nat.cast_succ]
      have a : cost c (X i) - cost c s ≤ z/9800 := cap i
      unfold Y; linarith only [a,(ih (X i)).1]
    refine ⟨ha _, ?_⟩
    have hb : (∑ i, value t V (f (X i)) (f (X i ∪ T))) ≤ ∑ _i : Fin m, f (best Y f) :=
      sum_le_sum (fun i _ => ((ih (X i)).2).trans (best_le Y f i))
    have card : ((univ : Finset (Fin m)).card : ℝ) = 10000 := by rw [card_univ,Fintype.card_fin,hm]; norm_num
    unfold delta at progress
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card] at progress
    unfold value at hb ⊢
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, sum_const,
      nsmul_eq_mul,nsmul_eq_mul,card] at hb
    have q0 : 0 ≤ (9999/10000 : ℝ)^t := by positivity
    have q1 : (9999/10000 : ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ,Nat.cast_succ]
    linarith only [hb, mul_le_mul_of_nonneg_left progress q0,
      mul_le_mul_of_nonneg_left protect (mul_nonneg q0 (Nat.cast_nonneg t)),
      mul_le_mul_of_nonneg_right q1 h.vp.le, mul_nonneg q0 (h.good.1 (s ∪ T))]

lemma numeric {a b V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 < V) :
    363/1000 * (a+b) - 3/10000 * V ≤ value 9800 V a b := by
  have hq : (3:ℝ)/8 ≤ (9999/10000 : ℝ)^9800 := by
    have h1 : (990044/1000000 : ℝ) ≤ (9999/10000 : ℝ)^100 := by norm_num
    rw [show 9800 = 100*98 by decide, pow_mul]
    exact le_trans (show (3:ℝ)/8 ≤ (990044/1000000:ℝ)^98 by norm_num)
      (pow_le_pow_left₀ (by norm_num) h1 98)
  unfold value
  push_cast
  apply sub_le_sub _ (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (by positivity))
  linarith

def fill (c : C n) (B M : ℝ) (s : S n) (f : F n) := fan rates 10000 c (B - cost c s) M rates.rounds s f

lemma fill_spec (h : Upper c B f V) (hM : V ≤ M) (hM' : M ≤ 28*V) (hs : cost c s < B)
    (ht : cost c T ≤ B - cost c s) (hl : ∀ e ∈ T, light c (B-cost c s) e) :
    cost c (fill rates c B M s f) ≤ B ∧
    363/1000*(f s + f (s ∪ T)) - 3/10000*V ≤ f (fill rates c B M s f) := by
  have ht' := ht.trans (sub_le_self _ (c_nonneg h.toParam s))
  obtain ⟨a,b⟩ := fan_bound rates rfl h (sub_pos.mpr hs) hM hM' ht ht' hl rates.rounds s
  constructor
  · apply le_trans a
    rw [rates.nr]; push_cast; linarith
  · apply le_trans _ b
    rw [rates.nr]; exact numeric (h.good.1 _) (h.good.1 _) h.vp

end

section
variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

/- Large-item reduction. At every gain level retain H cheapest representatives.
   If the desired item is not there, the list has H distinct cheaper choices. -/

variable {s T : S n} {M : ℝ} {H : ℕ}

def Represents (c : C n) (P : S n) (v : Fin H → Option (Fin n)) : Prop :=
  ∀ e ∈ P, (∃ i, v i = some e) ∨ ∃ p : Fin H → Fin n, Function.Injective p ∧
    ∀ i, v i = some (p i) ∧ p i ∈ P ∧ c (p i) ≤ c e

lemma representatives (c : C n) (P : S n) (H : ℕ) : ∃ v : Fin H → Option (Fin n), Represents c P v := by
  induction H generalizing P with
  | zero =>
    exact ⟨Fin.elim0, fun _ _ => Or.inr ⟨Fin.elim0,fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ H ih =>
    rcases P.eq_empty_or_nonempty with rfl|hP
    · exact ⟨fun _ => none, fun e he => False.elim (notMem_empty e he)⟩
    obtain ⟨x,hx,low⟩ := exists_min_image P c hP
    obtain ⟨v,hv⟩ := ih (P.erase x)
    refine ⟨Fin.cons (some x) v, fun e he => ?_⟩
    by_cases eq : e = x
    · exact Or.inl ⟨0, by simp [eq]⟩
    rcases hv e (mem_erase.mpr ⟨eq,he⟩) with ⟨i,hi⟩|⟨p,inj,hp⟩
    · exact Or.inl ⟨i.succ, by simpa using hi⟩
    right
    refine ⟨Fin.cons x p, ?_, ?_⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact fun _ => rfl
      · rename_i j
        simp [Ne.symm (ne_of_mem_erase (hp j).2.1)]
      · rename_i i
        simp [ne_of_mem_erase (hp i).2.1]
      · simp [inj.eq_iff]
    · intro i
      induction i using Fin.cases with
      | zero => exact ⟨rfl,hx,low e he⟩
      | succ i => simpa using And.intro (hp i).1 (And.intro (mem_of_mem_erase (hp i).2.1) (hp i).2.2)

def slots (c : C n) (P : S n) (H : ℕ) := (representatives c P H).choose

lemma grid {g : ℝ} (hH : 0 < H) (hM : 0 < M) (hg : 0 ≤ g) (hg' : g ≤ M) :
    ∃ j : Fin (H+1), j.val * (M/H) ≤ g ∧ g ≤ j.val * (M/H) + M/H := by
  let P := (range (H+1)).filter (fun i : ℕ => (i:ℝ)*(M/H) ≤ g)
  have hn : P.Nonempty := ⟨0,by simp [P,hg]⟩
  obtain ⟨j,hj,maxj⟩ := exists_max_image P id hn
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  have h3 := mem_range.mp h1
  refine ⟨⟨j,h3⟩,h2,?_⟩
  change g ≤ (j:ℝ) * (M/H) + M/H
  rcases (Nat.le_of_lt_succ h3).eq_or_lt with rfl|h
  · have he : (j:ℝ)*(M/j) = M := mul_div_cancel₀ _ (by positivity)
    linarith [show 0 < M/(j:ℝ) by positivity]
  by_contra! bad
  have hh : j+1 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), by push_cast; linarith⟩
  exact (Nat.not_succ_le_self j) (maxj _ hh)

/-- Some member of a long list does little damage to a fixed extension. -/
lemma mild (h : Upper c B f V) (hH : 0 < H) (p : Fin H → Fin n) (hi : Function.Injective p)
    (T : S n) (ht : cost c T ≤ B) :
    ∃ i, f T - V/H ≤ f (insert (p i) T) := by
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have sep : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → insert (p i) T ∩ insert (p j) T ⊆ T := by
    intro i _ j _ hij x hx
    simp only [mem_inter,mem_insert] at hx
    by_contra hn
    exact hij (hi ((hx.1.resolve_right hn).symm.trans (hx.2.resolve_right hn)))
  have a := average h.good univ T (fun i => insert (p i) T) (fun _ _ => subset_insert _ _) sep
  by_contra! hh
  have b := sum_lt_sum_of_nonempty (show (univ : Finset (Fin H)).Nonempty from
    ⟨⟨0,hH⟩,mem_univ _⟩) (fun i _ => hh i)
  rw [sum_const,nsmul_eq_mul, card_univ,Fintype.card_fin,mul_sub, mul_div_cancel₀ _ hH'.ne'] at b
  rw [card_univ,Fintype.card_fin] at a
  linarith [h.bound T ht]

abbrev Action (H : ℕ) := Option (Fin (H+1) × Fin H)

def menu (c : C n) (M : ℝ) (s : S n) (H : ℕ) (f : F n) : Action H → S n
  | none => s
  | some (j,i) =>
    let P := univ.filter fun e => e ∉ s ∧ (j.val:ℝ)*(M/H) ≤ gain f s e
    match slots c P H i with
    | none => s
    | some u => insert u s

lemma readMenu (c : C n) (M : ℝ) (s : S n) (H : ℕ) :
    Reads (n*2) (menu c M s H) := by
  let make (g : Fin n → ℝ) : Action H → S n := fun a =>
    match a with
    | none => s
    | some (j,i) =>
      let P := univ.filter fun e => e ∉ s ∧ (j.val:ℝ)*(M/H) ≤ g e
      match slots c P H i with
      | none => s
      | some u => insert u s
  have r := Reads.table (fun e (f : F n) => gain f s e)
    (fun e => ((Reads.ask (insert e s)).pair (Reads.ask s)).map (fun p => p.1 - p.2))
  rw [Fintype.card_fin] at r
  exact r.map make

/-- The loss from deleting e is paid for by the increase in the base value,
    plus the grid rounding and the small damage of the selected proxy. -/
lemma exchange (h : Upper c B f V) (hH : 0 < H) (hM : V ≤ M) (hM' : M ≤ 28*V)
    (hst : cost c s + cost c T ≤ B) (he : e ∈ T) :
    ∃ a, let y := menu c M s H f a
         cost c y ≤ cost c s + c e ∧
         f s + f (s ∪ T) ≤ f y + f (y ∪ T.erase e) + 29*V/H := by
  have bound : cost c (s ∪ T) ≤ B :=
    le_trans ((le_add_of_nonneg_right (c_nonneg h.toParam (s ∩ T))).trans
      (le_of_eq (show cost c (s ∪ T) + cost c (s ∩ T) = cost c s + cost c T from sum_union_inter))) hst
  have eq : insert e (s ∪ T.erase e) = s ∪ T := by
    ext a; by_cases ha : a = e <;> simp [ha,he]
  have loss := g_union h.good s (T.erase e) e
  rw [eq] at loss
  have nn := h.vp
  have eps : 0 ≤ 29*V/H := by positivity
  by_cases hg : gain f s e ≤ 0
  · rw [max_eq_left hg] at loss
    exact ⟨none,le_add_of_nonneg_right (h.cp e).le, by simp only [menu]; linarith⟩
  have es : e ∉ s := by
    intro hs; apply hg; simp [gain, insert_eq_of_mem hs]
  have mg := (g_single h.good es).trans ((single h e).trans hM)
  obtain ⟨j,h1,h2⟩ := grid hH (h.vp.trans_le hM) (le_of_not_ge hg) mg
  let P := univ.filter fun u => u ∉ s ∧ (j.val:ℝ)*(M/H) ≤ gain f s u
  have hp : e ∈ P := mem_filter.mpr ⟨mem_univ _,es,h1⟩
  have out (i : Fin H) (u : Fin n) (hv : slots c P H i = some u) :
      menu c M s H f (some (j,i)) = insert u s := by
    unfold menu; dsimp only; rw [hv]
  have r : Represents c P (slots c P H) := (representatives c P H).choose_spec
  rcases r e hp with ⟨i,hi⟩ | ⟨p,inj,ps⟩
  · refine ⟨some (j,i), ?_⟩
    rw [out i e hi]; dsimp only
    have hh : insert e s ∪ T.erase e = s ∪ T := by rw [insert_union,eq]
    rw [c_add c es,hh]
    unfold gain at hg; constructor <;> linarith
  obtain ⟨i,hi⟩ := mild h hH p inj (s ∪ T) bound
  obtain ⟨hv,hp',hle⟩ := ps i
  obtain ⟨hu,hg'⟩ := (mem_filter.mp hp').2
  refine ⟨some (j,i), ?_⟩
  rw [out i (p i) hv]
  constructor
  · rw [c_add c hu]; linarith
  rw [insert_union]
  have heq : insert e (s ∪ insert (p i) (T.erase e)) = insert (p i) (s ∪ T) := by
    ext a; by_cases ha : a = e <;> simp [ha,he,or_comm]
  have h' := g_union h.good s (insert (p i) (T.erase e)) e
  rw [heq, max_eq_right (le_of_not_ge hg),union_insert] at h'
  have heps : M/H + V/H ≤ 29*V/H := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold gain at h2 hg' h'
  linarith

end

section
variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

/- Bounded-depth search with a skip option. Use the base itself when it has
   no slack. Clip only to handle branches not used by the analysis. -/

variable (rates : Rates) {s T : S n} {M : ℝ} {H : ℕ}

def clip (c : C n) (B : ℝ) (x : S n) := if cost c x ≤ B then x else ∅

def search (H : ℕ) (c : C n) (B M : ℝ) : ℕ → S n → F n → S n
  | 0, s, f => clip c B (if cost c s < B then fill rates c B M s f else s)
  | k+1, s, f => best (fun a : Action H => search H c B M k (menu c M s H f a) f) f

lemma readSearch (H k : ℕ) : ∃ L : ℕ, ∀ {n : ℕ}, 0 < n →
    ∀ (c : C n) (B M : ℝ) (s : S n), Reads (L*n) (search rates H c B M k s) := by
  induction k with
  | zero =>
    obtain ⟨L,hL⟩ := readFan rates 10000 rates.rounds
    refine ⟨L, ?_⟩
    intro n hn c B M s
    exact (hL hn c (B-cost c s) M s).map (fun a => clip c B (if cost c s < B then a else s))
  | succ k ih =>
    obtain ⟨L,hL⟩ := ih
    let m := Fintype.card (Action H)
    refine ⟨2 + m*L + m, ?_⟩
    intro n hn c B M s
    have h (Y : Action H → S n) := readBest (fun a => search rates H c B M k (Y a))
      (fun _ => hL hn _ _ _ _)
    have r := (readMenu c M s H).bind (fun Y f => best (fun a => search rates H c B M k (Y a) f) f) h
    have costBound : n*2 + (m * (L*n) + m) ≤ (2 + m*L + m)*n := by
      nlinarith [Nat.le_mul_of_pos_right m hn]
    exact r.le costBound

lemma feasible (hc : Param c B) (H k : ℕ) (M : ℝ) (s : S n) (f : F n) :
    cost c (search rates H c B M k s f) ≤ B := by
  induction k generalizing s with
  | zero =>
    have safe (x : S n) : cost c (clip c B x) ≤ B := by
      unfold clip; split
      · assumption
      · rw [cost_zero]; exact hc.pos.le
    rw [search]; exact safe _
  | succ k ih => rw [search,best]; exact ih _

lemma branch (H k : ℕ) (c : C n) (B M : ℝ) (s : S n) (f : F n) (a : Action H) :
    f (search rates H c B M k (menu c M s H f a) f) ≤ f (search rates H c B M (k+1) s f) := by
  exact best_le (fun i => search rates H c B M k (menu c M s H f i) f) f a

lemma stop (h : Upper c B f V) (hM : V ≤ M) (hM' : M ≤ 28*V)
    (ht : cost c s + cost c T ≤ B) (hl : ∀ e ∈ T, light c (B-cost c s) e) (H k : ℕ) :
    363/1000*(f s + f (s ∪ T)) - 3/10000*V ≤ f (search rates H c B M k s f) := by
  induction k with
  | zero =>
    rw [search]
    by_cases hs : cost c s < B
    · obtain ⟨a,b⟩ := fill_spec rates h hM hM' hs (by linarith) hl
      rw [ite_eq_left hs,clip,ite_eq_left a]; exact b
    have he : T = ∅ := by
      by_contra hn
      obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hn
      have h1 : c e ≤ cost c T := single_le_sum (f := c) (fun u _ => (h.cp u).le) he
      linarith [h.cp e]
    have hle : cost c s ≤ B := by simpa [he] using ht
    rw [ite_eq_right hs,clip,ite_eq_left hle,he,union_empty]
    linarith [h.vp,h.good.1 s]
  | succ k ih => exact ih.trans (branch rates H k c B M s f none)

/-- After reserving u/10^7 of slack, every large item costs more than
    u/10^14. No matter how small the residual scale u, the search suffices. -/
lemma large (h : Upper c B f V) (hH : 0 < H) (hM : V ≤ M) (hM' : M ≤ 28*V)
    {u : ℝ} (hu : 0 < u) (k : ℕ) (budget : cost c s + cost c T + u/10000000 ≤ B)
    (fuel : cost c T ≤ k*(u/100000000000000)) :
    363/1000*(f s + f (s ∪ T) - k*(29*V/H)) - 3/10000*V ≤ f (search rates H c B M k s f) := by
  induction k generalizing s T with
  | zero =>
    have hl : ∀ e ∈ T, light c (B - cost c s) e := by
      intro e he
      have he' : c e ≤ cost c T := single_le_sum (f := c) (fun v _ => (h.cp v).le) he
      simp at fuel; linarith [h.cp e]
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    exact stop rates h hM hM' (by linarith) hl H 0
  | succ k ih =>
    have hT := c_nonneg h.toParam T
    rw [Nat.cast_succ] at fuel ⊢
    by_cases hl : ∀ e ∈ T, light c (B-cost c s) e
    · have b := stop rates (s := s) h hM hM' (by linarith) hl H (k+1)
      have hv := h.vp
      have hp : 0 ≤ ((k:ℝ)+1)*(29*V/H) := by positivity
      linarith only [b,hp]
    push Not at hl
    obtain ⟨e,he,hg⟩ := hl
    unfold light at hg
    obtain ⟨a,ha,hb⟩ := exchange (s := s) h hH hM hM' (by linarith) he
    let y := menu c M s H f a
    have eq : cost c T = c e + cost c (T.erase e) := by
      rw [← c_add c (notMem_erase _ _),insert_erase he]
    have hy : cost c y + cost c (T.erase e) + u/10000000 ≤ B := by
      unfold y; linarith only [eq,ha,budget]
    have ht : cost c (T.erase e) ≤ k*(u/100000000000000) := by
      linarith only [hg,hT,budget,eq,fuel]
    apply le_trans _ (branch rates H k c B M s f a)
    apply le_trans _ (ih hy ht)
    unfold y; linarith only [hb]

lemma menu_gain (hf : OK f) (c : C n) (M : ℝ) (s T : S n) (a : Action H) :
    let y := menu c M s H f a
    f (y ∪ T) ≤ f (s ∪ T) + max 0 (f y - f s) := by
  rcases a with _ | ⟨j,i⟩
  · simp [menu]
  unfold menu; dsimp only
  split
  · simp
  · rename_i u _
    rw [insert_union]; exact g_union hf s T u

/-- Before a reserve exists, do not automatically discard an expensive item.
    Skip one only when the loss in the remaining benchmark is small. Otherwise
    the exchange has to increase base value by at least V/1000. -/
lemma buildReserve (h : Upper c B f V) (hM : V ≤ M) (hM' : M ≤ 28*V)
    {K : ℕ} (hK : K = 100000000000000) (hH : H = 100000000000000000000)
    (k : ℕ) (budget : cost c s + cost c T ≤ B) (progress : V - f s < k*(V/1000)) :
    363/1000*(f s + f (s ∪ T) - (K+k:ℕ)*(29*V/H) - V/250) - 3/10000*V ≤
      f (search rates H c B M (K+k) s f) := by
  have hv := h.vp
  have hH' : 0 < H := by omega
  have err : 29*V/H ≤ V/1000 := by
    rw [show (H:ℝ) = 100000000000000000000 by exact_mod_cast hH]; linarith
  induction k generalizing s T with
  | zero =>
    have hle := h.bound s (by linarith [c_nonneg h.toParam T])
    simp at progress; linarith
  | succ k ih =>
    by_cases hl : ∀ e ∈ T, light c (B-cost c s) e
    · have b := stop rates h hM hM' budget hl H (K+(k+1))
      have hp : 0 ≤ (↑(K+(k+1) : ℕ) : ℝ)*(29*V/H) := by positivity
      linarith only [b,hp,hv]
    push Not at hl
    obtain ⟨e,he,hg⟩ := hl
    unfold light at hg
    have eq : cost c T = c e + cost c (T.erase e) := by
      rw [← c_add c (notMem_erase _ _),insert_erase he]
    by_cases cheap : f (s ∪ T) ≤ f (s ∪ T.erase e) + V/250
    · let u := B - cost c s
      have hu : 0 < u := by unfold u; linarith [h.cp e,c_nonneg h.toParam (T.erase e)]
      have bu : cost c s + cost c (T.erase e) + u/10000000 ≤ B := by unfold u; linarith
      have fu : cost c (T.erase e) ≤ (↑(K+(k+1) : ℕ) : ℝ)*(u/100000000000000) := by
        have a : cost c (T.erase e) ≤ u := by unfold u; linarith [h.cp e]
        have b : (100000000000000 : ℝ) ≤ (↑(K+(k+1) : ℕ) : ℝ) := by
          exact_mod_cast (show 100000000000000 ≤ K+(k+1) by omega)
        linarith only [a,mul_le_mul_of_nonneg_right b hu.le]
      apply le_trans _ (large rates h hH' hM hM' hu _ bu fu)
      linarith only [cheap]
    obtain ⟨a,ha,hb⟩ := exchange h hH' hM hM' budget he
    let y := menu c M s H f a
    have hy : cost c y + cost c (T.erase e) ≤ B := by unfold y; linarith only [ha,eq,budget]
    have jump : V/1000 ≤ f y - f s := by
      have hx := menu_gain h.good c M s (T.erase e) a
      change f (y ∪ T.erase e) ≤ f (s ∪ T.erase e) + max 0 (f y - f s) at hx
      change f s + f (s ∪ T) ≤ f y + f (y ∪ T.erase e) + 29*V/H at hb
      rcases le_total 0 (f y - f s) with hn|hn
      · rw [max_eq_right hn] at hx; linarith only [hb,hx,err,cheap,hv]
      · rw [max_eq_left hn] at hx; linarith only [hb,hx,err,cheap,hv]
    rw [Nat.cast_succ] at progress
    have pr : V - f y < k*(V/1000) := by linarith only [jump,progress]
    rw [← Nat.add_assoc]
    apply le_trans _ (branch rates H (K+k) c B M s f a)
    apply le_trans _ (ih hy pr)
    rw [Nat.cast_add, Nat.cast_one]
    unfold y; linarith only [hb]

end

section
variable {f : F n} {x y : S n} {e : Fin n} {c : C n} {B V : ℝ}

/- The final deterministic tree. Its sole inputs besides replies are n,
   costs and budget. The apparent search for a reserve is only an analysis
   of which branch works, never a query about the unknown optimum. -/

variable (rates : Rates)

def chooseFinal (H K : ℕ) (c : C n) (B : ℝ) (f : F n) :=
  search rates H c B (2 * scale c B f) K ∅ f

lemma readFinal (H K : ℕ) : ∃ L : ℕ, ∀ {n : ℕ}, 0 < n →
    ∀ (c : C n) (B : ℝ), Reads (L*n) (chooseFinal rates H K c B) := by
  obtain ⟨L,hL⟩ := readSearch rates H K
  refine ⟨6+L, ?_⟩
  intro n hn c B
  rw [add_mul]
  exact (readScale c B hn).bind (fun v => search rates H c B (2*v) K ∅) (fun _ => hL hn _ _ _ _)

lemma works {H K J : ℕ} (hK : K = 100000000000000) (hH : H = 100000000000000000000)
    (hJ : J = K+1001) (hc : Param c B) (hf : OK f) :
    cost c (chooseFinal rates H J c B f) ≤ B ∧ ∀ T, cost c T ≤ B →
      (1/4 + 11/100) * f T ≤ f (chooseFinal rates H J c B f) := by
  refine ⟨feasible rates hc _ _ _ _ _, ?_⟩
  intro T hT
  let P := univ.filter (fun x : S n => cost c x ≤ B)
  obtain ⟨O,hO,hmax⟩ := exists_max_image P f (show P.Nonempty from ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩)
  have bound (x) (hx : cost c x ≤ B) := hmax x (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hbo := (mem_filter.mp hO).2
  by_cases vp : 0 < f O
  · have h : Upper c B f (f O) := ⟨hc,hf,vp,bound⟩
    obtain ⟨a,b⟩ := scale_bounds h O hbo
    have ub : 2*scale c B f ≤ 28*f O := by linarith
    have ht : cost c ∅ + cost c O ≤ B := by simpa using hbo
    have pr : f O - f ∅ < (↑(1001 : ℕ) : ℝ)*(f O/1000) := by push_cast; linarith [hf.1 ∅]
    have ans := buildReserve rates h a ub hK hH 1001 ht pr
    rw [empty_union] at ans
    have err : (↑(K+1001 : ℕ) : ℝ)*(29*f O/H) ≤ f O/1000 := by
      rw [Nat.cast_add, show (H:ℝ) = 100000000000000000000 by exact_mod_cast hH,
        show (K:ℝ) = 100000000000000 by exact_mod_cast hK]
      push_cast; linarith
    rw [← hJ] at ans
    unfold chooseFinal
    rw [← hJ] at err
    linarith only [bound T hT,ans,hf.1 ∅,err,vp]
  · linarith [hf.1 (chooseFinal rates H J c B f),bound T hT]

include rates in
theorem solve {H K J : ℕ} (hK : K = 100000000000000) (hH : H = 100000000000000000000)
    (hJ : J = K+1001) : Goal := by
  obtain ⟨L,hL⟩ := readFinal rates H J
  refine ⟨11/100,L,by norm_num,?_⟩
  intro n c B hB cp cb
  have hc : Param c B := ⟨hB,cp,cb⟩
  rcases n with _ | n
  · rw [mul_zero]
    refine ⟨1,by decide,fun _ => .output ∅,fun f hf => ?_⟩
    constructor
    · intro i; exact (cost_zero c).le.trans hB.le
    intro O _
    have he : O = ∅ := by ext i; exact Fin.elim0 i
    simp [he,QTree.eval]; linarith [hf.1 ∅]
  have result := hL (Nat.succ_pos n) c B 0 QTree.output
  rw [zero_add] at result
  obtain ⟨T,out⟩ := result
  refine ⟨1,by decide,fun _ => T,fun f hf => ?_⟩
  obtain ⟨a,b⟩ := works rates hK hH hJ hc hf
  have eq : T.eval f = chooseFinal rates H J c B f := out f
  constructor
  · intro i; rw [eq]; exact a
  intro O ho
  simpa [eq] using b O ho

end
end
end PriceSearch

theorem BR.solution : Boundless.Problems.Curated.LinearQueryKnapsackSubmodularQuarter.Goal :=
  PriceSearch.solve (rates := ⟨100000,9800,rfl,rfl⟩) (K := 100000000000000) (H := 100000000000000000000)
    (J := 100000000001001) rfl rfl rfl
