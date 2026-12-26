import Boundless.Problems.Curated.UniformInterpolantSizeGlGrz

/-!
Single-exponential dag-size uniform interpolants for the modal logics GL and Grz.

For a modal formula `phi` with subformula set `S` (size `m = dagSize phi`) and target
signature `sigma`, we stratify Hintikka types `t` over `S` by their set `B` of true boxed
subformulas. Descending by `|B|`, each type `t` receives a `sigma`-formula `chi t`
characterizing satisfaction of `t` in a `sigma`-bisimilar finite frame (via finite p-morphisms).
Every disjunction and conjunction in `chi t` shares previously defined formulas `chi t'`
for strictly larger `B'`, keeping the total dag-size within `2 ^ (10 * (m + 1))`.
-/

namespace CS_F_LOG_0122_Proof

open Boundless.Problems.Curated.UniformInterpolantSizeGlGrz

/-! ### Derived connectives and basic properties -/

def neg (a : Fml) : Fml := .imp a .bot
def top : Fml := neg .bot
def disj (a b : Fml) : Fml := .imp (neg a) b
def conj (a b : Fml) : Fml := .imp (.imp a (neg b)) .bot
def dia (a : Fml) : Fml := neg (.box (neg a))

def bigDisj : List Fml → Fml
  | [] => .bot
  | a :: rest => disj a (bigDisj rest)

def bigConj : List Fml → Fml
  | [] => top
  | a :: rest => conj a (bigConj rest)

section Semantics

variable {N : Nat} {R : Fin N → Fin N → Prop} {V : Nat → Fin N → Prop}

@[simp] lemma holds_neg (a : Fml) (w : Fin N) :
    holds R V (neg a) w ↔ ¬ holds R V a w := by
  simp [neg, holds]

@[simp] lemma holds_top (w : Fin N) : holds R V top w := by
  simp [top, neg, holds]

@[simp] lemma holds_disj (a b : Fml) (w : Fin N) :
    holds R V (disj a b) w ↔ holds R V a w ∨ holds R V b w := by
  simp only [disj, holds, holds_neg]
  exact Classical.or_iff_not_imp_left.symm

@[simp] lemma holds_conj (a b : Fml) (w : Fin N) :
    holds R V (conj a b) w ↔ holds R V a w ∧ holds R V b w := by
  simp only [conj, holds, holds_neg]
  tauto

@[simp] lemma holds_dia (a : Fml) (w : Fin N) :
    holds R V (dia a) w ↔ ∃ v, R w v ∧ holds R V a v := by
  simp only [dia, holds, holds_neg, not_forall, Classical.not_not, exists_prop]

lemma holds_bigDisj (L : List Fml) (w : Fin N) :
    holds R V (bigDisj L) w ↔ ∃ f ∈ L, holds R V f w := by
  induction L with
  | nil => simp [bigDisj, holds]
  | cons a rest ih => simp [bigDisj, ih]

lemma holds_bigConj (L : List Fml) (w : Fin N) :
    holds R V (bigConj L) w ↔ ∀ f ∈ L, holds R V f w := by
  induction L with
  | nil => simp [bigConj]
  | cons a rest ih => simp [bigConj, ih]

end Semantics

/-! ### Signature lemmas -/

lemma sig_neg (a : Fml) : sig (neg a) = sig a := by simp [neg, sig]
lemma sig_top : sig top = ∅ := by simp [top, neg, sig]
lemma sig_disj (a b : Fml) : sig (disj a b) = sig a ∪ sig b := by simp [disj, sig_neg, sig]
lemma sig_conj (a b : Fml) : sig (conj a b) = sig a ∪ sig b := by simp [conj, sig_neg, sig]
lemma sig_dia (a : Fml) : sig (dia a) = sig a := by simp [dia, sig_neg, sig]

lemma sig_bigDisj_subset {L : List Fml} {σ : Finset Nat}
    (h : ∀ f ∈ L, sig f ⊆ σ) : sig (bigDisj L) ⊆ σ := by
  induction L with
  | nil => simp [bigDisj, sig]
  | cons a rest ih =>
    simp only [bigDisj, sig_disj]
    exact Finset.union_subset (h a (by simp)) (ih (fun f hf => h f (by simp [hf])))

lemma sig_bigConj_subset {L : List Fml} {σ : Finset Nat}
    (h : ∀ f ∈ L, sig f ⊆ σ) : sig (bigConj L) ⊆ σ := by
  induction L with
  | nil => simp [bigConj, sig_top]
  | cons a rest ih =>
    simp only [bigConj, sig_conj]
    exact Finset.union_subset (h a (by simp)) (ih (fun f hf => h f (by simp [hf])))

lemma mem_subformulas_of_mem_sig {φ : Fml} {p : Nat} (h : p ∈ sig φ) :
    .var p ∈ subformulas φ := by
  induction φ with
  | var q => simp [sig] at h; subst h; simp [subformulas]
  | bot => simp [sig] at h
  | imp a b iha ihb =>
    simp only [sig, Finset.mem_union] at h
    simp only [subformulas, Finset.mem_insert, Finset.mem_union]
    rcases h with ha | hb
    · exact Or.inr (Or.inl (iha ha))
    · exact Or.inr (Or.inr (ihb hb))
  | box a iha =>
    simp only [sig] at h
    simp only [subformulas, Finset.mem_insert]
    exact Or.inr (iha h)

lemma mem_sig_of_var_mem_subformulas {φ : Fml} {p : Nat} (h : .var p ∈ subformulas φ) :
    p ∈ sig φ := by
  induction φ with
  | var q => simp [subformulas] at h; subst h; simp [sig]
  | bot => simp [subformulas] at h
  | imp a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    simp only [sig, Finset.mem_union]
    rcases h with h | ha | hb
    · cases h
    · exact Or.inl (iha ha)
    · exact Or.inr (ihb hb)
  | box a iha =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with h | ha
    · cases h
    · exact iha ha

/-! ### Subformula pool and DAG-size accounting -/

lemma self_mem_subformulas (f : Fml) : f ∈ subformulas f := by
  cases f <;> simp [subformulas]

lemma subformulas_subset_of_mem {f g : Fml} (h : g ∈ subformulas f) :
    subformulas g ⊆ subformulas f := by
  induction f with
  | var p =>
    simp only [subformulas, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | bot =>
    simp only [subformulas, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | imp a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box a iha =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | ha
    · exact Finset.Subset.rfl
    · exact (iha ha).trans (Finset.subset_insert _ _)

lemma dagSize_pos (f : Fml) : 1 ≤ dagSize f := by
  unfold dagSize
  exact Finset.card_pos.mpr ⟨f, self_mem_subformulas f⟩

lemma sig_card_le_dagSize (f : Fml) : (sig f).card ≤ dagSize f := by
  unfold dagSize
  have hsub : (sig f).image Fml.var ⊆ subformulas f := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact mem_subformulas_of_mem_sig hp
  have hinj : Function.Injective Fml.var := fun _ _ h => Fml.var.inj h
  calc (sig f).card = ((sig f).image Fml.var).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (subformulas f).card := Finset.card_le_card hsub

lemma card_sdiff_insert_le (a : Fml) (s base : Finset Fml) :
    (insert a s \ base).card ≤ (s \ base).card + 1 := by
  have hsub : insert a s \ base ⊆ insert a (s \ base) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
    rcases hx.1 with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨hs, hx.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

lemma card_sdiff_union_le (s t base : Finset Fml) :
    ((s ∪ t) \ base).card ≤ (s \ base).card + (t \ base).card := by
  have hsub : (s ∪ t) \ base ⊆ (s \ base) ∪ (t \ base) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    rcases hx.1 with hs | ht
    · exact Or.inl ⟨hs, hx.2⟩
    · exact Or.inr ⟨ht, hx.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma card_sdiff_eq_zero_of_subset {s base : Finset Fml} (h : s ⊆ base) :
    (s \ base).card = 0 := by
  rw [Finset.card_eq_zero]
  ext x
  simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
  exact fun hx => h hx

lemma card_sub_neg_sdiff (a : Fml) (base : Finset Fml) :
    (subformulas (neg a) \ base).card ≤ (subformulas a \ base).card + 2 := by
  simp only [neg, subformulas]
  have h1 := card_sdiff_insert_le (.imp a .bot) (subformulas a ∪ {.bot}) base
  have h2 := card_sdiff_union_le (subformulas a) {.bot} base
  have h3 : ({.bot} \ base : Finset Fml).card ≤ 1 :=
    (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  omega

lemma card_sub_disj_sdiff (a b : Fml) (base : Finset Fml) :
    (subformulas (disj a b) \ base).card ≤
      (subformulas a \ base).card + (subformulas b \ base).card + 3 := by
  simp only [disj, subformulas]
  have h1 := card_sdiff_insert_le (.imp (neg a) b) (subformulas (neg a) ∪ subformulas b) base
  have h2 := card_sdiff_union_le (subformulas (neg a)) (subformulas b) base
  have h3 := card_sub_neg_sdiff a base
  omega

lemma card_sub_conj_sdiff (a b : Fml) (base : Finset Fml) :
    (subformulas (conj a b) \ base).card ≤
      (subformulas a \ base).card + (subformulas b \ base).card + 5 := by
  simp only [conj, subformulas]
  have h1 := card_sdiff_insert_le (.imp (.imp a (neg b)) .bot)
    (insert (.imp a (neg b)) (subformulas a ∪ subformulas (neg b)) ∪ {.bot}) base
  have h2 := card_sdiff_union_le (insert (.imp a (neg b)) (subformulas a ∪ subformulas (neg b))) {.bot} base
  have h3 := card_sdiff_insert_le (.imp a (neg b)) (subformulas a ∪ subformulas (neg b)) base
  have h4 := card_sdiff_union_le (subformulas a) (subformulas (neg b)) base
  have h5 := card_sub_neg_sdiff b base
  have h6 : ({.bot} \ base : Finset Fml).card ≤ 1 :=
    (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  omega

lemma card_sub_box_sdiff (a : Fml) (base : Finset Fml) :
    (subformulas (.box a) \ base).card ≤ (subformulas a \ base).card + 1 := by
  simp only [subformulas]
  exact card_sdiff_insert_le (.box a) (subformulas a) base

lemma card_sub_dia_sdiff (a : Fml) (base : Finset Fml) :
    (subformulas (dia a) \ base).card ≤ (subformulas a \ base).card + 5 := by
  simp only [dia]
  have h1 := card_sub_neg_sdiff (.box (neg a)) base
  have h2 := card_sub_box_sdiff (neg a) base
  have h3 := card_sub_neg_sdiff a base
  omega

lemma card_sub_top_sdiff (base : Finset Fml) :
    (subformulas top \ base).card ≤ 3 := by
  simp only [top]
  have h1 := card_sub_neg_sdiff .bot base
  have h2 : (subformulas .bot \ base).card ≤ 1 := by
    simp only [subformulas]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  omega

lemma card_sub_bigDisj_sdiff (L : List Fml) (base : Finset Fml)
    (h : ∀ f ∈ L, subformulas f ⊆ base) :
    (subformulas (bigDisj L) \ base).card ≤ 3 * L.length + 1 := by
  induction L with
  | nil =>
    simp only [bigDisj, subformulas, List.length_nil]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  | cons a rest ih =>
    simp only [bigDisj, List.length_cons]
    have h1 := card_sub_disj_sdiff a (bigDisj rest) base
    have ha : (subformulas a \ base).card = 0 :=
      card_sdiff_eq_zero_of_subset (h a (by simp))
    have hr := ih (fun f hf => h f (by simp [hf]))
    omega

lemma card_sub_bigConj_sdiff (L : List Fml) (base : Finset Fml)
    (h : ∀ f ∈ L, subformulas f ⊆ base) :
    (subformulas (bigConj L) \ base).card ≤ 5 * L.length + 3 := by
  induction L with
  | nil =>
    simp only [bigConj, List.length_nil]
    have := card_sub_top_sdiff base
    omega
  | cons a rest ih =>
    simp only [bigConj, List.length_cons]
    have h1 := card_sub_conj_sdiff a (bigConj rest) base
    have ha : (subformulas a \ base).card = 0 :=
      card_sdiff_eq_zero_of_subset (h a (by simp))
    have hr := ih (fun f hf => h f (by simp [hf]))
    omega

lemma card_union_sdiff_le (U s : Finset Fml) :
    (U ∪ s).card ≤ U.card + (s \ U).card := by
  have hsub : U ∪ s ⊆ U ∪ (s \ U) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    by_cases hU : x ∈ U
    · exact Or.inl hU
    · rcases hx with h | h
      · exact False.elim (hU h)
      · exact Or.inr ⟨h, hU⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma card_sub_le_union_sdiff (f : Fml) (U : Finset Fml) :
    dagSize f ≤ U.card + (subformulas f \ U).card := by
  unfold dagSize
  calc (subformulas f).card ≤ (U ∪ subformulas f).card :=
        Finset.card_le_card Finset.subset_union_right
    _ ≤ U.card + (subformulas f \ U).card := card_union_sdiff_le U (subformulas f)

def poolFold {α : Type} (F : α → Finset Fml) : List α → Finset Fml → Finset Fml
  | [], U => U
  | a :: rest, U => poolFold F rest (U ∪ F a)

lemma subset_poolFold_init {α : Type} (F : α → Finset Fml) (xs : List α) (U : Finset Fml) :
    U ⊆ poolFold F xs U := by
  induction xs generalizing U with
  | nil => exact Finset.Subset.rfl
  | cons a rest ih => exact Finset.subset_union_left.trans (ih _)

lemma mem_poolFold_subset {α : Type} (F : α → Finset Fml) (xs : List α) (U : Finset Fml)
    {a : α} (ha : a ∈ xs) : F a ⊆ poolFold F xs U := by
  induction xs generalizing U with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hr
    · exact Finset.subset_union_right.trans (subset_poolFold_init F rest _)
    · exact ih _ hr

lemma card_poolFold_le {α : Type} (F : α → Finset Fml) (xs : List α) (U : Finset Fml) (D : Nat)
    (hstep : ∀ x ∈ xs, (F x \ U).card ≤ D) :
    (poolFold F xs U).card ≤ U.card + xs.length * D := by
  induction xs generalizing U with
  | nil => simp [poolFold]
  | cons a rest ih =>
    simp only [poolFold, List.length_cons]
    have hU : (U ∪ F a).card ≤ U.card + D := by
      calc (U ∪ F a).card ≤ U.card + (F a \ U).card := card_union_sdiff_le U (F a)
        _ ≤ U.card + D := Nat.add_le_add_left (hstep a (by simp)) _
    have hrest : ∀ x ∈ rest, (F x \ (U ∪ F a)).card ≤ D := by
      intro x hx
      have hsub : F x \ (U ∪ F a) ⊆ F x \ U := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_union] at hy ⊢
        exact ⟨hy.1, fun hyU => hy.2 (Or.inl hyU)⟩
      exact (Finset.card_le_card hsub).trans (hstep x (by simp [hx]))
    have h1 := ih (U ∪ F a) hrest
    calc (poolFold F rest (U ∪ F a)).card
        ≤ (U ∪ F a).card + rest.length * D := h1
      _ ≤ U.card + D + rest.length * D := Nat.add_le_add_right hU _
      _ = U.card + (rest.length + 1) * D := by rw [Nat.add_mul, Nat.one_mul]; omega

lemma sum_filter_range {α : Type} (xs : List α) (g : α → Nat) (n : Nat)
    (hlt : ∀ x ∈ xs, g x < n) :
    (List.range n).foldl (fun acc k => acc + (xs.filter (fun x => decide (g x = k))).length) 0 =
      xs.length := by
  induction xs with
  | nil =>
    have h0 : ∀ L : List Nat, L.foldl (fun acc _ => acc + 0) 0 = 0 := by
      intro L; induction L with | nil => rfl | cons _ r ih => simp only [List.foldl_cons, Nat.add_zero]; exact ih
    simp only [List.filter_nil, List.length_nil]
    exact h0 (List.range n)
  | cons a rest ih =>
    have hadd : ∀ (L' : List Nat) (c d : Nat),
        L'.foldl (fun acc k => acc + (rest.filter (fun x => decide (g x = k))).length) (c + d) =
        L'.foldl (fun acc k => acc + (rest.filter (fun x => decide (g x = k))).length) c + d := by
      intro L'
      induction L' with
      | nil => intro _ _; rfl
      | cons j r' ih' =>
        intro c d
        simp only [List.foldl_cons]
        have : c + d + (List.filter (fun x => decide (g x = j)) rest).length =
            (c + (List.filter (fun x => decide (g x = j)) rest).length) + d := by omega
        rw [this, ih']
    have hshift : ∀ (L : List Nat) (init : Nat),
        L.foldl (fun acc k => acc + ((a :: rest).filter (fun x => decide (g x = k))).length) init =
        L.foldl (fun acc k => acc + (rest.filter (fun x => decide (g x = k))).length) init +
        (L.filter (fun k => decide (g a = k))).length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons k r ihr =>
        intro init
        rw [List.foldl_cons, List.foldl_cons, List.filter_cons, List.filter_cons]
        by_cases hga : g a = k
        · simp only [hga, decide_true, ite_true, List.length_cons]
          rw [ihr, ← Nat.add_assoc, hadd r (init + (rest.filter (fun x => decide (g x = k))).length) 1, hga]
          omega
        · simp only [hga, decide_false, Bool.false_eq_true, ite_false]
          exact ihr _
    rw [hshift, ih (fun x hx => hlt x (by simp [hx]))]
    have ha_lt : g a < n := hlt a (by simp)
    have hsub : ∀ L : List Nat, L.Nodup → ∀ v ∈ L, (L.filter (fun k => decide (v = k))).length = 1 := by
      intro L hnd
      induction L with
      | nil => intro _ hv; cases hv
      | cons x r ihr =>
        intro v hv
        rw [List.nodup_cons] at hnd
        simp only [List.mem_cons] at hv
        simp only [List.filter_cons]
        rcases hv with rfl | hvr
        · simp only [decide_true, ite_true]
          have hempty : r.filter (fun k => decide (v = k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro k hk; simp only [decide_eq_true_eq]; rintro rfl; exact hnd.1 hk
          rw [hempty]; rfl
        · have hne : v ≠ x := fun h => hnd.1 (h ▸ hvr)
          simp only [hne, decide_false, Bool.false_eq_true, ite_false]
          exact ihr hnd.2 v hvr
    rw [hsub (List.range n) List.nodup_range (g a) (List.mem_range.mpr ha_lt), List.length_cons]

lemma pow_three_mul_two (m : Nat) :
    128 * (2 ^ m * (2 ^ m * 2 ^ m)) ≤ 2 ^ (10 * (m + 1) ^ 1) := by
  have h1 : 2 ^ m * (2 ^ m * 2 ^ m) = 2 ^ (m + (m + m)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  have h128 : (128 : Nat) = 2 ^ 7 := by decide
  rw [h1, h128, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by omega)
  simp only [Nat.pow_one]
  omega

/-! ### Sublist enumeration of finite subsets -/

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => sublists l ++ (sublists l).map (a :: ·)

lemma length_sublists {α : Type} (l : List α) : (sublists l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [sublists]
  | cons a rest ih =>
    simp only [sublists, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.pow_succ, Nat.mul_two]

lemma exists_sublist_toFinset {α : Type} [DecidableEq α] (l : List α) (t : Finset α)
    (ht : t ⊆ l.toFinset) : ∃ s ∈ sublists l, s.toFinset = t := by
  induction l generalizing t with
  | nil =>
    have hte : t = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := ht hx; simp at this
    exact ⟨[], by simp [sublists], by simp [hte]⟩
  | cons a rest ih =>
    have ht' : t.erase a ⊆ rest.toFinset := by
      intro x hx
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      have hxt : x ∈ t := (Finset.mem_erase.mp hx).2
      have hxa := ht hxt
      simp only [List.toFinset_cons, Finset.mem_insert] at hxa
      exact hxa.resolve_left hne
    rcases ih (t.erase a) ht' with ⟨s, hs, hseq⟩
    by_cases ha : a ∈ t
    · refine ⟨a :: s, ?_, ?_⟩
      · simp only [sublists, List.mem_append, List.mem_map]
        exact Or.inr ⟨s, hs, rfl⟩
      · simp only [List.toFinset_cons, hseq, Finset.insert_erase ha]
    · refine ⟨s, ?_, ?_⟩
      · simp only [sublists, List.mem_append]
        exact Or.inl hs
      · rw [hseq, Finset.erase_eq_of_notMem ha]

/-! ### Finite models and p-morphisms (functional bisimulations) -/

structure FinModel where
  N : Nat
  R : Fin N → Fin N → Prop
  V : Nat → Fin N → Prop

def emptyModel : FinModel where
  N := 0
  R := fun i _ => Fin.elim0 i
  V := fun _ i => Fin.elim0 i

def disjUnionModel (M₁ M₂ : FinModel) : FinModel where
  N := M₁.N + M₂.N
  R := fun i j =>
    if hi : i.val < M₁.N then
      if hj : j.val < M₁.N then M₁.R ⟨i.val, hi⟩ ⟨j.val, hj⟩ else False
    else
      if _ : j.val < M₁.N then False
      else M₂.R ⟨i.val - M₁.N, by omega⟩ ⟨j.val - M₁.N, by omega⟩
  V := fun p i =>
    if hi : i.val < M₁.N then M₁.V p ⟨i.val, hi⟩
    else M₂.V p ⟨i.val - M₁.N, by omega⟩

def addRootModel (isRefl : Bool) (vRoot : Nat → Prop) (M : FinModel) : FinModel where
  N := M.N + 1
  R := fun i j =>
    if hi : i.val = 0 then
      if j.val = 0 then isRefl = true else True
    else
      if hj : j.val = 0 then False
      else M.R ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨j.val - 1, by have := j.isLt; omega⟩
  V := fun p i =>
    if hi : i.val = 0 then vRoot p
    else M.V p ⟨i.val - 1, by have := i.isLt; omega⟩

@[simp] lemma emptyModel_N : emptyModel.N = 0 := rfl
@[simp] lemma disjUnionModel_N (M₁ M₂ : FinModel) : (disjUnionModel M₁ M₂).N = M₁.N + M₂.N := rfl
@[simp] lemma addRootModel_N (b : Bool) (v : Nat → Prop) (M : FinModel) :
    (addRootModel b v M).N = M.N + 1 := rfl

lemma glFrame_empty : GLFrame emptyModel.N emptyModel.R :=
  ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩

lemma grzFrame_empty : GrzFrame emptyModel.N emptyModel.R :=
  ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩

lemma glFrame_disjUnion {M₁ M₂ : FinModel}
    (h₁ : GLFrame M₁.N M₁.R) (h₂ : GLFrame M₂.N M₂.R) :
    GLFrame (disjUnionModel M₁ M₂).N (disjUnionModel M₁ M₂).R := by
  constructor
  · intro a b c hab hbc
    simp only [disjUnionModel] at hab hbc ⊢
    by_cases ha : a.val < M₁.N <;> by_cases hb : b.val < M₁.N <;> by_cases hc : c.val < M₁.N
    · simp only [ha, hb, hc, dite_true] at hab hbc ⊢; exact h₁.1 _ _ _ hab hbc
    · simp only [hb, hc, dite_true, dite_false] at hbc
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [hb, hc, dite_true, dite_false] at hbc
    · simp only [ha, hb, hc, dite_false] at hab hbc ⊢; exact h₂.1 _ _ _ hab hbc
  · intro a haa
    simp only [disjUnionModel] at haa
    by_cases ha : a.val < M₁.N
    · simp only [ha, dite_true] at haa; exact h₁.2 _ haa
    · simp only [ha, dite_false] at haa; exact h₂.2 _ haa

lemma grzFrame_disjUnion {M₁ M₂ : FinModel}
    (h₁ : GrzFrame M₁.N M₁.R) (h₂ : GrzFrame M₂.N M₂.R) :
    GrzFrame (disjUnionModel M₁ M₂).N (disjUnionModel M₁ M₂).R := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [disjUnionModel]
    by_cases ha : a.val < M₁.N
    · simp only [ha, dite_true]; exact h₁.1 _
    · simp only [ha, dite_false]; exact h₂.1 _
  · intro a b c hab hbc
    simp only [disjUnionModel] at hab hbc ⊢
    by_cases ha : a.val < M₁.N <;> by_cases hb : b.val < M₁.N <;> by_cases hc : c.val < M₁.N
    · simp only [ha, hb, hc, dite_true] at hab hbc ⊢; exact h₁.2.1 _ _ _ hab hbc
    · simp only [hb, hc, dite_true, dite_false] at hbc
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [hb, hc, dite_true, dite_false] at hbc
    · simp only [ha, hb, hc, dite_false] at hab hbc ⊢; exact h₂.2.1 _ _ _ hab hbc
  · intro a b hab hba
    simp only [disjUnionModel] at hab hba
    by_cases ha : a.val < M₁.N <;> by_cases hb : b.val < M₁.N
    · simp only [ha, hb, dite_true] at hab hba
      have hval : (⟨a.val, ha⟩ : Fin M₁.N).val = (⟨b.val, hb⟩ : Fin M₁.N).val :=
        congrArg Fin.val (h₁.2.2 _ _ hab hba)
      exact Fin.ext hval
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [ha, hb, dite_true, dite_false] at hab
    · simp only [ha, hb, dite_false] at hab hba
      have hval : a.val - M₁.N = b.val - M₁.N :=
        congrArg Fin.val (h₂.2.2 _ _ hab hba)
      exact Fin.ext (by omega)

lemma glFrame_addRoot {vRoot : Nat → Prop} {M : FinModel} (hM : GLFrame M.N M.R) :
    GLFrame (addRootModel false vRoot M).N (addRootModel false vRoot M).R := by
  constructor
  · intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
    cases a with
    | zero =>
      cases b with
      | zero => simp [addRootModel] at hab
      | succ b =>
        cases c with
        | zero => simp [addRootModel] at hbc
        | succ c => simp [addRootModel]
    | succ a =>
      cases b with
      | zero => simp [addRootModel] at hab
      | succ b =>
        cases c with
        | zero => simp [addRootModel] at hbc
        | succ c =>
          simp only [addRootModel] at hab hbc ⊢
          exact hM.1 _ _ _ hab hbc
  · intro ⟨a, ha⟩ haa
    cases a with
    | zero => simp [addRootModel] at haa
    | succ a =>
      simp only [addRootModel] at haa
      exact hM.2 _ haa

lemma grzFrame_addRoot {vRoot : Nat → Prop} {M : FinModel} (hM : GrzFrame M.N M.R) :
    GrzFrame (addRootModel true vRoot M).N (addRootModel true vRoot M).R := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a, ha⟩
    cases a with
    | zero => simp [addRootModel]
    | succ a => simp only [addRootModel]; exact hM.1 _
  · intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
    cases a with
    | zero =>
      cases c with
      | zero => simp [addRootModel]
      | succ c => simp [addRootModel]
    | succ a =>
      cases b with
      | zero => simp [addRootModel] at hab
      | succ b =>
        cases c with
        | zero => simp [addRootModel] at hbc
        | succ c =>
          simp only [addRootModel] at hab hbc ⊢
          exact hM.2.1 _ _ _ hab hbc
  · intro ⟨a, ha⟩ ⟨b, hb⟩ hab hba
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => simp [addRootModel] at hba
    | succ a =>
      cases b with
      | zero => simp [addRootModel] at hab
      | succ b =>
        simp only [addRootModel] at hab hba
        have hval : a = b := congrArg Fin.val (hM.2.2 _ _ hab hba)
        exact Fin.ext (by dsimp; omega)

lemma pmorphism_holds {N' N : Nat} {R' : Fin N' → Fin N' → Prop} {R : Fin N → Fin N → Prop}
    {V' : Nat → Fin N' → Prop} {V : Nat → Fin N → Prop}
    {f : Fin N' → Fin N} {keep : Nat → Prop}
    (hval : ∀ p x, keep p → (V' p x ↔ V p (f x)))
    (hforth : ∀ x y, R' x y → R (f x) (f y))
    (hback : ∀ x v, R (f x) v → ∃ y, R' x y ∧ f y = v) :
    ∀ ψ : Fml, (∀ p ∈ sig ψ, keep p) → ∀ x, holds R' V' ψ x ↔ holds R V ψ (f x) := by
  intro ψ
  induction ψ with
  | var p => intro hkeep x; exact hval p x (hkeep p (by simp [sig]))
  | bot => intro _ _; simp [holds]
  | imp a b iha ihb =>
    intro hkeep x
    simp only [holds]
    have ha := iha (fun p hp => hkeep p (by simp [sig, hp])) x
    have hb := ihb (fun p hp => hkeep p (by simp [sig, hp])) x
    tauto
  | box a iha =>
    intro hkeep x
    simp only [holds]
    have ha := iha (fun p hp => hkeep p (by simp [sig, hp]))
    constructor
    · intro h v hRv
      rcases hback x v hRv with ⟨y, hR'xy, rfl⟩
      exact (ha y).mp (h y hR'xy)
    · intro h y hR'xy
      exact (ha y).mpr (h (f y) (hforth x y hR'xy))

lemma holds_disjUnion_left (M₁ M₂ : FinModel) (ψ : Fml) (x : Fin M₁.N) :
    holds (disjUnionModel M₁ M₂).R (disjUnionModel M₁ M₂).V ψ
      ⟨x.val, by simp only [disjUnionModel_N]; omega⟩ ↔ holds M₁.R M₁.V ψ x := by
  induction ψ generalizing x with
  | var p => simp [disjUnionModel, holds, x.isLt]
  | bot => simp [holds]
  | imp a b iha ihb => simp only [holds]; rw [iha x, ihb x]
  | box a iha =>
    simp only [holds]
    constructor
    · intro h y hxy
      have hR : (disjUnionModel M₁ M₂).R ⟨x.val, by simp only [disjUnionModel_N]; omega⟩
          ⟨y.val, by simp only [disjUnionModel_N]; omega⟩ := by
        simp [disjUnionModel, x.isLt, y.isLt, hxy]
      exact (iha y).mp (h ⟨y.val, by simp only [disjUnionModel_N]; omega⟩ hR)
    · intro h y hxy
      by_cases hy : y.val < M₁.N
      · have hxy' : M₁.R x ⟨y.val, hy⟩ := by simpa [disjUnionModel, x.isLt, hy] using hxy
        exact (iha ⟨y.val, hy⟩).mpr (h ⟨y.val, hy⟩ hxy')
      · simp [disjUnionModel, x.isLt, hy] at hxy

lemma holds_disjUnion_right (M₁ M₂ : FinModel) (ψ : Fml) (x : Fin M₂.N) :
    holds (disjUnionModel M₁ M₂).R (disjUnionModel M₁ M₂).V ψ
      ⟨M₁.N + x.val, by simp only [disjUnionModel_N]; omega⟩ ↔ holds M₂.R M₂.V ψ x := by
  induction ψ generalizing x with
  | var p =>
    have hge : ¬ (M₁.N + x.val < M₁.N) := by omega
    simp [disjUnionModel, holds, hge]
  | bot => simp [holds]
  | imp a b iha ihb => simp only [holds]; rw [iha x, ihb x]
  | box a iha =>
    have hge : ¬ (M₁.N + x.val < M₁.N) := by omega
    simp only [holds]
    constructor
    · intro h y hxy
      have hyge : ¬ (M₁.N + y.val < M₁.N) := by omega
      have hR : (disjUnionModel M₁ M₂).R ⟨M₁.N + x.val, by simp only [disjUnionModel_N]; omega⟩
          ⟨M₁.N + y.val, by simp only [disjUnionModel_N]; omega⟩ := by
        simp [disjUnionModel, hge, hyge, hxy]
      exact (iha y).mp (h ⟨M₁.N + y.val, by simp only [disjUnionModel_N]; omega⟩ hR)
    · intro h y hxy
      have hyLt : y.val < M₁.N + M₂.N := y.isLt
      by_cases hy : y.val < M₁.N
      · simp [disjUnionModel, hge, hy] at hxy
      · have hxy' : M₂.R x ⟨y.val - M₁.N, by omega⟩ := by
          simpa [disjUnionModel, hge, hy] using hxy
        have hy_eq : (⟨M₁.N + (y.val - M₁.N), by simp only [disjUnionModel_N]; omega⟩ :
            Fin (disjUnionModel M₁ M₂).N) = y :=
          Fin.ext (by dsimp; omega)
        rw [← hy_eq]
        exact (iha ⟨y.val - M₁.N, by omega⟩).mpr (h ⟨y.val - M₁.N, by omega⟩ hxy')

lemma holds_addRoot_succ (isRefl : Bool) (vRoot : Nat → Prop) (M : FinModel) (ψ : Fml) (x : Fin M.N) :
    holds (addRootModel isRefl vRoot M).R (addRootModel isRefl vRoot M).V ψ
      ⟨x.val + 1, by simp only [addRootModel_N]; omega⟩ ↔ holds M.R M.V ψ x := by
  induction ψ generalizing x with
  | var p => simp [addRootModel, holds]
  | bot => simp [holds]
  | imp a b iha ihb => simp only [holds]; rw [iha x, ihb x]
  | box a iha =>
    simp only [holds]
    constructor
    · intro h y hxy
      have hR : (addRootModel isRefl vRoot M).R ⟨x.val + 1, by simp only [addRootModel_N]; omega⟩
          ⟨y.val + 1, by simp only [addRootModel_N]; omega⟩ := by
        simpa [addRootModel] using hxy
      exact (iha y).mp (h ⟨y.val + 1, by simp only [addRootModel_N]; omega⟩ hR)
    · intro h ⟨y, hy⟩ hxy
      have hy' : y < M.N + 1 := hy
      cases y with
      | zero => simp [addRootModel] at hxy
      | succ y =>
        have hxy' : M.R x ⟨y, by omega⟩ := by simpa [addRootModel] using hxy
        exact (iha ⟨y, by omega⟩).mpr (h ⟨y, by omega⟩ hxy')

structure PMorphModel (N : Nat) (R : Fin N → Fin N → Prop) (V : Nat → Fin N → Prop)
    (keep : Nat → Prop) (frame : (M : Nat) → (Fin M → Fin M → Prop) → Prop) where
  mod : FinModel
  hframe : frame mod.N mod.R
  f : Fin mod.N → Fin N
  hval : ∀ p x, keep p → (mod.V p x ↔ V p (f x))
  hforth : ∀ x y, mod.R x y → R (f x) (f y)
  hback : ∀ x v, R (f x) v → ∃ y, mod.R x y ∧ f y = v

structure RootedPMorph (N : Nat) (R : Fin N → Fin N → Prop) (V : Nat → Fin N → Prop)
    (keep : Nat → Prop) (frame : (M : Nat) → (Fin M → Fin M → Prop) → Prop) (w : Fin N) where
  pm : PMorphModel N R V keep frame
  hpos : 0 < pm.mod.N
  hroot : pm.f ⟨0, hpos⟩ = w
  hreach : ∀ x : Fin pm.mod.N, x.val = 0 ∨ pm.mod.R ⟨0, hpos⟩ x

def disjUnionPM {N : Nat} {R : Fin N → Fin N → Prop} {V : Nat → Fin N → Prop}
    {keep : Nat → Prop} {frame : (M : Nat) → (Fin M → Fin M → Prop) → Prop}
    (hframe_union : ∀ M₁ M₂ : FinModel, frame M₁.N M₁.R → frame M₂.N M₂.R →
      frame (disjUnionModel M₁ M₂).N (disjUnionModel M₁ M₂).R)
    (P₁ P₂ : PMorphModel N R V keep frame) : PMorphModel N R V keep frame where
  mod := disjUnionModel P₁.mod P₂.mod
  hframe := hframe_union P₁.mod P₂.mod P₁.hframe P₂.hframe
  f := fun i =>
    if hi : i.val < P₁.mod.N then P₁.f ⟨i.val, hi⟩
    else P₂.f ⟨i.val - P₁.mod.N, by have := i.isLt; simp at this; omega⟩
  hval := fun p i hp => by
    have := i.isLt; simp at this
    by_cases hi : i.val < P₁.mod.N
    · simp only [disjUnionModel, hi, dite_true]; exact P₁.hval p ⟨i.val, hi⟩ hp
    · simp only [disjUnionModel, hi, dite_false]; exact P₂.hval p ⟨i.val - P₁.mod.N, by omega⟩ hp
  hforth := fun i j hij => by
    by_cases hi : i.val < P₁.mod.N <;> by_cases hj : j.val < P₁.mod.N
    · simp only [disjUnionModel, hi, hj, dite_true] at hij ⊢; exact P₁.hforth _ _ hij
    · simp only [disjUnionModel, hi, hj, dite_true, dite_false] at hij
    · simp only [disjUnionModel, hi, hj, dite_true, dite_false] at hij
    · simp only [disjUnionModel, hi, hj, dite_false] at hij ⊢; exact P₂.hforth _ _ hij
  hback := fun i v hiv => by
    have hiLt := i.isLt; simp at hiLt
    by_cases hi : i.val < P₁.mod.N
    · simp only [hi, dite_true] at hiv
      rcases P₁.hback ⟨i.val, hi⟩ v hiv with ⟨y, hyR, hyf⟩
      refine ⟨⟨y.val, by simp; omega⟩, ?_, ?_⟩
      · simp [disjUnionModel, hi, y.isLt, hyR]
      · simp [y.isLt, hyf]
    · simp only [hi, dite_false] at hiv
      rcases P₂.hback ⟨i.val - P₁.mod.N, by omega⟩ v hiv with ⟨y, hyR, hyf⟩
      have hyge : ¬ (P₁.mod.N + y.val < P₁.mod.N) := by omega
      refine ⟨⟨P₁.mod.N + y.val, by simp only [disjUnionModel_N]; omega⟩, ?_, ?_⟩
      · simp [disjUnionModel, hi, hyge, hyR]
      · simp [hyge, hyf]

lemma union_list_pm {N : Nat} {R : Fin N → Fin N → Prop} {V : Nat → Fin N → Prop}
    {keep : Nat → Prop} {frame : (M : Nat) → (Fin M → Fin M → Prop) → Prop}
    (hframe_empty : frame emptyModel.N emptyModel.R)
    (hframe_union : ∀ M₁ M₂ : FinModel, frame M₁.N M₁.R → frame M₂.N M₂.R →
      frame (disjUnionModel M₁ M₂).N (disjUnionModel M₁ M₂).R)
    (ms : List (PMorphModel N R V keep frame)) :
    ∃ U : PMorphModel N R V keep frame,
      (∀ x : Fin U.mod.N, ∃ P ∈ ms, ∃ y : Fin P.mod.N,
        U.f x = P.f y ∧ ∀ ψ, holds U.mod.R U.mod.V ψ x ↔ holds P.mod.R P.mod.V ψ y) ∧
      (∀ P ∈ ms, ∀ y : Fin P.mod.N, ∃ x : Fin U.mod.N,
        U.f x = P.f y ∧ ∀ ψ, holds U.mod.R U.mod.V ψ x ↔ holds P.mod.R P.mod.V ψ y) := by
  induction ms with
  | nil =>
    refine ⟨⟨emptyModel, hframe_empty, fun i => Fin.elim0 i,
      fun _ i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_, ?_⟩
    · intro x; exact Fin.elim0 x
    · intro P hP; cases hP
  | cons P rest ih =>
    rcases ih with ⟨U, hU_ex, hU_emb⟩
    let U' := disjUnionPM hframe_union P U
    refine ⟨U', ?_, ?_⟩
    · intro x
      have hxLt : x.val < P.mod.N + U.mod.N := x.isLt
      by_cases hx : x.val < P.mod.N
      · refine ⟨P, by simp, ⟨x.val, hx⟩, ?_, ?_⟩
        · simp [U', disjUnionPM, hx]
        · intro ψ
          have hx_eq : (⟨(⟨x.val, hx⟩ : Fin P.mod.N).val, by simp only [disjUnionModel_N]; omega⟩ :
              Fin (disjUnionModel P.mod U.mod).N) = x := Fin.ext rfl
          have hl := holds_disjUnion_left P.mod U.mod ψ ⟨x.val, hx⟩
          rw [hx_eq] at hl
          exact hl
      · rcases hU_ex ⟨x.val - P.mod.N, by omega⟩ with ⟨Q, hQ, y, hfy, hψ⟩
        refine ⟨Q, by simp [hQ], y, ?_, ?_⟩
        · simpa [U', disjUnionPM, hx] using hfy
        · intro ψ
          have hx_eq : (⟨P.mod.N + (x.val - P.mod.N), by simp only [disjUnionModel_N]; omega⟩ :
              Fin (disjUnionModel P.mod U.mod).N) = x := Fin.ext (by dsimp; omega)
          have hl := holds_disjUnion_right P.mod U.mod ψ ⟨x.val - P.mod.N, by omega⟩
          rw [hx_eq] at hl
          exact hl.trans (hψ ψ)
    · intro Q hQ y
      simp only [List.mem_cons] at hQ
      rcases hQ with hQP | hQr
      · subst hQP
        refine ⟨⟨y.val, by simp only [U', disjUnionPM, disjUnionModel_N]; omega⟩, ?_, ?_⟩
        · simp [U', disjUnionPM, y.isLt]
        · intro ψ; exact holds_disjUnion_left Q.mod U.mod ψ y
      · rcases hU_emb Q hQr y with ⟨x, hfx, hψ⟩
        have hge : ¬ (P.mod.N + x.val < P.mod.N) := by omega
        refine ⟨⟨P.mod.N + x.val, by simp only [U', disjUnionPM, disjUnionModel_N]; omega⟩, ?_, ?_⟩
        · simpa [U', disjUnionPM, hge] using hfx
        · intro ψ; exact (holds_disjUnion_right P.mod U.mod ψ x).trans (hψ ψ)

/-! ### Hintikka types and shared subformula setup -/

def IsGLType (S : Finset Fml) (t : Finset Fml) : Prop :=
  t ⊆ S ∧ .bot ∉ t ∧ ∀ a b, .imp a b ∈ S → (.imp a b ∈ t ↔ (a ∈ t → b ∈ t))

def IsGrzType (S : Finset Fml) (t : Finset Fml) : Prop :=
  IsGLType S t ∧ ∀ a, .box a ∈ S → .box a ∈ t → a ∈ t

def isBoxFml : Fml → Bool
  | .box _ => true
  | _ => false

def boxSub (S : Finset Fml) : Finset Fml :=
  S.filter (fun f => isBoxFml f = true)

lemma boxSub_subset (S : Finset Fml) : boxSub S ⊆ S := Finset.filter_subset _ _

lemma mem_boxSub_iff {S : Finset Fml} {f : Fml} :
    f ∈ boxSub S ↔ f ∈ S ∧ ∃ a, f = .box a := by
  simp only [boxSub, Finset.mem_filter]
  cases f <;> simp [isBoxFml]

def boxOf (S t : Finset Fml) : Finset Fml := boxSub S ∩ t

lemma boxOf_subset_boxSub (S t : Finset Fml) : boxOf S t ⊆ boxSub S := Finset.inter_subset_left

lemma mem_boxOf_iff {S t : Finset Fml} {a : Fml} :
    .box a ∈ boxOf S t ↔ .box a ∈ S ∧ .box a ∈ t := by
  simp [boxOf, mem_boxSub_iff]

noncomputable def worldType {N : Nat} (R : Fin N → Fin N → Prop) (V : Nat → Fin N → Prop)
    (S : Finset Fml) (w : Fin N) : Finset Fml := by
  classical exact S.filter (fun f => holds R V f w)

lemma mem_worldType {N : Nat} {R : Fin N → Fin N → Prop} {V : Nat → Fin N → Prop}
    {S : Finset Fml} {w : Fin N} {f : Fml} :
    f ∈ worldType R V S w ↔ f ∈ S ∧ holds R V f w := by
  classical simp [worldType]

lemma worldType_isGLType {N : Nat} (R : Fin N → Fin N → Prop) (V : Nat → Fin N → Prop)
    (φ : Fml) (w : Fin N) : IsGLType (subformulas φ) (worldType R V (subformulas φ) w) := by
  refine ⟨by classical exact Finset.filter_subset _ _, ?_, ?_⟩
  · simp [mem_worldType, holds]
  · intro a b hab
    have hsub := subformulas_subset_of_mem hab
    have ha : a ∈ subformulas φ := hsub (by simp [subformulas, self_mem_subformulas])
    have hb : b ∈ subformulas φ := hsub (by simp [subformulas, self_mem_subformulas])
    simp [mem_worldType, hab, ha, hb, holds]

lemma worldType_isGrzType {N : Nat} {R : Fin N → Fin N → Prop} (hrefl : ∀ w, R w w)
    (V : Nat → Fin N → Prop) (φ : Fml) (w : Fin N) :
    IsGrzType (subformulas φ) (worldType R V (subformulas φ) w) := by
  refine ⟨worldType_isGLType R V φ w, ?_⟩
  intro a hba hmem
  have hsub := subformulas_subset_of_mem hba
  have ha : a ∈ subformulas φ := hsub (by simp [subformulas, self_mem_subformulas])
  rw [mem_worldType] at hmem ⊢
  exact ⟨ha, hmem.2 w (hrefl w)⟩

def litFml (sigVars : List Nat) (t : Finset Fml) : Fml :=
  bigConj (sigVars.map (fun p => if .var p ∈ t then .var p else neg (.var p)))

lemma holds_litFml {N : Nat} {R : Fin N → Fin N → Prop} {V : Nat → Fin N → Prop}
    (sigVars : List Nat) (t : Finset Fml) (w : Fin N) :
    holds R V (litFml sigVars t) w ↔
      ∀ p ∈ sigVars, (V p w ↔ .var p ∈ t) := by
  simp only [litFml, holds_bigConj, List.mem_map]
  constructor
  · intro h p hp
    have h1 := h _ ⟨p, hp, rfl⟩
    by_cases hpt : .var p ∈ t
    · simp only [hpt, ite_true, holds] at h1; simp [h1, hpt]
    · simp only [hpt, ite_false, holds_neg, holds] at h1; simp [h1, hpt]
  · intro h f hf
    rcases hf with ⟨p, hp, rfl⟩
    have h1 := h p hp
    by_cases hpt : .var p ∈ t
    · simp only [hpt, ite_true, holds]; exact h1.mpr hpt
    · simp only [hpt, ite_false, holds_neg, holds]; intro hv; exact hpt (h1.mp hv)

lemma sig_litFml_subset {sigVars : List Nat} {σ : Finset Nat}
    (hvars : ∀ p ∈ sigVars, p ∈ σ) (t : Finset Fml) :
    sig (litFml sigVars t) ⊆ σ := by
  apply sig_bigConj_subset
  intro f hf
  rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
  by_cases hpt : .var p ∈ t
  · simp [hpt, sig, hvars p hp]
  · simp [hpt, sig_neg, sig, hvars p hp]

lemma card_sub_litFml_sdiff (sigVars : List Nat) (t : Finset Fml) (base : Finset Fml)
    (hvar : ∀ p ∈ sigVars, Fml.var p ∈ base) (hbot : Fml.bot ∈ base) :
    (subformulas (litFml sigVars t) \ base).card ≤ 6 * sigVars.length + 3 := by
  let U := base ∪ (sigVars.map (fun p => neg (.var p))).toFinset
  have hU : (U \ base).card ≤ sigVars.length := by
    have hsub : U \ base ⊆ (sigVars.map (fun p => neg (.var p))).toFinset := by
      intro x hx
      simp only [U, Finset.mem_sdiff, Finset.mem_union] at hx
      rcases hx.1 with hb | hm
      · exact False.elim (hx.2 hb)
      · exact hm
    calc (U \ base).card ≤ (sigVars.map (fun p => neg (.var p))).toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ (sigVars.map (fun p => neg (.var p))).length := List.toFinset_card_le _
      _ = sigVars.length := List.length_map _
  have hmemU : ∀ f ∈ sigVars.map (fun p => if .var p ∈ t then .var p else neg (.var p)),
      subformulas f ⊆ U := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
    by_cases hpt : .var p ∈ t
    · simp only [hpt, ite_true, subformulas]
      intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
      exact Finset.mem_union_left _ (hvar p hp)
    · simp only [hpt, ite_false, neg, subformulas]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      · exact Finset.mem_union_left _ (hvar p hp)
      · exact Finset.mem_union_left _ hbot
  have hconj := card_sub_bigConj_sdiff _ U hmemU
  simp only [List.length_map] at hconj
  change (subformulas (litFml sigVars t) \ U).card ≤ 5 * sigVars.length + 3 at hconj
  have hsub : subformulas (litFml sigVars t) \ base ⊆
      (subformulas (litFml sigVars t) \ U) ∪ (U \ base) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    by_cases hxU : x ∈ U
    · exact Or.inr ⟨hxU, hx.2⟩
    · exact Or.inl ⟨hx.1, hxU⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma truth_lemma_of_type {N : Nat} {R : Fin N → Fin N → Prop} {V : Nat → Fin N → Prop}
    {φ : Fml} {t : Finset Fml} (ht : IsGLType (subformulas φ) t) {w : Fin N}
    (hvar : ∀ p, .var p ∈ subformulas φ → (V p w ↔ .var p ∈ t))
    (hbox : ∀ a, .box a ∈ subformulas φ → (holds R V (.box a) w ↔ .box a ∈ t)) :
    ∀ γ ∈ subformulas φ, holds R V γ w ↔ γ ∈ t := by
  intro γ
  induction γ with
  | var p => intro hp; exact hvar p hp
  | bot => intro _; simp [holds, ht.2.1]
  | imp a b iha ihb =>
    intro hab
    have hsub := subformulas_subset_of_mem hab
    have ha : a ∈ subformulas φ := hsub (by simp [subformulas, self_mem_subformulas])
    have hb : b ∈ subformulas φ := hsub (by simp [subformulas, self_mem_subformulas])
    rw [ht.2.2 a b hab]
    simp only [holds, iha ha, ihb hb]
  | box a _ => intro hba; exact hbox a hba

/-! ### Finite-order well-foundedness helpers -/

noncomputable def strictSuccCard {N : Nat} (R : Fin N → Fin N → Prop) (w : Fin N) : Nat := by
  classical exact (Finset.univ.filter (fun v : Fin N => R w v ∧ w ≠ v)).card

lemma strictSuccCard_lt {N : Nat} {R : Fin N → Fin N → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hasym : ∀ a b, R a b → R b a → a = b)
    {w v : Fin N} (hRwv : R w v) (hne : w ≠ v) :
    strictSuccCard R v < strictSuccCard R w := by
  classical
  unfold strictSuccCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨htrans w v u hRwv hu.1, ?_⟩
    intro hwu; subst hwu; exact hne (hasym w v hRwv hu.1)
  · intro heq
    have hv_in : v ∈ Finset.univ.filter (fun u : Fin N => R w u ∧ w ≠ u) := by simp [hRwv, hne]
    rw [← heq] at hv_in
    simp at hv_in

lemma exists_maximal_fin {N : Nat} {R : Fin N → Fin N → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hasym : ∀ a b, R a b → R b a → a = b)
    (P : Fin N → Prop) (hne : ∃ w, P w) :
    ∃ w, P w ∧ ∀ v, R w v → w ≠ v → ¬ P v := by
  have haux : ∀ k w, strictSuccCard R w ≤ k → P w →
      ∃ u, P u ∧ ∀ v, R u v → u ≠ v → ¬ P v := by
    intro k
    induction k with
    | zero =>
      intro w hle hPw
      refine ⟨w, hPw, fun v hRwv hne' _ => ?_⟩
      have hlt := strictSuccCard_lt htrans hasym hRwv hne'
      omega
    | succ k ih =>
      intro w hle hPw
      by_cases hmax : ∀ v, R w v → w ≠ v → ¬ P v
      · exact ⟨w, hPw, hmax⟩
      · push Not at hmax
        rcases hmax with ⟨v, hRwv, hne', hPv⟩
        have hlt := strictSuccCard_lt htrans hasym hRwv hne'
        exact ih v (by omega) hPv
  rcases hne with ⟨w, hPw⟩
  exact haux (strictSuccCard R w) w (Nat.le_refl _) hPw

/-! ### Part 1: Single-exponential uniform interpolant for GL -/

section GLProof

variable (φ : Fml) (σ : Finset Nat)

noncomputable def glS : Finset Fml := subformulas φ
noncomputable def glSList : List Fml := (glS φ).toList
noncomputable def glBS : Finset Fml := boxSub (glS φ)
noncomputable def glBSList : List Fml := (glBS φ).toList
noncomputable def glSigVars : List Nat := (sig φ ∩ σ).toList

noncomputable def glAllTypes : List (Finset Fml) := by
  classical
  exact ((sublists (glSList φ)).map List.toFinset).filter (fun t => decide (IsGLType (glS φ) t))

lemma length_glAllTypes_le : (glAllTypes φ).length ≤ 2 ^ dagSize φ := by
  classical
  calc (glAllTypes φ).length
      ≤ ((sublists (glSList φ)).map List.toFinset).length := List.length_filter_le _ _
    _ = (sublists (glSList φ)).length := List.length_map _
    _ = 2 ^ (glSList φ).length := length_sublists _
    _ = 2 ^ dagSize φ := by rw [glSList, Finset.length_toList]; rfl

lemma mem_glAllTypes_iff {t : Finset Fml} :
    t ∈ glAllTypes φ ↔ IsGLType (glS φ) t := by
  classical
  simp only [glAllTypes, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ht⟩; exact ht
  · intro ht
    have hsub : t ⊆ (glSList φ).toFinset := by
      intro x hx
      rw [List.mem_toFinset, glSList, Finset.mem_toList]
      exact ht.1 hx
    rcases exists_sublist_toFinset (glSList φ) t hsub with ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, ht⟩

noncomputable def glAboveFml (prev : Finset Fml → Fml) (B : Finset Fml) : Fml := by
  classical
  exact bigDisj (((glAllTypes φ).filter (fun t' =>
    decide (B ⊂ boxOf (glS φ) t' ∧ ∀ a, .box a ∈ B → a ∈ t'))).map prev)

noncomputable def glWitForBox (prev : Finset Fml → Fml) (B : Finset Fml) (b : Fml) : Fml := by
  classical
  match b with
  | .box a =>
    exact dia (bigDisj (((glAllTypes φ).filter (fun t' =>
      decide (B ⊂ boxOf (glS φ) t' ∧ (∀ c, .box c ∈ B → c ∈ t') ∧ a ∉ t'))).map prev))
  | _ => exact top

noncomputable def glWitFml (prev : Finset Fml → Fml) (B : Finset Fml) : Fml := by
  classical
  exact bigConj (((glBSList φ).filter (fun b => decide (b ∉ B))).map (glWitForBox φ prev B))

noncomputable def glSameFml (prev : Finset Fml → Fml) (B : Finset Fml) : Fml := by
  classical
  let sameLits := ((glAllTypes φ).filter (fun t' =>
    decide (boxOf (glS φ) t' = B ∧ ∀ a, .box a ∈ B → a ∈ t'))).map (litFml (glSigVars φ σ))
  exact conj (bigDisj sameLits) (glWitFml φ prev B)

noncomputable def glBuildChi (prev : Finset Fml → Fml) (t : Finset Fml) : Fml :=
  let B := boxOf (glS φ) t
  conj (litFml (glSigVars φ σ) t)
    (conj (glWitFml φ prev B) (.box (disj (glAboveFml φ prev B) (glSameFml φ σ prev B))))

noncomputable def glChiTable : Nat → Finset Fml → Fml
  | 0, _ => .bot
  | k + 1, t =>
    if (glBS φ).card - (boxOf (glS φ) t).card < k then glChiTable k t
    else glBuildChi φ σ (glChiTable k) t

noncomputable def glChi (t : Finset Fml) : Fml :=
  glChiTable φ σ ((glBS φ).card + 1) t

noncomputable def glInterpolant : Fml := by
  classical
  exact bigDisj (((glAllTypes φ).filter (fun t => decide (φ ∈ t))).map (glChi φ σ))

lemma glChiTable_eq_of_lt {k j : Nat} {t : Finset Fml}
    (hk : (glBS φ).card - (boxOf (glS φ) t).card < k) (hkj : k ≤ j) :
    glChiTable φ σ j t = glChiTable φ σ k t := by
  induction hkj with
  | refl => rfl
  | @step m hkm ih =>
    simp only [glChiTable]
    have hlt : (glBS φ).card - (boxOf (glS φ) t).card < m := Nat.lt_of_lt_of_le hk hkm
    simp only [hlt, ite_true, ih]

lemma glAbove_congr {p₁ p₂ : Finset Fml → Fml} {B : Finset Fml}
    (h : ∀ t', B ⊂ boxOf (glS φ) t' → p₁ t' = p₂ t') :
    glAboveFml φ p₁ B = glAboveFml φ p₂ B := by
  unfold glAboveFml; congr 1
  apply List.map_congr_left
  intro t' ht'; simp only [List.mem_filter, decide_eq_true_eq] at ht'
  exact h t' ht'.2.1

lemma glWit_congr {p₁ p₂ : Finset Fml → Fml} {B : Finset Fml}
    (h : ∀ t', B ⊂ boxOf (glS φ) t' → p₁ t' = p₂ t') :
    glWitFml φ p₁ B = glWitFml φ p₂ B := by
  unfold glWitFml; congr 1
  apply List.map_congr_left
  intro b _
  cases b with
  | box a =>
    simp only [glWitForBox]; congr 2
    apply List.map_congr_left
    intro t' ht'; simp only [List.mem_filter, decide_eq_true_eq] at ht'
    exact h t' ht'.2.1
  | var _ => rfl
  | bot => rfl
  | imp _ _ => rfl

lemma glSame_congr {p₁ p₂ : Finset Fml → Fml} {B : Finset Fml}
    (h : ∀ t', B ⊂ boxOf (glS φ) t' → p₁ t' = p₂ t') :
    glSameFml φ σ p₁ B = glSameFml φ σ p₂ B := by
  unfold glSameFml; dsimp only
  rw [glWit_congr φ h]

lemma glChi_eq_build (t : Finset Fml) :
    glChi φ σ t = glBuildChi φ σ (glChi φ σ) t := by
  let d := (glBS φ).card - (boxOf (glS φ) t).card
  have hd_lt : d < (glBS φ).card + 1 := by omega
  have h1 : glChi φ σ t = glChiTable φ σ (d + 1) t :=
    glChiTable_eq_of_lt φ σ (Nat.lt_succ_self d) hd_lt
  rw [h1]
  have hnotlt : ¬ ((glBS φ).card - (boxOf (glS φ) t).card < d) := by omega
  simp only [glChiTable, hnotlt, ite_false]
  have hagree : ∀ t', boxOf (glS φ) t ⊂ boxOf (glS φ) t' →
      glChiTable φ σ d t' = glChi φ σ t' := by
    intro t' hss
    have hcard : (boxOf (glS φ) t).card < (boxOf (glS φ) t').card := Finset.card_lt_card hss
    have hle : (boxOf (glS φ) t').card ≤ (glBS φ).card :=
      Finset.card_le_card (boxOf_subset_boxSub (glS φ) t')
    have hd' : (glBS φ).card - (boxOf (glS φ) t').card < d := by omega
    exact (glChiTable_eq_of_lt φ σ hd' (by omega)).symm
  unfold glBuildChi
  dsimp only
  rw [glWit_congr φ hagree, glAbove_congr φ hagree, glSame_congr φ σ hagree]

lemma sig_glChiTable_subset (k : Nat) (t : Finset Fml) :
    sig (glChiTable φ σ k t) ⊆ σ := by
  have hvars : ∀ p ∈ glSigVars φ σ, p ∈ σ := by
    intro p hp; rw [glSigVars, Finset.mem_toList, Finset.mem_inter] at hp; exact hp.2
  induction k generalizing t with
  | zero => simp [glChiTable, sig]
  | succ k ih =>
    simp only [glChiTable]
    split_ifs
    · exact ih t
    · unfold glBuildChi
      simp only [sig_conj, sig, sig_disj]
      refine Finset.union_subset (sig_litFml_subset hvars t)
        (Finset.union_subset ?_ (Finset.union_subset ?_ ?_))
      · apply sig_bigConj_subset
        intro f hf; rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
        cases b with
        | box a =>
          simp only [glWitForBox, sig_dia]
          apply sig_bigDisj_subset
          intro g hg; rcases List.mem_map.mp hg with ⟨t', _, rfl⟩; exact ih t'
        | var _ => simp [glWitForBox, sig_top]
        | bot => simp [glWitForBox, sig_top]
        | imp _ _ => simp [glWitForBox, sig_top]
      · apply sig_bigDisj_subset
        intro g hg; rcases List.mem_map.mp hg with ⟨t', _, rfl⟩; exact ih t'
      · unfold glSameFml; simp only [sig_conj]
        refine Finset.union_subset ?_ ?_
        · apply sig_bigDisj_subset
          intro g hg; rcases List.mem_map.mp hg with ⟨t', _, rfl⟩; exact sig_litFml_subset hvars t'
        · apply sig_bigConj_subset
          intro f hf; rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
          cases b with
          | box a =>
            simp only [glWitForBox, sig_dia]
            apply sig_bigDisj_subset
            intro g hg; rcases List.mem_map.mp hg with ⟨t', _, rfl⟩; exact ih t'
          | var _ => simp [glWitForBox, sig_top]
          | bot => simp [glWitForBox, sig_top]
          | imp _ _ => simp [glWitForBox, sig_top]

lemma sig_glInterpolant_subset : sig (glInterpolant φ σ) ⊆ σ := by
  apply sig_bigDisj_subset
  intro f hf; rcases List.mem_map.mp hf with ⟨t, _, rfl⟩
  exact sig_glChiTable_subset φ σ _ t

lemma gl_sound_worldType {N : Nat} {R : Fin N → Fin N → Prop} (hGL : GLFrame N R)
    (V : Nat → Fin N → Prop) :
    ∀ k (w : Fin N), (glBS φ).card - (boxOf (glS φ) (worldType R V (glS φ) w)).card ≤ k →
      holds R V (glChi φ σ (worldType R V (glS φ) w)) w := by
  have hasym : ∀ a b, R a b → R b a → a = b := fun a b hab hba =>
    False.elim (hGL.2 a (hGL.1 a b a hab hba))
  have hvarS : ∀ p ∈ glSigVars φ σ, .var p ∈ glS φ := by
    intro p hp
    rw [glSigVars, Finset.mem_toList, Finset.mem_inter] at hp
    exact mem_subformulas_of_mem_sig hp.1
  intro k
  induction k with
  | zero =>
    intro w hle
    set t := worldType R V (glS φ) w
    set B := boxOf (glS φ) t
    have hBeq : B = glBS φ := Finset.eq_of_subset_of_card_le (boxOf_subset_boxSub _ _) (by
      have := Finset.card_le_card (boxOf_subset_boxSub (glS φ) t); omega)
    rw [glChi_eq_build]; unfold glBuildChi; simp only [holds_conj]
    refine ⟨?_, ?_, ?_⟩
    · rw [holds_litFml]; intro p hp; simp [t, mem_worldType, hvarS p hp, holds]
    · rw [glWitFml, holds_bigConj]
      intro f hf; rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      have hbBS : b ∈ glBS φ := by rw [glBSList, Finset.mem_toList] at hb; exact hb.1
      exact False.elim (hb.2 (by change b ∈ B; rw [hBeq]; exact hbBS))
    · simp only [holds]
      intro v hRv; rw [holds_disj]; right; unfold glSameFml; rw [holds_conj]
      let tv := worldType R V (glS φ) v
      have hBsub : B ⊆ boxOf (glS φ) tv := by
        intro b hb
        have hbBS : b ∈ glBS φ := boxOf_subset_boxSub _ _ hb
        rcases mem_boxSub_iff.mp hbBS with ⟨hbS, a, rfl⟩
        have hba : .box a ∈ t := (Finset.mem_inter.mp hb).2
        rw [mem_boxOf_iff]
        exact ⟨hbS, mem_worldType.mpr ⟨hbS, fun u hvu => (mem_worldType.mp hba).2 u (hGL.1 w v u hRv hvu)⟩⟩
      have hBveq : boxOf (glS φ) tv = B :=
        Finset.Subset.antisymm (by rw [hBeq]; exact boxOf_subset_boxSub _ _) hBsub
      refine ⟨?_, ?_⟩
      · rw [holds_bigDisj]
        refine ⟨litFml (glSigVars φ σ) tv, ?_, ?_⟩
        · apply List.mem_map.mpr
          refine ⟨tv, ?_, rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff]
          refine ⟨worldType_isGLType R V φ v, hBveq, ?_⟩
          intro a haB
          have hat : .box a ∈ t := (Finset.mem_inter.mp haB).2
          have hbaS : .box a ∈ glS φ := boxSub_subset _ (boxOf_subset_boxSub _ _ haB)
          have haS : a ∈ glS φ := subformulas_subset_of_mem hbaS (by simp [subformulas, self_mem_subformulas])
          exact mem_worldType.mpr ⟨haS, (mem_worldType.mp hat).2 v hRv⟩
        · rw [holds_litFml]; intro p hp; simp [tv, mem_worldType, hvarS p hp, holds]
      · rw [glWitFml, holds_bigConj]
        intro f hf; rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq] at hb
        have hbBS : b ∈ glBS φ := by rw [glBSList, Finset.mem_toList] at hb; exact hb.1
        exact False.elim (hb.2 (by change b ∈ B; rw [hBeq]; exact hbBS))
  | succ k ih =>
    intro w hle
    set t := worldType R V (glS φ) w
    set B := boxOf (glS φ) t
    have hwit_for : ∀ u : Fin N, boxOf (glS φ) (worldType R V (glS φ) u) = B →
        holds R V (glWitFml φ (glChi φ σ) B) u := by
      intro u hBu
      rw [glWitFml, holds_bigConj]
      intro f hf; rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      have hbBS : b ∈ glBS φ := by rw [glBSList, Finset.mem_toList] at hb; exact hb.1
      rcases mem_boxSub_iff.mp hbBS with ⟨hbS, a, rfl⟩
      simp only [glWitForBox, holds_dia]
      have hnotBox : ¬ holds R V (.box a) u := by
        intro hba; apply hb.2; rw [← hBu, mem_boxOf_iff]
        exact ⟨hbS, mem_worldType.mpr ⟨hbS, hba⟩⟩
      simp only [holds, not_forall] at hnotBox
      rcases hnotBox with ⟨v0, hv0, hna0⟩
      rcases exists_maximal_fin hGL.1 hasym (fun v => R u v ∧ ¬ holds R V a v) ⟨v0, hv0, hna0⟩ with
        ⟨v, ⟨hRuv, hna⟩, hmax⟩
      refine ⟨v, hRuv, ?_⟩
      rw [holds_bigDisj]
      let tv := worldType R V (glS φ) v
      have hBsub : B ⊆ boxOf (glS φ) tv := by
        intro b' hb'
        rw [← hBu] at hb'
        rcases mem_boxSub_iff.mp (boxOf_subset_boxSub _ _ hb') with ⟨hb'S, c, rfl⟩
        have hc : .box c ∈ worldType R V (glS φ) u := (Finset.mem_inter.mp hb').2
        rw [mem_boxOf_iff]
        exact ⟨hb'S, mem_worldType.mpr ⟨hb'S, fun z hvz => (mem_worldType.mp hc).2 z (hGL.1 u v z hRuv hvz)⟩⟩
      have hba_tv : .box a ∈ boxOf (glS φ) tv := by
        rw [mem_boxOf_iff]
        refine ⟨hbS, mem_worldType.mpr ⟨hbS, fun z hvz => ?_⟩⟩
        by_contra hnz
        exact hmax z hvz (fun hEq => hGL.2 v (hEq ▸ hvz)) ⟨hGL.1 u v z hRuv hvz, hnz⟩
      have hss : B ⊂ boxOf (glS φ) tv :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun heq => hb.2 (by rw [heq]; exact hba_tv)⟩
      have hcard_lt : B.card < (boxOf (glS φ) tv).card := Finset.card_lt_card hss
      have hle_tv : (glBS φ).card - (boxOf (glS φ) tv).card ≤ k := by
        have h1 : B.card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
        omega
      refine ⟨glChi φ σ tv, ?_, ih v hle_tv⟩
      apply List.mem_map.mpr
      refine ⟨tv, ?_, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff]
      refine ⟨worldType_isGLType R V φ v, hss, ?_, ?_⟩
      · intro c hcB
        rw [← hBu] at hcB
        have hcS : .box c ∈ glS φ := boxSub_subset _ (boxOf_subset_boxSub _ _ hcB)
        have hcS' : c ∈ glS φ := subformulas_subset_of_mem hcS (by simp [subformulas, self_mem_subformulas])
        have hcu : holds R V (.box c) u := (mem_worldType.mp (Finset.mem_inter.mp hcB).2).2
        exact mem_worldType.mpr ⟨hcS', hcu v hRuv⟩
      · intro ha_in; exact hna (mem_worldType.mp ha_in).2
    rw [glChi_eq_build]; unfold glBuildChi; simp only [holds_conj]
    refine ⟨?_, hwit_for w rfl, ?_⟩
    · rw [holds_litFml]; intro p hp; simp [t, mem_worldType, hvarS p hp, holds]
    · simp only [holds]
      intro v hRv; rw [holds_disj]
      let tv := worldType R V (glS φ) v
      have hBsub : B ⊆ boxOf (glS φ) tv := by
        intro b' hb'
        rcases mem_boxSub_iff.mp (boxOf_subset_boxSub _ _ hb') with ⟨hb'S, c, rfl⟩
        have hc : .box c ∈ t := (Finset.mem_inter.mp hb').2
        rw [mem_boxOf_iff]
        exact ⟨hb'S, mem_worldType.mpr ⟨hb'S, fun z hvz => (mem_worldType.mp hc).2 z (hGL.1 w v z hRv hvz)⟩⟩
      have hsucc : ∀ c, .box c ∈ B → c ∈ tv := by
        intro c hcB
        have hcS : .box c ∈ glS φ := boxSub_subset _ (boxOf_subset_boxSub _ _ hcB)
        have hcS' : c ∈ glS φ := subformulas_subset_of_mem hcS (by simp [subformulas, self_mem_subformulas])
        have hcw : holds R V (.box c) w := (mem_worldType.mp (Finset.mem_inter.mp hcB).2).2
        exact mem_worldType.mpr ⟨hcS', hcw v hRv⟩
      by_cases hBeq : boxOf (glS φ) tv = B
      · right; unfold glSameFml; rw [holds_conj]
        refine ⟨?_, hwit_for v hBeq⟩
        rw [holds_bigDisj]
        refine ⟨litFml (glSigVars φ σ) tv, ?_, ?_⟩
        · apply List.mem_map.mpr
          refine ⟨tv, ?_, rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff]
          exact ⟨worldType_isGLType R V φ v, hBeq, hsucc⟩
        · rw [holds_litFml]; intro p hp; simp [tv, mem_worldType, hvarS p hp, holds]
      · left
        have hss : B ⊂ boxOf (glS φ) tv :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun heq => hBeq heq.symm⟩
        have hcard_lt : B.card < (boxOf (glS φ) tv).card := Finset.card_lt_card hss
        have hle_tv : (glBS φ).card - (boxOf (glS φ) tv).card ≤ k := by
          have h1 : B.card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
          omega
        rw [glAboveFml, holds_bigDisj]
        refine ⟨glChi φ σ tv, ?_, ih v hle_tv⟩
        apply List.mem_map.mpr
        refine ⟨tv, ?_, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff]
        exact ⟨worldType_isGLType R V φ v, hss, hsucc⟩

lemma gl_sound : ValidOn GLFrame (.imp φ (glInterpolant φ σ)) := by
  intro N R hGL V w hφ
  rw [glInterpolant, holds_bigDisj]
  let t := worldType R V (glS φ) w
  refine ⟨glChi φ σ t, ?_, gl_sound_worldType φ σ hGL V (glBS φ).card w (Nat.sub_le _ _)⟩
  apply List.mem_map.mpr
  refine ⟨t, ?_, rfl⟩
  simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff]
  exact ⟨worldType_isGLType R V φ w, mem_worldType.mpr ⟨self_mem_subformulas φ, hφ⟩⟩

lemma gl_complete_aux {N : Nat} {R : Fin N → Fin N → Prop} (hGL : GLFrame N R)
    (V : Nat → Fin N → Prop) :
    ∀ k (w : Fin N), strictSuccCard R w ≤ k →
    ∀ (t : Finset Fml), IsGLType (glS φ) t → holds R V (glChi φ σ t) w →
      ∃ rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GLFrame w,
        ∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ t := by
  have hasym : ∀ a b, R a b → R b a → a = b := fun a b hab hba =>
    False.elim (hGL.2 a (hGL.1 a b a hab hba))
  intro k
  induction k with
  | zero =>
    intro w hle t ht hchi
    have hno_succ : ∀ v, ¬ R w v := by
      intro v hRv
      have hlt := strictSuccCard_lt hGL.1 hasym hRv (fun hEq => hGL.2 w (hEq ▸ hRv))
      omega
    rw [glChi_eq_build] at hchi; unfold glBuildChi at hchi; simp only [holds_conj] at hchi
    rcases hchi with ⟨hlit, hwit, _⟩
    have hallBox : ∀ a, .box a ∈ glS φ → .box a ∈ t := by
      intro a hbaS
      by_contra hnot
      have hnotB : .box a ∉ boxOf (glS φ) t := fun h => hnot (Finset.mem_inter.mp h).2
      rw [glWitFml, holds_bigConj] at hwit
      have hbaBS : .box a ∈ glBSList φ := by
        rw [glBSList, Finset.mem_toList, glBS, mem_boxSub_iff]; exact ⟨hbaS, a, rfl⟩
      have h1 := hwit (glWitForBox φ (glChi φ σ) (boxOf (glS φ) t) (.box a))
        (List.mem_map.mpr ⟨.box a, by simp [hbaBS, hnotB], rfl⟩)
      simp only [glWitForBox, holds_dia] at h1
      rcases h1 with ⟨v, hRv, _⟩; exact hno_succ v hRv
    let vRoot : Nat → Prop := fun p => if p ∈ sig φ \ σ then .var p ∈ t else V p w
    let M0 := addRootModel false vRoot emptyModel
    let pm : PMorphModel N R V (fun p => p ∉ sig φ \ σ) GLFrame := {
      mod := M0
      hframe := glFrame_addRoot glFrame_empty
      f := fun _ => w
      hval := fun p ⟨x, hx⟩ hp => by
        simp only [M0, addRootModel_N, emptyModel_N] at hx
        cases x with
        | zero => simp [M0, addRootModel, vRoot, hp]
        | succ x => omega
      hforth := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => by
        simp only [M0, addRootModel_N, emptyModel_N] at hx hy
        cases x with
        | zero =>
          cases y with
          | zero => simp [M0, addRootModel] at hxy
          | succ y => omega
        | succ x => omega
      hback := fun _ v hRv => False.elim (hno_succ v hRv)
    }
    refine ⟨⟨pm, by simp [pm, M0], rfl, fun ⟨x, hx⟩ => by
      simp only [pm, M0, addRootModel_N, emptyModel_N] at hx
      cases x with | zero => exact Or.inl rfl | succ x => omega⟩, ?_⟩
    apply truth_lemma_of_type ht
    · intro p hpS
      have hpsig : p ∈ sig φ := mem_sig_of_var_mem_subformulas hpS
      simp only [pm, M0, addRootModel, vRoot]
      by_cases hpσ : p ∈ σ
      · have hnot : p ∉ sig φ \ σ := by simp [hpσ]
        simp only [hnot, ite_false]
        rw [holds_litFml] at hlit
        exact hlit p (by rw [glSigVars, Finset.mem_toList, Finset.mem_inter]; exact ⟨hpsig, hpσ⟩)
      · have hin : p ∈ sig φ \ σ := Finset.mem_sdiff.mpr ⟨hpsig, hpσ⟩
        simp [hin]
    · intro a hbaS
      have hba : .box a ∈ t := hallBox a hbaS
      simp only [hba, iff_true, holds]
      intro ⟨y, hy'⟩ hy
      simp only [pm, M0, addRootModel_N, emptyModel_N] at hy'
      cases y with
      | zero => simp [pm, M0, addRootModel] at hy
      | succ y => omega
  | succ k ih =>
    intro w hle t ht hchi
    set B := boxOf (glS φ) t
    rw [glChi_eq_build] at hchi; unfold glBuildChi at hchi; simp only [holds_conj] at hchi
    rcases hchi with ⟨hlit, hwit, hbox⟩
    have hsucc_child : ∀ v : Fin N, R w v →
        ∃ (tv : Finset Fml) (rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GLFrame v),
          B ⊆ boxOf (glS φ) tv ∧ (∀ a, .box a ∈ B → a ∈ tv) ∧
          (∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ tv) := by
      intro v hRv
      have hlt : strictSuccCard R v ≤ k := by
        have := strictSuccCard_lt hGL.1 hasym hRv (fun hEq => hGL.2 w (hEq ▸ hRv)); omega
      have hv_disj := hbox v hRv
      rw [holds_disj] at hv_disj
      rcases hv_disj with habove | hsame
      · rw [glAboveFml, holds_bigDisj] at habove
        rcases habove with ⟨f, hf, hfv⟩
        rcases List.mem_map.mp hf with ⟨tv, htv, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff] at htv
        rcases ih v hlt tv htv.1 hfv with ⟨rp, hrp⟩
        exact ⟨tv, rp, htv.2.1.subset, htv.2.2, hrp⟩
      · unfold glSameFml at hsame; rw [holds_conj] at hsame
        rcases hsame with ⟨hsameL, hsameW⟩
        rw [holds_bigDisj] at hsameL
        rcases hsameL with ⟨f, hf, hfv⟩
        rcases List.mem_map.mp hf with ⟨tv, htv, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff] at htv
        have hv_chi : holds R V (glChi φ σ tv) v := by
          rw [glChi_eq_build]; unfold glBuildChi; rw [htv.2.1]; simp only [holds_conj]
          exact ⟨hfv, hsameW, fun u hvu => hbox u (hGL.1 w v u hRv hvu)⟩
        rcases ih v hlt tv htv.1 hv_chi with ⟨rp, hrp⟩
        exact ⟨tv, rp, by rw [htv.2.1], htv.2.2, hrp⟩
    have hwit_child : ∀ b ∈ glBS φ, b ∉ B →
        ∃ (v : Fin N) (tv : Finset Fml) (rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GLFrame v),
          R w v ∧ B ⊆ boxOf (glS φ) tv ∧ (∀ c, .box c ∈ B → c ∈ tv) ∧
          (∀ a, b = .box a → a ∉ tv) ∧
          (∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ tv) := by
      intro b hbBS hbnotB
      rcases mem_boxSub_iff.mp hbBS with ⟨hbS, a, rfl⟩
      rw [glWitFml, holds_bigConj] at hwit
      have hbaL : .box a ∈ glBSList φ := by rw [glBSList, Finset.mem_toList]; exact hbBS
      have h1 := hwit (glWitForBox φ (glChi φ σ) B (.box a))
        (List.mem_map.mpr ⟨.box a, List.mem_filter.mpr ⟨hbaL, decide_eq_true hbnotB⟩, rfl⟩)
      simp only [glWitForBox, holds_dia] at h1
      rcases h1 with ⟨v, hRv, hv⟩
      rw [holds_bigDisj] at hv
      rcases hv with ⟨f, hf, hfv⟩
      rcases List.mem_map.mp hf with ⟨tv, htv, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff] at htv
      have hlt : strictSuccCard R v ≤ k := by
        have := strictSuccCard_lt hGL.1 hasym hRv (fun hEq => hGL.2 w (hEq ▸ hRv)); omega
      rcases ih v hlt tv htv.1 hfv with ⟨rp, hrp⟩
      refine ⟨v, tv, rp, hRv, htv.2.1.subset, htv.2.2.1, ?_, hrp⟩
      intro a' ha'; cases ha'; exact htv.2.2.2
    classical
    let succList : List (Fin N) := (Finset.univ.filter (fun v : Fin N => R w v)).toList
    let succChild : (v : Fin N) → R w v →
        Sigma (fun tv : Finset Fml => RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GLFrame v) :=
      fun v hv => ⟨Classical.choose (hsucc_child v hv),
        Classical.choose (Classical.choose_spec (hsucc_child v hv))⟩
    let witBSList : List Fml := (glBS φ \ B).toList
    let witChild : (b : Fml) → b ∈ glBS φ → b ∉ B →
        Sigma (fun v : Fin N => Sigma (fun tv : Finset Fml =>
          RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GLFrame v)) :=
      fun b hb1 hb2 =>
        let v := Classical.choose (hwit_child b hb1 hb2)
        let h1 := Classical.choose_spec (hwit_child b hb1 hb2)
        let tv := Classical.choose h1
        let rp := Classical.choose (Classical.choose_spec h1)
        ⟨v, tv, rp⟩
    let ms1 : List (PMorphModel N R V (fun p => p ∉ sig φ \ σ) GLFrame) :=
      succList.pmap (fun v hv => (succChild v hv).2.pm) (fun v hv => by
        rw [Finset.mem_toList, Finset.mem_filter] at hv; exact hv.2)
    let ms2 : List (PMorphModel N R V (fun p => p ∉ sig φ \ σ) GLFrame) :=
      witBSList.pmap (fun b (hb : b ∈ glBS φ ∧ b ∉ B) => (witChild b hb.1 hb.2).2.2.pm) (fun b hb => by
        rw [Finset.mem_toList, Finset.mem_sdiff] at hb; exact hb)
    let ms := ms1 ++ ms2
    rcases union_list_pm glFrame_empty (fun _ _ => glFrame_disjUnion) ms with ⟨U, hU_ex, hU_emb⟩
    have hU_props : ∀ x : Fin U.mod.N,
        R w (U.f x) ∧ ∀ c, .box c ∈ B → holds U.mod.R U.mod.V c x := by
      intro x
      rcases hU_ex x with ⟨P, hPms, y, hfy, hψ⟩
      rw [List.mem_append] at hPms
      rcases hPms with hP1 | hP2
      · rcases List.mem_pmap.mp hP1 with ⟨v, hvL, rfl⟩
        have hRv : R w v := by rw [Finset.mem_toList, Finset.mem_filter] at hvL; exact hvL.2
        have spec := Classical.choose_spec (Classical.choose_spec (hsucc_child v hRv))
        let rp := (succChild v hRv).2
        let tv := (succChild v hRv).1
        have hy_reach := rp.hreach y
        constructor
        · rw [hfy]
          rcases hy_reach with hy0 | hyR
          · have : y = ⟨0, rp.hpos⟩ := Fin.ext hy0; rw [this, rp.hroot]; exact hRv
          · have h1 := rp.pm.hforth ⟨0, rp.hpos⟩ y hyR; rw [rp.hroot] at h1
            exact hGL.1 w v _ hRv h1
        · intro c hcB
          rw [hψ c]
          have hcS : .box c ∈ glS φ := boxSub_subset _ (boxOf_subset_boxSub _ _ hcB)
          have hcS' : c ∈ glS φ := subformulas_subset_of_mem hcS (by simp [subformulas, self_mem_subformulas])
          rcases hy_reach with hy0 | hyR
          · have : y = ⟨0, rp.hpos⟩ := Fin.ext hy0; rw [this]
            exact (spec.2.2 c hcS').mpr (spec.2.1 c hcB)
          · have hbc_tv : .box c ∈ tv := (Finset.mem_inter.mp (spec.1 hcB)).2
            exact ((spec.2.2 (.box c) hcS).mpr hbc_tv) y hyR
      · rcases List.mem_pmap.mp hP2 with ⟨b, hbL, rfl⟩
        have hbS : b ∈ glBS φ ∧ b ∉ B := by rw [Finset.mem_toList, Finset.mem_sdiff] at hbL; exact hbL
        have h1 := Classical.choose_spec (hwit_child b hbS.1 hbS.2)
        have h2 := Classical.choose_spec (Classical.choose_spec h1)
        let v := (witChild b hbS.1 hbS.2).1
        let tv := (witChild b hbS.1 hbS.2).2.1
        let rp := (witChild b hbS.1 hbS.2).2.2
        have hRv : R w v := h2.1
        have hy_reach := rp.hreach y
        constructor
        · rw [hfy]
          rcases hy_reach with hy0 | hyR
          · have : y = ⟨0, rp.hpos⟩ := Fin.ext hy0; rw [this, rp.hroot]; exact hRv
          · have h3 := rp.pm.hforth ⟨0, rp.hpos⟩ y hyR; rw [rp.hroot] at h3
            exact hGL.1 w v _ hRv h3
        · intro c hcB
          rw [hψ c]
          have hcS : .box c ∈ glS φ := boxSub_subset _ (boxOf_subset_boxSub _ _ hcB)
          have hcS' : c ∈ glS φ := subformulas_subset_of_mem hcS (by simp [subformulas, self_mem_subformulas])
          rcases hy_reach with hy0 | hyR
          · have : y = ⟨0, rp.hpos⟩ := Fin.ext hy0; rw [this]
            exact (h2.2.2.2.2 c hcS').mpr (h2.2.2.1 c hcB)
          · have hbc_tv : .box c ∈ tv := (Finset.mem_inter.mp (h2.2.1 hcB)).2
            exact ((h2.2.2.2.2 (.box c) hcS).mpr hbc_tv) y hyR
    let vRoot : Nat → Prop := fun p => if p ∈ sig φ \ σ then .var p ∈ t else V p w
    let M' := addRootModel false vRoot U.mod
    let pm' : PMorphModel N R V (fun p => p ∉ sig φ \ σ) GLFrame := {
      mod := M'
      hframe := glFrame_addRoot U.hframe
      f := fun ⟨i, hi⟩ => match i with
        | 0 => w
        | a + 1 => U.f ⟨a, by simp only [M', addRootModel_N] at hi; omega⟩
      hval := fun p ⟨i, hi⟩ hp => by
        simp only [M', addRootModel_N] at hi
        cases i with
        | zero => simp [M', addRootModel, vRoot, hp]
        | succ a => simp only [M', addRootModel]; exact U.hval p ⟨a, by omega⟩ hp
      hforth := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        simp only [M', addRootModel_N] at hi hj
        cases i with
        | zero =>
          cases j with
          | zero => simp [M', addRootModel] at hij
          | succ b => exact (hU_props ⟨b, by omega⟩).1
        | succ a =>
          cases j with
          | zero => simp [M', addRootModel] at hij
          | succ b =>
            simp only [M', addRootModel] at hij
            exact U.hforth ⟨a, by omega⟩ ⟨b, by omega⟩ hij
      hback := fun ⟨i, hi⟩ v hiv => by
        simp only [M', addRootModel_N] at hi
        cases i with
        | zero =>
          have hvL : v ∈ succList := by simp [succList, hiv]
          let rp := (succChild v hiv).2
          have hPmem : rp.pm ∈ ms := List.mem_append_left _ (List.mem_pmap.mpr ⟨v, hvL, rfl⟩)
          rcases hU_emb rp.pm hPmem ⟨0, rp.hpos⟩ with ⟨x, hfx, _⟩
          refine ⟨⟨x.val + 1, by simp only [M', addRootModel_N]; omega⟩, by simp [M', addRootModel], ?_⟩
          simp only []
          rw [hfx, rp.hroot]
        | succ a =>
          rcases U.hback ⟨a, by omega⟩ v hiv with ⟨y, hyR, hyf⟩
          refine ⟨⟨y.val + 1, by simp only [M', addRootModel_N]; omega⟩, ?_, ?_⟩
          · simpa [M', addRootModel] using hyR
          · exact hyf
    }
    refine ⟨⟨pm', by simp [pm', M'], rfl, fun ⟨x, hx⟩ => by
      cases x with
      | zero => exact Or.inl rfl
      | succ a => exact Or.inr (by simp [pm', M', addRootModel])⟩, ?_⟩
    apply truth_lemma_of_type ht
    · intro p hpS
      have hpsig : p ∈ sig φ := mem_sig_of_var_mem_subformulas hpS
      simp only [pm', M', addRootModel, vRoot]
      by_cases hpσ : p ∈ σ
      · have hnot : p ∉ sig φ \ σ := by simp [hpσ]
        simp only [hnot, ite_false]
        rw [holds_litFml] at hlit
        exact hlit p (by rw [glSigVars, Finset.mem_toList, Finset.mem_inter]; exact ⟨hpsig, hpσ⟩)
      · have hin : p ∈ sig φ \ σ := Finset.mem_sdiff.mpr ⟨hpsig, hpσ⟩
        simp [hin]
    · intro a hbaS
      constructor
      · intro hbox_hold
        by_contra hnot
        have hbBS : .box a ∈ glBS φ := mem_boxSub_iff.mpr ⟨hbaS, a, rfl⟩
        have hbnotB : .box a ∉ B := fun h => hnot (Finset.mem_inter.mp h).2
        have hbL : .box a ∈ witBSList := by simp [witBSList, hbBS, hbnotB]
        have h1 := Classical.choose_spec (hwit_child (.box a) hbBS hbnotB)
        have h2 := Classical.choose_spec (Classical.choose_spec h1)
        let rp := (witChild (.box a) hbBS hbnotB).2.2
        have hPmem : rp.pm ∈ ms := List.mem_append_right _ (List.mem_pmap.mpr ⟨.box a, hbL, rfl⟩)
        rcases hU_emb rp.pm hPmem ⟨0, rp.hpos⟩ with ⟨x, _, hψ⟩
        have haS : a ∈ glS φ := subformulas_subset_of_mem hbaS (by simp [subformulas, self_mem_subformulas])
        have h_hold_a : holds M'.R M'.V a ⟨x.val + 1, by simp only [M', addRootModel_N]; omega⟩ :=
          hbox_hold ⟨x.val + 1, by simp only [pm', M', addRootModel_N]; omega⟩
            (by simp [pm', M', addRootModel])
        have hU_a : holds U.mod.R U.mod.V a x := (holds_addRoot_succ false vRoot U.mod a x).mp h_hold_a
        have hrp_a : holds rp.pm.mod.R rp.pm.mod.V a ⟨0, rp.hpos⟩ := (hψ a).mp hU_a
        exact h2.2.2.2.1 a rfl ((h2.2.2.2.2 a haS).mp hrp_a)
      · intro hba_t ⟨y, hy'⟩ hy
        simp only [pm', M', addRootModel_N] at hy'
        cases y with
        | zero => simp [pm', M', addRootModel] at hy
        | succ b =>
          have hbB : .box a ∈ B := mem_boxOf_iff.mpr ⟨hbaS, hba_t⟩
          exact (holds_addRoot_succ false vRoot U.mod a ⟨b, by omega⟩).mpr
            ((hU_props ⟨b, by omega⟩).2 a hbB)

lemma gl_complete :
    ∀ ψ : Fml, sig ψ ∩ sig φ ⊆ σ → ValidOn GLFrame (.imp φ ψ) →
      ValidOn GLFrame (.imp (glInterpolant φ σ) ψ) := by
  intro ψ hsig hvalid N R hGL V w hchi
  rw [glInterpolant, holds_bigDisj] at hchi
  rcases hchi with ⟨f, hf, hfw⟩
  rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
  simp only [List.mem_filter, decide_eq_true_eq, mem_glAllTypes_iff] at ht
  rcases gl_complete_aux φ σ hGL V (strictSuccCard R w) w (Nat.le_refl _) t ht.1 hfw with ⟨rp, hrp⟩
  have hφ' : holds rp.pm.mod.R rp.pm.mod.V φ ⟨0, rp.hpos⟩ :=
    (hrp φ (self_mem_subformulas φ)).mpr ht.2
  have hψ' : holds rp.pm.mod.R rp.pm.mod.V ψ ⟨0, rp.hpos⟩ :=
    hvalid rp.pm.mod.N rp.pm.mod.R rp.pm.hframe rp.pm.mod.V ⟨0, rp.hpos⟩ hφ'
  have hkeep : ∀ p ∈ sig ψ, p ∉ sig φ \ σ := by
    intro p hp hdiff; rw [Finset.mem_sdiff] at hdiff
    exact hdiff.2 (hsig (Finset.mem_inter.mpr ⟨hp, hdiff.1⟩))
  have hpm := pmorphism_holds rp.pm.hval rp.pm.hforth rp.pm.hback ψ hkeep ⟨0, rp.hpos⟩
  rw [rp.hroot] at hpm
  exact hpm.mp hψ'

lemma gl_dagSize_le : dagSize (glInterpolant φ σ) ≤ 2 ^ (10 * (dagSize φ + 1) ^ 1) := by
  classical
  let m := dagSize φ
  have hsig_len : (glSigVars φ σ).length ≤ m := by
    rw [glSigVars, Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (sig_card_le_dagSize φ)
  have hBS_len : (glBSList φ).length ≤ m := by
    rw [glBSList, Finset.length_toList]; exact Finset.card_le_card (boxSub_subset _)
  have hT_len : (glAllTypes φ).length ≤ 2 ^ m := length_glAllTypes_le φ
  let Uvar : Finset Fml := insert .bot ((glSigVars φ σ).map Fml.var).toFinset
  have hUvar_card : Uvar.card ≤ m + 1 := by
    calc Uvar.card ≤ ((glSigVars φ σ).map Fml.var).toFinset.card + 1 := Finset.card_insert_le _ _
      _ ≤ ((glSigVars φ σ).map Fml.var).length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
      _ = (glSigVars φ σ).length + 1 := by simp
      _ ≤ m + 1 := Nat.add_le_add_right hsig_len 1
  let U0 : Finset Fml := poolFold (fun t => subformulas (litFml (glSigVars φ σ) t)) (glAllTypes φ) Uvar
  have hU0_card : U0.card ≤ (m + 1) + 2 ^ m * (6 * m + 3) := by
    have h1 := card_poolFold_le (fun t => subformulas (litFml (glSigVars φ σ) t))
      (glAllTypes φ) Uvar (6 * m + 3) (fun t _ => by
        have h := card_sub_litFml_sdiff (glSigVars φ σ) t Uvar
          (fun p hp => Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
          (Finset.mem_insert_self _ _)
        omega)
    calc U0.card ≤ Uvar.card + (glAllTypes φ).length * (6 * m + 3) := h1
      _ ≤ (m + 1) + 2 ^ m * (6 * m + 3) := Nat.add_le_add hUvar_card (Nat.mul_le_mul_right _ hT_len)
  have hlit_sub : ∀ t ∈ glAllTypes φ, subformulas (litFml (glSigVars φ σ) t) ⊆ U0 :=
    fun t ht => mem_poolFold_subset (fun t => subformulas (litFml (glSigVars φ σ) t)) (glAllTypes φ) Uvar ht
  let allBs : List (Finset Fml) := (sublists (glBSList φ)).map List.toFinset
  have hallBs_len : allBs.length ≤ 2 ^ m := by
    calc allBs.length = (sublists (glBSList φ)).length := List.length_map _
      _ = 2 ^ (glBSList φ).length := length_sublists _
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hBS_len
  let levelBs (k : Nat) : List (Finset Fml) :=
    allBs.filter (fun B => decide ((glBS φ).card - B.card = k))
  let levelTypes (k : Nat) : List (Finset Fml) :=
    (glAllTypes φ).filter (fun t => decide ((glBS φ).card - (boxOf (glS φ) t).card = k))
  let buildB (prev : Finset Fml → Fml) (B : Finset Fml) : Finset Fml :=
    subformulas (glAboveFml φ prev B) ∪ subformulas (glWitFml φ prev B) ∪
    subformulas (glSameFml φ σ prev B) ∪
    subformulas (.box (disj (glAboveFml φ prev B) (glSameFml φ σ prev B)))
  let buildPool : Nat → Finset Fml :=
    Nat.rec U0 (fun k prevP =>
      let midP := poolFold (buildB (glChiTable φ σ k)) (levelBs k) prevP
      poolFold (fun t => subformulas (glChiTable φ σ (k + 1) t)) (levelTypes k) midP)
  have hbuildPool_mono : ∀ k, buildPool k ⊆ buildPool (k + 1) := fun k =>
    (subset_poolFold_init _ _ _).trans (subset_poolFold_init _ _ _)
  have hU0_sub_pool : ∀ k, U0 ⊆ buildPool k := by
    intro k; induction k with | zero => exact Finset.Subset.rfl | succ k ih => exact ih.trans (hbuildPool_mono k)
  have hchi_in_pool : ∀ k, ∀ t ∈ glAllTypes φ,
      (glBS φ).card - (boxOf (glS φ) t).card < k →
      subformulas (glChiTable φ σ k t) ⊆ buildPool k := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro t ht hlt
      by_cases hlt' : (glBS φ).card - (boxOf (glS φ) t).card < k
      · simp only [glChiTable, hlt', ite_true]
        exact (ih t ht hlt').trans (hbuildPool_mono k)
      · have heq : (glBS φ).card - (boxOf (glS φ) t).card = k := by omega
        exact mem_poolFold_subset (fun t => subformulas (glChiTable φ σ (k + 1) t))
          (levelTypes k) _ (by simp [levelTypes, ht, heq])
  let DB : Nat := (3 * 2 ^ m + 1) + (m * (3 * 2 ^ m + 6) + 5 * m + 3) + (3 * 2 ^ m + 6) + 4
  have hstep_card : ∀ k,
      (buildPool (k + 1)).card ≤ (buildPool k).card + (levelBs k).length * DB + (levelTypes k).length * 10 := by
    intro k
    let prevP := buildPool k
    let midP := poolFold (buildB (glChiTable φ σ k)) (levelBs k) prevP
    have hmid_le : midP.card ≤ prevP.card + (levelBs k).length * DB := by
      apply card_poolFold_le
      intro B hBk
      have hBk_eq : (glBS φ).card - B.card = k := by
        simp only [levelBs, List.mem_filter, decide_eq_true_eq] at hBk; exact hBk.2
      have hsub_prev : ∀ t' ∈ glAllTypes φ, B ⊂ boxOf (glS φ) t' →
          subformulas (glChiTable φ σ k t') ⊆ prevP := by
        intro t' ht' hss
        have hclt : B.card < (boxOf (glS φ) t').card := Finset.card_lt_card hss
        have hcle : (boxOf (glS φ) t').card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
        exact hchi_in_pool k t' ht' (by omega)
      have habove_le : (subformulas (glAboveFml φ (glChiTable φ σ k) B) \ prevP).card ≤ 3 * 2 ^ m + 1 := by
        unfold glAboveFml
        have h1 := card_sub_bigDisj_sdiff
          (((glAllTypes φ).filter (fun t' =>
            decide (B ⊂ boxOf (glS φ) t' ∧ ∀ a, .box a ∈ B → a ∈ t'))).map (glChiTable φ σ k))
          prevP (fun f hf => by
            rcases List.mem_map.mp hf with ⟨t', ht', rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq] at ht'
            exact hsub_prev t' ht'.1 ht'.2.1)
        have hlen : (List.map (glChiTable φ σ k)
            (List.filter (fun t' => decide (B ⊂ boxOf (glS φ) t' ∧ ∀ a, .box a ∈ B → a ∈ t'))
              (glAllTypes φ))).length ≤ 2 ^ m := by
          rw [List.length_map]; exact (List.length_filter_le _ _).trans hT_len
        omega
      have hwit_le : (subformulas (glWitFml φ (glChiTable φ σ k) B) \ prevP).card ≤
          m * (3 * 2 ^ m + 6) + 5 * m + 3 := by
        let witItems := ((glBSList φ).filter (fun b => decide (b ∉ B))).map
          (glWitForBox φ (glChiTable φ σ k) B)
        have hwitItems_len : witItems.length ≤ m := by
          simp only [witItems, List.length_map]; exact (List.length_filter_le _ _).trans hBS_len
        let Uw := poolFold subformulas witItems prevP
        have hUw_card : (Uw \ prevP).card ≤ m * (3 * 2 ^ m + 6) := by
          have hfold := card_poolFold_le subformulas witItems prevP (3 * 2 ^ m + 6) (fun f hf => by
            rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
            cases b with
            | box a =>
              simp only [glWitForBox]
              let disjs := ((glAllTypes φ).filter (fun t' =>
                decide (B ⊂ boxOf (glS φ) t' ∧ (∀ c, .box c ∈ B → c ∈ t') ∧ a ∉ t'))).map
                (glChiTable φ σ k)
              have hd := card_sub_dia_sdiff (bigDisj disjs) prevP
              have hbd := card_sub_bigDisj_sdiff disjs prevP (fun g hg => by
                rcases List.mem_map.mp hg with ⟨t', ht', rfl⟩
                simp only [List.mem_filter, decide_eq_true_eq] at ht'
                exact hsub_prev t' ht'.1 ht'.2.1)
              have hlen : disjs.length ≤ 2 ^ m := by
                simp only [disjs, List.length_map]; exact (List.length_filter_le _ _).trans hT_len
              change (subformulas (dia (bigDisj disjs)) \ prevP).card ≤ 3 * 2 ^ m + 6
              omega
            | var _ => have := card_sub_top_sdiff prevP; simp only [glWitForBox]; omega
            | bot => have := card_sub_top_sdiff prevP; simp only [glWitForBox]; omega
            | imp _ _ => have := card_sub_top_sdiff prevP; simp only [glWitForBox]; omega)
          have hsdiff_card : (Uw \ prevP).card + prevP.card = Uw.card :=
            Finset.card_sdiff_add_card_eq_card (subset_poolFold_init _ _ _)
          change Uw.card ≤ prevP.card + witItems.length * (3 * 2 ^ m + 6) at hfold
          have hmul : witItems.length * (3 * 2 ^ m + 6) ≤ m * (3 * 2 ^ m + 6) :=
            Nat.mul_le_mul_right _ hwitItems_len
          omega
        have hconj := card_sub_bigConj_sdiff witItems Uw (fun f hf => mem_poolFold_subset _ _ _ hf)
        change (subformulas (glWitFml φ (glChiTable φ σ k) B) \ Uw).card ≤ 5 * witItems.length + 3 at hconj
        have hsub : subformulas (glWitFml φ (glChiTable φ σ k) B) \ prevP ⊆
            (subformulas (glWitFml φ (glChiTable φ σ k) B) \ Uw) ∪ (Uw \ prevP) := by
          intro x hx; simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hxU : x ∈ Uw
          · exact Or.inr ⟨hxU, hx.2⟩
          · exact Or.inl ⟨hx.1, hxU⟩
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      let Uwit := prevP ∪ subformulas (glWitFml φ (glChiTable φ σ k) B)
      have hsame_le : (subformulas (glSameFml φ σ (glChiTable φ σ k) B) \ Uwit).card ≤ 3 * 2 ^ m + 6 := by
        unfold glSameFml; dsimp only
        let sameLits := ((glAllTypes φ).filter (fun t' =>
          decide (boxOf (glS φ) t' = B ∧ ∀ a, .box a ∈ B → a ∈ t'))).map (litFml (glSigVars φ σ))
        have hc := card_sub_conj_sdiff (bigDisj sameLits) (glWitFml φ (glChiTable φ σ k) B) Uwit
        have hw0 : (subformulas (glWitFml φ (glChiTable φ σ k) B) \ Uwit).card = 0 :=
          card_sdiff_eq_zero_of_subset Finset.subset_union_right
        have hbd := card_sub_bigDisj_sdiff sameLits Uwit (fun f hf => by
          rcases List.mem_map.mp hf with ⟨t', ht', rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq] at ht'
          exact (hlit_sub t' ht'.1).trans ((hU0_sub_pool k).trans Finset.subset_union_left))
        have hlen : sameLits.length ≤ 2 ^ m := by
          simp only [sameLits, List.length_map]; exact (List.length_filter_le _ _).trans hT_len
        change (subformulas (conj (bigDisj sameLits) (glWitFml φ (glChiTable φ σ k) B)) \ Uwit).card ≤
          3 * 2 ^ m + 6
        omega
      let Uas := prevP ∪ subformulas (glAboveFml φ (glChiTable φ σ k) B) ∪
        subformulas (glSameFml φ σ (glChiTable φ σ k) B)
      have hbox_le : (subformulas (.box (disj (glAboveFml φ (glChiTable φ σ k) B)
          (glSameFml φ σ (glChiTable φ σ k) B))) \ Uas).card ≤ 4 := by
        have h1 := card_sub_box_sdiff (disj (glAboveFml φ (glChiTable φ σ k) B)
          (glSameFml φ σ (glChiTable φ σ k) B)) Uas
        have h2 := card_sub_disj_sdiff (glAboveFml φ (glChiTable φ σ k) B)
          (glSameFml φ σ (glChiTable φ σ k) B) Uas
        have ha0 : (subformulas (glAboveFml φ (glChiTable φ σ k) B) \ Uas).card = 0 :=
          card_sdiff_eq_zero_of_subset (Finset.subset_union_right.trans Finset.subset_union_left)
        have hs0 : (subformulas (glSameFml φ σ (glChiTable φ σ k) B) \ Uas).card = 0 :=
          card_sdiff_eq_zero_of_subset Finset.subset_union_right
        omega
      have hcomb : buildB (glChiTable φ σ k) B \ prevP ⊆
          (subformulas (glAboveFml φ (glChiTable φ σ k) B) \ prevP) ∪
          (subformulas (glWitFml φ (glChiTable φ σ k) B) \ prevP) ∪
          (subformulas (glSameFml φ σ (glChiTable φ σ k) B) \ Uwit) ∪
          (subformulas (.box (disj (glAboveFml φ (glChiTable φ σ k) B)
            (glSameFml φ σ (glChiTable φ σ k) B))) \ Uas) := by
        intro x hx
        simp only [buildB, Uwit, Uas, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
        rcases hx with ⟨(((hA | hW) | hS) | hBox), hnotP⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hA, hnotP⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hW, hnotP⟩))
        · by_cases hW : x ∈ subformulas (glWitFml φ (glChiTable φ σ k) B)
          · exact Or.inl (Or.inl (Or.inr ⟨hW, hnotP⟩))
          · exact Or.inl (Or.inr ⟨hS, fun h => h.elim hnotP hW⟩)
        · by_cases hA : x ∈ subformulas (glAboveFml φ (glChiTable φ σ k) B)
          · exact Or.inl (Or.inl (Or.inl ⟨hA, hnotP⟩))
          · by_cases hS : x ∈ subformulas (glSameFml φ σ (glChiTable φ σ k) B)
            · by_cases hW : x ∈ subformulas (glWitFml φ (glChiTable φ σ k) B)
              · exact Or.inl (Or.inl (Or.inr ⟨hW, hnotP⟩))
              · exact Or.inl (Or.inr ⟨hS, fun h => h.elim hnotP hW⟩)
            · exact Or.inr ⟨hBox, fun h => h.elim (fun h' => h'.elim hnotP hA) hS⟩
      have htot := (Finset.card_le_card hcomb).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
      dsimp only [DB]
      omega
    have hfinal : (poolFold (fun t => subformulas (glChiTable φ σ (k + 1) t)) (levelTypes k) midP).card ≤
        midP.card + (levelTypes k).length * 10 := by
      apply card_poolFold_le
      intro t htL
      simp only [levelTypes, List.mem_filter, decide_eq_true_eq] at htL
      rcases htL with ⟨htAll, htEq⟩
      have hnotlt : ¬ ((glBS φ).card - (boxOf (glS φ) t).card < k) := by omega
      simp only [glChiTable, hnotlt, ite_false]
      unfold glBuildChi
      let B := boxOf (glS φ) t
      have hBinAll : B ∈ allBs := by
        have hsub : B ⊆ (glBSList φ).toFinset := by
          intro x hx; rw [List.mem_toFinset, glBSList, Finset.mem_toList]
          exact boxOf_subset_boxSub _ _ hx
        rcases exists_sublist_toFinset (glBSList φ) B hsub with ⟨s, hs, hseq⟩
        exact List.mem_map.mpr ⟨s, hs, hseq⟩
      have hBsub : buildB (glChiTable φ σ k) B ⊆ midP :=
        mem_poolFold_subset (buildB (glChiTable φ σ k)) (levelBs k) prevP
          (by simp [levelBs, hBinAll, B, htEq])
      have hlit0 : (subformulas (litFml (glSigVars φ σ) t) \ midP).card = 0 :=
        card_sdiff_eq_zero_of_subset ((hlit_sub t htAll).trans
          ((hU0_sub_pool k).trans (subset_poolFold_init _ _ _)))
      have hwit0 : (subformulas (glWitFml φ (glChiTable φ σ k) B) \ midP).card = 0 :=
        card_sdiff_eq_zero_of_subset (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans (Finset.subset_union_left.trans hBsub)))
      have hbox0 : (subformulas (.box (disj (glAboveFml φ (glChiTable φ σ k) B)
          (glSameFml φ σ (glChiTable φ σ k) B))) \ midP).card = 0 :=
        card_sdiff_eq_zero_of_subset (Finset.subset_union_right.trans hBsub)
      have hc1 := card_sub_conj_sdiff (litFml (glSigVars φ σ) t)
        (conj (glWitFml φ (glChiTable φ σ k) B)
          (.box (disj (glAboveFml φ (glChiTable φ σ k) B) (glSameFml φ σ (glChiTable φ σ k) B)))) midP
      have hc2 := card_sub_conj_sdiff (glWitFml φ (glChiTable φ σ k) B)
        (.box (disj (glAboveFml φ (glChiTable φ σ k) B) (glSameFml φ σ (glChiTable φ σ k) B))) midP
      change (subformulas (conj (litFml (glSigVars φ σ) t)
        (conj (glWitFml φ (glChiTable φ σ k) B)
          (.box (disj (glAboveFml φ (glChiTable φ σ k) B) (glSameFml φ σ (glChiTable φ σ k) B))))) \ midP).card ≤ 10
      omega
    change (poolFold (fun t => subformulas (glChiTable φ σ (k + 1) t)) (levelTypes k) midP).card ≤
      prevP.card + (levelBs k).length * DB + (levelTypes k).length * 10
    omega
  have hpool_bound : ∀ n,
      (buildPool n).card ≤ U0.card +
        (List.range n).foldl (fun acc k => acc + (levelBs k).length) 0 * DB +
        (List.range n).foldl (fun acc k => acc + (levelTypes k).length) 0 * 10 := by
    intro n
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
    | succ n ih =>
      have hs := hstep_card n
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Nat.add_mul]
      omega
  let K := (glBS φ).card + 1
  have hBsum := sum_filter_range allBs (fun B => (glBS φ).card - B.card) K (fun _ _ => by omega)
  have hTsum := sum_filter_range (glAllTypes φ) (fun t => (glBS φ).card - (boxOf (glS φ) t).card) K (fun _ _ => by omega)
  have hPK_card : (buildPool K).card ≤ U0.card + 2 ^ m * DB + 2 ^ m * 10 := by
    have h1 := hpool_bound K
    change (buildPool K).card ≤ U0.card +
      (List.range K).foldl (fun acc k => acc + (allBs.filter (fun B => decide ((glBS φ).card - B.card = k))).length) 0 * DB +
      (List.range K).foldl (fun acc k => acc + ((glAllTypes φ).filter (fun t => decide ((glBS φ).card - (boxOf (glS φ) t).card = k))).length) 0 * 10 at h1
    rw [hBsum, hTsum] at h1
    have h2 := Nat.mul_le_mul_right DB hallBs_len
    have h3 := Nat.mul_le_mul_right 10 hT_len
    omega
  have hres_sdiff : (subformulas (glInterpolant φ σ) \ buildPool K).card ≤ 3 * 2 ^ m + 1 := by
    unfold glInterpolant
    have h1 := card_sub_bigDisj_sdiff
      (((glAllTypes φ).filter (fun t => decide (φ ∈ t))).map (glChi φ σ)) (buildPool K)
      (fun f hf => by
        rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq] at ht
        exact hchi_in_pool K t ht.1 (by omega))
    have hlen : (List.map (glChi φ σ)
        (List.filter (fun t => decide (φ ∈ t)) (glAllTypes φ))).length ≤ 2 ^ m := by
      rw [List.length_map]; exact (List.length_filter_le _ _).trans hT_len
    omega
  have hfinal_num : dagSize (glInterpolant φ σ) ≤
      (m + 1) + 2 ^ m * (6 * m + 3) + 2 ^ m * DB + 2 ^ m * 10 + (3 * 2 ^ m + 1) := by
    have h1 := card_sub_le_union_sdiff (glInterpolant φ σ) (buildPool K)
    omega
  have hm_le_pow : m + 1 ≤ 2 ^ m := by
    clear * -
    induction m with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
  have hpow2 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have hDB_le : DB ≤ 30 * (2 ^ m * 2 ^ m) := by
    dsimp only [DB]
    have h1 : m * (3 * 2 ^ m + 6) ≤ 9 * (2 ^ m * 2 ^ m) := by
      calc m * (3 * 2 ^ m + 6) ≤ 2 ^ m * (9 * 2 ^ m) := Nat.mul_le_mul (by omega) (by omega)
        _ = 9 * (2 ^ m * 2 ^ m) := by rw [Nat.mul_left_comm]
    have h2 : 5 * m + 3 ≤ 8 * 2 ^ m := by omega
    have h3 : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_right _ hpow2
    omega
  have h1 : (m + 1) + 2 ^ m * (6 * m + 3) + 2 ^ m * DB + 2 ^ m * 10 + (3 * 2 ^ m + 1) ≤
      128 * (2 ^ m * (2 ^ m * 2 ^ m)) := by
    have ha : 2 ^ m * (6 * m + 3) ≤ 9 * (2 ^ m * 2 ^ m) := by
      calc 2 ^ m * (6 * m + 3) ≤ 2 ^ m * (9 * 2 ^ m) := Nat.mul_le_mul_left _ (by omega)
        _ = 9 * (2 ^ m * 2 ^ m) := by rw [Nat.mul_left_comm]
    have hb : 2 ^ m * DB ≤ 30 * (2 ^ m * (2 ^ m * 2 ^ m)) := by
      calc 2 ^ m * DB ≤ 2 ^ m * (30 * (2 ^ m * 2 ^ m)) := Nat.mul_le_mul_left _ hDB_le
        _ = 30 * (2 ^ m * (2 ^ m * 2 ^ m)) := by rw [Nat.mul_left_comm]
    have hc : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_right _ hpow2
    have hd : 2 ^ m * 2 ^ m ≤ 2 ^ m * (2 ^ m * 2 ^ m) := Nat.le_mul_of_pos_left _ hpow2
    omega
  exact hfinal_num.trans (h1.trans (pow_three_mul_two m))

theorem goalGL : GoalGL := by
  refine ⟨10, 1, fun φ σ => ⟨glInterpolant φ σ,
    ⟨sig_glInterpolant_subset φ σ, gl_sound φ σ, gl_complete φ σ⟩,
    gl_dagSize_le φ σ⟩⟩

end GLProof

/-! ### Part 2: Single-exponential uniform interpolant for Grz -/

section GrzProof

variable (φ : Fml) (σ : Finset Nat)

noncomputable def grzAllTypes : List (Finset Fml) := by
  classical
  exact ((sublists (glSList φ)).map List.toFinset).filter (fun t => decide (IsGrzType (glS φ) t))

lemma length_grzAllTypes_le : (grzAllTypes φ).length ≤ 2 ^ dagSize φ := by
  classical
  calc (grzAllTypes φ).length
      ≤ ((sublists (glSList φ)).map List.toFinset).length := List.length_filter_le _ _
    _ = (sublists (glSList φ)).length := List.length_map _
    _ = 2 ^ (glSList φ).length := length_sublists _
    _ = 2 ^ dagSize φ := by rw [glSList, Finset.length_toList]; rfl

lemma mem_grzAllTypes_iff {t : Finset Fml} :
    t ∈ grzAllTypes φ ↔ IsGrzType (glS φ) t := by
  classical
  simp only [grzAllTypes, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ht⟩; exact ht
  · intro ht
    have hsub : t ⊆ (glSList φ).toFinset := by
      intro x hx; rw [List.mem_toFinset, glSList, Finset.mem_toList]; exact ht.1.1 hx
    rcases exists_sublist_toFinset (glSList φ) t hsub with ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, ht⟩

noncomputable def grzAboveFml (prev : Finset Fml → Fml) (B : Finset Fml) : Fml := by
  classical
  exact bigDisj (((grzAllTypes φ).filter (fun t' =>
    decide (B ⊂ boxOf (glS φ) t'))).map prev)

noncomputable def grzWitStrictForBox (prev : Finset Fml → Fml) (B : Finset Fml) (b : Fml) : Fml := by
  classical
  match b with
  | .box a =>
    exact dia (bigDisj (((grzAllTypes φ).filter (fun t' =>
      decide (B ⊂ boxOf (glS φ) t' ∧ a ∉ t'))).map prev))
  | _ => exact top

noncomputable def grzWitStrictFml (prev : Finset Fml → Fml) (t : Finset Fml) : Fml := by
  classical
  let B := boxOf (glS φ) t
  exact bigConj (((glBSList φ).filter (fun b =>
    decide (b ∉ B ∧ match b with | .box a => a ∈ t | _ => False))).map (grzWitStrictForBox φ prev B))

noncomputable def grzTopCore (prev : Finset Fml → Fml) (t : Finset Fml) : Fml :=
  conj (litFml (glSigVars φ σ) t) (grzWitStrictFml φ prev t)

noncomputable def grzChiTop (prev : Finset Fml → Fml) (t : Finset Fml) : Fml :=
  let core := grzTopCore φ σ prev t
  conj core (.box (disj (grzAboveFml φ prev (boxOf (glS φ) t)) core))

noncomputable def grzWitForBox (prev : Finset Fml → Fml) (B : Finset Fml) (b : Fml) : Fml := by
  classical
  match b with
  | .box a =>
    let l1 := ((grzAllTypes φ).filter (fun t' =>
      decide (B ⊂ boxOf (glS φ) t' ∧ a ∉ t'))).map prev
    let l2 := ((grzAllTypes φ).filter (fun ts =>
      decide (boxOf (glS φ) ts = B ∧ a ∉ ts))).map (grzChiTop φ σ prev)
    exact dia (bigDisj (l1 ++ l2))
  | _ => exact top

noncomputable def grzWitFml (prev : Finset Fml → Fml) (t : Finset Fml) : Fml := by
  classical
  let B := boxOf (glS φ) t
  exact bigConj (((glBSList φ).filter (fun b =>
    decide (b ∉ B ∧ match b with | .box a => a ∈ t | _ => False))).map (grzWitForBox φ σ prev B))

noncomputable def grzSameFml (prev : Finset Fml → Fml) (B : Finset Fml) : Fml := by
  classical
  exact bigDisj (((grzAllTypes φ).filter (fun t' =>
    decide (boxOf (glS φ) t' = B))).map (fun t' =>
      conj (litFml (glSigVars φ σ) t') (grzWitFml φ σ prev t')))

noncomputable def grzBuildChi (prev : Finset Fml → Fml) (t : Finset Fml) : Fml :=
  let B := boxOf (glS φ) t
  conj (litFml (glSigVars φ σ) t)
    (conj (grzWitFml φ σ prev t) (.box (disj (grzAboveFml φ prev B) (grzSameFml φ σ prev B))))

noncomputable def grzChiTable : Nat → Finset Fml → Fml
  | 0, _ => .bot
  | k + 1, t =>
    if (glBS φ).card - (boxOf (glS φ) t).card < k then grzChiTable k t
    else grzBuildChi φ σ (grzChiTable k) t

noncomputable def grzChi (t : Finset Fml) : Fml :=
  grzChiTable φ σ ((glBS φ).card + 1) t

noncomputable def grzInterpolant : Fml := by
  classical
  exact bigDisj (((grzAllTypes φ).filter (fun t => decide (φ ∈ t))).map (grzChi φ σ))

lemma grzChiTable_eq_of_lt {k j : Nat} {t : Finset Fml}
    (hk : (glBS φ).card - (boxOf (glS φ) t).card < k) (hkj : k ≤ j) :
    grzChiTable φ σ j t = grzChiTable φ σ k t := by
  induction hkj with
  | refl => rfl
  | @step m hkm ih =>
    simp only [grzChiTable]
    have hlt : (glBS φ).card - (boxOf (glS φ) t).card < m := Nat.lt_of_lt_of_le hk hkm
    simp only [hlt, ite_true, ih]

lemma grzAbove_congr {p₁ p₂ : Finset Fml → Fml} {B : Finset Fml}
    (h : ∀ t', B ⊂ boxOf (glS φ) t' → p₁ t' = p₂ t') :
    grzAboveFml φ p₁ B = grzAboveFml φ p₂ B := by
  unfold grzAboveFml; congr 1
  apply List.map_congr_left
  intro t' ht'; simp only [List.mem_filter, decide_eq_true_eq] at ht'
  exact h t' ht'.2

lemma grzWitStrict_congr {p₁ p₂ : Finset Fml → Fml} {t : Finset Fml}
    (h : ∀ t', boxOf (glS φ) t ⊂ boxOf (glS φ) t' → p₁ t' = p₂ t') :
    grzWitStrictFml φ p₁ t = grzWitStrictFml φ p₂ t := by
  unfold grzWitStrictFml; dsimp only; congr 1
  apply List.map_congr_left
  intro b _
  cases b with
  | box a =>
    simp only [grzWitStrictForBox]; congr 2
    apply List.map_congr_left
    intro t' ht'; simp only [List.mem_filter, decide_eq_true_eq] at ht'
    exact h t' ht'.2.1
  | var _ => rfl
  | bot => rfl
  | imp _ _ => rfl

lemma grzChiTop_congr {p₁ p₂ : Finset Fml → Fml} {t : Finset Fml}
    (h : ∀ t', boxOf (glS φ) t ⊂ boxOf (glS φ) t' → p₁ t' = p₂ t') :
    grzChiTop φ σ p₁ t = grzChiTop φ σ p₂ t := by
  unfold grzChiTop grzTopCore
  rw [grzWitStrict_congr φ h, grzAbove_congr φ h]

lemma grzWit_congr {p₁ p₂ : Finset Fml → Fml} {t : Finset Fml}
    (h : ∀ t', boxOf (glS φ) t ⊂ boxOf (glS φ) t' → p₁ t' = p₂ t') :
    grzWitFml φ σ p₁ t = grzWitFml φ σ p₂ t := by
  unfold grzWitFml; dsimp only; congr 1
  apply List.map_congr_left
  intro b _
  cases b with
  | box a =>
    simp only [grzWitForBox]; congr 2; congr 1
    · apply List.map_congr_left
      intro t' ht'; simp only [List.mem_filter, decide_eq_true_eq] at ht'
      exact h t' ht'.2.1
    · apply List.map_congr_left
      intro ts hts; simp only [List.mem_filter, decide_eq_true_eq] at hts
      exact grzChiTop_congr φ σ (fun t' hss => h t' (hts.2.1 ▸ hss))
  | var _ => rfl
  | bot => rfl
  | imp _ _ => rfl

lemma grzSame_congr {p₁ p₂ : Finset Fml → Fml} {B : Finset Fml}
    (h : ∀ t', B ⊂ boxOf (glS φ) t' → p₁ t' = p₂ t') :
    grzSameFml φ σ p₁ B = grzSameFml φ σ p₂ B := by
  unfold grzSameFml; congr 1
  apply List.map_congr_left
  intro t' ht'; simp only [List.mem_filter, decide_eq_true_eq] at ht'
  rw [grzWit_congr φ σ (fun t'' hss => h t'' (ht'.2 ▸ hss))]

lemma grzChi_eq_build (t : Finset Fml) :
    grzChi φ σ t = grzBuildChi φ σ (grzChi φ σ) t := by
  let d := (glBS φ).card - (boxOf (glS φ) t).card
  have hd_lt : d < (glBS φ).card + 1 := by omega
  have h1 : grzChi φ σ t = grzChiTable φ σ (d + 1) t :=
    grzChiTable_eq_of_lt φ σ (Nat.lt_succ_self d) hd_lt
  rw [h1]
  have hnotlt : ¬ ((glBS φ).card - (boxOf (glS φ) t).card < d) := by omega
  simp only [grzChiTable, hnotlt, ite_false]
  have hagree : ∀ t', boxOf (glS φ) t ⊂ boxOf (glS φ) t' →
      grzChiTable φ σ d t' = grzChi φ σ t' := by
    intro t' hss
    have hcard : (boxOf (glS φ) t).card < (boxOf (glS φ) t').card := Finset.card_lt_card hss
    have hle : (boxOf (glS φ) t').card ≤ (glBS φ).card :=
      Finset.card_le_card (boxOf_subset_boxSub (glS φ) t')
    have hd' : (glBS φ).card - (boxOf (glS φ) t').card < d := by omega
    exact (grzChiTable_eq_of_lt φ σ hd' (by omega)).symm
  unfold grzBuildChi
  dsimp only
  rw [grzWit_congr φ σ hagree, grzAbove_congr φ hagree, grzSame_congr φ σ hagree]

lemma sig_grzChiTable_subset (k : Nat) (t : Finset Fml) :
    sig (grzChiTable φ σ k t) ⊆ σ := by
  have hvars : ∀ p ∈ glSigVars φ σ, p ∈ σ := by
    intro p hp; rw [glSigVars, Finset.mem_toList, Finset.mem_inter] at hp; exact hp.2
  have hsig_above : ∀ prev : Finset Fml → Fml, (∀ u, sig (prev u) ⊆ σ) →
      ∀ B, sig (grzAboveFml φ prev B) ⊆ σ := by
    intro prev hp B; apply sig_bigDisj_subset
    intro f hf; rcases List.mem_map.mp hf with ⟨t', _, rfl⟩; exact hp t'
  have hsig_top : ∀ prev : Finset Fml → Fml, (∀ u, sig (prev u) ⊆ σ) →
      ∀ ts, sig (grzChiTop φ σ prev ts) ⊆ σ := by
    intro prev hp ts
    unfold grzChiTop grzTopCore
    have hws : sig (grzWitStrictFml φ prev ts) ⊆ σ := by
      apply sig_bigConj_subset; intro f hf; rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
      cases b with
      | box a =>
        simp only [grzWitStrictForBox, sig_dia]
        apply sig_bigDisj_subset; intro g hg; rcases List.mem_map.mp hg with ⟨t', _, rfl⟩; exact hp t'
      | var _ => simp [grzWitStrictForBox, sig_top]
      | bot => simp [grzWitStrictForBox, sig_top]
      | imp _ _ => simp [grzWitStrictForBox, sig_top]
    have hcore : sig (conj (litFml (glSigVars φ σ) ts) (grzWitStrictFml φ prev ts)) ⊆ σ := by
      rw [sig_conj]; exact Finset.union_subset (sig_litFml_subset hvars ts) hws
    rw [sig_conj]
    refine Finset.union_subset hcore ?_
    simp only [sig, sig_disj]
    exact Finset.union_subset (hsig_above prev hp _) hcore
  have hsig_wit : ∀ prev : Finset Fml → Fml, (∀ u, sig (prev u) ⊆ σ) →
      ∀ u, sig (grzWitFml φ σ prev u) ⊆ σ := by
    intro prev hp u
    apply sig_bigConj_subset; intro f hf; rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
    cases b with
    | box a =>
      simp only [grzWitForBox, sig_dia]
      apply sig_bigDisj_subset; intro g hg
      rw [List.mem_append] at hg
      rcases hg with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨t', _, rfl⟩; exact hp t'
      · rcases List.mem_map.mp h2 with ⟨ts, _, rfl⟩; exact hsig_top prev hp ts
    | var _ => simp [grzWitForBox, sig_top]
    | bot => simp [grzWitForBox, sig_top]
    | imp _ _ => simp [grzWitForBox, sig_top]
  induction k generalizing t with
  | zero => simp [grzChiTable, sig]
  | succ k ih =>
    simp only [grzChiTable]
    split_ifs
    · exact ih t
    · unfold grzBuildChi
      simp only [sig_conj, sig, sig_disj]
      refine Finset.union_subset (sig_litFml_subset hvars t)
        (Finset.union_subset (hsig_wit _ ih t) (Finset.union_subset (hsig_above _ ih _) ?_))
      apply sig_bigDisj_subset; intro g hg
      rcases List.mem_map.mp hg with ⟨t', _, rfl⟩
      rw [sig_conj]
      exact Finset.union_subset (sig_litFml_subset hvars t') (hsig_wit _ ih t')

lemma sig_grzInterpolant_subset : sig (grzInterpolant φ σ) ⊆ σ := by
  apply sig_bigDisj_subset
  intro f hf; rcases List.mem_map.mp hf with ⟨t, _, rfl⟩
  exact sig_grzChiTable_subset φ σ _ t

/-- Soundness for Grz: in any finite Grz frame, every world satisfies `grzChi (worldType w)`. -/
lemma grz_sound_worldType {N : Nat} {R : Fin N → Fin N → Prop} (hGrz : GrzFrame N R)
    (V : Nat → Fin N → Prop) :
    ∀ k (w : Fin N), (glBS φ).card - (boxOf (glS φ) (worldType R V (glS φ) w)).card ≤ k →
      holds R V (grzChi φ σ (worldType R V (glS φ) w)) w := by
  have hvarS : ∀ p ∈ glSigVars φ σ, .var p ∈ glS φ := by
    intro p hp; rw [glSigVars, Finset.mem_toList, Finset.mem_inter] at hp
    exact mem_subformulas_of_mem_sig hp.1
  intro k
  induction k with
  | zero =>
    intro w hle
    set t := worldType R V (glS φ) w
    set B := boxOf (glS φ) t
    have hBeq : B = glBS φ := Finset.eq_of_subset_of_card_le (boxOf_subset_boxSub _ _) (by
      have := Finset.card_le_card (boxOf_subset_boxSub (glS φ) t); omega)
    rw [grzChi_eq_build]; unfold grzBuildChi; simp only [holds_conj]
    have hwit_empty : ∀ u : Fin N, boxOf (glS φ) (worldType R V (glS φ) u) = B →
        holds R V (grzWitFml φ σ (grzChi φ σ) (worldType R V (glS φ) u)) u := by
      intro u hBu
      rw [grzWitFml, holds_bigConj]
      intro f hf; rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      have hbBS : b ∈ glBS φ := by rw [glBSList, Finset.mem_toList] at hb; exact hb.1
      rw [hBu, hBeq] at hb; exact False.elim (hb.2.1 hbBS)
    refine ⟨?_, hwit_empty w rfl, ?_⟩
    · rw [holds_litFml]; intro p hp; simp [t, mem_worldType, hvarS p hp, holds]
    · simp only [holds]
      intro v hRv; rw [holds_disj]; right; unfold grzSameFml; rw [holds_bigDisj]
      let tv := worldType R V (glS φ) v
      have hBsub : B ⊆ boxOf (glS φ) tv := by
        intro b hb
        rcases mem_boxSub_iff.mp (boxOf_subset_boxSub _ _ hb) with ⟨hbS, a, rfl⟩
        have hba : .box a ∈ t := (Finset.mem_inter.mp hb).2
        rw [mem_boxOf_iff]
        exact ⟨hbS, mem_worldType.mpr ⟨hbS, fun u hvu => (mem_worldType.mp hba).2 u (hGrz.2.1 w v u hRv hvu)⟩⟩
      have hBveq : boxOf (glS φ) tv = B :=
        Finset.Subset.antisymm (by rw [hBeq]; exact boxOf_subset_boxSub _ _) hBsub
      refine ⟨conj (litFml (glSigVars φ σ) tv) (grzWitFml φ σ (grzChi φ σ) tv), ?_, ?_⟩
      · apply List.mem_map.mpr
        refine ⟨tv, ?_, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff]
        exact ⟨worldType_isGrzType hGrz.1 V φ v, hBveq⟩
      · rw [holds_conj]
        exact ⟨(holds_litFml _ _ _).mpr (fun p hp => by simp [tv, mem_worldType, hvarS p hp, holds]),
          hwit_empty v hBveq⟩
  | succ k ih =>
    intro w hle
    set t := worldType R V (glS φ) w
    set B := boxOf (glS φ) t
    -- Helper: any world u with boxOf (worldType u) = B satisfies grzWitFml (worldType u)!
    have hwit_for : ∀ u : Fin N, boxOf (glS φ) (worldType R V (glS φ) u) = B →
        holds R V (grzWitFml φ σ (grzChi φ σ) (worldType R V (glS φ) u)) u := by
      intro u hBu
      let tu := worldType R V (glS φ) u
      rw [grzWitFml, holds_bigConj]
      intro f hf; rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      have hbBS : b ∈ glBS φ := by rw [glBSList, Finset.mem_toList] at hb; exact hb.1
      rcases mem_boxSub_iff.mp hbBS with ⟨hbS, a, rfl⟩
      simp only [grzWitForBox, holds_dia]
      have hnotBox : ¬ holds R V (.box a) u := by
        intro hba; apply hb.2.1; rw [mem_boxOf_iff]
        exact ⟨hbS, mem_worldType.mpr ⟨hbS, hba⟩⟩
      simp only [holds, not_forall] at hnotBox
      -- Pick a <=-maximal world v >= u where a fails!
      rcases hnotBox with ⟨v0, hv0, hna0⟩
      rcases exists_maximal_fin hGrz.2.1 hGrz.2.2 (fun v => R u v ∧ ¬ holds R V a v) ⟨v0, hv0, hna0⟩ with
        ⟨v, ⟨hRuv, hna⟩, hmax⟩
      refine ⟨v, hRuv, ?_⟩
      rw [holds_bigDisj]
      let tv := worldType R V (glS φ) v
      have hBsub : B ⊆ boxOf (glS φ) tv := by
        intro b' hb'
        rw [← hBu] at hb'
        rcases mem_boxSub_iff.mp (boxOf_subset_boxSub _ _ hb') with ⟨hb'S, c, rfl⟩
        have hc : .box c ∈ tu := (Finset.mem_inter.mp hb').2
        rw [mem_boxOf_iff]
        exact ⟨hb'S, mem_worldType.mpr ⟨hb'S, fun z hvz => (mem_worldType.mp hc).2 z (hGrz.2.1 u v z hRuv hvz)⟩⟩
      have hstrict_above : ∀ z : Fin N, R v z → v ≠ z →
          B ⊂ boxOf (glS φ) (worldType R V (glS φ) z) := by
        intro z hvz hne
        have hBz : B ⊆ boxOf (glS φ) (worldType R V (glS φ) z) := by
          intro b' hb'
          have hb'v := hBsub hb'
          rcases mem_boxSub_iff.mp (boxOf_subset_boxSub _ _ hb'v) with ⟨hb'S, c, rfl⟩
          have hc : .box c ∈ tv := (Finset.mem_inter.mp hb'v).2
          rw [mem_boxOf_iff]
          exact ⟨hb'S, mem_worldType.mpr ⟨hb'S, fun z' hzz' => (mem_worldType.mp hc).2 z' (hGrz.2.1 v z z' hvz hzz')⟩⟩
        have hba_z : .box a ∈ boxOf (glS φ) (worldType R V (glS φ) z) := by
          rw [mem_boxOf_iff]
          refine ⟨hbS, mem_worldType.mpr ⟨hbS, fun z' hzz' => ?_⟩⟩
          by_contra hnz'
          have hvz' : R v z' := hGrz.2.1 v z z' hvz hzz'
          have hne' : v ≠ z' := fun heq => hne (hGrz.2.2 v z hvz (heq ▸ hzz'))
          exact hmax z' hvz' hne' ⟨hGrz.2.1 u v z' hRuv hvz', hnz'⟩
        have hba_notB : .box a ∉ B := by rw [← hBu]; exact hb.2.1
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hBz, fun heq => hba_notB (by rw [heq]; exact hba_z)⟩
      by_cases hBv_eq : boxOf (glS φ) tv = B
      · -- Boundary world: v satisfies grzChiTop tv!
        have htop_v : holds R V (grzChiTop φ σ (grzChi φ σ) tv) v := by
          unfold grzChiTop grzTopCore
          have hws : holds R V (grzWitStrictFml φ (grzChi φ σ) tv) v := by
            rw [grzWitStrictFml, holds_bigConj]
            intro g hg; rcases List.mem_map.mp hg with ⟨b', hb', rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq] at hb'
            have hb'BS : b' ∈ glBS φ := by rw [glBSList, Finset.mem_toList] at hb'; exact hb'.1
            rcases mem_boxSub_iff.mp hb'BS with ⟨hb'S, c, rfl⟩
            simp only [grzWitStrictForBox, holds_dia]
            have hnotc : ¬ holds R V (.box c) v := by
              intro hbc; apply hb'.2.1; rw [mem_boxOf_iff]; exact ⟨hb'S, mem_worldType.mpr ⟨hb'S, hbc⟩⟩
            simp only [holds, not_forall] at hnotc
            rcases hnotc with ⟨z, hvz, hnc⟩
            have hne : v ≠ z := by
              rintro rfl; exact hnc (mem_worldType.mp hb'.2.2).2
            have hss := hstrict_above z hvz hne
            have hclt : B.card < (boxOf (glS φ) (worldType R V (glS φ) z)).card := Finset.card_lt_card hss
            have hBle : B.card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
            refine ⟨z, hvz, ?_⟩
            rw [holds_bigDisj]
            refine ⟨grzChi φ σ (worldType R V (glS φ) z), ?_, ih z (by omega)⟩
            apply List.mem_map.mpr
            refine ⟨worldType R V (glS φ) z, ?_, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff]
            exact ⟨worldType_isGrzType hGrz.1 V φ z, by rw [hBv_eq]; exact hss, fun h => hnc (mem_worldType.mp h).2⟩
          have hcore_v : holds R V (conj (litFml (glSigVars φ σ) tv) (grzWitStrictFml φ (grzChi φ σ) tv)) v :=
            (holds_conj _ _ _).mpr ⟨(holds_litFml _ _ _).mpr
              (fun p hp => by simp [tv, mem_worldType, hvarS p hp, holds]), hws⟩
          rw [holds_conj]
          refine ⟨hcore_v, ?_⟩
          intro z hvz
          rw [holds_disj]
          by_cases hEq : v = z
          · subst hEq; exact Or.inr hcore_v
          · left
            have hss := hstrict_above z hvz hEq
            have hclt : B.card < (boxOf (glS φ) (worldType R V (glS φ) z)).card := Finset.card_lt_card hss
            have hBle : B.card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
            rw [grzAboveFml, holds_bigDisj]
            refine ⟨grzChi φ σ (worldType R V (glS φ) z), ?_, ih z (by omega)⟩
            apply List.mem_map.mpr
            refine ⟨worldType R V (glS φ) z, ?_, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff]
            exact ⟨worldType_isGrzType hGrz.1 V φ z, by rw [hBv_eq]; exact hss⟩
        refine ⟨grzChiTop φ σ (grzChi φ σ) tv, ?_, htop_v⟩
        apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨tv, ?_, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff]
        exact ⟨worldType_isGrzType hGrz.1 V φ v, by rw [hBu, hBv_eq], fun h => hna (mem_worldType.mp h).2⟩
      · -- Strictly larger box-set: v satisfies grzChi tv!
        have hss : B ⊂ boxOf (glS φ) tv :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun heq => hBv_eq heq.symm⟩
        have hclt : B.card < (boxOf (glS φ) (worldType R V (glS φ) v)).card := Finset.card_lt_card hss
        have hBle : B.card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
        refine ⟨grzChi φ σ tv, ?_, ih v (by omega)⟩
        apply List.mem_append_left
        apply List.mem_map.mpr
        refine ⟨tv, ?_, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff]
        exact ⟨worldType_isGrzType hGrz.1 V φ v, by rw [hBu]; exact hss, fun h => hna (mem_worldType.mp h).2⟩
    rw [grzChi_eq_build]; unfold grzBuildChi; simp only [holds_conj]
    refine ⟨?_, hwit_for w rfl, ?_⟩
    · rw [holds_litFml]; intro p hp; simp [t, mem_worldType, hvarS p hp, holds]
    · simp only [holds]
      intro v hRv; rw [holds_disj]
      let tv := worldType R V (glS φ) v
      have hBsub : B ⊆ boxOf (glS φ) tv := by
        intro b' hb'
        rcases mem_boxSub_iff.mp (boxOf_subset_boxSub _ _ hb') with ⟨hb'S, c, rfl⟩
        have hc : .box c ∈ t := (Finset.mem_inter.mp hb').2
        rw [mem_boxOf_iff]
        exact ⟨hb'S, mem_worldType.mpr ⟨hb'S, fun z hvz => (mem_worldType.mp hc).2 z (hGrz.2.1 w v z hRv hvz)⟩⟩
      by_cases hBeq : boxOf (glS φ) tv = B
      · right; unfold grzSameFml; rw [holds_bigDisj]
        refine ⟨conj (litFml (glSigVars φ σ) tv) (grzWitFml φ σ (grzChi φ σ) tv), ?_, ?_⟩
        · apply List.mem_map.mpr
          refine ⟨tv, ?_, rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff]
          exact ⟨worldType_isGrzType hGrz.1 V φ v, hBeq⟩
        · rw [holds_conj]
          exact ⟨(holds_litFml _ _ _).mpr (fun p hp => by simp [tv, mem_worldType, hvarS p hp, holds]),
            hwit_for v hBeq⟩
      · left
        have hss : B ⊂ boxOf (glS φ) tv :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun heq => hBeq heq.symm⟩
        have hclt : B.card < (boxOf (glS φ) (worldType R V (glS φ) v)).card := Finset.card_lt_card hss
        have hBle : B.card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
        rw [grzAboveFml, holds_bigDisj]
        refine ⟨grzChi φ σ tv, ?_, ih v (by omega)⟩
        apply List.mem_map.mpr
        refine ⟨tv, ?_, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff]
        exact ⟨worldType_isGrzType hGrz.1 V φ v, hss⟩

lemma grz_sound : ValidOn GrzFrame (.imp φ (grzInterpolant φ σ)) := by
  intro N R hGrz V w hφ
  rw [grzInterpolant, holds_bigDisj]
  let t := worldType R V (glS φ) w
  refine ⟨grzChi φ σ t, ?_, grz_sound_worldType φ σ hGrz V (glBS φ).card w (Nat.sub_le _ _)⟩
  apply List.mem_map.mpr
  refine ⟨t, ?_, rfl⟩
  simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff]
  exact ⟨worldType_isGrzType hGrz.1 V φ w, mem_worldType.mpr ⟨self_mem_subformulas φ, hφ⟩⟩

/-- Shared assembly helper for a Grz rooted p-morphism node realizing `t` at `w`. -/
lemma grz_assemble_node {N : Nat} {R : Fin N → Fin N → Prop} (hGrz : GrzFrame N R)
    (V : Nat → Fin N → Prop) (w : Fin N) (t : Finset Fml) (ht : IsGrzType (glS φ) t)
    (hlit : holds R V (litFml (glSigVars φ σ) t) w)
    (hsucc_child : ∀ v : Fin N, R w v → w ≠ v →
      ∃ (tv : Finset Fml) (rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame v),
        boxOf (glS φ) t ⊆ boxOf (glS φ) tv ∧
        (∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ tv))
    (hwit_child : ∀ b ∈ glBS φ, b ∉ boxOf (glS φ) t → (match b with | .box a => a ∈ t | _ => False) →
      ∃ (v : Fin N) (tv : Finset Fml) (rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame v),
        R w v ∧ boxOf (glS φ) t ⊆ boxOf (glS φ) tv ∧
        (∀ a, b = .box a → a ∉ tv) ∧
        (∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ tv)) :
    ∃ rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame w,
      ∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ t := by
  classical
  let B := boxOf (glS φ) t
  let succList : List (Fin N) := (Finset.univ.filter (fun v : Fin N => R w v ∧ w ≠ v)).toList
  let succChild : (v : Fin N) → (R w v ∧ w ≠ v) →
      Sigma (fun tv : Finset Fml => RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame v) :=
    fun v hv => ⟨Classical.choose (hsucc_child v hv.1 hv.2),
      Classical.choose (Classical.choose_spec (hsucc_child v hv.1 hv.2))⟩
  let witCond (b : Fml) : Prop := b ∈ glBS φ ∧ b ∉ B ∧ match b with | .box a => a ∈ t | _ => False
  let witBSList : List Fml := (glBS φ).toList.filter (fun b => decide (witCond b))
  let witChild : (b : Fml) → witCond b →
      Sigma (fun v : Fin N => Sigma (fun tv : Finset Fml =>
        RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame v)) :=
    fun b hb =>
      let v := Classical.choose (hwit_child b hb.1 hb.2.1 hb.2.2)
      let h1 := Classical.choose_spec (hwit_child b hb.1 hb.2.1 hb.2.2)
      let tv := Classical.choose h1
      let rp := Classical.choose (Classical.choose_spec h1)
      ⟨v, tv, rp⟩
  let ms1 : List (PMorphModel N R V (fun p => p ∉ sig φ \ σ) GrzFrame) :=
    succList.pmap (fun v hv => (succChild v hv).2.pm) (fun v hv => by
      rw [Finset.mem_toList, Finset.mem_filter] at hv; exact hv.2)
  let ms2 : List (PMorphModel N R V (fun p => p ∉ sig φ \ σ) GrzFrame) :=
    witBSList.pmap (fun b hb => (witChild b hb).2.2.pm) (fun b hb => by
      simp only [witBSList, List.mem_filter, decide_eq_true_eq] at hb; exact hb.2)
  let ms := ms1 ++ ms2
  rcases union_list_pm grzFrame_empty (fun _ _ => grzFrame_disjUnion) ms with ⟨U, hU_ex, hU_emb⟩
  have hU_props : ∀ x : Fin U.mod.N,
      R w (U.f x) ∧ ∀ c, .box c ∈ B → holds U.mod.R U.mod.V c x := by
    intro x
    rcases hU_ex x with ⟨P, hPms, y, hfy, hψ⟩
    rw [List.mem_append] at hPms
    rcases hPms with hP1 | hP2
    · rcases List.mem_pmap.mp hP1 with ⟨v, hvL, rfl⟩
      have hv : R w v ∧ w ≠ v := by rw [Finset.mem_toList, Finset.mem_filter] at hvL; exact hvL.2
      have spec := Classical.choose_spec (Classical.choose_spec (hsucc_child v hv.1 hv.2))
      let rp := (succChild v hv).2
      let tv := (succChild v hv).1
      have hy_reach := rp.hreach y
      constructor
      · rw [hfy]
        rcases hy_reach with hy0 | hyR
        · have : y = ⟨0, rp.hpos⟩ := Fin.ext hy0; rw [this, rp.hroot]; exact hv.1
        · have h1 := rp.pm.hforth ⟨0, rp.hpos⟩ y hyR; rw [rp.hroot] at h1
          exact hGrz.2.1 w v _ hv.1 h1
      · intro c hcB
        rw [hψ c]
        have hcS : .box c ∈ glS φ := boxSub_subset _ (boxOf_subset_boxSub _ _ hcB)
        have hbc_tv : .box c ∈ tv := (Finset.mem_inter.mp (spec.1 hcB)).2
        have hbc_hold : holds rp.pm.mod.R rp.pm.mod.V (.box c) ⟨0, rp.hpos⟩ :=
          (spec.2 (.box c) hcS).mpr hbc_tv
        rcases hy_reach with hy0 | hyR
        · have : y = ⟨0, rp.hpos⟩ := Fin.ext hy0; rw [this]
          exact hbc_hold ⟨0, rp.hpos⟩ (rp.pm.hframe.1 ⟨0, rp.hpos⟩)
        · exact hbc_hold y hyR
    · rcases List.mem_pmap.mp hP2 with ⟨b, hbL, rfl⟩
      have hb : witCond b := by
        simp only [witBSList, List.mem_filter, decide_eq_true_eq] at hbL; exact hbL.2
      have h1 := Classical.choose_spec (hwit_child b hb.1 hb.2.1 hb.2.2)
      have h2 := Classical.choose_spec (Classical.choose_spec h1)
      let v := (witChild b hb).1
      let tv := (witChild b hb).2.1
      let rp := (witChild b hb).2.2
      have hRv : R w v := h2.1
      have hy_reach := rp.hreach y
      constructor
      · rw [hfy]
        rcases hy_reach with hy0 | hyR
        · have : y = ⟨0, rp.hpos⟩ := Fin.ext hy0; rw [this, rp.hroot]; exact hRv
        · have h3 := rp.pm.hforth ⟨0, rp.hpos⟩ y hyR; rw [rp.hroot] at h3
          exact hGrz.2.1 w v _ hRv h3
      · intro c hcB
        rw [hψ c]
        have hcS : .box c ∈ glS φ := boxSub_subset _ (boxOf_subset_boxSub _ _ hcB)
        have hbc_tv : .box c ∈ tv := (Finset.mem_inter.mp (h2.2.1 hcB)).2
        have hbc_hold : holds rp.pm.mod.R rp.pm.mod.V (.box c) ⟨0, rp.hpos⟩ :=
          (h2.2.2.2 (.box c) hcS).mpr hbc_tv
        rcases hy_reach with hy0 | hyR
        · have : y = ⟨0, rp.hpos⟩ := Fin.ext hy0; rw [this]
          exact hbc_hold ⟨0, rp.hpos⟩ (rp.pm.hframe.1 ⟨0, rp.hpos⟩)
        · exact hbc_hold y hyR
  let vRoot : Nat → Prop := fun p => if p ∈ sig φ \ σ then .var p ∈ t else V p w
  let M' := addRootModel true vRoot U.mod
  let pm' : PMorphModel N R V (fun p => p ∉ sig φ \ σ) GrzFrame := {
    mod := M'
    hframe := grzFrame_addRoot U.hframe
    f := fun ⟨i, hi⟩ => match i with
      | 0 => w
      | a + 1 => U.f ⟨a, by simp only [M', addRootModel_N] at hi; omega⟩
    hval := fun p ⟨i, hi⟩ hp => by
      simp only [M', addRootModel_N] at hi
      cases i with
      | zero => simp [M', addRootModel, vRoot, hp]
      | succ a => simp only [M', addRootModel]; exact U.hval p ⟨a, by omega⟩ hp
    hforth := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
      simp only [M', addRootModel_N] at hi hj
      cases i with
      | zero =>
        cases j with
        | zero => exact hGrz.1 w
        | succ b => exact (hU_props ⟨b, by omega⟩).1
      | succ a =>
        cases j with
        | zero => simp [M', addRootModel] at hij
        | succ b =>
          simp only [M', addRootModel] at hij
          exact U.hforth ⟨a, by omega⟩ ⟨b, by omega⟩ hij
    hback := fun ⟨i, hi⟩ v hiv => by
      simp only [M', addRootModel_N] at hi
      cases i with
      | zero =>
        by_cases hEq : w = v
        · subst hEq
          exact ⟨⟨0, by simp [M']⟩, by simp [M', addRootModel], rfl⟩
        · have hvL : v ∈ succList := by simp [succList, hiv, hEq]
          let rp := (succChild v ⟨hiv, hEq⟩).2
          have hPmem : rp.pm ∈ ms := List.mem_append_left _ (List.mem_pmap.mpr ⟨v, hvL, rfl⟩)
          rcases hU_emb rp.pm hPmem ⟨0, rp.hpos⟩ with ⟨x, hfx, _⟩
          refine ⟨⟨x.val + 1, by simp only [M', addRootModel_N]; omega⟩, by simp [M', addRootModel], ?_⟩
          simp only []
          rw [hfx, rp.hroot]
      | succ a =>
        rcases U.hback ⟨a, by omega⟩ v hiv with ⟨y, hyR, hyf⟩
        refine ⟨⟨y.val + 1, by simp only [M', addRootModel_N]; omega⟩, ?_, ?_⟩
        · simpa [M', addRootModel] using hyR
        · exact hyf
  }
  refine ⟨⟨pm', by simp [pm', M'], rfl, fun ⟨x, hx⟩ => by
    cases x with
    | zero => exact Or.inl rfl
    | succ a => exact Or.inr (by simp [pm', M', addRootModel])⟩, ?_⟩
  -- Prove truth lemma at root 0 by structural induction on γ ∈ glS φ!
  intro γ
  induction γ with
  | var p =>
    intro hpS
    have hpsig : p ∈ sig φ := mem_sig_of_var_mem_subformulas hpS
    simp only [pm', M', addRootModel, vRoot, holds]
    by_cases hpσ : p ∈ σ
    · have hnot : p ∉ sig φ \ σ := by simp [hpσ]
      simp only [hnot, ite_false]
      rw [holds_litFml] at hlit
      exact hlit p (by rw [glSigVars, Finset.mem_toList, Finset.mem_inter]; exact ⟨hpsig, hpσ⟩)
    · have hin : p ∈ sig φ \ σ := Finset.mem_sdiff.mpr ⟨hpsig, hpσ⟩
      simp [hin]
  | bot =>
    intro _; simp [holds, ht.1.2.1]
  | imp a b iha ihb =>
    intro hab
    have hsub := subformulas_subset_of_mem hab
    have ha : a ∈ glS φ := hsub (by simp [subformulas, self_mem_subformulas])
    have hb : b ∈ glS φ := hsub (by simp [subformulas, self_mem_subformulas])
    rw [ht.1.2.2 a b hab]
    simp only [holds, iha ha, ihb hb]
  | box a iha =>
    intro hbaS
    have haS : a ∈ glS φ := subformulas_subset_of_mem hbaS (by simp [subformulas, self_mem_subformulas])
    constructor
    · intro hbox_hold
      by_contra hnot
      by_cases hat : a ∈ t
      · have hbBS : .box a ∈ glBS φ := mem_boxSub_iff.mpr ⟨hbaS, a, rfl⟩
        have hbnotB : .box a ∉ B := fun h => hnot (Finset.mem_inter.mp h).2
        have hwc : witCond (.box a) := ⟨hbBS, hbnotB, hat⟩
        have hbL : .box a ∈ witBSList := by simp [witBSList, hbBS, hwc]
        have h1 := Classical.choose_spec (hwit_child (.box a) hbBS hbnotB hat)
        have h2 := Classical.choose_spec (Classical.choose_spec h1)
        let rp := (witChild (.box a) hwc).2.2
        have hPmem : rp.pm ∈ ms := List.mem_append_right _ (List.mem_pmap.mpr ⟨.box a, hbL, rfl⟩)
        rcases hU_emb rp.pm hPmem ⟨0, rp.hpos⟩ with ⟨x, _, hψ⟩
        have h_hold_a : holds M'.R M'.V a ⟨x.val + 1, by simp only [M', addRootModel_N]; omega⟩ :=
          hbox_hold ⟨x.val + 1, by simp only [pm', M', addRootModel_N]; omega⟩
            (by simp [pm', M', addRootModel])
        have hU_a : holds U.mod.R U.mod.V a x := (holds_addRoot_succ true vRoot U.mod a x).mp h_hold_a
        have hrp_a : holds rp.pm.mod.R rp.pm.mod.V a ⟨0, rp.hpos⟩ := (hψ a).mp hU_a
        exact h2.2.2.1 a rfl ((h2.2.2.2 a haS).mp hrp_a)
      · have ha_root : holds M'.R M'.V a ⟨0, by simp [M']⟩ :=
          hbox_hold ⟨0, by simp [pm', M']⟩ (by simp [pm', M', addRootModel])
        exact hat ((iha haS).mp ha_root)
    · intro hba_t ⟨y, hy'⟩ hy
      simp only [pm', M', addRootModel_N] at hy'
      cases y with
      | zero => exact (iha haS).mpr (ht.2 a hbaS hba_t)
      | succ b =>
        have hbB : .box a ∈ B := mem_boxOf_iff.mpr ⟨hbaS, hba_t⟩
        exact (holds_addRoot_succ true vRoot U.mod a ⟨b, by omega⟩).mpr
          ((hU_props ⟨b, by omega⟩).2 a hbB)

/-- Constructive bisimulation completeness for Grz: outer induction on `(glBS φ).card - (boxOf t).card`,
with Step A (`grzChiTop`) and Step B (`grzChi`) each by inner induction on `strictSuccCard R w`. -/
lemma grz_complete_aux {N : Nat} {R : Fin N → Fin N → Prop} (hGrz : GrzFrame N R)
    (V : Nat → Fin N → Prop) :
    ∀ kb (t : Finset Fml), (glBS φ).card - (boxOf (glS φ) t).card ≤ kb →
    IsGrzType (glS φ) t → ∀ (w : Fin N), holds R V (grzChi φ σ t) w →
      ∃ rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame w,
        ∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ t := by
  intro kb
  induction kb with
  | zero =>
    -- Every box formula is in B = boxOf t = glBS, so no witnesses needed!
    -- Just inner induction on strictSuccCard R w!
    intro t hkb ht
    have hBeq : boxOf (glS φ) t = glBS φ :=
      Finset.eq_of_subset_of_card_le (boxOf_subset_boxSub _ _) (by
        have := Finset.card_le_card (boxOf_subset_boxSub (glS φ) t); omega)
    have hinner : ∀ kh (w : Fin N), strictSuccCard R w ≤ kh →
        ∀ t', boxOf (glS φ) t' = glBS φ → IsGrzType (glS φ) t' →
        holds R V (grzChi φ σ t') w →
        ∃ rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame w,
          ∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ t' := by
      intro kh
      induction kh with
      | zero =>
        intro w hkh t' hBt' ht' hchi
        rw [grzChi_eq_build] at hchi; unfold grzBuildChi at hchi; simp only [holds_conj] at hchi
        apply grz_assemble_node φ σ hGrz V w t' ht' hchi.1
        · intro v hRv hne
          have hlt := strictSuccCard_lt hGrz.2.1 hGrz.2.2 hRv hne; omega
        · intro b hbBS hbnotB _; rw [hBt'] at hbnotB; exact False.elim (hbnotB hbBS)
      | succ kh ihh =>
        intro w hkh t' hBt' ht' hchi
        rw [grzChi_eq_build] at hchi; unfold grzBuildChi at hchi; simp only [holds_conj] at hchi
        rcases hchi with ⟨hlit, _, hbox⟩
        apply grz_assemble_node φ σ hGrz V w t' ht' hlit
        · intro v hRv hne
          have hlt : strictSuccCard R v ≤ kh := by
            have := strictSuccCard_lt hGrz.2.1 hGrz.2.2 hRv hne; omega
          have hv := hbox v hRv
          rw [holds_disj] at hv
          rcases hv with hab | hsame
          · rw [grzAboveFml, holds_bigDisj] at hab
            rcases hab with ⟨f, hf, _⟩
            rcases List.mem_map.mp hf with ⟨t2, ht2, _⟩
            simp only [List.mem_filter, decide_eq_true_eq] at ht2
            rw [hBt'] at ht2
            have hle := Finset.card_le_card (boxOf_subset_boxSub (glS φ) t2)
            have hlt2 := Finset.card_lt_card ht2.2
            dsimp only [glBS] at hlt2
            omega
          · unfold grzSameFml at hsame; rw [holds_bigDisj] at hsame
            rcases hsame with ⟨f, hf, hfv⟩
            rcases List.mem_map.mp hf with ⟨tv, htv, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at htv
            rw [holds_conj] at hfv
            have hv_chi : holds R V (grzChi φ σ tv) v := by
              rw [grzChi_eq_build]; unfold grzBuildChi; rw [htv.2]; simp only [holds_conj]
              exact ⟨hfv.1, hfv.2, fun u hvu => hbox u (hGrz.2.1 w v u hRv hvu)⟩
            rcases ihh v hlt tv (htv.2.trans hBt') htv.1 hv_chi with ⟨rp, hrp⟩
            exact ⟨tv, rp, by rw [htv.2], hrp⟩
        · intro b hbBS hbnotB _; rw [hBt'] at hbnotB; exact False.elim (hbnotB hbBS)
    intro w hchi
    exact hinner (strictSuccCard R w) w (Nat.le_refl _) t hBeq ht hchi
  | succ kb ihb =>
    -- Given ihb for ALL types with strictly larger boxOf, prove Step A (grzChiTop) and Step B (grzChi)!
    intro t hkb ht
    set B := boxOf (glS φ) t
    have hgt : ∀ t' : Finset Fml, B ⊂ boxOf (glS φ) t' →
        IsGrzType (glS φ) t' → ∀ w : Fin N, holds R V (grzChi φ σ t') w →
        ∃ rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame w,
          ∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ t' := by
      intro t' hss ht' w hw
      have hclt : B.card < (boxOf (glS φ) t').card := Finset.card_lt_card hss
      have hBle : B.card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
      exact ihb t' (by omega) ht' w hw
    -- Step A: completeness for grzChiTop for ANY ts with boxOf ts = B
    have htop_complete : ∀ kh (w : Fin N), strictSuccCard R w ≤ kh →
        ∀ ts : Finset Fml, boxOf (glS φ) ts = B → IsGrzType (glS φ) ts →
        holds R V (grzChiTop φ σ (grzChi φ σ) ts) w →
        ∃ rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame w,
          ∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ ts := by
      intro kh
      induction kh with
      | zero =>
        intro w hkh ts hBts hts htop
        unfold grzChiTop grzTopCore at htop
        simp only [holds_conj] at htop
        rcases htop with ⟨⟨hlit, hws⟩, _⟩
        apply grz_assemble_node φ σ hGrz V w ts hts hlit
        · intro v hRv hne
          have hlt := strictSuccCard_lt hGrz.2.1 hGrz.2.2 hRv hne; omega
        · intro b hbBS hbnotB hat
          rcases mem_boxSub_iff.mp hbBS with ⟨hbS, a, rfl⟩
          rw [grzWitStrictFml, holds_bigConj] at hws
          have hbaL : .box a ∈ glBSList φ := by rw [glBSList, Finset.mem_toList]; exact hbBS
          have h1 := hws (grzWitStrictForBox φ (grzChi φ σ) (boxOf (glS φ) ts) (.box a))
            (List.mem_map.mpr ⟨.box a, List.mem_filter.mpr ⟨hbaL, by simp [hbnotB, hat]⟩, rfl⟩)
          simp only [grzWitStrictForBox, holds_dia] at h1
          rcases h1 with ⟨v, hRv, hv⟩
          rw [holds_bigDisj] at hv
          rcases hv with ⟨f, hf, hfv⟩
          rcases List.mem_map.mp hf with ⟨t2, ht2, rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at ht2
          rcases hgt t2 (hBts ▸ ht2.2.1) ht2.1 v hfv with ⟨rp, hrp⟩
          refine ⟨v, t2, rp, hRv, ht2.2.1.subset, ?_, hrp⟩
          intro a' ha'; cases ha'; exact ht2.2.2
      | succ kh ihh =>
        intro w hkh ts hBts hts htop
        unfold grzChiTop grzTopCore at htop
        simp only [holds_conj] at htop
        rcases htop with ⟨⟨hlit, hws⟩, hbox⟩
        apply grz_assemble_node φ σ hGrz V w ts hts hlit
        · intro v hRv hne
          have hlt : strictSuccCard R v ≤ kh := by
            have := strictSuccCard_lt hGrz.2.1 hGrz.2.2 hRv hne; omega
          have hv := hbox v hRv
          rw [holds_disj] at hv
          rcases hv with hab | hcore
          · rw [grzAboveFml, holds_bigDisj] at hab
            rcases hab with ⟨f, hf, hfv⟩
            rcases List.mem_map.mp hf with ⟨t2, ht2, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at ht2
            rcases hgt t2 (hBts ▸ ht2.2) ht2.1 v hfv with ⟨rp, hrp⟩
            exact ⟨t2, rp, ht2.2.subset, hrp⟩
          · have hv_top : holds R V (grzChiTop φ σ (grzChi φ σ) ts) v := by
              unfold grzChiTop grzTopCore
              rw [holds_conj]
              exact ⟨hcore, fun u hvu => hbox u (hGrz.2.1 w v u hRv hvu)⟩
            rcases ihh v hlt ts hBts hts hv_top with ⟨rp, hrp⟩
            exact ⟨ts, rp, Finset.Subset.rfl, hrp⟩
        · intro b hbBS hbnotB hat
          rcases mem_boxSub_iff.mp hbBS with ⟨hbS, a, rfl⟩
          rw [grzWitStrictFml, holds_bigConj] at hws
          have hbaL : .box a ∈ glBSList φ := by rw [glBSList, Finset.mem_toList]; exact hbBS
          have h1 := hws (grzWitStrictForBox φ (grzChi φ σ) (boxOf (glS φ) ts) (.box a))
            (List.mem_map.mpr ⟨.box a, List.mem_filter.mpr ⟨hbaL, by simp [hbnotB, hat]⟩, rfl⟩)
          simp only [grzWitStrictForBox, holds_dia] at h1
          rcases h1 with ⟨v, hRv, hv⟩
          rw [holds_bigDisj] at hv
          rcases hv with ⟨f, hf, hfv⟩
          rcases List.mem_map.mp hf with ⟨t2, ht2, rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at ht2
          rcases hgt t2 (hBts ▸ ht2.2.1) ht2.1 v hfv with ⟨rp, hrp⟩
          refine ⟨v, t2, rp, hRv, ht2.2.1.subset, ?_, hrp⟩
          intro a' ha'; cases ha'; exact ht2.2.2
    -- Step B: completeness for grzChi for ANY t' with boxOf t' = B!
    have hmain : ∀ kh (w : Fin N), strictSuccCard R w ≤ kh →
        ∀ t' : Finset Fml, boxOf (glS φ) t' = B → IsGrzType (glS φ) t' →
        holds R V (grzChi φ σ t') w →
        ∃ rp : RootedPMorph N R V (fun p => p ∉ sig φ \ σ) GrzFrame w,
          ∀ γ ∈ glS φ, holds rp.pm.mod.R rp.pm.mod.V γ ⟨0, rp.hpos⟩ ↔ γ ∈ t' := by
      intro kh
      induction kh with
      | zero =>
        intro w hkh t' hBt' ht' hchi
        rw [grzChi_eq_build] at hchi; unfold grzBuildChi at hchi; simp only [holds_conj] at hchi
        rcases hchi with ⟨hlit, hwit, _⟩
        apply grz_assemble_node φ σ hGrz V w t' ht' hlit
        · intro v hRv hne
          have hlt := strictSuccCard_lt hGrz.2.1 hGrz.2.2 hRv hne; omega
        · intro b hbBS hbnotB hat
          rcases mem_boxSub_iff.mp hbBS with ⟨hbS, a, rfl⟩
          rw [grzWitFml, holds_bigConj] at hwit
          have hbaL : .box a ∈ glBSList φ := by rw [glBSList, Finset.mem_toList]; exact hbBS
          have h1 := hwit (grzWitForBox φ σ (grzChi φ σ) (boxOf (glS φ) t') (.box a))
            (List.mem_map.mpr ⟨.box a, List.mem_filter.mpr ⟨hbaL, by simp [hbnotB, hat]⟩, rfl⟩)
          simp only [grzWitForBox, holds_dia] at h1
          rcases h1 with ⟨v, hRv, hv⟩
          rw [holds_bigDisj] at hv
          rcases hv with ⟨f, hf, hfv⟩
          rw [List.mem_append] at hf
          rcases hf with hf1 | hf2
          · rcases List.mem_map.mp hf1 with ⟨t2, ht2, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at ht2
            rcases hgt t2 (hBt' ▸ ht2.2.1) ht2.1 v hfv with ⟨rp, hrp⟩
            refine ⟨v, t2, rp, hRv, ht2.2.1.subset, ?_, hrp⟩
            intro a' ha'; cases ha'; exact ht2.2.2
          · rcases List.mem_map.mp hf2 with ⟨ts, hts, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at hts
            rcases htop_complete (strictSuccCard R v) v (Nat.le_refl _) ts
              (hts.2.1.trans hBt') hts.1 hfv with ⟨rp, hrp⟩
            refine ⟨v, ts, rp, hRv, by rw [hts.2.1], ?_, hrp⟩
            intro a' ha'; cases ha'; exact hts.2.2
      | succ kh ihh =>
        intro w hkh t' hBt' ht' hchi
        rw [grzChi_eq_build] at hchi; unfold grzBuildChi at hchi; simp only [holds_conj] at hchi
        rcases hchi with ⟨hlit, hwit, hbox⟩
        apply grz_assemble_node φ σ hGrz V w t' ht' hlit
        · intro v hRv hne
          have hlt : strictSuccCard R v ≤ kh := by
            have := strictSuccCard_lt hGrz.2.1 hGrz.2.2 hRv hne; omega
          have hv := hbox v hRv
          rw [holds_disj] at hv
          rcases hv with hab | hsame
          · rw [grzAboveFml, holds_bigDisj] at hab
            rcases hab with ⟨f, hf, hfv⟩
            rcases List.mem_map.mp hf with ⟨t2, ht2, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at ht2
            rcases hgt t2 (hBt' ▸ ht2.2) ht2.1 v hfv with ⟨rp, hrp⟩
            exact ⟨t2, rp, ht2.2.subset, hrp⟩
          · unfold grzSameFml at hsame; rw [holds_bigDisj] at hsame
            rcases hsame with ⟨f, hf, hfv⟩
            rcases List.mem_map.mp hf with ⟨tv, htv, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at htv
            rw [holds_conj] at hfv
            have hv_chi : holds R V (grzChi φ σ tv) v := by
              rw [grzChi_eq_build]; unfold grzBuildChi; rw [htv.2]; simp only [holds_conj]
              exact ⟨hfv.1, hfv.2, fun u hvu => hbox u (hGrz.2.1 w v u hRv hvu)⟩
            rcases ihh v hlt tv (htv.2.trans hBt') htv.1 hv_chi with ⟨rp, hrp⟩
            exact ⟨tv, rp, by rw [htv.2], hrp⟩
        · intro b hbBS hbnotB hat
          rcases mem_boxSub_iff.mp hbBS with ⟨hbS, a, rfl⟩
          rw [grzWitFml, holds_bigConj] at hwit
          have hbaL : .box a ∈ glBSList φ := by rw [glBSList, Finset.mem_toList]; exact hbBS
          have h1 := hwit (grzWitForBox φ σ (grzChi φ σ) (boxOf (glS φ) t') (.box a))
            (List.mem_map.mpr ⟨.box a, List.mem_filter.mpr ⟨hbaL, by simp [hbnotB, hat]⟩, rfl⟩)
          simp only [grzWitForBox, holds_dia] at h1
          rcases h1 with ⟨v, hRv, hv⟩
          rw [holds_bigDisj] at hv
          rcases hv with ⟨f, hf, hfv⟩
          rw [List.mem_append] at hf
          rcases hf with hf1 | hf2
          · rcases List.mem_map.mp hf1 with ⟨t2, ht2, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at ht2
            rcases hgt t2 (hBt' ▸ ht2.2.1) ht2.1 v hfv with ⟨rp, hrp⟩
            refine ⟨v, t2, rp, hRv, ht2.2.1.subset, ?_, hrp⟩
            intro a' ha'; cases ha'; exact ht2.2.2
          · rcases List.mem_map.mp hf2 with ⟨ts, hts, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at hts
            rcases htop_complete (strictSuccCard R v) v (Nat.le_refl _) ts
              (hts.2.1.trans hBt') hts.1 hfv with ⟨rp, hrp⟩
            refine ⟨v, ts, rp, hRv, by rw [hts.2.1], ?_, hrp⟩
            intro a' ha'; cases ha'; exact hts.2.2
    intro w hchi
    exact hmain (strictSuccCard R w) w (Nat.le_refl _) t rfl ht hchi

lemma grz_complete :
    ∀ ψ : Fml, sig ψ ∩ sig φ ⊆ σ → ValidOn GrzFrame (.imp φ ψ) →
      ValidOn GrzFrame (.imp (grzInterpolant φ σ) ψ) := by
  intro ψ hsig hvalid N R hGrz V w hchi
  rw [grzInterpolant, holds_bigDisj] at hchi
  rcases hchi with ⟨f, hf, hfw⟩
  rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
  simp only [List.mem_filter, decide_eq_true_eq, mem_grzAllTypes_iff] at ht
  rcases grz_complete_aux φ σ hGrz V (glBS φ).card t (Nat.sub_le _ _) ht.1 w hfw with ⟨rp, hrp⟩
  have hφ' : holds rp.pm.mod.R rp.pm.mod.V φ ⟨0, rp.hpos⟩ :=
    (hrp φ (self_mem_subformulas φ)).mpr ht.2
  have hψ' : holds rp.pm.mod.R rp.pm.mod.V ψ ⟨0, rp.hpos⟩ :=
    hvalid rp.pm.mod.N rp.pm.mod.R rp.pm.hframe rp.pm.mod.V ⟨0, rp.hpos⟩ hφ'
  have hkeep : ∀ p ∈ sig ψ, p ∉ sig φ \ σ := by
    intro p hp hdiff; rw [Finset.mem_sdiff] at hdiff
    exact hdiff.2 (hsig (Finset.mem_inter.mpr ⟨hp, hdiff.1⟩))
  have hpm := pmorphism_holds rp.pm.hval rp.pm.hforth rp.pm.hback ψ hkeep ⟨0, rp.hpos⟩
  rw [rp.hroot] at hpm
  exact hpm.mp hψ'

lemma grz_dagSize_le : dagSize (grzInterpolant φ σ) ≤ 2 ^ (10 * (dagSize φ + 1) ^ 1) := by
  classical
  let m := dagSize φ
  have hsig_len : (glSigVars φ σ).length ≤ m := by
    rw [glSigVars, Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (sig_card_le_dagSize φ)
  have hBS_len : (glBSList φ).length ≤ m := by
    rw [glBSList, Finset.length_toList]; exact Finset.card_le_card (boxSub_subset _)
  have hT_len : (grzAllTypes φ).length ≤ 2 ^ m := length_grzAllTypes_le φ
  let Uvar : Finset Fml := insert .bot ((glSigVars φ σ).map Fml.var).toFinset
  have hUvar_card : Uvar.card ≤ m + 1 := by
    calc Uvar.card ≤ ((glSigVars φ σ).map Fml.var).toFinset.card + 1 := Finset.card_insert_le _ _
      _ ≤ ((glSigVars φ σ).map Fml.var).length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
      _ = (glSigVars φ σ).length + 1 := by simp
      _ ≤ m + 1 := Nat.add_le_add_right hsig_len 1
  let U0 : Finset Fml := poolFold (fun t => subformulas (litFml (glSigVars φ σ) t)) (grzAllTypes φ) Uvar
  have hU0_card : U0.card ≤ (m + 1) + 2 ^ m * (6 * m + 3) := by
    have h1 := card_poolFold_le (fun t => subformulas (litFml (glSigVars φ σ) t))
      (grzAllTypes φ) Uvar (6 * m + 3) (fun t _ => by
        have h := card_sub_litFml_sdiff (glSigVars φ σ) t Uvar
          (fun p hp => Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
          (Finset.mem_insert_self _ _)
        omega)
    calc U0.card ≤ Uvar.card + (grzAllTypes φ).length * (6 * m + 3) := h1
      _ ≤ (m + 1) + 2 ^ m * (6 * m + 3) := Nat.add_le_add hUvar_card (Nat.mul_le_mul_right _ hT_len)
  have hlit_sub : ∀ t ∈ grzAllTypes φ, subformulas (litFml (glSigVars φ σ) t) ⊆ U0 :=
    fun t ht => mem_poolFold_subset (fun t => subformulas (litFml (glSigVars φ σ) t)) (grzAllTypes φ) Uvar ht
  let allBs : List (Finset Fml) := (sublists (glBSList φ)).map List.toFinset
  have hallBs_len : allBs.length ≤ 2 ^ m := by
    calc allBs.length = (sublists (glBSList φ)).length := List.length_map _
      _ = 2 ^ (glBSList φ).length := length_sublists _
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hBS_len
  let levelBs (k : Nat) : List (Finset Fml) :=
    allBs.filter (fun B => decide ((glBS φ).card - B.card = k))
  let levelTypes (k : Nat) : List (Finset Fml) :=
    (grzAllTypes φ).filter (fun t => decide ((glBS φ).card - (boxOf (glS φ) t).card = k))
  let buildPool : Nat → Finset Fml :=
    Nat.rec U0 (fun k prevP =>
      let P1 := poolFold (fun B => subformulas (grzAboveFml φ (grzChiTable φ σ k) B)) (levelBs k) prevP
      let P2 := poolFold (fun ts => subformulas (grzChiTop φ σ (grzChiTable φ σ k) ts)) (levelTypes k) P1
      let P3 := poolFold (fun t => subformulas (conj (litFml (glSigVars φ σ) t)
        (grzWitFml φ σ (grzChiTable φ σ k) t))) (levelTypes k) P2
      let P4 := poolFold (fun B => subformulas (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B)
        (grzSameFml φ σ (grzChiTable φ σ k) B)))) (levelBs k) P3
      poolFold (fun t => subformulas (grzChiTable φ σ (k + 1) t)) (levelTypes k) P4)
  have hbuildPool_mono : ∀ k, buildPool k ⊆ buildPool (k + 1) := fun k =>
    (subset_poolFold_init _ _ _).trans ((subset_poolFold_init _ _ _).trans
      ((subset_poolFold_init _ _ _).trans ((subset_poolFold_init _ _ _).trans (subset_poolFold_init _ _ _))))
  have hU0_sub_pool : ∀ k, U0 ⊆ buildPool k := by
    intro k; induction k with | zero => exact Finset.Subset.rfl | succ k ih => exact ih.trans (hbuildPool_mono k)
  have hchi_in_pool : ∀ k, ∀ t ∈ grzAllTypes φ,
      (glBS φ).card - (boxOf (glS φ) t).card < k →
      subformulas (grzChiTable φ σ k t) ⊆ buildPool k := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro t ht hlt
      by_cases hlt' : (glBS φ).card - (boxOf (glS φ) t).card < k
      · simp only [grzChiTable, hlt', ite_true]
        exact (ih t ht hlt').trans (hbuildPool_mono k)
      · have heq : (glBS φ).card - (boxOf (glS φ) t).card = k := by omega
        exact mem_poolFold_subset (fun t => subformulas (grzChiTable φ σ (k + 1) t))
          (levelTypes k) _ (by simp [levelTypes, ht, heq])
  let DB1 : Nat := 3 * 2 ^ m + 1
  let DT2 : Nat := (m * (3 * 2 ^ m + 6) + 5 * m + 3) + 14
  let DT3 : Nat := (m * (6 * 2 ^ m + 6) + 5 * m + 3) + 5
  let DB4 : Nat := 3 * 2 ^ m + 5
  have hstep_card : ∀ k,
      (buildPool (k + 1)).card ≤ (buildPool k).card +
        (levelBs k).length * (DB1 + DB4) + (levelTypes k).length * (DT2 + DT3 + 10) := by
    intro k
    let prevP := buildPool k
    let P1 := poolFold (fun B => subformulas (grzAboveFml φ (grzChiTable φ σ k) B)) (levelBs k) prevP
    let P2 := poolFold (fun ts => subformulas (grzChiTop φ σ (grzChiTable φ σ k) ts)) (levelTypes k) P1
    let P3 := poolFold (fun t => subformulas (conj (litFml (glSigVars φ σ) t)
      (grzWitFml φ σ (grzChiTable φ σ k) t))) (levelTypes k) P2
    let P4 := poolFold (fun B => subformulas (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B)
      (grzSameFml φ σ (grzChiTable φ σ k) B)))) (levelBs k) P3
    have hsub_prev : ∀ B : Finset Fml, (glBS φ).card - B.card = k →
        ∀ t' ∈ grzAllTypes φ, B ⊂ boxOf (glS φ) t' →
        subformulas (grzChiTable φ σ k t') ⊆ prevP := by
      intro B hBk t' ht' hss
      have hclt : B.card < (boxOf (glS φ) t').card := Finset.card_lt_card hss
      have hcle : (boxOf (glS φ) t').card ≤ (glBS φ).card := Finset.card_le_card (boxOf_subset_boxSub _ _)
      exact hchi_in_pool k t' ht' (by omega)
    have hB_in_all : ∀ t : Finset Fml, boxOf (glS φ) t ∈ allBs := by
      intro t
      have hsub : boxOf (glS φ) t ⊆ (glBSList φ).toFinset := by
        intro x hx; rw [List.mem_toFinset, glBSList, Finset.mem_toList]
        exact boxOf_subset_boxSub _ _ hx
      rcases exists_sublist_toFinset (glBSList φ) (boxOf (glS φ) t) hsub with ⟨s, hs, hseq⟩
      exact List.mem_map.mpr ⟨s, hs, hseq⟩
    -- Step 1: P1
    have hP1 : P1.card ≤ prevP.card + (levelBs k).length * DB1 := by
      apply card_poolFold_le
      intro B hBk
      simp only [levelBs, List.mem_filter, decide_eq_true_eq] at hBk
      unfold grzAboveFml
      have h1 := card_sub_bigDisj_sdiff
        (((grzAllTypes φ).filter (fun t' => decide (B ⊂ boxOf (glS φ) t'))).map (grzChiTable φ σ k))
        prevP (fun f hf => by
          rcases List.mem_map.mp hf with ⟨t', ht', rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq] at ht'
          exact hsub_prev B hBk.2 t' ht'.1 ht'.2)
      have hlen : (List.map (grzChiTable φ σ k)
          (List.filter (fun t' => decide (B ⊂ boxOf (glS φ) t')) (grzAllTypes φ))).length ≤ 2 ^ m := by
        rw [List.length_map]; exact (List.length_filter_le _ _).trans hT_len
      dsimp only [DB1]; omega
    -- Step 2: P2 (grzChiTop)
    have hP2 : P2.card ≤ P1.card + (levelTypes k).length * DT2 := by
      apply card_poolFold_le
      intro ts htsL
      simp only [levelTypes, List.mem_filter, decide_eq_true_eq] at htsL
      rcases htsL with ⟨htsAll, htsEq⟩
      let B := boxOf (glS φ) ts
      have hPrev_P1 : prevP ⊆ P1 := subset_poolFold_init _ _ _
      have hAbove_P1 : subformulas (grzAboveFml φ (grzChiTable φ σ k) B) ⊆ P1 :=
        mem_poolFold_subset (fun B => subformulas (grzAboveFml φ (grzChiTable φ σ k) B))
          (levelBs k) prevP (by simp [levelBs, B, hB_in_all ts, htsEq])
      have hLit_P1 : subformulas (litFml (glSigVars φ σ) ts) ⊆ P1 :=
        (hlit_sub ts htsAll).trans ((hU0_sub_pool k).trans hPrev_P1)
      -- Bound grzWitStrictFml \ P1
      let wsItems := ((glBSList φ).filter (fun b =>
        decide (b ∉ B ∧ match b with | .box a => a ∈ ts | _ => False))).map
        (grzWitStrictForBox φ (grzChiTable φ σ k) B)
      have hws_len : wsItems.length ≤ m := by
        simp only [wsItems, List.length_map]; exact (List.length_filter_le _ _).trans hBS_len
      let Uw := poolFold subformulas wsItems P1
      have hUw_card : (Uw \ P1).card ≤ m * (3 * 2 ^ m + 6) := by
        have hfold := card_poolFold_le subformulas wsItems P1 (3 * 2 ^ m + 6) (fun f hf => by
          rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
          cases b with
          | box a =>
            simp only [grzWitStrictForBox]
            let disjs := ((grzAllTypes φ).filter (fun t' =>
              decide (B ⊂ boxOf (glS φ) t' ∧ a ∉ t'))).map (grzChiTable φ σ k)
            have hd := card_sub_dia_sdiff (bigDisj disjs) P1
            have hbd := card_sub_bigDisj_sdiff disjs P1 (fun g hg => by
              rcases List.mem_map.mp hg with ⟨t', ht', rfl⟩
              simp only [List.mem_filter, decide_eq_true_eq] at ht'
              exact (hsub_prev B htsEq t' ht'.1 ht'.2.1).trans hPrev_P1)
            have hlen : disjs.length ≤ 2 ^ m := by
              simp only [disjs, List.length_map]; exact (List.length_filter_le _ _).trans hT_len
            change (subformulas (dia (bigDisj disjs)) \ P1).card ≤ 3 * 2 ^ m + 6
            omega
          | var _ => have := card_sub_top_sdiff P1; simp only [grzWitStrictForBox]; omega
          | bot => have := card_sub_top_sdiff P1; simp only [grzWitStrictForBox]; omega
          | imp _ _ => have := card_sub_top_sdiff P1; simp only [grzWitStrictForBox]; omega)
        have hsdiff_card : (Uw \ P1).card + P1.card = Uw.card :=
          Finset.card_sdiff_add_card_eq_card (subset_poolFold_init _ _ _)
        change Uw.card ≤ P1.card + wsItems.length * (3 * 2 ^ m + 6) at hfold
        have hmul := Nat.mul_le_mul_right (3 * 2 ^ m + 6) hws_len
        omega
      have hws_sdiff : (subformulas (grzWitStrictFml φ (grzChiTable φ σ k) ts) \ P1).card ≤
          m * (3 * 2 ^ m + 6) + 5 * m + 3 := by
        have hconj := card_sub_bigConj_sdiff wsItems Uw (fun f hf => mem_poolFold_subset _ _ _ hf)
        change (subformulas (grzWitStrictFml φ (grzChiTable φ σ k) ts) \ Uw).card ≤
          5 * wsItems.length + 3 at hconj
        have hsub : subformulas (grzWitStrictFml φ (grzChiTable φ σ k) ts) \ P1 ⊆
            (subformulas (grzWitStrictFml φ (grzChiTable φ σ k) ts) \ Uw) ∪ (Uw \ P1) := by
          intro x hx; simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hxU : x ∈ Uw
          · exact Or.inr ⟨hxU, hx.2⟩
          · exact Or.inl ⟨hx.1, hxU⟩
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      -- Now core = conj lit ws, chiTop = conj core (.box (disj above core))
      -- Bound chiTop \ P1 via core \ P1 ≤ ws \ P1 + 5, then chiTop \ (P1 ∪ sub core) ≤ 9
      let core := grzTopCore φ σ (grzChiTable φ σ k) ts
      have hcore_sdiff : (subformulas core \ P1).card ≤ m * (3 * 2 ^ m + 6) + 5 * m + 8 := by
        have hc := card_sub_conj_sdiff (litFml (glSigVars φ σ) ts)
          (grzWitStrictFml φ (grzChiTable φ σ k) ts) P1
        change (subformulas core \ P1).card ≤ _ at hc
        have hl0 : (subformulas (litFml (glSigVars φ σ) ts) \ P1).card = 0 :=
          card_sdiff_eq_zero_of_subset hLit_P1
        omega
      let Ucore := P1 ∪ subformulas core
      have htop_over : (subformulas (grzChiTop φ σ (grzChiTable φ σ k) ts) \ Ucore).card ≤ 9 := by
        unfold grzChiTop; dsimp only
        have hc := card_sub_conj_sdiff core (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B) core)) Ucore
        have hb := card_sub_box_sdiff (disj (grzAboveFml φ (grzChiTable φ σ k) B) core) Ucore
        have hd := card_sub_disj_sdiff (grzAboveFml φ (grzChiTable φ σ k) B) core Ucore
        have hcore0 : (subformulas core \ Ucore).card = 0 :=
          card_sdiff_eq_zero_of_subset Finset.subset_union_right
        have hab0 : (subformulas (grzAboveFml φ (grzChiTable φ σ k) B) \ Ucore).card = 0 :=
          card_sdiff_eq_zero_of_subset (hAbove_P1.trans Finset.subset_union_left)
        change (subformulas (conj core (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B) core))) \ Ucore).card ≤ 9
        omega
      have hsub : subformulas (grzChiTop φ σ (grzChiTable φ σ k) ts) \ P1 ⊆
          (subformulas (grzChiTop φ σ (grzChiTable φ σ k) ts) \ Ucore) ∪ (subformulas core \ P1) := by
        intro x hx; simp only [Ucore, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
        by_cases hxc : x ∈ subformulas core
        · exact Or.inr ⟨hxc, hx.2⟩
        · exact Or.inl ⟨hx.1, fun h => h.elim hx.2 hxc⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      dsimp only [DT2]; omega
    -- Step 3: P3 (conj (lit t) (grzWitFml t))
    have hP3 : P3.card ≤ P2.card + (levelTypes k).length * DT3 := by
      apply card_poolFold_le
      intro t htL
      simp only [levelTypes, List.mem_filter, decide_eq_true_eq] at htL
      rcases htL with ⟨htAll, htEq⟩
      let B := boxOf (glS φ) t
      have hPrev_P2 : prevP ⊆ P2 := (subset_poolFold_init _ _ _).trans (subset_poolFold_init _ _ _)
      have hLit_P2 : subformulas (litFml (glSigVars φ σ) t) ⊆ P2 :=
        (hlit_sub t htAll).trans ((hU0_sub_pool k).trans hPrev_P2)
      let wItems := ((glBSList φ).filter (fun b =>
        decide (b ∉ B ∧ match b with | .box a => a ∈ t | _ => False))).map
        (grzWitForBox φ σ (grzChiTable φ σ k) B)
      have hw_len : wItems.length ≤ m := by
        simp only [wItems, List.length_map]; exact (List.length_filter_le _ _).trans hBS_len
      let Uw := poolFold subformulas wItems P2
      have hUw_card : (Uw \ P2).card ≤ m * (6 * 2 ^ m + 6) := by
        have hfold := card_poolFold_le subformulas wItems P2 (6 * 2 ^ m + 6) (fun f hf => by
          rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
          cases b with
          | box a =>
            simp only [grzWitForBox]
            let l1 := ((grzAllTypes φ).filter (fun t' =>
              decide (B ⊂ boxOf (glS φ) t' ∧ a ∉ t'))).map (grzChiTable φ σ k)
            let l2 := ((grzAllTypes φ).filter (fun ts =>
              decide (boxOf (glS φ) ts = B ∧ a ∉ ts))).map (grzChiTop φ σ (grzChiTable φ σ k))
            have hd := card_sub_dia_sdiff (bigDisj (l1 ++ l2)) P2
            have hbd := card_sub_bigDisj_sdiff (l1 ++ l2) P2 (fun g hg => by
              rw [List.mem_append] at hg
              rcases hg with hg1 | hg2
              · rcases List.mem_map.mp hg1 with ⟨t', ht', rfl⟩
                simp only [List.mem_filter, decide_eq_true_eq] at ht'
                exact (hsub_prev B htEq t' ht'.1 ht'.2.1).trans hPrev_P2
              · rcases List.mem_map.mp hg2 with ⟨ts, hts, rfl⟩
                simp only [List.mem_filter, decide_eq_true_eq] at hts
                have htsLk : ts ∈ levelTypes k := by simp [levelTypes, hts.1, hts.2.1, B, htEq]
                exact mem_poolFold_subset (fun ts => subformulas (grzChiTop φ σ (grzChiTable φ σ k) ts))
                  (levelTypes k) P1 htsLk)
            have hlen1 : l1.length ≤ 2 ^ m := by
              simp only [l1, List.length_map]; exact (List.length_filter_le _ _).trans hT_len
            have hlen2 : l2.length ≤ 2 ^ m := by
              simp only [l2, List.length_map]; exact (List.length_filter_le _ _).trans hT_len
            rw [List.length_append] at hbd
            change (subformulas (dia (bigDisj (l1 ++ l2))) \ P2).card ≤ 6 * 2 ^ m + 6
            omega
          | var _ => have := card_sub_top_sdiff P2; simp only [grzWitForBox]; omega
          | bot => have := card_sub_top_sdiff P2; simp only [grzWitForBox]; omega
          | imp _ _ => have := card_sub_top_sdiff P2; simp only [grzWitForBox]; omega)
        have hsdiff_card : (Uw \ P2).card + P2.card = Uw.card :=
          Finset.card_sdiff_add_card_eq_card (subset_poolFold_init _ _ _)
        change Uw.card ≤ P2.card + wItems.length * (6 * 2 ^ m + 6) at hfold
        have hmul := Nat.mul_le_mul_right (6 * 2 ^ m + 6) hw_len
        omega
      have hw_sdiff : (subformulas (grzWitFml φ σ (grzChiTable φ σ k) t) \ P2).card ≤
          m * (6 * 2 ^ m + 6) + 5 * m + 3 := by
        have hconj := card_sub_bigConj_sdiff wItems Uw (fun f hf => mem_poolFold_subset _ _ _ hf)
        change (subformulas (grzWitFml φ σ (grzChiTable φ σ k) t) \ Uw).card ≤
          5 * wItems.length + 3 at hconj
        have hsub : subformulas (grzWitFml φ σ (grzChiTable φ σ k) t) \ P2 ⊆
            (subformulas (grzWitFml φ σ (grzChiTable φ σ k) t) \ Uw) ∪ (Uw \ P2) := by
          intro x hx; simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hxU : x ∈ Uw
          · exact Or.inr ⟨hxU, hx.2⟩
          · exact Or.inl ⟨hx.1, hxU⟩
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      have hcj := card_sub_conj_sdiff (litFml (glSigVars φ σ) t)
        (grzWitFml φ σ (grzChiTable φ σ k) t) P2
      have hl0 : (subformulas (litFml (glSigVars φ σ) t) \ P2).card = 0 :=
        card_sdiff_eq_zero_of_subset hLit_P2
      dsimp only [DT3]; omega
    -- Step 4: P4 (.box (disj (grzAbove B) (grzSame B)))
    have hP4 : P4.card ≤ P3.card + (levelBs k).length * DB4 := by
      apply card_poolFold_le
      intro B hBk
      simp only [levelBs, List.mem_filter, decide_eq_true_eq] at hBk
      have hAbove_P3 : subformulas (grzAboveFml φ (grzChiTable φ σ k) B) ⊆ P3 :=
        (mem_poolFold_subset (fun B => subformulas (grzAboveFml φ (grzChiTable φ σ k) B))
          (levelBs k) prevP (by simp [levelBs, hBk.1, hBk.2])).trans
          ((subset_poolFold_init _ _ P1).trans (subset_poolFold_init _ _ P2))
      have hSame_sdiff : (subformulas (grzSameFml φ σ (grzChiTable φ σ k) B) \ P3).card ≤ 3 * 2 ^ m + 1 := by
        unfold grzSameFml
        have h1 := card_sub_bigDisj_sdiff
          (((grzAllTypes φ).filter (fun t' => decide (boxOf (glS φ) t' = B))).map
            (fun t' => conj (litFml (glSigVars φ σ) t') (grzWitFml φ σ (grzChiTable φ σ k) t')))
          P3 (fun f hf => by
            rcases List.mem_map.mp hf with ⟨t', ht', rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq] at ht'
            have ht'Lk : t' ∈ levelTypes k := by simp [levelTypes, ht'.1, ht'.2, hBk.2]
            exact mem_poolFold_subset
              (fun t => subformulas (conj (litFml (glSigVars φ σ) t) (grzWitFml φ σ (grzChiTable φ σ k) t)))
              (levelTypes k) P2 ht'Lk)
        have hlen : (List.map (fun t' => conj (litFml (glSigVars φ σ) t')
            (grzWitFml φ σ (grzChiTable φ σ k) t'))
            (List.filter (fun t' => decide (boxOf (glS φ) t' = B)) (grzAllTypes φ))).length ≤ 2 ^ m := by
          rw [List.length_map]; exact (List.length_filter_le _ _).trans hT_len
        omega
      have hb := card_sub_box_sdiff (disj (grzAboveFml φ (grzChiTable φ σ k) B)
        (grzSameFml φ σ (grzChiTable φ σ k) B)) P3
      have hd := card_sub_disj_sdiff (grzAboveFml φ (grzChiTable φ σ k) B)
        (grzSameFml φ σ (grzChiTable φ σ k) B) P3
      have ha0 : (subformulas (grzAboveFml φ (grzChiTable φ σ k) B) \ P3).card = 0 :=
        card_sdiff_eq_zero_of_subset hAbove_P3
      dsimp only [DB4]; omega
    -- Step 5: grzChiTable (k + 1) t
    have hP5 : (poolFold (fun t => subformulas (grzChiTable φ σ (k + 1) t)) (levelTypes k) P4).card ≤
        P4.card + (levelTypes k).length * 10 := by
      apply card_poolFold_le
      intro t htL
      simp only [levelTypes, List.mem_filter, decide_eq_true_eq] at htL
      rcases htL with ⟨htAll, htEq⟩
      have hnotlt : ¬ ((glBS φ).card - (boxOf (glS φ) t).card < k) := by omega
      simp only [grzChiTable, hnotlt, ite_false]
      unfold grzBuildChi
      let B := boxOf (glS φ) t
      have hP3_P4 : P3 ⊆ P4 := subset_poolFold_init _ _ _
      have hLit0 : (subformulas (litFml (glSigVars φ σ) t) \ P4).card = 0 :=
        card_sdiff_eq_zero_of_subset ((hlit_sub t htAll).trans
          ((hU0_sub_pool k).trans ((subset_poolFold_init _ _ _).trans
            ((subset_poolFold_init _ _ _).trans ((subset_poolFold_init _ _ _).trans hP3_P4)))))
      have hWit_in_P3 : subformulas (grzWitFml φ σ (grzChiTable φ σ k) t) ⊆ P3 := by
        have hcj_sub : subformulas (conj (litFml (glSigVars φ σ) t)
            (grzWitFml φ σ (grzChiTable φ σ k) t)) ⊆ P3 :=
          mem_poolFold_subset
            (fun t => subformulas (conj (litFml (glSigVars φ σ) t) (grzWitFml φ σ (grzChiTable φ σ k) t)))
            (levelTypes k) P2 (by simp [levelTypes, htAll, htEq])
        have hmem : grzWitFml φ σ (grzChiTable φ σ k) t ∈
            subformulas (conj (litFml (glSigVars φ σ) t) (grzWitFml φ σ (grzChiTable φ σ k) t)) := by
          simp [conj, neg, subformulas, self_mem_subformulas]
        exact (subformulas_subset_of_mem hmem).trans hcj_sub
      have hWit0 : (subformulas (grzWitFml φ σ (grzChiTable φ σ k) t) \ P4).card = 0 :=
        card_sdiff_eq_zero_of_subset (hWit_in_P3.trans hP3_P4)
      have hBox0 : (subformulas (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B)
          (grzSameFml φ σ (grzChiTable φ σ k) B))) \ P4).card = 0 :=
        card_sdiff_eq_zero_of_subset (mem_poolFold_subset
          (fun B => subformulas (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B)
            (grzSameFml φ σ (grzChiTable φ σ k) B))))
          (levelBs k) P3 (by simp [levelBs, B, hB_in_all t, htEq]))
      have hc1 := card_sub_conj_sdiff (litFml (glSigVars φ σ) t)
        (conj (grzWitFml φ σ (grzChiTable φ σ k) t)
          (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B) (grzSameFml φ σ (grzChiTable φ σ k) B)))) P4
      have hc2 := card_sub_conj_sdiff (grzWitFml φ σ (grzChiTable φ σ k) t)
        (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B) (grzSameFml φ σ (grzChiTable φ σ k) B))) P4
      change (subformulas (conj (litFml (glSigVars φ σ) t)
        (conj (grzWitFml φ σ (grzChiTable φ σ k) t)
          (.box (disj (grzAboveFml φ (grzChiTable φ σ k) B) (grzSameFml φ σ (grzChiTable φ σ k) B))))) \ P4).card ≤ 10
      omega
    have hmulB : (levelBs k).length * DB1 + (levelBs k).length * DB4 =
        (levelBs k).length * (DB1 + DB4) := (Nat.mul_add _ _ _).symm
    have hmulT : (levelTypes k).length * DT2 + (levelTypes k).length * DT3 + (levelTypes k).length * 10 =
        (levelTypes k).length * (DT2 + DT3 + 10) := by
      calc (levelTypes k).length * DT2 + (levelTypes k).length * DT3 + (levelTypes k).length * 10
          = (levelTypes k).length * (DT2 + DT3) + (levelTypes k).length * 10 := by rw [← Nat.mul_add]
        _ = (levelTypes k).length * (DT2 + DT3 + 10) := (Nat.mul_add _ _ _).symm
    change (poolFold (fun t => subformulas (grzChiTable φ σ (k + 1) t)) (levelTypes k) P4).card ≤
      prevP.card + (levelBs k).length * (DB1 + DB4) + (levelTypes k).length * (DT2 + DT3 + 10)
    omega
  have hpool_bound : ∀ n,
      (buildPool n).card ≤ U0.card +
        (List.range n).foldl (fun acc k => acc + (levelBs k).length) 0 * (DB1 + DB4) +
        (List.range n).foldl (fun acc k => acc + (levelTypes k).length) 0 * (DT2 + DT3 + 10) := by
    intro n
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
    | succ n ih =>
      have hs := hstep_card n
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Nat.add_mul]
      omega
  let K := (glBS φ).card + 1
  have hBsum := sum_filter_range allBs (fun B => (glBS φ).card - B.card) K (fun _ _ => by omega)
  have hTsum := sum_filter_range (grzAllTypes φ) (fun t => (glBS φ).card - (boxOf (glS φ) t).card) K (fun _ _ => by omega)
  have hPK_card : (buildPool K).card ≤ U0.card + 2 ^ m * (DB1 + DB4) + 2 ^ m * (DT2 + DT3 + 10) := by
    have h1 := hpool_bound K
    change (buildPool K).card ≤ U0.card +
      (List.range K).foldl (fun acc k => acc + (allBs.filter (fun B => decide ((glBS φ).card - B.card = k))).length) 0 * (DB1 + DB4) +
      (List.range K).foldl (fun acc k => acc + ((grzAllTypes φ).filter (fun t => decide ((glBS φ).card - (boxOf (glS φ) t).card = k))).length) 0 * (DT2 + DT3 + 10) at h1
    rw [hBsum, hTsum] at h1
    have h2 := Nat.mul_le_mul_right (DB1 + DB4) hallBs_len
    have h3 := Nat.mul_le_mul_right (DT2 + DT3 + 10) hT_len
    omega
  have hres_sdiff : (subformulas (grzInterpolant φ σ) \ buildPool K).card ≤ 3 * 2 ^ m + 1 := by
    unfold grzInterpolant
    have h1 := card_sub_bigDisj_sdiff
      (((grzAllTypes φ).filter (fun t => decide (φ ∈ t))).map (grzChi φ σ)) (buildPool K)
      (fun f hf => by
        rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq] at ht
        exact hchi_in_pool K t ht.1 (by omega))
    have hlen : (List.map (grzChi φ σ)
        (List.filter (fun t => decide (φ ∈ t)) (grzAllTypes φ))).length ≤ 2 ^ m := by
      rw [List.length_map]; exact (List.length_filter_le _ _).trans hT_len
    omega
  have hfinal_num : dagSize (grzInterpolant φ σ) ≤
      (m + 1) + 2 ^ m * (6 * m + 3) + 2 ^ m * (DB1 + DB4) + 2 ^ m * (DT2 + DT3 + 10) + (3 * 2 ^ m + 1) := by
    have h1 := card_sub_le_union_sdiff (grzInterpolant φ σ) (buildPool K)
    omega
  have hm_le_pow : m + 1 ≤ 2 ^ m := by
    clear * -
    induction m with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
  have hpow2 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have hc2 : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_right _ hpow2
  have hc3 : 2 ^ m * 2 ^ m ≤ 2 ^ m * (2 ^ m * 2 ^ m) := Nat.le_mul_of_pos_left _ hpow2
  have hDT_le : DT2 + DT3 + 10 ≤ 66 * (2 ^ m * 2 ^ m) := by
    dsimp only [DT2, DT3]
    have h1 : m * (3 * 2 ^ m + 6) ≤ 9 * (2 ^ m * 2 ^ m) := by
      calc m * (3 * 2 ^ m + 6) ≤ 2 ^ m * (9 * 2 ^ m) := Nat.mul_le_mul (by omega) (by omega)
        _ = 9 * (2 ^ m * 2 ^ m) := by rw [Nat.mul_left_comm]
    have h2 : m * (6 * 2 ^ m + 6) ≤ 12 * (2 ^ m * 2 ^ m) := by
      calc m * (6 * 2 ^ m + 6) ≤ 2 ^ m * (12 * 2 ^ m) := Nat.mul_le_mul (by omega) (by omega)
        _ = 12 * (2 ^ m * 2 ^ m) := by rw [Nat.mul_left_comm]
    have h3 : 10 * m + 35 ≤ 45 * (2 ^ m * 2 ^ m) := by omega
    omega
  have h1 : (m + 1) + 2 ^ m * (6 * m + 3) + 2 ^ m * (DB1 + DB4) +
      2 ^ m * (DT2 + DT3 + 10) + (3 * 2 ^ m + 1) ≤ 128 * (2 ^ m * (2 ^ m * 2 ^ m)) := by
    have ha : 2 ^ m * (6 * m + 3) ≤ 9 * (2 ^ m * 2 ^ m) := by
      calc 2 ^ m * (6 * m + 3) ≤ 2 ^ m * (9 * 2 ^ m) := Nat.mul_le_mul_left _ (by omega)
        _ = 9 * (2 ^ m * 2 ^ m) := by rw [Nat.mul_left_comm]
    have hB : 2 ^ m * (DB1 + DB4) ≤ 12 * (2 ^ m * 2 ^ m) := by
      dsimp only [DB1, DB4]
      calc 2 ^ m * (3 * 2 ^ m + 1 + (3 * 2 ^ m + 5)) ≤ 2 ^ m * (12 * 2 ^ m) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 12 * (2 ^ m * 2 ^ m) := by rw [Nat.mul_left_comm]
    have hT : 2 ^ m * (DT2 + DT3 + 10) ≤ 66 * (2 ^ m * (2 ^ m * 2 ^ m)) := by
      calc 2 ^ m * (DT2 + DT3 + 10) ≤ 2 ^ m * (66 * (2 ^ m * 2 ^ m)) := Nat.mul_le_mul_left _ hDT_le
        _ = 66 * (2 ^ m * (2 ^ m * 2 ^ m)) := by rw [Nat.mul_left_comm]
    omega
  exact hfinal_num.trans (h1.trans (pow_three_mul_two m))

theorem goalGrz : GoalGrz := by
  refine ⟨10, 1, fun φ σ => ⟨grzInterpolant φ σ,
    ⟨sig_grzInterpolant_subset φ σ, grz_sound φ σ, grz_complete φ σ⟩,
    grz_dagSize_le φ σ⟩⟩

end GrzProof

end CS_F_LOG_0122_Proof

theorem BR.solution : Boundless.Problems.Curated.UniformInterpolantSizeGlGrz.Goal :=
  ⟨CS_F_LOG_0122_Proof.goalGL, CS_F_LOG_0122_Proof.goalGrz⟩
