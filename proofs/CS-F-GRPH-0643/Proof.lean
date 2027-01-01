import Boundless.Problems.Curated.ExistenceOfAGraphClassWithLogarithmicUpper
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

-- === Core.lean ===
namespace DriveCurated.Batch259.TC1295
open Finset
open scoped BigOperators
noncomputable section
open scoped Classical
abbrev Pair (n : Nat) := Fin n × Fin n
def ends {n : Nat} (e : Pair n) : Finset (Fin n) := {e.1,e.2}
def Canon {n : Nat} (e : Pair n) : Prop := e.1 < e.2
def Matching {n : Nat} (A : Finset (Pair n)) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint (ends e) (ends f)
def signatureEq {n : Nat} (D : Graph n) (S : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∀ v ∈ S, D v a = D v b
def bad {n : Nat} (D : Graph n) (S : Finset (Fin n)) : Finset (Pair n) :=
  univ.filter (fun e => e.1 < e.2 ∧ e.1 ∉ S ∧ e.2 ∉ S ∧ signatureEq D S e.1 e.2)
def hit {n : Nat} (D : Graph n) (v : Fin n) (e : Pair n) : Prop :=
  v = e.1 ∨ v = e.2 ∨ D v e.1 ≠ D v e.2
def hits {n : Nat} (D : Graph n) (P : Finset (Pair n)) (v : Fin n) : Nat :=
  (P.filter (hit D v)).card
def incident {n : Nat} (P : Finset (Pair n)) (v : Fin n) : Finset (Pair n) :=
  P.filter (fun e => v ∈ ends e)
def one4 (a b c d : Bool) : Prop :=
  (if a then 1 else 0) + (if b then 1 else 0) +
  (if c then 1 else 0) + (if d then 1 else 0) = (1 : Nat)
def good {n : Nat} (G : Graph n) (e f : Pair n) : Prop :=
  Disjoint (ends e) (ends f) ∧
    one4 (G e.1 f.1) (G e.1 f.2) (G e.2 f.1) (G e.2 f.2)
def gc {n : Nat} (G : Graph n) (A B : Finset (Pair n)) : Nat :=
  ((A ×ˢ B).filter (fun p : Pair n × Pair n => good G p.1 p.2)).card

theorem mem_bad_iff {n} {D : Graph n} {S : Finset (Fin n)} {e : Pair n} :
    e ∈ bad D S ↔ e.1 < e.2 ∧ e.1 ∉ S ∧ e.2 ∉ S ∧ signatureEq D S e.1 e.2 := by
  simp [bad]
theorem bad_insert {n} (D : Graph n) (S : Finset (Fin n)) (v : Fin n) :
    bad D (insert v S) = (bad D S).filter (fun e => ¬ hit D v e) := by
  ext e
  simp only [mem_bad_iff, mem_insert, not_or, signatureEq, forall_eq_or_imp, mem_filter, hit]
  constructor
  · rintro ⟨h1, ⟨hv1, hs1⟩, ⟨hv2, hs2⟩, hq, hs⟩
    exact ⟨⟨h1, hs1, hs2, hs⟩, by grind⟩
  · rintro ⟨⟨h1, hs1, hs2, hs⟩, h⟩
    exact ⟨h1, ⟨by grind, hs1⟩, ⟨by grind, hs2⟩, by grind, hs⟩
theorem bad_card_insert {n} (D : Graph n) (S : Finset (Fin n)) (v : Fin n) :
    (bad D (insert v S)).card + hits D (bad D S) v = (bad D S).card := by
  rw [bad_insert, hits]
  rw [Nat.add_comm]; exact Finset.card_filter_add_card_filter_not _
theorem bad_canon {n} {D : Graph n} {S : Finset (Fin n)} {e : Pair n}
    (he : e ∈ bad D S) : Canon e := (mem_bad_iff.mp he).1
theorem matching_mono {n} {A B : Finset (Pair n)} (h : A ⊆ B) (hm : Matching B) :
    Matching A := fun e he f hf hne => hm e (h he) f (h hf) hne
theorem hit_mono {n} (D : Graph n) {P Q : Finset (Pair n)} (h : P ⊆ Q) (v : Fin n) :
    hits D P v ≤ hits D Q v :=
  card_le_card (filter_subset_filter _ h)
theorem hit_pos_not_mem {n} {D : Graph n} {S : Finset (Fin n)} {v : Fin n}
    (hp : 0 < hits D (bad D S) v) : v ∉ S := by
  intro hv
  rcases card_pos.mp hp with ⟨e, he⟩
  obtain ⟨hb, hh⟩ := mem_filter.mp he
  obtain ⟨_, h1,h2,hq⟩ := mem_bad_iff.mp hb
  rcases hh with h|h|h
  · exact h1 (h ▸ hv)
  · exact h2 (h ▸ hv)
  · exact h (hq _ hv)

theorem good_hit {n} (G D : Graph n) (hG : Simple G) (hD : IsOrientation G D)
    {e f : Pair n} (h : good G e f) :
    hit D e.1 f ∨ hit D e.2 f ∨ hit D f.1 e ∨ hit D f.2 e := by
  have hg := h.2
  have o (a b : Fin n) (h : G a b = true) := hD.2.1 _ _ h
  have z (a b : Fin n) (h : G a b = false) : D a b = false ∧ D b a = false := by
    refine ⟨hD.2.2 _ _ h, hD.2.2 _ _ ?_⟩
    rw [hG.2]; exact h
  cases h00 : G e.1 f.1 <;> cases h01 : G e.1 f.2 <;>
    cases h10 : G e.2 f.1 <;> cases h11 : G e.2 f.2 <;>
    simp [one4,h00,h01,h10,h11] at hg
  all_goals
    simp only [hit]
    first
    | have a := o _ _ h00; have b := z _ _ h01; have c := z _ _ h10; grind
    | have a := o _ _ h01; have b := z _ _ h00; have c := z _ _ h11; grind
    | have a := o _ _ h10; have b := z _ _ h11; have c := z _ _ h00; grind
    | have a := o _ _ h11; have b := z _ _ h10; have c := z _ _ h01; grind

theorem gc_mono {n} (G : Graph n) {A B P Q : Finset (Pair n)}
    (hA : A ⊆ P) (hB : B ⊆ Q) : gc G A B ≤ gc G P Q :=
  card_le_card (filter_subset_filter _ (product_subset_product hA hB))
theorem gc_union_left {n} (G : Graph n) (A B Q : Finset (Pair n)) (hd : Disjoint A B) :
    gc G (A ∪ B) Q = gc G A Q + gc G B Q := by
  unfold gc
  rw [union_product, filter_union, card_union_of_disjoint]
  exact (disjoint_product.mpr (Or.inl hd)).mono (filter_subset _ _) (filter_subset _ _)
theorem gc_union_right {n} (G : Graph n) (A B Q : Finset (Pair n)) (hd : Disjoint A B) :
    gc G Q (A ∪ B) = gc G Q A + gc G Q B := by
  unfold gc
  rw [product_union, filter_union, card_union_of_disjoint]
  exact (disjoint_product.mpr (Or.inr hd)).mono (filter_subset _ _) (filter_subset _ _)

/-- Number of ordered edge-pairs distinguished by the first endpoint. -/
def hc {n} (D : Graph n) (P : Finset (Pair n)) (i : Bool) : Finset (Pair n × Pair n) :=
  (P ×ˢ P).filter (fun p => hit D (if i then p.1.2 else p.1.1) p.2)
theorem hc_card {n} (D : Graph n) (P : Finset (Pair n)) (i : Bool) :
    (hc D P i).card = ∑ e ∈ P, hits D P (if i then e.2 else e.1) := by
  classical
  simp only [hc, hits]
  -- Fiber-wise product counting
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro e he
  rw [card_filter]
theorem gc_bound_hits {n} (G D : Graph n) (hG : Simple G) (hD : IsOrientation G D)
    (P : Finset (Pair n)) (L : Nat) (hL : ∀ v, hits D P v ≤ L) :
    gc G P P ≤ 4 * P.card * L := by
  classical
  let sw : (Pair n × Pair n) ↪ (Pair n × Pair n) := (Equiv.prodComm _ _).toEmbedding
  let U := hc D P false ∪ hc D P true
  have hsub : ((P ×ˢ P).filter (fun p => good G p.1 p.2)) ⊆ U ∪ U.map sw := by
    intro p hp
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    have hh := good_hit G D hG hD hg
    rcases hh with h|h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
    · apply mem_union_right
      apply mem_map.mpr
      exact ⟨(p.2,p.1), mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩, h⟩), rfl⟩
    · apply mem_union_right
      apply mem_map.mpr
      exact ⟨(p.2,p.1), mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩, h⟩), rfl⟩
  have h1 (i : Bool) : (hc D P i).card ≤ P.card * L := by
    rw [hc_card]
    calc
      _ ≤ ∑ _e ∈ P, L := sum_le_sum (fun e _ => hL _)
      _ = _ := by simp [Nat.mul_comm]
  have hh : U.card ≤ 2 * P.card * L := by
    have h := card_union_le (hc D P false) (hc D P true)
    dsimp [U]
    nlinarith [h1 false, h1 true]
  calc
    gc G P P ≤ (U ∪ U.map sw).card := card_le_card hsub
    _ ≤ U.card + (U.map sw).card := card_union_le _ _
    _ = 2 * U.card := by rw [card_map]; omega
    _ ≤ 4 * P.card * L := by nlinarith

end
end DriveCurated.Batch259.TC1295


-- === Packing.lean ===
namespace DriveCurated.Batch259.TC1295
open Finset
open scoped BigOperators Classical
noncomputable section

theorem max_matching {n} (P : Finset (Pair n)) :
    ∃ M ⊆ P, Matching M ∧
      ∀ e ∈ P, ∃ f ∈ M, ¬ Disjoint (ends e) (ends f) := by
  let F := P.powerset.filter Matching
  have hF : F.Nonempty := ⟨∅, by simp [F, Matching]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hsub, hm⟩ := mem_filter.mp hM
  have hs := mem_powerset.mp hsub
  refine ⟨M, hs, hm, ?_⟩
  intro e he
  by_contra hn
  push_neg at hn
  have hnot : e ∉ M := by
    intro he'
    have hx := hn e he'
    have hmemb : e.1 ∈ ends e := by simp [ends]
    exact Finset.disjoint_left.mp hx hmemb hmemb
  have hi : insert e M ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset he hs), ?_⟩
    intro x hx y hy hne
    rcases mem_insert.mp hx with hxe|hx'
    · subst x
      rcases mem_insert.mp hy with hye|hy'
      · subst y
        exact (hne rfl).elim
      · exact hn _ hy'
    · rcases mem_insert.mp hy with hye|hy'
      · subst y
        exact (hn _ hx').symm
      · exact hm _ hx' _ hy' hne
  have hcard := hmax (insert e M) hi
  rw [card_insert_of_notMem hnot] at hcard
  omega

def covered {n} (M : Finset (Pair n)) : Finset (Fin n) := M.biUnion ends
theorem covered_card {n} (M : Finset (Pair n)) : (covered M).card ≤ 2 * M.card := by
  unfold covered
  calc
    _ ≤ ∑ e ∈ M, (ends e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ M, 2 := sum_le_sum (by intro e he; simp [ends]; exact card_insert_le _ _)
    _ = _ := by simp [Nat.mul_comm]
theorem covered_hits {n} (P M : Finset (Pair n))
    (hM : ∀ e ∈ P, ∃ f ∈ M, ¬ Disjoint (ends e) (ends f)) :
    P ⊆ (covered M).biUnion (incident P) := by
  intro e he
  obtain ⟨f,hf,hn⟩ := hM e he
  have hh : ∃ v, v ∈ ends e ∧ v ∈ ends f := by
    by_contra H
    apply hn
    rw [Finset.disjoint_left]
    grind
  obtain ⟨v,hv,hvf⟩ := hh
  exact mem_biUnion.mpr ⟨v, mem_biUnion.mpr ⟨f,hf,hvf⟩, mem_filter.mpr ⟨he,hv⟩⟩
theorem no_matching_cover {n} (P : Finset (Pair n)) (t : Nat)
    (hn : ¬ ∃ M ⊆ P, Matching M ∧ M.card = t) :
    ∃ V : Finset (Fin n), V.card ≤ 2*t ∧ ∀ e ∈ P, ∃ v ∈ V, v ∈ ends e := by
  obtain ⟨M,hs,hm,hc⟩ := max_matching P
  have hlt : M.card < t := by
    by_contra! h
    obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq h
    exact hn ⟨A,hA.trans hs,matching_mono hA hm,hcard⟩
  refine ⟨covered M, by have h := covered_card M; omega, ?_⟩
  intro e he
  obtain ⟨v,hv,hm⟩ := mem_biUnion.mp (covered_hits P M hc he)
  exact ⟨v,hv,(mem_filter.mp hm).2⟩

theorem no_matching_card {n} (P : Finset (Pair n)) (t Δ : Nat)
    (hd : ∀ v, (incident P v).card ≤ Δ)
    (hn : ¬ ∃ M ⊆ P, Matching M ∧ M.card = t) :
    P.card ≤ 2*t*Δ := by
  obtain ⟨V,hV,hcover⟩ := no_matching_cover P t hn
  have hsub : P ⊆ V.biUnion (incident P) := by
    intro e he
    obtain ⟨v,hv,hend⟩ := hcover e he
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨he,hend⟩⟩
  calc
    _ ≤ (V.biUnion (incident P)).card := card_le_card hsub
    _ ≤ ∑ v ∈ V, (incident P v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ V, Δ := sum_le_sum fun v _ => hd v
    _ = V.card * Δ := by simp [Nat.mul_comm]
    _ ≤ 2*t*Δ := Nat.mul_le_mul_right _ hV

inductive Packed {n : Nat} (t : Nat) : Finset (Pair n) → Prop
  | zero : Packed t ∅
  | cons (A B : Finset (Pair n)) : Matching A → A.card = t →
      Disjoint A B → Packed t B → Packed t (A ∪ B)

theorem pack {n} (P : Finset (Pair n)) (t : Nat) (ht : 0 < t) :
    ∃ Q R : Finset (Pair n), Q ⊆ P ∧ R ⊆ P ∧ Disjoint Q R ∧
      P = Q ∪ R ∧ Packed t Q ∧ ¬ ∃ A ⊆ R, Matching A ∧ A.card = t := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : ∃ A ⊆ P, Matching A ∧ A.card = t
    · rcases h with ⟨A,hA,hm,hcard⟩
      have hne : A.Nonempty := card_pos.mp (hcard ▸ ht)
      have hs : P \ A ⊂ P := sdiff_ssubset (by intro e he; exact hA he) hne
      obtain ⟨Q,R,hQ,hR,hQR,hP,hpack,hn⟩ := ih (P \ A) hs
      have hAQ : Disjoint A Q := by
        rw [Finset.disjoint_left]
        intro x hx hqx
        exact (mem_sdiff.mp (hQ hqx)).2 hx
      have hAR : Disjoint A R := by
        rw [Finset.disjoint_left]
        intro x hx hrx
        exact (mem_sdiff.mp (hR hrx)).2 hx
      have hQp := hQ.trans (sdiff_subset : P \ A ⊆ P)
      have hRp := hR.trans (sdiff_subset : P \ A ⊆ P)
      refine ⟨A ∪ Q, R, union_subset hA hQp, hRp, disjoint_union_left.mpr ⟨hAR,hQR⟩, ?_,
        Packed.cons A Q hm hcard hAQ hpack, hn⟩
      calc
        P = A ∪ (P \ A) := (union_sdiff_of_subset hA).symm
        _ = (A ∪ Q) ∪ R := by rw [hP, union_assoc]
    · exact ⟨∅,P,empty_subset _,Subset.rfl,by simp,by simp,Packed.zero,h⟩

theorem Packed.density_left {n} {t c : Nat} {G : Graph n} {P : Finset (Pair n)}
    (h : ∀ A B : Finset (Pair n), A ⊆ P → B ⊆ P → Matching A → Matching B →
      A.card = t → B.card = t → A.card * B.card ≤ c * gc G A B)
    {A B : Finset (Pair n)} (ha : Packed t A) (haP : A ⊆ P) (hbP : B ⊆ P)
    (hb : Matching B) (hbcard : B.card = t) :
    A.card * B.card ≤ c * gc G A B := by
  induction ha with
  | zero => simp [gc]
  | cons A Q hm ht hd hpack ih =>
    rw [card_union_of_disjoint hd,gc_union_left _ _ _ _ hd,Nat.add_mul,Nat.mul_add]
    exact Nat.add_le_add
      (h A B (subset_union_left.trans haP) hbP hm hb ht hbcard)
      (ih (subset_union_right.trans haP))

theorem Packed.density {n} {t c : Nat} {G : Graph n} {P : Finset (Pair n)}
    (h : ∀ A B : Finset (Pair n), A ⊆ P → B ⊆ P → Matching A → Matching B →
      A.card = t → B.card = t → A.card * B.card ≤ c * gc G A B)
    {A B : Finset (Pair n)} (ha : Packed t A) (hb : Packed t B)
    (haP : A ⊆ P) (hbP : B ⊆ P) :
    A.card * B.card ≤ c * gc G A B := by
  induction hb with
  | zero => simp [gc]
  | cons B Q hm ht hd hpack ih =>
    rw [card_union_of_disjoint hd,gc_union_right _ _ _ _ hd,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (ha.density_left h haP (subset_union_left.trans hbP) hm ht)
      (ih (subset_union_right.trans hbP))

end
end DriveCurated.Batch259.TC1295


-- === RandomCount.lean ===
namespace DriveCurated.Batch259.TC1295
open Finset
open scoped BigOperators Classical
noncomputable section

abbrev Pattern := Bool × Bool × Bool × Bool
def patGood (p : Pattern) : Prop := one4 p.1 p.2.1 p.2.2.1 p.2.2.2
def wt (p : Pattern) : Nat :=
  if (if p.1 then 1 else 0) + (if p.2.1 then 1 else 0) +
    (if p.2.2.1 then 1 else 0) + (if p.2.2.2 then 1 else 0) = (1 : Nat)
  then 1 else 2

theorem wt_eq (p : Pattern) : wt p = if patGood p then 1 else 2 := by
  classical
  by_cases h : patGood p <;> simp_all [wt,patGood,one4]

theorem wt_sum : ∑ p : Pattern, wt p = 28 := by decide

variable {I E : Type} [Fintype I] [Fintype E]
def patCount (p : I → Pattern) : Nat := (univ.filter (fun i => patGood (p i))).card
def badPatterns (m : Nat) : Finset (I → Pattern) :=
  univ.filter (fun p => patCount p < m)

theorem patWeight (p : I → Pattern) :
    (∏ i, wt (p i)) = 2 ^ (Fintype.card I - patCount p) := by
  classical
  simp only [wt_eq]
  rw [Finset.prod_ite]
  simp only [prod_const_one,one_mul,prod_const]
  congr 1
  have h := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => patGood (p i))
  simp only [card_univ] at h
  unfold patCount
  omega

theorem total_weight :
    (∑ p : I → Pattern, ∏ i, wt (p i)) = 28 ^ Fintype.card I := by
  classical
  have h := Finset.sum_prod_piFinset (ι := I) (univ : Finset Pattern) (fun _ p => wt p)
  simpa [Fintype.piFinset_univ, wt_sum] using h

theorem badPatterns_bound (m : Nat) (hI : Fintype.card I = 16*m) :
    (badPatterns (I := I) m).card ≤ 2 ^ (62*m) := by
  classical
  have h : (badPatterns (I := I) m).card * 2^(15*m) ≤ 28^(16*m) := calc
    _ = ∑ _p ∈ badPatterns (I := I) m, 2^(15*m) := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ badPatterns (I := I) m, ∏ i, wt (p i) := by
      apply sum_le_sum
      intro p hp
      have hlt : patCount p < m := (mem_filter.mp hp).2
      rw [patWeight,hI]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ p : I → Pattern, ∏ i, wt (p i) := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [total_weight,hI]
  have h2 : 28^(16*m) ≤ (2:Nat)^(77*m) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h3 := h.trans h2
  have heq : 77*m = 62*m + 15*m := by omega
  rw [heq,pow_add] at h3
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by decide))

def patOf (b : E → Bool) (f : I × (Bool × Bool) ↪ E) (i : I) : Pattern :=
  (b (f (i,false,false)),b (f (i,false,true)),b (f (i,true,false)),b (f (i,true,true)))
def badBits (f : I × (Bool × Bool) ↪ E) (m : Nat) : Finset (E → Bool) :=
  univ.filter fun b => patCount (patOf b f) < m

theorem mem_badBits_iff (f : I × (Bool × Bool) ↪ E) (m : Nat) (b : E → Bool) :
    b ∈ badBits f m ↔ patCount (patOf b f) < m := by simp [badBits]

theorem badBits_bound (f : I × (Bool × Bool) ↪ E) (m : Nat)
    (hI : Fintype.card I = 16*m) :
    (badBits f m).card * 2^(2*m) ≤ 2^Fintype.card E := by
  classical
  let C := {e : E // e ∉ Set.range f}
  let B := ↥(badBits f m)
  let A := ↥(badPatterns (I := I) m)
  let g : B → A × (C → Bool) := fun b =>
    (⟨patOf b.1 f, mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b.2).2⟩⟩, fun e => b.1 e.1)
  have hg : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    funext e
    by_cases he' : e ∈ Set.range f
    · obtain ⟨⟨i,u,v⟩,rfl⟩ := he'
      have h := congrArg (fun p : A × (C → Bool) => p.1.1 i) he
      cases u <;> cases v
      · exact congrArg (fun p : Pattern => p.1) h
      · exact congrArg (fun p : Pattern => p.2.1) h
      · exact congrArg (fun p : Pattern => p.2.2.1) h
      · exact congrArg (fun p : Pattern => p.2.2.2) h
    · exact congrArg (fun p : A × (C → Bool) => p.2 ⟨e,he'⟩) he
  have hc := Fintype.card_le_of_injective g hg
  have hc' : (badBits f m).card ≤ (badPatterns (I := I) m).card * 2^Fintype.card C := by
    simpa [B,A,Fintype.card_prod,Fintype.card_fun] using hc
  have hcompl : Fintype.card C + 64*m = Fintype.card E := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun e : E => e ∈ Set.range f))
    have hr : Fintype.card (Set.range f) = Fintype.card (I × (Bool × Bool)) :=
      Fintype.card_congr (Equiv.ofInjective f f.injective).symm
    simp only [Fintype.card_sum] at h
    change Fintype.card (Set.range f) + Fintype.card C = Fintype.card E at h
    rw [hr,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,hI] at h
    omega
  calc
    _ ≤ ((badPatterns (I := I) m).card * 2^Fintype.card C) * 2^(2*m) :=
      Nat.mul_le_mul_right _ hc'
    _ ≤ (2^(62*m) * 2^Fintype.card C) * 2^(2*m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (badPatterns_bound m hI))
    _ = _ := by
      rw [←pow_add,←pow_add]
      congr 1
      omega

end
end DriveCurated.Batch259.TC1295


-- === Degree.lean ===
namespace DriveCurated.Batch259.TC1295
open Finset
open scoped BigOperators Classical
noncomputable section

def cls {n} (D : Graph n) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ signatureEq D S v u

theorem mem_cls_iff {n} {D : Graph n} {S : Finset (Fin n)} {u v : Fin n} :
    u ∈ cls D S v ↔ u ∉ S ∧ signatureEq D S v u := by simp [cls]

def canonPair {n} (a b : Fin n) : Pair n := (min a b,max a b)

theorem canonPair_mem_bad {n} {D : Graph n} {S : Finset (Fin n)} {v a b : Fin n}
    (ha : a ∈ cls D S v) (hb : b ∈ cls D S v) (hn : a ≠ b) :
    canonPair a b ∈ bad D S := by
  obtain ⟨ha,hqa⟩ := mem_cls_iff.mp ha
  obtain ⟨hb,hqb⟩ := mem_cls_iff.mp hb
  have hq : signatureEq D S a b := fun x hx => (hqa x hx).symm.trans (hqb x hx)
  rcases lt_or_gt_of_ne hn with h|h
  · simpa [canonPair,min_eq_left h.le,max_eq_right h.le,mem_bad_iff] using
      (show a < b ∧ a ∉ S ∧ b ∉ S ∧ signatureEq D S a b from ⟨h,ha,hb,hq⟩)
  · simpa [canonPair,min_eq_right h.le,max_eq_left h.le,mem_bad_iff] using
      (show b < a ∧ b ∉ S ∧ a ∉ S ∧ signatureEq D S b a from
        ⟨h,hb,ha,fun x hx => (hq x hx).symm⟩)

theorem cls_offdiag_bound {n} (D : Graph n) (S : Finset (Fin n)) (v : Fin n) :
    (cls D S v).card * ((cls D S v).card - 1) ≤ 2 * (bad D S).card := by
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,← offDiag_card]
  let f : Pair n → Pair n × Bool := fun e => (canonPair e.1 e.2, decide (e.1 < e.2))
  have hf : ∀ e ∈ (cls D S v).offDiag, f e ∈ bad D S ×ˢ (univ : Finset Bool) := by
    intro e he
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp he
    exact mem_product.mpr ⟨canonPair_mem_bad ha hb hn,mem_univ _⟩
  have hinj : ∀ a ∈ (cls D S v).offDiag, ∀ b ∈ (cls D S v).offDiag, f a = f b → a = b := by
    intro a ha b hb heq
    have hna := (mem_offDiag.mp ha).2.2
    have hnb := (mem_offDiag.mp hb).2.2
    have horder := congrArg Prod.snd heq
    have hpair := congrArg Prod.fst heq
    dsimp [f] at horder hpair
    rcases lt_or_gt_of_ne hna with h1|h1 <;> rcases lt_or_gt_of_ne hnb with h2|h2
    · simpa [canonPair,min_eq_left h1.le,max_eq_right h1.le,min_eq_left h2.le,max_eq_right h2.le] using hpair
    · simp [h1,not_lt.mpr h2.le] at horder
    · simp [h2,not_lt.mpr h1.le] at horder
    · simp [canonPair,min_eq_right h1.le,max_eq_left h1.le,min_eq_right h2.le,max_eq_left h2.le,Prod.mk.injEq] at hpair
      exact Prod.ext hpair.2 hpair.1
  have h := Finset.card_le_card_of_injOn f hf hinj
  simpa [card_product,Nat.mul_comm] using h

theorem incident_cls_bound {n} (D : Graph n) (S : Finset (Fin n)) (v : Fin n) :
    (incident (bad D S) v).card ≤ ((cls D S v).erase v).card := by
  let f : Pair n → Fin n := fun e => if e.1 = v then e.2 else e.1
  apply Finset.card_le_card_of_injOn f
  · intro e he
    obtain ⟨hb,hv⟩ := mem_filter.mp he
    obtain ⟨hcan,h1,h2,hq⟩ := mem_bad_iff.mp hb
    simp only [ends,mem_insert,mem_singleton] at hv
    rcases hv with h|h
    · have hne := ne_of_lt hcan
      subst v
      change (if e.1 = e.1 then e.2 else e.1) ∈ (cls D S e.1).erase e.1
      rw [if_pos rfl]
      rw [mem_erase,mem_cls_iff]
      exact ⟨hne.symm,h2,hq⟩
    · subst v
      have hne := ne_of_lt hcan
      change (if e.1 = e.2 then e.2 else e.1) ∈ (cls D S e.2).erase e.2
      rw [if_neg hne,mem_erase,mem_cls_iff]
      exact ⟨hne,h1,fun x hx => (hq x hx).symm⟩
  · intro e he g hg heq
    have hce := (mem_bad_iff.mp (mem_filter.mp he).1).1
    have hcg := (mem_bad_iff.mp (mem_filter.mp hg).1).1
    have hve := (mem_filter.mp he).2
    have hvg := (mem_filter.mp hg).2
    simp only [ends,mem_insert,mem_singleton] at hve hvg
    dsimp [f] at heq
    rcases hve with he1|he2 <;> rcases hvg with hg1|hg2
    · simp [← he1,← hg1] at heq
      exact Prod.ext (he1.symm.trans hg1) heq
    · have hn : g.1 ≠ v := by rw [hg2]; exact ne_of_lt hcg
      simp [← he1,hn] at heq
      grind
    · have hn : e.1 ≠ v := by rw [he2]; exact ne_of_lt hce
      simp [← hg1,hn] at heq
      grind
    · have hne : e.1 ≠ v := by rw [he2]; exact ne_of_lt hce
      have hng : g.1 ≠ v := by rw [hg2]; exact ne_of_lt hcg
      simp [hne,hng] at heq
      exact Prod.ext heq (he2.symm.trans hg2)

theorem incident_square {n} (D : Graph n) (S : Finset (Fin n)) (v : Fin n) :
    (incident (bad D S) v).card ^ 2 ≤ 2 * (bad D S).card := by
  by_cases hs : v ∈ S
  · have he : incident (bad D S) v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨hb,hv⟩ := mem_filter.mp he
      obtain ⟨_,h1,h2,_⟩ := mem_bad_iff.mp hb
      simp [ends] at hv
      grind
    simp [he]
  · have hv : v ∈ cls D S v := mem_cls_iff.mpr ⟨hs,fun _ _=>rfl⟩
    have h := incident_cls_bound D S v
    have hb := cls_offdiag_bound D S v
    rw [card_erase_of_mem hv] at h
    have hpos := card_pos.mpr ⟨v,hv⟩
    have hl : (incident (bad D S) v).card ≤ (cls D S v).card := by omega
    calc
      _ = (incident (bad D S) v).card * (incident (bad D S) v).card := by rw [pow_two]
      _ ≤ (cls D S v).card * ((cls D S v).card - 1) := Nat.mul_le_mul hl h
      _ ≤ _ := hb

end
end DriveCurated.Batch259.TC1295


-- === RandomGraph.lean ===
namespace DriveCurated.Batch259.TC1295
open Finset
open scoped BigOperators Classical
noncomputable section

abbrev Probe (n s : Nat) := Bool × Fin s × Bool → Fin n
def probePair {n s} (u : Probe n s) (side : Bool) (i : Fin s) : Pair n :=
  (u (side,i,false),u (side,i,true))
def probeGC {n s} (G : Graph n) (u : Probe n s) : Nat :=
  ((univ : Finset (Fin s × Fin s)).filter (fun x =>
    good G (probePair u false x.1) (probePair u true x.2))).card
def ProbeDense {n} (G : Graph n) (s : Nat) : Prop :=
  ∀ u : Probe n s, Function.Injective u → s*s ≤ 16*probeGC G u
def mkGraph {n : Nat} (b : Pair n → Bool) : Graph n :=
  fun u v => if u = v then false else b (canonPair u v)

theorem mkGraph_simple {n} (b : Pair n → Bool) : Simple (mkGraph b) := by
  constructor
  · intro v; simp [mkGraph]
  · intro u v
    by_cases h : u = v
    · subst v; rfl
    · have h' : v ≠ u := Ne.symm h
      simp [mkGraph,h,h',canonPair,min_comm,max_comm]

theorem probe_disjoint {n s} (u : Probe n s) (hu : Function.Injective u) (i j : Fin s) :
    Disjoint (ends (probePair u false i)) (ends (probePair u true j)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [probePair,ends,mem_insert,mem_singleton] at hx hy
  rcases hx with h|h <;> rcases hy with h'|h' <;>
    have he := hu (h.symm.trans h') <;> simp at he

def probeEmbedding {n s} (u : Probe n s) (hu : Function.Injective u) :
    (Fin s × Fin s) × (Bool × Bool) ↪ Pair n where
  toFun z := canonPair (u (false,z.1.1,z.2.1)) (u (true,z.1.2,z.2.2))
  inj' := by
    rintro ⟨⟨i,j⟩,a,b⟩ ⟨⟨k,l⟩,c,d⟩ h
    let x := u (false,i,a)
    let y := u (true,j,b)
    let x' := u (false,k,c)
    let y' := u (true,l,d)
    change canonPair x y = canonPair x' y' at h
    have bad1 : x ≠ y' := by
      intro hh
      have he := hu hh
      simp at he
    have bad2 : y ≠ x' := by
      intro hh
      have he := hu hh
      simp at he
    have heq : x = x' ∧ y = y' := by
      rcases le_total x y with h1|h1 <;> rcases le_total x' y' with h2|h2 <;>
        simp [canonPair,min_eq_left h1,max_eq_right h1,min_eq_right h1,max_eq_left h1,
          min_eq_left h2,max_eq_right h2,min_eq_right h2,max_eq_left h2] at h
      all_goals grind
    have hi := hu heq.1
    have hj := hu heq.2
    simp only [Prod.mk.injEq,true_and] at hi hj
    obtain ⟨rfl,rfl⟩ := hi
    obtain ⟨rfl,rfl⟩ := hj
    rfl

theorem patCount_probe {n s} (u : Probe n s) (hu : Function.Injective u)
    (b : Pair n → Bool) :
    patCount (patOf b (probeEmbedding u hu)) = probeGC (mkGraph b) u := by
  unfold patCount probeGC
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and]
  have hne (a c : Bool) : u (false,z.1,a) ≠ u (true,z.2,c) := by
    intro he
    have h := hu he
    simp at h
  rw [good]
  have hdis := probe_disjoint u hu z.1 z.2
  rw [show Disjoint (ends (probePair u false z.1)) (ends (probePair u true z.2)) = True from
    propext ⟨fun _ => trivial,fun _ => hdis⟩,true_and]
  simp [patGood,patOf,probeEmbedding,probePair,mkGraph,hne]
  rfl

def badGraphProbe {n s} (u : Probe n s) (m : Nat) : Finset (Pair n → Bool) :=
  if h : Function.Injective u then badBits (probeEmbedding u h) m else ∅

theorem badGraphProbe_bound {n s} (u : Probe n s) (m : Nat)
    (hs : s*s = 16*m) :
    (badGraphProbe u m).card * 2^(2*m) ≤ 2^(n*n) := by
  classical
  unfold badGraphProbe
  split
  · rename_i h
    have hI : Fintype.card (Fin s × Fin s) = 16*m := by simpa using hs
    simpa using badBits_bound (probeEmbedding u h) m hI
  · simp

theorem probe_card (n s : Nat) : Fintype.card (Probe n s) = n^(4*s) := by
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rw [show 2 * (s * 2) = 4*s by omega]

set_option maxHeartbeats 2000000 in
theorem probe_dense_exists (k : Nat) :
    ∃ G : Graph (2^k), Simple G ∧ ProbeDense G (64*(k+1)) := by
  classical
  let n := 2^k
  let s := 64*(k+1)
  let m := 256*(k+1)^2
  have hs : s*s = 16*m := by dsimp [s,m]; ring
  let U : Finset (Pair n → Bool) := (univ : Finset (Probe n s)).biUnion
    (fun u => badGraphProbe u m)
  have hmul : U.card * 2^(2*m) ≤ (n^(4*s)) * 2^(n*n) := calc
    _ ≤ (∑ u : Probe n s, (badGraphProbe u m).card) * 2^(2*m) :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ u : Probe n s, (badGraphProbe u m).card * 2^(2*m) := by rw [sum_mul]
    _ ≤ ∑ _u : Probe n s, 2^(n*n) := sum_le_sum (fun u _ => badGraphProbe_bound u m hs)
    _ = _ := by rw [sum_const,card_univ,probe_card,nsmul_eq_mul]; rfl
  have hpow : n^(4*s) < 2^(2*m) := by
    dsimp [n,s,m]
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  have hcard : U.card < (univ : Finset (Pair n → Bool)).card := by
    have hlt : U.card * 2^(2*m) < 2^(2*m) * 2^(n*n) :=
      hmul.trans_lt (Nat.mul_lt_mul_of_pos_right hpow (Nat.pow_pos (by decide)))
    rw [Nat.mul_comm (2^(2*m))] at hlt
    have hc := Nat.lt_of_mul_lt_mul_right hlt
    simpa [Fintype.card_fun] using hc
  have hpos : 0 < ((univ : Finset (Pair n → Bool)) \ U).card := by
    rw [card_sdiff_of_subset (subset_univ U)]
    omega
  obtain ⟨b,hb⟩ := card_pos.mp hpos
  have hbU := (mem_sdiff.mp hb).2
  refine ⟨mkGraph b,mkGraph_simple b,?_⟩
  intro u hu
  by_contra! h
  apply hbU
  apply mem_biUnion.mpr
  refine ⟨u,mem_univ _,?_⟩
  rw [badGraphProbe,dif_pos hu]
  apply (mem_badBits_iff _ _ _).2
  rw [patCount_probe u hu]
  change 16 * probeGC (mkGraph b) u < s*s at h
  omega

end
end DriveCurated.Batch259.TC1295


-- === Density.lean ===
namespace DriveCurated.Batch259.TC1295
open Finset
open scoped BigOperators Classical
noncomputable section

def endpoint {n} (e : Pair n) (b : Bool) : Fin n := if b then e.2 else e.1
theorem endpoint_mem {n} (e : Pair n) (b : Bool) : endpoint e b ∈ ends e := by
  cases b <;> simp [endpoint,ends]
theorem endpoint_inj {n} {A : Finset (Pair n)} (hm : Matching A)
    (hc : ∀ e ∈ A, Canon e) {e f : Pair n} (he : e ∈ A) (hf : f ∈ A)
    {a b : Bool} (h : endpoint e a = endpoint f b) : e = f ∧ a = b := by
  have hef : e = f := by
    by_contra hn
    exact Finset.disjoint_left.mp (hm e he f hf hn) (endpoint_mem e a)
      (h ▸ endpoint_mem f b)
  subst f
  refine ⟨rfl,?_⟩
  have hne := ne_of_lt (hc e he)
  cases a <;> cases b <;> simp_all [endpoint]

theorem probeDensity_of_disjoint {n s} {G : Graph n} (hp : ProbeDense G s)
    (A B : Finset (Pair n)) (hA : Matching A) (hB : Matching B)
    (hca : ∀ e ∈ A, Canon e) (hcb : ∀ e ∈ B, Canon e)
    (ha : A.card = s) (hb : B.card = s) (hd : Disjoint (covered A) (covered B)) :
    s*s ≤ 16*gc G A B := by
  let EA : Fin s ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa using ha)).symm
  let EB : Fin s ≃ ↥B := (Fintype.equivFinOfCardEq (by simpa using hb)).symm
  let u : Probe n s := fun z =>
    if z.1 then endpoint (EB z.2.1).1 z.2.2 else endpoint (EA z.2.1).1 z.2.2
  have hu : Function.Injective u := by
    rintro ⟨a,i,p⟩ ⟨b,j,q⟩ he
    cases a <;> cases b
    · change endpoint (EA i).1 p = endpoint (EA j).1 q at he
      obtain ⟨h1,h2⟩ := endpoint_inj hA hca (EA i).2 (EA j).2 he
      have h3 := EA.injective (Subtype.ext h1)
      simp [h3,h2]
    · change endpoint (EA i).1 p = endpoint (EB j).1 q at he
      have h1 : endpoint (EA i).1 p ∈ covered A :=
        mem_biUnion.mpr ⟨_,(EA i).2,endpoint_mem _ _⟩
      have h2 : endpoint (EB j).1 q ∈ covered B :=
        mem_biUnion.mpr ⟨_,(EB j).2,endpoint_mem _ _⟩
      exact False.elim (Finset.disjoint_left.mp hd h1 (he ▸ h2))
    · change endpoint (EB i).1 p = endpoint (EA j).1 q at he
      have h1 : endpoint (EA j).1 q ∈ covered A :=
        mem_biUnion.mpr ⟨_,(EA j).2,endpoint_mem _ _⟩
      have h2 : endpoint (EB i).1 p ∈ covered B :=
        mem_biUnion.mpr ⟨_,(EB i).2,endpoint_mem _ _⟩
      exact False.elim (Finset.disjoint_left.mp hd h1 (he ▸ h2))
    · change endpoint (EB i).1 p = endpoint (EB j).1 q at he
      obtain ⟨h1,h2⟩ := endpoint_inj hB hcb (EB i).2 (EB j).2 he
      have h3 := EB.injective (Subtype.ext h1)
      simp [h3,h2]
  have hpa (i : Fin s) : probePair u false i = (EA i).1 := by
    simp [u,probePair,endpoint]
  have hpb (i : Fin s) : probePair u true i = (EB i).1 := by
    simp [u,probePair,endpoint]
  have hle : probeGC G u ≤ gc G A B := by
    unfold probeGC gc
    apply Finset.card_le_card_of_injOn (fun z : Fin s × Fin s => ((EA z.1).1,(EB z.2).1))
    · intro z hz
      have hg := (mem_filter.mp hz).2
      rw [hpa,hpb] at hg
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(EA z.1).2,(EB z.2).2⟩,hg⟩
    · intro z _ w _ h
      have h1 := EA.injective (Subtype.ext (congrArg Prod.fst h))
      have h2 := EB.injective (Subtype.ext (congrArg Prod.snd h))
      exact Prod.ext h1 h2
  exact (hp u hu).trans (Nat.mul_le_mul_left _ hle)

theorem meeting_card {n} (B : Finset (Pair n)) (V : Finset (Fin n)) (hB : Matching B) :
    (B.filter (fun e => ¬ Disjoint (ends e) V)).card ≤ V.card := by
  classical
  have hex (e : Pair n) (h : e ∈ B.filter (fun e => ¬ Disjoint (ends e) V)) :
      ∃ v, v ∈ ends e ∧ v ∈ V := by
    have hn := (mem_filter.mp h).2
    by_contra! H
    apply hn
    rw [Finset.disjoint_left]
    grind
  let f (e : Pair n) : Fin n := if h : e ∈ B.filter (fun e => ¬ Disjoint (ends e) V)
    then Classical.choose (hex e h) else e.1
  have hf (e : Pair n) (he : e ∈ B.filter (fun e => ¬ Disjoint (ends e) V)) :
      f e ∈ ends e ∧ f e ∈ V := by
    dsimp only [f]
    split
    · rename_i h
      exact Classical.choose_spec (hex e h)
    · rename_i h
      exact (h he).elim
  apply card_le_card_of_injOn f
  · intro e he
    exact (hf e he).2
  · intro a ha b hb he
    by_contra hn
    exact Finset.disjoint_left.mp (hB _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 hn)
      (hf a ha).1 (he ▸ (hf b hb).1)

theorem probeDensity_large {n s} {G : Graph n} (hp : ProbeDense G s)
    (A B : Finset (Pair n)) (hA : Matching A) (hB : Matching B)
    (hca : ∀ e ∈ A, Canon e) (hcb : ∀ e ∈ B, Canon e)
    (ha : A.card = 4*s) (hb : B.card = 4*s) :
    A.card*B.card ≤ 256*gc G A B := by
  have hsa : s ≤ A.card := by omega
  obtain ⟨X,hX,hXC⟩ := exists_subset_card_eq hsa
  let V := covered X
  have hV : V.card ≤ 2*s := by simpa [V,hXC] using covered_card X
  let Y0 := B.filter (fun e => Disjoint (ends e) V)
  have hY0 : s ≤ Y0.card := by
    have h1 := meeting_card B V hB
    have h2 := card_filter_add_card_filter_not (s := B) (fun e => Disjoint (ends e) V)
    change Y0.card + (B.filter (fun e => ¬ Disjoint (ends e) V)).card = B.card at h2
    omega
  obtain ⟨Y,hY,hYC⟩ := exists_subset_card_eq hY0
  have hyb : Y ⊆ B := hY.trans (filter_subset _ _)
  have hd : Disjoint (covered X) (covered Y) := by
    rw [Finset.disjoint_left]
    intro v hv hy
    obtain ⟨e,he,hv'⟩ := mem_biUnion.mp hy
    have h := (mem_filter.mp (hY he)).2
    exact Finset.disjoint_left.mp h hv' hv
  have hh := probeDensity_of_disjoint hp X Y (matching_mono hX hA) (matching_mono hyb hB)
    (fun e he => hca e (hX he)) (fun e he => hcb e (hyb he)) hXC hYC hd
  have hmono := gc_mono G hX hyb
  rw [ha,hb]
  nlinarith

end
end DriveCurated.Batch259.TC1295


-- === Progress.lean ===
namespace DriveCurated.Batch259.TC1295
open Finset
open scoped BigOperators Classical
noncomputable section

theorem largest_hits {n} (hn : 0 < n) (D : Graph n) (P : Finset (Pair n)) :
    ∃ v : Fin n, ∀ u, hits D P u ≤ hits D P v := by
  have h : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨v,_,hv⟩ := exists_max_image univ (hits D P) h
  exact ⟨v,fun u => hv u (mem_univ u)⟩

theorem large_progress {n s} (hn : 0 < n) (hs : 0 < s) (G D : Graph n)
    (hG : Simple G) (hD : IsOrientation G D) (hp : ProbeDense G s) (S : Finset (Fin n))
    (hbig : 32*(4*s)^2 ≤ (bad D S).card) :
    ∃ v : Fin n, (bad D S).card ≤ 4096*hits D (bad D S) v := by
  let P := bad D S
  let t := 4*s
  have ht : 0 < t := by dsimp [t]; omega
  have hW : 32*t^2 ≤ P.card := hbig
  have hp0 : 0 < P.card := by
    have : 0 < 32*t^2 := Nat.mul_pos (by decide) (Nat.pow_pos ht)
    omega
  obtain ⟨u,_,hu⟩ := exists_max_image (univ : Finset (Fin n))
    (fun v => (incident P v).card) (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,mem_univ _⟩)
  let Δ := (incident P u).card
  have hΔ : Δ^2 ≤ 2*P.card := incident_square D S u
  have hdeg (v : Fin n) : (incident P v).card ≤ Δ := hu v (mem_univ v)
  obtain ⟨Q,R,hQP,hRP,hQR,hunion,hpack,hnpack⟩ := pack P t ht
  have hR : R.card ≤ 2*t*Δ := by
    apply no_matching_card R t Δ _ hnpack
    intro v
    exact (card_le_card (filter_subset_filter _ hRP)).trans (hdeg v)
  have h4sq : (4*t*Δ)^2 ≤ P.card^2 := calc
    _ = (16*t^2)*Δ^2 := by ring
    _ ≤ (16*t^2)*(2*P.card) := Nat.mul_le_mul_left _ hΔ
    _ = (32*t^2)*P.card := by ring
    _ ≤ P.card*P.card := Nat.mul_le_mul_right _ hW
    _ = _ := by ring
  have h4 : 4*t*Δ ≤ P.card := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    omega
  have hR2 : 2*R.card ≤ P.card := by nlinarith
  have heq : P.card = Q.card + R.card := by rw [hunion,card_union_of_disjoint hQR]
  have hQ2 : P.card ≤ 2*Q.card := by omega
  have hdens (A B : Finset (Pair n)) (hAP : A ⊆ P) (hBP : B ⊆ P)
      (hAM : Matching A) (hBM : Matching B) (hAC : A.card = t) (hBC : B.card = t) :
      A.card*B.card ≤ 256*gc G A B := by
    exact probeDensity_large hp A B hAM hBM
      (fun e he => bad_canon (hAP he)) (fun e he => bad_canon (hBP he)) hAC hBC
  have hQ := hpack.density hdens hpack hQP hQP
  have hmono := gc_mono G hQP hQP
  obtain ⟨v,hv⟩ := largest_hits hn D P
  have hhit := gc_bound_hits G D hG hD P (hits D P v) hv
  have hsq : P.card * P.card ≤ P.card * (4096*hits D P v) := calc
    _ ≤ (2*Q.card)*(2*Q.card) := Nat.mul_le_mul hQ2 hQ2
    _ = 4*(Q.card*Q.card) := by ring
    _ ≤ 4*(256*gc G Q Q) := Nat.mul_le_mul_left _ hQ
    _ = 1024*gc G Q Q := by ring
    _ ≤ 1024*gc G P P := Nat.mul_le_mul_left _ hmono
    _ ≤ 1024*(4*P.card*hits D P v) := Nat.mul_le_mul_left _ hhit
    _ = _ := by ring
  exact ⟨v,Nat.le_of_mul_le_mul_left hsq hp0⟩

theorem small_progress {n s} (hn : 0 < n) (hs : 0 < s) (G D : Graph n)
    (hG : Simple G) (hD : IsOrientation G D) (hp : ProbeDense G s)
    (P : Finset (Pair n)) (hc : ∀ e ∈ P, Canon e)
    (hm : ∃ M ⊆ P, Matching M ∧ M.card = 4*s) :
    ∃ v : Fin n, 4*s ≤ 1024*hits D P v := by
  obtain ⟨M,hMP,hM,hMC⟩ := hm
  have ht : 0 < M.card := by omega
  have hgc := probeDensity_large hp M M hM hM
    (fun e he => hc e (hMP he)) (fun e he => hc e (hMP he)) hMC hMC
  obtain ⟨v,hv⟩ := largest_hits hn D M
  have hhit := gc_bound_hits G D hG hD M _ hv
  have h1 : M.card*M.card ≤ M.card*(1024*hits D M v) := calc
    _ ≤ 256*gc G M M := hgc
    _ ≤ 256*(4*M.card*hits D M v) := Nat.mul_le_mul_left _ hhit
    _ = _ := by ring
  have h2 := Nat.le_of_mul_le_mul_left h1 ht
  rw [hMC] at h2
  exact ⟨v,h2.trans (Nat.mul_le_mul_left _ (hit_mono _ hMP v))⟩

theorem bad_mono {n} (D : Graph n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    bad D T ⊆ bad D S := by
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := mem_bad_iff.mp he
  exact mem_bad_iff.mpr ⟨h1,fun he => h2 (h he),fun he => h3 (h he),fun v hv => h4 v (h hv)⟩

theorem cover_eliminates {n} {D : Graph n} {S V : Finset (Fin n)}
    (hc : ∀ e ∈ bad D S, ∃ v ∈ V, v ∈ ends e) :
    bad D (S ∪ V) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨v,hv,hend⟩ := hc e (bad_mono D subset_union_left he)
  obtain ⟨_,h1,h2,_⟩ := mem_bad_iff.mp he
  have hv' := mem_union_right S hv
  simp [ends] at hend
  grind

theorem reduce_to {n} (D : Graph n) (L R fuel : Nat) (S : Finset (Fin n))
    (hW : (bad D S).card ≤ L+fuel*R)
    (hstep : ∀ T : Finset (Fin n), L < (bad D T).card → ∃ v, R ≤ hits D (bad D T) v) :
    ∃ T : Finset (Fin n), S ⊆ T ∧ T.card ≤ S.card+fuel ∧ (bad D T).card ≤ L := by
  induction fuel generalizing S with
  | zero => exact ⟨S,Subset.rfl,by simp,by simpa using hW⟩
  | succ fuel ih =>
    by_cases h : (bad D S).card ≤ L
    · exact ⟨S,Subset.rfl,by omega,h⟩
    · obtain ⟨v,hv⟩ := hstep S (by omega)
      have h1 := bad_card_insert D S v
      have h2 : (bad D (insert v S)).card ≤ L+fuel*R := by
        rw [Nat.succ_mul] at hW
        omega
      obtain ⟨T,hST,hcard,hT⟩ := ih (insert v S) h2
      exact ⟨T,(subset_insert _ _).trans hST,by have := card_insert_le v S; omega,hT⟩

theorem phase1 {n s} (hn : 0 < n) (hs : 0 < s) (G D : Graph n)
    (hG : Simple G) (hD : IsOrientation G D) (hp : ProbeDense G s)
    (j : Nat) (S : Finset (Fin n)) (hW : (bad D S).card ≤ 2^j) :
    ∃ T : Finset (Fin n), S ⊆ T ∧ T.card ≤ S.card+4096*j ∧
      (bad D T).card ≤ 32*(4*s)^2 := by
  let B := 32*(4*s)^2
  have hB : 1 ≤ B := Nat.succ_le_of_lt (by dsimp [B]; positivity)
  induction j generalizing S with
  | zero =>
    exact ⟨S,Subset.rfl,by simp,by dsimp [B] at hB; simp at hW; omega⟩
  | succ j ih =>
    let L := max B (2^j)
    let R := 2^j/4096+1
    have hR : 2^j ≤ 4096*R := by dsimp [R]; omega
    have hb : (bad D S).card ≤ L+4096*R := by
      rw [pow_succ] at hW
      have hL : 2^j ≤ L := le_max_right _ _
      omega
    have hstep (T : Finset (Fin n)) (hT : L < (bad D T).card) :
        ∃ v, R ≤ hits D (bad D T) v := by
      have hB' : B ≤ L := le_max_left _ _
      have hL' : 2^j ≤ L := le_max_right _ _
      obtain ⟨v,hv⟩ := large_progress hn hs G D hG hD hp T (by change B ≤ _; omega)
      exact ⟨v,by dsimp [R]; omega⟩
    obtain ⟨U,hSU,hUc,hU⟩ := reduce_to D L R 4096 S hb hstep
    by_cases hu : (bad D U).card ≤ B
    · refine ⟨U,hSU,?_,hu⟩
      rw [Nat.mul_succ]
      exact hUc.trans (by omega)
    · have hU' : (bad D U).card ≤ 2^j := by
        dsimp [L] at hU
        omega
      obtain ⟨T,hUT,hTc,hT⟩ := ih U hU'
      refine ⟨T,hSU.trans hUT,?_,hT⟩
      rw [Nat.mul_succ]
      calc
        _ ≤ U.card+4096*j := hTc
        _ ≤ (S.card+4096)+4096*j := Nat.add_le_add_right hUc _
        _ = S.card+(4096*j+4096) := by ring

theorem phase2 {n s} (hn : 0 < n) (hs : 0 < s) (G D : Graph n)
    (hG : Simple G) (hD : IsOrientation G D) (hp : ProbeDense G s)
    (fuel : Nat) (S : Finset (Fin n))
    (hW : (bad D S).card ≤ fuel*((4*s+1023)/1024)) :
    ∃ T : Finset (Fin n), S ⊆ T ∧ T.card ≤ S.card+fuel+2*(4*s) ∧ bad D T = ∅ := by
  let R := (4*s+1023)/1024
  change (bad D S).card ≤ fuel*R at hW
  induction fuel generalizing S with
  | zero =>
    refine ⟨S,Subset.rfl,by omega,card_eq_zero.mp ?_⟩
    simpa using hW
  | succ f ih =>
    by_cases hm : ∃ M ⊆ bad D S, Matching M ∧ M.card = 4*s
    · obtain ⟨v,hv⟩ := small_progress hn hs G D hG hD hp (bad D S) (fun _ he => bad_canon he) hm
      have hR : R ≤ hits D (bad D S) v := by dsimp [R]; omega
      have h1 := bad_card_insert D S v
      have h2 : (bad D (insert v S)).card ≤ f*R := by
        rw [Nat.succ_mul] at hW
        omega
      obtain ⟨T,hST,hcard,hT⟩ := ih (insert v S) h2
      exact ⟨T,(subset_insert _ _).trans hST,by have := card_insert_le v S;omega,hT⟩
    · obtain ⟨V,hVc,hcov⟩ := no_matching_cover (bad D S) (4*s) hm
      exact ⟨S ∪ V,subset_union_left,by have h := card_union_le S V;omega,cover_eliminates hcov⟩

theorem located_small {k : Nat} (G : Graph (2^k)) (hG : Simple G) (hp : ProbeDense G (64*(k+1)))
    (D : Graph (2^k)) (hD : IsOrientation G D) :
    ∃ S : Finset (Fin (2^k)), S.card ≤ 4096*(2*k)+32770*(4*(64*(k+1))) ∧ bad D S = ∅ := by
  let n := 2^k
  let s := 64*(k+1)
  let t := 4*s
  have hn : 0 < n := by dsimp [n];positivity
  have hs : 0 < s := by dsimp [s];omega
  have hW : (bad D ∅).card ≤ 2^(2*k) := by
    have h := card_le_card (filter_subset (fun e : Pair n =>
      e.1 < e.2 ∧ e.1 ∉ (∅ : Finset (Fin n)) ∧ e.2 ∉ (∅ : Finset (Fin n)) ∧
        signatureEq D ∅ e.1 e.2) (univ : Finset (Pair n)))
    change (bad D ∅).card ≤ (univ : Finset (Pair n)).card at h
    simpa [n,pow_mul,pow_two,Nat.mul_comm] using h
  obtain ⟨S,_,hSc,hS⟩ := phase1 hn hs G D hG hD hp (2*k) ∅ hW
  have hS' : (bad D S).card ≤ (32768*t)*((t+1023)/1024) := by
    have h : t ≤ 1024*((t+1023)/1024) := by omega
    have h2 := Nat.mul_le_mul_left (32*t) h
    change (bad D S).card ≤ 32*t^2 at hS
    nlinarith
  obtain ⟨T,_,hTc,hT⟩ := phase2 hn hs G D hG hD hp (32768*t) S hS'
  refine ⟨T,?_,hT⟩
  simp at hSc
  calc
    T.card ≤ S.card+32768*t+2*t := hTc
    _ ≤ 4096*(2*k)+32768*t+2*t := Nat.add_le_add_right (Nat.add_le_add_right hSc _) _
    _ = _ := by dsimp [t,s]; ring

end
end DriveCurated.Batch259.TC1295


-- === Solution.lean ===
namespace DriveCurated.Batch259.TC1295
open Finset
open scoped BigOperators Classical
noncomputable section

theorem locate_from_bad_empty {n} {D : Graph n} {S : Finset (Fin n)} (h : bad D S = ∅)
    {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v) :
    ∃ x ∈ S, D x u ≠ D x v := by
  by_contra! hn
  have he : (canonPair u v) ∈ bad D S := by
    have hsig : signatureEq D S u v := hn
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · rw [mem_bad_iff]
      exact ⟨by simp [canonPair,min_eq_left hlt.le,max_eq_right hlt.le,hlt],
        by simpa [canonPair,min_eq_left hlt.le] using hu,
        by simpa [canonPair,max_eq_right hlt.le] using hv,
        by simpa [canonPair,min_eq_left hlt.le,max_eq_right hlt.le] using hsig⟩
    · rw [mem_bad_iff]
      exact ⟨by simp [canonPair,min_eq_right hlt.le,max_eq_left hlt.le,hlt],
        by simpa [canonPair,min_eq_right hlt.le] using hv,
        by simpa [canonPair,max_eq_left hlt.le] using hu,
        by simpa [canonPair,min_eq_right hlt.le,max_eq_left hlt.le] using
          (show signatureEq D S v u from fun x hx => (hn x hx).symm)⟩
  rw [h] at he
  exact notMem_empty _ he

theorem add_domination {n} {D : Graph n} {S : Finset (Fin n)} (h : bad D S = ∅) :
    ∃ T : Finset (Fin n), T.card ≤ S.card+1 ∧ bad D T = ∅ ∧
        ∀ v ∉ T, ∃ x ∈ T, D x v = true := by
  by_cases hbad : ∃ v ∉ S, ∀ x ∈ S, D x v = false
  · obtain ⟨v,hv,hn⟩ := hbad
    refine ⟨insert v S,card_insert_le _ _,?_,?_⟩
    · apply eq_empty_of_forall_notMem
      intro e he
      have he' := bad_mono D (subset_insert v S) he
      rw [h] at he'
      exact notMem_empty _ he'
    · intro w hw
      have hws : w ∉ S := fun h => hw (mem_insert_of_mem h)
      have hwv : w ≠ v := fun h => hw (h ▸ mem_insert_self _ _)
      obtain ⟨x,hx,hd⟩ := locate_from_bad_empty h hv hws hwv.symm
      have hvx := hn x hx
      refine ⟨x,mem_insert_of_mem hx,?_⟩
      cases h0 : D x w <;> simp_all
  · refine ⟨S,by omega,h,?_⟩
    intro v hv
    by_contra! hn
    exact hbad ⟨v,hv,fun x hx => Bool.eq_false_iff.mpr (hn x hx)⟩

theorem countSelected_finset {n} (S : Finset (Fin n)) (k : Nat) :
    countSelected (fun v => decide (v ∈ S)) k =
      (S.filter (fun v => v.val < k)).card := by
  induction k with
  | zero => simp [countSelected]
  | succ k ih =>
    rw [countSelected,ih]
    split
    · rename_i hk
      let w : Fin n := ⟨k,hk⟩
      by_cases hw : w ∈ S
      · have he : S.filter (fun v => v.val < k+1) = insert w (S.filter (fun v => v.val < k)) := by
          ext v
          simp only [mem_filter,mem_insert]
          constructor
          · rintro ⟨hv,hvk⟩
            by_cases h : v.val = k
            · exact Or.inl (Fin.ext h)
            · exact Or.inr ⟨hv,by omega⟩
          · rintro (rfl|⟨hv,hvk⟩)
            · exact ⟨hw,by dsimp [w];omega⟩
            · exact ⟨hv,by omega⟩
        rw [he,card_insert_of_notMem]
        · have hd : decide (⟨k,hk⟩ ∈ S) = true := decide_eq_true hw
          rw [hd]
          simp [Nat.add_comm]
        · simp [w]
      · have he : S.filter (fun v => v.val < k+1) = S.filter (fun v => v.val < k) := by
          ext v
          simp only [mem_filter]
          constructor
          · rintro ⟨hv,hvk⟩
            refine ⟨hv,?_⟩
            by_contra! hn
            have heq : v = w := Fin.ext (by dsimp [w];omega)
            exact hw (heq ▸ hv)
          · exact fun ⟨h1,h2⟩ => ⟨h1,by omega⟩
        rw [he]
        have hd : decide (⟨k,hk⟩ ∈ S) = false := decide_eq_false hw
        rw [hd]
        simp
    · rename_i hk
      have he : S.filter (fun v => v.val < k+1) = S.filter (fun v => v.val < k) := by
        ext v
        have hv := v.isLt
        have hlt : v.val < k := lt_of_lt_of_le hv (Nat.le_of_not_gt hk)
        have hlt' : v.val < k+1 := by omega
        simp only [mem_filter]
        exact ⟨fun ⟨h,_⟩ => ⟨h,hlt⟩, fun ⟨h,_⟩ => ⟨h,hlt'⟩⟩
      rw [he]
      simp

theorem subsetSize_finset {n} (S : Finset (Fin n)) :
    subsetSize (fun v => decide (v ∈ S)) = S.card := by
  rw [subsetSize,countSelected_finset,filter_true_of_mem]
  exact fun v _ => v.isLt

theorem projection {n} {D : Graph n} (T : Finset (Fin n))
    (he : bad D T = ∅) (hd : ∀ v ∉ T, ∃ x ∈ T, D x v = true) :
    IsDirLocatingDominating D (fun v => decide (v ∈ T)) := by
  constructor
  · intro w hw
    have h : w ∉ T := of_decide_eq_false hw
    obtain ⟨x,hx,hx'⟩ := hd w h
    exact ⟨x,decide_eq_true hx,hx'⟩
  · intro u v hu hv hne
    obtain ⟨x,hx,hx'⟩ := locate_from_bad_empty he (of_decide_eq_false hu) (of_decide_eq_false hv) hne
    exact ⟨x,decide_eq_true hx,hx'⟩

theorem exact_goal : TC1295_LogarithmicUpperDirLDExists := by
  refine ⟨9000000,by decide,?_⟩
  intro N
  obtain ⟨G,hG,hDense⟩ := probe_dense_exists N
  refine ⟨2^N,G,?_,hG,?_⟩
  · exact Nat.le_of_lt Nat.lt_two_pow_self
  · intro D hD
    obtain ⟨S,hSc,hS⟩ := located_small G hG hDense D hD
    obtain ⟨T,hTc,hT,hdom⟩ := add_domination hS
    refine ⟨fun v => decide (v ∈ T), projection T hT hdom,?_⟩
    rw [subsetSize_finset,Nat.log2_two_pow]
    omega

end
end DriveCurated.Batch259.TC1295
theorem BR.solution : DriveCurated.Batch259.TC1295.TC1295_LogarithmicUpperDirLDExists :=
  DriveCurated.Batch259.TC1295.exact_goal
