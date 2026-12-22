import Boundless.Problems.Curated.MultirateClosConstantSpeedup
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
Constant speedup S = 204 / 35 for symmetric recursive multirate Clos networks with arbitrarily
many stages (CS-B-NET-0071).

1. Simultaneous Hall transversal decomposition yields an n-coloring proper on two n-regular
   partitions of a finite request set.
2. Sorting source and destination port orders into n-blocks with sentinel padding gives a routing
   step whose restriction to every order-convex segment satisfies the shifted discrepancy bound
   ((t.card - 2) * n <= s.card - 2), preventing additive error accumulation across stages.
3. Induction across recursion levels preserves the discrepancy bound simultaneously on all future
   port-quotient intervals within each geometric rate bucket (5 / 12)^i, bounding every internal
   link load by 12 / 5 + 2 * (12 / 7) = 204 / 35.
-/

namespace MultirateClosSpeedup

open Finset Boundless.Problems.Curated.MultirateClosConstantSpeedup

section RegularColoring

variable {E I : Type} [DecidableEq I]

def Reg (s : Finset E) (L : E → I) (n : ℕ) : Prop :=
  ∀ i, #(s.filter fun e => L e = i) = n

theorem Reg.count {s : Finset E} {L : E → I} {n : ℕ} (h : Reg s L n) (U : Finset I) :
    #(s.filter fun e => L e ∈ U) = #U * n := by
  have eq := sum_fiberwise_eq_sum_filter s U L (fun _ => (1 : ℕ))
  simpa only [sum_const, smul_eq_mul, mul_one, h _] using eq.symm

variable [Fintype I] [DecidableEq E]

theorem transversal {s : Finset E} {L R : E → I} {n : ℕ}
    (hL : Reg s L (n + 1)) (hR : Reg s R (n + 1)) :
    ∃ t ⊆ s, Reg t L 1 ∧ Reg t R 1 := by
  let adj := fun i => (s.filter fun e => L e = i).image R
  have hall (U : Finset I) : #U ≤ #(U.biUnion adj) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    rw [← hL.count, ← hR.count]
    apply card_le_card
    intro e he
    obtain ⟨hs, hu⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs, mem_biUnion.mpr ⟨L e, hu, mem_image_of_mem R
      (mem_filter.mpr ⟨hs, rfl⟩)⟩⟩
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  have hx (i : I) : ∃ e ∈ s, L e = i ∧ R e = f i := by
    obtain ⟨e, he, hr⟩ := mem_image.mp (h i)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, hr⟩
  choose g hg hgr using hx
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩).2
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact hg i
  · intro i
    apply card_eq_one.mpr
    refine ⟨g i, ?_⟩
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      rw [(hgr j).1] at hj
      rw [hj]
    · rintro rfl
      exact ⟨⟨i, rfl⟩, (hgr i).1⟩
  · intro i
    obtain ⟨j, rfl⟩ := hsur i
    apply card_eq_one.mpr
    refine ⟨g j, ?_⟩
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      rw [(hgr a).2] at ha
      rw [hf ha]
    · rintro rfl
      exact ⟨⟨j, rfl⟩, (hgr j).2⟩

omit [Fintype I] in
theorem reg_delete {s t : Finset E} {L : E → I} {n : ℕ} (ht : t ⊆ s)
    (h : Reg s L (n + 1)) (h' : Reg t L 1) : Reg (s \ t) L n := by
  intro i
  have hp := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => L e = i) ht)
  rw [h _, h' _] at hp
  rw [show (s \ t).filter (fun e => L e = i) =
    s.filter (fun e => L e = i) \ t.filter (fun e => L e = i) from by
      ext; simp only [mem_filter, mem_sdiff]; tauto]
  omega

def Proper (s : Finset E) (L : E → I) (c : E → ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, L a = L b → c a = c b → a = b

omit [Fintype I] in
theorem extend {s t : Finset E} {L : E → I} {c : E → ℕ} {n : ℕ}
    (h : Reg t L 1) (hb : ∀ a ∈ s \ t, c a < n) (hp : Proper (s \ t) L c) :
    Proper s L (fun a => if a ∈ t then n else c a) := by
  intro a ha b hbs he hc
  dsimp only at hc
  split_ifs at hc with hat hbt hbt
  · apply card_le_one.mp (le_of_eq (h (L b)))
    · exact mem_filter.mpr ⟨hat, he⟩
    · exact mem_filter.mpr ⟨hbt, rfl⟩
  · exact ((hb b (mem_sdiff.mpr ⟨hbs, hbt⟩)).ne hc.symm).elim
  · exact ((hb a (mem_sdiff.mpr ⟨ha, hat⟩)).ne hc).elim
  · exact hp a (mem_sdiff.mpr ⟨ha, hat⟩) b (mem_sdiff.mpr ⟨hbs, hbt⟩) he hc

theorem coloring {s : Finset E} {L R : E → I} {n : ℕ} (hL : Reg s L n) (hR : Reg s R n) :
    ∃ c : E → ℕ, (∀ a ∈ s, c a < n) ∧ Proper s L c ∧ Proper s R c := by
  induction n generalizing s with
  | zero =>
    have emp : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      exact not_lt_of_ge (le_of_eq (hL (L a)))
        (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩)
    exact ⟨fun _ => 0, by simp [emp, Proper]⟩
  | succ n ih =>
    obtain ⟨t, ht, tl, tr⟩ := transversal hL hR
    obtain ⟨c, hc, cl, cr⟩ := ih (reg_delete ht hL tl) (reg_delete ht hR tr)
    refine ⟨fun a => if a ∈ t then n else c a, ?_, extend tl hc cl, extend tr hc cr⟩
    intro a ha
    dsimp only
    split_ifs with h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hc a (mem_sdiff.mpr ⟨ha, h⟩))

end RegularColoring

section SegmentBalance

def Segment {E K : Type} [Preorder K] (f : E → K) (s : Finset E) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ e, f a ≤ f e → f e ≤ f b → e ∈ s

theorem trim_card {E : Type} [DecidableEq E] {s : Finset E} {a b : E}
    (ha : a ∈ s) (hb : b ∈ s) (hne : b ≠ a) : #((s.erase a).erase b) = #s - 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hb⟩), card_erase_of_mem ha]; omega

theorem inside {E K : Type} [Fintype E] [DecidableEq E] [Preorder K] {m n : ℕ}
    (f : E → K) (B : E → Fin m) (hB : Reg univ B n)
    (hs : ∀ x y, B x < B y → f x ≤ f y) (c : E → ℕ) (h : Proper univ B c)
    (s : Finset E) (seg : Segment f s) (j : ℕ) :
    (#(s.filter fun a => c a = j) - 2) * n ≤ #s - 2 := by
  let t := s.filter fun a => c a = j
  change (#t - 2) * n ≤ _
  by_cases ht : #t ≤ 2
  · simp [Nat.sub_eq_zero_of_le ht]
  have ne : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, lo⟩ := exists_min_image t B ne
  obtain ⟨b, hb, hi⟩ := exists_max_image t B ne
  have inj : Set.InjOn B t := by
    intro i h1 l h2 eq
    exact h i (mem_univ _) l (mem_univ _) eq
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have hne : b ≠ a := by
    intro he
    apply ht
    have : #t ≤ 1 := by
      apply card_le_one.mpr
      intro i h1 l h2
      apply inj h1 h2
      exact le_antisymm ((hi i h1).trans (he ▸ lo l h2 : B b ≤ B l))
        ((hi l h2).trans (he ▸ lo i h1 : B b ≤ B i))
    omega
  let u := (t.erase a).erase b
  have sub : u ⊆ t := (erase_subset _ _).trans (erase_subset _ _)
  have cnt : #(u.image B) = #t - 2 :=
    (card_image_of_injOn (inj.mono (show (u : Set E) ⊆ t from sub))).trans (trim_card ha hb hne)
  have sa := (mem_filter.mp ha).1
  have sb := (mem_filter.mp hb).1
  rw [← cnt, ← hB.count, ← trim_card sa sb hne]
  apply card_le_card
  intro e he
  obtain ⟨x, hx, eq⟩ := mem_image.mp (mem_filter.mp he).2
  have l : B a < B e := by
    rw [← eq]
    exact lt_of_le_of_ne (lo x (sub hx)) (fun q => (mem_erase.mp (mem_erase.mp hx).2).1
      (inj (sub hx) ha q.symm))
  have r : B e < B b := by
    rw [← eq]
    exact lt_of_le_of_ne (hi x (sub hx)) (fun q => (mem_erase.mp hx).1 (inj (sub hx) hb q))
  exact mem_erase.mpr ⟨fun h' => r.ne (congrArg B h'), mem_erase.mpr
    ⟨fun h' => l.ne (congrArg B h'.symm), seg a sa b sb e (hs _ _ l) (hs _ _ r)⟩⟩

variable {m n : ℕ}

theorem sortBlock {K : Type} [LinearOrder K] (f : Fin m × Fin n → K) :
    ∃ B : Fin m × Fin n → Fin m, Reg univ B n ∧ ∀ x y, B x < B y → f x ≤ f y := by
  let g := f ∘ (finProdFinEquiv (m := m) (n := n)).symm
  let p := Tuple.sort g
  let e : Equiv.Perm (Fin m × Fin n) :=
    (finProdFinEquiv.trans p).trans finProdFinEquiv.symm
  refine ⟨fun x => (e.symm x).1, ?_, ?_⟩
  · intro i
    have eq : (univ.filter fun x => (e.symm x).1 = i) =
        univ.image (fun j : Fin n => e (i, j)) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hi
        exact ⟨(e.symm x).2, by rw [← hi, Prod.mk.eta, e.apply_symm_apply]⟩
      · rintro ⟨j, rfl⟩
        rw [e.symm_apply_apply]
    rw [eq, card_image_of_injective _ (fun i j h => (Prod.mk.inj (e.injective h)).2)]
    simp
  · intro x y h
    have hlt : finProdFinEquiv (e.symm x) ≤ finProdFinEquiv (e.symm y) := by
      change (e.symm x).2.val + n * (e.symm x).1.val ≤ (e.symm y).2.val + n * (e.symm y).1.val
      have he := Nat.mul_le_mul_left n (show (e.symm x).1.val + 1 ≤ (e.symm y).1.val from h)
      rw [Nat.mul_succ] at he
      omega
    have z : f (e (e.symm x)) ≤ f (e (e.symm y)) := Tuple.monotone_sort g hlt
    simpa only [e.apply_symm_apply] using z

def Balanced (f : Fin m → ℕ) (c : Fin m → Fin n) : Prop :=
  ∀ s : Finset (Fin m), Segment f s → ∀ j, (#(s.filter fun a => c a = j) - 2) * n ≤ #s - 2

def pad (f : Fin m → ℕ) (x : Fin m × Fin n) : WithTop ℕ :=
  if x.2.val = 0 then ↑(f x.1) else ⊤

theorem restrict_color (hn : 0 < n) (f : Fin m → ℕ) (B : Fin m × Fin n → Fin m)
    (hB : Reg univ B n) (hs : ∀ x y, B x < B y → pad f x ≤ pad f y)
    (c : Fin m × Fin n → ℕ) (hc : ∀ a ∈ univ, c a < n) (h : Proper univ B c) :
    Balanced f (fun i => ⟨c (i, ⟨0, hn⟩), hc _ (mem_univ _)⟩) := by
  let emb (i : Fin m) : Fin m × Fin n := (i, ⟨0, hn⟩)
  have inj : Function.Injective emb := fun _ _ hh => (Prod.mk.inj hh).1
  have pe (i : Fin m) : pad f (emb i) = (↑(f i) : WithTop ℕ) := by simp [pad, emb]
  intro s seg j
  have extseg : Segment (pad f) (s.image emb) := by
    intro x hx y hy e l r
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    rw [pe] at l r
    by_cases hz : e.2.val = 0
    · have ee : emb e.1 = e := Prod.ext rfl (Fin.ext hz.symm)
      rw [← ee, pe] at l r
      exact mem_image.mpr ⟨_, seg _ ha _ hb e.1 (WithTop.coe_le_coe.mp l)
        (WithTop.coe_le_coe.mp r), ee⟩
    · simp [pad, hz] at r
  have u := inside (pad f) B hB hs c h (s.image emb) extseg j.val
  rw [filter_image, card_image_of_injective _ inj, card_image_of_injective _ inj] at u
  simpa only [Fin.ext_iff, emb] using u

theorem split_both (hn : 0 < n) (f g : Fin m → ℕ) :
    ∃ c : Fin m → Fin n, Balanced f c ∧ Balanced g c := by
  obtain ⟨L, hl, ls⟩ := sortBlock (pad (n := n) f)
  obtain ⟨R, hr, rs⟩ := sortBlock (pad (n := n) g)
  obtain ⟨c, hc, cl, cr⟩ := coloring hl hr
  exact ⟨_, restrict_color hn f L hl ls c hc cl, restrict_color hn g R hr rs c hc cr⟩

end SegmentBalance

section PrefixRecursion

variable {N m n k : ℕ}

theorem prefix_succ (c : Fin k → Fin n) (t : ℕ) (ht : t < k) :
    choicePrefix c (t + 1) = choicePrefix c t ++ [c ⟨t, ht⟩] := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : t < k
    · simp only [choicePrefix, List.finRange_succ_last, List.filterMap_append,
        List.filterMap_map, List.filterMap_cons, List.filterMap_nil, Function.comp_def,
        Fin.val_last, Fin.val_castSucc, ite_eq_right (Nat.not_lt.mpr h),
        ite_eq_right (Nat.not_lt.mpr h.le), List.append_nil]
      exact ih (fun i => c i.castSucc) h
    · have et : t = k := by omega
      subst t
      simp only [choicePrefix, List.finRange_succ_last, List.filterMap_append,
        List.filterMap_map, List.filterMap_cons, List.filterMap_nil, Function.comp_def,
        Fin.val_last, Fin.val_castSucc, ite_eq_left (Nat.lt_succ_self _),
        ite_eq_right (lt_irrefl _), List.append_nil]
      congr 1
      apply List.filterMap_congr
      intro x _
      rw [ite_eq_left x.isLt, ite_eq_left (Nat.lt_succ_of_lt x.isLt)]

theorem prefix_same (a b : Fin k → Fin n) (l : ℕ) (h : ∀ j : Fin k, j.val < l → a j = b j) :
    choicePrefix a l = choicePrefix b l := by
  apply List.filterMap_congr
  intro x _
  split_ifs with hx
  · rw [h x hx]
  · rfl

def group (x : Fin m → Fin N) (w : Fin m → ℕ) (u a i : ℕ) : Finset (Fin m) :=
  univ.filter fun r => (x r).val / u = a ∧ w r = i

def sectionKey (x : Fin m → Fin N) (w : Fin m → ℕ) (rte : Fin m → Fin k → Fin n)
    (t i : ℕ) (p : List (Fin n)) (r : Fin m) : ℕ :=
  if w r = i ∧ choicePrefix (rte r) t = p then (x r).val else N

theorem group_segment (x : Fin m → Fin N) (w : Fin m → ℕ) (rte : Fin m → Fin k → Fin n)
    (t u a i : ℕ) (p : List (Fin n)) : Segment (sectionKey x w rte t i p)
      ((group x w u a i).filter fun r => choicePrefix (rte r) t = p) := by
  intro b hb d hd e h1 h2
  simp only [group, mem_filter, mem_univ, true_and] at hb hd ⊢
  unfold sectionKey at h1 h2
  rw [ite_eq_left (And.intro hb.1.2 hb.2)] at h1
  rw [ite_eq_left (And.intro hd.1.2 hd.2)] at h2
  split_ifs at h1 h2 with he
  · refine ⟨⟨le_antisymm ((Nat.div_le_div_right h2).trans hd.1.1.le)
      (hb.1.1.ge.trans (Nat.div_le_div_right h1)), he.1⟩, he.2⟩
  · exact (not_le.mpr (x d).isLt h2).elim

def Bound (x : Fin m → Fin N) (w : Fin m → ℕ) (rte : Fin m → Fin k → Fin n) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ u a i : ℕ, ∀ p : List (Fin n),
    (#((group x w u a i).filter fun r => choicePrefix (rte r) t = p) - 2) * n ^ t ≤
      #(group x w u a i)

theorem start (x : Fin m → Fin N) (w : Fin m → ℕ) (rte : Fin m → Fin k → Fin n) :
    Bound x w rte 0 := by
  intro t ht u a i p
  have et : t = 0 := by omega
  rw [et, pow_zero, mul_one]
  exact (Nat.sub_le _ _).trans (card_filter_le _ _)

def step (rte : Fin m → Fin k → Fin n) (w : Fin m → ℕ) (t : ℕ) (ht : t < k)
    (c : ℕ → List (Fin n) → Fin m → Fin n) (r : Fin m) : Fin k → Fin n :=
  Function.update (rte r) (⟨t, ht⟩ : Fin k) (c (w r) (choicePrefix (rte r) t) r)

theorem advance {x : Fin m → Fin N} {w : Fin m → ℕ} {rte : Fin m → Fin k → Fin n} {t : ℕ}
    (prev : Bound x w rte t) (ht : t < k) (c : ℕ → List (Fin n) → Fin m → Fin n)
    (hc : ∀ i p, Balanced (sectionKey x w rte t i p) (c i p)) :
    Bound x w (step rte w t ht c) (t + 1) := by
  intro s hs u a i p
  have early (r : Fin m) (l : ℕ) (hl : l ≤ t) :
      choicePrefix (step rte w t ht c r) l = choicePrefix (rte r) l := by
    apply prefix_same
    intro j hj
    exact Function.update_of_ne
      (show j ≠ (⟨t, ht⟩ : Fin k) from fun h => by subst j; simp at hj; omega) _ _
  by_cases e : s ≤ t
  · simp_rw [fun r => early r s e]
    exact prev s e u a i p
  have es : s = t + 1 := by omega
  subst s
  have late (r : Fin m) : choicePrefix (step rte w t ht c r) (t + 1) =
      choicePrefix (rte r) t ++ [c (w r) (choicePrefix (rte r) t) r] := by
    rw [prefix_succ _ t ht, early r t le_rfl]
    exact congrArg (fun b => choicePrefix (rte r) t ++ [b]) (Function.update_self _ _ _)
  simp_rw [late]
  have done (q : List (Fin n)) (j : Fin n) (hp : p = q ++ [j]) :
      ((group x w u a i).filter fun r => choicePrefix (rte r) t ++
        [c (w r) (choicePrefix (rte r) t) r] = p) =
      (((group x w u a i).filter fun r => choicePrefix (rte r) t = q).filter
        fun r => c i q r = j) := by
    ext r
    simp only [mem_filter, hp, ← List.concat_eq_append, List.concat_inj]
    constructor
    · rintro ⟨hr, hq, hj⟩
      rw [(mem_filter.mp hr).2.2, hq] at hj
      exact ⟨⟨hr, hq⟩, hj⟩
    · rintro ⟨⟨hr, hq⟩, hj⟩
      exact ⟨hr, hq, by rw [(mem_filter.mp hr).2.2, hq, hj]⟩
  by_cases ep : ∃ q j, p = q ++ [j]
  · obtain ⟨q, j, hp⟩ := ep
    rw [done q j hp, pow_succ', ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (hc i q _ (group_segment x w rte t u a i q) j)).trans
      (prev t le_rfl u a i q)
  · have ne (r : Fin m) : choicePrefix (rte r) t ++ [c (w r) (choicePrefix (rte r) t) r] ≠ p :=
      fun eq => ep ⟨_, _, eq.symm⟩
    simp [ne]

theorem balanced_prefixes (hn : 0 < n) (x y : Fin m → Fin N) (w : Fin m → ℕ)
    (T : ℕ) (hT : T ≤ k) : ∃ rte : Fin m → Fin k → Fin n, Bound x w rte T ∧ Bound y w rte T := by
  induction T with
  | zero => exact ⟨fun _ _ => ⟨0, hn⟩, start _ _ _, start _ _ _⟩
  | succ t ih =>
    obtain ⟨rte, hx, hy⟩ := ih (by omega)
    choose c cx cy using fun i p =>
      split_both hn (sectionKey x w rte t i p) (sectionKey y w rte t i p)
    exact ⟨_, advance hx hT c cx, advance hy hT c cy⟩

end PrefixRecursion

section GeometricAggregation

variable {N m n k : ℕ}

theorem block_mass (x : Fin m → Fin N) (r : Fin m → ℚ)
    (valid : ∀ j, (univ.filter fun b => x b = j).sum r ≤ 1)
    (u a : ℕ) (hu : 0 < u) : (univ.filter fun b => (x b).val / u = a).sum r ≤ (u : ℚ) := by
  let s := univ.filter fun j : Fin N => j.val / u = a
  have size : #s ≤ u := by
    rw [← card_range u]
    refine card_le_card_of_injOn (fun i => i.val % u)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hu)) ?_
    intro i hi j hj e
    dsimp only at e
    have h1 := Nat.mod_add_div i.val u
    have h2 := Nat.mod_add_div j.val u
    rw [(mem_filter.mp hi).2] at h1
    rw [(mem_filter.mp hj).2] at h2
    exact Fin.ext (h1.symm.trans (by rw [e, h2]))
  have h := sum_le_card_nsmul s (fun j => (univ.filter fun b => x b = j).sum r) 1
    (fun j _ => valid j)
  rw [sum_fiberwise_eq_sum_filter, nsmul_eq_mul, mul_one] at h
  apply le_trans _ (show (#s : ℚ) ≤ (u : ℚ) by exact_mod_cast size)
  simpa only [s, mem_filter, mem_univ, true_and] using h

def weight (i : ℕ) : ℚ := (5 / 12 : ℚ) ^ i

theorem geometric (s : Finset ℕ) : s.sum weight ≤ 12 / 7 := by
  let z := s.sup id + 1
  have ss : s ⊆ range z := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg ss
    (fun i _ _ => show 0 ≤ weight i by unfold weight; positivity)).trans
  unfold weight
  linarith [geom_sum_mul_neg (5 / 12 : ℚ) z, show (0 : ℚ) ≤ (5 / 12) ^ z by positivity]

theorem bucket (x : ℚ) (h : 0 < x ∧ x ≤ 1) :
    ∃ i, x ≤ weight i ∧ weight i ≤ 12 / 5 * x := by
  obtain ⟨i, hl, hr⟩ := exists_nat_pow_near_of_lt_one h.1 h.2
    (show (0 : ℚ) < 5 / 12 by norm_num) (by norm_num)
  rw [pow_succ] at hl
  exact ⟨i, hr, by unfold weight; linarith⟩

theorem per_bucket (r : Fin m → ℚ) (w : Fin m → ℕ)
    (hw : ∀ a, r a ≤ weight (w a) ∧ weight (w a) ≤ 12 / 5 * r a)
    (s t : Finset (Fin m)) (i u : ℕ) (hu : 0 < u)
    (cnt : (#(t.filter fun b => w b = i) - 2) * u ≤ #(s.filter fun b => w b = i)) :
    (t.filter fun b => w b = i).sum r ≤
      (12 / 5) * (s.filter fun b => w b = i).sum r / (u : ℚ) + 2 * weight i := by
  let S := s.filter fun b => w b = i
  let T := t.filter fun b => w b = i
  have l : T.sum r ≤ (#T : ℚ) * weight i := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul T _ _
      (fun b hb => (hw b).1.trans_eq (congrArg weight (mem_filter.mp hb).2))
  have h : (#S : ℚ) * weight i ≤ 12 / 5 * S.sum r := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b hb => (congrArg weight (mem_filter.mp hb).2.symm).trans_le (hw b).2
  have a : (#T : ℚ) ≤ ((#T - 2 : ℕ) : ℚ) + 2 := by exact_mod_cast (show #T ≤ #T - 2 + 2 by omega)
  have b : ((#T - 2 : ℕ) : ℚ) * (u : ℚ) ≤ (#S : ℚ) := by exact_mod_cast cnt
  have hn : 0 ≤ weight i := by unfold weight; positivity
  apply (l.trans (mul_le_mul_of_nonneg_right a hn)).trans
  rw [add_mul]
  apply add_le_add_left
  apply (le_div_iff₀ (by positivity : (0 : ℚ) < u)).mpr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b hn).trans h

theorem aggregate (r : Fin m → ℚ) (w : Fin m → ℕ)
    (hw : ∀ a, r a ≤ weight (w a) ∧ weight (w a) ≤ 12 / 5 * r a)
    (s t : Finset (Fin m)) (u : ℕ) (hu : 0 < u) (mass : s.sum r ≤ (u : ℚ))
    (cnt : ∀ i, (#(t.filter fun b => w b = i) - 2) * u ≤ #(s.filter fun b => w b = i)) :
    t.sum r ≤ 204 / 35 := by
  let W := univ.image w
  have hW (b : Fin m) : w b ∈ W := mem_image_of_mem w (mem_univ b)
  have sum := sum_le_sum (s := W) (fun i _ => per_bucket r w hw s t i u hu (cnt i))
  rw [sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum,
    sum_fiberwise_of_maps_to (fun b _ => hW b) r,
    sum_fiberwise_of_maps_to (fun b _ => hW b) r] at sum
  have hl : (12 / 5) * s.sum r / (u : ℚ) ≤ 12 / 5 :=
    (div_le_iff₀ (by positivity : (0 : ℚ) < u)).mpr
      (mul_le_mul_of_nonneg_left mass (by norm_num))
  linarith [geometric W]

theorem side {x : Fin m → Fin N} (r : Fin m → ℚ) (w : Fin m → ℕ)
    (hw : ∀ a, r a ≤ weight (w a) ∧ weight (w a) ≤ 12 / 5 * r a)
    (valid : ∀ j, (univ.filter fun b => x b = j).sum r ≤ 1)
    {rte : Fin m → Fin k → Fin n} (hn : 0 < n) (h : Bound x w rte k)
    (l : Fin k) (mid : Fin n) (key : ℕ × List (Fin n)) :
    (univ.filter fun b => switchKey (x b).val (rte b) l = key ∧ rte b l = mid).sum r ≤ 204 / 35 := by
  rcases key with ⟨a, p⟩
  apply aggregate r w hw _ _ _ (pow_pos hn (l.val + 1))
    (block_mass x r valid _ a (pow_pos hn _))
  intro i
  have hb := h (l.val + 1) l.isLt (n ^ (l.val + 1)) a i (p ++ [mid])
  simp only [group, filter_filter, prefix_succ _ _ l.isLt, ← List.concat_eq_append,
    List.concat_inj, switchKey, Prod.mk.injEq, and_assoc, and_left_comm, and_comm] at hb ⊢
  exact hb

def RoutesAt (S : ℚ) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 ≤ n →
    ∀ (m : ℕ) (src dst : Fin m → Fin (n ^ (k + 1))) (rate : Fin m → ℚ),
      (∀ r, 0 < rate r ∧ rate r ≤ 1) → PortValid src dst rate →
      ∃ route : Fin m → Fin k → Fin n, RespectsSpeedup src dst rate route S

theorem explicit_speed : RoutesAt (204 / 35) := by
  intro k n _ hn m x y r hr valid
  choose w hw using fun a => bucket (r a) (hr a)
  have hn' : 0 < n := by omega
  obtain ⟨rte, hx, hy⟩ := balanced_prefixes hn' x y w k le_rfl
  exact ⟨rte, fun l j key =>
    ⟨side r w hw valid.1 hn' hx l j key, side r w hw valid.2 hn' hy l j key⟩⟩

theorem speedup : Goal := ⟨204 / 35, by norm_num, explicit_speed⟩

end GeometricAggregation

end MultirateClosSpeedup

theorem BR.solution : Boundless.Problems.Curated.MultirateClosConstantSpeedup.Goal :=
  MultirateClosSpeedup.speedup
