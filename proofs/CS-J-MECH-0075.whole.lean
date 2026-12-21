import Boundless.Problems.ReserveLean.W53TemporalFairness

-- Chen, Temporal Fair Division: Simultaneous Guarantees for Goods and Chores,
-- arXiv:2611.23782, Section 6. Signed additive values in arbitrary order.

open Finset BoundlessResearch.Round53.TemporalFairness
namespace Ledger
variable {n m : ℕ}
abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Table (n : ℕ) := Fin n → Row n
abbrev Slot (n : ℕ) := Fin n → ℕ

def places (p : Slot n) : Prop := Function.Injective p ∧ ∀ i, p i < n
noncomputable def rank (b : Row n) (z : ℝ) := (univ.filter fun j => b j < z).card

lemma smallest [NeZero n] (b : Row n) : ∃ k, ∀ j, b k ≤ b j := by
  obtain ⟨k,_,hk⟩ := exists_min_image univ b univ_nonempty
  exact ⟨k,fun j => hk j (mem_univ j)⟩
lemma biggest [NeZero n] (b : Row n) : ∃ k, ∀ j, b j ≤ b k := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ b univ_nonempty
  exact ⟨k,fun j => hk j (mem_univ j)⟩

lemma witness (b : Row n) (z : ℝ) (h : rank b z < n) : ∃ j, z ≤ b j := by
  by_contra! he
  unfold rank at h
  rw [filter_true_of_mem (fun j _ => he j),card_univ,Fintype.card_fin] at h
  omega

lemma up (p : Slot n) (hp : places p) (a : Fin n) :
    places (fun i => if i = a then 0 else if p i < p a then p i + 1 else p i) := by
  constructor
  · intro i j hij
    have h1 : i ≠ a → p i ≠ p a := fun h h' => h (hp.1 h')
    have h2 : j ≠ a → p j ≠ p a := fun h h' => h (hp.1 h')
    apply hp.1
    dsimp at hij
    split_ifs at hij <;> subst_vars <;> omega
  · intro i
    have := hp.2 i
    have := hp.2 a
    dsimp
    split_ifs <;> omega

lemma down (p : Slot n) (hp : places p) (a : Fin n) :
    places (fun i => if i = a then n-1 else if p a < p i then p i - 1 else p i) := by
  constructor
  · intro i j hij
    have hi := hp.2 i
    have hj := hp.2 j
    have ha := hp.2 a
    have h1 : i ≠ a → p i ≠ p a := fun h h' => h (hp.1 h')
    have h2 : j ≠ a → p j ≠ p a := fun h h' => h (hp.1 h')
    apply hp.1
    dsimp at hij
    split_ifs at hij <;> subst_vars <;> omega
  · intro i
    have := hp.2 i
    dsimp
    split_ifs <;> omega

lemma earliest [NeZero n] (p : Slot n) (hp : places p) : ∃ i, p i = 0 := by
  have h : univ.image p = range n := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => mem_range.mpr (hp.2 i))
    (by rw [card_range,card_image_of_injective _ hp.1,card_univ,Fintype.card_fin])
  obtain ⟨i,_,hi⟩ := mem_image.mp (show 0 ∈ univ.image p by rw [h];simp [NeZero.pos n])
  exact ⟨i,hi⟩

def update (b : Row n) (k : Fin n) (w : ℝ) : Row n :=
  fun j => if j = k then b j + w else b j

lemma rise (b : Row n) (k : Fin n) (w z : ℝ) :
    rank b z ≤ rank (update b k w) z + 1 := by
  let S := univ.filter fun j => update b k w j < z
  have h : (univ.filter fun j => b j < z) ⊆ insert k S := by
    intro j hj
    by_cases e : j = k
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,by
      simpa [update,e] using (mem_filter.mp hj).2⟩))
  exact (card_le_card h).trans (card_insert_le _ _)

lemma steady (b : Row n) (k : Fin n) (w z : ℝ) (h : ¬(0 < w ∧ z ≤ b k + w)) :
    rank b z ≤ rank (update b k w) z := by
  apply card_le_card
  intro j hj
  have h1 := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases e : j = k
  · subst j; simp only [update,ite_true]
    exact lt_of_not_ge fun he => h ⟨by linarith,he⟩
  simp [update,e,h1]

lemma fall (b : Row n) (k : Fin n) (w z : ℝ) (hz : z ≤ b k) (h : b k+w < z) :
    rank b z < rank (update b k w) z := by
  apply card_lt_card
  constructor
  · intro j hj
    have h1 := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by unfold update; split <;> subst_vars <;> assumption⟩
  · intro he
    exact hz.not_gt (mem_filter.mp (he (show k ∈ univ.filter (fun j => update b k w j < z)
      from mem_filter.mpr ⟨mem_univ _,by simpa [update] using h⟩))).2

def Extreme (b : Table n) (k : Fin n → Fin n) (w : Row n) : Prop :=
  ∀ i j, (0 ≤ w i → b i (k i) ≤ b i j) ∧ (w i < 0 → b i j ≤ b i (k i))

noncomputable def prior (b : Table n) (k : Fin n → Fin n) (w z : Row n) (a i : Fin n) : ℝ :=
  if i = a then if w i < 0 then b i (k i) else z i - w i else z i

-- Moving the recipient to one end of the slot order leaves every other
-- row enough room for the change in its number of entries below target.
lemma reverse_step [NeZero n] (b : Table n) (k : Fin n → Fin n) (w z : Row n)
    (he : Extreme b k w) (p : Slot n) (hp : places p)
    (hr : ∀ i, rank (update (b i) (k i) (w i)) (z i) ≤ p i) :
    ∃ (a : Fin n) (q : Slot n), places q ∧
      (w a < 0 → z a ≤ b a (k a) + w a) ∧
      ∀ i, rank (b i) (prior b k w z a i) ≤ q i := by
  let P := fun i => 0 < w i ∧ z i ≤ b i (k i) + w i
  by_cases ex : ∃ i, P i
  · obtain ⟨i,hi⟩ := ex
    obtain ⟨a,ha,hm⟩ := exists_max_image (univ.filter P) p
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨hw,hz⟩ := (mem_filter.mp ha).2
    refine ⟨a,_,up p hp a,fun _ => hz,?_⟩
    intro j
    by_cases hj : j = a
    · subst j
      simp only [prior,ite_true,not_lt.mpr hw.le,ite_false]
      have hh (l : Fin n) : ¬ b a l < z a - w a := by linarith [(he a l).1 hw.le]
      simp [rank,hh]
    simp only [prior,hj,ite_false]
    split
    · exact (rise _ _ _ _).trans (Nat.add_le_add_right (hr j) 1)
    · rename_i hn
      have hnj : ¬ P j := fun hj' => hn (lt_of_le_of_ne
        (hm j (mem_filter.mpr ⟨mem_univ _,hj'⟩)) (fun e => hj (hp.1 e)))
      exact (steady _ _ _ _ hnj).trans (hr j)
  have hs (i : Fin n) := (steady _ _ _ _ (show ¬ P i from fun h => ex ⟨i,h⟩)).trans (hr i)
  by_cases nonneg : ∃ a, 0 ≤ w a
  · obtain ⟨a,ha⟩ := nonneg
    refine ⟨a,p,hp,fun h => False.elim (ha.not_gt h),?_⟩
    intro i
    by_cases e : i = a
    · subst i
      simp only [prior,ite_true,not_lt.mpr ha,ite_false]
      refine le_trans ?_ (hs a)
      apply card_le_card
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,by linarith [(mem_filter.mp hj).2]⟩
    simpa [prior,e] using hs i
  push Not at nonneg
  have hmax (i) : z i ≤ b i (k i) := by
    obtain ⟨j,hj⟩ := witness _ _ ((hs i).trans_lt (hp.2 i))
    exact hj.trans ((he i j).2 (nonneg i))
  let E := fun i => z i ≤ b i (k i) + w i
  have drop (i) (hi : ¬ E i) : rank (b i) (z i) < p i :=
    (fall _ _ _ _ (hmax i) (lt_of_not_ge hi)).trans_le (hr i)
  obtain ⟨l,hl⟩ := earliest p hp
  have hel : E l := by
    by_contra h
    have := drop l h
    omega
  obtain ⟨a,ha,hm⟩ := exists_max_image (univ.filter E) p
    ⟨l,mem_filter.mpr ⟨mem_univ _,hel⟩⟩
  refine ⟨a,_,down p hp a,fun _ => (mem_filter.mp ha).2,?_⟩
  intro i
  by_cases e : i = a
  · subst i
    simp only [prior,ite_true,nonneg a]
    have ht : rank (b a) (b a (k a)) < n := by
      have hu : (univ.filter (fun j => b a j < b a (k a))) ⊂ univ := by
        refine ⟨filter_subset _ _,fun h => ?_⟩
        exact (lt_irrefl _) (mem_filter.mp (h (mem_univ (k a)))).2
      simpa [rank] using card_lt_card hu
    omega
  simp only [prior,e,ite_false]
  split
  · rename_i hg
    have := drop i (fun hi => hg.not_ge (hm i (mem_filter.mpr ⟨mem_univ _,hi⟩)))
    omega
  exact hs i


def Close (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) (t : ℕ) (i : Fin n) (y : ℝ) : Prop :=
  y ≤ utility (v i) (bundle a i t) ∨
  (∃ g ∈ arrived m t, a g ≠ i ∧ 0 < v i g ∧
    y ≤ utility (v i) (bundle a i t) + v i g) ∨
  (∃ g ∈ bundle a i t, v i g < 0 ∧ y ≤ utility (v i) (bundle a i t) - v i g)

variable {v : Fin n → Fin m → ℝ} {a : Fin m → Fin n}
  {i : Fin n} {t : ℕ} {y : ℝ}

lemma transport {d : Fin m → Fin n} {u : ℕ} {x : ℝ}
    (h : Close v a t i y) (ht : t ≤ u) (hd : ∀ g ∈ arrived m t, d g = a g)
    (hx : x ≤ y)
    (hu : utility (v i) (bundle a i t) ≤ utility (v i) (bundle d i u)) :
    Close v d u i x := by
  have sub : arrived m t ⊆ arrived m u := by
    intro g hg
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hg).2 ht⟩
  rcases h with h|⟨g,hg,hne,hp,hle⟩|⟨g,hg,hn,hle⟩
  · exact Or.inl (hx.trans (h.trans hu))
  · exact Or.inr (Or.inl ⟨g,sub hg,by rw [hd g hg];exact hne,hp,by linarith⟩)
  · obtain ⟨hg',hi⟩ := mem_filter.mp hg
    exact Or.inr (Or.inr ⟨g,mem_filter.mpr ⟨sub hg',(hd g hg').trans hi⟩,hn,by linarith⟩)

lemma total_step (v : Fin m → ℝ) (g : Fin m) :
    utility v (arrived m (g.val+1)) = v g + utility v (arrived m g.val) := by
  have hh : arrived m (g.val+1) = insert g (arrived m g.val) := by
    ext j
    simp [arrived,Fin.ext_iff]
    omega
  rw [hh,utility,sum_insert (by simp [arrived])]
  rfl

lemma frame (a : Fin m → Fin n) (g : Fin m) (r : Fin n) {s : ℕ} (hs : s ≤ g.val)
    (x : Fin m) (hx : x ∈ arrived m s) : Function.update a g r x = a x := by
  have ne : x ≠ g := by
    have : x.val < s := (mem_filter.mp hx).2
    intro e
    subst x
    omega
  exact Function.update_of_ne ne _ _

lemma old_bundle (a : Fin m → Fin n) (g : Fin m) (r i : Fin n) {s : ℕ}
    (hs : s ≤ g.val) : bundle (Function.update a g r) i s = bundle a i s := by
  exact filter_congr (fun x hx => by rw [frame a g r hs x hx])

lemma own_step (v : Fin m → ℝ) (a : Fin m → Fin n) (g : Fin m) (r i : Fin n) :
    utility v (bundle (Function.update a g r) i (g.val+1)) =
    utility v (bundle a i g.val) + if i = r then v g else 0 := by
  have hh : arrived m (g.val+1) = insert g (arrived m g.val) := by
    ext j
    simp [arrived,Fin.ext_iff]
    omega
  unfold bundle
  rw [hh,filter_insert]
  have hb := old_bundle a g r i (le_refl g.val)
  unfold bundle at hb
  rw [hb,Function.update_self]
  by_cases e : i = r
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,utility,sum_insert (by simp [arrived]),add_comm]
    rfl
  rw [ite_eq_right (Ne.symm e),ite_eq_right e,add_zero]

lemma contribute (b : Row n) (k : Fin n) (w : ℝ) :
    ∑ j, update b k w j = w + ∑ j, b j := by
  have he (j) : update b k w j = (if j = k then w else 0) + b j := by
    unfold update
    split <;> simp [add_comm]
  simp_rw [he]
  rw [sum_add_distrib, sum_eq_single k]
  · rw [ite_eq_left rfl]
  · intro j _ h
    exact ite_eq_right h
  · intro h
    exact False.elim (h (mem_univ _))

lemma avg [NeZero n] (b : Row n) (h : ∀ j, Close v a t i (b j))
    (hs : ∑ j, b j = utility (v i) (arrived m t)) :
    Close v a t i (utility (v i) (arrived m t) / (n : ℝ)) := by
  obtain ⟨k,hk⟩ := biggest b
  have hh := sum_le_sum (s := univ) (fun j _ => hk j)
  rw [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at hh
  exact transport (h k) le_rfl (fun _ _ => rfl)
    ((div_le_iff₀ (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)).mpr hh) le_rfl


-- A missed positive item or a received negative item can itself
-- repair the only increase not covered by an older witness.
lemma extend (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) (g : Fin m)
    (b : Table n) (k : Fin n → Fin n) (z : Row n) (r : Fin n)
    (he : Extreme b k (fun i => v i g))
    (hr : v r g < 0 → z r ≤ b r (k r) + v r g)
    (hz : ∀ i, prior b k (fun i => v i g) z r i ≤ utility (v i) (bundle a i g.val))
    (hl : ∀ i, ∃ j, b i j ≤ utility (v i) (bundle a i g.val))
    (hc : ∀ i j, Close v a g.val i (b i j)) (i : Fin n) :
    z i ≤ utility (v i) (bundle (Function.update a g r) i (g.val+1)) ∧
    ∀ j, Close v (Function.update a g r) (g.val+1) i (update (b i) (k i) (v i g) j) := by
  have hu := own_step (v i) a g r i
  have hi := hz i
  have hf := frame a g r (le_refl g.val)
  by_cases hir : i = r
  · subst i
    rw [ite_eq_left rfl] at hu
    by_cases hn : v r g < 0
    · simp only [prior,ite_true,hn] at hi
      refine ⟨by linarith [hr hn],fun j => Or.inr (Or.inr ⟨g,by simp [bundle,arrived],hn,?_⟩)⟩
      have hj := (he r j).2 hn
      unfold update
      split <;> linarith
    simp only [prior,ite_true,hn,ite_false] at hi
    refine ⟨by linarith,fun j => ?_⟩
    by_cases ej : j = k r
    · obtain ⟨l,hl'⟩ := hl r
      have := (he r l).1 (le_of_not_gt hn)
      apply Or.inl
      rw [ej,update,ite_eq_left rfl]
      linarith
    rw [update,ite_eq_right ej]
    exact transport (hc r j) (Nat.le_succ _) hf le_rfl (by linarith)
  rw [ite_eq_right hir,add_zero] at hu
  simp only [prior,hir,ite_false] at hi
  refine ⟨hi.trans hu.ge,fun j => ?_⟩
  by_cases h : j = k i ∧ 0 < v i g
  · obtain ⟨l,hl'⟩ := hl i
    have := (he i l).1 h.2.le
    refine Or.inr (Or.inl ⟨g,by simp [arrived],by simpa using Ne.symm hir,h.2,?_⟩)
    rw [h.1,update,ite_eq_left rfl]
    linarith
  apply transport (hc i j) (Nat.le_succ _) hf _ hu.ge
  unfold update
  split
  · rename_i hj
    exact add_le_of_nonpos_right (le_of_not_gt (fun hv => h ⟨hj,hv⟩))
  exact le_rfl

def Good (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) (t : ℕ) : Prop :=
  ∀ u ≤ t, ∀ i, Close v a u i (utility (v i) (arrived m u) / (n : ℝ))

-- Construct the virtual table forward and solve its threshold demands
-- backward. Clipping each demand at the row minimum preserves rank.
lemma plan [NeZero n] (v : Fin n → Fin m → ℝ) (t : ℕ) (ht : t ≤ m) :
    ∃ b : Table n, (∀ i, ∑ j, b i j = utility (v i) (arrived m t)) ∧
      ∀ (z : Row n) (p : Slot n), places p → (∀ i, rank (b i) (z i) ≤ p i) →
        ∃ a : Fin m → Fin n, Good v a t ∧
          (∀ i, z i ≤ utility (v i) (bundle a i t)) ∧ ∀ i j, Close v a t i (b i j) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => 0,by simp [utility,arrived],?_⟩
    intro z p hp hr
    refine ⟨fun _ => 0,?_,?_,?_⟩
    · intro u hu i
      have : u = 0 := by omega
      exact Or.inl (by simp [this,utility,arrived,bundle])
    · intro i
      obtain ⟨j,hj⟩ := witness _ _ ((hr i).trans_lt (hp.2 i))
      simpa [utility,bundle,arrived] using hj
    · exact fun _ _ => Or.inl (by simp [utility,bundle,arrived])
  | succ t ih =>
    let g : Fin m := ⟨t,ht⟩
    let w := fun i => v i g
    obtain ⟨b,hs,ih⟩ := ih (by omega)
    have pick (i : Fin n) : ∃ k, ∀ j, (0 ≤ w i → b i k ≤ b i j) ∧ (w i < 0 → b i j ≤ b i k) := by
      rcases le_or_gt 0 (w i) with h|h
      · obtain ⟨k,hk⟩ := smallest (b i)
        exact ⟨k,fun j => ⟨fun _ => hk j,fun hn => False.elim (h.not_gt hn)⟩⟩
      obtain ⟨k,hk⟩ := biggest (b i)
      exact ⟨k,fun j => ⟨fun hn => False.elim (h.not_ge hn),fun _ => hk j⟩⟩
    choose k hk using pick
    let B := fun i => update (b i) (k i) (w i)
    have hsum (i) : ∑ j, B i j = utility (v i) (arrived m (t+1)) := by
      change ∑ j, update (b i) (k i) (w i) j = utility (v i) (arrived m (g.val+1))
      rw [contribute,hs,total_step]
    refine ⟨B,hsum,?_⟩
    intro z p hp hr
    obtain ⟨r,q,hq,hz,hu⟩ := reverse_step b k w z hk p hp hr
    choose l hl using fun i => smallest (b i)
    let old := prior b k w z r
    let Z := fun i => max (old i) (b i (l i))
    have hZ (i) : rank (b i) (Z i) ≤ q i := by
      refine le_trans ?_ (hu i)
      apply card_le_card
      intro j hj
      have h := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,(lt_max_iff.mp h).resolve_right (hl i j).not_gt⟩
    obtain ⟨a,ha,ho,hc⟩ := ih Z q hq hZ
    have hstep := extend v a g b k z r hk hz
      (fun i => le_trans (le_max_left _ _) (ho i))
      (fun i => ⟨l i,le_trans (le_max_right _ _) (ho i)⟩) hc
    refine ⟨Function.update a g r,?_,fun i => (hstep i).1,fun i => (hstep i).2⟩
    intro u hu' i
    rcases Nat.eq_or_lt_of_le hu' with h|h
    · subst u
      exact avg (B i) (hstep i).2 (hsum i)
    have ht' : u ≤ g.val := Nat.le_of_lt_succ h
    exact transport (ha u ht' i) le_rfl (frame a g r ht') le_rfl (by rw [old_bundle a g r i ht'])

end Ledger

theorem BR.solution : BoundlessResearch.Round53.TemporalFairness.MixedMannaTemporalPROP1 := by
  intro n hn m v
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨b,_,h⟩ := Ledger.plan v m le_rfl
  choose j hj using fun i => Ledger.smallest (b i)
  have hr (i) : Ledger.rank (b i) (b i (j i)) ≤ i.val := by
    have hh (l) := (hj i l).not_gt
    simp [Ledger.rank,hh]
  obtain ⟨a,ha,_⟩ := h (fun i => b i (j i)) Fin.val ⟨Fin.val_injective,fun i => i.isLt⟩ hr
  exact ⟨a,ha⟩
