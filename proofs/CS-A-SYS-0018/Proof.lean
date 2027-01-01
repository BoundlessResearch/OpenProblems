import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Boundless.Problems.Curated.SymmetricStorageAllocation
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Storage
open Finset Boundless.Problems.Curated.SymmetricStorageAllocation
theorem reduce {n r : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hr : 1 ≤ r) (hn : r ≤ n) (low : r*T < n)
    (hx : Feasible T x) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ (∃ i, y i = 0) ∧ recovery r y = recovery r x ∧
      ((∀ i, 0 < x i) → ∑ i, y i < ∑ i, x i) := by
  classical
  obtain ⟨i,_,hi⟩ := exists_min_image univ x ⟨⟨0,by omega⟩,mem_univ _⟩
  have mn (j) : x i ≤ x j := hi j (mem_univ _)
  have a : (n:ℝ)*x i ≤ ∑ j, x j := by
    simpa using sum_le_sum (s := univ) fun j _ => mn j
  have b : (r:ℝ)*(∑ j, x j) < n :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 (by positivity)) low
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have d : 0 < 1 - r*x i := by
    apply pos_of_mul_pos_right _ np.le
    nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) r)]
  let y := fun j => (x j - x i)/(1 - r*x i)
  have eq (s : Finset (Fin n)) :
      ∑ j ∈ s, y j = ((∑ j ∈ s, x j) - s.card*x i)/(1 - r*x i) := by
    simp [y,div_eq_mul_inv,← sum_mul,sum_sub_distrib]
  have total : ∑ j, y j ≤ ∑ j, x j := by
    rw [eq,card_univ,Fintype.card_fin,div_le_iff₀ d]
    nlinarith [mul_le_mul_of_nonneg_right b.le (hx.1 i)]
  refine ⟨y,⟨fun j => div_nonneg (sub_nonneg.mpr (mn j)) d.le,total.trans hx.2⟩,
    ⟨i,by simp [y]⟩,?_,?_⟩
  · unfold recovery
    congr 3
    ext S
    simp only [mem_filter]
    by_cases e : S.card = r
    · rw [eq,e,le_div_iff₀ d]
      simp
    · simp [e]
  · intro h
    rw [eq,card_univ,Fintype.card_fin,div_lt_iff₀ d]
    nlinarith [mul_lt_mul_of_pos_right b (h i)]
end Storage

namespace Storage
open Matrix
theorem complement {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ)
    (hx : ∀ i, ∑ j, A i j * x j = 1) :
    (A - Matrix.of (fun _ _ => (1:ℝ))).det = A.det * (1 - ∑ i, x i) := by
  let U := replicateCol Unit x
  let V := replicateRow Unit (fun _ : Fin k => (1:ℝ))
  have prod : A * U = Matrix.of (fun _ _ => (1:ℝ)) := by
    ext i j
    simpa [U,Matrix.mul_apply] using hx i
  have eq : A * (1 - U * V) = A - Matrix.of (fun _ _ => (1:ℝ)) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,prod]
    congr 1
    ext i j
    simp [V,Matrix.mul_apply]
  rw [← eq,Matrix.det_mul,Matrix.det_one_sub_mul_comm,Matrix.det_unique (1 - V * U)]
  simp [U,V,Matrix.mul_apply]
end Storage

namespace Storage
open Matrix
theorem massBound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ)
    (hx : ∀ i, ∑ j, A i j * x j = 1)
    (M : ℝ) (ha : |A.det| ≤ M)
    (hb : |(A - Matrix.of (fun _ _ => (1:ℝ))).det| ≤ M) :
    |A.det| * (∑ i, x i) ≤ 2*M := by
  rw [complement A x hx,abs_mul] at hb
  have h := mul_le_mul_of_nonneg_left (neg_le_abs (1 - ∑ i, x i)) (abs_nonneg A.det)
  linarith
end Storage

namespace Storage
open Finset
theorem prefixCut {I J : Type} [Fintype I] [Fintype J]
    (a : I → J → ℝ) (g : J → ℝ) (c : I → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hc : ∀ i, 0 ≤ c i) (somePos : ∃ i, 0 < c i)
    (cut : ∀ j, ∑ i, c i * a i j ≤ 0) :
    ¬ ∀ i, 0 < c i → 0 < ∑ j, a i j * g j := by
  intro wins
  have pos : 0 < ∑ i, c i * (∑ j, a i j * g j) := by
    apply sum_pos'
    · intro i _
      rcases (hc i).eq_or_lt with h|h
      · simp [← h]
      exact (mul_pos h (wins i h)).le
    · obtain ⟨i,h⟩ := somePos
      exact ⟨i,mem_univ _,mul_pos h (wins i h)⟩
  simp_rw [mul_sum,← mul_assoc] at pos
  rw [sum_comm] at pos
  simp_rw [← sum_mul] at pos
  exact pos.not_ge (sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (cut j) (hg j))

theorem expansion {n : ℕ} (g : Fin n → ℝ) (s : Finset (Fin n)) (q : ℝ) :
    (∑ i ∈ s, ∑ j : Fin n, if i ≤ j then g j else 0) -
    q * (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then g j else 0) =
    ∑ j, (((s.filter fun i => i ≤ j).card : ℝ) -
      q * ((univ.filter fun i => i ≤ j).card : ℝ)) * g j := by
  rw [sum_comm,sum_comm (s := univ) (t := univ),mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp_rw [← sum_filter,sum_const,nsmul_eq_mul]
  ring
end Storage

namespace Storage
open Finset Boundless.Problems.Curated.SymmetricStorageAllocation
open Classical in
noncomputable def hits {n : ℕ} (r : ℕ) (x : Fin n → ℝ) (a : ℝ) :=
  (univ.filter fun S : Finset (Fin n) => S.card = r ∧ a ≤ ∑ i ∈ S, x i).card

open Classical in
noncomputable def above {n : ℕ} (r : ℕ) (x : Fin n → ℝ) (q : ℝ) :=
  (univ.filter fun S : Finset (Fin n) =>
    S.card = r ∧ q * (∑ i, x i) < ∑ i ∈ S, x i).card

theorem thresholdReduction {n r : ℕ}
    (envelope : ∀ j : ℕ, 1 ≤ j → j ≤ n.choose r →
      ∃ (q : ℝ) (z : Fin n → ℝ), 0 ≤ q ∧ Feasible 1 z ∧ Symmetric z ∧
        j ≤ hits r z q ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → above r x q < j)
    {T : ℝ} (ht : 0 ≤ T) (x : Fin n → ℝ) (hx : Feasible T x) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y := by
  classical
  have mono (y : Fin n → ℝ) (h : hits r x 1 ≤ hits r y 1) :
      recovery r x ≤ recovery r y := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  by_cases h : hits r x 1 = 0
  · exact ⟨fun _ => 0,⟨fun _ => le_rfl,by simpa⟩,⟨0,fun _ => Or.inl rfl⟩,
      mono _ (h ▸ Nat.zero_le _)⟩
  obtain ⟨q,z,hq,hz,⟨c,hc⟩,hj,upper⟩ :=
    envelope (hits r x 1) (by omega) (by
      have sub : (univ.filter fun S : Finset (Fin n) => S.card = r ∧ 1 ≤ ∑ i ∈ S, x i) ⊆
          powersetCard r (univ : Finset (Fin n)) := by
        intro S hS
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hS).2.1⟩
      simpa [hits,card_powersetCard] using card_le_card sub)
  have tq : 1 ≤ T*q := by
    by_contra! bad
    have lt : q * (∑ i, x i) < 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hq]
    apply (upper x hx.1).not_ge
    apply card_le_card
    intro S hS
    simp only [mem_filter] at hS ⊢
    exact ⟨hS.1,hS.2.1,lt.trans_le hS.2.2⟩
  refine ⟨fun i => T*z i,⟨fun i => mul_nonneg ht (hz.1 i),?_⟩,⟨T*c,?_⟩,mono _ (hj.trans ?_)⟩
  · rw [← mul_sum]
    simpa using mul_le_mul_of_nonneg_left hz.2 ht
  · intro i
    rcases hc i with e|e <;> simp [e]
  · apply card_le_card
    intro S hS
    simp only [mem_filter] at hS ⊢
    refine ⟨hS.1,hS.2.1,?_⟩
    rw [← mul_sum]
    exact tq.trans (mul_le_mul_of_nonneg_left hS.2.2 ht)
end Storage

namespace Storage
open Finset Boundless.Problems.Curated.SymmetricStorageAllocation
theorem fourteen (cut : ∀ x : Fin 14 → ℝ, (∀ i, 0 ≤ x i) → above 5 x (4/11) < 1317)
    (x : Fin 14 → ℝ) (hx : Feasible (8/3) x) : recovery 5 x ≤ 94/143 := by
  classical
  have le : hits 5 x 1 ≤ above 5 x (4/11) := by
    apply card_le_card
    intro S hS
    simp only [mem_filter] at hS ⊢
    exact ⟨hS.1,hS.2.1,by linarith [hS.2.2,hx.2]⟩
  have b : hits 5 x 1 ≤ 1316 := Nat.lt_succ_iff.mp (le.trans_lt (cut x hx.1))
  have c : (hits 5 x 1 : ℝ) ≤ 1316 := by exact_mod_cast b
  change (hits 5 x 1 : ℝ) / (Nat.choose 14 5 : ℝ) ≤ _
  rw [show Nat.choose 14 5 = 2002 by decide]
  linarith
end Storage

namespace Storage
open Finset Boundless.Problems.Curated.SymmetricStorageAllocation
variable {n r : ℕ} {T : ℝ} {x : Fin n → ℝ}

def atom (i j : Fin n) : ℝ := if j = i then 1 else 0

theorem atom_ok (i : Fin n) (ht : 1 ≤ T) :
    Feasible T (atom i) ∧ Symmetric (atom i) := by
  refine ⟨⟨fun j => ?_,by simpa [atom]⟩,1,fun j => ?_⟩
  · unfold atom;split <;> norm_num
  · unfold atom;split <;> simp

theorem atom_count (i : Fin n) (hr : 1 ≤ r) :
    (n-1).choose (r-1) ≤ hits r (atom i) 1 := by
  classical
  let U := powersetCard (r-1) (univ.erase i)
  have eq : U.card = (n-1).choose (r-1) := by simp [U,card_powersetCard]
  rw [← eq]
  have e (s : Finset (Fin n)) (hs : s ∈ U) : i ∉ s :=
    fun h => (mem_erase.mp ((mem_powersetCard.mp hs).1 h)).1 rfl
  apply card_le_card_of_injOn (fun s => insert i s)
  · intro s hs
    have a := (mem_powersetCard.mp hs).2
    simp [card_insert_of_notMem (e s hs),a,atom,Nat.sub_add_cancel hr]
  · intro a ha b hb he
    have g := congrArg (fun s : Finset (Fin n) => s.erase i) he
    simpa [e a ha,e b hb] using g

theorem lowHalf (hx : Feasible T x) (ht : 1 ≤ T) (lt : T < 2)
    (hr : 1 ≤ r) (half : 2*r ≤ n) (i : Fin n) :
    Feasible T (atom i) ∧ Symmetric (atom i) ∧ recovery r x ≤ recovery r (atom i) := by
  classical
  let W := univ.filter fun S : Finset (Fin n) => S.card = r ∧ 1 ≤ ∑ j ∈ S, x j
  have inter : (W : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb dis
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ (a ∪ b)) (fun j _ _ => hx.1 j)
    rw [sum_union dis] at h
    linarith [(mem_filter.mp ha).2.2,(mem_filter.mp hb).2.2,hx.2]
  have sz : (W : Set (Finset (Fin n))).Sized r := fun _ h => (mem_filter.mp h).2.1
  have bound := erdos_ko_rado inter sz (by omega)
  exact ⟨(atom_ok i ht).1,(atom_ok i ht).2,div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (bound.trans (atom_count i hr))) (Nat.cast_nonneg _)⟩

theorem smallExcess (hx : Feasible T x) (ht : 1 ≤ T) (hr : 1 ≤ r)
    (hn : r ≤ n) (low : r*(T-1) < 1) :
    ∃ i : Fin n, Feasible T (atom i) ∧ Symmetric (atom i) ∧ recovery r x ≤ recovery r (atom i) := by
  classical
  obtain ⟨i,_,hi⟩ := exists_max_image univ x ⟨⟨0,by omega⟩,mem_univ _⟩
  refine ⟨i,(atom_ok i ht).1,(atom_ok i ht).2,div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)⟩
  intro s hs
  obtain ⟨_,sz,win⟩ := mem_filter.mp hs
  have mem : i ∈ s := by
    by_contra no
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ (insert i s))
      (fun j _ _ => hx.1 j)
    rw [sum_insert no] at h
    have le : x i ≤ T-1 := by linarith [hx.2]
    have b := sum_le_sum (s := s) fun j _ => (hi j (mem_univ j)).trans le
    rw [sum_const,sz,nsmul_eq_mul] at b
    linarith
  simp [atom,sz,mem]

theorem regimes (hx : Feasible T x) (hr : 1 ≤ r) (hn : r ≤ n)
    (casesCovered : T < 1 ∨ r*T ≥ n ∨ (T < 2 ∧ 2*r ≤ n) ∨ r*(T-1) < 1) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y := by
  classical
  by_cases low : T < 1
  · have ht := (sum_nonneg (s := univ) fun i _ => hx.1 i).trans hx.2
    refine ⟨fun _ => 0,⟨fun _ => le_rfl,by simpa⟩,⟨0,fun _ => Or.inl rfl⟩,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)⟩
    intro s hs
    have b := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun j _ _ => hx.1 j)
    exact False.elim (low.not_ge (((mem_filter.mp hs).2.2.trans b).trans hx.2))
  by_cases high : (n:ℝ) ≤ r*T
  · refine ⟨fun _ => 1/(r:ℝ),⟨fun _ => by positivity,?_⟩,⟨1/r,fun _ => Or.inr rfl⟩,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)⟩
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      linarith
    · intro s hs
      have sz := (mem_filter.mp hs).2.1
      simp [sz,show (r:ℝ) ≠ 0 by positivity]
  rcases casesCovered with h|h|⟨lt,half⟩|h
  · contradiction
  · contradiction
  · let i : Fin n := ⟨0,by omega⟩
    exact ⟨atom i,lowHalf hx (le_of_not_gt low) lt hr half i⟩
  · obtain ⟨i,g⟩ := smallExcess hx (le_of_not_gt low) hr hn h
    exact ⟨atom i,g⟩

theorem singleRead (hx : Feasible T x) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery 1 x ≤ recovery 1 y := by
  classical
  let y := fun i => if 1 ≤ x i then (1:ℝ) else 0
  refine ⟨y,⟨?_,?_⟩,⟨1,?_⟩,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)⟩
  · intro i; unfold y; split <;> norm_num
  · apply le_trans _ hx.2
    apply sum_le_sum
    intro i _
    unfold y
    split
    · assumption
    · exact hx.1 i
  · intro i; unfold y; split <;> simp
  · intro s hs
    obtain ⟨_,sz,g⟩ := mem_filter.mp hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz
    simp only [sum_singleton] at g
    simp [y]; exact ⟨i,mem_filter.mpr ⟨mem_singleton_self _,g⟩⟩

theorem boundaryReads (hx : Feasible T x) (hr : 1 ≤ r) (hn : r ≤ n)
    (boundary : r = 1 ∨ 2*r = n ∨ n ≤ r+1) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y := by
  rcases boundary with e|e|e
  · subst r;exact singleRead hx
  · apply regimes hx hr hn
    by_cases t : T < 2
    · exact Or.inr (Or.inr (Or.inl ⟨t,e.le⟩))
    right;left
    rw [← e]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt t) (Nat.cast_nonneg (α := ℝ) r)]
  · apply regimes hx hr hn
    have b : (n:ℝ) ≤ r+1 := by exact_mod_cast e
    by_cases t : (n:ℝ) ≤ r*T
    · exact Or.inr (Or.inl t)
    right;right;right;linarith

theorem pairCut (hx : Feasible T x) {k : ℕ} (kn : k < n) (ht : 2*T < k+1) :
    ∃ a : ℕ, 2*a ≤ k ∧ ∃ H M : Finset (Fin n), H.card = a ∧ M.card = k-2*a ∧
      ∀ u v, 1 ≤ x u + x v → u ∈ H ∨ v ∈ H ∨ (u ∈ M ∧ v ∈ M) := by
  classical
  let e := Tuple.sort (fun j => -x j)
  have anti : Antitone (x ∘ e) := by
    intro i j h
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -x j) h)
  let f : Fin (k+1) → Fin n := fun i => e ⟨i.val,by omega⟩
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val n) (e.injective h))
  have total : ∑ i, x (f i) ≤ T := by
    rw [← sum_image inj.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hx.1 i)).trans hx.2
  have bad : ∃ i, x (f i) + x (f (Fin.revPerm i)) < 1 := by
    by_contra! h
    have c := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_add_distrib,Equiv.sum_comp Fin.revPerm (fun i => x (f i))] at c
    simp at c
    linarith
  obtain ⟨i,hi⟩ := bad
  let j := Fin.revPerm i
  have ij : i.val+j.val = k := by change i.val+i.rev.val = k; rw [Fin.val_rev];omega
  let a := min i.val j.val
  let b := max i.val j.val
  have ab : a+b = k := by unfold a b;omega
  have al : a ≤ b := min_le_max
  let pre (d : ℕ) := univ.filter fun u => (e.symm u).val < d
  have card (d : ℕ) (hd : d ≤ n) : (pre d).card = d := by
    let g : Fin d → Fin n := fun t => e ⟨t.val,by omega⟩
    have gi : Function.Injective g := fun _ _ h => Fin.ext (congrArg (@Fin.val n) (e.injective h))
    have eq : pre d = univ.image g := by
      ext u
      simp only [pre,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hu
        exact ⟨⟨_,hu⟩,e.apply_symm_apply u⟩
      · rintro ⟨t,rfl⟩
        simp [g]
    rw [eq,card_image_of_injective _ gi,card_univ,Fintype.card_fin]
  have sub : pre a ⊆ pre b := fun _ h => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 al⟩
  refine ⟨a,by omega,pre a,pre b \ pre a,card a (by omega),?_,?_⟩
  · rw [card_sdiff_of_subset sub,card b (by omega),card a (by omega)];omega
  intro u v win
  by_cases hu : u ∈ pre a
  · exact Or.inl hu
  by_cases hv : v ∈ pre a
  · exact Or.inr (Or.inl hv)
  have loss (p q : Fin n) (hp : p ∉ pre a) (hq : q ∉ pre b) : x p + x q < 1 := by
    simp [pre] at hp hq
    have bound (t : Fin (k+1)) (z : Fin n) (h : t.val ≤ (e.symm z).val) : x z ≤ x (f t) := by
      have w := anti (show (⟨t.val,by omega⟩ : Fin n) ≤ e.symm z from h)
      simpa [Function.comp,f] using w
    change x (f i) + x (f j) < 1 at hi
    unfold a at hp
    unfold b at hq
    rcases le_total i.val j.val with h|h
    · exact lt_of_le_of_lt (add_le_add (bound i p (by omega)) (bound j q (by omega))) hi
    · rw [add_comm] at hi
      exact lt_of_le_of_lt (add_le_add (bound j p (by omega)) (bound i q (by omega))) hi
  exact Or.inr (Or.inr ⟨mem_sdiff.mpr ⟨Classical.byContradiction fun h => by linarith [loss v u hv h],hu⟩,
    mem_sdiff.mpr ⟨Classical.byContradiction fun h => by linarith [loss u v hu h],hv⟩⟩)

def hit (H : Finset (Fin n)) := powersetCard 2 (univ : Finset (Fin n)) \ powersetCard 2 (univ \ H)

theorem hitCount (H : Finset (Fin n)) :
    (hit H).card + (n-H.card).choose 2 = n.choose 2 := by
  have sub : powersetCard 2 (univ \ H) ⊆ powersetCard 2 (univ : Finset (Fin n)) := by
    intro s h
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
  have h := card_sdiff_add_card_eq_card sub
  rw [card_powersetCard,card_powersetCard,card_sdiff_of_subset (subset_univ H),
    card_univ,Fintype.card_fin] at h
  exact h

theorem twiceChoose (d : ℕ) : 2*(d.choose 2) + d = d*d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem endpoints (k a m : ℕ) (kn : k ≤ n) (ha : 2*a ≤ k)
    (hm : 2*m ≤ k) (hm' : k ≤ 2*m+1) :
    n.choose 2 + (k-2*a).choose 2 ≤ (n-a).choose 2 + k.choose 2 ∨
    (n-m).choose 2 + (k-2*a).choose 2 ≤ (n-a).choose 2 := by
  have am : a ≤ m := by omega
  have eq (d : ℕ) (hd : 2*d ≤ k) :
      2*(n.choose 2) + 2*((k-2*d).choose 2) + 4*k*d =
      2*((n-d).choose 2) + 2*(k.choose 2) + 2*n*d + 3*d*d + d := by
    have p : n-d+d=n := by omega
    have q : k-2*d+2*d=k := by omega
    linarith only [p,q,congrArg (fun t : ℕ => t*d) p,congrArg (fun t : ℕ => t*d) q,twiceChoose n, twiceChoose k, twiceChoose (n-d), twiceChoose (k-2*d),
      congrArg (fun t : ℕ => t*t) p,congrArg (fun t : ℕ => t*t) q]
  have ea := eq a ha
  have em := eq m hm
  have z : (k-2*m).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [z] at em
  by_cases h : 2*n+3*a+1 ≤ 4*k
  · left
    nlinarith [Nat.mul_le_mul_right a h]
  · right
    linarith only [ea,em,Nat.mul_le_mul_right (m-a) (le_of_not_ge h),
      congrArg (fun t : ℕ => t*(2*n+3*a+1)) (Nat.sub_add_cancel am),
      congrArg (fun t : ℕ => t*(4*k)) (Nat.sub_add_cancel am),Nat.mul_le_mul_left m am]

theorem pairBound (hx : Feasible T x) (hi : ¬ (n:ℝ) ≤ 2*T) :
    (∃ k : ℕ, k < n ∧ (k:ℝ) ≤ 2*T ∧ hits 2 x 1 ≤ k.choose 2) ∨
    (∃ m : ℕ, m ≤ n ∧ (m:ℝ) ≤ T ∧ hits 2 x 1 + (n-m).choose 2 ≤ n.choose 2) := by
  classical
  have pos : 0 ≤ T := (sum_nonneg fun j _ => hx.1 j).trans hx.2
  have ex : ∃ d : ℕ, 2*T < d := ⟨n,lt_of_not_ge hi⟩
  let k := Nat.find ex - 1
  have h1 : 2*T < (Nat.find ex : ℝ) := Nat.find_spec ex
  have h2 : Nat.find ex ≤ n := Nat.find_min' ex (lt_of_not_ge hi)
  have h3 : Nat.find ex ≠ 0 := by intro h;rw [h] at h1;norm_num at h1;linarith
  have h4 : k+1 = Nat.find ex := by unfold k;omega
  have kl : (k:ℝ) ≤ 2*T := le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))
  rw [← h4,Nat.cast_add,Nat.cast_one] at h1
  obtain ⟨a,ha,H,M,ch,cm,cover⟩ := pairCut hx (by omega : k < n) h1
  let W := univ.filter fun s : Finset (Fin n) => s.card = 2 ∧ 1 ≤ ∑ i ∈ s, x i
  have ub : W.card ≤ (hit H).card + (k-2*a).choose 2 := by
    have sub : W ⊆ hit H ∪ powersetCard 2 M := by
      intro s hs
      obtain ⟨_,sz,g⟩ := mem_filter.mp hs
      obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp sz
      rw [sum_pair ne] at g
      simp [hit,ne,insert_subset_iff]
      rcases cover u v g with h|h|h <;> simp [h]
    have b := (card_le_card sub).trans (card_union_le _ _)
    rwa [card_powersetCard,cm] at b
  have hc := hitCount H
  rw [ch] at hc
  let m := k/2
  have hm : 2*m ≤ k := by unfold m;omega
  rcases endpoints (n:=n) k a m (by omega) ha hm (by unfold m;omega) with l|l
  · left
    exact ⟨k,by omega,kl,by change W.card ≤ _;omega⟩
  · right
    have b : 2*(m:ℝ) ≤ k := by exact_mod_cast hm
    exact ⟨m,by omega,by linarith,by change W.card + _ ≤ _;omega⟩

theorem pairReads (hx : Feasible T x) (hn : 2 ≤ n) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery 2 x ≤ recovery 2 y := by
  classical
  by_cases hi : (n:ℝ) ≤ 2*T
  · apply regimes hx (by decide) hn
    right;left;simpa using hi
  rcases pairBound hx hi with ⟨k,kn,kl,ub⟩|⟨m,mn,ml,ub⟩
  · obtain ⟨A,_,_,ca⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset (Fin n)))
      (show (∅ : Finset (Fin n)).card ≤ k by simp) (by simp;omega)
    let y := fun i => if i ∈ A then (1:ℝ)/2 else 0
    refine ⟨y,⟨fun i => by unfold y;split <;> norm_num,?_⟩,⟨1/2,fun i => by unfold y;split <;> simp⟩,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_trans (b := (powersetCard 2 A).card) ?_ (card_le_card ?_))) (Nat.cast_nonneg _)⟩
    · simp [y,ca];linarith
    · rw [card_powersetCard,ca];exact ub
    · intro s hs
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
      refine mem_filter.mpr ⟨mem_univ _,sz,?_⟩
      rw [sum_congr (rfl : s = s) (g := fun _ => (1:ℝ)/2) (fun i h => by simp [y,sub h]),sum_const,sz]
      norm_num
  · obtain ⟨A,_,_,ca⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset (Fin n)))
      (show (∅ : Finset (Fin n)).card ≤ m by simp) (by simp;omega)
    let y := fun i => if i ∈ A then (1:ℝ) else 0
    refine ⟨y,⟨fun i => by unfold y;split <;> norm_num,?_⟩,⟨1,fun i => by unfold y;split <;> simp⟩,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_trans (b := (hit A).card) ?_ (card_le_card ?_))) (Nat.cast_nonneg _)⟩
    · simpa [y,ca] using ml
    · have t := hitCount A
      rw [ca] at t
      change hits 2 x 1 ≤ _
      omega
    · intro s hs
      obtain ⟨p,q⟩ := mem_sdiff.mp hs
      have sz := (mem_powersetCard.mp p).2
      obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp sz
      simp [ne,insert_subset_iff] at q
      refine mem_filter.mpr ⟨mem_univ _,sz,?_⟩
      rw [sum_pair ne]
      unfold y
      split <;> split <;> first | norm_num;done | tauto

theorem omitTwo (hx : Feasible T x) (hr : 1 ≤ r) (hn : n = r+2) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y := by
  classical
  let S := ∑ i, x i
  have st : S ≤ T := hx.2
  have liftS (y : Fin n → ℝ) (hy : Feasible S y) (sy : Symmetric y)
      (b : hits r x 1 ≤ hits r y 1) :
      ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y :=
    ⟨y,⟨hy.1,hy.2.trans st⟩,sy,div_le_div_of_nonneg_right (Nat.cast_le.mpr b) (Nat.cast_nonneg _)⟩
  by_cases high : (n:ℝ) ≤ r*S
  · exact regimes hx hr (by omega) (Or.inr (Or.inl (high.trans
      (mul_le_mul_of_nonneg_left st (Nat.cast_nonneg _)))))
  by_cases low : S ≤ 1
  · obtain ⟨y,h,s,b⟩ := regimes (show Feasible S x from ⟨hx.1,le_rfl⟩) hr (by omega)
      (Or.inr (Or.inr (Or.inr (by nlinarith [Nat.cast_nonneg (α:=ℝ) r]))))
    exact ⟨y,⟨h.1,h.2.trans st⟩,s,b⟩
  have d : 0 < S-1 := by linarith
  by_cases big : ∃ i, S-1 < x i
  · obtain ⟨i,h⟩ := big
    have ok := atom_ok i (show 1 ≤ S by linarith)
    apply liftS _ ok.1 ok.2
    apply card_le_card
    intro s hs
    obtain ⟨_,sz,g⟩ := mem_filter.mp hs
    have mi : i ∈ s := by
      by_contra no
      have q := sum_le_sum_of_subset_of_nonneg (subset_univ (insert i s)) (fun j _ _ => hx.1 j)
      rw [sum_insert no] at q
      change _ ≤ S at q
      linarith
    simp [atom,sz,mi]
  push Not at big
  let z := fun i => 1-x i/(S-1)
  let B := (n:ℝ)-S/(S-1)
  have hz : Feasible B z := by
    refine ⟨fun i => sub_nonneg.mpr ((div_le_one d).mpr (big i)),?_⟩
    simp [z,sum_sub_distrib,div_eq_mul_inv,← sum_mul,B,S]
  have small : ¬ (n:ℝ) ≤ 2*B := by
    have eq : (n:ℝ) = r+2 := by exact_mod_cast hn
    have l : (n:ℝ) < 2*S/(S-1) := (lt_div_iff₀ d).mpr (by nlinarith)
    unfold B
    rw [mul_div_assoc] at l
    linarith
  have ub : hits r x 1 ≤ hits 2 z 1 := by
    apply card_le_card_of_injOn (fun s => sᶜ) _ compl_injective.injOn
    intro s hs
    obtain ⟨_,sz,g⟩ := mem_filter.mp hs
    have c : sᶜ.card = 2 := by rw [card_compl,Fintype.card_fin,sz];omega
    refine mem_filter.mpr ⟨mem_univ _,c,?_⟩
    have eq := sum_add_sum_compl s x
    change _ = S at eq
    simp only [z,sum_sub_distrib,sum_const,c,nsmul_eq_mul,div_eq_mul_inv,← sum_mul]
    have b : (∑ i ∈ sᶜ,x i)/(S-1) ≤ 1 := (div_le_one d).mpr (by linarith)
    rw [div_eq_mul_inv] at b
    push_cast
    linarith
  rcases pairBound hz small with ⟨k,kn,_,b⟩|⟨m,mn,ml,b⟩
  · let i : Fin n := ⟨0,by omega⟩
    have ok := atom_ok i (show 1 ≤ S by linarith)
    apply liftS _ ok.1 ok.2
    apply le_trans _ (atom_count i hr)
    rw [show r-1 = (n-1)-2 by omega,Nat.choose_symm (by omega : 2 ≤ n-1)]
    exact ub.trans (b.trans (Nat.choose_le_choose 2 (by omega)))
  · obtain ⟨A,_,_,ca⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset (Fin n)))
      (show (∅ : Finset (Fin n)).card ≤ m by simp) (by simp;omega)
    have capacity : S ≤ ((n:ℝ)-m)*(S-1) := by
      apply (div_le_iff₀ d).mp
      unfold B at ml
      linarith
    have pos : 0 < (n:ℝ)-m := by
      apply pos_of_mul_pos_left _ d.le
      linarith
    let c := S/((n:ℝ)-m)
    have cp : 0 ≤ c := div_nonneg (by linarith) pos.le
    have cap : c ≤ S-1 := (div_le_iff₀ pos).mpr (by linarith)
    let y := fun i => if i ∈ A then 0 else c
    have total : ∑ i, y i = S := by
      have eq := sum_add_sum_compl A y
      have zero : ∑ i ∈ A,y i = 0 := sum_eq_zero fun i h => by simp [y,h]
      have rest : ∑ i ∈ Aᶜ,y i = S := by
        rw [sum_congr (rfl : Aᶜ = Aᶜ) (g := fun _ => c) (fun i h => by simp [y,mem_compl.mp h]),
          sum_const,card_compl,Fintype.card_fin,ca,nsmul_eq_mul,Nat.cast_sub mn]
        exact mul_div_cancel₀ S pos.ne'
      linarith
    apply liftS y ⟨fun i => by unfold y;split <;> simp [cp],total.le⟩ ⟨c,fun i => by unfold y;split <;> simp⟩
    apply le_trans (b := (hit A).card)
    · have t := hitCount A
      rw [ca] at t
      omega
    apply card_le_card_of_injOn (fun s => sᶜ) _ compl_injective.injOn
    intro s hs
    obtain ⟨p,q⟩ := mem_sdiff.mp hs
    have sz := (mem_powersetCard.mp p).2
    refine mem_filter.mpr ⟨mem_univ _,by rw [card_compl,Fintype.card_fin,sz];omega,?_⟩
    have cost : ∑ i ∈ s,y i ≤ S-1 := by
      obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp sz
      simp [ne,insert_subset_iff] at q
      rw [sum_pair ne]
      unfold y
      split <;> split <;> first | linarith | tauto
    linarith [sum_add_sum_compl s y]

theorem permOfSize (s t : Finset (Fin n)) (h : s.card = t.card) :
    ∃ e : Equiv.Perm (Fin n), s.image e = t := by
  classical
  let f : {i // i ∈ s} ≃ {i // i ∈ t} := Fintype.equivOfCardEq (by simpa)
  let g : {i // i ∉ s} ≃ {i // i ∉ t} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl];simp [h])
  let e := Equiv.subtypeCongr f g
  refine ⟨e,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ e.injective,h])⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have eq : e j = (f ⟨j,hj⟩).val := by
    simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hj]
  rw [eq]
  exact (f ⟨j,hj⟩).property

theorem orbitCompare {k : ℕ} (hk : 0 < k) (B : Fin k → Finset (Fin n))
    (sz : ∀ i, (B i).card = r) (W V : Finset (Finset (Fin n)))
    (ws : ∀ s ∈ W, s.card = r) (vs : ∀ s ∈ V, s.card = r)
    (cmp : ∀ e : Equiv.Perm (Fin n),
       (univ.filter fun i => (B i).image e ∈ W).card ≤
       (univ.filter fun i => (B i).image e ∈ V).card) : W.card ≤ V.card := by
  classical
  let F := fun s : Finset (Fin n) => ∑ e : Equiv.Perm (Fin n),
    ∑ i, if (B i).image e = s then (1:ℕ) else 0
  let a : Fin k := ⟨0,hk⟩
  have pos : 0 < F (B a) := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨1,mem_univ _,?_⟩
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨a,mem_univ _,by simp⟩
  have same (s : Finset (Fin n)) (h : s.card = r) : F s = F (B a) := by
    obtain ⟨p,hp⟩ := permOfSize (B a) s ((sz a).trans h.symm)
    unfold F
    rw [← Equiv.sum_comp (Equiv.mulLeft p)]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro i _
    have eq : (B i).image (⇑(Equiv.mulLeft p e)) = ((B i).image e).image p := by
      rw [image_image];rfl
    rw [eq,← hp]
    simp [image_injective p.injective |>.eq_iff]
  have count (U : Finset (Finset (Fin n))) (us : ∀ s ∈ U, s.card = r) :
      U.card * F (B a) = ∑ e : Equiv.Perm (Fin n),
        (univ.filter fun i => (B i).image e ∈ U).card := by
    calc
      _ = ∑ s ∈ U, F s := by
        rw [sum_congr (rfl : U = U) (fun s hs => same s (us s hs))]
        simp
      _ = _ := by
        unfold F
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        rw [sum_comm]
        simp [sum_boole]
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [count W ws,count V vs]
  exact sum_le_sum fun e _ => cmp e

theorem blockRemainder (hx : Feasible T x) {k q l : ℕ} (hk : 0 < k)
    (eq : n = k*q+l) (nr : n = r+q) (hr : 1 ≤ r)
    (budget : ((k:ℝ)+l-1)*(T-1) < 1) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y := by
  classical
  by_cases low : T < 1
  · exact regimes hx hr (by omega) (Or.inl low)
  by_cases large : ∃ i, T-1 < x i
  · obtain ⟨i,g⟩ := large
    have ok := atom_ok i (le_of_not_gt low)
    refine ⟨atom i,ok.1,ok.2,div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)⟩
    intro s hs
    obtain ⟨_,sz,h⟩ := mem_filter.mp hs
    have mi : i ∈ s := by
      by_contra no
      have t := sum_le_sum_of_subset_of_nonneg (subset_univ (insert i s)) (fun j _ _ => hx.1 j)
      rw [sum_insert no] at t
      linarith [hx.2]
    simp [atom,sz,mi]
  push Not at large
  let a : Fin n := ⟨0,by omega⟩
  have ok := atom_ok a (le_of_not_gt low)
  refine ⟨atom a,ok.1,ok.2,div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)⟩
  let U (z : Fin n → ℝ) := univ.filter fun s : Finset (Fin n) => s.card = r ∧ 1 ≤ ∑ j ∈ s,z j
  let E : Fin k × Fin q ↪ Fin n := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_prod,Fintype.card_fin];omega) |>.some
  let R (i : Fin k) := univ.image fun j : Fin q => E (i,j)
  let B (i : Fin k) := (R i)ᶜ
  have sz (i) : (B i).card = r := by
    have inj : Function.Injective (fun j : Fin q => E (i,j)) :=
      fun _ _ h => congrArg Prod.snd (E.injective h)
    unfold B R
    rw [card_compl,card_image_of_injective _ inj,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  apply orbitCompare hk B sz (U x) (U (atom a)) (fun _ h => (mem_filter.mp h).2.1)
    (fun _ h => (mem_filter.mp h).2.1)
  intro e
  let P := E.trans e.toEmbedding
  have row (i) : ((B i).image e)ᶜ = univ.image (fun j : Fin q => P (i,j)) := by
    ext u
    obtain ⟨v,rfl⟩ := e.surjective u
    simp [B,R,P,e.injective.eq_iff]
  let L := (univ.image P)ᶜ
  have lc : L.card = l := by
    unfold L
    rw [card_compl,card_image_of_injective _ P.injective,card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega
  have tailMass : ∑ j ∈ L,x j ≤ l*(T-1) := by
    have t := sum_le_sum (s := L) fun j _ => large j
    rwa [sum_const,lc,nsmul_eq_mul] at t
  have total : (∑ z,x (P z)) + ∑ j ∈ L,x j = ∑ j,x j := by
    have t := sum_add_sum_compl (univ.image P) x
    rw [sum_image P.injective.injOn] at t
    exact t
  have fail : ∃ i ∈ (univ : Finset (Fin k)), (B i).image e ∉ U x := by
    by_contra! h
    have b (i : Fin k) : 1 + ∑ j : Fin q, x (P (i,j)) ≤ ∑ j,x j := by
      have t := sum_add_sum_compl ((B i).image e) x
      have inj : Function.Injective (fun j : Fin q => P (i,j)) :=
        fun _ _ g => congrArg Prod.snd (P.injective g)
      rw [row,sum_image inj.injOn] at t
      exact (add_le_add_left (mem_filter.mp (h i (mem_univ _))).2.2 _).trans_eq t
    have t := sum_le_sum (s := univ) fun i _ => b i
    rw [sum_add_distrib,← Fintype.sum_prod_type (fun z => x (P z)),
      sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at t
    have one : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr one)]
  have lt := card_lt_card (filter_ssubset.mpr fail)
  rw [card_univ,Fintype.card_fin] at lt
  have pick : ∃ v : Fin k, ∀ i j, P (i,j) = a → i = v := by
    by_cases h : ∃ z, P z = a
    · obtain ⟨⟨v,w⟩,hw⟩ := h
      exact ⟨v,fun i j hj => congrArg Prod.fst (P.injective (hj.trans hw.symm))⟩
    exact ⟨⟨0,hk⟩,fun i j hj => False.elim (h ⟨(i,j),hj⟩)⟩
  obtain ⟨v,hv⟩ := pick
  apply le_trans (b := (univ.erase v).card)
  · rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega
  apply card_le_card
  intro i hi
  have mem : a ∈ (B i).image e := by
    by_contra no
    have t := mem_compl.mpr no
    rw [row] at t
    obtain ⟨j,_,hj⟩ := mem_image.mp t
    exact (mem_erase.mp hi).1 (hv i j hj)
  simp [U,atom,-mem_image,mem,card_image_of_injective _ e.injective,sz]

theorem equalBlocks (hx : Feasible T x) {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (eq : n = k*q) (nr : n = r+q) (hr : 1 ≤ r) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y := by
  classical
  by_cases low : T < 1
  · exact regimes hx hr (by omega) (Or.inl low)
  by_cases high : (n:ℝ) ≤ r*T
  · exact regimes hx hr (by omega) (Or.inr (Or.inl high))
  have budget : (k:ℝ) > (k-1:ℝ)*T := by
    have f : (n:ℝ) = k*q := by exact_mod_cast eq
    have g : (n:ℝ) = r+q := by exact_mod_cast nr
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) q)
    linarith [congrArg (fun z : ℝ => z*T) f,congrArg (fun z : ℝ => z*T) g]
  apply blockRemainder hx hk (l:=0) (by simpa using eq) nr hr
  push_cast
  linarith

theorem topSets {k L : ℕ} (x : Fin n → ℝ) (kl : k ≤ L) (ln : L ≤ n) :
    ∃ H A : Finset (Fin n), H.card = k ∧ A.card = L ∧ H ⊆ A ∧
      (∀ i ∈ H, ∀ j ∉ H, x j ≤ x i) ∧ (∀ i ∈ A, ∀ j ∉ A, x j ≤ x i) := by
  classical
  let e := Tuple.sort (fun j => -x j)
  let pre (d : ℕ) := univ.filter fun u => (e.symm u).val < d
  have card (d : ℕ) (hd : d ≤ n) : (pre d).card = d := by
    let g : Fin d → Fin n := fun t => e ⟨t.val,by omega⟩
    have gi : Function.Injective g := fun _ _ h => Fin.ext (congrArg (@Fin.val n) (e.injective h))
    have eq : pre d = univ.image g := by
      ext u
      simp only [pre,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hu
        exact ⟨⟨_,hu⟩,e.apply_symm_apply u⟩
      · rintro ⟨t,rfl⟩
        simp [g]
    rw [eq,card_image_of_injective _ gi,card_univ,Fintype.card_fin]
  have ord (d) (i) (hi : i ∈ pre d) (j) (hj : j ∉ pre d) : x j ≤ x i := by
    simp [pre] at hi hj
    have h := Tuple.monotone_sort (fun j => -x j)
      (show e.symm i ≤ e.symm j from (hi.trans_le hj).le)
    change -x (e (e.symm i)) ≤ -x (e (e.symm j)) at h
    simpa using h
  exact ⟨pre k,pre L,card k (kl.trans ln),card L ln,
    fun i h => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 kl⟩,ord k,ord L⟩

theorem tailGap {k : ℕ} (hx : Feasible T x) (lt : T < k+1)
    (hr : 2 ≤ r) {H A s : Finset (Fin n)} (ch : H.card = k)
    (ca : A.card = (k+1)*r)
    (ord : ∀ i ∈ A, ∀ j ∉ A, x j ≤ x i)
    (cs : s.card = r) (win : 1 ≤ ∑ i ∈ s,x i) (dis : Disjoint H s)
    {a : Fin n} (mn : ∀ i ∈ H, x a ≤ x i) (j) (hj : j ∉ A) :
    x a + ((r:ℝ)-1)*x j < 1 := by
  let D := A \ (H ∪ s)
  have size : k*(r-1) ≤ D.card := by
    have h := card_sdiff_add_card_inter A (H ∪ s)
    have b := card_le_card (inter_subset_right (s₁:=A) (s₂:=H ∪ s))
    rw [card_union_of_disjoint dis,ch,cs] at b
    rw [ca,add_mul,one_mul] at h
    unfold D
    rw [Nat.mul_sub,Nat.mul_one];omega
  have lower : (k:ℝ)*((r:ℝ)-1)*x j ≤ ∑ i ∈ D,x i := by
    have b := sum_le_sum (s:=D) fun i hi => ord i (mem_sdiff.mp hi).1 j hj
    rw [sum_const,nsmul_eq_mul] at b
    have c : (k:ℝ)*((r:ℝ)-1) ≤ D.card := by
      have t := Nat.cast_le (α:=ℝ) |>.mpr size
      rwa [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at t
    exact (mul_le_mul_of_nonneg_right c (hx.1 j)).trans b
  have base := sum_le_sum (s:=H) mn
  rw [sum_const,ch,nsmul_eq_mul] at base
  have u := sum_le_sum_of_subset_of_nonneg (subset_univ (D ∪ (H ∪ s))) (fun i _ _ => hx.1 i)
  rw [sum_union (show Disjoint D (H ∪ s) from sdiff_disjoint),sum_union dis] at u
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) k)
  linarith [hx.2]

theorem pairCoverCount (F : Finset (Finset (Fin n))) (M : Finset (Fin n))
    (cover : ∀ s ∈ F, s.card = r ∧ 2 ≤ (s ∩ M).card) :
    F.card ≤ M.card.choose 2 * (n-2).choose (r-2) := by
  classical
  let G := fun p => F.filter fun s => p ⊆ s
  have sub : F ⊆ (powersetCard 2 M).biUnion G := by
    intro s h
    obtain ⟨p,hp,c⟩ := exists_subset_card_eq (cover s h).2
    exact mem_biUnion.mpr ⟨p,mem_powersetCard.mpr ⟨hp.trans inter_subset_right,c⟩,
      mem_filter.mpr ⟨h,hp.trans inter_subset_left⟩⟩
  have bound (p) (hp : p ∈ powersetCard 2 M) : (G p).card ≤ (n-2).choose (r-2) := by
    have cp := (mem_powersetCard.mp hp).2
    have eq : (powersetCard (r-2) pᶜ).card = (n-2).choose (r-2) := by
      rw [card_powersetCard,card_compl,Fintype.card_fin,cp]
    rw [← eq]
    apply card_le_card_of_injOn (fun s => s \ p)
    · intro s hs
      obtain ⟨h,b⟩ := mem_filter.mp hs
      exact mem_powersetCard.mpr ⟨fun _ ht => mem_compl.mpr (mem_sdiff.mp ht).2,
        by rw [card_sdiff_of_subset b,(cover s h).1,cp]⟩
    · intro s hs t ht he
      have g := congrArg (fun u => u ∪ p) he
      simpa [sdiff_union_of_subset (mem_filter.mp hs).2,sdiff_union_of_subset (mem_filter.mp ht).2] using g
  apply le_trans ((card_le_card sub).trans card_biUnion_le)
  simpa [card_powersetCard] using sum_le_sum (s:=powersetCard 2 M) bound

theorem rareTail {A s : Finset (Fin n)} {a : Fin n} (hr : 2 ≤ r) (cs : s.card = r)
    (gap : ∀ j ∉ A, x a + ((r:ℝ)-1)*x j < 1)
    (one : (s ∩ A).card ≤ 1) (small : ∀ j ∈ s, x j ≤ x a) : ∑ j ∈ s,x j < 1 := by
  classical
  obtain ⟨i,hi,rest⟩ : ∃ i ∈ s, ∀ j ∈ s.erase i, j ∉ A := by
    by_cases h : (s ∩ A).Nonempty
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,(mem_inter.mp hi).1,fun j hj hA => (mem_erase.mp hj).1
        (card_le_one.mp one _ (mem_inter.mpr ⟨(mem_erase.mp hj).2,hA⟩) _ hi)⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨i,hi,fun j hj hA => h ⟨j,mem_inter.mpr ⟨(mem_erase.mp hj).2,hA⟩⟩⟩
  have ce := card_erase_of_mem hi
  obtain ⟨j,hj,mx⟩ := exists_max_image (s.erase i) x (card_pos.mp (by omega))
  have b := sum_le_sum (s:=s.erase i) mx
  rw [sum_const,ce,cs,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at b
  linarith [sum_erase_add s x hi,small i hi,gap j (rest j hj)]

theorem sparseCopies (hx : Feasible T x) {k : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r)
    (lo : (k:ℝ) ≤ T) (lt : T < k+1) (size : (k+1)*r ≤ n)
    (room : ((k+1)*r-k).choose 2 * (n-2).choose (r-2) ≤ (n-(k+1)*r).choose (r-1)) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y := by
  classical
  have kl : k ≤ (k+1)*r := by nlinarith
  obtain ⟨H,A,ch,ca,sub,oh,oa⟩ := topSets x kl size
  let y := fun i => if i ∈ H then (1:ℝ) else 0
  refine ⟨y,⟨fun i => by unfold y;split <;> norm_num,by simpa [y,ch] using lo⟩,
    ⟨1,fun i => by unfold y;split <;> simp⟩,div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)⟩
  let U (z : Fin n → ℝ) := univ.filter fun s : Finset (Fin n) => s.card = r ∧ 1 ≤ ∑ j ∈ s,z j
  change (U x).card ≤ (U y).card
  have copy (s : Finset (Fin n)) (cs : s.card = r) (i) (hi : i ∈ H) (h : i ∈ s) :
      s ∈ U y := by
    refine mem_filter.mpr ⟨mem_univ _,cs,?_⟩
    have b := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr h)
      (f:=y) (fun j _ _ => by unfold y;split <;> norm_num)
    simpa [y,hi] using b
  have avoid (s) (hs : s ∈ U x \ U y) : Disjoint H s := by
    obtain ⟨h,g⟩ := mem_sdiff.mp hs
    exact disjoint_left.mpr fun i hi h' => g (copy s (mem_filter.mp h).2.1 i hi h')
  by_cases nil : U x ⊆ U y
  · exact card_le_card nil
  obtain ⟨s,hs,no⟩ := not_subset.mp nil
  obtain ⟨a,ha,mn⟩ := exists_min_image H x (card_pos.mp (by omega))
  obtain ⟨cs,win⟩ := (mem_filter.mp hs).2
  have gap := tailGap hx lt hr ch ca oa cs win (avoid s (mem_sdiff.mpr ⟨hs,no⟩)) mn
  have lost : (U x \ U y).card ≤ (n-(k+1)*r).choose (r-1) := by
    apply le_trans _ room
    rw [← ca,← ch,← card_sdiff_of_subset sub]
    apply pairCoverCount
    intro t ht
    obtain ⟨ct,w⟩ := (mem_filter.mp (mem_sdiff.mp ht).1).2
    have out (i) (hi : i ∈ t) : i ∉ H := fun h => disjoint_left.mp (avoid t ht) h hi
    have eq : t ∩ (A \ H) = t ∩ A := by
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,out i h.1⟩⟩
    rw [eq]
    refine ⟨ct,?_⟩
    by_contra q
    exact w.not_gt (rareTail hr ct gap (by omega) (fun j h => oh a ha j (out j h)))
  have gained : (n-(k+1)*r).choose (r-1) ≤ (U y \ U x).card := by
    have eq : (powersetCard (r-1) Aᶜ).card = (n-(k+1)*r).choose (r-1) := by
      rw [card_powersetCard,card_compl,Fintype.card_fin,ca]
    rw [← eq]
    have noA (t) (ht : t ∈ powersetCard (r-1) Aᶜ) : a ∉ t :=
      fun h => mem_compl.mp ((mem_powersetCard.mp ht).1 h) (sub ha)
    apply card_le_card_of_injOn (fun t => insert a t)
    · intro t ht
      obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
      have c : (insert a t).card = r := by rw [card_insert_of_notMem (noA t ht),ct];omega
      refine mem_sdiff.mpr ⟨copy _ c a ha (mem_insert_self _ _),?_⟩
      intro h
      have one : (insert a t ∩ A).card ≤ 1 := by
        apply card_le_one.mpr
        have only (i) (hi : i ∈ insert a t ∩ A) : i = a := by
          obtain ⟨p,q⟩ := mem_inter.mp hi
          exact (mem_insert.mp p).resolve_right (fun g => mem_compl.mp (st g) q)
        exact fun i hi j hj => (only i hi).trans (only j hj).symm
      apply (mem_filter.mp h).2.2.not_gt
      apply rareTail hr c gap one
      intro j hj
      rcases mem_insert.mp hj with e|e
      · rw [e]
      exact oh a ha j (fun g => mem_compl.mp (st e) (sub g))
    · intro t ht u hu g
      simpa [noA t ht,noA u hu] using congrArg (fun z : Finset (Fin n) => z.erase a) g
  have p := card_sdiff_add_card_inter (U x) (U y)
  have q := card_sdiff_add_card_inter (U y) (U x)
  rw [inter_comm] at q
  omega
end Storage
