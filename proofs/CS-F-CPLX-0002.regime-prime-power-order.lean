import Boundless.Problems.Curated.EvasivenessConjecture
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Boundless.Problems.Curated.EvasivenessConjecture

namespace Wave13Cplx0002

section ChainComplex

variable {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]
  [DecidableRel (· < · : α → α → Prop)]

abbrev Chain (Q : Finset α) (k : ℕ) :=
  { c : Fin k → α // (∀ i, c i ∈ Q) ∧ StrictMono c }

abbrev MonoChain (Q : Finset α) (k : ℕ) :=
  { c : Fin k → α // (∀ i, c i ∈ Q) ∧ Monotone c }

def face {Q : Finset α} {k : ℕ} (c : Chain Q (k + 1)) (j : Fin (k + 1)) : Chain Q k :=
  ⟨c.1 ∘ j.succAbove, fun i => c.2.1 (j.succAbove i), c.2.2.comp (Fin.strictMono_succAbove j)⟩

def monoFace {Q : Finset α} {k : ℕ} (c : MonoChain Q (k + 1)) (j : Fin (k + 1)) : MonoChain Q k :=
  ⟨c.1 ∘ j.succAbove, fun i => c.2.1 (j.succAbove i),
    c.2.2.comp (Fin.strictMono_succAbove j).monotone⟩

def toMono {Q : Finset α} {k : ℕ} (c : Chain Q k) : MonoChain Q k :=
  ⟨c.1, c.2.1, c.2.2.monotone⟩

def normVec (K : Type*) [CommRing K] {Q : Finset α} {k : ℕ} (c : MonoChain Q k) :
    Chain Q k → K :=
  if h : StrictMono c.1 then Pi.single ⟨c.1, c.2.1, h⟩ 1 else 0

omit [Fintype α] in
lemma normVec_toMono (K : Type*) [CommRing K] {Q : Finset α} {k : ℕ} (c : Chain Q k) :
    normVec K (toMono c) = Pi.single c 1 := by
  unfold normVec toMono
  simp only [c.2.2, dite_true]

def bdry (K : Type*) [CommRing K] (Q : Finset α) (k : ℕ) :
    (Chain Q (k + 1) → K) →ₗ[K] (Chain Q k → K) where
  toFun v d :=
    ∑ c : Chain Q (k + 1), ∑ j : Fin (k + 1),
      if face c j = d then ((-1 : K) ^ (j : ℕ)) * v c else 0
  map_add' u v := by
    ext d
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs <;> ring
  map_smul' r v := by
    ext d
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs <;> ring

lemma bdry_single (K : Type*) [CommRing K] (Q : Finset α) {k : ℕ} (c : Chain Q (k + 1)) :
    bdry K Q k (Pi.single c 1) =
      ∑ j : Fin (k + 1), ((-1 : K) ^ (j : ℕ)) • Pi.single (face c j) (1 : K) := by
  ext d
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Pi.single_eq_same, mul_one, Pi.single_apply]
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · ring
  · intro c' _ hne
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp only [Pi.single_eq_of_ne hne, mul_zero, ite_self]
  · intro hc; exact False.elim (hc (Finset.mem_univ c))

lemma vec_eq_sum_single {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] (v : ι → K) :
    v = ∑ x : ι, v x • Pi.single x (1 : K) := by
  ext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq Finset.univ y v]
  simp

lemma dite_pos_of {P : Prop} [Decidable P] (h : P) {β : Sort*} (t : P → β) (e : ¬ P → β) :
    (if hp : P then t hp else e hp) = t h := by
  split_ifs; rfl

lemma dite_neg_of {P : Prop} [Decidable P] (h : ¬ P) {β : Sort*} (t : P → β) (e : ¬ P → β) :
    (if hp : P then t hp else e hp) = e h := by
  split_ifs; rfl

lemma ite_pos_of {P : Prop} [Decidable P] (h : P) {β : Sort*} (t e : β) :
    (if P then t else e) = t := by
  split_ifs; rfl

lemma ite_neg_of {P : Prop} [Decidable P] (h : ¬ P) {β : Sort*} (t e : β) :
    (if P then t else e) = e := by
  split_ifs; rfl

lemma succAbove_val {k : ℕ} (p : Fin (k + 1)) (i : Fin k) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  by_cases h : i.val < p.val
  · have h' : i.castSucc < p := h
    simp only [Fin.succAbove, h', ite_true, Fin.val_castSucc, h]
  · have h' : ¬ i.castSucc < p := h
    simp only [Fin.succAbove, h', ite_false, Fin.val_succ, h]

lemma succAbove_comm_lt {k : ℕ} (i : Fin (k + 1)) (j : Fin (k + 2)) (hlt : i.val < j.val) :
    j.succAbove ∘ i.succAbove =
      i.castSucc.succAbove ∘ (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (k + 1)).succAbove := by
  funext m
  ext
  simp only [Function.comp_apply, succAbove_val, Fin.val_castSucc]
  split_ifs <;> omega

lemma bdry_comp_bdry (K : Type*) [CommRing K] (Q : Finset α) (k : ℕ)
    (v : Chain Q (k + 2) → K) : bdry K Q k (bdry K Q (k + 1) v) = 0 := by
  rw [vec_eq_sum_single v, map_sum, map_sum]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  rw [map_smul, map_smul, bdry_single, map_sum]
  suffices h : ∑ j : Fin (k + 2),
      bdry K Q k (((-1 : K) ^ (j : ℕ)) • Pi.single (face c j) (1 : K)) = 0 by
    rw [h, smul_zero]
  simp_rw [map_smul, bdry_single, Finset.smul_sum, smul_smul, ← pow_add]
  let S : Finset (Fin (k + 2) × Fin (k + 1)) := Finset.univ
  let f : Fin (k + 2) × Fin (k + 1) → (Chain Q k → K) := fun p =>
    ((-1 : K) ^ (p.1.val + p.2.val)) • Pi.single (face (face c p.1) p.2) (1 : K)
  have hsplit : ∑ j : Fin (k + 2), ∑ i : Fin (k + 1),
      ((-1 : K) ^ (j.val + i.val)) • Pi.single (face (face c j) i) (1 : K) =
      ∑ p ∈ S, f p := (Fintype.sum_prod_type f).symm
  rw [hsplit]
  let Slt := S.filter (fun p => p.2.val < p.1.val)
  let Sge := S.filter (fun p => ¬ p.2.val < p.1.val)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.2.val < p.1.val) f]
  change (∑ p ∈ Slt, f p) + (∑ p ∈ Sge, f p) = 0
  have hbij : ∑ p ∈ Slt, f p = ∑ q ∈ Sge, - f q := by
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc,
        ⟨p.1.val - 1, by have := (Finset.mem_filter.mp hp).2; have := p.1.isLt; omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.val_castSucc]
      omega
    · intro p1 hp1 p2 hp2 heq
      have hlt1 := (Finset.mem_filter.mp hp1).2
      have hlt2 := (Finset.mem_filter.mp hp2).2
      have h1 := congrArg (fun x => x.1.val) heq
      have h2 := congrArg (fun x => x.2.val) heq
      simp only [Fin.val_castSucc] at h1 h2
      ext <;> omega
    · intro q hq
      have hge := (Finset.mem_filter.mp hq).2
      have hq1 := q.1.isLt
      have hq2 := q.2.isLt
      refine ⟨(q.2.succ, ⟨q.1.val, by omega⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_succ]
        omega
      · ext <;> simp
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      have hp1 := p.1.isLt
      dsimp only [f]
      have hface : face (face c p.1) p.2 =
          face (face c p.2.castSucc) ⟨p.1.val - 1, by omega⟩ := by
        ext m
        change (c.1 ∘ (p.1.succAbove ∘ p.2.succAbove)) m = _
        rw [succAbove_comm_lt p.2 p.1 hlt]
        rfl
      rw [hface, ← neg_smul]
      congr 1
      have hval : p.1.val + p.2.val = (p.2.castSucc.val + (p.1.val - 1)) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [hval, pow_succ]
      ring
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

lemma bdry_normVec (K : Type*) [CommRing K] (Q : Finset α) {k : ℕ} (c : MonoChain Q (k + 1)) :
    bdry K Q k (normVec K c) =
      ∑ j : Fin (k + 1), ((-1 : K) ^ (j : ℕ)) • normVec K (monoFace c j) := by
  by_cases hst : StrictMono c.1
  · have h1 : normVec K c = Pi.single ⟨c.1, c.2.1, hst⟩ 1 := by
      unfold normVec; simp only [hst, dite_true]
    rw [h1, bdry_single]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : StrictMono (monoFace c j).1 := hst.comp (Fin.strictMono_succAbove j)
    unfold normVec
    simp only [hj, dite_true]
    rfl
  · have h1 : normVec K c = 0 := by unfold normVec; simp only [hst, dite_false]
    rw [h1, map_zero]
    have hex : ∃ i : Fin k, c.1 i.castSucc = c.1 i.succ := by
      by_contra hall
      push Not at hall
      refine hst (fun a b hab => ?_)
      have hle := c.2.2 (le_of_lt hab)
      refine lt_of_le_of_ne hle (fun heq => ?_)
      let i : Fin k := ⟨a.val, by omega⟩
      have hle1 : c.1 i.castSucc ≤ c.1 i.succ := c.2.2 (by simp [Fin.le_def, i])
      have hle2 : c.1 i.succ ≤ c.1 b := c.2.2 (by simp [Fin.le_def, i]; omega)
      have ha_eq : i.castSucc = a := by ext; rfl
      rw [ha_eq] at hle1
      have hmid : c.1 i.succ = c.1 a := le_antisymm (heq ▸ hle2) hle1
      exact hall i (by rw [ha_eq, hmid])
    obtain ⟨i0, hi0⟩ := hex
    have hzero_other : ∀ j : Fin (k + 1), j ≠ i0.castSucc → j ≠ i0.succ →
        normVec K (monoFace c j) = 0 := by
      intro j hj1 hj2
      have hnot : ¬ StrictMono (monoFace c j).1 := by
        intro hsm
        by_cases hlt : j.val < i0.val
        · let a : Fin k := ⟨i0.val - 1, by omega⟩
          let b : Fin k := ⟨i0.val, by omega⟩
          have hab : a < b := show a.val < b.val by dsimp [a, b]; omega
          have hlt_ab := hsm hab
          have ha_eq : j.succAbove a = i0.castSucc := by
            ext; rw [succAbove_val]; dsimp [a]; split_ifs <;> omega
          have hb_eq : j.succAbove b = i0.succ := by
            ext; rw [succAbove_val]; dsimp [b]; split_ifs <;> omega
          change c.1 (j.succAbove a) < c.1 (j.succAbove b) at hlt_ab
          rw [ha_eq, hb_eq, hi0] at hlt_ab
          exact lt_irrefl _ hlt_ab
        · have hgt : i0.val + 1 < j.val := by
            have hne1 : j.val ≠ i0.val := fun h => hj1 (Fin.ext h)
            have hne2 : j.val ≠ i0.val + 1 := fun h => hj2 (Fin.ext h)
            omega
          let a : Fin k := ⟨i0.val, by omega⟩
          let b : Fin k := ⟨i0.val + 1, by omega⟩
          have hab : a < b := show a.val < b.val by dsimp [a, b]; omega
          have hlt_ab := hsm hab
          have ha_eq : j.succAbove a = i0.castSucc := by
            ext; rw [succAbove_val]; dsimp [a]
            have hlt_aj : i0.val < j.val := by omega
            simp only [hlt_aj, ite_true]
          have hb_eq : j.succAbove b = i0.succ := by
            ext; rw [succAbove_val]; dsimp [b]; split_ifs; omega
          change c.1 (j.succAbove a) < c.1 (j.succAbove b) at hlt_ab
          rw [ha_eq, hb_eq, hi0] at hlt_ab
          exact lt_irrefl _ hlt_ab
      unfold normVec
      simp only [hnot, dite_false]
    have hface_eq : monoFace c i0.castSucc = monoFace c i0.succ := by
      ext m
      change c.1 (i0.castSucc.succAbove m) = c.1 (i0.succ.succAbove m)
      by_cases hm : m.val < i0.val
      · have h1 : i0.castSucc.succAbove m = m.castSucc := by
          ext; rw [succAbove_val]; simp only [Fin.val_castSucc]; split_ifs; omega
        have h2 : i0.succ.succAbove m = m.castSucc := by
          ext; rw [succAbove_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
        rw [h1, h2]
      · by_cases hmeq : m.val = i0.val
        · have h1 : i0.castSucc.succAbove m = i0.succ := by
            ext; rw [succAbove_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs; omega
          have h2 : i0.succ.succAbove m = i0.castSucc := by
            ext; rw [succAbove_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
          rw [h1, h2, hi0]
        · have h1 : i0.castSucc.succAbove m = m.succ := by
            ext; rw [succAbove_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs; omega
          have h2 : i0.succ.succAbove m = m.succ := by
            ext; rw [succAbove_val]; simp only [Fin.val_succ]; split_ifs <;> omega
          rw [h1, h2]
    have hne_pair : i0.castSucc ≠ i0.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0.castSucc)]
    have hmem2 : i0.succ ∈ Finset.univ.erase i0.castSucc :=
      Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ x ∈ (Finset.univ.erase i0.castSucc).erase i0.succ,
        ((-1 : K) ^ (x : ℕ)) • normVec K (monoFace c x) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj2 := (Finset.mem_erase.mp hj).1
      have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [hzero_other j hj1 hj2, smul_zero]
    rw [hrest, add_zero, hface_eq, ← add_smul]
    have hsign : (-1 : K) ^ (i0.castSucc : ℕ) + (-1 : K) ^ (i0.succ : ℕ) = 0 := by
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
      ring
    rw [hsign, zero_smul]

def Acyclic (K : Type*) [CommRing K] (Q : Finset α) : Prop :=
  LinearMap.range (bdry K Q 0) = ⊤ ∧
  ∀ k : ℕ, LinearMap.range (bdry K Q (k + 1)) = LinearMap.ker (bdry K Q k)

lemma acyclic_iff (K : Type*) [CommRing K] (Q : Finset α) :
    Acyclic K Q ↔
      (∀ z : Chain Q 0 → K, ∃ w, bdry K Q 0 w = z) ∧
      (∀ k : ℕ, ∀ z : Chain Q (k + 1) → K, bdry K Q k z = 0 →
        ∃ w, bdry K Q (k + 1) w = z) := by
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨fun z => ?_, fun k z hz => ?_⟩
    · have : z ∈ LinearMap.range (bdry K Q 0) := by rw [h0]; trivial
      exact this
    · have : z ∈ LinearMap.range (bdry K Q (k + 1)) := by rw [hs k]; exact hz
      exact this
  · rintro ⟨h0, hs⟩
    refine ⟨?_, fun k => le_antisymm ?_ ?_⟩
    · rw [Submodule.eq_top_iff']
      exact h0
    · rintro _ ⟨w, rfl⟩
      exact bdry_comp_bdry K Q k w
    · intro z hz
      exact hs k z hz

def mapMono {Q : Finset α} (g : α → α) (hgQ : ∀ x ∈ Q, g x ∈ Q)
    (hgM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → g x ≤ g y) {k : ℕ} (c : MonoChain Q k) : MonoChain Q k :=
  ⟨g ∘ c.1, fun i => hgQ _ (c.2.1 i), fun _ _ hab => hgM _ (c.2.1 _) _ (c.2.1 _) (c.2.2 hab)⟩

def mapChain (K : Type*) [CommRing K] {Q : Finset α} (g : α → α) (hgQ : ∀ x ∈ Q, g x ∈ Q)
    (hgM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → g x ≤ g y) (k : ℕ) :
    (Chain Q k → K) →ₗ[K] (Chain Q k → K) where
  toFun v := ∑ c : Chain Q k, v c • normVec K (mapMono g hgQ hgM (toMono c))
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

lemma mapChain_single (K : Type*) [CommRing K] {Q : Finset α} (g : α → α) (hgQ : ∀ x ∈ Q, g x ∈ Q)
    (hgM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → g x ≤ g y) {k : ℕ} (c : Chain Q k) :
    mapChain K g hgQ hgM k (Pi.single c 1) = normVec K (mapMono g hgQ hgM (toMono c)) := by
  simp only [mapChain, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact False.elim (h (Finset.mem_univ c))

lemma mapChain_id (K : Type*) [CommRing K] {Q : Finset α} (k : ℕ) (v : Chain Q k → K) :
    mapChain K id (fun _ h => h) (fun _ _ _ _ h => h) k v = v := by
  rw [vec_eq_sum_single v, map_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [map_smul, mapChain_single]
  congr 1
  exact normVec_toMono K c

def prismMono {Q : Finset α} (g h : α → α) (hgQ : ∀ x ∈ Q, g x ∈ Q) (hhQ : ∀ x ∈ Q, h x ∈ Q)
    (hgM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → g x ≤ g y) (hhM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → h x ≤ h y)
    (hle : ∀ x ∈ Q, g x ≤ h x) {k : ℕ} (c : Chain Q k) (i : Fin k) : MonoChain Q (k + 1) :=
  ⟨fun m => if hm : m.val ≤ i.val then g (c.1 ⟨m.val, by omega⟩)
    else h (c.1 ⟨m.val - 1, by omega⟩),
   fun m => by
     dsimp only
     split_ifs with hm
     · exact hgQ _ (c.2.1 _)
     · exact hhQ _ (c.2.1 _),
   fun m1 m2 hm12 => by
     dsimp only
     have hm12v : m1.val ≤ m2.val := hm12
     split_ifs with h1 h2 h2
     · exact hgM _ (c.2.1 _) _ (c.2.1 _) (c.2.2.monotone (show m1.val ≤ m2.val by omega))
     · refine (hgM _ (c.2.1 _) _ (c.2.1 i)
         (c.2.2.monotone (show m1.val ≤ i.val by omega))).trans ?_
       refine (hle _ (c.2.1 i)).trans ?_
       exact hhM _ (c.2.1 i) _ (c.2.1 _) (c.2.2.monotone (show i.val ≤ m2.val - 1 by omega))
     · exfalso; omega
     · exact hhM _ (c.2.1 _) _ (c.2.1 _) (c.2.2.monotone (show m1.val - 1 ≤ m2.val - 1 by omega))⟩

def prismHomotopy (K : Type*) [CommRing K] {Q : Finset α} (g h : α → α)
    (hgQ : ∀ x ∈ Q, g x ∈ Q) (hhQ : ∀ x ∈ Q, h x ∈ Q)
    (hgM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → g x ≤ g y) (hhM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → h x ≤ h y)
    (hle : ∀ x ∈ Q, g x ≤ h x) (k : ℕ) :
    (Chain Q k → K) →ₗ[K] (Chain Q (k + 1) → K) where
  toFun v := ∑ c : Chain Q k, v c •
    ∑ i : Fin k, ((-1 : K) ^ (i : ℕ)) • normVec K (prismMono g h hgQ hhQ hgM hhM hle c i)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul, mul_assoc]

lemma prismHomotopy_single (K : Type*) [CommRing K] {Q : Finset α} (g h : α → α)
    (hgQ : ∀ x ∈ Q, g x ∈ Q) (hhQ : ∀ x ∈ Q, h x ∈ Q)
    (hgM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → g x ≤ g y) (hhM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → h x ≤ h y)
    (hle : ∀ x ∈ Q, g x ≤ h x) {k : ℕ} (c : Chain Q k) :
    prismHomotopy K g h hgQ hhQ hgM hhM hle k (Pi.single c 1) =
      ∑ i : Fin k, ((-1 : K) ^ (i : ℕ)) • normVec K (prismMono g h hgQ hhQ hgM hhM hle c i) := by
  simp only [prismHomotopy, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single c]
  · simp only [Pi.single_eq_same, one_smul]
  · intro c' _ hne; simp only [Pi.single_eq_of_ne hne, zero_smul]
  · intro hc; exact False.elim (hc (Finset.mem_univ c))

lemma prism_homotopy_eq (K : Type*) [CommRing K] {Q : Finset α} (g h : α → α)
    (hgQ : ∀ x ∈ Q, g x ∈ Q) (hhQ : ∀ x ∈ Q, h x ∈ Q)
    (hgM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → g x ≤ g y) (hhM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → h x ≤ h y)
    (hle : ∀ x ∈ Q, g x ≤ h x) (k : ℕ) (v : Chain Q (k + 1) → K) :
    bdry K Q (k + 1) (prismHomotopy K g h hgQ hhQ hgM hhM hle (k + 1) v) +
      prismHomotopy K g h hgQ hhQ hgM hhM hle k (bdry K Q k v) =
      mapChain K h hhQ hhM (k + 1) v - mapChain K g hgQ hgM (k + 1) v := by
  rw [vec_eq_sum_single v]
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← smul_add, ← smul_sub]
  congr 1
  rw [prismHomotopy_single, map_sum, bdry_single, map_sum, mapChain_single, mapChain_single]
  simp_rw [map_smul, bdry_normVec, prismHomotopy_single, Finset.smul_sum, smul_smul, ← pow_add]
  let P : ∀ {m : ℕ}, Chain Q m → Fin m → MonoChain Q (m + 1) :=
    fun c i => prismMono g h hgQ hhQ hgM hhM hle c i
  let sw : ℕ → MonoChain Q (k + 1) := fun r =>
    ⟨fun m => if m.val < r then g (c.1 m) else h (c.1 m),
     fun m => by dsimp only; split_ifs; exact hgQ _ (c.2.1 m); exact hhQ _ (c.2.1 m),
     fun m1 m2 hm12 => by
       dsimp only
       have hm12v : m1.val ≤ m2.val := hm12
       split_ifs with h1 h2 h2
       · exact hgM _ (c.2.1 m1) _ (c.2.1 m2) (c.2.2.monotone hm12)
       · exact (hgM _ (c.2.1 m1) _ (c.2.1 m2) (c.2.2.monotone hm12)).trans (hle _ (c.2.1 m2))
       · exfalso; omega
       · exact hhM _ (c.2.1 m1) _ (c.2.1 m2) (c.2.2.monotone hm12)⟩
  have hsw0 : sw 0 = mapMono h hhQ hhM (toMono c) := by
    ext m; simp [sw, mapMono, toMono]
  have hswk : sw (k + 1) = mapMono g hgQ hgM (toMono c) := by
    ext m; simp [sw, mapMono, toMono, m.isLt]
  have hdiag1 : ∀ i : Fin (k + 1), monoFace (P c i) i.castSucc = sw i.val := by
    intro i; ext m
    change (P c i).1 (i.castSucc.succAbove m) = (sw i.val).1 m
    dsimp only [P, prismMono, sw]
    by_cases hm : m.val < i.val
    · have ha : i.castSucc.succAbove m = m.castSucc := by
        ext; rw [succAbove_val]; simp only [Fin.val_castSucc]; split_ifs; omega
      rw [ha]; simp only [Fin.val_castSucc, hm, ite_true, le_of_lt hm, dite_true]
    · have ha : i.castSucc.succAbove m = m.succ := by
        ext; rw [succAbove_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs; omega
      rw [ha]; simp only [Fin.val_succ, hm, ite_false]
      have hnot : ¬ m.val + 1 ≤ i.val := by omega
      simp only [hnot, dite_false, Nat.add_sub_cancel]
  have hdiag2 : ∀ i : Fin (k + 1), monoFace (P c i) i.succ = sw (i.val + 1) := by
    intro i; ext m
    change (P c i).1 (i.succ.succAbove m) = (sw (i.val + 1)).1 m
    dsimp only [P, prismMono, sw]
    by_cases hm : m.val < i.val + 1
    · have ha : i.succ.succAbove m = m.castSucc := by
        ext; rw [succAbove_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs; omega
      rw [ha]; simp only [Fin.val_castSucc, hm, ite_true]
      have hle' : m.val ≤ i.val := by omega
      simp only [hle', dite_true]
    · have ha : i.succ.succAbove m = m.succ := by
        ext; rw [succAbove_val]; simp only [Fin.val_succ]; split_ifs; omega
      rw [ha]; simp only [Fin.val_succ, hm, ite_false]
      have hnot : ¬ m.val + 1 ≤ i.val := by omega
      simp only [hnot, dite_false, Nat.add_sub_cancel]
  have htel : ∑ i : Fin (k + 1),
      (normVec K (sw i.val) - normVec K (sw (i.val + 1))) =
      normVec K (sw 0) - normVec K (sw (k + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => normVec K (sw r) - normVec K (sw (r + 1)))]
    have htel' : ∀ n, ∑ r ∈ Finset.range n, (normVec K (sw r) - normVec K (sw (r + 1))) =
        normVec K (sw 0) - normVec K (sw n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; abel
    exact htel' (k + 1)
  let A : Finset (Fin (k + 1) × Fin (k + 2)) := Finset.univ
  let Alt := A.filter (fun p => p.2.val < p.1.val)
  let Agt := A.filter (fun p => p.1.val + 1 < p.2.val)
  let Ad1 := A.filter (fun p => p.2.val = p.1.val)
  let Ad2 := A.filter (fun p => p.2.val = p.1.val + 1)
  let B : Finset (Fin (k + 1) × Fin k) := Finset.univ
  let Ble := B.filter (fun q => q.1.val ≤ q.2.val)
  let Bgt := B.filter (fun q => q.2.val < q.1.val)
  let fA : Fin (k + 1) × Fin (k + 2) → (Chain Q (k + 1) → K) := fun p =>
    ((-1 : K) ^ (p.1.val + p.2.val)) • normVec K (monoFace (P c p.1) p.2)
  let fB : Fin (k + 1) × Fin k → (Chain Q (k + 1) → K) := fun q =>
    ((-1 : K) ^ (q.1.val + q.2.val)) • normVec K (P (face c q.1) q.2)
  have hA_eq : ∑ i : Fin (k + 1), ∑ j : Fin (k + 2),
      ((-1 : K) ^ (i.val + j.val)) • normVec K (monoFace (P c i) j) =
      ∑ p ∈ A, fA p := (Fintype.sum_prod_type fA).symm
  have hB_eq : ∑ j : Fin (k + 1), ∑ i : Fin k,
      ((-1 : K) ^ (j.val + i.val)) • normVec K (P (face c j) i) =
      ∑ q ∈ B, fB q := (Fintype.sum_prod_type fB).symm
  rw [hA_eq, hB_eq]
  have hApart : ∑ p ∈ A, fA p =
      (∑ p ∈ Alt, fA p) + (∑ p ∈ Agt, fA p) + (∑ p ∈ Ad1, fA p) + (∑ p ∈ Ad2, fA p) := by
    have hdisj1 : Disjoint Alt Agt := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hdisj2 : Disjoint (Alt ∪ Agt) Ad1 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_union] at hp1
      have h3 := (Finset.mem_filter.mp hp2).2
      rcases hp1 with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hdisj3 : Disjoint (Alt ∪ Agt ∪ Ad1) Ad2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_union, Finset.mem_union] at hp1
      have h4 := (Finset.mem_filter.mp hp2).2
      rcases hp1 with (h | h) | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hunion : Alt ∪ Agt ∪ Ad1 ∪ Ad2 = A := by
      ext p
      simp only [Finset.mem_union, Alt, Agt, Ad1, Ad2, Finset.mem_filter, A, Finset.mem_univ,
        true_and, iff_true]
      omega
    rw [← hunion, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hBpart : ∑ q ∈ B, fB q = (∑ q ∈ Ble, fB q) + (∑ q ∈ Bgt, fB q) := by
    have := Finset.sum_filter_add_sum_filter_not B (fun q => q.1.val ≤ q.2.val) fB
    rw [← this]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q; simp only [Bgt, Finset.mem_filter, not_le]
  have hcancel1 : (∑ p ∈ Alt, fA p) + (∑ q ∈ Ble, fB q) = 0 := by
    have hbij : ∑ p ∈ Alt, fA p = ∑ q ∈ Ble, - fB q := by
      refine Finset.sum_bij
        (fun p hp =>
          (⟨p.2.val, by have := (Finset.mem_filter.mp hp).2; have := p.1.isLt; omega⟩,
           ⟨p.1.val - 1, by have := (Finset.mem_filter.mp hp).2; have := p.1.isLt; omega⟩))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro p1 hp1 p2 hp2 heq
        have hlt1 := (Finset.mem_filter.mp hp1).2
        have hlt2 := (Finset.mem_filter.mp hp2).2
        have h1 := congrArg (fun x => x.1.val) heq
        have h2 := congrArg (fun x => x.2.val) heq
        dsimp only at h1 h2
        ext <;> omega
      · intro q hq
        have hle' := (Finset.mem_filter.mp hq).2
        have hq1 := q.1.isLt
        have hq2 := q.2.isLt
        refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · ext <;> simp
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        have hp1_lt := p.1.isLt
        dsimp only [fA, fB]
        rw [← neg_smul]
        have hmeq : monoFace (P c p.1) p.2 =
            P (face c ⟨p.2.val, by omega⟩) ⟨p.1.val - 1, by omega⟩ := by
          ext m
          change (P c p.1).1 (p.2.succAbove m) =
            (P (face c ⟨p.2.val, by omega⟩) ⟨p.1.val - 1, by omega⟩).1 m
          dsimp only [P, prismMono, face]
          have hs1 := succAbove_val p.2 m
          by_cases hm1 : m.val < p.2.val
          · have hv1 : (p.2.succAbove m).val = m.val := by rw [hs1]; simp [hm1]
            have hcond1 : (p.2.succAbove m).val ≤ p.1.val := by omega
            have hcond2 : m.val ≤ p.1.val - 1 := by omega
            simp only [hcond1, hcond2, dite_true, Function.comp_apply]
            have hs2 := succAbove_val (⟨p.2.val, by omega⟩ : Fin (k + 1)) ⟨m.val, by omega⟩
            refine congrArg (fun idx => g (c.1 idx)) (Fin.ext ?_)
            change (p.2.succAbove m).val =
              ((⟨p.2.val, by omega⟩ : Fin (k + 1)).succAbove ⟨m.val, by omega⟩).val
            rw [hs2]; dsimp only; split_ifs; omega
          · by_cases hm2 : m.val ≤ p.1.val - 1
            · have hv1 : (p.2.succAbove m).val = m.val + 1 := by rw [hs1]; simp [hm1]
              have hcond1 : (p.2.succAbove m).val ≤ p.1.val := by omega
              simp only [hcond1, hm2, dite_true, Function.comp_apply]
              have hs2 := succAbove_val (⟨p.2.val, by omega⟩ : Fin (k + 1)) ⟨m.val, by omega⟩
              refine congrArg (fun idx => g (c.1 idx)) (Fin.ext ?_)
              change (p.2.succAbove m).val =
                ((⟨p.2.val, by omega⟩ : Fin (k + 1)).succAbove ⟨m.val, by omega⟩).val
              rw [hs2]; dsimp only; split_ifs; omega
            · have hv1 : (p.2.succAbove m).val = m.val + 1 := by rw [hs1]; simp [hm1]
              have hcond1 : ¬ (p.2.succAbove m).val ≤ p.1.val := by omega
              simp only [hcond1, hm2, dite_false, Function.comp_apply]
              have hs2 :=
                succAbove_val (⟨p.2.val, by omega⟩ : Fin (k + 1)) ⟨m.val - 1, by omega⟩
              refine congrArg (fun idx => h (c.1 idx)) (Fin.ext ?_)
              change (p.2.succAbove m).val - 1 =
                ((⟨p.2.val, by omega⟩ : Fin (k + 1)).succAbove ⟨m.val - 1, by omega⟩).val
              rw [hs2]; dsimp only; split_ifs <;> omega
        rw [hmeq]
        congr 1
        have hexp : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
  have hcancel2 : (∑ p ∈ Agt, fA p) + (∑ q ∈ Bgt, fB q) = 0 := by
    have hbij : ∑ p ∈ Agt, fA p = ∑ q ∈ Bgt, - fB q := by
      refine Finset.sum_bij
        (fun p hp =>
          (⟨p.2.val - 1, by have := (Finset.mem_filter.mp hp).2; have := p.2.isLt; omega⟩,
           ⟨p.1.val, by have := (Finset.mem_filter.mp hp).2; have := p.2.isLt; omega⟩))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro p1 hp1 p2 hp2 heq
        have hgt1 := (Finset.mem_filter.mp hp1).2
        have hgt2 := (Finset.mem_filter.mp hp2).2
        have h1 := congrArg (fun x => x.1.val) heq
        have h2 := congrArg (fun x => x.2.val) heq
        dsimp only at h1 h2
        ext <;> omega
      · intro q hq
        have hgt := (Finset.mem_filter.mp hq).2
        refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val + 1, by omega⟩), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · ext <;> simp
      · intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        have hp2_lt := p.2.isLt
        dsimp only [fA, fB]
        rw [← neg_smul]
        have hmeq : monoFace (P c p.1) p.2 =
            P (face c ⟨p.2.val - 1, by omega⟩) ⟨p.1.val, by omega⟩ := by
          ext m
          change (P c p.1).1 (p.2.succAbove m) =
            (P (face c ⟨p.2.val - 1, by omega⟩) ⟨p.1.val, by omega⟩).1 m
          dsimp only [P, prismMono, face]
          have hs1 := succAbove_val p.2 m
          by_cases hm1 : m.val ≤ p.1.val
          · have hlt2 : m.val < p.2.val := by omega
            have hv1 : (p.2.succAbove m).val = m.val := by rw [hs1]; simp only [hlt2, ite_true]
            have hcond1 : (p.2.succAbove m).val ≤ p.1.val := by omega
            simp only [hcond1, hm1, dite_true, Function.comp_apply]
            have hs2 :=
              succAbove_val (⟨p.2.val - 1, by omega⟩ : Fin (k + 1)) ⟨m.val, by omega⟩
            refine congrArg (fun idx => g (c.1 idx)) (Fin.ext ?_)
            change (p.2.succAbove m).val =
              ((⟨p.2.val - 1, by omega⟩ : Fin (k + 1)).succAbove ⟨m.val, by omega⟩).val
            rw [hs2]; dsimp only; split_ifs <;> omega
          · by_cases hm2 : m.val < p.2.val
            · have hv1 : (p.2.succAbove m).val = m.val := by rw [hs1]; simp only [hm2, ite_true]
              have hcond1 : ¬ (p.2.succAbove m).val ≤ p.1.val := by omega
              simp only [hcond1, hm1, dite_false, Function.comp_apply]
              have hs2 :=
                succAbove_val (⟨p.2.val - 1, by omega⟩ : Fin (k + 1)) ⟨m.val - 1, by omega⟩
              refine congrArg (fun idx => h (c.1 idx)) (Fin.ext ?_)
              change (p.2.succAbove m).val - 1 =
                ((⟨p.2.val - 1, by omega⟩ : Fin (k + 1)).succAbove ⟨m.val - 1, by omega⟩).val
              rw [hs2]; dsimp only; split_ifs <;> omega
            · have hv1 : (p.2.succAbove m).val = m.val + 1 := by
                rw [hs1]; simp only [hm2, ite_false]
              have hcond1 : ¬ (p.2.succAbove m).val ≤ p.1.val := by omega
              simp only [hcond1, hm1, dite_false, Function.comp_apply]
              have hs2 :=
                succAbove_val (⟨p.2.val - 1, by omega⟩ : Fin (k + 1)) ⟨m.val - 1, by omega⟩
              refine congrArg (fun idx => h (c.1 idx)) (Fin.ext ?_)
              change (p.2.succAbove m).val - 1 =
                ((⟨p.2.val - 1, by omega⟩ : Fin (k + 1)).succAbove ⟨m.val - 1, by omega⟩).val
              rw [hs2]; dsimp only; split_ifs <;> omega
        rw [hmeq]
        congr 1
        have hexp : p.1.val + p.2.val = ((p.2.val - 1) + p.1.val) + 1 := by omega
        rw [hexp, pow_succ]
        ring
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
  have hd1_eq : ∑ p ∈ Ad1, fA p = ∑ i : Fin (k + 1), normVec K (sw i.val) := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 h1
      have e1 := (Finset.mem_filter.mp hp1).2
      have e2 := (Finset.mem_filter.mp hp2).2
      ext
      · exact congrArg Fin.val h1
      · have := congrArg Fin.val h1; omega
    · intro i _
      exact ⟨(i, i.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have heq : p.2 = p.1.castSucc := Fin.ext (Finset.mem_filter.mp hp).2
      dsimp only [fA]
      rw [heq, hdiag1 p.1]
      have hsign : (-1 : K) ^ (p.1.val + p.1.castSucc.val) = 1 := by
        simp only [Fin.val_castSucc, ← two_mul, pow_mul]
        norm_num
      rw [hsign, one_smul]
  have hd2_eq : ∑ p ∈ Ad2, fA p = ∑ i : Fin (k + 1), - normVec K (sw (i.val + 1)) := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 h1
      have e1 := (Finset.mem_filter.mp hp1).2
      have e2 := (Finset.mem_filter.mp hp2).2
      ext
      · exact congrArg Fin.val h1
      · have := congrArg Fin.val h1; omega
    · intro i _
      exact ⟨(i, i.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have heq : p.2 = p.1.succ := Fin.ext (Finset.mem_filter.mp hp).2
      dsimp only [fA]
      rw [heq, hdiag2 p.1]
      have hsign : (-1 : K) ^ (p.1.val + p.1.succ.val) = -1 := by
        simp only [Fin.val_succ, ← add_assoc, ← two_mul, pow_succ, pow_mul]
        norm_num
      rw [hsign, neg_one_smul]
  rw [hApart, hBpart]
  have hrearr :
      ((∑ p ∈ Alt, fA p) + (∑ p ∈ Agt, fA p) + (∑ p ∈ Ad1, fA p) + (∑ p ∈ Ad2, fA p)) +
      ((∑ q ∈ Ble, fB q) + (∑ q ∈ Bgt, fB q)) =
      ((∑ p ∈ Alt, fA p) + (∑ q ∈ Ble, fB q)) +
      ((∑ p ∈ Agt, fA p) + (∑ q ∈ Bgt, fB q)) +
      ((∑ p ∈ Ad1, fA p) + (∑ p ∈ Ad2, fA p)) := by abel
  rw [hrearr, hcancel1, hcancel2, zero_add, zero_add, hd1_eq, hd2_eq, ← Finset.sum_add_distrib]
  simp_rw [← sub_eq_add_neg]
  rw [htel, hsw0, hswk]

lemma acyclic_of_cone (K : Type*) [CommRing K] {Q : Finset α} (m : α) (hm : m ∈ Q)
    (f : α → α) (hfQ : ∀ x ∈ Q, f x ∈ Q) (hfM : ∀ x ∈ Q, ∀ y ∈ Q, x ≤ y → f x ≤ f y)
    (h1 : ∀ x ∈ Q, x ≤ f x) (h2 : ∀ x ∈ Q, m ≤ f x) : Acyclic K Q := by
  rw [acyclic_iff]
  refine ⟨fun z => ?_, fun k z hz => ?_⟩
  · let c0 : Chain Q 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    let cm : Chain Q 1 := ⟨fun _ => m, fun _ => hm, fun a b hab => by
      exfalso; exact ne_of_lt hab (Subsingleton.elim a b)⟩
    refine ⟨z c0 • Pi.single cm (1 : K), ?_⟩
    rw [map_smul, bdry_single]
    ext d
    have hdc : d = c0 := by ext i; exact Fin.elim0 i
    have hfc : face cm 0 = c0 := by ext i; exact Fin.elim0 i
    rw [hdc, Fin.sum_univ_one, hfc]
    simp
  · let H1 := prismHomotopy K id f (fun _ h => h) hfQ (fun _ _ _ _ h => h) hfM h1
    let H2 := prismHomotopy K (fun _ => m) f (fun _ _ => hm) hfQ
      (fun _ _ _ _ _ => le_rfl) hfM h2
    have heq1 := prism_homotopy_eq K id f (fun _ h => h) hfQ (fun _ _ _ _ h => h) hfM h1 k z
    have heq2 := prism_homotopy_eq K (fun _ => m) f (fun _ _ => hm) hfQ
      (fun _ _ _ _ _ => le_rfl) hfM h2 k z
    rw [hz, map_zero, add_zero, mapChain_id] at heq1
    rw [hz, map_zero, add_zero] at heq2
    have hconst : mapChain K (fun _ => m) (fun _ _ => hm)
        (fun _ _ _ _ _ => le_rfl) (k + 1) z = 0 := by
      cases k with
      | zero =>
        let cm : Chain Q 1 := ⟨fun _ => m, fun _ => hm, fun a b hab => by
          exfalso; exact ne_of_lt hab (Subsingleton.elim a b)⟩
        let c0 : Chain Q 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        have hsum : ∑ c : Chain Q 1, z c = 0 := by
          have hz0 := congrFun hz c0
          simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hz0
          have hterm : ∀ c : Chain Q 1,
              (∑ j : Fin 1, if face c j = c0 then ((-1 : K) ^ (j : ℕ)) * z c else 0) = z c := by
            intro c
            rw [Fin.sum_univ_one]
            have hfc : face c 0 = c0 := by ext i; exact Fin.elim0 i
            simp [hfc]
          simp_rw [hterm] at hz0
          exact hz0
        simp only [mapChain, LinearMap.coe_mk, AddHom.coe_mk]
        have hterm : ∀ c : Chain Q 1,
            normVec K (mapMono (fun _ => m) (fun _ _ => hm)
              (fun _ _ _ _ _ => le_rfl) (toMono c)) = Pi.single cm (1 : K) := by
          intro c
          have hst : StrictMono ((fun _ : Fin 1 => m)) := fun a b hab => by
            exfalso; exact ne_of_lt hab (Subsingleton.elim a b)
          unfold normVec mapMono toMono
          simp only [Function.comp_def, hst, dite_true]
          rfl
        simp_rw [hterm, ← Finset.sum_smul, hsum, zero_smul]
      | succ k' =>
        simp only [mapChain, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_eq_zero (fun c _ => ?_)
        have hnst : ¬ StrictMono (fun _ : Fin (k' + 2) => m) := by
          intro hst
          exact lt_irrefl m (hst (show (0 : Fin (k' + 2)) < 1 by simp))
        unfold normVec mapMono toMono
        simp only [Function.comp_def, hnst, dite_false, smul_zero]
    rw [hconst, sub_zero] at heq2
    refine ⟨H2 (k + 1) z - H1 (k + 1) z, ?_⟩
    rw [map_sub, heq1, heq2]
    abel

lemma acyclic_of_has_top (K : Type*) [CommRing K] {Q : Finset α} (M : α) (hM : M ∈ Q)
    (htop : ∀ x ∈ Q, x ≤ M) : Acyclic K Q :=
  acyclic_of_cone K M hM (fun _ => M) (fun _ _ => hM) (fun _ _ _ _ _ => le_rfl) htop
    (fun _ _ => le_rfl)

lemma acyclic_of_orderIso {β : Type*} [Fintype β] [PartialOrder β] [DecidableEq β]
    [DecidableRel (· < · : β → β → Prop)]
    (K : Type*) [CommRing K] {Q : Finset α} {R : Finset β}
    (f : α → β) (g : β → α)
    (hfQ : ∀ x ∈ Q, f x ∈ R) (hgR : ∀ y ∈ R, g y ∈ Q)
    (hfg : ∀ y ∈ R, f (g y) = y) (hgf : ∀ x ∈ Q, g (f x) = x)
    (hfM : ∀ x ∈ Q, ∀ y ∈ Q, x < y → f x < f y)
    (hgM : ∀ x ∈ R, ∀ y ∈ R, x < y → g x < g y)
    (hQ : Acyclic K Q) : Acyclic K R := by
  let e : ∀ k, Chain Q k ≃ Chain R k := fun k =>
    { toFun := fun c => ⟨f ∘ c.1, fun i => hfQ _ (c.2.1 i),
        fun a b hab => hfM _ (c.2.1 a) _ (c.2.1 b) (c.2.2 hab)⟩
      invFun := fun d => ⟨g ∘ d.1, fun i => hgR _ (d.2.1 i),
        fun a b hab => hgM _ (d.2.1 a) _ (d.2.1 b) (d.2.2 hab)⟩
      left_inv := fun c => by ext i; exact hgf _ (c.2.1 i)
      right_inv := fun d => by ext i; exact hfg _ (d.2.1 i) }
  have hface : ∀ k (c : Chain Q (k + 1)) (j : Fin (k + 1)),
      face (e (k + 1) c) j = e k (face c j) := fun _ _ _ => rfl
  let Φ : ∀ k, (Chain Q k → K) ≃ₗ[K] (Chain R k → K) := fun k =>
    { toFun := fun v d => v ((e k).symm d)
      invFun := fun w c => w (e k c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext c; simp
      right_inv := fun w => by ext d; simp }
  have hcomm : ∀ k (v : Chain Q (k + 1) → K),
      bdry K R k (Φ (k + 1) v) = Φ k (bdry K Q k v) := by
    intro k v
    ext d
    simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Φ, LinearEquiv.coe_mk]
    refine Equiv.sum_comp (e (k + 1)) (fun c => ∑ j : Fin (k + 1),
      if face c j = d then ((-1 : K) ^ (j : ℕ)) * v ((e (k + 1)).symm c) else 0) |>.symm.trans ?_
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [(e (k + 1)).symm_apply_apply, hface]
    have hiff : e k (face c j) = d ↔ face c j = (e k).symm d :=
      ((e k).eq_symm_apply).symm
    simp only [hiff]
  rw [acyclic_iff] at hQ ⊢
  refine ⟨fun z => ?_, fun k z hz => ?_⟩
  · obtain ⟨w, hw⟩ := hQ.1 ((Φ 0).symm z)
    refine ⟨Φ 1 w, ?_⟩
    rw [hcomm, hw, (Φ 0).apply_symm_apply]
  · have hz' : bdry K Q k ((Φ (k + 1)).symm z) = 0 := by
      apply (Φ k).injective
      rw [← hcomm, (Φ (k + 1)).apply_symm_apply, hz, map_zero]
    obtain ⟨w, hw⟩ := hQ.2 k ((Φ (k + 1)).symm z) hz'
    refine ⟨Φ (k + 2) w, ?_⟩
    rw [hcomm, hw, (Φ (k + 1)).apply_symm_apply]

lemma mayer_vietoris (K : Type*) [CommRing K] {Q Q0 Q1 : Finset α}
    (hQ0 : Q0 ⊆ Q) (hQ1 : Q1 ⊆ Q)
    (hcover : ∀ k (c : Chain Q k), (∀ i, c.1 i ∈ Q0) ∨ (∀ i, c.1 i ∈ Q1))
    (hA0 : Acyclic K Q0) (hA1 : Acyclic K Q1) (hAI : Acyclic K (Q0 ∩ Q1)) :
    Acyclic K Q := by
  let extVec : ∀ {A B : Finset α} (_ : A ⊆ B) (k : ℕ),
      (Chain A k → K) →ₗ[K] (Chain B k → K) := fun {A _} _ k =>
    { toFun := fun v c => if hc : ∀ i, c.1 i ∈ A then v ⟨c.1, hc, c.2.2⟩ else 0
      map_add' := fun u v => by
        ext c
        change (if hc : ∀ i, c.1 i ∈ A then (u + v) ⟨c.1, hc, c.2.2⟩ else 0) =
          (if hc : ∀ i, c.1 i ∈ A then u ⟨c.1, hc, c.2.2⟩ else 0) +
          (if hc : ∀ i, c.1 i ∈ A then v ⟨c.1, hc, c.2.2⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r v => by
        ext c
        change (if hc : ∀ i, c.1 i ∈ A then (r • v) ⟨c.1, hc, c.2.2⟩ else 0) =
          r * (if hc : ∀ i, c.1 i ∈ A then v ⟨c.1, hc, c.2.2⟩ else 0)
        split_ifs <;> simp }
  have hext_bdry : ∀ {A B : Finset α} (hAB : A ⊆ B) (k : ℕ) (v : Chain A (k + 1) → K),
      bdry K B k (extVec hAB (k + 1) v) = extVec hAB k (bdry K A k v) := by
    intro A B hAB k v
    rw [vec_eq_sum_single v, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    let cB : Chain B (k + 1) := ⟨c.1, fun i => hAB (c.2.1 i), c.2.2⟩
    have hs : extVec hAB (k + 1) (Pi.single c (1 : K)) = Pi.single cB (1 : K) := by
      ext d
      simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hd : ∀ i, d.1 i ∈ A
      · rw [dite_pos_of hd]
        simp only [Pi.single_apply]
        by_cases h1 : (⟨d.1, hd, d.2.2⟩ : Chain A (k + 1)) = c
        · have h2 : d = cB := Subtype.ext (congrArg (fun x : Chain A (k + 1) => x.1) h1)
          rw [ite_pos_of h1, ite_pos_of h2]
        · have h2 : d ≠ cB :=
            fun heq => h1 (Subtype.ext (congrArg (fun x : Chain B (k + 1) => x.1) heq))
          rw [ite_neg_of h1, ite_neg_of h2]
      · rw [dite_neg_of hd]
        simp only [Pi.single_apply]
        have h2 : d ≠ cB := fun heq => hd (heq ▸ c.2.1)
        rw [ite_neg_of h2]
    rw [hs, bdry_single, bdry_single, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul]
    congr 1
    ext d
    simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hd : ∀ i, d.1 i ∈ A
    · rw [dite_pos_of hd]
      simp only [Pi.single_apply]
      by_cases h1 : (⟨d.1, hd, d.2.2⟩ : Chain A k) = face c j
      · have h2 : d = face cB j := Subtype.ext (congrArg (fun x : Chain A k => x.1) h1)
        rw [ite_pos_of h1, ite_pos_of h2]
      · have h2 : d ≠ face cB j :=
          fun heq => h1 (Subtype.ext (congrArg (fun x : Chain B k => x.1) heq))
        rw [ite_neg_of h1, ite_neg_of h2]
    · rw [dite_neg_of hd]
      simp only [Pi.single_apply]
      have h2 : d ≠ face cB j := fun heq => hd (heq ▸ (face c j).2.1)
      rw [ite_neg_of h2]
  let ext0 := extVec hQ0
  let ext1 := extVec hQ1
  let extI0 := extVec (Finset.inter_subset_left (s₁ := Q0) (s₂ := Q1))
  let extI1 := extVec (Finset.inter_subset_right (s₁ := Q0) (s₂ := Q1))
  have hcomp0 : ∀ k (v : Chain (Q0 ∩ Q1) k → K),
      ext0 k (extI0 k v) = extVec (Finset.inter_subset_left.trans hQ0) k v := by
    intro k v; ext c
    simp only [ext0, extI0, extVec, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : ∀ i, c.1 i ∈ Q0 ∩ Q1
    · have h0 : ∀ i, c.1 i ∈ Q0 := fun i => (Finset.mem_inter.mp (hi i)).1
      rw [dite_pos_of h0, dite_pos_of hi]
    · by_cases h0 : ∀ i, c.1 i ∈ Q0
      · rw [dite_pos_of h0, dite_neg_of hi]
      · rw [dite_neg_of h0, dite_neg_of hi]
  have hcomp1 : ∀ k (v : Chain (Q0 ∩ Q1) k → K),
      ext1 k (extI1 k v) = extVec (Finset.inter_subset_left.trans hQ0) k v := by
    intro k v; ext c
    simp only [ext1, extI1, extVec, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : ∀ i, c.1 i ∈ Q0 ∩ Q1
    · have h1 : ∀ i, c.1 i ∈ Q1 := fun i => (Finset.mem_inter.mp (hi i)).2
      rw [dite_pos_of h1, dite_pos_of hi]
    · by_cases h1 : ∀ i, c.1 i ∈ Q1
      · rw [dite_pos_of h1, dite_neg_of hi]
      · rw [dite_neg_of h1, dite_neg_of hi]
  have hsurj : ∀ k (z : Chain Q k → K),
      ∃ (u : Chain Q0 k → K) (w : Chain Q1 k → K), ext0 k u + ext1 k w = z := by
    intro k z
    let u : Chain Q0 k → K := fun c => z ⟨c.1, fun i => hQ0 (c.2.1 i), c.2.2⟩
    let w : Chain Q1 k → K := fun c =>
      if ∀ i, c.1 i ∈ Q0 then 0 else z ⟨c.1, fun i => hQ1 (c.2.1 i), c.2.2⟩
    refine ⟨u, w, ?_⟩
    ext c
    simp only [Pi.add_apply, ext0, ext1, extVec, LinearMap.coe_mk, AddHom.coe_mk, u, w]
    rcases hcover k c with hc0 | hc1
    · by_cases hc1 : ∀ i, c.1 i ∈ Q1
      · rw [dite_pos_of hc0, dite_pos_of hc1, ite_pos_of hc0]; exact add_zero _
      · rw [dite_pos_of hc0, dite_neg_of hc1, add_zero]
    · by_cases hc0 : ∀ i, c.1 i ∈ Q0
      · rw [dite_pos_of hc0, dite_pos_of hc1, ite_pos_of hc0]; exact add_zero _
      · rw [dite_neg_of hc0, dite_pos_of hc1, ite_neg_of hc0, zero_add]
  have hker : ∀ k (u : Chain Q0 k → K) (w : Chain Q1 k → K),
      ext0 k u + ext1 k w = 0 →
      ∃ y : Chain (Q0 ∩ Q1) k → K, u = extI0 k y ∧ w = - extI1 k y := by
    intro k u w hsum
    let y : Chain (Q0 ∩ Q1) k → K :=
      fun c => u ⟨c.1, fun i => (Finset.mem_inter.mp (c.2.1 i)).1, c.2.2⟩
    refine ⟨y, ?_, ?_⟩
    · ext c
      have hc := congrFun hsum ⟨c.1, fun i => hQ0 (c.2.1 i), c.2.2⟩
      have hc0 : ∀ i, c.1 i ∈ Q0 := c.2.1
      simp only [Pi.add_apply, Pi.zero_apply, ext0, ext1, extI0, extVec, LinearMap.coe_mk,
        AddHom.coe_mk, y] at hc ⊢
      rw [dite_pos_of hc0] at hc
      by_cases hc1 : ∀ i, c.1 i ∈ Q1
      · have hci : ∀ i, c.1 i ∈ Q0 ∩ Q1 := fun i => Finset.mem_inter.mpr ⟨hc0 i, hc1 i⟩
        rw [dite_pos_of hci]
      · have hnci : ¬ ∀ i, c.1 i ∈ Q0 ∩ Q1 := fun h => hc1 (fun i => (Finset.mem_inter.mp (h i)).2)
        rw [dite_neg_of hc1, add_zero] at hc
        rw [dite_neg_of hnci]
        exact hc
    · ext c
      have hc := congrFun hsum ⟨c.1, fun i => hQ1 (c.2.1 i), c.2.2⟩
      have hc1 : ∀ i, c.1 i ∈ Q1 := c.2.1
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, ext0, ext1, extI1, extVec,
        LinearMap.coe_mk, AddHom.coe_mk, y] at hc ⊢
      rw [dite_pos_of hc1] at hc
      by_cases hc0 : ∀ i, c.1 i ∈ Q0
      · have hci : ∀ i, c.1 i ∈ Q0 ∩ Q1 := fun i => Finset.mem_inter.mpr ⟨hc0 i, hc1 i⟩
        rw [dite_pos_of hc0] at hc
        rw [dite_pos_of hci]
        exact eq_neg_of_add_eq_zero_right hc
      · have hnci : ¬ ∀ i, c.1 i ∈ Q0 ∩ Q1 := fun h => hc0 (fun i => (Finset.mem_inter.mp (h i)).1)
        rw [dite_neg_of hc0, zero_add] at hc
        rw [dite_neg_of hnci, neg_zero]
        exact hc
  have hinjI0 : ∀ k, Function.Injective (extI0 k) := by
    intro k y1 y2 heq
    ext c
    have hc := congrFun heq ⟨c.1, fun i => (Finset.mem_inter.mp (c.2.1 i)).1, c.2.2⟩
    have hci : ∀ i, c.1 i ∈ Q0 ∩ Q1 := c.2.1
    simp only [extI0, extVec, LinearMap.coe_mk, AddHom.coe_mk] at hc
    rw [dite_pos_of hci, dite_pos_of hci] at hc
    exact hc
  rw [acyclic_iff] at hA0 hA1 hAI ⊢
  refine ⟨fun z => ?_, fun k z hz => ?_⟩
  · obtain ⟨u, w, huw⟩ := hsurj 0 z
    obtain ⟨U, hU⟩ := hA0.1 u
    obtain ⟨W, hW⟩ := hA1.1 w
    refine ⟨ext0 1 U + ext1 1 W, ?_⟩
    rw [map_add, hext_bdry hQ0, hext_bdry hQ1, hU, hW, huw]
  · obtain ⟨u, w, huw⟩ := hsurj (k + 1) z
    have hbd : ext0 k (bdry K Q0 k u) + ext1 k (bdry K Q1 k w) = 0 := by
      rw [← hext_bdry hQ0, ← hext_bdry hQ1, ← map_add, huw, hz]
    obtain ⟨y, hyu, hyw⟩ := hker k _ _ hbd
    have hex_a : ∃ a : Chain (Q0 ∩ Q1) (k + 1) → K, bdry K (Q0 ∩ Q1) k a = y := by
      cases k with
      | zero => exact hAI.1 y
      | succ k' =>
        refine hAI.2 k' y ?_
        apply hinjI0 k'
        rw [← hext_bdry (Finset.inter_subset_left (s₁ := Q0) (s₂ := Q1)), ← hyu,
          bdry_comp_bdry, map_zero]
    obtain ⟨a, ha⟩ := hex_a
    have hdu : bdry K Q0 k (u - extI0 (k + 1) a) = 0 := by
      rw [map_sub, hext_bdry (Finset.inter_subset_left (s₁ := Q0) (s₂ := Q1)), ha, hyu, sub_self]
    have hdw : bdry K Q1 k (w + extI1 (k + 1) a) = 0 := by
      rw [map_add, hext_bdry (Finset.inter_subset_right (s₁ := Q0) (s₂ := Q1)),
        ha, hyw, neg_add_cancel]
    obtain ⟨U, hU⟩ := hA0.2 k _ hdu
    obtain ⟨W, hW⟩ := hA1.2 k _ hdw
    refine ⟨ext0 (k + 2) U + ext1 (k + 2) W, ?_⟩
    rw [map_add, hext_bdry hQ0, hext_bdry hQ1, hU, hW, map_sub, map_add, hcomp0, hcomp1]
    calc ext0 (k + 1) u - extVec (Finset.inter_subset_left.trans hQ0) (k + 1) a +
          (ext1 (k + 1) w + extVec (Finset.inter_subset_left.trans hQ0) (k + 1) a)
        = ext0 (k + 1) u + ext1 (k + 1) w := by abel
      _ = z := huw

end ChainComplex

section NonEvasive

def restrictTree {U : Type} [DecidableEq U] (e : U) (val : Bool) :
    DTree U → DTree {u : U // u ≠ e}
  | .leaf b => .leaf b
  | .query a t0 t1 =>
    if h : a = e then
      if val then restrictTree e val t1 else restrictTree e val t0
    else
      .query ⟨a, h⟩ (restrictTree e val t0) (restrictTree e val t1)

lemma restrictTree_depth {U : Type} [DecidableEq U] (e : U) (val : Bool) (t : DTree U) :
    (restrictTree e val t).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [restrictTree, DTree.depth]
  | query a t0 t1 ih0 ih1 =>
    simp only [restrictTree, DTree.depth]
    split_ifs
    · exact ih1.trans (by omega)
    · exact ih0.trans (by omega)
    · simp only [DTree.depth]; omega

lemma restrictTree_eval {U : Type} [DecidableEq U] (e : U) (val : Bool) (t : DTree U)
    (x' : {u : U // u ≠ e} → Bool) :
    (restrictTree e val t).eval x' =
      t.eval (fun u => if h : u = e then val else x' ⟨u, h⟩) := by
  induction t with
  | leaf b => rfl
  | query a t0 t1 ih0 ih1 =>
    simp only [restrictTree, DTree.eval]
    by_cases h : a = e
    · subst h
      simp only [dite_true]
      cases val
      · simpa using ih0
      · simpa using ih1
    · simp only [h, dite_false, DTree.eval]
      cases x' ⟨a, h⟩
      · simpa using ih0
      · simpa using ih1

def complexOf {U : Type} [Fintype U] [DecidableEq U] (f : (U → Bool) → Bool) :
    Finset (Finset U) :=
  Finset.univ.filter (fun S => S.Nonempty ∧ f (fun u => decide (u ∈ S)) = false)

lemma acyclic_of_non_evasive (K : Type*) [CommRing K] [Nontrivial K] :
    ∀ m : ℕ, ∀ (U : Type) [Fintype U] [DecidableEq U], Fintype.card U = m →
      ∀ (f : (U → Bool) → Bool),
        (∀ x y, (∀ u, x u = true → y u = true) → f x = true → f y = true) →
        f (fun _ => false) = false → f (fun _ => true) = true →
        ∀ (T : DTree U), (∀ x, T.eval x = f x) → T.depth < m →
        Acyclic K (complexOf f) := by
  intro m
  induction m with
  | zero =>
    intro U _ _ hcard f _ hf0 hf1 _ _ hlt
    omega
  | succ m ih =>
    intro U _ _ hcard f hmono hf0 hf1 T heval hlt
    cases T with
    | leaf b =>
      have h0 := heval (fun _ => false)
      have h1 := heval (fun _ => true)
      simp only [DTree.eval] at h0 h1
      rw [hf0] at h0; rw [hf1] at h1
      rw [h0] at h1; exact False.elim (Bool.noConfusion h1)
    | query e t0 t1 =>
      simp only [DTree.depth] at hlt
      have ht0_lt : t0.depth < m := by omega
      have ht1_lt : t1.depth < m := by omega
      have hm_pos : 1 ≤ m := by omega
      let U' := {u : U // u ≠ e}
      have hcard' : Fintype.card U' = m := by
        have hsub : Fintype.card {u : U // u = e} = 1 := Fintype.card_unique
        have hc := Fintype.card_subtype_compl (fun u : U => u = e)
        change Fintype.card {u : U // ¬ u = e} = m
        rw [hc, hcard, hsub]
        omega
      let extF : Bool → (U' → Bool) → (U → Bool) := fun val x' u =>
        if h : u = e then val else x' ⟨u, h⟩
      let f0 : (U' → Bool) → Bool := fun x' => f (extF false x')
      let f1 : (U' → Bool) → Bool := fun x' => f (extF true x')
      have hf0_mono : ∀ x y, (∀ u, x u = true → y u = true) → f0 x = true → f0 y = true := by
        intro x y hxy hx
        refine hmono _ _ (fun u hu => ?_) hx
        dsimp only [extF] at hu ⊢
        split_ifs with h
        · simp only [h, dite_true] at hu; exact False.elim (Bool.noConfusion hu)
        · simp only [h, dite_false] at hu; exact hxy ⟨u, h⟩ hu
      have hf1_mono : ∀ x y, (∀ u, x u = true → y u = true) → f1 x = true → f1 y = true := by
        intro x y hxy hx
        refine hmono _ _ (fun u hu => ?_) hx
        dsimp only [extF] at hu ⊢
        split_ifs with h
        · rfl
        · simp only [h, dite_false] at hu; exact hxy ⟨u, h⟩ hu
      have hf0_bot : f0 (fun _ => false) = false := by
        have h : extF false (fun _ => false) = fun _ => false := by
          funext u; dsimp only [extF]; split_ifs <;> rfl
        simp only [f0, h, hf0]
      have hf1_top : f1 (fun _ => true) = true := by
        have h : extF true (fun _ => true) = fun _ => true := by
          funext u; dsimp only [extF]; split_ifs <;> rfl
        simp only [f1, h, hf1]
      have ht0_eval : ∀ x', (restrictTree e false t0).eval x' = f0 x' := by
        intro x'
        rw [restrictTree_eval]
        have h := heval (extF false x')
        simp only [DTree.eval, extF, dite_true, Bool.false_eq_true, ite_false] at h
        exact h
      have ht1_eval : ∀ x', (restrictTree e true t1).eval x' = f1 x' := by
        intro x'
        rw [restrictTree_eval]
        have h := heval (extF true x')
        simp only [DTree.eval, extF, dite_true, ite_true] at h
        exact h
      let emb : Finset U' → Finset U := fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let proj : Finset U → Finset U' := fun S =>
        Finset.univ.filter (fun u : U' => u.1 ∈ S)
      have hemb_proj : ∀ S : Finset U, e ∉ S → emb (proj S) = S := by
        intro S hne
        ext u
        simp only [emb, proj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hu; exact ⟨⟨u, fun heq => hne (heq ▸ hu)⟩, hu, rfl⟩
      have hproj_emb : ∀ S : Finset U', proj (emb S) = S := by
        intro S; ext u
        simp [emb, proj]
      have hemb_lt : ∀ S T : Finset U', S < T → emb S < emb T := fun S T h =>
        Finset.map_ssubset_map.mpr h
      have hproj_lt : ∀ S T : Finset U, e ∉ S → e ∉ T → S < T → proj S < proj T := by
        intro S T hS hT hlt
        rw [Finset.ssubset_iff_subset_ne] at hlt ⊢
        refine ⟨fun u hu => ?_, fun heq => hlt.2 ?_⟩
        · simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact hlt.1 hu
        · rw [← hemb_proj S hS, ← hemb_proj T hT, heq]
      have hdel_acyc : Acyclic K (complexOf f0) := by
        cases htop0 : f0 (fun _ => true) with
        | false =>
          have hall : ∀ S : Finset U', S.Nonempty → S ∈ complexOf f0 := by
            intro S hSne
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, ?_⟩
            by_contra hne_f
            have htrue : f0 (fun u => decide (u ∈ S)) = true := by
              cases h : f0 (fun u => decide (u ∈ S)) <;> simp_all
            have h1 := hf0_mono (fun u => decide (u ∈ S)) (fun _ => true) (fun _ _ => rfl) htrue
            rw [htop0] at h1; exact Bool.noConfusion h1
          have huniv_ne : (Finset.univ : Finset U').Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            have hc : Fintype.card U' = 0 := by
              change (Finset.univ : Finset U').card = 0; rw [h]; rfl
            omega
          exact acyclic_of_has_top K Finset.univ (hall Finset.univ huniv_ne)
            (fun S _ => Finset.subset_univ S)
        | true =>
          exact ih U' hcard' f0 hf0_mono hf0_bot htop0 (restrictTree e false t0) ht0_eval
            (lt_of_le_of_lt (restrictTree_depth e false t0) ht0_lt)
      have hind0 : ∀ S : Finset U',
          (fun u : U => decide (u ∈ emb S)) = extF false (fun u' : U' => decide (u' ∈ S)) := by
        intro S; funext u
        simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, extF]
        by_cases h : u = e
        · subst h
          simp only [dite_true, decide_eq_false_iff_not, not_exists, not_and]
          intro v _ hve; exact v.2 hve
        · simp only [h, dite_false]
          congr 1; exact propext ⟨fun ⟨v, hv, hvu⟩ => by
            have : v = ⟨u, h⟩ := Subtype.ext hvu; exact this ▸ hv,
            fun hu => ⟨⟨u, h⟩, hu, rfl⟩⟩
      have hind1 : ∀ S : Finset U',
          (fun u : U => decide (u ∈ insert e (emb S))) =
            extF true (fun u' : U' => decide (u' ∈ S)) := by
        intro S; funext u
        simp only [emb, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, extF]
        by_cases h : u = e
        · subst h; simp
        · simp only [h, false_or, dite_false]
          congr 1; exact propext ⟨fun ⟨v, hv, hvu⟩ => by
            have : v = ⟨u, h⟩ := Subtype.ext hvu; exact this ▸ hv,
            fun hu => ⟨⟨u, h⟩, hu, rfl⟩⟩
      cases hbot1 : f1 (fun _ => false) with
      | true =>
        have hno_e : ∀ S ∈ complexOf f, e ∉ S := by
          intro S hS heS
          have hSf := (Finset.mem_filter.mp hS).2.2
          have h1 : f (extF true (fun _ => false)) = true := hbot1
          have h2 : f (fun u => decide (u ∈ S)) = true := by
            refine hmono _ _ (fun u hu => ?_) h1
            dsimp only [extF] at hu
            split_ifs at hu with hue
            · subst hue; simpa using heS
          rw [hSf] at h2; exact Bool.noConfusion h2
        refine acyclic_of_orderIso K emb proj ?_ ?_ ?_ ?_ ?_ ?_ hdel_acyc
        · intro S hS
          rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSf⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne.map, ?_⟩
          rw [hind0 S]; exact hSf
        · intro S hS
          rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSf⟩
          have heS := hno_e S hS
          have hpne : (proj S).Nonempty := by
            obtain ⟨u, hu⟩ := hSne
            exact ⟨⟨u, fun heq => heS (heq ▸ hu)⟩, by simp [proj, hu]⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne, ?_⟩
          dsimp only [f0]
          rw [← hind0 (proj S), hemb_proj S heS]
          exact hSf
        · intro S hS; exact hemb_proj S (hno_e S hS)
        · intro S _; exact hproj_emb S
        · intro S _ T _ h; exact hemb_lt S T h
        · intro S hS T hT h; exact hproj_lt S T (hno_e S hS) (hno_e T hT) h
      | false =>
        have he_mem : ({e} : Finset U) ∈ complexOf f := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty e, ?_⟩
          have h : (fun u : U => decide (u ∈ ({e} : Finset U))) = extF true (fun _ => false) := by
            funext u; simp only [Finset.mem_singleton, extF]; split_ifs <;> simp_all
          rw [h]; exact hbot1
        let Qdel : Finset (Finset U) := (complexOf f).filter (fun S => e ∉ S)
        let Qstar : Finset (Finset U) := (complexOf f).filter (fun S => insert e S ∈ complexOf f)
        have hdel_ac : Acyclic K Qdel := by
          refine acyclic_of_orderIso K emb proj ?_ ?_ ?_ ?_ ?_ ?_ hdel_acyc
          · intro S hS
            rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSf⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hSne.map, by rw [hind0 S]; exact hSf⟩, ?_⟩
            simp [emb]
          · intro S hS
            have hS1 := (Finset.mem_filter.mp hS).1
            have heS := (Finset.mem_filter.mp hS).2
            rcases (Finset.mem_filter.mp hS1).2 with ⟨hSne, hSf⟩
            have hpne : (proj S).Nonempty := by
              obtain ⟨u, hu⟩ := hSne
              exact ⟨⟨u, fun heq => heS (heq ▸ hu)⟩, by simp [proj, hu]⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne, ?_⟩
            dsimp only [f0]
            rw [← hind0 (proj S), hemb_proj S heS]
            exact hSf
          · intro S hS; exact hemb_proj S (Finset.mem_filter.mp hS).2
          · intro S _; exact hproj_emb S
          · intro S _ T _ h; exact hemb_lt S T h
          · intro S hS T hT h
            exact hproj_lt S T (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hT).2 h
        have hlk_acyc0 : Acyclic K (complexOf f1) :=
          ih U' hcard' f1 hf1_mono hbot1 hf1_top (restrictTree e true t1) ht1_eval
            (lt_of_le_of_lt (restrictTree_depth e true t1) ht1_lt)
        have hlk_ac : Acyclic K (Qdel ∩ Qstar) := by
          refine acyclic_of_orderIso K emb proj ?_ ?_ ?_ ?_ ?_ ?_ hlk_acyc0
          · intro S hS
            rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSf⟩
            have hins : insert e (emb S) ∈ complexOf f :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty e _,
                by rw [hind1 S]; exact hSf⟩
            have hSmem : emb S ∈ complexOf f := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne.map, ?_⟩
              by_contra hne_f
              have htrue : f (fun u => decide (u ∈ emb S)) = true := by
                cases h : f (fun u => decide (u ∈ emb S)) <;> simp_all
              have h2 := hmono _ (fun u => decide (u ∈ insert e (emb S)))
                (fun u hu => by simp_all) htrue
              rw [hind1 S] at h2
              change f1 (fun u => decide (u ∈ S)) = true at h2
              rw [hSf] at h2; exact Bool.noConfusion h2
            refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hSmem, by simp [emb]⟩,
              Finset.mem_filter.mpr ⟨hSmem, hins⟩⟩
          · intro S hS
            rw [Finset.mem_inter] at hS
            have hS1 := (Finset.mem_filter.mp hS.1).1
            have heS := (Finset.mem_filter.mp hS.1).2
            have hins := (Finset.mem_filter.mp hS.2).2
            have hSne := (Finset.mem_filter.mp hS1).2.1
            have hpne : (proj S).Nonempty := by
              obtain ⟨u, hu⟩ := hSne
              exact ⟨⟨u, fun heq => heS (heq ▸ hu)⟩, by simp [proj, hu]⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne, ?_⟩
            dsimp only [f1]
            rw [← hind1 (proj S), hemb_proj S heS]
            exact (Finset.mem_filter.mp hins).2.2
          · intro S hS
            exact hemb_proj S (Finset.mem_filter.mp (Finset.mem_inter.mp hS).1).2
          · intro S _; exact hproj_emb S
          · intro S _ T _ h; exact hemb_lt S T h
          · intro S hS T hT h
            exact hproj_lt S T
              (Finset.mem_filter.mp (Finset.mem_inter.mp hS).1).2
              (Finset.mem_filter.mp (Finset.mem_inter.mp hT).1).2 h
        have hstar_ac : Acyclic K Qstar := by
          refine acyclic_of_cone K {e} ?_ (fun S => insert e S) ?_ ?_ ?_ ?_
          · exact Finset.mem_filter.mpr ⟨he_mem, by simpa using he_mem⟩
          · intro S hS
            have hins := (Finset.mem_filter.mp hS).2
            exact Finset.mem_filter.mpr ⟨hins, by simpa using hins⟩
          · intro S _ T _ hST; exact Finset.insert_subset_insert e hST
          · intro S _; exact Finset.subset_insert e S
          · intro S _; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e S)
        refine mayer_vietoris K (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          ?_ hdel_ac hstar_ac hlk_ac
        intro k c
        by_cases hall : ∀ i, e ∉ c.1 i
        · exact Or.inl (fun i => Finset.mem_filter.mpr ⟨c.2.1 i, hall i⟩)
        · push Not at hall
          obtain ⟨i0, hi0⟩ := hall
          refine Or.inr (fun i => Finset.mem_filter.mpr ⟨c.2.1 i, ?_⟩)
          by_cases hle_i : i ≤ i0
          · have hsub : insert e (c.1 i) ⊆ c.1 i0 :=
              Finset.insert_subset_iff.mpr ⟨hi0, c.2.2.monotone hle_i⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty e _, ?_⟩
            by_contra hne_f
            have htrue : f (fun u => decide (u ∈ insert e (c.1 i))) = true := by
              cases h : f (fun u => decide (u ∈ insert e (c.1 i))) <;> simp_all
            have h2 := hmono _ (fun u => decide (u ∈ c.1 i0))
              (fun u hu => by
                simp only [decide_eq_true_eq] at hu ⊢
                exact hsub hu) htrue
            have h0f := (Finset.mem_filter.mp (c.2.1 i0)).2.2
            rw [h0f] at h2; exact Bool.noConfusion h2
          · have hsub : c.1 i0 ⊆ c.1 i := c.2.2.monotone (le_of_not_ge hle_i)
            have hei : e ∈ c.1 i := hsub hi0
            rw [Finset.insert_eq_of_mem hei]
            exact c.2.1 i

end NonEvasive

section SmithAndHopf

variable {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]
  [DecidableRel (· < · : α → α → Prop)]

def chainAction {Q : Finset α} (g : α ≃o α) (hgQ : ∀ x, g x ∈ Q ↔ x ∈ Q) (k : ℕ) :
    Chain Q k ≃ Chain Q k where
  toFun c := ⟨g ∘ c.1, fun i => (hgQ _).mpr (c.2.1 i), g.strictMono.comp c.2.2⟩
  invFun c := ⟨g.symm ∘ c.1, fun i => (hgQ (g.symm (c.1 i))).mp (by simpa using c.2.1 i),
    g.symm.strictMono.comp c.2.2⟩
  left_inv c := by ext i; exact g.symm_apply_apply (c.1 i)
  right_inv c := by ext i; exact g.apply_symm_apply (c.1 i)

def chainOp (K : Type*) [CommRing K] {Q : Finset α} (g : α ≃o α)
    (hgQ : ∀ x, g x ∈ Q ↔ x ∈ Q) (k : ℕ) :
    (Chain Q k → K) →ₗ[K] (Chain Q k → K) where
  toFun v c := v ((chainAction g hgQ k).symm c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma chainOp_comm_bdry (K : Type*) [CommRing K] {Q : Finset α} (g : α ≃o α)
    (hgQ : ∀ x, g x ∈ Q ↔ x ∈ Q) (k : ℕ) (v : Chain Q (k + 1) → K) :
    bdry K Q k (chainOp K g hgQ (k + 1) v) = chainOp K g hgQ k (bdry K Q k v) := by
  ext d
  simp only [bdry, chainOp, LinearMap.coe_mk, AddHom.coe_mk]
  refine (Equiv.sum_comp (chainAction g hgQ (k + 1)) (fun c => ∑ j : Fin (k + 1),
    if face c j = d then ((-1 : K) ^ (j : ℕ)) *
      v ((chainAction g hgQ (k + 1)).symm c) else 0)).symm.trans ?_
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [(chainAction g hgQ (k + 1)).symm_apply_apply]
  have hfc : face (chainAction g hgQ (k + 1) c) j = chainAction g hgQ k (face c j) := rfl
  rw [hfc]
  have hiff : chainAction g hgQ k (face c j) = d ↔
      face c j = (chainAction g hgQ k).symm d := ((chainAction g hgQ k).eq_symm_apply).symm
  simp only [hiff]

omit [Fintype α] [DecidableEq α] [DecidableRel (· < · : α → α → Prop)] in
lemma chainOp_pow_apply (K : Type*) [CommRing K] {Q : Finset α} (g : α ≃o α)
    (hgQ : ∀ x, g x ∈ Q ↔ x ∈ Q) (k : ℕ) (n : ℕ) (v : Chain Q k → K) (c : Chain Q k) :
    ((chainOp K g hgQ k ^ n) v) c = v (((chainAction g hgQ k).symm)^[n] c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((chainOp K g hgQ k ^ n) v) ((chainAction g hgQ k).symm c) = _
    rw [ih, Function.iterate_succ_apply]

lemma orbit_inj_of_prime {β : Type*} {p : ℕ} (hp : p.Prime) (e : β ≃ β)
    (hord : ∀ x, e^[p] x = x) {x : β} (hfix : e x ≠ x) :
    ∀ a b : ℕ, a < p → b < p → e^[a] x = e^[b] x → a = b := by
  have hpow : ∀ n, e^[n] x = x → p ∣ n := by
    intro n hn
    by_contra hndvd
    have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hmod : ∀ q r, e^[q * p + r] x = e^[r] x := by
      intro q r
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [Nat.succ_mul, add_assoc, add_comm p r, ← add_assoc, Function.iterate_add_apply,
          hord, ihq]
    have hmul : ∀ m, e^[m * n] x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hn, ihm]
    have hbez : ∃ a b : ℕ, a * n = b * p + 1 := by
      have hg := Nat.gcd_eq_gcd_ab n p
      rw [hcop.gcd_eq_one] at hg
      let u := Nat.gcdA n p
      let v := Nat.gcdB n p
      have h1 : (1 : ℤ) = (n : ℤ) * u + (p : ℤ) * v := hg
      have hex_k : ∃ k : ℤ, 0 ≤ u + k * (p : ℤ) ∧ 0 ≤ -(v - k * (n : ℤ)) := by
        let M : ℤ := max (|u| + 1) (|v| + 1)
        have hM1 : |u| + 1 ≤ M := le_max_left _ _
        have hM2 : |v| + 1 ≤ M := le_max_right _ _
        have hM_nn : 0 ≤ M := le_trans (by linarith [abs_nonneg u]) hM1
        refine ⟨M, ?_, ?_⟩
        · have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.one_lt.le
          have hu1 : -|u| ≤ u := neg_abs_le u
          have hMp : M ≤ M * (p : ℤ) := le_mul_of_one_le_right hM_nn hp1
          linarith
        · have hn1 : (1 : ℤ) ≤ (n : ℤ) := by
            have : 0 < n := Nat.pos_of_ne_zero (fun h0 => hndvd (h0 ▸ dvd_zero p))
            exact_mod_cast this
          have hv1 : v ≤ |v| := le_abs_self v
          have hMn : M ≤ M * (n : ℤ) := le_mul_of_one_le_right hM_nn hn1
          linarith
      obtain ⟨k, hk1, hk2⟩ := hex_k
      refine ⟨(u + k * (p : ℤ)).toNat, (-(v - k * (n : ℤ))).toNat, ?_⟩
      zify
      rw [Int.toNat_of_nonneg hk1, Int.toNat_of_nonneg hk2]
      linarith
    obtain ⟨a, b, hab⟩ := hbez
    have h1 := hmul a
    rw [hab, hmod b 1] at h1
    exact hfix h1
  intro a b ha hb heq
  wlog hle : a ≤ b generalizing a b
  · exact (this b a hb ha heq.symm (le_of_not_ge hle)).symm
  have hdiff : e^[b - a] x = x := by
    have h1 : e^[a] (e^[b - a] x) = e^[a] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle, heq]
    exact e.injective.iterate a h1
  have hdvd := hpow (b - a) hdiff
  have hba_lt : b - a < p := by omega
  have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hba_lt
  omega

lemma smith_theory_prime {p : ℕ} [Fact p.Prime] {Q : Finset α}
    (g : α ≃o α) (hgQ : ∀ x, g x ∈ Q ↔ x ∈ Q) (hord : ∀ x, g^[p] x = x)
    (hQ : Acyclic (ZMod p) Q) :
    Acyclic (ZMod p) (Q.filter (fun x => g x = x)) := by
  have hp : p.Prime := Fact.out
  let K := ZMod p
  let Qfix := Q.filter (fun x => g x = x)
  let G : ∀ k, (Chain Q k → K) →ₗ[K] (Chain Q k → K) := chainOp K g hgQ
  let σ : ∀ k, (Chain Q k → K) →ₗ[K] (Chain Q k → K) := fun k => LinearMap.id - G k
  let τ : ∀ k, (Chain Q k → K) →ₗ[K] (Chain Q k → K) := fun k =>
    ∑ j ∈ Finset.range p, G k ^ j
  let F : ∀ k, Submodule K (Chain Q k → K) := fun k =>
    { carrier := {v | ∀ c : Chain Q k, chainAction g hgQ k c ≠ c → v c = 0}
      add_mem' := fun hu hv c hc => by simp [hu c hc, hv c hc]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r _ hv c hc => by simp [hv c hc] }
  have hact_ord : ∀ k (c : Chain Q k), ((chainAction g hgQ k).symm)^[p] c = c := by
    intro k c
    have hfwd : ∀ n (d : Chain Q k), ((chainAction g hgQ k)^[n] d).1 = fun i => g^[n] (d.1 i) := by
      intro n
      induction n with
      | zero => intro d; rfl
      | succ n ih =>
        intro d
        rw [Function.iterate_succ_apply']
        funext i
        change g (((chainAction g hgQ k)^[n] d).1 i) = g^[n + 1] (d.1 i)
        rw [ih d, Function.iterate_succ_apply']
    have hp_fwd : (chainAction g hgQ k)^[p] c = c := by
      ext i; rw [hfwd]; exact hord (c.1 i)
    have hinv : ∀ n (d : Chain Q k),
        (chainAction g hgQ k)^[n] (((chainAction g hgQ k).symm)^[n] d) = d := by
      intro n
      induction n with
      | zero => intro d; rfl
      | succ n ihn =>
        intro d
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihn,
          (chainAction g hgQ k).apply_symm_apply]
    exact (chainAction g hgQ k).injective.iterate p ((hinv p c).trans hp_fwd.symm)
  have hσ_bdry : ∀ k v, bdry K Q k (σ (k + 1) v) = σ k (bdry K Q k v) := fun k v => by
    simp only [σ, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    rw [chainOp_comm_bdry]
  have hτ_bdry : ∀ k v, bdry K Q k (τ (k + 1) v) = τ k (bdry K Q k v) := fun k v => by
    have hpow_comm : ∀ j v, bdry K Q k ((G (k + 1) ^ j) v) = (G k ^ j) (bdry K Q k v) := by
      intro j
      induction j with
      | zero => intro v; rfl
      | succ j ih =>
        intro v
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          chainOp_comm_bdry, ih]
    simp only [τ, LinearMap.coe_sum, Finset.sum_apply, map_sum, hpow_comm]
  have hF_bdry : ∀ k v, v ∈ F (k + 1) → bdry K Q k v ∈ F k := by
    intro k v hv d hd
    have h0 : bdry K Q k v d =
        ∑ c : Chain Q (k + 1), ∑ j : Fin (k + 1),
          if face c j = d then ((-1 : K) ^ (j : ℕ)) * v c else 0 := rfl
    rw [h0]
    refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun j _ => ?_))
    split_ifs with hfc
    · have hc_ne : chainAction g hgQ (k + 1) c ≠ c := by
        intro heq
        apply hd
        rw [← hfc]
        change face (chainAction g hgQ (k + 1) c) j = face c j
        rw [heq]
      rw [hv c hc_ne, mul_zero]
    · rfl
  have hσ_fix : ∀ k (v : Chain Q k → K) (c : Chain Q k),
      chainAction g hgQ k c = c → σ k v c = 0 := by
    intro k v c hc
    have hsym : (chainAction g hgQ k).symm c = c :=
      (chainAction g hgQ k).symm_apply_eq.mpr hc.symm
    simp only [σ, G, chainOp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.sub_apply, hsym, sub_self]
  have hτ_fix : ∀ k (v : Chain Q k → K) (c : Chain Q k),
      chainAction g hgQ k c = c → τ k v c = 0 := by
    intro k v c hc
    have hsym : (chainAction g hgQ k).symm c = c :=
      (chainAction g hgQ k).symm_apply_eq.mpr hc.symm
    have hit : ∀ j, ((chainAction g hgQ k).symm)^[j] c = c := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hsym]
    simp only [τ, LinearMap.coe_sum, Finset.sum_apply]
    have hterm : ∀ j ∈ Finset.range p, (G k ^ j) v c = v c := fun j _ => by
      rw [chainOp_pow_apply, hit j]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  have hdisj_S : ∀ k, F k ⊓ LinearMap.range (σ k) = ⊥ := by
    intro k
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvF, w, rfl⟩
    ext c
    by_cases hc : chainAction g hgQ k c = c
    · exact hσ_fix k w c hc
    · exact hvF c hc
  have hdisj_T : ∀ k, F k ⊓ LinearMap.range (τ k) = ⊥ := by
    intro k
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvF, w, rfl⟩
    ext c
    by_cases hc : chainAction g hgQ k c = c
    · exact hτ_fix k w c hc
    · exact hvF c hc
  have hker_σ : ∀ k, LinearMap.ker (σ k) = F k ⊔ LinearMap.range (τ k) := by
    intro k
    let e := (chainAction g hgQ k).symm
    refine le_antisymm ?_ ?_
    · intro v hv
      have hvinv : ∀ c, v (e c) = v c := by
        intro c
        have h0 := congrFun (LinearMap.mem_ker.mp hv) c
        simp only [σ, G, chainOp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.sub_apply, Pi.zero_apply] at h0
        exact (sub_eq_zero.mp h0).symm
      have hv_it : ∀ j c, v (e^[j] c) = v c := by
        intro j; induction j with
        | zero => intro c; rfl
        | succ j ih => intro c; rw [Function.iterate_succ_apply', hvinv, ih]
      let vf : Chain Q k → K := fun c => if chainAction g hgQ k c = c then v c else 0
      let vr : Chain Q k → K := fun c => if chainAction g hgQ k c = c then 0 else v c
      have hvf : vf ∈ F k := fun c hc => by simp [vf, hc]
      have hsum : v = vf + vr := by ext c; simp only [Pi.add_apply, vf, vr]; split_ifs <;> simp
      have hvr : vr ∈ LinearMap.range (τ k) := by
        let orb : Chain Q k → Finset (Chain Q k) := fun c =>
          (Finset.range p).image (fun j => e^[j] c)
        have hmem_orb : ∀ c, c ∈ orb c := fun c =>
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.pos, rfl⟩
        have horb_eq : ∀ c j, orb (e^[j] c) = orb c := by
          intro c j
          ext d
          simp only [orb, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨a, _, rfl⟩
            refine ⟨(a + j) % p, Nat.mod_lt _ hp.pos, ?_⟩
            rw [← Function.iterate_add_apply]
            have hmod : ∀ n, e^[n] c = e^[n % p] c := by
              intro n
              have hdiv := (Nat.div_add_mod n p).symm
              conv_lhs => rw [hdiv, Function.iterate_add_apply]
              have hmul : ∀ q x, e^[p * q] x = x := by
                intro q; induction q with
                | zero => intro x; rfl
                | succ q ihq =>
                  intro x; rw [Nat.mul_succ, Function.iterate_add_apply, hact_ord, ihq]
              rw [hmul]
            exact (hmod (a + j)).symm
          · rintro ⟨b, hb, rfl⟩
            let r := (p - j % p + b) % p
            refine ⟨r, Nat.mod_lt _ hp.pos, ?_⟩
            rw [← Function.iterate_add_apply]
            have hcong : (r + j) % p = b := by
              have h1 : (r + j) % p = (p - j % p + b + j) % p := by
                simp only [r, Nat.add_mod, Nat.mod_mod]
              have h2 : p - j % p + b + j = (j / p + 1) * p + b := by
                have hd := Nat.div_add_mod j p
                have hm := Nat.mod_lt j hp.pos
                calc p - j % p + b + j
                    = p - j % p + (p * (j / p) + j % p) + b := by rw [hd]; ring
                  _ = (p - j % p + j % p) + p * (j / p) + b := by ring
                  _ = p + p * (j / p) + b := by rw [Nat.sub_add_cancel (le_of_lt hm)]
                  _ = (j / p + 1) * p + b := by ring
              rw [h1, h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
            have hmod : ∀ n, e^[n] c = e^[n % p] c := by
              intro n
              have hdiv := (Nat.div_add_mod n p).symm
              conv_lhs => rw [hdiv, Function.iterate_add_apply]
              have hmul : ∀ q x, e^[p * q] x = x := by
                intro q; induction q with
                | zero => intro x; rfl
                | succ q ihq =>
                  intro x; rw [Nat.mul_succ, Function.iterate_add_apply, hact_ord, ihq]
              rw [hmul]
            rw [hmod, hcong]
        let rep : Chain Q k → Chain Q k := fun c =>
          (Finset.Nonempty.exists_mem ⟨c, hmem_orb c⟩).choose
        have hrep_mem : ∀ c, rep c ∈ orb c := fun c =>
          (Finset.Nonempty.exists_mem ⟨c, hmem_orb c⟩).choose_spec
        have hrep_inv : ∀ c j, rep (e^[j] c) = rep c := by
          intro c j
          dsimp only [rep]
          have hfun : ∀ (s1 s2 : Finset (Chain Q k)) (h1 : s1.Nonempty) (h2 : s2.Nonempty),
              s1 = s2 → h1.exists_mem.choose = h2.exists_mem.choose := by
            rintro s _ h1 h2 rfl; rfl
          exact hfun _ _ ⟨e^[j] c, hmem_orb _⟩ ⟨c, hmem_orb _⟩ (horb_eq c j)
        let w : Chain Q k → K := fun c =>
          if chainAction g hgQ k c ≠ c ∧ c = rep c then v c else 0
        refine ⟨w, ?_⟩
        ext c
        simp only [τ, LinearMap.coe_sum, Finset.sum_apply]
        have hsum_eq : ∑ j ∈ Finset.range p, (G k ^ j) w c =
            ∑ j ∈ Finset.range p, w (e^[j] c) :=
          Finset.sum_congr rfl (fun j _ => chainOp_pow_apply K g hgQ k j w c)
        rw [hsum_eq]
        by_cases hfix : chainAction g hgQ k c = c
        · simp only [vr, hfix, ite_true]
          have hsym : e c = c := (chainAction g hgQ k).symm_apply_eq.mpr hfix.symm
          have hit : ∀ j, e^[j] c = c := by
            intro j; induction j with
            | zero => rfl
            | succ j ih => rw [Function.iterate_succ_apply', ih, hsym]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          rw [hit j]; simp [w, hfix]
        · simp only [vr, hfix, ite_false]
          have he_fix : e c ≠ c := fun h => hfix ((chainAction g hgQ k).symm_apply_eq.mp h).symm
          obtain ⟨j0, hj0_mem, hj0_eq⟩ := Finset.mem_image.mp (hrep_mem c)
          have hj0_lt : j0 < p := Finset.mem_range.mp hj0_mem
          rw [Finset.sum_eq_single j0]
          · have hnf0 : chainAction g hgQ k (e^[j0] c) ≠ e^[j0] c := by
              intro h
              have hsym : e (e^[j0] c) = e^[j0] c := (chainAction g hgQ k).symm_apply_eq.mpr h.symm
              have h1 : e^[j0] (e c) = e^[j0] c := by
                rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
                exact hsym
              exact he_fix (e.injective.iterate j0 h1)
            simp only [w, hrep_inv c j0, ← hj0_eq, hnf0, ne_eq, not_false_eq_true, and_self,
              ite_true]
            exact hv_it j0 c
          · intro j hj hne
            have hj_lt := Finset.mem_range.mp hj
            simp only [w, hrep_inv c j]
            split_ifs with hcond
            · exfalso
              have heq : e^[j] c = e^[j0] c := hcond.2.trans hj0_eq.symm
              exact hne (orbit_inj_of_prime hp e (hact_ord k) he_fix j j0 hj_lt hj0_lt heq)
            · rfl
          · intro h; exact False.elim (h hj0_mem)
      rw [hsum]
      exact Submodule.add_mem_sup hvf hvr
    · rw [sup_le_iff]
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        ext c
        by_cases hc : chainAction g hgQ k c = c
        · exact hσ_fix k v c hc
        · have he_ne : chainAction g hgQ k (e c) ≠ e c := by
            intro h
            have h1 := congrArg (chainAction g hgQ k) h
            simp only [e, Equiv.apply_symm_apply] at h1
            exact hc h1
          simp only [σ, G, chainOp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.sub_apply, Pi.zero_apply]
          rw [hv c hc, hv (e c) he_ne, sub_self]
      · rintro _ ⟨w, rfl⟩
        rw [LinearMap.mem_ker]
        ext c
        simp only [σ, τ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_sum,
          Finset.sum_apply, Pi.sub_apply, Pi.zero_apply]
        have hshift : G k (∑ j ∈ Finset.range p, (G k ^ j) w) c =
            ∑ j ∈ Finset.range p, (G k ^ (j + 1)) w c := by
          rw [map_sum]
          simp only [Finset.sum_apply]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [pow_succ', mul_apply_eq_comp]
        rw [hshift]
        have hgp : (G k ^ p) w c = w c := by
          rw [chainOp_pow_apply, hact_ord k c]
        have htel : ∀ n, (∑ j ∈ Finset.range n, (G k ^ j) w c) -
            (∑ j ∈ Finset.range n, (G k ^ (j + 1)) w c) = (G k ^ 0) w c - (G k ^ n) w c := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            calc (∑ j ∈ Finset.range n, (G k ^ j) w c) + (G k ^ n) w c -
                  ((∑ j ∈ Finset.range n, (G k ^ (j + 1)) w c) + (G k ^ (n + 1)) w c)
                = ((∑ j ∈ Finset.range n, (G k ^ j) w c) -
                    (∑ j ∈ Finset.range n, (G k ^ (j + 1)) w c)) +
                    (G k ^ n) w c - (G k ^ (n + 1)) w c := by abel
              _ = ((G k ^ 0) w c - (G k ^ n) w c) + (G k ^ n) w c - (G k ^ (n + 1)) w c := by
                    rw [ihn]
              _ = (G k ^ 0) w c - (G k ^ (n + 1)) w c := by abel
        rw [htel p, hgp]
        simp
  have hker_τ : ∀ k, LinearMap.ker (τ k) = F k ⊔ LinearMap.range (σ k) := by
    intro k
    let e := (chainAction g hgQ k).symm
    refine le_antisymm ?_ ?_
    · intro v hv
      have hsum0 : ∀ c, ∑ j ∈ Finset.range p, v (e^[j] c) = 0 := by
        intro c
        have h0 := congrFun (LinearMap.mem_ker.mp hv) c
        simp only [τ, LinearMap.coe_sum, Finset.sum_apply, Pi.zero_apply] at h0
        have heq : ∑ j ∈ Finset.range p, (G k ^ j) v c =
            ∑ j ∈ Finset.range p, v (e^[j] c) :=
          Finset.sum_congr rfl (fun j _ => chainOp_pow_apply K g hgQ k j v c)
        rw [← heq]
        exact h0
      let vf : Chain Q k → K := fun c => if chainAction g hgQ k c = c then v c else 0
      let vr : Chain Q k → K := fun c => if chainAction g hgQ k c = c then 0 else v c
      have hvf : vf ∈ F k := fun c hc => by simp [vf, hc]
      have hsum : v = vf + vr := by ext c; simp only [Pi.add_apply, vf, vr]; split_ifs <;> simp
      have hvr : vr ∈ LinearMap.range (σ k) := by
        let orb : Chain Q k → Finset (Chain Q k) := fun c =>
          (Finset.range p).image (fun j => e^[j] c)
        have hmem_orb : ∀ c, c ∈ orb c := fun c =>
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.pos, rfl⟩
        have horb_eq : ∀ c j, orb (e^[j] c) = orb c := by
          intro c j
          ext d
          simp only [orb, Finset.mem_image, Finset.mem_range]
          have hmod : ∀ n, e^[n] c = e^[n % p] c := by
            intro n
            have hdiv := (Nat.div_add_mod n p).symm
            conv_lhs => rw [hdiv, Function.iterate_add_apply]
            have hmul : ∀ q x, e^[p * q] x = x := by
              intro q; induction q with
              | zero => intro x; rfl
              | succ q ihq =>
                intro x; rw [Nat.mul_succ, Function.iterate_add_apply, hact_ord, ihq]
            rw [hmul]
          constructor
          · rintro ⟨a, _, rfl⟩
            refine ⟨(a + j) % p, Nat.mod_lt _ hp.pos, ?_⟩
            rw [← Function.iterate_add_apply]
            exact (hmod (a + j)).symm
          · rintro ⟨b, hb, rfl⟩
            let r := (p - j % p + b) % p
            refine ⟨r, Nat.mod_lt _ hp.pos, ?_⟩
            rw [← Function.iterate_add_apply]
            have hcong : (r + j) % p = b := by
              have h1 : (r + j) % p = (p - j % p + b + j) % p := by
                simp only [r, Nat.add_mod, Nat.mod_mod]
              have h2 : p - j % p + b + j = (j / p + 1) * p + b := by
                have hd := Nat.div_add_mod j p
                have hm := Nat.mod_lt j hp.pos
                calc p - j % p + b + j
                    = p - j % p + (p * (j / p) + j % p) + b := by rw [hd]; ring
                  _ = (p - j % p + j % p) + p * (j / p) + b := by ring
                  _ = p + p * (j / p) + b := by rw [Nat.sub_add_cancel (le_of_lt hm)]
                  _ = (j / p + 1) * p + b := by ring
              rw [h1, h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
            rw [hmod, hcong]
        let rep : Chain Q k → Chain Q k := fun c =>
          (Finset.Nonempty.exists_mem ⟨c, hmem_orb c⟩).choose
        have hrep_mem : ∀ c, rep c ∈ orb c := fun c =>
          (Finset.Nonempty.exists_mem ⟨c, hmem_orb c⟩).choose_spec
        have hrep_inv : ∀ c j, rep (e^[j] c) = rep c := by
          intro c j
          dsimp only [rep]
          have hfun : ∀ (s1 s2 : Finset (Chain Q k)) (h1 : s1.Nonempty) (h2 : s2.Nonempty),
              s1 = s2 → h1.exists_mem.choose = h2.exists_mem.choose := by
            rintro s _ h1 h2 rfl; rfl
          exact hfun _ _ ⟨e^[j] c, hmem_orb _⟩ ⟨c, hmem_orb _⟩ (horb_eq c j)
        have hrep_ex : ∀ c, ∃ j < p, e^[j] (rep c) = c := by
          intro c
          obtain ⟨j0, hj0, hjeq⟩ := Finset.mem_image.mp (hrep_mem c)
          refine ⟨(p - j0) % p, Nat.mod_lt _ hp.pos, ?_⟩
          rw [← hjeq, ← Function.iterate_add_apply]
          by_cases hj0z : j0 = 0
          · subst hj0z; simp
          · have hlt := Finset.mem_range.mp hj0
            have h1 : (p - j0) % p + j0 = p := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [h1, hact_ord]
        let w : Chain Q k → K := fun c =>
          if chainAction g hgQ k c = c then 0
          else - ∑ i ∈ Finset.range (hrep_ex c).choose, v (e^[i] (rep c))
        refine ⟨w, ?_⟩
        ext c
        simp only [σ, G, chainOp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.sub_apply]
        by_cases hfix : chainAction g hgQ k c = c
        · have hsym : e c = c := (chainAction g hgQ k).symm_apply_eq.mpr hfix.symm
          change w c - w (e c) = vr c
          rw [hsym, sub_self]; simp [vr, hfix]
        · have hfix_e : chainAction g hgQ k (e c) ≠ e c := by
            intro h
            have h1 := congrArg (chainAction g hgQ k) h
            simp only [e, Equiv.apply_symm_apply] at h1
            exact hfix h1
          have hrep_e : rep (e c) = rep c := by
            have := hrep_inv c 1; simpa using this
          have hfix_r : e (rep c) ≠ rep c := by
            intro h
            have h1 : ∀ j, e^[j] (rep c) = rep c := by
              intro j; induction j with
              | zero => rfl
              | succ j ih => rw [Function.iterate_succ_apply', ih, h]
            obtain ⟨j, _, hj⟩ := hrep_ex c
            rw [h1 j] at hj
            have : e c = c := by rw [← hj, h]
            exact hfix ((chainAction g hgQ k).symm_apply_eq.mp this).symm
          set j1 := (hrep_ex c).choose
          set j2 := (hrep_ex (e c)).choose
          have hj1_lt : j1 < p := (hrep_ex c).choose_spec.1
          have hj1_eq : e^[j1] (rep c) = c := (hrep_ex c).choose_spec.2
          have hj2_lt : j2 < p := (hrep_ex (e c)).choose_spec.1
          have hj2_eq : e^[j2] (rep c) = e c := by
            rw [← hrep_e]; exact (hrep_ex (e c)).choose_spec.2
          change w c - w (e c) = vr c
          have hwc : w c = - ∑ i ∈ Finset.range j1, v (e^[i] (rep c)) := by
            simp only [w, hfix, ite_false, j1]
          have hwe : w (e c) = - ∑ i ∈ Finset.range j2, v (e^[i] (rep c)) := by
            simp only [w, hfix_e, ite_false, hrep_e, j2]
          rw [hwc, hwe]
          simp only [vr, hfix, ite_false]
          by_cases hj1_last : j1 + 1 = p
          · have hj2_z : j2 = 0 := by
              have hstep : e (e^[j1] (rep c)) = e^[j1 + 1] (rep c) :=
                (Function.iterate_succ_apply' e j1 (rep c)).symm
              have heq0 : e^[j2] (rep c) = e^[0] (rep c) :=
                hj2_eq.trans ((congrArg e hj1_eq.symm).trans
                  (hstep.trans ((congrArg (fun n => e^[n] (rep c)) hj1_last).trans
                    (hact_ord k (rep c)))))
              exact orbit_inj_of_prime hp e (hact_ord k) hfix_r j2 0 hj2_lt hp.pos heq0
            rw [hj2_z, Finset.range_zero, Finset.sum_empty, neg_zero, sub_zero]
            have htot := hsum0 (rep c)
            have hrange : Finset.range p = Finset.range (j1 + 1) :=
              congrArg Finset.range hj1_last.symm
            rw [hrange, Finset.sum_range_succ, hj1_eq] at htot
            calc - ∑ i ∈ Finset.range j1, v (e^[i] (rep c))
                = v c - (∑ i ∈ Finset.range j1, v (e^[i] (rep c)) + v c) := by abel
              _ = v c - 0 := by rw [htot]
              _ = v c := sub_zero _
          · have hj2_eq_s : j2 = j1 + 1 := by
              have hstep : e (e^[j1] (rep c)) = e^[j1 + 1] (rep c) :=
                (Function.iterate_succ_apply' e j1 (rep c)).symm
              have heqs : e^[j2] (rep c) = e^[j1 + 1] (rep c) :=
                hj2_eq.trans ((congrArg e hj1_eq.symm).trans hstep)
              exact orbit_inj_of_prime hp e (hact_ord k) hfix_r j2 (j1 + 1) hj2_lt
                (by omega) heqs
            rw [hj2_eq_s, Finset.sum_range_succ, hj1_eq]
            abel
      rw [hsum]
      exact Submodule.add_mem_sup hvf hvr
    · rw [sup_le_iff]
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        ext c
        by_cases hc : chainAction g hgQ k c = c
        · exact hτ_fix k v c hc
        · simp only [τ, LinearMap.coe_sum, Finset.sum_apply, Pi.zero_apply]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          rw [chainOp_pow_apply]
          refine hv (e^[j] c) (fun h => hc ?_)
          have hsym : e (e^[j] c) = e^[j] c := (chainAction g hgQ k).symm_apply_eq.mpr h.symm
          have h1 : e^[j] (e c) = e^[j] c := by
            rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
            exact hsym
          exact ((chainAction g hgQ k).symm_apply_eq.mp (e.injective.iterate j h1)).symm
      · rintro _ ⟨w, rfl⟩
        rw [LinearMap.mem_ker]
        ext c
        simp only [τ, σ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply,
          LinearMap.id_apply, Pi.zero_apply]
        have hterm : ∀ j ∈ Finset.range p,
            (G k ^ j) (w - G k w) c = (G k ^ j) w c - (G k ^ (j + 1)) w c := fun j _ => by
          rw [map_sub, Pi.sub_apply, pow_succ, mul_apply_eq_comp]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        have hgp : (G k ^ p) w c = w c := by rw [chainOp_pow_apply, hact_ord k c]
        have htel : ∀ n, (∑ j ∈ Finset.range n, (G k ^ j) w c) -
            (∑ j ∈ Finset.range n, (G k ^ (j + 1)) w c) = (G k ^ 0) w c - (G k ^ n) w c := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            calc (∑ j ∈ Finset.range n, (G k ^ j) w c) + (G k ^ n) w c -
                  ((∑ j ∈ Finset.range n, (G k ^ (j + 1)) w c) + (G k ^ (n + 1)) w c)
                = ((∑ j ∈ Finset.range n, (G k ^ j) w c) -
                    (∑ j ∈ Finset.range n, (G k ^ (j + 1)) w c)) +
                    (G k ^ n) w c - (G k ^ (n + 1)) w c := by abel
              _ = ((G k ^ 0) w c - (G k ^ n) w c) + (G k ^ n) w c - (G k ^ (n + 1)) w c := by
                    rw [ihn]
              _ = (G k ^ 0) w c - (G k ^ (n + 1)) w c := by abel
        rw [htel p, hgp]
        simp
  let ExactAt : (∀ k, Submodule K (Chain Q k → K)) → ℕ → Prop := fun M k =>
    match k with
    | 0 => ∀ z ∈ M 0, ∃ w ∈ M 1, bdry K Q 0 w = z
    | k + 1 => ∀ z ∈ M (k + 1), bdry K Q k z = 0 → ∃ w ∈ M (k + 2), bdry K Q (k + 1) w = z
  have hQ_ex := (acyclic_iff K Q).mp hQ
  have hstep_map : ∀ (φ : ∀ k, (Chain Q k → K) →ₗ[K] (Chain Q k → K)),
      (∀ k v, bdry K Q k (φ (k + 1) v) = φ k (bdry K Q k v)) →
      ∀ k, ExactAt (fun j => LinearMap.range (φ j)) (k + 1) →
        ExactAt (fun j => LinearMap.ker (φ j)) k := by
    intro φ hcomm k hnext
    cases k with
    | zero =>
      intro z hz
      obtain ⟨w, hw⟩ := hQ_ex.1 z
      have hφw : bdry K Q 0 (φ 1 w) = 0 := by rw [hcomm, hw, LinearMap.mem_ker.mp hz]
      obtain ⟨u, ⟨u', rfl⟩, hu⟩ := hnext (φ 1 w) ⟨w, rfl⟩ hφw
      refine ⟨w - bdry K Q 1 u', ?_, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, ← hcomm, hu, sub_self]
      · rw [map_sub, hw, bdry_comp_bdry, sub_zero]
    | succ k' =>
      intro z hz hdz
      obtain ⟨w, hw⟩ := hQ_ex.2 k' z hdz
      have hφw : bdry K Q (k' + 1) (φ (k' + 2) w) = 0 := by
        rw [hcomm, hw, LinearMap.mem_ker.mp hz]
      obtain ⟨u, ⟨u', rfl⟩, hu⟩ := hnext (φ (k' + 2) w) ⟨w, rfl⟩ hφw
      refine ⟨w - bdry K Q (k' + 2) u', ?_, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, ← hcomm, hu, sub_self]
      · rw [map_sub, hw, bdry_comp_bdry, sub_zero]
  have hsplit_ex : ∀ (M1 M2 : ∀ k, Submodule K (Chain Q k → K)),
      (∀ k v, v ∈ M1 (k + 1) → bdry K Q k v ∈ M1 k) →
      (∀ k v, v ∈ M2 (k + 1) → bdry K Q k v ∈ M2 k) →
      (∀ k, M1 k ⊓ M2 k = ⊥) →
      ∀ k, ExactAt (fun j => M1 j ⊔ M2 j) k → ExactAt M1 k ∧ ExactAt M2 k := by
    intro M1 M2 hM1 hM2 hdisj k hsup
    cases k with
    | zero =>
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨w, hw, hdw⟩ := hsup z (Submodule.mem_sup_left hz)
        obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
        have hdiff : z - bdry K Q 0 w1 ∈ M1 0 ⊓ M2 0 := by
          refine ⟨Submodule.sub_mem _ hz (hM1 0 w1 hw1), ?_⟩
          have : z - bdry K Q 0 w1 = bdry K Q 0 w2 := by
            rw [← hdw, map_add]; abel
          rw [this]; exact hM2 0 w2 hw2
        rw [hdisj 0, Submodule.mem_bot] at hdiff
        exact ⟨w1, hw1, (sub_eq_zero.mp hdiff).symm⟩
      · obtain ⟨w, hw, hdw⟩ := hsup z (Submodule.mem_sup_right hz)
        obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
        have hdiff : z - bdry K Q 0 w2 ∈ M1 0 ⊓ M2 0 := by
          refine ⟨?_, Submodule.sub_mem _ hz (hM2 0 w2 hw2)⟩
          have : z - bdry K Q 0 w2 = bdry K Q 0 w1 := by
            rw [← hdw, map_add]; abel
          rw [this]; exact hM1 0 w1 hw1
        rw [hdisj 0, Submodule.mem_bot] at hdiff
        exact ⟨w2, hw2, (sub_eq_zero.mp hdiff).symm⟩
    | succ k' =>
      refine ⟨fun z hz hdz => ?_, fun z hz hdz => ?_⟩
      · obtain ⟨w, hw, hdw⟩ := hsup z (Submodule.mem_sup_left hz) hdz
        obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
        have hdiff : z - bdry K Q (k' + 1) w1 ∈ M1 (k' + 1) ⊓ M2 (k' + 1) := by
          refine ⟨Submodule.sub_mem _ hz (hM1 (k' + 1) w1 hw1), ?_⟩
          have : z - bdry K Q (k' + 1) w1 = bdry K Q (k' + 1) w2 := by
            rw [← hdw, map_add]; abel
          rw [this]; exact hM2 (k' + 1) w2 hw2
        rw [hdisj (k' + 1), Submodule.mem_bot] at hdiff
        exact ⟨w1, hw1, (sub_eq_zero.mp hdiff).symm⟩
      · obtain ⟨w, hw, hdw⟩ := hsup z (Submodule.mem_sup_right hz) hdz
        obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
        have hdiff : z - bdry K Q (k' + 1) w2 ∈ M1 (k' + 1) ⊓ M2 (k' + 1) := by
          refine ⟨?_, Submodule.sub_mem _ hz (hM2 (k' + 1) w2 hw2)⟩
          have : z - bdry K Q (k' + 1) w2 = bdry K Q (k' + 1) w1 := by
            rw [← hdw, map_add]; abel
          rw [this]; exact hM1 (k' + 1) w1 hw1
        rw [hdisj (k' + 1), Submodule.mem_bot] at hdiff
        exact ⟨w2, hw2, (sub_eq_zero.mp hdiff).symm⟩
  have hS_bdry : ∀ k v, v ∈ LinearMap.range (σ (k + 1)) → bdry K Q k v ∈ LinearMap.range (σ k) := by
    rintro k _ ⟨w, rfl⟩
    exact ⟨bdry K Q k w, (hσ_bdry k w).symm⟩
  have hT_bdry : ∀ k v, v ∈ LinearMap.range (τ (k + 1)) → bdry K Q k v ∈ LinearMap.range (τ k) := by
    rintro k _ ⟨w, rfl⟩
    exact ⟨bdry K Q k w, (hτ_bdry k w).symm⟩
  have hvanish : ∀ k, Q.card < k → IsEmpty (Chain Q k) := by
    intro k hk
    refine ⟨fun c => ?_⟩
    have hinj : Function.Injective (fun i : Fin k => (⟨c.1 i, c.2.1 i⟩ : Q)) :=
      fun a b h => c.2.2.injective (congrArg Subtype.val h)
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  have hall_ex : ∀ d : ℕ, ∀ k : ℕ, Q.card + 1 ≤ k + d →
      ExactAt F k ∧ ExactAt (fun j => LinearMap.range (σ j)) k ∧
        ExactAt (fun j => LinearMap.range (τ j)) k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
        have hempty := hvanish (k' + 1) (by omega)
        refine ⟨fun z _ _ => ⟨0, Submodule.zero_mem _, ?_⟩,
          fun z _ _ => ⟨0, Submodule.zero_mem _, ?_⟩,
          fun z _ _ => ⟨0, Submodule.zero_mem _, ?_⟩⟩ <;>
        · ext c; exact hempty.elim c
    | succ d ih =>
      intro k hk
      obtain ⟨_, hSnext, hTnext⟩ := ih (k + 1) (by omega)
      have hkerS : ExactAt (fun j => F j ⊔ LinearMap.range (τ j)) k := by
        simpa only [← hker_σ] using hstep_map σ hσ_bdry k hSnext
      have hkerT : ExactAt (fun j => F j ⊔ LinearMap.range (σ j)) k := by
        simpa only [← hker_τ] using hstep_map τ hτ_bdry k hTnext
      have ⟨hFk, hTk⟩ :=
        hsplit_ex F (fun j => LinearMap.range (τ j)) hF_bdry hT_bdry hdisj_T k hkerS
      have ⟨_, hSk⟩ :=
        hsplit_ex F (fun j => LinearMap.range (σ j)) hF_bdry hS_bdry hdisj_S k hkerT
      exact ⟨hFk, hSk, hTk⟩
  have hF_all : ∀ k, ExactAt F k := fun k => (hall_ex (Q.card + 1) k (by omega)).1
  let emb : ∀ k, Chain Qfix k ↪ Chain Q k := fun k =>
    ⟨fun c => ⟨c.1, fun i => (Finset.mem_filter.mp (c.2.1 i)).1, c.2.2⟩,
      fun c1 c2 h => Subtype.ext (congrArg (fun x : Chain Q k => x.1) h)⟩
  let iso : ∀ k, (Chain Qfix k → K) →ₗ[K] (Chain Q k → K) := fun k =>
    { toFun := fun v c => if h : ∀ i, c.1 i ∈ Qfix then v ⟨c.1, h, c.2.2⟩ else 0
      map_add' := fun u v => by
        ext c
        change (if h : ∀ i, c.1 i ∈ Qfix then (u + v) ⟨c.1, h, c.2.2⟩ else 0) =
          (if h : ∀ i, c.1 i ∈ Qfix then u ⟨c.1, h, c.2.2⟩ else 0) +
          (if h : ∀ i, c.1 i ∈ Qfix then v ⟨c.1, h, c.2.2⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r v => by
        ext c
        change (if h : ∀ i, c.1 i ∈ Qfix then (r • v) ⟨c.1, h, c.2.2⟩ else 0) =
          r * (if h : ∀ i, c.1 i ∈ Qfix then v ⟨c.1, h, c.2.2⟩ else 0)
        split_ifs <;> simp }
  have hiso_mem : ∀ k v, iso k v ∈ F k := by
    intro k v c hc
    have hnot : ¬ ∀ i, c.1 i ∈ Qfix := by
      intro hall
      apply hc
      ext i
      exact (Finset.mem_filter.mp (hall i)).2
    simp [iso, hnot]
  have hiso_surj : ∀ k (w : Chain Q k → K), w ∈ F k → ∃ v, iso k v = w := by
    intro k w hw
    refine ⟨fun c => w (emb k c), ?_⟩
    ext c
    simp only [iso, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · rfl
    · have hc_ne : chainAction g hgQ k c ≠ c := by
        intro heq
        apply h
        intro i
        refine Finset.mem_filter.mpr ⟨c.2.1 i, ?_⟩
        exact congrFun (congrArg Subtype.val heq) i
      exact (hw c hc_ne).symm
  have hiso_inj : ∀ k, Function.Injective (iso k) := by
    intro k v1 v2 heq
    ext c
    have hc := congrFun heq (emb k c)
    have hcf : ∀ i, (emb k c).1 i ∈ Qfix := c.2.1
    simp only [iso, LinearMap.coe_mk, AddHom.coe_mk] at hc
    rw [dite_pos_of hcf, dite_pos_of hcf] at hc
    exact hc
  have hiso_bdry : ∀ k v, bdry K Q k (iso (k + 1) v) = iso k (bdry K Qfix k v) := by
    intro k v
    rw [vec_eq_sum_single v, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hs : iso (k + 1) (Pi.single c (1 : K)) = Pi.single (emb (k + 1) c) (1 : K) := by
      ext d
      simp only [iso, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hd : ∀ i, d.1 i ∈ Qfix
      · rw [dite_pos_of hd]
        simp only [Pi.single_apply]
        by_cases h1 : (⟨d.1, hd, d.2.2⟩ : Chain Qfix (k + 1)) = c
        · have h2 : d = emb (k + 1) c :=
            Subtype.ext (congrArg (fun x : Chain Qfix (k + 1) => x.1) h1)
          rw [ite_pos_of h1, ite_pos_of h2]
        · have h2 : d ≠ emb (k + 1) c :=
            fun heq => h1 (Subtype.ext (congrArg (fun x : Chain Q (k + 1) => x.1) heq))
          rw [ite_neg_of h1, ite_neg_of h2]
      · rw [dite_neg_of hd]
        simp only [Pi.single_apply]
        have h2 : d ≠ emb (k + 1) c := fun heq => hd (heq ▸ c.2.1)
        rw [ite_neg_of h2]
    rw [hs, bdry_single, bdry_single, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul]
    congr 1
    ext d
    simp only [iso, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hd : ∀ i, d.1 i ∈ Qfix
    · rw [dite_pos_of hd]
      simp only [Pi.single_apply]
      by_cases h1 : (⟨d.1, hd, d.2.2⟩ : Chain Qfix k) = face c j
      · have h2 : d = face (emb (k + 1) c) j :=
          Subtype.ext (congrArg (fun x : Chain Qfix k => x.1) h1)
        rw [ite_pos_of h1, ite_pos_of h2]
      · have h2 : d ≠ face (emb (k + 1) c) j :=
          fun heq => h1 (Subtype.ext (congrArg (fun x : Chain Q k => x.1) heq))
        rw [ite_neg_of h1, ite_neg_of h2]
    · rw [dite_neg_of hd]
      simp only [Pi.single_apply]
      have h2 : d ≠ face (emb (k + 1) c) j := fun heq => hd (heq ▸ (face c j).2.1)
      rw [ite_neg_of h2]
  rw [acyclic_iff]
  refine ⟨fun z => ?_, fun k z hz => ?_⟩
  · obtain ⟨w, hwF, hdw⟩ := hF_all 0 (iso 0 z) (hiso_mem 0 z)
    obtain ⟨v, rfl⟩ := hiso_surj 1 w hwF
    refine ⟨v, hiso_inj 0 ?_⟩
    rw [← hiso_bdry, hdw]
  · have hdz : bdry K Q k (iso (k + 1) z) = 0 := by rw [hiso_bdry, hz, map_zero]
    obtain ⟨w, hwF, hdw⟩ := hF_all (k + 1) (iso (k + 1) z) (hiso_mem (k + 1) z) hdz
    obtain ⟨v, rfl⟩ := hiso_surj (k + 2) w hwF
    refine ⟨v, hiso_inj (k + 1) ?_⟩
    rw [← hiso_bdry, hdw]

lemma trace_ses {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (φ : V →ₗ[K] W) (hsurj : Function.Surjective φ)
    (f : V →ₗ[K] V) (g : W →ₗ[K] W) (hcomm : ∀ v, φ (f v) = g (φ v)) :
    LinearMap.trace K V f =
      LinearMap.trace K (LinearMap.ker φ) (f.restrict (fun v hv => by
        rw [LinearMap.mem_ker] at hv ⊢; rw [hcomm, hv, map_zero])) +
      LinearMap.trace K W g := by
  let Z := LinearMap.ker φ
  have hZinv : ∀ v ∈ Z, f v ∈ Z := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢; rw [hcomm, hv, map_zero]
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl Z
  let bZ := Module.finBasis K Z
  let bU := Module.finBasis K U
  let r := Module.finrank K Z
  let s := Module.finrank K U
  let eZU : (Z × U) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl Z U hU
  let eUW : U ≃ₗ[K] W := LinearEquiv.ofBijective (φ.domRestrict U) ⟨fun u1 u2 h => by
    have hker : u1.1 - u2.1 ∈ Z := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact h
    have hUmem : u1.1 - u2.1 ∈ U := U.sub_mem u1.2 u2.2
    have h0 : u1.1 - u2.1 = 0 := by
      have : u1.1 - u2.1 ∈ Z ⊓ U := ⟨hker, hUmem⟩
      rw [hU.inf_eq_bot, Submodule.mem_bot] at this
      exact this
    exact Subtype.ext (sub_eq_zero.mp h0),
    fun w => by
      obtain ⟨v, rfl⟩ := hsurj w
      let p := eZU.symm v
      refine ⟨p.2, ?_⟩
      have hv : v = p.1.1 + p.2.1 := (eZU.apply_symm_apply v).symm
      conv_rhs => rw [hv]
      rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add]
      rfl⟩
  let bW : Module.Basis (Fin s) K W := bU.map eUW
  let bV : Module.Basis (Fin r ⊕ Fin s) K V := (bZ.prod bU).map eZU
  rw [LinearMap.trace_eq_matrix_trace K bV f,
    LinearMap.trace_eq_matrix_trace K bZ (f.restrict hZinv),
    LinearMap.trace_eq_matrix_trace K bW g]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have hb1 : bV (Sum.inl i) = (bZ i).1 := by
      simp [bV, eZU, Module.Basis.prod_apply]
    have hrepr : ∀ z : Z, bV.repr z.1 (Sum.inl i) = bZ.repr z i := by
      intro z
      have hz : z.1 = eZU (z, 0) := by simp [eZU]
      rw [hz]
      change ((bZ.prod bU).map eZU).repr (eZU (z, 0)) (Sum.inl i) = bZ.repr z i
      rw [Module.Basis.map_repr]
      simp [Module.Basis.prod_repr_inl]
    rw [hb1]
    exact hrepr (f.restrict hZinv (bZ i))
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hb2 : bV (Sum.inr j) = (bU j).1 := by
      simp [bV, eZU, Module.Basis.prod_apply]
    have hbw : bW j = φ (bU j).1 := rfl
    rw [hb2, hbw, ← hcomm]
    let p := eZU.symm (f (bU j).1)
    have hfp : f (bU j).1 = eZU p := (eZU.apply_symm_apply _).symm
    have hφp : φ (f (bU j).1) = eUW p.2 := by
      have hv : f (bU j).1 = p.1.1 + p.2.1 := hfp
      rw [hv, map_add, LinearMap.mem_ker.mp p.1.2, zero_add]
      rfl
    rw [hφp, hfp]
    change ((bZ.prod bU).map eZU).repr (eZU p) (Sum.inr j) = (bU.map eUW).repr (eUW p.2) j
    rw [Module.Basis.map_repr, Module.Basis.map_repr]
    simp [Module.Basis.prod_repr_inr]

lemma exists_fixed_of_acyclic_hopf {p : ℕ} [Fact p.Prime] {Q : Finset α}
    (h : α ≃o α) (hhQ : ∀ x, h x ∈ Q ↔ x ∈ Q)
    (hQ : Acyclic (ZMod p) Q) :
    ∃ x ∈ Q, h x = x := by
  by_contra hnofix
  push Not at hnofix
  let K := ZMod p
  let H : ∀ k, (Chain Q k → K) →ₗ[K] (Chain Q k → K) := chainOp K h hhQ
  have htr_diag : ∀ k, LinearMap.trace K (Chain Q k → K) (H k) =
      ((Finset.univ.filter (fun c : Chain Q k => chainAction h hhQ k c = c)).card : K) := by
    intro k
    let b := Pi.basisFun K (Chain Q k)
    rw [LinearMap.trace_eq_matrix_trace K b (H k)]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, b, Pi.basisFun_repr,
      Pi.basisFun_apply]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hval : H k (Pi.single c (1 : K)) c =
        if (chainAction h hhQ k).symm c = c then (1 : K) else 0 := by
      simp [H, chainOp, Pi.single_apply, eq_comm]
    rw [hval]
    have hiff : (chainAction h hhQ k).symm c = c ↔ chainAction h hhQ k c = c := by
      constructor
      · intro h1; exact ((chainAction h hhQ k).symm_apply_eq.mp h1).symm
      · intro h1; exact (chainAction h hhQ k).symm_apply_eq.mpr h1.symm
    simp only [hiff]
    split_ifs <;> simp
  have htr0 : LinearMap.trace K (Chain Q 0 → K) (H 0) = 1 := by
    rw [htr_diag 0]
    let c0 : Chain Q 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun a => Fin.elim0 a⟩
    have huniv : Finset.univ.filter (fun c : Chain Q 0 => chainAction h hhQ 0 c = c) = {c0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hc : c = c0 := by ext i; exact Fin.elim0 i
      have hfix : chainAction h hhQ 0 c = c := by ext i; exact Fin.elim0 i
      exact ⟨fun _ => hc, fun _ => hfix⟩
    rw [huniv, Finset.card_singleton, Nat.cast_one]
  have htr_pos : ∀ k, LinearMap.trace K (Chain Q (k + 1) → K) (H (k + 1)) = 0 := by
    intro k
    rw [htr_diag (k + 1)]
    have hempty : Finset.univ.filter (fun c : Chain Q (k + 1) =>
        chainAction h hhQ (k + 1) c = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _ hfix
      have h0 : h (c.1 0) = c.1 0 := congrFun (congrArg Subtype.val hfix) 0
      exact hnofix (c.1 0) (c.2.1 0) h0
    rw [hempty, Finset.card_empty, Nat.cast_zero]
  let Z : ∀ k, Submodule K (Chain Q k → K) := fun k =>
    match k with
    | 0 => ⊤
    | k + 1 => LinearMap.ker (bdry K Q k)
  have hZinv : ∀ k (v : Chain Q k → K), v ∈ Z k → H k v ∈ Z k := by
    intro k v hv
    cases k with
    | zero => trivial
    | succ k' =>
      rw [LinearMap.mem_ker] at hv ⊢
      rw [chainOp_comm_bdry, hv, map_zero]
  let HZ : ∀ k, Z k →ₗ[K] Z k := fun k => (H k).restrict (hZinv k)
  have htr_step : ∀ k, LinearMap.trace K (Chain Q (k + 1) → K) (H (k + 1)) =
      LinearMap.trace K (Z (k + 1)) (HZ (k + 1)) + LinearMap.trace K (Z k) (HZ k) := by
    intro k
    have hbd_mem : ∀ v, bdry K Q k v ∈ Z k := by
      intro v
      cases k with
      | zero => trivial
      | succ k' => exact bdry_comp_bdry K Q k' v
    let φ : (Chain Q (k + 1) → K) →ₗ[K] Z k := (bdry K Q k).codRestrict (Z k) hbd_mem
    have hsurj : Function.Surjective φ := by
      intro ⟨z, hz⟩
      cases k with
      | zero =>
        obtain ⟨w, hw⟩ := (acyclic_iff K Q).mp hQ |>.1 z
        exact ⟨w, Subtype.ext hw⟩
      | succ k' =>
        obtain ⟨w, hw⟩ := (acyclic_iff K Q).mp hQ |>.2 k' z hz
        exact ⟨w, Subtype.ext hw⟩
    have hcomm : ∀ v, φ (H (k + 1) v) = HZ k (φ v) := fun v =>
      Subtype.ext (chainOp_comm_bdry K h hhQ k v)
    have hker_eq : LinearMap.ker φ = Z (k + 1) := by
      ext v
      simp [φ, Z]
    have hses := trace_ses φ hsurj (H (k + 1)) (HZ k) hcomm
    have hker_tr : LinearMap.trace K (LinearMap.ker φ) ((H (k + 1)).restrict (fun v hv => by
        rw [LinearMap.mem_ker] at hv ⊢; rw [hcomm, hv, map_zero])) =
        LinearMap.trace K (Z (k + 1)) (HZ (k + 1)) := by
      let eZ : LinearMap.ker φ ≃ₗ[K] Z (k + 1) := LinearEquiv.ofEq _ _ hker_eq
      have hconj : (H (k + 1)).restrict (fun v hv => by
          rw [LinearMap.mem_ker] at hv ⊢; rw [hcomm, hv, map_zero]) =
          eZ.symm.conj (HZ (k + 1)) := by
        ext ⟨v, hv⟩; rfl
      rw [hconj, LinearMap.trace_conj']
    rw [hker_tr] at hses
    exact hses
  have htrZ0 : LinearMap.trace K (Z 0) (HZ 0) = 1 := by
    let e0 : Z 0 ≃ₗ[K] (Chain Q 0 → K) := Submodule.topEquiv
    have hconj : HZ 0 = e0.symm.conj (H 0) := by
      ext ⟨v, _⟩; rfl
    rw [hconj, LinearMap.trace_conj', htr0]
  have htrZ_alt : ∀ k, LinearMap.trace K (Z k) (HZ k) = (-1 : K) ^ k := by
    intro k
    induction k with
    | zero => simpa using htrZ0
    | succ k ih =>
      have hstep := htr_step k
      rw [htr_pos k, ih] at hstep
      have h1 : LinearMap.trace K (Z (k + 1)) (HZ (k + 1)) = - ((-1 : K) ^ k) :=
        eq_neg_of_add_eq_zero_left hstep.symm
      rw [h1, pow_succ]
      ring
  let N := Q.card + 1
  have hN_empty : IsEmpty (Chain Q N) := by
    refine ⟨fun c => ?_⟩
    have hinj : Function.Injective (fun i : Fin N => (⟨c.1 i, c.2.1 i⟩ : Q)) :=
      fun a b hab => c.2.2.injective (congrArg Subtype.val hab)
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  have hZ_sub : Subsingleton (Z N) := ⟨fun a b => Subtype.ext (by ext c; exact hN_empty.elim c)⟩
  have htrZN : LinearMap.trace K (Z N) (HZ N) = 0 := by
    have h0 : HZ N = 0 := LinearMap.ext (fun _ => Subsingleton.elim _ _)
    rw [h0, map_zero]
  have hcontra := htrZ_alt N
  rw [htrZN] at hcontra
  have hpow_ne : (-1 : K) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr one_ne_zero)
  exact hpow_ne hcontra.symm

end SmithAndHopf

section PrimePowerMain

lemma card_pair (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) / 2 := by
  let Slt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let Sgt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  let Seq : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
  have hcard_lt : Fintype.card (Pair n) = Slt.card := Fintype.card_subtype _
  have hswap : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
        rfl⟩
  have hdiag : Seq.card = n := by
    have h1 : Seq.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 h1
        have e1 := (Finset.mem_filter.mp hp1).2
        have e2 := (Finset.mem_filter.mp hp2).2
        exact Prod.ext h1 (by rw [← e1, ← e2, h1])
      · intro i _
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [h1, Finset.card_univ, Fintype.card_fin]
  have hdisj1 : Disjoint Slt Sgt :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
  have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have heq := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h | h
    · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
    · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
  have hunion : Slt ∪ Sgt ∪ Seq = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Slt, Sgt, Seq, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_trichotomy p.1 p.2 |> fun h => by tauto
  have htot : Slt.card + Sgt.card + Seq.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hswap, hdiag] at htot
  rw [hcard_lt]
  cases n with
  | zero => simp at htot ⊢; omega
  | succ m =>
    have hmul : (m + 1) * (m + 1 - 1) = (m + 1) * (m + 1) - (m + 1) := by
      simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
    omega

lemma relabel_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Pair n) :
    relabel (σ * τ) e = relabel σ (relabel τ e) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change min (σ (τ e.1.1)) (σ (τ e.1.2)) =
      min (σ (min (τ e.1.1) (τ e.1.2))) (σ (max (τ e.1.1) (τ e.1.2)))
    rcases le_total (τ e.1.1) (τ e.1.2) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, min_comm]
  · change max (σ (τ e.1.1)) (σ (τ e.1.2)) =
      max (σ (min (τ e.1.1) (τ e.1.2))) (σ (max (τ e.1.1) (τ e.1.2)))
    rcases le_total (τ e.1.1) (τ e.1.2) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, max_comm]

lemma relabel_one {n : ℕ} (e : Pair n) : relabel (1 : Equiv.Perm (Fin n)) e = e := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact min_eq_left (le_of_lt e.2)
  · exact max_eq_right (le_of_lt e.2)

def relabelEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Pair n ≃ Pair n where
  toFun := relabel σ
  invFun := relabel σ⁻¹
  left_inv e := by rw [← relabel_comp, inv_mul_cancel, relabel_one]
  right_inv e := by rw [← relabel_comp, mul_inv_cancel, relabel_one]

def finsetAction {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Pair n) ≃o Finset (Pair n) where
  toFun S := S.map (relabelEquiv σ).toEmbedding
  invFun S := S.map (relabelEquiv σ⁻¹).toEmbedding
  left_inv S := by
    ext e
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨e', ⟨e'', he'', rfl⟩, rfl⟩
      have h : relabelEquiv σ⁻¹ (relabelEquiv σ e'') = e'' := (relabelEquiv σ).left_inv e''
      rwa [h]
    · intro he
      exact ⟨relabelEquiv σ e, ⟨e, he, rfl⟩, (relabelEquiv σ).left_inv e⟩
  right_inv S := by
    ext e
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨e', ⟨e'', he'', rfl⟩, rfl⟩
      have h : relabelEquiv σ (relabelEquiv σ⁻¹ e'') = e'' := (relabelEquiv σ).right_inv e''
      rwa [h]
    · intro he
      exact ⟨relabelEquiv σ⁻¹ e, ⟨e, he, rfl⟩, (relabelEquiv σ).right_inv e⟩
  map_rel_iff' := by
    intro S T
    exact Finset.map_subset_map

lemma finsetAction_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Pair n)) :
    finsetAction σ S = S.map (relabelEquiv σ).toEmbedding := rfl

lemma finsetAction_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (S : Finset (Pair n)) :
    finsetAction (σ * τ) S = finsetAction σ (finsetAction τ S) := by
  ext e
  simp only [finsetAction_apply, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨e0, he0, rfl⟩
    exact ⟨relabelEquiv τ e0, ⟨e0, he0, rfl⟩, (relabel_comp σ τ e0).symm⟩
  · rintro ⟨e1, ⟨e0, he0, rfl⟩, rfl⟩
    exact ⟨e0, he0, relabel_comp σ τ e0⟩

lemma finsetAction_one {n : ℕ} (S : Finset (Pair n)) :
    finsetAction (1 : Equiv.Perm (Fin n)) S = S := by
  ext e
  simp only [finsetAction_apply, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨e0, he0, rfl⟩
    simpa [relabelEquiv, relabel_one] using he0
  · intro he
    exact ⟨e, he, relabel_one e⟩

lemma finsetAction_iterate {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) (S : Finset (Pair n)) :
    (finsetAction σ)^[m] S = finsetAction (σ ^ m) S := by
  induction m with
  | zero => exact (finsetAction_one S).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', finsetAction_comp]

lemma finsetAction_mem_complex {n : ℕ} {P : (Pair n → Bool) → Bool}
    (hP : IsNontrivialMonotoneProperty P) (σ : Equiv.Perm (Fin n)) (S : Finset (Pair n)) :
    finsetAction σ S ∈ complexOf P ↔ S ∈ complexOf P := by
  simp only [complexOf, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : (finsetAction σ S).Nonempty ↔ S.Nonempty := Finset.map_nonempty
  have hval : P (fun e => decide (e ∈ finsetAction σ S)) = P (fun e => decide (e ∈ S)) := by
    have hfun : (fun e : Pair n => decide (e ∈ finsetAction σ S)) =
        fun e => decide (relabel σ⁻¹ e ∈ S) := by
      funext e
      simp only [finsetAction_apply, Finset.mem_map, Equiv.toEmbedding_apply]
      congr 1
      exact propext ⟨fun ⟨e0, he0, heq⟩ => by
        have := congrArg (relabel σ⁻¹) heq
        change relabel σ⁻¹ (relabel σ e0) = relabel σ⁻¹ e at this
        rw [← relabel_comp, inv_mul_cancel, relabel_one] at this
        exact this ▸ he0,
        fun he => ⟨relabel σ⁻¹ e, he, by
          change relabel σ (relabel σ⁻¹ e) = e
          rw [← relabel_comp, mul_inv_cancel, relabel_one]⟩⟩
    rw [hfun]
    exact hP.1 σ⁻¹ (fun e => decide (e ∈ S))
  rw [hne, hval]

lemma prime_power_evasive (n : ℕ) (hpn : IsPrimePow n) : EvasiveAt n := by
  rw [isPrimePow_nat_iff] at hpn
  obtain ⟨p, r, hp, hr, rfl⟩ := hpn
  have : Fact p.Prime := ⟨hp⟩
  intro P hP T heval
  by_contra hlt
  push Not at hlt
  have hcardP : Fintype.card (Pair (p ^ r)) = p ^ r * (p ^ r - 1) / 2 := card_pair (p ^ r)
  have hAcyc0 : Acyclic (ZMod p) (complexOf P) :=
    acyclic_of_non_evasive (ZMod p) (Fintype.card (Pair (p ^ r))) (Pair (p ^ r)) rfl P
      hP.2.1 hP.2.2.1 hP.2.2.2 T heval (by omega)
  let F := GaloisField p r
  let : Fintype F := Fintype.ofFinite F
  have hr_ne : r ≠ 0 := Nat.ne_of_gt hr
  have hcardF : Fintype.card F = p ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr_ne]
  let eF : F ≃ Fin (p ^ r) := (Fintype.equivFin F).trans (finCongr hcardF)
  let transPerm : F → Equiv.Perm (Fin (p ^ r)) := fun a =>
    eF.symm.trans ((Equiv.addRight a).trans eF)
  have htrans_add : ∀ a b : F, transPerm (a + b) = transPerm a * transPerm b := by
    intro a b
    ext i
    simp only [transPerm, Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.coe_addRight,
      Equiv.symm_apply_apply]
    exact congrArg (fun x => (eF x).val) (by ring)
  have htrans_zero : transPerm 0 = 1 := by
    ext i; simp [transPerm]
  have htrans_pow : ∀ (a : F) (k : ℕ), transPerm a ^ k = transPerm ((k : ℕ) • a) := by
    intro a k
    induction k with
    | zero => simpa using htrans_zero.symm
    | succ k ih =>
      rw [pow_succ', ih, ← htrans_add, succ_nsmul']
  have htrans_ord : ∀ a : F, transPerm a ^ p = 1 := by
    intro a
    rw [htrans_pow]
    have hp0 : p • a = 0 := by
      rw [nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul]
    rw [hp0, htrans_zero]
  have htrans_comm : ∀ a b : F, transPerm a * transPerm b = transPerm b * transPerm a := by
    intro a b
    rw [← htrans_add, ← htrans_add, add_comm]
  let bF := Module.finBasis (ZMod p) F
  let d := Module.finrank (ZMod p) F
  let Qstep : ℕ → Finset (Finset (Pair (p ^ r))) := fun j =>
    (complexOf P).filter (fun S => ∀ i : Fin d, i.val < j →
      finsetAction (transPerm (bF i)) S = S)
  have hQstep_acyc : ∀ j ≤ d, Acyclic (ZMod p) (Qstep j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have heq : Qstep 0 = complexOf P := by
        ext S; simp [Qstep]
      rw [heq]; exact hAcyc0
    | succ j ih =>
      intro hj
      let idx : Fin d := ⟨j, by omega⟩
      let g := finsetAction (transPerm (bF idx))
      have hgQ : ∀ S, g S ∈ Qstep j ↔ S ∈ Qstep j := by
        intro S
        simp only [Qstep, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(finsetAction_mem_complex hP _ S).mp h1, fun i hi => ?_⟩
          have h := h2 i hi
          dsimp only [g] at h
          rw [← finsetAction_comp, htrans_comm, finsetAction_comp] at h
          exact g.injective h
        · rintro ⟨h1, h2⟩
          refine ⟨(finsetAction_mem_complex hP _ S).mpr h1, fun i hi => ?_⟩
          dsimp only [g]
          rw [← finsetAction_comp, htrans_comm, finsetAction_comp, h2 i hi]
      have hgord : ∀ S, g^[p] S = S := fun S => by
        dsimp only [g]
        rw [finsetAction_iterate, htrans_ord, finsetAction_one]
      have hnext := smith_theory_prime g hgQ hgord (ih (by omega))
      have heq : Qstep (j + 1) = (Qstep j).filter (fun S => g S = S) := by
        ext S
        simp only [Qstep, Finset.mem_filter, g]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun i hi => h2 i (by omega)⟩, h2 idx (by simp [idx])⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun i hi => ?_⟩
          by_cases he : i.val = j
          · have : i = idx := Fin.ext he; rw [this]; exact h3
          · exact h2 i (by omega)
      rw [heq]
      exact hnext
  let QP := Qstep d
  have hQP_acyc : Acyclic (ZMod p) QP := hQstep_acyc d le_rfl
  have hQP_trans : ∀ S ∈ QP, ∀ a : F, finsetAction (transPerm a) S = S := by
    intro S hS a
    have hbasis : ∀ i : Fin d, finsetAction (transPerm (bF i)) S = S := fun i =>
      (Finset.mem_filter.mp hS).2 i i.isLt
    have ha_eq : a = ∑ i : Fin d, (bF.repr a i) • bF i := (bF.sum_repr a).symm
    rw [ha_eq]
    have hsum_inv : ∀ s : Finset (Fin d),
        finsetAction (transPerm (∑ i ∈ s, (bF.repr a i) • bF i)) S = S := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [htrans_zero, finsetAction_one]
      | cons i s hi ihs =>
        rw [Finset.sum_cons, htrans_add, finsetAction_comp, ihs]
        let k : ℕ := (bF.repr a i).val
        have hsmul : (bF.repr a i) • bF i = k • bF i := by
          have hk : ((k : ℕ) : ZMod p) = bF.repr a i := ZMod.natCast_zmod_val _
          rw [← hk, Nat.cast_smul_eq_nsmul]
        rw [hsmul, ← htrans_pow, ← finsetAction_iterate]
        clear ihs hsmul
        induction k with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, hbasis i]
    exact hsum_inv Finset.univ
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  let mulPerm : Equiv.Perm (Fin (p ^ r)) :=
    eF.symm.trans ((Equiv.mulLeft₀ (α : F) α.ne_zero).trans eF)
  have hmul_conj : ∀ a : F, mulPerm * transPerm a = transPerm ((α : F) * a) * mulPerm := by
    intro a
    ext i
    simp [mulPerm, transPerm, mul_add]
  have hmul_QP : ∀ S, finsetAction mulPerm S ∈ QP ↔ S ∈ QP := by
    intro S
    have hiff : ∀ T, T ∈ QP ↔ T ∈ complexOf P ∧ ∀ a : F, finsetAction (transPerm a) T = T := by
      intro T
      constructor
      · intro hT
        exact ⟨(Finset.mem_filter.mp hT).1, hQP_trans T hT⟩
      · rintro ⟨hT1, hT2⟩
        exact Finset.mem_filter.mpr ⟨hT1, fun i _ => hT2 (bF i)⟩
    rw [hiff, hiff, finsetAction_mem_complex hP mulPerm S]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun a => ?_⟩
      apply (finsetAction mulPerm).injective
      rw [← finsetAction_comp, hmul_conj, finsetAction_comp, h2 ((α : F) * a)]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun a => ?_⟩
      have hconj2 : transPerm a * mulPerm = mulPerm * transPerm ((α⁻¹ : Fˣ) * a) := by
        have := hmul_conj ((α⁻¹ : Fˣ) * a)
        simpa [← mul_assoc] using this.symm
      rw [← finsetAction_comp, hconj2, finsetAction_comp, h2 _]
  obtain ⟨S, hSQP, hSmul⟩ := exists_fixed_of_acyclic_hopf (finsetAction mulPerm) hmul_QP hQP_acyc
  have hScomp : S ∈ complexOf P := (Finset.mem_filter.mp hSQP).1
  obtain ⟨e0, he0⟩ := (Finset.mem_filter.mp hScomp).2.1
  have hSall : S = Finset.univ := by
    ext e
    simp only [Finset.mem_univ, iff_true]
    let u0 := eF.symm e0.1.1
    let v0 := eF.symm e0.1.2
    let u := eF.symm e.1.1
    let v := eF.symm e.1.2
    have hne0 : v0 - u0 ≠ 0 :=
      sub_ne_zero.mpr (fun h => ne_of_lt e0.2 (eF.symm.injective h.symm))
    have hne1 : v - u ≠ 0 :=
      sub_ne_zero.mpr (fun h => ne_of_lt e.2 (eF.symm.injective h.symm))
    let cUnit : Fˣ := Units.mk0 ((v - u) / (v0 - u0)) (div_ne_zero hne1 hne0)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hα cUnit)
    have hex_nat : ∃ k : ℕ, α ^ k = cUnit := by
      have hord_pos : 0 < orderOf α := orderOf_pos α
      let q : ℕ := orderOf α
      let k : ℕ := (m % (q : ℤ)).toNat
      refine ⟨k, ?_⟩
      have hk_nn : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by exact_mod_cast ne_of_gt hord_pos)
      have hzk : (k : ℤ) = m % (q : ℤ) := Int.toNat_of_nonneg hk_nn
      rw [← zpow_natCast, hzk, ← hm]
      have hdiv := (Int.mul_ediv_add_emod m (q : ℤ)).symm
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
    obtain ⟨k, hk⟩ := hex_nat
    let bShift : F := u - (cUnit : F) * u0
    let σ : Equiv.Perm (Fin (p ^ r)) := transPerm bShift * mulPerm ^ k
    have hSσ : finsetAction σ S = S := by
      rw [finsetAction_comp]
      have hmulk : finsetAction (mulPerm ^ k) S = S := by
        rw [← finsetAction_iterate]
        clear hk bShift σ
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, hSmul]
      rw [hmulk]
      exact hQP_trans S hSQP bShift
    have hmul_pow : ∀ (j : ℕ) (i : Fin (p ^ r)),
        (mulPerm ^ j) i = eF (((α : F) ^ j) * eF.symm i) := by
      intro j
      induction j with
      | zero => intro i; simp
      | succ j ihj =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply, ihj]
        simp [mulPerm, pow_succ', mul_assoc]
    have hσ_u0 : σ e0.1.1 = e.1.1 := by
      simp only [σ, Equiv.Perm.mul_apply, hmul_pow]
      have hck : (α : F) ^ k = (cUnit : F) := by exact_mod_cast hk
      simp only [transPerm, Equiv.trans_apply, Equiv.coe_addRight, Equiv.symm_apply_apply,
        hck, bShift, u0, u]
      have : (cUnit : F) * eF.symm e0.1.1 + (eF.symm e.1.1 - (cUnit : F) * eF.symm e0.1.1) =
          eF.symm e.1.1 := by ring
      rw [this, Equiv.apply_symm_apply]
    have hσ_v0 : σ e0.1.2 = e.1.2 := by
      simp only [σ, Equiv.Perm.mul_apply, hmul_pow]
      have hck : (α : F) ^ k = (cUnit : F) := by exact_mod_cast hk
      simp only [transPerm, Equiv.trans_apply, Equiv.coe_addRight, Equiv.symm_apply_apply,
        hck, bShift, u0, v0, u, v, cUnit, Units.val_mk0]
      have hcalc : (v - u) / (v0 - u0) * v0 + (u - (v - u) / (v0 - u0) * u0) = v := by
        have h1 : (v - u) / (v0 - u0) * v0 + (u - (v - u) / (v0 - u0) * u0) =
            (v - u) / (v0 - u0) * (v0 - u0) + u := by ring
        rw [h1, div_mul_cancel₀ _ hne0]
        ring
      change eF ((v - u) / (v0 - u0) * v0 + (u - (v - u) / (v0 - u0) * u0)) = e.1.2
      rw [hcalc, Equiv.apply_symm_apply]
    have hrel : relabel σ e0 = e := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change min (σ e0.1.1) (σ e0.1.2) = e.1.1
        rw [hσ_u0, hσ_v0, min_eq_left (le_of_lt e.2)]
      · change max (σ e0.1.1) (σ e0.1.2) = e.1.2
        rw [hσ_u0, hσ_v0, max_eq_right (le_of_lt e.2)]
    rw [← hSσ]
    exact Finset.mem_map.mpr ⟨e0, he0, hrel⟩
  have hSf := (Finset.mem_filter.mp hScomp).2.2
  rw [hSall] at hSf
  have htrue : (fun e : Pair (p ^ r) => decide (e ∈ (Finset.univ : Finset (Pair (p ^ r))))) =
      fun _ => true := by funext _; simp
  rw [htrue, hP.2.2.2] at hSf
  exact Bool.noConfusion hSf

end PrimePowerMain

end Wave13Cplx0002

theorem BR.solution : Boundless.Problems.Curated.EvasivenessConjecture.PrimePowerOrder :=
  Wave13Cplx0002.prime_power_evasive
