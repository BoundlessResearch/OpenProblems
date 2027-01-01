import Boundless.Problems.ReserveLean.W49ArchGlobalTreeVerifier
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Exchange
open BoundlessResearch.Round49.TreeVerifier Finset
variable {m v h k : ℕ}
abbrev Row (k v h : ℕ) := Fin k × Path v h
abbrev Batch (m k v h : ℕ) := Fin m → Row k v h
abbrev Plan (k v h : ℕ) := Fin k → Path v h → ℚ
variable (C : Plan k v h) (s : Batch m k v h → Equiv.Perm (Fin m))

def weight (r : Batch m k v h) := (∏ i, C (r i).1 (r i).2) / (m:ℚ)
def law (t : Fin k) (x : Path v h) :=
  ∑ r, ∑ i, if (r i).1 = t ∧ (r (s r i)).2 = x then weight C r else 0
def total (f : Plan k v h) (r : Batch m k v h) (a : Equiv.Perm (Fin m)) :=
  ∑ i, f (r i).1 (r (a i)).2

theorem evaluate (f : Plan k v h) :
    ∑ t, ∑ x, law C s t x * f t x =
      ∑ r, weight C r * total f r (s r) := by
  unfold law total
  simp_rw [sum_mul]
  have swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (f : A → B → C → D → ℚ) :
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
    let g : A × B → C × D → ℚ := fun x y => f x.1 x.2 y.1 y.2
    simpa only [Fintype.sum_prod_type,g] using
      (sum_comm (s := univ) (t := univ) (f := g))
  rw [swap]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp [ite_mul,ite_and]

variable {p : List (Fin v) → Distribution v} {q : Distribution k}
theorem baseline (hm : 0 < m) (hc : LosslessCoupling p q C) (f : Plan k v h) :
    ∑ r : Batch m k v h, weight C r * total f r (Equiv.refl _) =
      ∑ t, ∑ x, C t x * f t x := by
  let w := fun a : Row k v h => C a.1 a.2
  have norm : ∑ a, w a = 1 := by
    simp [w,Fintype.sum_prod_type,hc.2.1,q.total]
  have mean (i : Fin m) :
      ∑ r : Batch m k v h, (∏ j, w (r j)) * f (r i).1 (r i).2 =
        ∑ t, ∑ x, C t x * f t x := by
    have g := Fintype.prod_sum (κ := fun _ : Fin m => Row k v h)
      (fun l a => w a * (if i = l then f a.1 a.2 else 1))
    simp only [prod_mul_distrib,prod_ite_eq,mem_univ,ite_true] at g
    rw [← g,prod_eq_single i]
    · simp [w,Fintype.sum_prod_type]
    · intro l _ hl; simp [Ne.symm hl,norm]
    · simp
  simp only [weight,total,Equiv.refl_apply,div_mul_eq_mul_div,mul_sum]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  unfold w at mean
  simp_rw [mean]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem positive (hc : LosslessCoupling p q C) (r : Batch m k v h) : 0 ≤ weight C r :=
  div_nonneg (prod_nonneg fun _ _ => hc.1 _ _) (Nat.cast_nonneg _)

theorem preserve (hm : 0 < m) (hc : LosslessCoupling p q C) :
    LosslessCoupling p q (law C s) := by
  refine ⟨fun t x => sum_nonneg fun r _ => sum_nonneg fun i _ => ?_,?_,?_⟩
  · split
    · exact positive C hc r
    · exact le_rfl
  · intro a
    have e := evaluate C s (fun t _ => if t = a then 1 else 0)
    have b := baseline C hm hc (fun t _ => if t = a then 1 else 0)
    simp only [total] at e b
    have g := e.trans b
    simp [mul_ite] at g
    exact g.trans (hc.2.1 a)
  · intro a
    have e := evaluate C s (fun _ x => if x = a then 1 else 0)
    have b := baseline C hm hc (fun _ x => if x = a then 1 else 0)
    have eq (r : Batch m k v h) :
        total (fun _ x => if x = a then 1 else 0) r (s r) =
        total (fun _ x => if x = a then 1 else 0) r (Equiv.refl _) :=
      Equiv.sum_comp (s r) (fun i => if (r i).2 = a then (1:ℚ) else 0)
    simp_rw [eq] at e
    have g := e.trans b
    simp [mul_ite] at g
    exact g.trans (hc.2.2 a)

def reward (T : Fin k → Tree v) : Plan k v h := fun t x => acceptedLength (T t) x

theorem bestExists (T : Fin k → Tree v) (r : Batch m k v h) :
    ∃ a, ∀ b, total (reward T) r b ≤ total (reward T) r a := by
  classical
  let _ := Fintype.ofInjective (fun a : Equiv.Perm (Fin m) => (a : Fin m → Fin m))
    (fun _ _ e => Equiv.ext (congrFun e))
  obtain ⟨a,_,g⟩ := exists_max_image univ (total (reward T) r) ⟨Equiv.refl _,mem_univ _⟩
  exact ⟨a,fun b => g b (mem_univ _)⟩

noncomputable def best (T : Fin k → Tree v) (r : Batch m k v h) := (bestExists T r).choose

theorem improve (hm : 0 < m) (hc : LosslessCoupling p q C) (T : Fin k → Tree v) :
    LosslessCoupling p q (law C (best (m := m) T)) ∧
    expectedAcceptedLength T C ≤ expectedAcceptedLength T (law C (best (m := m) T)) := by
  refine ⟨preserve C _ hm hc,?_⟩
  change (∑ t, ∑ x, C t x * reward T t x) ≤
    ∑ t, ∑ x, law C (best (m := m) T) t x * reward T t x
  rw [evaluate,← baseline C hm hc]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    ((bestExists T r).choose_spec _) (positive C hc r)

theorem strictGain (hm : 0 < m) (hc : LosslessCoupling p q C) (T : Fin k → Tree v)
    (r : Batch m k v h) (a : Equiv.Perm (Fin m))
    (support : ∀ i, 0 < C (r i).1 (r i).2)
    (gain : total (reward T) r (Equiv.refl _) < total (reward T) r a) :
    expectedAcceptedLength T C < expectedAcceptedLength T (law C (best (m := m) T)) := by
  change (∑ t, ∑ x, C t x * reward T t x) <
    ∑ t, ∑ x, law C (best (m := m) T) t x * reward T t x
  rw [evaluate,← baseline C hm hc]
  apply sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
    ((bestExists T b).choose_spec _) (positive C hc b))
  exact ⟨r,mem_univ _,mul_lt_mul_of_pos_left
    (gain.trans_le ((bestExists T r).choose_spec a))
    (div_pos (prod_pos fun i _ => support i) (by positivity))⟩

theorem dual (hc : LosslessCoupling p q C) (T : Fin k → Tree v)
    (u : Fin k → ℚ) (z : Path v h → ℚ)
    (cover : ∀ i x, acceptedLength (T i) x ≤ u i + z x) :
    expectedAcceptedLength T C ≤
    (∑ i, q.mass i * u i) + ∑ x, targetMass p x * z x := by
  unfold expectedAcceptedLength
  calc
    _ ≤ ∑ i, ∑ x, C i x * (u i + z x) :=
      sum_le_sum fun i _ => sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (cover i x) (hc.1 i x)
    _ = _ := by
      simp_rw [mul_add,sum_add_distrib,← sum_mul,hc.2.1]
      congr 1
      rw [sum_comm]
      simp_rw [← sum_mul,hc.2.2]

theorem certificate (hm : 0 < m) (hc : LosslessCoupling p q C)
    (T : Fin k → Tree v) (valid : ∀ i, ValidTree h (T i))
    (u : Fin k → ℚ) (z : Path v h → ℚ)
    (cover : ∀ i x, acceptedLength (T i) x ≤ u i + z x) :
    NearOptimalGlobalCoupling T p q
      ((∑ i, q.mass i * u i) + (∑ x, targetMass p x * z x) -
        expectedAcceptedLength T (law C (best (m := m) T))) (law C (best (m := m) T)) := by
  have g := preserve C (best T) hm hc
  refine ⟨valid,sub_nonneg.mpr (dual _ g T u z cover),g,?_⟩
  intro D hd
  rw [add_sub_cancel]
  exact dual D hd T u z cover
end Exchange
