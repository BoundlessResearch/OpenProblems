import Boundless.Problems.Curated.BaseSequenceConjecture
import Mathlib.Tactic.Ring

open Boundless.Problems.Curated.BaseSequenceConjecture

private def pm (b : Bool) : ℤ := if b then 1 else -1

private def zipAcf : List Bool → List Bool → ℤ
  | x :: xs, y :: ys => (if x == y then (1 : ℤ) else -1) + zipAcf xs ys
  | _, _ => 0

private def checkBS (n : ℕ) (a b c d : List Bool) : Bool :=
  (a.length == n + 1) && (b.length == n + 1) && (c.length == n) && (d.length == n) &&
  ((List.range n).all fun k =>
    let v := k + 1
    zipAcf a (a.drop v) + zipAcf b (b.drop v) +
      zipAcf c (c.drop v) + zipAcf d (d.drop v) == 0)

private lemma pm_isPM {N : ℕ} (xs : List Bool) :
    IsPM (fun j : Fin N => pm (xs.getD j.val false)) := by
  intro j
  cases xs.getD j.val false <;> simp [pm]

private lemma zipAcf_eq_sum (xs ys : List Bool) :
    zipAcf xs ys =
      ∑ j ∈ Finset.range (min xs.length ys.length),
        pm (xs.getD j false) * pm (ys.getD j false) := by
  induction xs generalizing ys with
  | nil => simp [zipAcf]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipAcf]
    | cons y ys =>
      have hmin : min (x :: xs).length (y :: ys).length = min xs.length ys.length + 1 := by
        simp only [List.length_cons]
        omega
      rw [hmin, Finset.sum_range_succ']
      have h0 : (if (x == y) = true then (1 : ℤ) else -1) = pm x * pm y := by
        cases x <;> cases y <;> rfl
      simp only [zipAcf, List.getD_cons_zero, List.getD_cons_succ]
      rw [h0, ih ys, add_comm]

private lemma acf_eq_zipAcf {N : ℕ} (xs : List Bool) (hlen : xs.length = N) (v : ℕ) :
    acf (fun j : Fin N => pm (xs.getD j.val false)) v = zipAcf xs (xs.drop v) := by
  rw [zipAcf_eq_sum]
  have hmin : min xs.length (xs.drop v).length = N - v := by
    simp only [List.length_drop, hlen]
    omega
  rw [hmin]
  have hdrop : ∀ j ∈ Finset.range (N - v),
      (xs.drop v).getD j false = xs.getD (j + v) false := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp [List.getD_eq_getElem?_getD, Nat.add_comm]
  rw [Finset.sum_congr rfl fun j hj => by rw [hdrop j hj]]
  unfold acf
  rw [Fin.sum_univ_eq_sum_range (fun j => if h : j + v < N then
    pm (xs.getD j false) * pm (xs.getD (j + v) false) else 0)]
  by_cases hvn : v ≤ N
  · have hsplit : N = (N - v) + v := by omega
    let g : ℕ → ℤ := fun j => if h : j + v < N then
      pm (xs.getD j false) * pm (xs.getD (j + v) false) else 0
    change (∑ j ∈ Finset.range N, g j) = _
    have hadd : (∑ j ∈ Finset.range N, g j) =
        (∑ j ∈ Finset.range (N - v), g j) + ∑ x ∈ Finset.range v, g (N - v + x) := by
      conv_lhs => rw [hsplit, Finset.sum_range_add]
    have hzero : (∑ x ∈ Finset.range v, g (N - v + x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ (N - v + x) + v < N := by omega
      simp [g, hnot]
    rw [hadd, hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjv : j + v < N := by omega
    simp [g, hjv]
  · have hnv : N - v = 0 := by omega
    rw [hnv, Finset.range_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ j + v < N := by omega
    simp [hnot]

private lemma baseSeq_of_check {n : ℕ} (a b c d : List Bool)
    (hok : checkBS n a b c d = true) : BaseSeqExists n := by
  simp only [checkBS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  rcases hok with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hlags⟩
  refine ⟨fun j => pm (a.getD j.val false), fun j => pm (b.getD j.val false),
    fun j => pm (c.getD j.val false), fun j => pm (d.getD j.val false),
    pm_isPM a, pm_isPM b, pm_isPM c, pm_isPM d, fun v hv => ?_⟩
  rw [acf_eq_zipAcf a ha v, acf_eq_zipAcf b hb v,
    acf_eq_zipAcf c hc v, acf_eq_zipAcf d hd v]
  by_cases hvn : v ≤ n
  · have hmem : v - 1 < n := by omega
    have hv1 : v - 1 + 1 = v := by omega
    have hlag := hlags (v - 1) hmem
    rw [hv1] at hlag
    exact hlag
  · have hge : n + 1 ≤ v := by omega
    have ha0 : a.drop v = [] := List.drop_eq_nil_of_le (by omega)
    have hb0 : b.drop v = [] := List.drop_eq_nil_of_le (by omega)
    have hc0 : c.drop v = [] := List.drop_eq_nil_of_le (by omega)
    have hd0 : d.drop v = [] := List.drop_eq_nil_of_le (by omega)
    rw [ha0, hb0, hc0, hd0]
    cases a <;> cases b <;> cases c <;> cases d <;> simp [zipAcf]

private def bs0A : List Bool := [true]
private def bs0B : List Bool := [true]
private def bs0C : List Bool := []
private def bs0D : List Bool := []
private lemma bs0_ok : checkBS 0 bs0A bs0B bs0C bs0D = true := by decide
private def bs1A : List Bool := [true, true]
private def bs1B : List Bool := [true, false]
private def bs1C : List Bool := [true]
private def bs1D : List Bool := [true]
private lemma bs1_ok : checkBS 1 bs1A bs1B bs1C bs1D = true := by decide
private def bs2A : List Bool := [true, false, true]
private def bs2B : List Bool := [true, true, false]
private def bs2C : List Bool := [true, true]
private def bs2D : List Bool := [true, true]
private lemma bs2_ok : checkBS 2 bs2A bs2B bs2C bs2D = true := by decide
private def bs3A : List Bool := [true, false, true, true]
private def bs3B : List Bool := [true, true, false, false]
private def bs3C : List Bool := [true, false, true]
private def bs3D : List Bool := [true, true, true]
private lemma bs3_ok : checkBS 3 bs3A bs3B bs3C bs3D = true := by decide
private def bs4A : List Bool := [true, false, true, true, true]
private def bs4B : List Bool := [true, true, true, false, false]
private def bs4C : List Bool := [true, true, false, true]
private def bs4D : List Bool := [true, true, false, true]
private lemma bs4_ok : checkBS 4 bs4A bs4B bs4C bs4D = true := by decide
private def bs5A : List Bool := [true, false, false, true, true, true]
private def bs5B : List Bool := [true, true, false, true, false, false]
private def bs5C : List Bool := [true, false, true, true, true]
private def bs5D : List Bool := [true, false, true, true, true]
private lemma bs5_ok : checkBS 5 bs5A bs5B bs5C bs5D = true := by decide
private def bs6A : List Bool := [true, false, true, true, true, false, true]
private def bs6B : List Bool := [true, true, true, false, true, true, false]
private def bs6C : List Bool := [true, false, false, false, false, true]
private def bs6D : List Bool := [true, false, false, false, false, true]
private lemma bs6_ok : checkBS 6 bs6A bs6B bs6C bs6D = true := by decide
private def bs7A : List Bool := [true, false, true, false, true, true, true, true]
private def bs7B : List Bool := [true, true, true, true, false, true, false, false]
private def bs7C : List Bool := [true, true, false, false, true, true, true]
private def bs7D : List Bool := [true, false, false, true, true, false, true]
private lemma bs7_ok : checkBS 7 bs7A bs7B bs7C bs7D = true := by decide
private def bs8A : List Bool := [true, false, true, true, false, false, false, false, true]
private def bs8B : List Bool := [true, true, true, false, false, true, false, true, false]
private def bs8C : List Bool := [true, true, false, true, true, true, false, true]
private def bs8D : List Bool := [true, true, true, true, true, false, false, true]
private lemma bs8_ok : checkBS 8 bs8A bs8B bs8C bs8D = true := by decide
private def bs9A : List Bool := [true, false, true, true, true, true, false, true, true, true]
private def bs9B : List Bool := [true, true, true, true, false, false, false, true, false, false]
private def bs9C : List Bool := [true, true, false, false, false, true, false, true, true]
private def bs9D : List Bool := [true, false, true, false, false, true, true, false, true]
private lemma bs9_ok : checkBS 9 bs9A bs9B bs9C bs9D = true := by decide
private def bs10A : List Bool :=
  [true, false, true, true, true, false, false, false, false, false, true]
private def bs10B : List Bool :=
  [true, true, true, false, true, true, false, true, false, true, false]
private def bs10C : List Bool := [true, true, false, true, true, true, true, false, false, true]
private def bs10D : List Bool := [true, true, true, true, false, false, true, true, false, true]
private lemma bs10_ok : checkBS 10 bs10A bs10B bs10C bs10D = true := by decide
private def bs11A : List Bool :=
  [true, false, true, false, false, true, true, false, true, true, true, true]
private def bs11B : List Bool :=
  [true, true, true, false, true, false, false, true, true, true, false, false]
private def bs11C : List Bool :=
  [true, true, false, false, false, true, false, true, false, true, true]
private def bs11D : List Bool :=
  [true, false, false, false, false, false, false, true, false, false, true]
private lemma bs11_ok : checkBS 11 bs11A bs11B bs11C bs11D = true := by decide
private def bs12A : List Bool :=
  [true, false, true, false, false, false, false, false, true, true, false, false, true]
private def bs12B : List Bool :=
  [true, true, true, true, false, true, false, true, true, false, false, true, false]
private def bs12C : List Bool :=
  [true, true, true, false, true, true, true, false, false, true, false, true]
private def bs12D : List Bool :=
  [true, true, true, true, true, false, false, false, true, true, false, true]
private lemma bs12_ok : checkBS 12 bs12A bs12B bs12C bs12D = true := by decide
private def bs13A : List Bool :=
  [true, false, true, true, false, true, false, true, false, true, true, true, true, true]
private def bs13B : List Bool :=
  [true, true, true, true, true, true, false, true, false, false, true, true, false, false]
private def bs13C : List Bool :=
  [true, true, false, false, false, true, true, false, false, true, false, true, true]
private def bs13D : List Bool :=
  [true, false, false, false, true, false, true, true, true, true, false, false, true]
private lemma bs13_ok : checkBS 13 bs13A bs13B bs13C bs13D = true := by decide
private def bs14A : List Bool :=
  [true, false, true, true, false, true, true, true, true, true, true, true, false, false, true]
private def bs14B : List Bool :=
  [true, true, true, false, false, false, true, false, true, false, true, false, false, true,
   false]
private def bs14C : List Bool :=
  [true, true, false, false, true, true, false, false, false, false, false, true, false, true]
private def bs14D : List Bool :=
  [true, true, false, true, true, true, false, false, false, false, true, true, false, true]
private lemma bs14_ok : checkBS 14 bs14A bs14B bs14C bs14D = true := by decide
private def bs15A : List Bool :=
  [true, false, true, true, true, false, true, false, false, true, true, false, true, true, true,
   true]
private def bs15B : List Bool :=
  [true, true, true, true, true, true, false, true, true, false, false, false, true, true, false,
   false]
private def bs15C : List Bool :=
  [true, true, false, false, false, false, true, true, false, true, false, true, false, true,
   true]
private def bs15D : List Bool :=
  [true, false, false, false, false, false, true, true, false, true, false, true, false, false,
   true]
private lemma bs15_ok : checkBS 15 bs15A bs15B bs15C bs15D = true := by decide
private def bs16A : List Bool :=
  [true, false, true, false, true, false, false, false, true, true, true, false, false, true,
   false, false, true]
private def bs16B : List Bool :=
  [true, true, true, true, true, true, false, true, true, false, true, true, false, false, false,
   true, false]
private def bs16C : List Bool :=
  [true, true, true, true, false, false, false, true, true, false, false, false, true, true,
   false, true]
private def bs16D : List Bool :=
  [true, true, true, true, true, false, true, false, false, true, false, true, true, true, false,
   true]
private lemma bs16_ok : checkBS 16 bs16A bs16B bs16C bs16D = true := by decide
private def bs17A : List Bool :=
  [true, false, true, true, false, false, false, true, true, false, false, true, false, true,
   true, true, true, true]
private def bs17B : List Bool :=
  [true, true, true, true, true, true, false, true, false, true, false, true, true, false, true,
   true, false, false]
private def bs17C : List Bool :=
  [true, true, false, false, false, false, true, true, true, false, true, true, false, true,
   false, true, true]
private def bs17D : List Bool :=
  [true, false, false, false, true, false, true, true, true, false, true, true, true, true, false,
   false, true]
private lemma bs17_ok : checkBS 17 bs17A bs17B bs17C bs17D = true := by decide
private def bs18A : List Bool :=
  [true, false, true, false, true, false, false, true, true, false, false, false, true, true,
   false, false, false, false, true]
private def bs18B : List Bool :=
  [true, true, true, true, true, true, false, false, true, true, false, true, true, false, false,
   true, false, true, false]
private def bs18C : List Bool :=
  [true, true, true, false, true, true, true, true, false, false, false, false, false, false,
   true, true, false, true]
private def bs18D : List Bool :=
  [true, true, true, true, false, false, true, false, true, true, true, false, true, true, false,
   true, false, true]
private lemma bs18_ok : checkBS 18 bs18A bs18B bs18C bs18D = true := by decide
private def bs19A : List Bool :=
  [true, false, true, true, false, true, false, true, false, true, true, false, false, true, true,
   true, true, true, true, true]
private def bs19B : List Bool :=
  [true, true, true, true, true, false, true, false, false, true, true, false, true, false, false,
   false, true, true, false, false]
private def bs19C : List Bool :=
  [true, true, false, false, false, false, true, false, false, true, true, true, false, true,
   false, true, false, true, true]
private def bs19D : List Bool :=
  [true, false, false, false, false, false, false, true, true, true, false, false, true, true,
   false, true, false, false, true]
private lemma bs19_ok : checkBS 19 bs19A bs19B bs19C bs19D = true := by decide
private def bs20A : List Bool :=
  [true, false, true, true, true, false, true, false, false, false, true, false, false, false,
   true, true, true, true, false, false, true]
private def bs20B : List Bool :=
  [true, true, true, false, true, true, true, true, false, true, true, true, false, true, true,
   false, true, false, false, true, false]
private def bs20C : List Bool :=
  [true, true, false, false, false, false, true, false, true, false, false, false, false, true,
   false, false, true, true, false, true]
private def bs20D : List Bool :=
  [true, true, false, false, true, true, true, false, true, false, false, false, false, true,
   true, true, true, true, false, true]
private lemma bs20_ok : checkBS 20 bs20A bs20B bs20C bs20D = true := by decide
private def bs21A : List Bool :=
  [true, false, true, true, false, true, false, true, false, false, false, true, false, true,
   true, false, false, true, true, true, true, true]
private def bs21B : List Bool :=
  [true, true, true, true, true, true, false, true, false, true, true, false, true, true, true,
   false, false, false, true, true, false, false]
private def bs21C : List Bool :=
  [true, true, false, false, true, true, false, true, false, true, false, true, true, true, true,
   false, false, true, false, true, true]
private def bs21D : List Bool :=
  [true, false, false, false, false, true, true, true, true, true, true, true, false, true, false,
   false, true, true, false, false, true]
private lemma bs21_ok : checkBS 21 bs21A bs21B bs21C bs21D = true := by decide
private def bs22A : List Bool :=
  [true, false, true, false, false, false, false, true, true, true, true, false, true, true, true,
   true, true, false, true, true, false, false, true]
private def bs22B : List Bool :=
  [true, true, true, true, false, true, false, false, true, false, true, true, true, false, true,
   false, true, true, true, false, false, true, false]
private def bs22C : List Bool :=
  [true, true, true, false, true, false, false, true, true, true, true, false, true, true, true,
   false, false, false, true, true, false, true]
private def bs22D : List Bool :=
  [true, true, true, true, true, false, true, true, false, false, false, true, false, false, true,
   true, false, false, false, true, false, true]
private lemma bs22_ok : checkBS 22 bs22A bs22B bs22C bs22D = true := by decide
private def bs23A : List Bool :=
  [true, false, true, false, false, false, false, true, true, true, true, true, true, true, false,
   true, true, true, false, false, true, true, false, true]
private def bs23B : List Bool :=
  [true, true, true, true, false, true, false, false, false, false, false, true, true, false,
   true, false, false, true, true, false, false, true, true, false]
private def bs23C : List Bool :=
  [true, false, false, false, true, true, true, false, true, false, true, true, false, true, true,
   true, true, true, true, false, true, false, true]
private def bs23D : List Bool :=
  [true, false, false, true, true, true, false, false, false, true, false, true, true, false,
   false, true, false, true, true, true, true, false, true]
private lemma bs23_ok : checkBS 23 bs23A bs23B bs23C bs23D = true := by decide
private def bs24A : List Bool :=
  [true, false, true, false, false, true, true, false, false, false, false, false, false, false,
   false, true, false, false, true, true, true, true, false, false, true]
private def bs24B : List Bool :=
  [true, true, true, true, false, false, true, true, false, true, false, true, false, true, false,
   false, false, true, true, false, true, false, false, true, false]
private def bs24C : List Bool :=
  [true, true, true, true, false, false, false, true, false, false, true, true, true, true, true,
   true, false, false, true, true, false, true, false, true]
private def bs24D : List Bool :=
  [true, true, true, true, true, false, true, false, true, true, true, false, false, true, false,
   false, true, true, true, false, false, true, false, true]
private lemma bs24_ok : checkBS 24 bs24A bs24B bs24C bs24D = true := by decide
private def bs25A : List Bool :=
  [true, false, false, false, true, false, true, false, false, false, false, false, false, false,
   true, false, true, true, false, true, false, false, true, true, false, true]
private def bs25B : List Bool :=
  [true, true, true, false, false, false, true, true, false, false, true, false, false, false,
   true, true, true, true, true, true, false, true, true, false, true, false]
private def bs25C : List Bool :=
  [true, true, true, true, true, false, true, false, false, true, true, true, false, true, true,
   true, true, false, true, false, false, false, true, false, true]
private def bs25D : List Bool :=
  [true, true, false, false, false, false, true, true, false, false, false, true, false, true,
   false, false, true, true, true, false, true, true, false, false, true]
private lemma bs25_ok : checkBS 25 bs25A bs25B bs25C bs25D = true := by decide
private def bs26A : List Bool :=
  [true, false, true, true, true, true, false, false, false, true, false, true, true, false, true,
   false, true, false, false, false, false, false, true, false, false, false, true]
private def bs26B : List Bool :=
  [true, true, true, false, true, false, false, true, false, false, false, false, true, true,
   true, true, true, true, false, true, false, true, true, true, false, true, false]
private def bs26C : List Bool :=
  [true, true, false, true, true, true, true, true, false, false, true, true, true, false, false,
   true, true, false, false, true, true, false, false, true, false, true]
private def bs26D : List Bool :=
  [true, true, true, false, true, true, true, false, true, true, false, true, true, false, false,
   false, false, true, true, true, true, false, true, false, false, true]
private lemma bs26_ok : checkBS 26 bs26A bs26B bs26C bs26D = true := by decide
private def bs27A : List Bool :=
  [true, true, true, false, true, false, false, true, true, true, true, true, true, false, true,
   true, false, false, false, false, true, false, true, true, true, false, false, true]
private def bs27B : List Bool :=
  [true, true, false, false, false, false, false, false, false, false, true, false, false, false,
   true, false, true, false, true, true, false, false, true, false, true, true, false, false]
private def bs27C : List Bool :=
  [true, true, true, true, true, true, false, true, false, true, true, false, false, false, false,
   true, false, true, true, false, false, true, true, false, false, false, true]
private def bs27D : List Bool :=
  [true, true, true, false, false, false, true, true, false, true, false, true, false, true,
   false, false, true, true, true, false, true, false, false, true, false, false, true]
private lemma bs27_ok : checkBS 27 bs27A bs27B bs27C bs27D = true := by decide
private def bs28A : List Bool :=
  [true, false, true, false, false, true, false, true, true, true, false, true, true, false, true,
   false, true, true, true, false, true, true, true, false, true, true, false, false, true]
private def bs28B : List Bool :=
  [true, true, true, true, false, false, false, false, true, false, false, false, true, true,
   true, true, true, false, true, true, true, false, true, true, true, false, false, true, false]
private def bs28C : List Bool :=
  [true, true, true, false, false, false, false, true, false, false, true, false, false, false,
   false, true, false, false, true, false, true, true, false, false, false, true, false, true]
private def bs28D : List Bool :=
  [true, true, true, true, false, false, true, false, false, false, true, true, true, false,
   false, false, true, false, true, false, false, false, false, false, true, true, false, true]
private lemma bs28_ok : checkBS 28 bs28A bs28B bs28C bs28D = true := by decide
private def bs29A : List Bool :=
  [true, true, false, false, true, true, true, false, true, false, true, false, true, false,
   false, false, true, false, true, true, false, true, true, true, true, false, true, false,
   false, true]
private def bs29B : List Bool :=
  [true, true, false, false, true, false, false, true, false, true, false, false, false, false,
   false, false, true, true, true, false, true, false, false, false, false, false, true, false,
   false, false]
private def bs29C : List Bool :=
  [true, true, false, true, true, true, true, true, true, false, false, false, true, false, false,
   true, false, false, true, true, false, false, false, false, true, false, false, true, true]
private def bs29D : List Bool :=
  [true, true, false, true, false, false, true, true, true, true, false, false, false, true, true,
   false, true, false, true, false, false, false, false, true, false, false, false, true, true]
private lemma bs29_ok : checkBS 29 bs29A bs29B bs29C bs29D = true := by decide
private def bs30A : List Bool :=
  [true, false, false, true, false, true, true, true, false, false, true, true, true, true, false,
   true, true, false, true, false, true, true, true, false, true, true, true, true, false, false,
   true]
private def bs30B : List Bool :=
  [true, true, false, false, false, false, true, false, false, true, true, false, true, false,
   false, false, true, true, true, true, true, false, true, true, true, false, true, false, false,
   true, false]
private def bs30C : List Bool :=
  [true, true, false, false, false, false, true, false, true, false, true, false, false, true,
   true, true, false, false, true, false, false, false, true, false, false, false, true, false,
   false, true]
private def bs30D : List Bool :=
  [true, true, true, true, false, true, true, true, true, true, false, false, false, false, false,
   false, true, false, true, true, true, false, false, false, true, false, false, true, false,
   true]
private lemma bs30_ok : checkBS 30 bs30A bs30B bs30C bs30D = true := by decide
private def bs31A : List Bool :=
  [true, true, false, false, true, false, true, true, true, true, false, false, true, true, true,
   false, true, true, false, true, false, false, false, false, false, false, false, true, true,
   true, false, true]
private def bs31B : List Bool :=
  [true, true, true, false, false, true, true, true, false, true, false, false, true, false, true,
   true, false, true, true, true, false, false, false, true, false, false, true, false, true,
   false, false, false]
private def bs31C : List Bool :=
  [true, true, false, false, true, true, false, true, true, true, false, true, false, false, true,
   false, false, false, false, false, true, false, true, true, true, true, false, false, false,
   true, true]
private def bs31D : List Bool :=
  [true, true, false, true, true, true, true, true, false, false, true, true, true, true, true,
   true, false, true, true, false, false, true, false, true, false, true, false, true, false,
   true, true]
private lemma bs31_ok : checkBS 31 bs31A bs31B bs31C bs31D = true := by decide
private def bs32A : List Bool :=
  [true, false, true, false, true, false, false, true, true, false, false, false, false, false,
   true, false, true, true, false, false, true, true, true, true, true, true, true, false, true,
   true, false, false, true]
private def bs32B : List Bool :=
  [true, true, true, true, true, true, false, false, true, true, false, true, false, true, true,
   true, true, false, false, true, true, false, true, false, true, false, true, true, true, false,
   false, true, false]
private def bs32C : List Bool :=
  [true, true, true, true, false, false, false, true, false, true, true, false, false, false,
   false, true, true, true, true, true, true, true, false, true, false, false, true, false, true,
   false, true, true]
private def bs32D : List Bool :=
  [true, false, true, false, true, true, false, true, true, false, true, true, true, false, false,
   false, false, true, true, false, false, true, true, false, false, false, false, true, false,
   false, false, true]
private lemma bs32_ok : checkBS 32 bs32A bs32B bs32C bs32D = true := by decide
private def bs33A : List Bool :=
  [true, true, true, true, false, true, false, true, true, false, true, false, true, false, false,
   false, false, true, true, false, false, false, false, true, false, true, true, false, true,
   true, false, false, true, true]
private def bs33B : List Bool :=
  [true, true, true, false, false, false, true, false, false, false, true, false, false, true,
   true, false, false, true, true, true, true, true, false, true, false, false, false, true,
   false, true, true, false, true, false]
private def bs33C : List Bool :=
  [true, true, true, false, false, true, true, true, true, false, true, true, true, true, true,
   true, true, false, false, true, true, false, true, false, true, true, true, true, false, true,
   false, false, false]
private def bs33D : List Bool :=
  [true, false, false, false, true, true, true, false, true, false, false, true, true, false,
   true, false, true, true, false, false, true, false, false, false, true, false, true, true,
   true, true, true, true, false]
private lemma bs33_ok : checkBS 33 bs33A bs33B bs33C bs33D = true := by decide
private def bs34A : List Bool :=
  [true, false, true, true, true, false, true, true, true, false, true, true, false, true, true,
   true, true, false, false, false, true, true, true, true, true, true, false, false, false,
   false, true, false, false, false, true]
private def bs34B : List Bool :=
  [true, true, true, false, true, true, true, false, true, true, true, false, false, false, true,
   false, true, true, false, true, true, false, true, false, true, false, false, true, false,
   true, true, true, false, true, false]
private def bs34C : List Bool :=
  [true, true, false, false, false, false, true, true, false, false, true, false, true, true,
   false, false, false, false, true, true, false, false, true, true, false, true, true, false,
   true, false, true, false, false, true]
private def bs34D : List Bool :=
  [true, true, true, false, false, true, false, true, false, true, false, false, false, false,
   false, false, true, true, true, true, true, true, true, false, true, true, true, true, false,
   false, true, true, false, true]
private lemma bs34_ok : checkBS 34 bs34A bs34B bs34C bs34D = true := by decide
private def bs35A : List Bool :=
  [true, true, true, true, true, false, false, true, true, false, false, false, true, true, false,
   true, false, true, false, false, true, false, false, true, false, true, true, false, true,
   true, false, true, true, false, false, true]
private def bs35B : List Bool :=
  [true, true, true, true, false, false, true, false, false, true, true, false, true, true, true,
   false, true, true, false, true, false, true, false, true, false, false, false, true, false,
   false, false, false, true, false, false, false]
private def bs35C : List Bool :=
  [true, true, false, false, true, true, true, true, false, true, false, true, true, true, true,
   true, false, false, false, true, true, true, false, true, false, false, false, true, false,
   true, true, true, true, true, true]
private def bs35D : List Bool :=
  [true, true, true, true, true, false, false, false, false, true, false, true, true, true, false,
   false, true, true, true, false, false, true, false, true, false, false, false, false, true,
   false, true, false, false, true, true]
private lemma bs35_ok : checkBS 35 bs35A bs35B bs35C bs35D = true := by decide
private def bs36A : List Bool :=
  [true, false, true, true, false, true, true, true, false, true, false, true, true, false, false,
   true, true, false, false, true, true, true, true, true, false, false, false, false, true, true,
   true, false, false, false, false, false, true]
private def bs36B : List Bool :=
  [true, true, true, false, false, false, true, false, false, false, false, false, true, true,
   false, false, true, true, false, false, true, false, true, false, false, true, false, true,
   true, false, true, true, false, true, false, true, false]
private def bs36C : List Bool :=
  [true, true, false, true, false, true, false, false, false, false, false, false, true, true,
   true, true, true, true, false, true, true, true, false, true, true, true, true, true, false,
   false, false, true, true, true, false, true]
private def bs36D : List Bool :=
  [true, true, true, true, true, false, true, true, true, false, false, true, true, true, false,
   true, false, true, false, false, true, false, false, true, false, true, true, false, true,
   true, true, false, true, false, false, true]
private lemma bs36_ok : checkBS 36 bs36A bs36B bs36C bs36D = true := by decide
private def bs37A : List Bool :=
  [true, true, false, true, true, false, false, false, true, true, true, false, false, false,
   true, true, false, true, true, false, true, true, false, true, true, true, true, true, false,
   false, false, false, false, true, false, false, false, true]
private def bs37B : List Bool :=
  [true, true, false, true, false, false, true, false, false, true, true, true, false, true,
   false, false, false, false, true, false, false, true, true, false, false, true, false, true,
   false, true, false, true, false, false, false, false, false, false]
private def bs37C : List Bool :=
  [true, true, false, false, true, false, false, false, true, true, false, false, false, false,
   true, false, false, false, false, true, false, true, true, true, false, true, false, false,
   true, false, true, false, true, true, true, true, true]
private def bs37D : List Bool :=
  [true, true, true, false, true, true, true, false, true, false, true, false, false, true, false,
   false, true, false, true, true, true, true, false, false, false, true, true, true, true, false,
   false, true, true, true, false, true, true]
private lemma bs37_ok : checkBS 37 bs37A bs37B bs37C bs37D = true := by decide
private def bs38A : List Bool :=
  [true, false, true, true, true, true, false, false, false, true, false, false, true, false,
   false, false, true, true, false, true, false, true, false, true, false, true, true, true,
   false, true, false, false, true, true, true, false, false, false, true]
private def bs38B : List Bool :=
  [true, true, true, false, true, false, false, true, false, false, false, true, true, true,
   false, true, true, false, false, false, false, false, false, false, false, false, true, false,
   false, false, false, true, true, false, true, true, false, true, false]
private def bs38C : List Bool :=
  [true, false, false, true, true, true, true, false, false, false, false, true, true, false,
   true, false, true, false, false, true, false, false, false, true, true, false, true, false,
   true, true, true, true, true, false, true, false, false, true]
private def bs38D : List Bool :=
  [true, true, false, false, true, true, false, true, true, false, true, true, false, false, true,
   true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
   false, false, true, false, false, false, true, true]
private lemma bs38_ok : checkBS 38 bs38A bs38B bs38C bs38D = true := by decide
private def bs39A : List Bool :=
  [true, true, false, false, true, true, false, false, true, false, true, true, true, false,
   false, true, false, false, true, false, true, true, false, false, true, false, true, false,
   true, true, true, false, true, true, true, true, false, true, false, true]
private def bs39B : List Bool :=
  [true, true, true, false, false, false, true, false, false, false, false, false, false, true,
   true, true, false, true, false, false, true, false, true, false, true, true, false, true,
   false, false, true, true, true, false, false, false, false, false, false, false]
private def bs39C : List Bool :=
  [true, true, true, true, true, true, true, true, false, false, true, true, false, false, true,
   true, false, true, true, false, true, false, true, true, true, false, true, false, false,
   false, true, false, true, false, false, false, false, true, true]
private def bs39D : List Bool :=
  [true, true, true, false, false, false, false, true, false, false, false, true, true, true,
   false, false, false, false, false, true, false, true, true, false, false, true, false, false,
   true, false, true, false, false, true, true, true, false, true, true]
private lemma bs39_ok : checkBS 39 bs39A bs39B bs39C bs39D = true := by decide
private def bs40A : List Bool :=
  [true, false, false, true, true, true, false, false, true, false, true, false, false, true,
   true, true, true, true, true, false, true, false, true, true, false, false, false, false, true,
   false, true, false, true, true, true, false, true, true, false, true, true]
private def bs40B : List Bool :=
  [true, true, false, false, true, false, false, true, true, true, true, true, false, false, true,
   false, true, false, true, true, true, true, true, false, false, true, false, true, true, true,
   true, true, true, false, true, true, true, false, false, false, false]
private def bs40C : List Bool :=
  [true, true, false, true, false, false, false, false, false, false, true, false, false, true,
   false, false, true, true, true, true, false, true, true, false, true, true, true, false, true,
   true, true, false, true, true, true, false, false, false, true, true]
private def bs40D : List Bool :=
  [true, true, false, true, false, true, false, false, true, true, false, true, true, true, true,
   false, true, true, false, false, true, false, true, false, true, false, true, true, false,
   false, false, true, true, true, false, false, false, false, true, true]
private lemma bs40_ok : checkBS 40 bs40A bs40B bs40C bs40D = true := by decide
private def bs41A : List Bool :=
  [true, false, false, true, true, false, false, true, true, false, false, false, false, true,
   false, false, true, true, false, true, true, true, false, false, false, true, true, false,
   true, false, false, true, true, false, true, false, true, false, false, true, false, true]
private def bs41B : List Bool :=
  [true, true, true, true, true, true, true, false, false, false, true, true, false, true, false,
   false, true, true, false, true, false, false, false, false, false, true, true, false, true,
   false, true, false, true, true, false, true, false, false, false, false, true, false]
private def bs41C : List Bool :=
  [true, true, true, false, true, true, true, false, false, false, false, false, true, false,
   true, true, true, false, false, false, true, false, true, true, true, false, true, true, false,
   false, false, true, true, true, true, true, false, true, true, true, true]
private def bs41D : List Bool :=
  [true, false, false, false, true, true, true, true, false, false, true, true, false, false,
   true, false, true, false, true, false, true, false, false, true, true, true, true, true, true,
   true, true, true, true, false, true, true, false, true, false, false, true]
private lemma bs41_ok : checkBS 41 bs41A bs41B bs41C bs41D = true := by decide
private def bs42A : List Bool :=
  [true, true, false, false, true, true, false, false, true, false, true, true, true, false, true,
   false, false, true, false, true, true, false, false, true, false, false, false, false, true,
   true, true, false, true, false, true, false, true, true, true, true, true, true, true]
private def bs42B : List Bool :=
  [true, true, true, true, true, true, true, true, true, false, false, false, true, false, true,
   false, true, true, true, false, false, true, true, false, true, false, true, false, true, true,
   true, true, false, false, true, true, false, true, true, false, false, true, false]
private def bs42C : List Bool :=
  [true, true, true, true, true, false, false, false, false, true, true, true, false, false, true,
   true, true, false, true, true, false, true, false, false, true, false, false, false, false,
   true, false, false, true, false, false, true, true, true, false, false, true, false]
private def bs42D : List Bool :=
  [true, true, false, false, false, false, false, false, true, false, false, false, true, true,
   true, true, false, false, false, true, false, true, false, true, true, true, false, false,
   true, false, true, true, false, true, false, true, true, false, true, true, true, false]
private lemma bs42_ok : checkBS 42 bs42A bs42B bs42C bs42D = true := by decide
private def bs43A : List Bool :=
  [true, true, true, false, true, true, true, true, true, false, false, false, true, false, false,
   true, false, true, true, false, true, true, false, false, false, true, true, true, false, true,
   true, false, true, false, true, false, true, false, true, true, true, false, false, true]
private def bs43B : List Bool :=
  [true, true, true, false, true, true, false, false, true, true, false, true, false, true, false,
   false, true, false, false, true, false, false, true, true, true, false, false, false, true,
   true, false, true, false, false, false, false, false, true, true, true, true, false, false,
   false]
private def bs43C : List Bool :=
  [true, true, false, false, false, true, false, false, true, true, true, true, false, true,
   false, true, false, true, false, false, false, false, true, false, false, true, false, true,
   false, true, true, false, true, true, true, true, true, false, true, false, true, true, true]
private def bs43D : List Bool :=
  [false, false, true, true, true, true, false, false, false, true, true, false, false, true,
   true, true, true, true, false, true, true, false, false, true, false, true, true, true, true,
   true, true, true, true, true, false, true, true, false, false, true, false, false, false]
private lemma bs43_ok : checkBS 43 bs43A bs43B bs43C bs43D = true := by decide

theorem BR.solution : SmallN := by
  intro n hn
  match n with
  | 0 => exact baseSeq_of_check bs0A bs0B bs0C bs0D bs0_ok
  | 1 => exact baseSeq_of_check bs1A bs1B bs1C bs1D bs1_ok
  | 2 => exact baseSeq_of_check bs2A bs2B bs2C bs2D bs2_ok
  | 3 => exact baseSeq_of_check bs3A bs3B bs3C bs3D bs3_ok
  | 4 => exact baseSeq_of_check bs4A bs4B bs4C bs4D bs4_ok
  | 5 => exact baseSeq_of_check bs5A bs5B bs5C bs5D bs5_ok
  | 6 => exact baseSeq_of_check bs6A bs6B bs6C bs6D bs6_ok
  | 7 => exact baseSeq_of_check bs7A bs7B bs7C bs7D bs7_ok
  | 8 => exact baseSeq_of_check bs8A bs8B bs8C bs8D bs8_ok
  | 9 => exact baseSeq_of_check bs9A bs9B bs9C bs9D bs9_ok
  | 10 => exact baseSeq_of_check bs10A bs10B bs10C bs10D bs10_ok
  | 11 => exact baseSeq_of_check bs11A bs11B bs11C bs11D bs11_ok
  | 12 => exact baseSeq_of_check bs12A bs12B bs12C bs12D bs12_ok
  | 13 => exact baseSeq_of_check bs13A bs13B bs13C bs13D bs13_ok
  | 14 => exact baseSeq_of_check bs14A bs14B bs14C bs14D bs14_ok
  | 15 => exact baseSeq_of_check bs15A bs15B bs15C bs15D bs15_ok
  | 16 => exact baseSeq_of_check bs16A bs16B bs16C bs16D bs16_ok
  | 17 => exact baseSeq_of_check bs17A bs17B bs17C bs17D bs17_ok
  | 18 => exact baseSeq_of_check bs18A bs18B bs18C bs18D bs18_ok
  | 19 => exact baseSeq_of_check bs19A bs19B bs19C bs19D bs19_ok
  | 20 => exact baseSeq_of_check bs20A bs20B bs20C bs20D bs20_ok
  | 21 => exact baseSeq_of_check bs21A bs21B bs21C bs21D bs21_ok
  | 22 => exact baseSeq_of_check bs22A bs22B bs22C bs22D bs22_ok
  | 23 => exact baseSeq_of_check bs23A bs23B bs23C bs23D bs23_ok
  | 24 => exact baseSeq_of_check bs24A bs24B bs24C bs24D bs24_ok
  | 25 => exact baseSeq_of_check bs25A bs25B bs25C bs25D bs25_ok
  | 26 => exact baseSeq_of_check bs26A bs26B bs26C bs26D bs26_ok
  | 27 => exact baseSeq_of_check bs27A bs27B bs27C bs27D bs27_ok
  | 28 => exact baseSeq_of_check bs28A bs28B bs28C bs28D bs28_ok
  | 29 => exact baseSeq_of_check bs29A bs29B bs29C bs29D bs29_ok
  | 30 => exact baseSeq_of_check bs30A bs30B bs30C bs30D bs30_ok
  | 31 => exact baseSeq_of_check bs31A bs31B bs31C bs31D bs31_ok
  | 32 => exact baseSeq_of_check bs32A bs32B bs32C bs32D bs32_ok
  | 33 => exact baseSeq_of_check bs33A bs33B bs33C bs33D bs33_ok
  | 34 => exact baseSeq_of_check bs34A bs34B bs34C bs34D bs34_ok
  | 35 => exact baseSeq_of_check bs35A bs35B bs35C bs35D bs35_ok
  | 36 => exact baseSeq_of_check bs36A bs36B bs36C bs36D bs36_ok
  | 37 => exact baseSeq_of_check bs37A bs37B bs37C bs37D bs37_ok
  | 38 => exact baseSeq_of_check bs38A bs38B bs38C bs38D bs38_ok
  | 39 => exact baseSeq_of_check bs39A bs39B bs39C bs39D bs39_ok
  | 40 => exact baseSeq_of_check bs40A bs40B bs40C bs40D bs40_ok
  | 41 => exact baseSeq_of_check bs41A bs41B bs41C bs41D bs41_ok
  | 42 => exact baseSeq_of_check bs42A bs42B bs42C bs42D bs42_ok
  | 43 => exact baseSeq_of_check bs43A bs43B bs43C bs43D bs43_ok
  | _ + 44 => omega
