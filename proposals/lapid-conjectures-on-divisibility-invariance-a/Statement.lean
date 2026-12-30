import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# FM564: Lapid Conjectures on Parabolic Kazhdan-Lusztig Polynomials of Type A

Primary source:
  Erez Lapid, "Conjectures about certain parabolic Kazhdan-Lusztig polynomials",
  Geometric Aspects of the Trace Formula (Simons Symposia, Springer, 2018), pp. 267-298;
  arXiv:1705.06517v4 [math.CO] (February 18, 2018), Section 1, Conjecture 1.1.
  URL: https://arxiv.org/abs/1705.06517

Verbatim open quote (Abstract):
  "Spurred by these results and some computer calculations, we conjecture that certain
  alternating sums of Kazhdan--Lusztig polynomials known as parabolic Kazhdan--Lusztig
  polynomials satisfy properties analogous to those of the ordinary ones."

Conjecture 1.1 (Section 1 of arXiv:1705.06517v4):
  Fix `m, n ≥ 1`, let `H ≃ (S_m)^n ≤ S_{m*n}` be the standard Young/parabolic subgroup of
  type `(m, ..., m)`, and embed `S_n` into `N_{S_{m*n}}(H)` via `w̃(m*i - j) = m*w(i) - j`
  (0-indexed: `liftPerm m n w (m * q + r) = m * (w q) + r`). For `x, w ∈ S_n` with `x ≤ w`
  in the Bruhat order, write
    `∑ u ∈ H, sgn(u) * P_{x̃ * u, w̃}(q) = q^{C(m, 2) * (ℓ(w) - ℓ(x))} * P̃^{(m)}_{x, w}(q)`.
  Then Conjecture 1.1 asserts:
    (1) `P̃^{(m)}_{x, w}` is a polynomial (i.e. all coefficients below degree
        `C(m, 2) * (ℓ(w) - ℓ(x))` vanish in the alternating sum).
    (2) `P̃^{(m)}_{x, w}(0) = 1`.
    (3) `P̃^{(m)}_{x, w} = P̃^{(m)}_{x * s, w}` for any simple reflection `s` of `S_n` with `w * s < w`.
    (4) `deg P̃^{(m)}_{x, w} = m * deg P_{x, w}` (and `P̃^{(m)}_{x, w} = 1 ↔ P_{x, w} = 1`).
  (Note: non-negativity of the coefficients is already known by Kashiwara-Tanisaki, Yun,
  Braden-Williamson, and Libedinsky-Williamson, Remark 1.2(1); the supplied batch file was
  replaced to formalize all four open claims of Conjecture 1.1 constructively on `Equiv.Perm`.)
-/

namespace DriveCurated.Batch184.FM564

open Classical

/-- Coxeter inversion length `ℓ(w)` on the symmetric group `S_r = Equiv.Perm (Fin r)`. -/
noncomputable def coxLen {r : ℕ} (w : Equiv.Perm (Fin r)) : ℕ :=
  (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- Ehresmann tableau criterion characterizing Bruhat order `x ≤ w` on `S_r`. -/
def bruhatLe {r : ℕ} (x w : Equiv.Perm (Fin r)) : Prop :=
  ∀ i k : Fin r,
    (Finset.univ.filter (fun j : Fin r => j ≤ i ∧ k ≤ x j)).card ≤
      (Finset.univ.filter (fun j : Fin r => j ≤ i ∧ k ≤ w j)).card

/-- Simple transposition swapping adjacent positions `i` and `i + 1` in `Fin r`. -/
def simpleSwap {r : ℕ} (i : ℕ) (hi : i + 1 < r) : Equiv.Perm (Fin r) :=
  Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩

/-- Find the smallest adjacent descent position `i` (`i + 1 < r` with `w (i + 1) < w i`). -/
def descentIndex? {r : ℕ} (w : Equiv.Perm (Fin r)) : Option { i : ℕ // i + 1 < r } :=
  match r with
  | 0 | 1 => none
  | k + 2 =>
      (List.range (k + 1)).findSome? fun i =>
        if hi : i + 1 < k + 2 then
          if w ⟨i + 1, hi⟩ < w ⟨i, Nat.lt_of_succ_lt hi⟩ then some ⟨i, hi⟩ else none
        else none

/-- Standard Kazhdan-Lusztig polynomial `P_{x, w}(q) ∈ ℤ[q]` on `S_r`, defined via the
Kazhdan-Lusztig recurrence along a right descent `s` of `w`. -/
noncomputable def klPoly {r : ℕ} (x w : Equiv.Perm (Fin r)) : Polynomial ℤ :=
  if _hbru : bruhatLe x w then
    if _hlen : coxLen w = 0 then
      if x = 1 then 1 else 0
    else
      match descentIndex? w with
      | none => if x = 1 then 1 else 0
      | some ⟨i, hi⟩ =>
          let s := simpleSwap i hi
          if hw : coxLen (w * s) < coxLen w then
            if hx : coxLen x < coxLen (x * s) then
              if _hdecr : r * r - coxLen (x * s) < r * r - coxLen x then
                klPoly (x * s) w
              else 0
            else
              let v := w * s
              let lowers := Finset.univ.filter (fun z : Equiv.Perm (Fin r) =>
                bruhatLe x z ∧ coxLen z < coxLen v ∧ coxLen (z * s) < coxLen z)
              klPoly (x * s) v + Polynomial.X * klPoly x v -
                lowers.attach.sum fun ⟨z, hz⟩ =>
                  have hzv : coxLen z < coxLen v := (Finset.mem_filter.mp hz).2.2.1
                  have _ : coxLen z < coxLen w := Nat.lt_trans hzv hw
                  let d := coxLen v - coxLen z
                  let μ : ℤ := if d % 2 = 1 then (klPoly z v).coeff ((d - 1) / 2) else 0
                  Polynomial.C μ * Polynomial.X ^ ((coxLen w - coxLen z) / 2) * klPoly x z
          else 0
  else 0
termination_by (coxLen w, r * r - coxLen x)

private def qFin (m' n : ℕ) (a : Fin ((m' + 1) * n)) : Fin n :=
  ⟨a.val / (m' + 1), Nat.div_lt_of_lt_mul a.isLt⟩

/-- Embed `w ∈ S_n` into `S_{m * n}` via `liftPerm m n w (m * i + r) = m * (w i) + r`
(0-indexed counterpart of Lapid's `w̃(m*i - j) = m*w(i) - j`). -/
def liftPerm (m n : ℕ) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m * n)) :=
  match m with
  | 0 => 1
  | m' + 1 =>
      { toFun := fun a =>
          ⟨(m' + 1) * (w (qFin m' n a)).val + a.val % (m' + 1), by
            have hw := (w (qFin m' n a)).isLt
            have hrem : a.val % (m' + 1) < m' + 1 := Nat.mod_lt _ (Nat.succ_pos m')
            calc
              (m' + 1) * (w (qFin m' n a)).val + a.val % (m' + 1)
                  < (m' + 1) * (w (qFin m' n a)).val + (m' + 1) := Nat.add_lt_add_left hrem _
              _ = (m' + 1) * ((w (qFin m' n a)).val + 1) := by rw [Nat.mul_succ]
              _ ≤ (m' + 1) * n := Nat.mul_le_mul_left (m' + 1) hw⟩
        invFun := fun a =>
          ⟨(m' + 1) * (w.symm (qFin m' n a)).val + a.val % (m' + 1), by
            have hw := (w.symm (qFin m' n a)).isLt
            have hrem : a.val % (m' + 1) < m' + 1 := Nat.mod_lt _ (Nat.succ_pos m')
            calc
              (m' + 1) * (w.symm (qFin m' n a)).val + a.val % (m' + 1)
                  < (m' + 1) * (w.symm (qFin m' n a)).val + (m' + 1) := Nat.add_lt_add_left hrem _
              _ = (m' + 1) * ((w.symm (qFin m' n a)).val + 1) := by rw [Nat.mul_succ]
              _ ≤ (m' + 1) * n := Nat.mul_le_mul_left (m' + 1) hw⟩
        left_inv := fun a => by
          ext
          dsimp
          have hrem : a.val % (m' + 1) < m' + 1 := Nat.mod_lt _ (Nat.succ_pos m')
          have hdiv : ((m' + 1) * (w (qFin m' n a)).val + a.val % (m' + 1)) / (m' + 1) =
              (w (qFin m' n a)).val := by
            rw [Nat.mul_add_div (Nat.succ_pos m'), Nat.div_eq_of_lt hrem, Nat.add_zero]
          have hmod : ((m' + 1) * (w (qFin m' n a)).val + a.val % (m' + 1)) % (m' + 1) =
              a.val % (m' + 1) := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
          have hq : ∀ hlt,
              qFin m' n ⟨(m' + 1) * (w (qFin m' n a)).val + a.val % (m' + 1), hlt⟩ =
                w (qFin m' n a) := fun _ => Fin.ext hdiv
          rw [hq _, Equiv.symm_apply_apply, hmod]
          exact Nat.div_add_mod a.val (m' + 1)
        right_inv := fun a => by
          ext
          dsimp
          have hrem : a.val % (m' + 1) < m' + 1 := Nat.mod_lt _ (Nat.succ_pos m')
          have hdiv : ((m' + 1) * (w.symm (qFin m' n a)).val + a.val % (m' + 1)) / (m' + 1) =
              (w.symm (qFin m' n a)).val := by
            rw [Nat.mul_add_div (Nat.succ_pos m'), Nat.div_eq_of_lt hrem, Nat.add_zero]
          have hmod : ((m' + 1) * (w.symm (qFin m' n a)).val + a.val % (m' + 1)) % (m' + 1) =
              a.val % (m' + 1) := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
          have hq : ∀ hlt,
              qFin m' n ⟨(m' + 1) * (w.symm (qFin m' n a)).val + a.val % (m' + 1), hlt⟩ =
                w.symm (qFin m' n a) := fun _ => Fin.ext hdiv
          rw [hq _, Equiv.apply_symm_apply, hmod]
          exact Nat.div_add_mod a.val (m' + 1) }

/-- Parabolic subgroup `H ≃ (S_m)^n ≤ S_{m*n}` preserving each length-`m` block `a / m`. -/
def InBlockParabolic (m n : ℕ) (u : Equiv.Perm (Fin (m * n))) : Prop :=
  ∀ a : Fin (m * n), (u a).val / m = a.val / m

/-- Alternating Kazhdan-Lusztig sum `∑_{u ∈ H} sgn(u) * P_{x̃ * u, w̃}` in `ℤ[q]`. -/
noncomputable def lapidAlternatingSum (m n : ℕ) (x w : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  ∑ u ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m * n)))).filter (InBlockParabolic m n),
    Polynomial.C (Equiv.Perm.sign u : ℤ) * klPoly (liftPerm m n x * u) (liftPerm m n w)

/-- Expected degree shift `C(m, 2) * (ℓ(w) - ℓ(x))` in Lapid's normalization. -/
noncomputable def lapidShiftDeg (m : ℕ) {n : ℕ} (x w : Equiv.Perm (Fin n)) : ℕ :=
  Nat.choose m 2 * (coxLen w - coxLen x)

/-- Downward-shifted polynomial `P̃^{(m)}_{x, w}` whose coefficient at `k` is the coefficient
of `q^{k + shift}` in `lapidAlternatingSum`. -/
noncomputable def shiftDownPoly (P : Polynomial ℤ) (s : ℕ) : Polynomial ℤ :=
  Finset.sum (Finset.range (P.natDegree + 1)) fun k =>
    if s ≤ k then Polynomial.monomial (k - s) (P.coeff k) else 0

/-- Parabolic Kazhdan-Lusztig polynomial `P̃^{(m)}_{x, w}` after removing `q^{C(m,2)(ℓ(w)-ℓ(x))}`. -/
noncomputable def tildeParabolicKL (m n : ℕ) (x w : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  shiftDownPoly (lapidAlternatingSum m n x w) (lapidShiftDeg m x w)

/--
**Lapid Conjecture 1.1** (`arXiv:1705.06517`, Section 1):
For all `m, n ≥ 1` and all Bruhat-comparable `x ≤ w` in `S_n`:
1. `q^{C(m, 2) * (ℓ(w) - ℓ(x))}` divides `∑_{u ∈ H} sgn(u) * P_{x̃ * u, w̃}` in `ℤ[q]`;
2. `P̃^{(m)}_{x, w}(0) = 1`;
3. `P̃^{(m)}_{x, w} = P̃^{(m)}_{x * s, w}` for every simple reflection `s` of `S_n` with `w * s < w`;
4. `deg P̃^{(m)}_{x, w} = m * deg P_{x, w}` (and `P̃^{(m)}_{x, w} = 1 ↔ P_{x, w} = 1`).
-/
def LapidParabolicKLConjecture : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
    ∀ (x w : Equiv.Perm (Fin n)), bruhatLe x w →
      (∀ k < lapidShiftDeg m x w, (lapidAlternatingSum m n x w).coeff k = 0) ∧
      (lapidAlternatingSum m n x w).coeff (lapidShiftDeg m x w) = 1 ∧
      (∀ (i : ℕ) (hi : i + 1 < n),
        let s := simpleSwap i hi
        coxLen (w * s) < coxLen w →
        tildeParabolicKL m n x w = tildeParabolicKL m n (x * s) w) ∧
      ((tildeParabolicKL m n x w).natDegree = m * (klPoly x w).natDegree ∧
        (tildeParabolicKL m n x w = 1 ↔ klPoly x w = 1))

/-! ### Sanity Theorems -/

/-- Sanity check 1: Bruhat order via Ehresmann tableau criterion is reflexive. -/
theorem bruhatLe_refl {r : ℕ} (w : Equiv.Perm (Fin r)) : bruhatLe w w :=
  fun _ _ => le_rfl

/-- Sanity check 2: the identity permutation has Coxeter length `0`. -/
theorem coxLen_one (r : ℕ) : coxLen (1 : Equiv.Perm (Fin r)) = 0 := by
  rw [coxLen, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨h1, h2⟩
  exact (not_le_of_gt h2) (le_of_lt h1)

/-- Sanity check 3: `1` lies in the parabolic subgroup `InBlockParabolic m n` and lifts cleanly. -/
theorem inBlockParabolic_one (m n : ℕ) :
    InBlockParabolic m n (1 : Equiv.Perm (Fin (m * n))) :=
  fun _ => rfl

/-- Sanity check 4: ordinary Kazhdan-Lusztig polynomial `P_{1, 1} = 1`. -/
theorem klPoly_one_one (r : ℕ) :
    klPoly (1 : Equiv.Perm (Fin r)) (1 : Equiv.Perm (Fin r)) = 1 := by
  unfold klPoly
  simp [bruhatLe_refl, coxLen_one]

end DriveCurated.Batch184.FM564
