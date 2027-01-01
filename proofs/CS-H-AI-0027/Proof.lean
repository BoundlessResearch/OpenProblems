import Boundless.Problems.Curated.CS_H_AI_0027
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-H-AI-0027, upper bound.

namespace Shell
open Finset Matrix
variable {X : Type} [Fintype X]

theorem integerSolve (p : ℕ) [Fact p.Prime] (A : Matrix X X ℤ)
    (diag : ∀ x, (A x x : ZMod p) ≠ 0)
    (off : ∀ x y, x ≠ y → (A x y : ZMod p) = 0) (f : X → ℝ) :
    ∃ w : X → ℝ, ∀ x, ∑ y, (A x y : ℝ) * w y = f x := by
  classical
  let φ := Int.castRingHom (ZMod p)
  have eq : φ.mapMatrix A = Matrix.diagonal (fun x => (A x x : ZMod p)) := by
    ext i j
    rw [Matrix.diagonal_apply]
    change (A i j : ZMod p) = _
    split
    · subst j
      rfl
    · exact off i j (by assumption)
  have nz : A.det ≠ 0 := by
    intro bad
    have h := φ.map_det A
    rw [bad,map_zero,eq,Matrix.det_diagonal] at h
    exact (prod_ne_zero_iff.mpr (fun i _ => diag i)) h.symm
  let B := (Int.castRingHom ℝ).mapMatrix A
  have hb : B.det ≠ 0 := by
    unfold B
    rw [← RingHom.map_det]
    change (A.det : ℝ) ≠ 0
    exact_mod_cast nz
  refine ⟨B⁻¹.mulVec f, fun x => ?_⟩
  change (B.mulVec (B⁻¹.mulVec f)) x = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hb),
      Matrix.one_mulVec]

theorem interpolate (p : ℕ) [Fact p.Prime] (e : X → X → ℕ)
    (small : ∀ x y, x ≠ y → 0 < e x y ∧ e x y < p)
    (M : Matrix X X ℝ) (diag : ∀ x, M x x = 1)
    (off : ∀ x y, x ≠ y → M x y = 0 ∨ M x y = (p:ℝ) / (p + (e x y : ℝ)))
    (f : X → ℝ) : ∃ w : X → ℝ, ∀ x, ∑ y, M x y * w y = f x := by
  classical
  let D := fun y => ∏ i ∈ univ.erase y, ((p:ℤ) + (e i y : ℤ))
  let A : Matrix X X ℤ := Matrix.of fun x y =>
    if x = y then D y else if M x y = 0 then 0 else
      (p:ℤ) * ∏ i ∈ (univ.erase y).erase x, ((p:ℤ) + (e i y : ℤ))
  have da : ∀ y, (A y y : ZMod p) ≠ 0 := by
    intro y
    simp only [A,of_apply, ite_true,D,Int.cast_prod,Int.cast_add,Int.cast_natCast,
      ZMod.natCast_self,zero_add]
    apply prod_ne_zero_iff.mpr
    intro i hi
    have h := small i y (mem_erase.mp hi).1
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h.1 h.2
  have oa : ∀ x y, x ≠ y → (A x y : ZMod p) = 0 := by
    intro x y h
    simp only [A,of_apply, h, ite_false]
    split <;> simp
  obtain ⟨v,hv⟩ := integerSolve p A da oa f
  refine ⟨fun y => (D y : ℝ)*v y, fun x => ?_⟩
  rw [← hv x]
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc]
  congr 1
  by_cases h : x = y
  · subst x
    simp [A,diag]
  simp only [A,of_apply, h, ite_false]
  split
  · rename_i h0
    simp [h0]
  · rename_i hn
    rw [(off x y h).resolve_left hn]
    have hd : D y = (∏ i ∈ (univ.erase y).erase x, ((p:ℤ)+(e i y:ℤ))) *
        ((p:ℤ)+(e x y:ℤ)) :=
      (prod_erase_mul (univ.erase y) (fun i => ((p:ℤ)+(e i y:ℤ))) (by simp [h] : x ∈ univ.erase y)).symm
    rw [hd,Int.cast_mul,Int.cast_add,Int.cast_mul]
    push_cast
    have he := (small x y h).1
    field_simp
end Shell

namespace Shell
open Boundless.Curated.CS_H_AI_0027 Finset
noncomputable section
variable {n k : ℕ}
def bit (x c : Input n) (i : Fin n) : ℕ := if x i = c i then 0 else 1
def dist (x c : Input n) := ∑ i, bit x c i

theorem dist_le (x c : Input n) : dist x c ≤ n := by
  have h : ∀ i, bit x c i ≤ 1 := by intro i; unfold bit; split <;> omega
  simpa [dist] using (sum_le_sum (s := univ) (fun i _ => h i))

theorem single (x c : Input n) (i : Fin n) (h : x i ≠ c i)
    (g : ∀ j, j ≠ i → x j = c j) : dist x c = 1 := by
  unfold dist
  rw [sum_eq_single i]
  · simp [bit,h]
  · intro j _ hj; simp [bit,g j hj]
  · simp

theorem two (x y c : Input n) (i : Fin n) (h : x i ≠ c i)
    (hy : y i ≠ c i) (g : ∀ j, j ≠ i → y j = c j) (ne : x ≠ y) :
    2 ≤ dist x c := by
  have ex : ∃ j, j ≠ i ∧ x j ≠ c j := by
    by_contra! bad
    apply ne
    funext j
    by_cases hj : j = i
    · subst j; cases a : x i <;> cases b : y i <;> cases d : c i <;> simp_all
    · rw [bad j hj,g j hj]
  obtain ⟨j,hj,hc⟩ := ex
  have l : ∑ t ∈ ({i,j} : Finset (Fin n)), bit x c t ≤ dist x c :=
    sum_le_sum_of_subset (subset_univ _)
  simpa [bit,hj.symm,h,hc] using l

def mass (a : ℝ) (c : Input n) (i : Fin n) (b : Bool) :=
  a + if b = c i then 0 else 1

theorem pos (a : ℝ) (ha : 0 < a) (c : Input n) (i : Fin n) (b : Bool) :
    0 < mass a c i b := by unfold mass; split <;> linarith

def build (a : ℝ) (ha : 0 < a) (p : ℕ) (C : Fin k → Input n)
    (H : Input n → Fin k) (I : Input n → Fin n) (w : Input n → ℝ)
    (j : Fin k) : Head n where
  queryMass := a
  queryValue := 0
  mass := mass a (C j)
  value i b := (∑ y, if H y = j ∧ I y = i ∧ b ≠ C j i then (p:ℝ)*w y else 0) /
    mass a (C j) i b
  queryPos := ha
  tokenPos := pos a ha (C j)

theorem output (a : ℝ) (ha : 0 < a) (p : ℕ) (C : Fin k → Input n)
    (H : Input n → Fin k) (I : Input n → Fin n) (w : Input n → ℝ) (x : Input n) :
    ∑ j, gap (build a ha p C H I w j) x =
    ∑ y, (if x (I y) ≠ C (H y) (I y) then
      (p:ℝ) / (a*(n+1)+dist x (C (H y))) else 0) * w y := by
  have eq (j : Fin k) : gap (build a ha p C H I w j) x =
      ∑ y, (if H y = j ∧ x (I y) ≠ C j (I y) then (p:ℝ)*w y else 0) /
        (a*(n+1)+dist x (C j)) := by
    have den : a + ∑ i, mass a (C j) i (x i) = a*(n+1)+dist x (C j) := by
      simp [mass,dist,bit,sum_add_distrib]
      ring
    simp only [gap,build,mul_zero,zero_add,den]
    simp_rw [mul_div_cancel₀ _ (pos a ha (C j) _ _).ne']
    rw [sum_comm]
    simp_rw [div_eq_mul_inv]
    rw [sum_mul]
    apply sum_congr rfl
    intro y _
    rw [sum_eq_single (I y)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (H y)]
  · simp only [true_and]
    split <;> ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem universalOfCover (C : Fin k → Input n)
    (hc : ∀ y : Input n, ∃ j i, y i ≠ C j i ∧ ∀ t, t ≠ i → y t = C j t) :
    Universal n k := by
  classical
  choose H I hi ho using hc
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (n+2)
  let _ : Fact p.Prime := ⟨prime⟩
  let a : ℝ := ((p:ℝ)-1)/(n+1)
  have hp' : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have ha : 0<a := by unfold a; positivity
  have hden : a*(n+1) = (p:ℝ)-1 := div_mul_cancel₀ _ (by positivity)
  let e := fun x y => max 1 (dist x (C (H y))-1)
  let M : Matrix (Input n) (Input n) ℝ := Matrix.of fun x y =>
    if x (I y) ≠ C (H y) (I y) then (p:ℝ)/(a*(n+1)+dist x (C (H y))) else 0
  have small : ∀ x y, x ≠ y → 0 < e x y ∧ e x y < p := by
    intro x y _
    have := dist_le x (C (H y))
    unfold e
    omega
  have diag : ∀ x, M x x = 1 := by
    intro x
    simp only [M,Matrix.of_apply,ite_eq_left (hi x),single x _ _ (hi x) (ho x),hden,
      Nat.cast_one,sub_add_cancel]
    exact div_self (by positivity)
  have off : ∀ x y, x ≠ y → M x y = 0 ∨ M x y = (p:ℝ)/(p+(e x y:ℝ)) := by
    intro x y ne
    simp only [M,Matrix.of_apply]
    split
    · rename_i h
      right
      have ht := two x y _ _ h (hi y) (ho y) ne
      have hx : e x y + 1 = dist x (C (H y)) := by unfold e; omega
      rw [hden,← hx,Nat.cast_add,Nat.cast_one]
      ring
    · exact Or.inl rfl
  intro f
  obtain ⟨w,hw⟩ := interpolate p e small M diag off (fun x => if f x then -1 else 1)
  refine ⟨build a ha p C H I w,fun x => ?_⟩
  rw [output]
  change f x = true ↔ ∑ y, M x y * w y < 0
  rw [hw]
  cases f x <;> norm_num
end
end Shell
namespace Shell
open Boundless.Curated.CS_H_AI_0027 Finset
abbrev Label (r : ℕ) := Fin r → ZMod 2
variable {n r : ℕ}

def toggle (x : Input n) (i : Fin n) : Input n :=
  fun j => if j = i then !(x j) else x j

theorem twice (x : Input n) (i : Fin n) : toggle (toggle x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [toggle,h]

def syndrome (a : Label r ↪ Fin n) (x : Input n) : Label r :=
  ∑ t : Label r, if x (a t) then t else 0

theorem toggled (a : Label r ↪ Fin n) (x : Input n) (u : Label r) :
    syndrome a (toggle x (a u)) = syndrome a x + u := by
  unfold syndrome
  rw [← add_sum_erase _ _ (mem_univ u),← add_sum_erase _ (fun t => if x (a t) then t else 0) (mem_univ u)]
  have eq : ∑ t ∈ univ.erase u, (if toggle x (a u) (a t) then t else 0) =
      ∑ t ∈ univ.erase u, (if x (a t) then t else 0) := by
    apply sum_congr rfl
    intro t ht
    have h : a t ≠ a u := fun e => (mem_erase.mp ht).1 (a.injective e)
    simp [toggle,h]
  rw [eq,add_right_comm]
  congr 1
  have h2 : u+u=0 := by
    funext i
    change u i + u i = 0
    rw [← two_mul]
    have hh : (2 : ZMod 2) = 0 := by decide
    rw [hh,zero_mul]
  cases h : x (a u) <;> simp [toggle,h,h2]

theorem upper : Upper := by
  classical
  refine ⟨2,1,by decide,by decide,?_⟩
  intro n hn
  let r := n.log2
  have card : Fintype.card (Label r) = 2^r := by
    simp [Label,ZMod.card]
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Label r) ≤ Fintype.card (Fin n) by
      rw [card,Fintype.card_fin]; exact Nat.log2_self_le (by omega))
  let Z := {x : Input n // syndrome a x = 0}
  let k := Fintype.card Z
  let b := Fintype.equivFin Z
  let C : Fin k → Input n := fun j => (b.symm j).val
  have twoZero (u : Label r) : u + u = 0 := by
    funext i
    change u i + u i = 0
    rw [← two_mul]
    have hh : (2 : ZMod 2) = 0 := by decide
    rw [hh,zero_mul]
  refine ⟨k, universalOfCover C ?_,?_⟩
  · intro y
    let i := a (syndrome a y)
    let z : Z := ⟨toggle y i,by unfold i;rw [toggled,twoZero]⟩
    have hz : C (b z) = toggle y i := by simp [C,z]
    refine ⟨b z,i,?_,?_⟩
    · rw [hz]; simp [toggle]
    · intro t ht
      rw [hz];simp [toggle,ht]
  · let map : Label r × Z → Input n := fun p => toggle p.2.val (a p.1)
    have recover (u : Label r) (z : Z) : syndrome a (map (u,z)) = u := by
      simp [map,toggled,z.property]
    have inj : Function.Injective map := by
      rintro ⟨u,z⟩ ⟨v,w⟩ h
      have eq := congrArg (syndrome a) h
      rw [recover,recover] at eq
      subst v
      have g := congrArg (fun x => toggle x (a u)) h
      change toggle (toggle z.val (a u)) (a u) = toggle (toggle w.val (a u)) (a u) at g
      rw [twice,twice] at g
      rw [show z = w from Subtype.ext g]
    have bound := Fintype.card_le_of_injective map inj
    rw [Fintype.card_prod,card] at bound
    have h : 2^r*k ≤ 2^n := by simpa [Input,Fintype.card_fun,k] using bound
    have le : n ≤ 2*2^r := by
      rw [mul_comm,← pow_succ]
      exact Nat.lt_log2_self.le
    calc
      _ ≤ 2*2^r*k := Nat.mul_le_mul_right k le
      _ ≤ _ := by rw [mul_assoc];exact Nat.mul_le_mul_left 2 h
end Shell
