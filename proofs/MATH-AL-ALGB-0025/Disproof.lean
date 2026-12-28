import Boundless.Problems.Curated.ByottHolomorphRegular
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped commutatorElement

open Boundless.Problems.Curated.ByottHolomorphRegular

namespace BRW

variable {X : Type} [AddCommGroup X]

/-- A transitive group of affine permutations of `X`, with a transversal `t`. -/
structure Data (X : Type) [AddCommGroup X] where
  L : Subgroup (Equiv.Perm X)
  aff : ∀ g ∈ L, ∀ x y : X, g (x + y) = g x + g y - g 0
  t : X → Equiv.Perm X
  t_mem : ∀ x, t x ∈ L
  t_zero : t 0 = 1
  t_apply : ∀ x, t x 0 = x

variable (D : Data X)

/-- The stabiliser of `0` in `L`. -/
def Fsub : Subgroup (Equiv.Perm X) where
  carrier := {g | g ∈ D.L ∧ g 0 = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    exact ⟨D.L.mul_mem ha hb, by simp [Equiv.Perm.mul_apply, hb0, ha0]⟩
  one_mem' := ⟨D.L.one_mem, rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha0⟩
    refine ⟨D.L.inv_mem ha, ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact ha0.symm

abbrev FF := ↥(Fsub D)

def tauE (e : X) : MulAut (X → FF D) where
  toFun f := fun y => f (y - e)
  invFun f := fun y => f (y + e)
  left_inv f := by funext y; simp
  right_inv f := by funext y; simp
  map_mul' _ _ := rfl

def tau : Multiplicative X →* MulAut (X → FF D) where
  toFun e := tauE D (Multiplicative.toAdd e)
  map_one' := by
    ext f y
    simp [tauE]
  map_mul' e₁ e₂ := by
    ext f y
    simp [tauE, MulAut.mul_apply, sub_sub]

lemma tau_apply (e : Multiplicative X) (f : X → FF D) (y : X) :
    tau D e f y = f (y - Multiplicative.toAdd e) := rfl

/-- The soluble group `N = (X → F) ⋊ X`. -/
abbrev NN := (X → FF D) ⋊[tau D] Multiplicative X

lemma aff_sub {g : Equiv.Perm X} (hg : g ∈ D.L) (u v : X) : g (u - v) = g u - g v + g 0 := by
  have h := D.aff g hg (u - v) v
  rw [sub_add_cancel] at h
  rw [h]; abel

/-- Linear part of an affine permutation. -/
def rho (g : ↥D.L) : X ≃+ X where
  toFun := fun x => (g : Equiv.Perm X) x - (g : Equiv.Perm X) 0
  invFun := fun x => (g : Equiv.Perm X)⁻¹ (x + (g : Equiv.Perm X) 0)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  map_add' := by
    intro x y
    show _ - _ = (_ - _) + (_ - _)
    rw [D.aff g g.2]; abel

lemma rho_mul (g h : ↥D.L) (x : X) : rho D (g * h) x = rho D g (rho D h x) := by
  simp only [rho, Subgroup.coe_mul, Equiv.Perm.mul_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [aff_sub D g.2]; abel

lemma rho_one (x : X) : rho D 1 x = x := by simp [rho]

lemma rho_symm_mul (g h : ↥D.L) (x : X) :
    (rho D (g * h)).symm x = (rho D h).symm ((rho D g).symm x) := by
  apply (rho D (g * h)).injective
  rw [AddEquiv.apply_symm_apply, rho_mul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma rho_symm_one (x : X) : (rho D 1).symm x = x := by
  apply (rho D 1).injective
  rw [AddEquiv.apply_symm_apply, rho_one]

lemma rho_apply (g : ↥D.L) (x : X) : rho D g x = (g : Equiv.Perm X) x - (g : Equiv.Perm X) 0 := rfl

lemma rho_symm_apply (g : ↥D.L) (x : X) :
    (rho D g).symm x = (g : Equiv.Perm X)⁻¹ (x + (g : Equiv.Perm X) 0) := rfl

def fnE (g : ↥D.L) : (X → FF D) ≃* (X → FF D) where
  toFun f := fun y => f ((rho D g).symm y)
  invFun f := fun y => f (rho D g y)
  left_inv f := by funext y; simp
  right_inv f := by funext y; simp
  map_mul' _ _ := rfl

/-- The automorphism of `N` induced by `g ∈ L`. -/
def thetaE (g : ↥D.L) : MulAut (NN D) :=
  SemidirectProduct.congr (fnE D g) (AddEquiv.toMultiplicative (rho D g))
    (by
      intro e
      ext f y
      simp [tau_apply, fnE, map_sub])

lemma thetaE_left (g : ↥D.L) (n : NN D) (y : X) :
    (thetaE D g n).left y = n.left ((rho D g).symm y) := rfl

lemma thetaE_right (g : ↥D.L) (n : NN D) :
    (thetaE D g n).right = Multiplicative.ofAdd (rho D g (Multiplicative.toAdd n.right)) := rfl

def theta : ↥D.L →* MulAut (NN D) where
  toFun := thetaE D
  map_one' := by
    ext n y
    · simp [thetaE_left, rho_symm_one]
    · simp [thetaE_right, rho_one]
  map_mul' g h := by
    ext n y
    · simp [thetaE_left, MulAut.mul_apply, rho_symm_mul]
    · simp [thetaE_right, MulAut.mul_apply, rho_mul]

lemma theta_left (g : ↥D.L) (n : NN D) (y : X) :
    (theta D g n).left y = n.left ((rho D g).symm y) := rfl

lemma theta_right (g : ↥D.L) (n : NN D) :
    (theta D g n).right = Multiplicative.ofAdd (rho D g (Multiplicative.toAdd n.right)) := rfl

lemma inv_apply_self (g : ↥D.L) : (g : Equiv.Perm X)⁻¹ ((g : Equiv.Perm X) 0) = 0 := by simp

/-- `β_g(y) = t_y⁻¹ g t_{g⁻¹ y}`, an element of the stabiliser. -/
def beta (g : ↥D.L) (y : X) : FF D :=
  ⟨(D.t y)⁻¹ * (g : Equiv.Perm X) * D.t ((g : Equiv.Perm X)⁻¹ y),
    ⟨D.L.mul_mem (D.L.mul_mem (D.L.inv_mem (D.t_mem y)) g.2) (D.t_mem _), by
      have h1 : (g : Equiv.Perm X) ((g : Equiv.Perm X)⁻¹ y) = y := by simp
      simp only [Equiv.Perm.mul_apply, D.t_apply, h1]
      rw [Equiv.Perm.inv_eq_iff_eq, D.t_apply]⟩⟩

lemma beta_coe (g : ↥D.L) (y : X) :
    ((beta D g y : FF D) : Equiv.Perm X) =
      (D.t y)⁻¹ * (g : Equiv.Perm X) * D.t ((g : Equiv.Perm X)⁻¹ y) := rfl

/-- The cocycle `c_g = (β_g, g 0)`. -/
def cc (g : ↥D.L) : NN D := ⟨beta D g, Multiplicative.ofAdd ((g : Equiv.Perm X) 0)⟩

lemma rho_symm_sub (g : ↥D.L) (y : X) :
    (rho D g).symm (y - (g : Equiv.Perm X) 0) = (g : Equiv.Perm X)⁻¹ y := by
  rw [rho_symm_apply, sub_add_cancel]

lemma cc_mul (g h : ↥D.L) : cc D (g * h) = cc D g * theta D g (cc D h) := by
  refine SemidirectProduct.ext ?_ ?_
  · funext y
    apply Subtype.ext
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, Subgroup.coe_mul, tau_apply,
      theta_left]
    simp only [cc, toAdd_ofAdd, rho_symm_sub, beta_coe, Subgroup.coe_mul, mul_inv_rev,
      Equiv.Perm.mul_apply]
    group
  · simp only [cc, SemidirectProduct.mul_right, theta_right, toAdd_ofAdd, rho_apply,
      Subgroup.coe_mul, Equiv.Perm.mul_apply]
    rw [← ofAdd_add]; congr 1; abel

lemma cc_one : cc D 1 = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · funext y
    apply Subtype.ext
    simp [cc, beta_coe]
  · simp [cc]

/-- `H0 = {(f, 0) : f 0 = 1}`. -/
def H0 : Subgroup (NN D) where
  carrier := {n | n.right = 1 ∧ n.left 0 = 1}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨by simp [ha1, hb1], ?_⟩
    simp [SemidirectProduct.mul_left, ha1, ha2, hb2]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨by simp [ha1], ?_⟩
    simp [SemidirectProduct.inv_left, ha1, ha2]

lemma theta_mem (g : ↥D.L) {n : NN D} (hn : n ∈ H0 D) : theta D g n ∈ H0 D := by
  obtain ⟨h1, h2⟩ := hn
  refine ⟨?_, ?_⟩
  · rw [theta_right, h1]; simp
  · rw [theta_left]; simpa using h2

lemma theta_inv_apply (g : ↥D.L) (n : NN D) : theta D g⁻¹ (theta D g n) = n := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

lemma theta_apply_inv (g : ↥D.L) (n : NN D) : theta D g (theta D g⁻¹ n) = n := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

def thetaHE (g : ↥D.L) : MulAut ↥(H0 D) where
  toFun n := ⟨theta D g n, theta_mem D g n.2⟩
  invFun n := ⟨theta D g⁻¹ n, theta_mem D g⁻¹ n.2⟩
  left_inv n := Subtype.ext (theta_inv_apply D g n)
  right_inv n := Subtype.ext (theta_apply_inv D g n)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def thetaH : ↥D.L →* MulAut ↥(H0 D) where
  toFun := thetaHE D
  map_one' := by
    ext n : 2
    simp [thetaHE]
  map_mul' g h := by
    ext n : 2
    simp [thetaHE, MulAut.mul_apply]

lemma thetaH_coe (g : ↥D.L) (n : ↥(H0 D)) : ((thetaH D g n : ↥(H0 D)) : NN D) = theta D g n := rfl

/-- The group `G = H0 ⋊ L`. -/
abbrev GG := ↥(H0 D) ⋊[thetaH D] ↥D.L

/-- The embedding `G → Hol N`, `(u, g) ↦ (c_g u⁻¹, conj_u ∘ θ_g)`. -/
def Phi : GG D →* Hol (NN D) where
  toFun x := ⟨cc D x.right * (x.left : NN D)⁻¹, MulAut.conj (x.left : NN D) * theta D x.right⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ ?_
    · simp [cc_one]
    · simp
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ ?_
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
        thetaH_coe, cc_mul, MonoidHom.id_apply, MulAut.mul_apply, MulAut.conj_apply, map_mul,
        map_inv]
      group
    · ext z : 1
      simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, Subgroup.coe_mul,
        thetaH_coe, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]

lemma act_Phi (x : GG D) (z : NN D) :
    act (Phi D x) z = cc D x.right * theta D x.right z * (x.left : NN D)⁻¹ := by
  simp only [act, Phi, MonoidHom.coe_mk, OneHom.coe_mk, MulAut.mul_apply, MulAut.conj_apply]
  group

lemma act_mul' (h h' : Hol (NN D)) (z : NN D) : act (h * h') z = act h (act h' z) := by
  simp only [act, SemidirectProduct.mul_left, SemidirectProduct.mul_right, MonoidHom.id_apply,
    MulAut.mul_apply, map_mul, mul_assoc]

lemma orbit_eq (x : GG D) : act (Phi D x) 1 = cc D x.right * (x.left : NN D)⁻¹ := by
  rw [act_Phi, map_one, mul_one]

lemma key_right (g : ↥D.L) {u : NN D} (hu : u ∈ H0 D) :
    (cc D g * u⁻¹).right = Multiplicative.ofAdd ((g : Equiv.Perm X) 0) := by
  simp [cc, hu.1]

lemma key_left (g : ↥D.L) {u : NN D} (hu : u ∈ H0 D) :
    (((cc D g * u⁻¹).left ((g : Equiv.Perm X) 0) : FF D) : Equiv.Perm X) =
      (D.t ((g : Equiv.Perm X) 0))⁻¹ * (g : Equiv.Perm X) := by
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, tau_apply, cc, hu.1, hu.2,
    beta_coe, D.t_zero]

lemma orbit_injective : Function.Injective (fun x : GG D => act (Phi D x) 1) := by
  intro x y hxy'
  have hxy : cc D x.right * (x.left : NN D)⁻¹ = cc D y.right * (y.left : NN D)⁻¹ := by
    rw [← orbit_eq, ← orbit_eq]; exact hxy'
  have hr := congrArg SemidirectProduct.right hxy
  rw [key_right D _ x.left.2, key_right D _ y.left.2] at hr
  have h0 : (x.right : Equiv.Perm X) 0 = (y.right : Equiv.Perm X) 0 := by
    simpa using hr
  have hl := congrArg (fun n : NN D => ((n.left ((x.right : Equiv.Perm X) 0) : FF D) :
    Equiv.Perm X)) hxy
  rw [key_left D _ x.left.2] at hl
  rw [h0, key_left D _ y.left.2, ← h0] at hl
  have hg : x.right = y.right := Subtype.ext (mul_left_cancel hl)
  rw [hg] at hxy
  have hu : x.left = y.left := Subtype.ext (inv_injective (mul_left_cancel hxy))
  exact SemidirectProduct.ext hu hg

lemma orbit_surjective : Function.Surjective (fun x : GG D => act (Phi D x) 1) := by
  intro n
  set e := Multiplicative.toAdd n.right with he
  set s : FF D := n.left e with hs
  let g : ↥D.L := ⟨D.t e * (s : Equiv.Perm X), D.L.mul_mem (D.t_mem e) s.2.1⟩
  have hg0 : (g : Equiv.Perm X) 0 = e := by
    simp [g, Equiv.Perm.mul_apply, s.2.2, D.t_apply]
  have hbeta : beta D g e = s := by
    apply Subtype.ext
    have : (g : Equiv.Perm X)⁻¹ e = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, hg0]
    rw [beta_coe, this, D.t_zero, mul_one]
    simp [g]
  have hu : n⁻¹ * cc D g ∈ H0 D := by
    refine ⟨?_, ?_⟩
    · simp [cc, hg0, he]
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
        tau_apply, Pi.mul_apply, Pi.inv_apply, toAdd_inv, zero_sub, neg_neg, cc]
      rw [← he, hbeta, hs, inv_mul_cancel]
  refine ⟨⟨⟨_, hu⟩, g⟩, ?_⟩
  simp only [orbit_eq]
  group

lemma Phi_injective : Function.Injective (Phi D) := by
  intro x y h
  apply orbit_injective D
  simp only [h]

lemma regular : IsRegular (Phi D).range := by
  intro x y
  obtain ⟨a, rfl⟩ := orbit_surjective D x
  obtain ⟨b, rfl⟩ := orbit_surjective D y
  refine ⟨Phi D (b * a⁻¹), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rw [← act_mul', ← map_mul, inv_mul_cancel_right]
  · rintro h ⟨⟨p, rfl⟩, hp⟩
    rw [← act_mul', ← map_mul] at hp
    have := orbit_injective D hp
    rw [← this, mul_inv_cancel_right]

lemma pi_isSolvable (Y F : Type) [Group F] [hF : Group.IsSolvable F] :
    Group.IsSolvable (Y → F) := by
  obtain ⟨n, hn⟩ := hF
  refine ⟨⟨n, ?_⟩⟩
  rw [eq_bot_iff]
  intro f hf
  rw [Subgroup.mem_bot]
  funext x
  have h := Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : Y => F) x) n
    ⟨f, hf, rfl⟩
  rw [hn] at h
  exact Subgroup.mem_bot.mp h

lemma NN_isSolvable [Group.IsSolvable (FF D)] : Group.IsSolvable (NN D) := by
  have : Group.IsSolvable (X → FF D) := pi_isSolvable X (FF D)
  have : Group.IsSolvable (Multiplicative X) := Group.isSolvable_of_comm mul_comm
  exact Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    (by rw [← SemidirectProduct.range_inl_eq_ker_rightHom])

lemma NN_finite [Finite X] : Finite (NN D) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Finite (Multiplicative X) := Finite.of_equiv X Multiplicative.ofAdd
  exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- Main abstract result: such data refutes the formal `Goal`. -/
lemma not_goal [Finite X] (hF : Group.IsSolvable (FF D)) (hL : ¬ Group.IsSolvable ↥D.L) :
    ¬ Goal := by
  intro hG
  have := NN_finite D
  have hs := hG (NN D) (NN_isSolvable D) (Phi D).range (regular D)
  apply hL
  have : Group.IsSolvable (GG D) :=
    Group.isSolvable_of_isSolvable_injective (f := (Phi D).rangeRestrict)
      (by
        intro x y h
        apply Phi_injective D
        simpa using congrArg Subtype.val h)
  exact Group.isSolvable_of_isSolvable_injective (f := (SemidirectProduct.inr : ↥D.L →* GG D))
    SemidirectProduct.inr_injective



/-- The projective line over `F_7`; `none` is the point at infinity. -/
abbrev P1 : Type := Option (ZMod 7)


def vec3 (a b c : ZMod 2) : Fin 3 → ZMod 2 := fun i => if i = 0 then a else if i = 1 then b else c

def encF : P1 → (Fin 3 → ZMod 2)
  | none => vec3 0 0 0
  | some k =>
    if k = 0 then vec3 0 0 1 else if k = 1 then vec3 0 1 0 else if k = 2 then vec3 1 0 0
    else if k = 3 then vec3 0 1 1 else if k = 4 then vec3 1 1 0 else if k = 5 then vec3 1 1 1
    else vec3 1 0 1

def decF (v : Fin 3 → ZMod 2) : P1 :=
  if v 0 = 0 then
    (if v 1 = 0 then (if v 2 = 0 then none else some 0) else (if v 2 = 0 then some 1 else some 3))
  else
    (if v 1 = 0 then (if v 2 = 0 then some 2 else some 6) else (if v 2 = 0 then some 4 else some 5))

def enc : P1 ≃ (Fin 3 → ZMod 2) where
  toFun := encF
  invFun := decF
  left_inv := by decide
  right_inv := by decide

instance : AddCommGroup P1 := enc.addCommGroup

lemma zero_eq : @Eq P1 0 none := rfl

def br : P1 → P1 → ZMod 7
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some p, some q => p - q

/-- The harmonic relation (cross ratio `-1`, including degenerate quadruples). -/
def R (w x y z : P1) : Prop := br w y * br x z + br w z * br x y = 0

instance (w x y z : P1) : Decidable (R w x y z) := by unfold R; infer_instance

def aF : P1 → P1 := Option.map (fun x : ZMod 7 => x + 1)
def aI : P1 → P1 := Option.map (fun x : ZMod 7 => x - 1)

def aP : Equiv.Perm P1 where
  toFun := aF
  invFun := aI
  left_inv := by decide
  right_inv := by decide

def bF : P1 → P1
  | none => some 0
  | some k =>
    if k = 0 then none else if k = 1 then some 6 else if k = 2 then some 3
    else if k = 3 then some 2 else if k = 4 then some 5 else if k = 5 then some 4 else some 1

def bP : Equiv.Perm P1 where
  toFun := bF
  invFun := bF
  left_inv := by decide
  right_inv := by decide

lemma aP_aff : ∀ x y : P1, aP (x + y) = aP x + aP y - aP 0 := by decide
lemma bP_aff : ∀ x y : P1, bP (x + y) = bP x + bP y - bP 0 := by decide

lemma aP_R : ∀ w x y z : P1, R w x y z ↔ R (aP w) (aP x) (aP y) (aP z) := by decide
lemma bP_R : ∀ w x y z : P1, R w x y z ↔ R (bP w) (bP x) (bP y) (bP z) := by decide

lemma comm_a : aP = ⁅aP ^ 4 * bP, aP ^ 2 * bP * aP⁆ := by
  apply Equiv.ext; decide

lemma comm_b : bP = ⁅aP ^ 4 * bP * aP ^ 2, aP ^ 4 * bP * aP ^ 2 * bP⁆ := by
  apply Equiv.ext; decide

def tP : P1 → Equiv.Perm P1
  | none => 1
  | some k => aP ^ k.val * bP

lemma tP_apply : ∀ x : P1, tP x 0 = x := by decide


/-! Concrete data -/

/-- Affine permutations of an abelian group. -/
def AffSub (Y : Type) [AddCommGroup Y] : Subgroup (Equiv.Perm Y) where
  carrier := {g | ∀ x y : Y, g (x + y) = g x + g y - g 0}
  mul_mem' := by
    intro a b ha hb x y
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Equiv.Perm.mul_apply]
    have hs : ∀ u v : Y, a (u - v) = a u - a v + a 0 := by
      intro u v
      have h := ha (u - v) v
      rw [sub_add_cancel] at h
      rw [h]; abel
    rw [hb, hs, ha]; abel
  one_mem' := by intro x y; simp
  inv_mem' := by
    intro g hg x y
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hs : ∀ u v : Y, g (u - v) = g u - g v + g 0 := by
      intro u v
      have h := hg (u - v) v
      rw [sub_add_cancel] at h
      rw [h]; abel
    apply g.injective
    rw [hs, hg]
    simp

/-- Permutations of `P1` preserving the harmonic relation. -/
def MSub : Subgroup (Equiv.Perm P1) where
  carrier := {g | ∀ w x y z : P1, R w x y z ↔ R (g w) (g x) (g y) (g z)}
  mul_mem' := by
    intro a b ha hb w x y z
    exact (hb w x y z).trans (ha _ _ _ _)
  one_mem' := by intro w x y z; simp
  inv_mem' := by
    intro g hg w x y z
    have h := hg (g⁻¹ w) (g⁻¹ x) (g⁻¹ y) (g⁻¹ z)
    simp only [show ∀ u, g (g⁻¹ u) = u from fun u => by simp] at h
    exact h.symm

def LP : Subgroup (Equiv.Perm P1) := AffSub P1 ⊓ MSub

lemma aP_mem : aP ∈ LP := ⟨aP_aff, aP_R⟩
lemma bP_mem : bP ∈ LP := ⟨bP_aff, bP_R⟩

lemma tP_mem (x : P1) : tP x ∈ LP := by
  match x with
  | none => exact LP.one_mem
  | some k => exact LP.mul_mem (LP.pow_mem aP_mem _) bP_mem

def DP : Data P1 where
  L := LP
  aff := fun _ hg => hg.1
  t := tP
  t_mem := tP_mem
  t_zero := by rw [zero_eq]; rfl
  t_apply := tP_apply

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def fval (g : Equiv.Perm P1) (x : ZMod 7) : ZMod 7 := Option.getD (g (some x)) 0

lemma g_some {g : Equiv.Perm P1} (hg : g none = none) (x : ZMod 7) :
    g (some x) = some (fval g x) := by
  unfold fval
  cases h : (g (some x) : Option (ZMod 7)) with
  | none =>
    exfalso
    have := g.injective (h.trans hg.symm)
    exact Option.some_ne_none x this
  | some v => rfl

lemma R_mid (y z : ZMod 7) : R none (some (4 * (y + z))) (some y) (some z) := by
  have h7 : (7 : ZMod 7) = 0 := rfl
  simp only [R, br]
  linear_combination (y + z) * h7

lemma fval_add {g : Equiv.Perm P1} (hM : g ∈ MSub) (hg : g none = none) (y z : ZMod 7) :
    fval g y + fval g z = fval g (y + z) + fval g 0 := by
  have h1 := (hM _ _ _ _).mp (R_mid y z)
  have h2 := (hM _ _ _ _).mp (R_mid (y + z) 0)
  rw [hg, g_some hg, g_some hg, g_some hg] at h1 h2
  simp only [R, br, add_zero] at h1 h2
  linear_combination h2 - h1

lemma fval_eq {g : Equiv.Perm P1} (hM : g ∈ MSub) (hg : g none = none) (x : ZMod 7) :
    fval g x = fval g 0 + x * (fval g 1 - fval g 0) := by
  have hn : ∀ n : ℕ, fval g (n : ZMod 7) = fval g 0 + (n : ZMod 7) * (fval g 1 - fval g 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := fval_add hM hg (n : ZMod 7) 1
      push_cast
      linear_combination -this + ih
  have := hn x.val
  rwa [ZMod.natCast_zmod_val] at this

lemma F_mem {g : Equiv.Perm P1} (hg : g ∈ Fsub DP) : g ∈ MSub ∧ g none = none :=
  ⟨hg.1.2, hg.2⟩

def slope (g : Equiv.Perm P1) : ZMod 7 := fval g 1 - fval g 0

lemma slope_ne {g : Equiv.Perm P1} (hg : g none = none) : slope g ≠ 0 := by
  intro h
  have h1 : fval g 1 = fval g 0 := sub_eq_zero.mp h
  have h2 : g (some 1) = g (some 0) := by rw [g_some hg, g_some hg, h1]
  have h3 := g.injective h2
  exact absurd (Option.some.inj h3) (by decide)

lemma fval_mul {g h : Equiv.Perm P1} (hg : g none = none) (hh : h none = none) (x : ZMod 7) :
    fval (g * h) x = fval g (fval h x) := by
  have : (g * h) (some x) = some (fval g (fval h x)) := by
    rw [Equiv.Perm.mul_apply, g_some hh, g_some hg]
  unfold fval
  rw [this]
  rfl

def chi : FF DP →* (ZMod 7)ˣ where
  toFun g := Units.mk0 (slope (g : Equiv.Perm P1)) (slope_ne (F_mem g.2).2)
  map_one' := by
    ext
    simp [slope, fval]
  map_mul' g h := by
    ext
    have hg := F_mem g.2
    have hh := F_mem h.2
    simp only [Units.val_mk0, Units.val_mul, Subgroup.coe_mul, slope]
    rw [fval_mul hg.2 hh.2, fval_mul hg.2 hh.2, fval_eq hg.1 hg.2 (fval _ 1),
      fval_eq hg.1 hg.2 (fval _ 0)]
    ring

lemma ker_comm (a b : chi.ker) : a * b = b * a := by
  obtain ⟨⟨a, ha⟩, ha'⟩ := a
  obtain ⟨⟨b, hb⟩, hb'⟩ := b
  have hA := F_mem ha
  have hB := F_mem hb
  have sa : slope a = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.mp ha')
    simpa [chi] using this
  have sb : slope b = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.mp hb')
    simpa [chi] using this
  have fa : ∀ x, fval a x = fval a 0 + x := by
    intro x; rw [fval_eq hA.1 hA.2, show fval a 1 - fval a 0 = 1 from sa, mul_one]
  have fb : ∀ x, fval b x = fval b 0 + x := by
    intro x; rw [fval_eq hB.1 hB.2, show fval b 1 - fval b 0 = 1 from sb, mul_one]
  apply Subtype.ext; apply Subtype.ext
  simp only [Subgroup.coe_mul]
  ext x : 1
  cases x with
  | none => simp [Equiv.Perm.mul_apply, hA.2, hB.2]
  | some v =>
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, g_some hB.2 v, g_some hA.2 (fval b v),
      g_some hA.2 v, g_some hB.2 (fval a v)]
    rw [fa (fval b v), fb (fval a v), fa v, fb v]
    congr 1
    abel

lemma FF_solvable : Group.IsSolvable (FF DP) := by
  have : Group.IsSolvable chi.ker := Group.isSolvable_of_comm ker_comm
  have : Group.IsSolvable (ZMod 7)ˣ := Group.isSolvable_of_comm mul_comm
  exact Group.isSolvable_of_ker_le_range chi.ker.subtype chi (by simp)

lemma aP_ne_one : aP ≠ 1 := by
  intro h
  have : aP none = (1 : Equiv.Perm P1) none := by rw [h]
  have h2 : aP (some 0) = (1 : Equiv.Perm P1) (some 0) := by rw [h]
  exact absurd h2 (by decide)

lemma LP_not_solvable : ¬ Group.IsSolvable ↥LP := by
  intro hS
  let a' : ↥LP := ⟨aP, aP_mem⟩
  let b' : ↥LP := ⟨bP, bP_mem⟩
  let K : Subgroup ↥LP := Subgroup.closure {a', b'}
  have ha : a' ∈ K := Subgroup.subset_closure (by simp)
  have hb : b' ∈ K := Subgroup.subset_closure (by simp)
  have hK : K ≠ ⊥ := by
    intro h
    have : a' ∈ (⊥ : Subgroup ↥LP) := h ▸ ha
    rw [Subgroup.mem_bot] at this
    exact aP_ne_one (congrArg Subtype.val this)
  have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hK
  have hle : K ≤ ⁅K, K⁆ := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · have e : a' = ⁅a' ^ 4 * b', a' ^ 2 * b' * a'⁆ := by
        apply Subtype.ext
        simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
        have := comm_a
        rw [commutatorElement_def] at this
        exact this
      rw [e]
      exact Subgroup.commutator_mem_commutator
        (K.mul_mem (K.pow_mem ha _) hb) (K.mul_mem (K.mul_mem (K.pow_mem ha _) hb) ha)
    · have e : b' = ⁅a' ^ 4 * b' * a' ^ 2, a' ^ 4 * b' * a' ^ 2 * b'⁆ := by
        apply Subtype.ext
        simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
        have := comm_b
        rw [commutatorElement_def] at this
        exact this
      rw [e]
      exact Subgroup.commutator_mem_commutator
        (K.mul_mem (K.mul_mem (K.pow_mem ha _) hb) (K.pow_mem ha _))
        (K.mul_mem (K.mul_mem (K.mul_mem (K.pow_mem ha _) hb) (K.pow_mem ha _)) hb)
  exact absurd hle (not_le_of_gt hlt)

lemma refutation : ¬ Goal := not_goal DP FF_solvable LP_not_solvable

end BRW

theorem BR.solution : ¬ Boundless.Problems.Curated.ByottHolomorphRegular.Goal := BRW.refutation
