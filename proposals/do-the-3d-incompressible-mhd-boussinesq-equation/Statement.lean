import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

/-!
# Global classical regularity for the 3D incompressible MHD–Boussinesq equations (large data)

Source: arXiv:2612.05550v1 (Dec 2026), Section 1: "In three dimensions, local well-posedness for
strong solutions is likewise well known [49], whereas global regularity for arbitrary large initial
data remains an outstanding open problem."

System. On `[0,T] × ℝ³` the velocity `u`, magnetic field `b` (both `ℝ³`-valued), temperature `θ`
and pressure `P` solve, with viscosity `ν>0`, magnetic diffusivity `η>0`, thermal diffusivity
`κ>0`, gravity `g>0`:

  `∂ₜu + (u·∇)u − ν Δu + ∇P = (b·∇)b + g θ e₃`
  `∂ₜb + (u·∇)b − η Δb      = (b·∇)u`
  `∂ₜθ + (u·∇)θ − κ Δθ      = 0`
  `div u = 0`,  `div b = 0`.

`Goal` is the global-regularity statement: for every choice of positive parameters and every smooth,
compactly supported, divergence-free initial datum `(u₀,b₀,θ₀)` — of arbitrary size — and every
time horizon `T>0`, a classical solution exists on `[0,T] × ℝ³` attaining that datum.

Modelling choices.
* **Genuine C² spatial regularity.** Each scalar field carries explicit time-, first-spatial- and
  second-spatial-derivative functions tied down by `HasDerivAt` (`dxx j` is the spatial derivative of
  `dx j`, itself the spatial derivative of the field). A bare `deriv`/`deriv (deriv …)` returns junk
  `0` on spatially non-differentiable fields, which would annihilate `div`, the advection and the
  Laplacian and collapse the PDEs to ODEs; forcing `HasDerivAt` makes diffusion a real second
  derivative. The same explicit-first-derivative, `HasDerivAt`-pinned device is used for the
  divergence-free constraint on the initial data.
* **Regularity as smoothness, not a pointwise bound.** "Global regularity" is encoded as the
  *existence of a classical (C²-in-space, C¹-in-time) solution on every `[0,T]`*, i.e. the solution
  never loses smoothness in finite time. No weaker surrogate such as a pointwise `|field| ≤ M` bound
  is used.
* The buoyancy forcing `g θ e₃` acts on the third (`k = 2`) velocity component only.
-/

open scoped BigOperators

namespace Boundless.Problems.Curated.MHDBoussinesqGlobalRegularity3D

/-- A point `x = (x₀,x₁,x₂) ∈ ℝ³`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- A space-time scalar field `val(t,x)` equipped with explicit genuine derivatives: time derivative
`dt`, first spatial derivatives `dx j` and second spatial derivatives `dxx j` along each axis `j`. -/
structure ScalarField where
  val : ℝ → Vec3 → ℝ
  dt  : ℝ → Vec3 → ℝ
  dx  : Fin 3 → ℝ → Vec3 → ℝ
  dxx : Fin 3 → ℝ → Vec3 → ℝ

/-- `f` is `C¹` in time and `C²` in space on the strip `[0,T]`: the stored derivative fields really
are the derivatives, witnessed by `HasDerivAt` (and `dxx j` is the spatial derivative of `dx j`). -/
def IsC2OnStrip (T : ℝ) (f : ScalarField) : Prop :=
  ∀ (t : ℝ) (x : Vec3), 0 ≤ t → t ≤ T →
    HasDerivAt (fun τ => f.val τ x) (f.dt t x) t ∧
    (∀ j : Fin 3, HasDerivAt (fun s => f.val t (Function.update x j s)) (f.dx j t x) (x j)) ∧
    (∀ j : Fin 3, HasDerivAt (fun s => f.dx j t (Function.update x j s)) (f.dxx j t x) (x j))

/-- Spatial Laplacian `Δf = Σⱼ ∂ⱼ²f`, read off the genuine second-derivative fields. -/
def lap (f : ScalarField) (t : ℝ) (x : Vec3) : ℝ := ∑ j : Fin 3, f.dxx j t x

/-- Advection `(v·∇)f = Σⱼ vⱼ ∂ⱼf` by a vector field `v` (its three components). -/
def adv (v : Fin 3 → ScalarField) (f : ScalarField) (t : ℝ) (x : Vec3) : ℝ :=
  ∑ j : Fin 3, (v j).val t x * f.dx j t x

/-- Divergence `div v = Σⱼ ∂ⱼ vⱼ` of a vector field. -/
def divg (v : Fin 3 → ScalarField) (t : ℝ) (x : Vec3) : ℝ := ∑ j : Fin 3, (v j).dx j t x

/-- Positive physical parameters: viscosity, magnetic diffusivity, thermal diffusivity, gravity. -/
structure Params where
  nu : ℝ
  eta : ℝ
  kappa : ℝ
  grav : ℝ
  nu_pos : 0 < nu
  eta_pos : 0 < eta
  kappa_pos : 0 < kappa
  grav_pos : 0 < grav

/-- A classical state: velocity `u`, magnetic field `b` (three scalar components each), temperature
`theta` and pressure `press`. -/
structure State where
  u : Fin 3 → ScalarField
  b : Fin 3 → ScalarField
  theta : ScalarField
  press : ScalarField

/-- `st` is a classical solution of the 3D incompressible MHD–Boussinesq system on `[0,T] × ℝ³`:
every field is `C²` in space / `C¹` in time, the flow and magnetic field are divergence free, and
the momentum, induction and temperature equations hold pointwise. -/
def IsSolution (p : Params) (T : ℝ) (st : State) : Prop :=
  (∀ k : Fin 3, IsC2OnStrip T (st.u k)) ∧
  (∀ k : Fin 3, IsC2OnStrip T (st.b k)) ∧
  IsC2OnStrip T st.theta ∧
  IsC2OnStrip T st.press ∧
  ∀ (t : ℝ) (x : Vec3), 0 ≤ t → t ≤ T →
    divg st.u t x = 0 ∧
    divg st.b t x = 0 ∧
    (∀ k : Fin 3,
      (st.u k).dt t x + adv st.u (st.u k) t x - p.nu * lap (st.u k) t x + st.press.dx k t x
        = adv st.b (st.b k) t x + (if k = (2 : Fin 3) then p.grav * st.theta.val t x else 0)) ∧
    (∀ k : Fin 3,
      (st.b k).dt t x + adv st.u (st.b k) t x - p.eta * lap (st.b k) t x
        = adv st.b (st.u k) t x) ∧
    (st.theta.dt t x + adv st.u st.theta t x - p.kappa * lap st.theta t x = 0)

/-- A vector initial datum (three components `comp k`) together with explicit first spatial
derivatives `dcomp j k = ∂ⱼ(comp k)`. -/
structure VecData where
  comp : Fin 3 → Vec3 → ℝ
  dcomp : Fin 3 → Fin 3 → Vec3 → ℝ

/-- The datum is smooth (its first spatial derivatives are genuine, via `HasDerivAt`) and
divergence free (`Σⱼ ∂ⱼ(comp j) = 0`). -/
def VecData.IsSmoothDivFree (F : VecData) : Prop :=
  (∀ (k j : Fin 3) (x : Vec3),
      HasDerivAt (fun s => F.comp k (Function.update x j s)) (F.dcomp j k x) (x j)) ∧
  (∀ x : Vec3, ∑ j : Fin 3, F.dcomp j j x = 0)

/-- The datum is compactly supported: it vanishes outside a ball of some radius `R`. -/
def VecData.CompactSupport (F : VecData) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (k : Fin 3) (x : Vec3), R ^ 2 < (∑ i : Fin 3, (x i) ^ 2) → F.comp k x = 0

/-- Compact support for the (scalar) temperature datum. -/
def CompactSupportScalar (θ₀ : Vec3 → ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : Vec3, R ^ 2 < (∑ i : Fin 3, (x i) ^ 2) → θ₀ x = 0

/-- **Global classical regularity for 3D incompressible MHD–Boussinesq (open).** For every choice of
positive parameters, every smooth compactly supported divergence-free velocity and magnetic data
`u₀,b₀` and compactly supported temperature datum `θ₀` — of arbitrary size — and every `T>0`, there
is a classical solution on `[0,T] × ℝ³` with that initial datum. (Smoothness of the solution for all
`T` is the global-regularity statement.) -/
def Goal : Prop :=
  ∀ (p : Params) (u₀ b₀ : VecData) (θ₀ : Vec3 → ℝ),
    u₀.IsSmoothDivFree → u₀.CompactSupport →
    b₀.IsSmoothDivFree → b₀.CompactSupport →
    CompactSupportScalar θ₀ →
    ∀ (T : ℝ), 0 < T →
      ∃ st : State,
        IsSolution p T st ∧
        (∀ (k : Fin 3) (x : Vec3),
          (st.u k).val 0 x = u₀.comp k x ∧ (st.b k).val 0 x = b₀.comp k x) ∧
        (∀ x : Vec3, st.theta.val 0 x = θ₀ x)

end Boundless.Problems.Curated.MHDBoussinesqGlobalRegularity3D
