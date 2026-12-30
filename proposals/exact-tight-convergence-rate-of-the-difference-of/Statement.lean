import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DB1010 — Exact Tight Convergence Rate of DCA in the Nonconvex-Nonconcave Regime

Source: Teodor Rotaru, Panagiotis Patrinos, and François Glineur (2025),
"Tight Convergence Rates in Gradient Mapping for the Difference-of-Convex Algorithm"
(`arXiv:2506.01791v2`), Section 3.2, Conjecture 1, Equation (9).

Verbatim quote (`ms.tex`, Section 3.2, `conjecture:Regimes_p5_above_thr`):
  "For the domain of regime $p_5$ fulfilling the condition $L_2 + \mu_2 > 0$ we conjecture
  the exact behavior in Conjecture 1."
  "Let $f_1 \in \mathcal{F}_{\mu_1,L_1}$ and $f_2 \in \mathcal{F}_{\mu_2,L_2}$, with
  $\mu_1 \geq 0$ and $\mu_1 + \mu_2 > 0$. Consider $N+1 \geq 2$ iterations of DCA starting
  from $x^0$. If $\mu_2 < 0 < \mu_1 < L_2$, thus $F$ is nonconvex-nonconcave, then:
  $\frac{\mu_1}{2} \min_{0\leq k \leq N} \{\|x^k - x^{k+1}\|^2\} \leq
  \frac{F(x^0)-F(x^{N+1})}{1 + \frac{\mu_2}{\mu_1} + \min \{ P_N( \frac{L_2}{\mu_1}, \frac{\mu_2}{\mu_1} ) , E_N(\frac{\mu_2}{\mu_1}) \}}$."

Formalization notes:
  - Uses standard Mathlib `ℝ` directly (`Fin d → ℝ`), removing the free `OrderedFieldWithMax`
    model parameter from Batch 240 `Domain5_DatabasesDMIR.lean`.
  - Fixes two formalization bugs in the batch draft: (1) passes `rM := mu2 / mu1` (signed,
    negative) rather than `-mu2 / mu1` into `dcaE` and `dcaP`; (2) removes the spurious
    `1 / rL` inside the denominator `min` so the denominator matches Equation (9) exactly;
    and (3) includes the domain assumption `0 < L2 + mu2` stated at the start of Section 3.2.
  - Because Section 3.2 notes Equation (9) is independent of `L1` and holds even for
    nonsmooth `f1` (`L1 = ∞`), `f1` is modeled as a finite `mu1`-strongly convex function on
    `ℝ^d` (`StrongConvexFunc d mu1`), which subsumes all `F_{mu1, L1}` with `L1 ∈ (mu1, ∞]`.
  - Sanity witness `db1010_sanity_witness` checks `dcaE 0 z = 0` and verifies Equation (9) on
    a 1D `(N = 1)` nonconvex-nonconcave DCA splitting `(f1(x) = x², f2(x) = -x²/2)` with
    `μ₁ = 2, μ₂ = -1, L₂ = 4`.
-/

namespace DriveCurated.Batch240.DB1010

/-- Euclidean inner product on `ℝ^d`. -/
def dotR : (d : Nat) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
  | 0, _, _ => 0
  | _ + 1, x, y => x 0 * y 0 + dotR _ (fun i => x i.succ) (fun i => y i.succ)

private lemma dotR_one (x y : Fin 1 → ℝ) : dotR 1 x y = x 0 * y 0 := by
  change x 0 * y 0 + 0 = x 0 * y 0
  ring

/-- Squared Euclidean norm `‖x‖²` on `ℝ^d`. -/
def normSqR (d : Nat) (x : Fin d → ℝ) : ℝ :=
  dotR d x x

/-- Vector difference `x - y` on `ℝ^d`. -/
def vecSubR {d : Nat} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i - y i

/-- Scalar multiplication `c • x` on `ℝ^d`. -/
def vecScaleR {d : Nat} (c : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => c * x i

/-- Convexity of a function `f : ℝ^d → ℝ` via the midpoint-interpolation inequality. -/
def ConvexOnR (d : Nat) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x y : Fin d → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
    f (fun i => (1 - t) * x i + t * y i) ≤ (1 - t) * f x + t * f y

/-- Function `f1 ∈ F_{μ, ∞}` (`μ`-strongly convex on `ℝ^d`) equipped with its subdifferential. -/
structure StrongConvexFunc (d : Nat) (mu : ℝ) where
  val : (Fin d → ℝ) → ℝ
  subgrad : (Fin d → ℝ) → (Fin d → ℝ) → Prop
  convex_shift : ConvexOnR d (fun x => val x - (mu / 2) * normSqR d x)
  subgrad_spec : ∀ x y g, subgrad x g →
    (mu / 2) * normSqR d (vecSubR y x) ≤ (val y - val x) - dotR d g (vecSubR y x)

/-- Function `f2 ∈ F_{μ, L}` (`-∞ < μ < L < ∞`, weakly convex and `L`-smooth) characterized by
`μ`-convexity, `(L)`-concavity of `L/2 ‖·‖² - f`, and the exact PEP interpolation inequality. -/
structure CurvatureFunc (d : Nat) (mu L : ℝ) where
  val : (Fin d → ℝ) → ℝ
  subgrad : (Fin d → ℝ) → (Fin d → ℝ) → Prop
  convex_lower : ConvexOnR d (fun x => val x - (mu / 2) * normSqR d x)
  convex_upper : ConvexOnR d (fun x => (L / 2) * normSqR d x - val x)
  interp : ∀ x y gx gy, subgrad x gx → subgrad y gy →
    let dx := vecSubR x y
    let dg := vecSubR gx gy
    let lhs := (val x - val y) - dotR d gy dx
    let term1 := normSqR d (vecSubR dg (vecScaleR mu dx)) / (2 * (L - mu))
    let term2 := (mu / 2) * normSqR d dx
    term1 + term2 ≤ lhs

/-- Auxiliary function `E_k(z) = ∑_{j=1}^{2k} z^{-j}` from Rotaru–Patrinos–Glineur
(`arXiv:2506.01791v2`, Section 3). -/
noncomputable def dcaE : Nat → ℝ → ℝ
  | 0, _ => 0
  | k + 1, z => dcaE k z + (1 / z) ^ (2 * k + 1) + (1 / z) ^ (2 * k + 2)

/-- Auxiliary non-negative excess sum `∑_{k=0}^{N} [E_k(η) - E_k(ρ)]_+`. -/
noncomputable def dcaSumPos : Nat → ℝ → ℝ → ℝ
  | 0, eta, rho => max 0 (dcaE 0 eta - dcaE 0 rho)
  | k + 1, eta, rho => dcaSumPos k eta rho + max 0 (dcaE (k + 1) eta - dcaE (k + 1) rho)

/-- Auxiliary function `P_N(η, ρ)` from Equation (9) of `arXiv:2506.01791v2`:
`((1 + η)(1 + ρ)/(η + ρ)) * (N + ((1 - η)(1 - ρ)/(η - ρ)) * ∑_{k=0}^N [E_k(η) - E_k(ρ)]_+)`. -/
noncomputable def dcaP (N : Nat) (eta rho : ℝ) : ℝ :=
  let pref := ((1 + eta) * (1 + rho) / (eta + rho)) * (N : ℝ)
  let coeff := ((1 + eta) * (1 + rho) / (eta + rho)) * ((1 - eta) * (1 - rho) / (eta - rho))
  pref + coeff * dcaSumPos N eta rho

/-- A valid `(N + 1)`-step DCA trajectory `x^0, ..., x^{N+1}` satisfying `g^k ∈ ∂f2(x^k)` and
`g^k ∈ ∂f1(x^{k+1})` for each `0 ≤ k ≤ N`. -/
structure DCATrajectory (d N : Nat) (mu1 mu2 L2 : ℝ)
    (f1 : StrongConvexFunc d mu1) (f2 : CurvatureFunc d mu2 L2) where
  x : Fin (N + 2) → (Fin d → ℝ)
  g : Fin (N + 1) → (Fin d → ℝ)
  step_valid : ∀ k : Fin (N + 1),
    f2.subgrad (x ⟨k.val, by omega⟩) (g k) ∧
    f1.subgrad (x ⟨k.val + 1, by omega⟩) (g k)

/--
**Open Problem (`arXiv:2506.01791v2`, Section 3.2, Conjecture 1, Equation (9)):**
For every nonconvex-nonconcave DCA splitting `F = f1 - f2` with `f1 ∈ F_{μ1, ∞}`,
`f2 ∈ F_{μ2, L2}`, `μ2 < 0 < μ1 < L2`, `μ1 + μ2 > 0`, `L2 + μ2 > 0`, and `N + 1 ≥ 2` steps,
the minimum squared step norm satisfies Equation (9).
-/
def DCANonconvexExactRateConjecture : Prop :=
  ∀ (d N : Nat), 1 ≤ d → 1 ≤ N →
    ∀ (mu1 mu2 L2 : ℝ),
      mu2 < 0 → 0 < mu1 → mu1 < L2 → 0 < mu1 + mu2 → 0 < L2 + mu2 →
      ∀ (f1 : StrongConvexFunc d mu1) (f2 : CurvatureFunc d mu2 L2)
        (traj : DCATrajectory d N mu1 mu2 L2 f1 f2),
        let x0 := traj.x ⟨0, by omega⟩
        let xN1 := traj.x ⟨N + 1, by omega⟩
        let F0 := f1.val x0 - f2.val x0
        let FN := f1.val xN1 - f2.val xN1
        let rL := L2 / mu1
        let rM := mu2 / mu1
        let denom := 1 + rM + min (dcaP N rL rM) (dcaE N rM)
        let rhs := (F0 - FN) / denom
        ∃ k : Fin (N + 1),
          (mu1 / 2) * normSqR d (vecSubR (traj.x ⟨k.val, by omega⟩) (traj.x ⟨k.val + 1, by omega⟩)) ≤ rhs

private def wF1 : StrongConvexFunc 1 2 where
  val x := (x 0) ^ 2
  subgrad x g := g 0 = 2 * x 0
  convex_shift := by
    intro x y t _ _
    simp only [normSqR, dotR_one]
    linarith [show (x 0 ^ 2 - 2 / 2 * (x 0 * x 0)) = 0 by ring,
      show (y 0 ^ 2 - 2 / 2 * (y 0 * y 0)) = 0 by ring,
      show (((1 - t) * x 0 + t * y 0) ^ 2 - 2 / 2 * (((1 - t) * x 0 + t * y 0) * ((1 - t) * x 0 + t * y 0))) = 0 by ring]
  subgrad_spec := by
    intro x y g hg
    simp only [normSqR, dotR_one, vecSubR]
    rw [hg]
    linarith [show (2 / 2 : ℝ) * ((y 0 - x 0) * (y 0 - x 0)) = (y 0 ^ 2 - x 0 ^ 2) - 2 * x 0 * (y 0 - x 0) by ring]

private noncomputable def wF2 : CurvatureFunc 1 (-1) 4 where
  val x := -(1 / 2) * (x 0) ^ 2
  subgrad x g := g 0 = -(x 0)
  convex_lower := by
    intro x y t _ _
    simp only [normSqR, dotR_one]
    linarith [show (-(1 / 2 : ℝ) * x 0 ^ 2 - (-1) / 2 * (x 0 * x 0)) = 0 by ring,
      show (-(1 / 2 : ℝ) * y 0 ^ 2 - (-1) / 2 * (y 0 * y 0)) = 0 by ring,
      show (-(1 / 2 : ℝ) * ((1 - t) * x 0 + t * y 0) ^ 2 - (-1) / 2 * (((1 - t) * x 0 + t * y 0) * ((1 - t) * x 0 + t * y 0))) = 0 by ring]
  convex_upper := by
    intro x y t ht0 ht1
    simp only [normSqR, dotR_one]
    have hnonneg : 0 ≤ (5 / 2 : ℝ) * (t * ((1 - t) * (x 0 - y 0) ^ 2)) :=
      mul_nonneg (by norm_num) (mul_nonneg ht0 (mul_nonneg (by linarith) (sq_nonneg _)))
    linarith [show
      ((1 - t) * (4 / 2 * (x 0 * x 0) - -(1 / 2) * x 0 ^ 2) +
          t * (4 / 2 * (y 0 * y 0) - -(1 / 2) * y 0 ^ 2)) -
        (4 / 2 * (((1 - t) * x 0 + t * y 0) * ((1 - t) * x 0 + t * y 0)) -
          -(1 / 2) * ((1 - t) * x 0 + t * y 0) ^ 2) =
      (5 / 2 : ℝ) * (t * ((1 - t) * (x 0 - y 0) ^ 2)) by ring]
  interp := by
    intro x y gx gy hgx hgy
    simp only [normSqR, dotR_one, vecSubR, vecScaleR]
    rw [hgx, hgy]
    linarith [show
      ((-x 0 - -y 0 - (-1) * (x 0 - y 0)) * (-x 0 - -y 0 - (-1) * (x 0 - y 0)) / (2 * (4 - (-1))) +
        (-1 / 2) * ((x 0 - y 0) * (x 0 - y 0))) =
      (-(1 / 2) * x 0 ^ 2 - -(1 / 2) * y 0 ^ 2) - (-y 0) * (x 0 - y 0) by ring]

private noncomputable def wTraj : DCATrajectory 1 1 2 (-1) 4 wF1 wF2 where
  x k := match k.val with
    | 0 => fun _ => 1
    | 1 => fun _ => -(1 / 2)
    | _ => fun _ => 1 / 4
  g k := match k.val with
    | 0 => fun _ => -1
    | _ => fun _ => 1 / 2
  step_valid := by
    intro k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 =>
        constructor <;> dsimp [wF1, wF2] <;> norm_num
    | 1 =>
        constructor <;> dsimp [wF1, wF2] <;> norm_num
    | _ + 2 => exfalso; omega

/-- Sanity witness for DB1010: verifies `dcaE 0 z = 0` and checks the exact Equation (9)
conjecture inequality for a 1D `(N = 1)` nonconvex-nonconcave DCA trajectory with
`μ₁ = 2`, `μ₂ = -1`, `L₂ = 4`. -/
theorem db1010_sanity_witness (z : ℝ) :
    dcaE 0 z = 0 ∧
    ∃ k : Fin 2,
      (2 / 2 : ℝ) * normSqR 1 (vecSubR (wTraj.x ⟨k.val, by omega⟩) (wTraj.x ⟨k.val + 1, by omega⟩)) ≤
        ((wF1.val (wTraj.x ⟨0, by omega⟩) - wF2.val (wTraj.x ⟨0, by omega⟩)) -
          (wF1.val (wTraj.x ⟨2, by omega⟩) - wF2.val (wTraj.x ⟨2, by omega⟩))) /
          (1 + ((-1 : ℝ) / 2) + min (dcaP 1 (4 / 2) ((-1 : ℝ) / 2)) (dcaE 1 ((-1 : ℝ) / 2))) := by
  refine ⟨rfl, ⟨1, by omega⟩, ?_⟩
  have hE0p : dcaE 0 (4 / 2) = 0 := rfl
  have hE0m : dcaE 0 ((-1 : ℝ) / 2) = 0 := rfl
  have hE1p : dcaE 1 (4 / 2) = 3 / 4 := by
    change (0 : ℝ) + (1 / (4 / 2 : ℝ)) ^ (2 * 0 + 1) + (1 / (4 / 2 : ℝ)) ^ (2 * 0 + 2) = 3 / 4
    norm_num
  have hE1m : dcaE 1 ((-1 : ℝ) / 2) = 2 := by
    change (0 : ℝ) + (1 / ((-1 : ℝ) / 2)) ^ (2 * 0 + 1) + (1 / ((-1 : ℝ) / 2)) ^ (2 * 0 + 2) = 2
    norm_num
  have hmax0 : max (0 : ℝ) (dcaE 0 (4 / 2) - dcaE 0 ((-1 : ℝ) / 2)) = 0 := by
    rw [hE0p, hE0m, sub_self, max_eq_left le_rfl]
  have hmax1 : max (0 : ℝ) (dcaE 1 (4 / 2) - dcaE 1 ((-1 : ℝ) / 2)) = 0 := by
    rw [hE1p, hE1m]
    exact max_eq_left (by norm_num)
  have hsum : dcaSumPos 1 (4 / 2) ((-1 : ℝ) / 2) = 0 := by
    change max (0 : ℝ) (dcaE 0 (4 / 2) - dcaE 0 ((-1 : ℝ) / 2)) +
      max (0 : ℝ) (dcaE 1 (4 / 2) - dcaE 1 ((-1 : ℝ) / 2)) = 0
    rw [hmax0, hmax1, add_zero]
  have hP : dcaP 1 (4 / 2) ((-1 : ℝ) / 2) = 1 := by
    dsimp [dcaP]
    rw [hsum]
    norm_num
  set denom : ℝ := 1 + ((-1 : ℝ) / 2) + min (dcaP 1 (4 / 2) ((-1 : ℝ) / 2)) (dcaE 1 ((-1 : ℝ) / 2))
  have hden_ge : (3 / 2 : ℝ) ≤ denom := by
    have hmin_ge : (1 : ℝ) ≤ min (dcaP 1 (4 / 2) ((-1 : ℝ) / 2)) (dcaE 1 ((-1 : ℝ) / 2)) :=
      le_min hP.symm.le (by rw [hE1m]; norm_num)
    dsimp [denom]
    linarith
  have hden_le : denom ≤ 5 / 2 := by
    have hmin_le : min (dcaP 1 (4 / 2) ((-1 : ℝ) / 2)) (dcaE 1 ((-1 : ℝ) / 2)) ≤ 2 :=
      (min_le_right _ _).trans hE1m.le
    dsimp [denom]
    linarith
  have hden_pos : 0 < denom := by linarith
  have hinv_nn : 0 ≤ denom⁻¹ := (inv_pos.mpr hden_pos).le
  have hlhs : (2 / 2 : ℝ) * normSqR 1 (vecSubR (wTraj.x ⟨1, by omega⟩) (wTraj.x ⟨2, by omega⟩)) = 9 / 16 := by
    simp only [normSqR, dotR_one, vecSubR, wTraj]
    norm_num
  have hFdiff :
      ((wF1.val (wTraj.x ⟨0, by omega⟩) - wF2.val (wTraj.x ⟨0, by omega⟩)) -
        (wF1.val (wTraj.x ⟨2, by omega⟩) - wF2.val (wTraj.x ⟨2, by omega⟩))) = 45 / 32 := by
    dsimp [wF1, wF2, wTraj]
    norm_num
  rw [hlhs, hFdiff]
  have hmul : (9 / 16 : ℝ) * denom ≤ 45 / 32 := by linarith
  have hstep := mul_le_mul_of_nonneg_right hmul hinv_nn
  rw [mul_assoc, mul_inv_cancel₀ hden_pos.ne', mul_one, ← div_eq_mul_inv] at hstep
  exact hstep

end DriveCurated.Batch240.DB1010
