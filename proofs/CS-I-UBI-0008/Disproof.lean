import Boundless.Problems.Curated.DelaunayConvexPositionHalfPi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DelaunayConvexCex

open Boundless.Problems.Curated.DelaunayConvexPositionHalfPi

/-- The point with integer coordinates `(x, y)`. -/
noncomputable def mk (x y : ℤ) : Pt := WithLp.toLp 2 ![(x : ℝ), (y : ℝ)]

lemma mk0 (x y : ℤ) : (mk x y) 0 = x := rfl
lemma mk1 (x y : ℤ) : (mk x y) 1 = y := rfl

lemma dsq (a b : Pt) : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Squared distance of integer points. -/
def d2 (a b : ℤ × ℤ) : ℤ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

lemma dist_mk_sq (a b : ℤ × ℤ) : dist (mk a.1 a.2) (mk b.1 b.2) ^ 2 = (d2 a b : ℝ) := by
  rw [dsq, mk0, mk0, mk1, mk1, d2]; push_cast; ring

/-! Non-edges -/

lemma not_edge (S : Finset Pt) (x y s t : Pt) (hs : s ∈ S) (ht : t ∈ S) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β)
    (h0 : α * (s 0 - x 0) + β * (t 0 - x 0) + γ * (y 0 - x 0) = 0)
    (h1 : α * (s 1 - x 1) + β * (t 1 - x 1) + γ * (y 1 - x 1) = 0)
    (hK : α * (s 0 ^ 2 + s 1 ^ 2 - x 0 ^ 2 - x 1 ^ 2) + β * (t 0 ^ 2 + t 1 ^ 2 - x 0 ^ 2 - x 1 ^ 2)
      + γ * (y 0 ^ 2 + y 1 ^ 2 - x 0 ^ 2 - x 1 ^ 2) < 0) :
    ¬ DelaunayEdge S x y := by
  rintro ⟨-, c, r, hx, hy, hS⟩
  have hr : 0 ≤ r := hx ▸ dist_nonneg
  have e1 : r ^ 2 ≤ dist s c ^ 2 := pow_le_pow_left₀ hr (hS s hs) 2
  have e2 : r ^ 2 ≤ dist t c ^ 2 := pow_le_pow_left₀ hr (hS t ht) 2
  have ex : dist x c ^ 2 = r ^ 2 := by rw [hx]
  have ey : dist y c ^ 2 = r ^ 2 := by rw [hy]
  rw [dsq] at e1 e2 ex ey
  have A : 0 ≤ α * ((s 0 - c 0) ^ 2 + (s 1 - c 1) ^ 2 - r ^ 2)
      + β * ((t 0 - c 0) ^ 2 + (t 1 - c 1) ^ 2 - r ^ 2) :=
    add_nonneg (mul_nonneg hα.le (by linarith)) (mul_nonneg hβ.le (by linarith))
  have B : α * ((s 0 - c 0) ^ 2 + (s 1 - c 1) ^ 2 - r ^ 2)
      + β * ((t 0 - c 0) ^ 2 + (t 1 - c 1) ^ 2 - r ^ 2) =
      α * (s 0 ^ 2 + s 1 ^ 2 - x 0 ^ 2 - x 1 ^ 2) + β * (t 0 ^ 2 + t 1 ^ 2 - x 0 ^ 2 - x 1 ^ 2)
      + γ * (y 0 ^ 2 + y 1 ^ 2 - x 0 ^ 2 - x 1 ^ 2) := by
    linear_combination (α + β + γ) * ex - γ * ey - 2 * c 0 * h0 - 2 * c 1 * h1
  linarith

/-- Integer certificate that `xy` is not a Delaunay edge, with witnesses `s, t`. -/
def nonEdgeB (x y s t : ℤ × ℤ) : Bool :=
  decide (0 < (t.1 - x.1) * (y.2 - x.2) - (t.2 - x.2) * (y.1 - x.1)) &&
  decide (0 < (y.1 - x.1) * (s.2 - x.2) - (y.2 - x.2) * (s.1 - x.1)) &&
  decide (((t.1 - x.1) * (y.2 - x.2) - (t.2 - x.2) * (y.1 - x.1)) *
      (s.1 ^ 2 + s.2 ^ 2 - x.1 ^ 2 - x.2 ^ 2) +
    ((y.1 - x.1) * (s.2 - x.2) - (y.2 - x.2) * (s.1 - x.1)) *
      (t.1 ^ 2 + t.2 ^ 2 - x.1 ^ 2 - x.2 ^ 2) +
    ((s.1 - x.1) * (t.2 - x.2) - (s.2 - x.2) * (t.1 - x.1)) *
      (y.1 ^ 2 + y.2 ^ 2 - x.1 ^ 2 - x.2 ^ 2) < 0)

lemma not_edge_int (S : Finset Pt) (x y s t : ℤ × ℤ) (hs : mk s.1 s.2 ∈ S)
    (ht : mk t.1 t.2 ∈ S) (h : nonEdgeB x y s t = true) :
    ¬ DelaunayEdge S (mk x.1 x.2) (mk y.1 y.2) := by
  simp only [nonEdgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, hK⟩ := h
  refine not_edge S _ _ _ _ hs ht
    (((t.1 - x.1) * (y.2 - x.2) - (t.2 - x.2) * (y.1 - x.1) : ℤ) : ℝ)
    (((y.1 - x.1) * (s.2 - x.2) - (y.2 - x.2) * (s.1 - x.1) : ℤ) : ℝ)
    (((s.1 - x.1) * (t.2 - x.2) - (s.2 - x.2) * (t.1 - x.1) : ℤ) : ℝ)
    (by exact_mod_cast ha) (by exact_mod_cast hb) ?_ ?_ ?_
  · simp only [mk0]; push_cast; ring
  · simp only [mk1]; push_cast; ring
  · simp only [mk0, mk1]; exact_mod_cast hK

/-! Potential steps -/

def potB (a b M D : ℤ) : Bool := decide (b - a ≤ 0) || decide ((b - a) ^ 2 ≤ M ^ 2 * D)

lemma pot_le (x y : ℤ × ℤ) (a b M : ℤ) (hM : 0 < M) (h : potB a b M (d2 x y) = true) :
    (b : ℝ) / M - a / M ≤ dist (mk x.1 x.2) (mk y.1 y.2) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_sub_div_same, div_le_iff₀ hM']
  simp only [potB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have : ((b : ℝ) - a) ≤ 0 := by exact_mod_cast h
    nlinarith [dist_nonneg (x := mk x.1 x.2) (y := mk y.1 y.2)]
  · by_cases hba : (b : ℝ) - a ≤ 0
    · nlinarith [dist_nonneg (x := mk x.1 x.2) (y := mk y.1 y.2)]
    · have hba := not_le.1 hba
      have h' : ((b : ℝ) - a) ^ 2 ≤ (dist (mk x.1 x.2) (mk y.1 y.2) * M) ^ 2 := by
        rw [mul_pow, dist_mk_sq]
        have : (((b - a) ^ 2 : ℤ) : ℝ) ≤ ((M ^ 2 * d2 x y : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at this; linarith
      exact (sq_le_sq₀ hba.le (by positivity)).1 h'

/-! Convex position -/

lemma isLinear (a b : ℝ) : IsLinearMap ℝ (fun w : Pt => a * w 0 + b * w 1) :=
  ⟨fun x y => by simp only [PiLp.add_apply]; ring,
   fun c x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩

/-! Cocircularity -/

def det4 {R : Type*} [CommRing R] (x1 y1 x2 y2 x3 y3 x4 y4 : R) : R :=
  (x2 ^ 2 + y2 ^ 2 - x1 ^ 2 - y1 ^ 2) * ((x3 - x1) * (y4 - y1) - (x4 - x1) * (y3 - y1))
  - (x3 ^ 2 + y3 ^ 2 - x1 ^ 2 - y1 ^ 2) * ((x2 - x1) * (y4 - y1) - (x4 - x1) * (y2 - y1))
  + (x4 ^ 2 + y4 ^ 2 - x1 ^ 2 - y1 ^ 2) * ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))

lemma det4_cast (x1 y1 x2 y2 x3 y3 x4 y4 : ℤ) :
    ((det4 x1 y1 x2 y2 x3 y3 x4 y4 : ℤ) : ℝ) =
      det4 (x1 : ℝ) (y1 : ℝ) (x2 : ℝ) (y2 : ℝ) (x3 : ℝ) (y3 : ℝ) (x4 : ℝ) (y4 : ℝ) := by
  simp only [det4]; push_cast; ring

lemma det4_zero (x1 y1 x2 y2 x3 y3 x4 y4 u v R : ℝ)
    (h1 : (x1 - u) ^ 2 + (y1 - v) ^ 2 = R) (h2 : (x2 - u) ^ 2 + (y2 - v) ^ 2 = R)
    (h3 : (x3 - u) ^ 2 + (y3 - v) ^ 2 = R) (h4 : (x4 - u) ^ 2 + (y4 - v) ^ 2 = R) :
    det4 x1 y1 x2 y2 x3 y3 x4 y4 = 0 := by
  simp only [det4]
  linear_combination ((x3 - x1) * (y4 - y1) - (x4 - x1) * (y3 - y1)) * (h2 - h1)
    - ((x2 - x1) * (y4 - y1) - (x4 - x1) * (y2 - y1)) * (h3 - h1)
    + ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) * (h4 - h1)

lemma step {N : ℕ} (T : Finset (Fin N)) (m : ℕ) (h : m + 1 ≤ T.card) :
    ∃ i ∈ T, m ≤ (T.filter (fun x => i < x)).card := by
  have hne : T.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨T.min' hne, T.min'_mem hne, ?_⟩
  have : T.filter (fun x => T.min' hne < x) = T.erase (T.min' hne) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hlt⟩; exact ⟨ne_of_gt hlt, hx⟩
    · rintro ⟨hne', hx⟩; exact ⟨hx, lt_of_le_of_ne (T.min'_le x hx) (Ne.symm hne')⟩
  rw [this, Finset.card_erase_of_mem (T.min'_mem hne)]
  omega

lemma four {N : ℕ} (T : Finset (Fin N)) (h : 4 ≤ T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, ∃ l ∈ T, i < j ∧ j < k ∧ k < l := by
  obtain ⟨i, hi, h1⟩ := step T 3 h
  obtain ⟨j, hj, h2⟩ := step _ 2 h1
  obtain ⟨k, hk, h3⟩ := step _ 1 h2
  obtain ⟨l, hl, -⟩ := step _ 0 h3
  simp only [Finset.mem_filter] at hj hk hl
  exact ⟨i, hi, j, hj.1, k, hk.1.1, l, hl.1.1.1, hj.2, hk.2, hl.2⟩

/-! Paths -/

lemma chain_bound (S : Finset Pt) (f : Pt → ℝ)
    (hf : ∀ a ∈ S, ∀ b ∈ S, DelaunayEdge S a b → f b - f a ≤ dist a b) :
    ∀ (l : List Pt) (a b : Pt), l.head? = some a → l.getLast? = some b → (∀ x ∈ l, x ∈ S) →
      l.IsChain (DelaunayEdge S) → f b - f a ≤ pathLength l := by
  intro l
  induction l with
  | nil => intro a b h; simp at h
  | cons x t ih =>
    intro a b ha hb hS hc
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst hb; simp [pathLength]
    | cons y l' =>
      rw [List.isChain_cons_cons] at hc
      have h1 := ih y b rfl (by simpa using hb) (fun z hz => hS z (List.mem_cons_of_mem _ hz)) hc.2
      have h2 := hf x (hS x (by simp)) y (hS y (by simp)) hc.1
      simp only [pathLength]
      linarith

/-! The generic refutation -/

theorem refute (N : ℕ) (pt : Fin N → ℤ × ℤ) (Ψ : Fin N → ℤ) (M : ℤ) (hM : 0 < M)
    (nv : Fin N → ℤ × ℤ) (W1 W2 : Fin N → Fin N → Fin N) (p q : Fin N)
    (hinj : ∀ i j, pt i = pt j → i = j)
    (hhull : ∀ i j, i ≠ j →
      (nv i).1 * (pt j).1 + (nv i).2 * (pt j).2 < (nv i).1 * (pt i).1 + (nv i).2 * (pt i).2)
    (hpair : ∀ i j, (potB (Ψ i) (Ψ j) M (d2 (pt i) (pt j)) ||
      nonEdgeB (pt i) (pt j) (pt (W1 i j)) (pt (W2 i j))) = true)
    (hcc : ∀ i j k l : Fin N, i < j → j < k → k < l →
      det4 (pt i).1 (pt i).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2 (pt l).1 (pt l).2 ≠ 0)
    (hp0 : Ψ p = 0) (hq0 : 0 ≤ Ψ q) (hpq : p ≠ q)
    (hfin : 15708 ^ 2 * M ^ 2 * d2 (pt p) (pt q) ≤ Ψ q ^ 2 * 10 ^ 8) :
    ¬ Goal := by
  intro hG
  let P : Fin N → Pt := fun i => mk (pt i).1 (pt i).2
  have hPinj : ∀ i j, P i = P j → i = j := by
    intro i j h
    apply hinj
    have h0 := congrArg (fun z : Pt => z 0) h
    have h1 := congrArg (fun z : Pt => z 1) h
    simp only [P, mk0, mk1, Int.cast_inj] at h0 h1
    exact Prod.ext h0 h1
  let S : Finset Pt := Finset.univ.image P
  have memS : ∀ i, P i ∈ S := fun i => Finset.mem_image_of_mem P (Finset.mem_univ i)
  -- convex position
  have hconv : ConvexPosition S := by
    intro z hz hmem
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have hsub : ((S.erase (P i) : Finset Pt) : Set Pt) ⊆
        {w | ((nv i).1 : ℝ) * w 0 + ((nv i).2 : ℝ) * w 1 <
          (nv i).1 * (pt i).1 + (nv i).2 * (pt i).2} := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_erase] at hw
      obtain ⟨hne, hwS⟩ := hw
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hwS
      have hji : i ≠ j := fun h => hne (h ▸ rfl)
      simp only [Set.mem_ofPred_eq, P, mk0, mk1]
      exact_mod_cast hhull i j hji
    have := convexHull_min hsub (convex_halfSpace_lt (isLinear _ _) _) hmem
    simp only [Set.mem_ofPred_eq, P, mk0, mk1] at this
    exact lt_irrefl _ this
  -- no four cocircular
  have hnf : NoFourCocircular S := by
    intro c r
    have hle : (S.filter (fun s => dist s c = r)).card ≤
        (Finset.univ.filter (fun i => dist (P i) c = r)).card := by
      rw [Finset.filter_image]
      exact Finset.card_image_le
    by_contra hcon
    have hcon := not_le.1 hcon
    obtain ⟨i, hi, j, hj, k, hk, l, hl, hij, hjk, hkl⟩ :=
      four (Finset.univ.filter (fun i => dist (P i) c = r)) (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk hl
    have key : ∀ m, dist (P m) c = r →
        (((pt m).1 : ℝ) - c 0) ^ 2 + (((pt m).2 : ℝ) - c 1) ^ 2 = r ^ 2 := by
      intro m hm
      rw [← hm, dsq]
      rfl
    apply hcc i j k l hij hjk hkl
    have := det4_zero _ _ _ _ _ _ _ _ _ _ _ (key i hi) (key j hj) (key k hk) (key l hl)
    rw [← det4_cast] at this
    exact_mod_cast this
  -- the potential
  let φ : Pt → ℝ := fun z => if h : ∃ i, P i = z then (Ψ h.choose : ℝ) / M else 0
  have hφ : ∀ i, φ (P i) = (Ψ i : ℝ) / M := by
    intro i
    have h : ∃ j, P j = P i := ⟨i, rfl⟩
    simp only [φ]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    rw [hPinj _ _ h.choose_spec]
  have hedge : ∀ a ∈ S, ∀ b ∈ S, DelaunayEdge S a b → φ b - φ a ≤ dist a b := by
    intro a ha b hb he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    rw [hφ, hφ]
    have := hpair i j
    rw [Bool.or_eq_true] at this
    rcases this with h | h
    · exact pot_le _ _ _ _ _ hM h
    · exact absurd he (not_edge_int S _ _ _ _ (memS _) (memS _) h)
  obtain ⟨L, hh, hl, hLS, hc, hlen⟩ := hG S hconv hnf (P p) (memS p) (P q) (memS q)
  have hb := chain_bound S φ hedge L (P p) (P q) hh hl hLS hc
  rw [hφ, hφ, hp0] at hb
  simp only [Int.cast_zero, zero_div, sub_zero] at hb
  -- compare with π/2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : 0 < dist (P p) (P q) := dist_pos.2 (fun h => hpq (hPinj _ _ h))
  have hsq : dist (P p) (P q) ^ 2 = (d2 (pt p) (pt q) : ℝ) := dist_mk_sq _ _
  have h1 : 15708 * M * dist (P p) (P q) ≤ 10000 * (Ψ q : ℝ) := by
    have hq0' : (0 : ℝ) ≤ Ψ q := by exact_mod_cast hq0
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have e : (15708 * (M : ℝ) * dist (P p) (P q)) ^ 2 =
        15708 ^ 2 * (M : ℝ) ^ 2 * (d2 (pt p) (pt q) : ℝ) := by rw [← hsq]; ring
    rw [e]
    have : ((15708 ^ 2 * M ^ 2 * d2 (pt p) (pt q) : ℤ) : ℝ) ≤ ((Ψ q ^ 2 * 10 ^ 8 : ℤ) : ℝ) := by
      exact_mod_cast hfin
    push_cast at this
    linarith
  have hpi := Real.pi_lt_d4
  have h2 : Real.pi / 2 * dist (P p) (P q) < (Ψ q : ℝ) / M := by
    rw [lt_div_iff₀ hM']
    have hdM : 0 < dist (P p) (P q) * M := mul_pos hd hM'
    have := mul_lt_mul_of_pos_right hpi hdM
    linarith
  linarith

/-! The explicit counterexample -/

namespace Data

/-- The 20 points, listed in convex-hull order. -/
def pts : List (ℤ × ℤ) := [(-108379, 39993), (-116223, 864), (-105664, -43036), (-84579, -71054), (-69040, -82824), (-48310, -95329), (-18483, -105745), (16842, -106593), (51769, -95467), (87596, -73390), (109595, -42060), (118057, -5008), (109201, 38863), (86417, 70241), (68395, 83379), (54243, 92776), (15218, 105684), (-10655, 105864), (-56492, 92370), (-83058, 75270)]

def pt (i : Fin 20) : ℤ × ℤ := pts.getD i.val (0, 0)

/-- Outer normal used to separate each point from the others. -/
def nvs : List (ℤ × ℤ) := [(-74406, 33165), (-83029, -2715), (-71918, -31644), (-39788, -36624), (-24275, -36269), (-22921, -50557), (-11264, -65152), (10278, -70252), (33203, -70754), (53407, -57826), (68382, -30461), (80923, 394), (75249, 31640), (44516, 40806), (22535, 32174), (22305, 53177), (13088, 64898), (-13314, 71710), (-30594, 72403), (-52377, 51887)]

def nv (i : Fin 20) : ℤ × ℤ := nvs.getD i.val (0, 0)

/-- Scaled lower bounds on the Delaunay distance from point `3`. -/
def psis : List ℤ := [1201247, 802173, 350654, 0, 194934, 437030, 752964, 1106315, 1472877, 1893705, 2276526, 2656586, 3104145, 3491860, 3268836, 3098959, 2687916, 2429180, 1951361, 1635484]

def Ψ (i : Fin 20) : ℤ := psis.getD i.val 0

def w1s : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17, 18, 19, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17, 18, 0, 0], [0, 0, 0, 0, 0, 0, 0, 14, 14, 0, 0, 0, 13, 14, 15, 16, 17, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 4, 5, 15, 16, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 12, 13, 14, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 14, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 14, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17, 18, 0, 0]]

def w2s : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2], [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 0], [0, 0, 0, 0, 0, 0, 0, 6, 6, 7, 7, 8, 6, 6, 6, 6, 6, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 8, 7, 7, 7, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 10, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]

def W1 (i j : Fin 20) : Fin 20 := ⟨((w1s.getD i.val []).getD j.val 0) % 20, Nat.mod_lt _ (by decide)⟩

def W2 (i j : Fin 20) : Fin 20 := ⟨((w2s.getD i.val []).getD j.val 0) % 20, Nat.mod_lt _ (by decide)⟩

theorem c_inj : ∀ i j, pt i = pt j → i = j := by decide +kernel

theorem c_hull : ∀ i j, i ≠ j →
    (nv i).1 * (pt j).1 + (nv i).2 * (pt j).2 < (nv i).1 * (pt i).1 + (nv i).2 * (pt i).2 := by
  decide +kernel

theorem c_pairs : ∀ i j, (potB (Ψ i) (Ψ j) 10 (d2 (pt i) (pt j)) ||
    nonEdgeB (pt i) (pt j) (pt (W1 i j)) (pt (W2 i j))) = true := by
  decide +kernel

theorem c_row0 : ∀ j k l : Fin 20, (⟨0, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨0, by decide⟩).1 (pt ⟨0, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row1 : ∀ j k l : Fin 20, (⟨1, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨1, by decide⟩).1 (pt ⟨1, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row2 : ∀ j k l : Fin 20, (⟨2, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨2, by decide⟩).1 (pt ⟨2, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row3 : ∀ j k l : Fin 20, (⟨3, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨3, by decide⟩).1 (pt ⟨3, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row4 : ∀ j k l : Fin 20, (⟨4, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨4, by decide⟩).1 (pt ⟨4, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row5 : ∀ j k l : Fin 20, (⟨5, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨5, by decide⟩).1 (pt ⟨5, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row6 : ∀ j k l : Fin 20, (⟨6, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨6, by decide⟩).1 (pt ⟨6, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row7 : ∀ j k l : Fin 20, (⟨7, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨7, by decide⟩).1 (pt ⟨7, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row8 : ∀ j k l : Fin 20, (⟨8, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨8, by decide⟩).1 (pt ⟨8, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row9 : ∀ j k l : Fin 20, (⟨9, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨9, by decide⟩).1 (pt ⟨9, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row10 : ∀ j k l : Fin 20, (⟨10, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨10, by decide⟩).1 (pt ⟨10, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row11 : ∀ j k l : Fin 20, (⟨11, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨11, by decide⟩).1 (pt ⟨11, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row12 : ∀ j k l : Fin 20, (⟨12, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨12, by decide⟩).1 (pt ⟨12, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row13 : ∀ j k l : Fin 20, (⟨13, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨13, by decide⟩).1 (pt ⟨13, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row14 : ∀ j k l : Fin 20, (⟨14, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨14, by decide⟩).1 (pt ⟨14, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row15 : ∀ j k l : Fin 20, (⟨15, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨15, by decide⟩).1 (pt ⟨15, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row16 : ∀ j k l : Fin 20, (⟨16, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨16, by decide⟩).1 (pt ⟨16, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row17 : ∀ j k l : Fin 20, (⟨17, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨17, by decide⟩).1 (pt ⟨17, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row18 : ∀ j k l : Fin 20, (⟨18, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨18, by decide⟩).1 (pt ⟨18, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_row19 : ∀ j k l : Fin 20, (⟨19, by decide⟩ : Fin 20) < j → j < k → k < l →
    det4 (pt ⟨19, by decide⟩).1 (pt ⟨19, by decide⟩).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2
      (pt l).1 (pt l).2 ≠ 0 := by
  decide +kernel

theorem c_cc : ∀ i j k l : Fin 20, i < j → j < k → k < l →
    det4 (pt i).1 (pt i).2 (pt j).1 (pt j).2 (pt k).1 (pt k).2 (pt l).1 (pt l).2 ≠ 0 := by
  intro i
  match i with
  | ⟨0, _⟩ => exact c_row0
  | ⟨1, _⟩ => exact c_row1
  | ⟨2, _⟩ => exact c_row2
  | ⟨3, _⟩ => exact c_row3
  | ⟨4, _⟩ => exact c_row4
  | ⟨5, _⟩ => exact c_row5
  | ⟨6, _⟩ => exact c_row6
  | ⟨7, _⟩ => exact c_row7
  | ⟨8, _⟩ => exact c_row8
  | ⟨9, _⟩ => exact c_row9
  | ⟨10, _⟩ => exact c_row10
  | ⟨11, _⟩ => exact c_row11
  | ⟨12, _⟩ => exact c_row12
  | ⟨13, _⟩ => exact c_row13
  | ⟨14, _⟩ => exact c_row14
  | ⟨15, _⟩ => exact c_row15
  | ⟨16, _⟩ => exact c_row16
  | ⟨17, _⟩ => exact c_row17
  | ⟨18, _⟩ => exact c_row18
  | ⟨19, _⟩ => exact c_row19
  | ⟨n + 20, h⟩ => exact absurd h (by omega)

theorem c_fin : 15708 ^ 2 * 10 ^ 2 * d2 (pt 3) (pt 13) ≤ Ψ 13 ^ 2 * 10 ^ 8 := by decide +kernel

end Data

open Data in
theorem not_goal : ¬ Goal :=
  refute 20 pt Ψ 10 (by decide) nv W1 W2 3 13 c_inj c_hull c_pairs c_cc
    (by decide +kernel) (by decide +kernel) (by decide) c_fin

end DelaunayConvexCex

theorem BR.solution : ¬ Boundless.Problems.Curated.DelaunayConvexPositionHalfPi.Goal :=
  DelaunayConvexCex.not_goal
