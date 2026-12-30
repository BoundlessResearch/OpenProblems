/-
Copyright (c) 2026 Boundless. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Function.Basic

/-!
# FM569: Edge Perturbation Conjecture in First-Passage Percolation

Formalization of Conjecture 1.4 from Ivan Matić, Radoš Radoičić, and Dan Stefanica,
*Fourier levels and almost sure bounds on higher-order derivatives in first-passage
percolation* (`arXiv:2504.08938v4`, May 2026).

We model the finite hypercube box `V_{d,n} = [-2n, 2n]^d` via shifted coordinates
`Fin d → Fin (4 * n + 1)`, its canonical undirected nearest-neighbor edge set `BoxEdge d n`,
minimal passage times `fppTime` computed as `Finset.inf'` over walks of length at most
`|V_{d,n}| = (4 * n + 1) ^ d`, and order-`|S|` environment derivatives `envDeriv` (Eq. (3)).
-/

namespace DriveCurated.Batch186.FM569

/-- Vertices of the hypercube box `[-2n, 2n]^d`, represented via shifted coordinates
`Fin d → Fin (4 * n + 1)` where coordinate `c` corresponds to integer `(c : ℤ) - 2 * n`. -/
abbrev BoxVert (d n : ℕ) := Fin d → Fin (4 * n + 1)

/-- Canonical undirected nearest-neighbor edges `W_{d,n}` on `[-2n, 2n]^d`.
Each undirected edge `{u, u + e_i}` is uniquely represented by its lower endpoint
`u : BoxVert d n` and coordinate direction `i : Fin d` with `(u i).val < 4 * n`. -/
abbrev BoxEdge (d n : ℕ) := { p : BoxVert d n × Fin d // (p.1 p.2).val < 4 * n }

/-- Lower endpoint of an undirected box edge. -/
def edgeSrc {d n : ℕ} (e : BoxEdge d n) : BoxVert d n := e.1.1

/-- Coordinate direction of an undirected box edge. -/
def edgeDir {d n : ℕ} (e : BoxEdge d n) : Fin d := e.1.2

/-- Upper endpoint of an undirected box edge (stepping `+1` along `edgeDir e`). -/
def edgeDst {d n : ℕ} (e : BoxEdge d n) : BoxVert d n :=
  Function.update e.1.1 e.1.2 ⟨(e.1.1 e.1.2).val + 1, Nat.succ_lt_succ e.2⟩

/-- Starting vertex when traversing `e` in direction `fwd` (`true` = `+1`, `false` = `-1`). -/
def edgeStart {d n : ℕ} (e : BoxEdge d n) (fwd : Bool) : BoxVert d n :=
  if fwd then edgeSrc e else edgeDst e

/-- Ending vertex when traversing `e` in direction `fwd` (`true` = `+1`, `false` = `-1`). -/
def edgeEnd {d n : ℕ} (e : BoxEdge d n) (fwd : Bool) : BoxVert d n :=
  if fwd then edgeDst e else edgeSrc e

/-- Finite type of walks of length at most `M` on `W_{d,n}`, stored as a length `L ≤ M`
together with oriented steps `Fin L → BoxEdge d n × Bool`. -/
abbrev WalkUpTo (d n M : ℕ) := Σ L : Fin (M + 1), (Fin L.val → BoxEdge d n × Bool)

/-- Recursive check that a step sequence of length `L` forms a valid walk from `u` to `v`. -/
def isChainFromTo {d n : ℕ} (u v : BoxVert d n) :
    (L : ℕ) → (Fin L → BoxEdge d n × Bool) → Bool
  | 0, _ => decide (u = v)
  | k + 1, s =>
      decide (edgeStart (s 0).1 (s 0).2 = u) &&
        isChainFromTo (edgeEnd (s 0).1 (s 0).2) v k (fun i => s i.succ)

/-- Length upper bound `|V_{d,n}| = (4 * n + 1) ^ d`, sufficient for every cycle-free
shortest path on positive edge weights `0 < a < b`. -/
def boxVertBound (d n : ℕ) : ℕ := (4 * n + 1) ^ d

/-- Finite set of all valid walks from `u` to `v` of length at most `(4 * n + 1) ^ d`. -/
def validWalks (d n : ℕ) (u v : BoxVert d n) : Finset (WalkUpTo d n (boxVertBound d n)) :=
  Finset.univ.filter (fun w => isChainFromTo u v w.1.val w.2)

/-- Coordinate-wise L1 gap between two box vertices. -/
def coordDiff {d n : ℕ} (u v : BoxVert d n) (i : Fin d) : ℕ :=
  if (u i).val ≤ (v i).val then (v i).val - (u i).val else (u i).val - (v i).val

/-- L1 graph distance between two box vertices. -/
def boxDist {d n : ℕ} (u v : BoxVert d n) : ℕ :=
  ∑ i : Fin d, coordDiff u v i

theorem mul_le_succ_pow (d M : ℕ) : d * M ≤ (M + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases M with
    | zero => simp
    | succ m =>
      have hpow : 1 ≤ (m + 1 + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
      have h1 : m + 1 ≤ (m + 1 + 1) ^ d * (m + 1) := by
        calc m + 1
            = 1 * (m + 1) := (Nat.one_mul _).symm
          _ ≤ (m + 1 + 1) ^ d * (m + 1) := Nat.mul_le_mul_right (m + 1) hpow
      calc (d + 1) * (m + 1)
          = d * (m + 1) + (m + 1) := Nat.succ_mul d (m + 1)
        _ = (m + 1) + d * (m + 1) := Nat.add_comm _ _
        _ ≤ (m + 1 + 1) ^ d * (m + 1) + (m + 1 + 1) ^ d := Nat.add_le_add h1 ih
        _ = (m + 1 + 1) ^ d * (m + 1 + 1) := (Nat.mul_succ _ _).symm
        _ = (m + 1 + 1) ^ (d + 1) := (Nat.pow_succ _ _).symm

theorem boxDist_le {d n : ℕ} (u v : BoxVert d n) : boxDist u v ≤ d * (4 * n) := by
  unfold boxDist
  calc ∑ i : Fin d, coordDiff u v i
      ≤ ∑ _i : Fin d, (4 * n) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hu := (u i).isLt
        have hv := (v i).isLt
        by_cases h : (u i).val ≤ (v i).val
        · simp [coordDiff, h]
          omega
        · simp [coordDiff, h]
          omega
    _ = d * (4 * n) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]

theorem exists_chain_of_eq {d n : ℕ} :
    ∀ (m : ℕ) (u v : BoxVert d n), boxDist u v = m →
      ∃ s : Fin m → BoxEdge d n × Bool, isChainFromTo u v m s = true
  | 0, u, v, h0 => by
    have huv : u = v := by
      funext c
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (coordDiff u v) (Finset.mem_univ c)
      have hsum : ∑ i : Fin d, coordDiff u v i = 0 := h0
      rw [hsum] at hsplit
      have hc : coordDiff u v c = 0 := by omega
      apply Fin.ext
      by_cases h : (u c).val ≤ (v c).val
      · simp [coordDiff, h] at hc
        omega
      · simp [coordDiff, h] at hc
        omega
    refine ⟨Fin.elim0, ?_⟩
    simp [isChainFromTo, huv]
  | m + 1, u, v, hm => by
    have hnot : ¬ (∀ i : Fin d, u i = v i) := by
      intro hall
      have hz : boxDist u v = 0 := by
        unfold boxDist
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [coordDiff, hall i]
      omega
    rcases Classical.not_forall.mp hnot with ⟨c, hc⟩
    have hne : (u c).val ≠ (v c).val := fun h => hc (Fin.ext h)
    have hstep : ∃ (e : BoxEdge d n) (fwd : Bool),
        edgeStart e fwd = u ∧ boxDist (edgeEnd e fwd) v = m := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hvc := (v c).isLt
        let e : BoxEdge d n := ⟨(u, c), by dsimp; omega⟩
        refine ⟨e, true, rfl, ?_⟩
        let u' := edgeEnd e true
        have hu'c : (u' c).val = (u c).val + 1 := by
          simp [u', edgeEnd, edgeDst, e, Function.update_self]
        have hdiffc : coordDiff u' v c + 1 = coordDiff u v c := by
          simp only [coordDiff, hu'c]
          split_ifs <;> omega
        have herase : ∑ i ∈ Finset.univ.erase c, coordDiff u' v i =
            ∑ i ∈ Finset.univ.erase c, coordDiff u v i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hic : i ≠ c := Finset.ne_of_mem_erase hi
          have hu'i : u' i = u i := by
            simp [u', edgeEnd, edgeDst, e, Function.update_of_ne hic]
          simp [coordDiff, hu'i]
        have htotal : boxDist u' v + 1 = m + 1 := by
          calc boxDist u' v + 1
              = (coordDiff u' v c + ∑ i ∈ Finset.univ.erase c, coordDiff u' v i) + 1 := by
                  unfold boxDist
                  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d))
                    (coordDiff u' v) (Finset.mem_univ c)]
            _ = (coordDiff u' v c + 1) + ∑ i ∈ Finset.univ.erase c, coordDiff u v i := by
                  rw [herase]
                  omega
            _ = coordDiff u v c + ∑ i ∈ Finset.univ.erase c, coordDiff u v i := by
                  rw [hdiffc]
            _ = boxDist u v :=
                  Finset.add_sum_erase (Finset.univ : Finset (Fin d))
                    (coordDiff u v) (Finset.mem_univ c)
            _ = m + 1 := hm
        exact Nat.succ.inj htotal
      · have huc := (u c).isLt
        let u0 : BoxVert d n := Function.update u c ⟨(u c).val - 1, by omega⟩
        have hu0lt : (u0 c).val < 4 * n := by
          simp [u0, Function.update_self]
          omega
        let e : BoxEdge d n := ⟨(u0, c), hu0lt⟩
        have hstart : edgeStart e false = u := by
          funext i
          by_cases hi : i = c
          · subst hi
            apply Fin.ext
            simp [edgeStart, edgeDst, e, u0, Function.update_self]
            omega
          · simp [edgeStart, edgeDst, e, u0, Function.update_of_ne hi]
        refine ⟨e, false, hstart, ?_⟩
        have hu0c : (u0 c).val = (u c).val - 1 := by
          simp [u0, Function.update_self]
        have hdiffc : coordDiff u0 v c + 1 = coordDiff u v c := by
          simp only [coordDiff, hu0c]
          split_ifs <;> omega
        have herase : ∑ i ∈ Finset.univ.erase c, coordDiff u0 v i =
            ∑ i ∈ Finset.univ.erase c, coordDiff u v i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hic : i ≠ c := Finset.ne_of_mem_erase hi
          have hu0i : u0 i = u i := by simp [u0, Function.update_of_ne hic]
          simp [coordDiff, hu0i]
        have htotal : boxDist (edgeEnd e false) v + 1 = m + 1 := by
          change boxDist u0 v + 1 = m + 1
          calc boxDist u0 v + 1
              = (coordDiff u0 v c + ∑ i ∈ Finset.univ.erase c, coordDiff u0 v i) + 1 := by
                  unfold boxDist
                  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d))
                    (coordDiff u0 v) (Finset.mem_univ c)]
            _ = (coordDiff u0 v c + 1) + ∑ i ∈ Finset.univ.erase c, coordDiff u v i := by
                  rw [herase]
                  omega
            _ = coordDiff u v c + ∑ i ∈ Finset.univ.erase c, coordDiff u v i := by
                  rw [hdiffc]
            _ = boxDist u v :=
                  Finset.add_sum_erase (Finset.univ : Finset (Fin d))
                    (coordDiff u v) (Finset.mem_univ c)
            _ = m + 1 := hm
        exact Nat.succ.inj htotal
    rcases hstep with ⟨e, fwd, hstart, hdist⟩
    rcases exists_chain_of_eq m (edgeEnd e fwd) v hdist with ⟨s', hs'⟩
    refine ⟨Fin.cases (motive := fun _ => BoxEdge d n × Bool) (e, fwd) s', ?_⟩
    simp only [isChainFromTo, Fin.cases_zero, hstart, decide_true, Bool.true_and]
    have htail :
        (fun i : Fin m => Fin.cases (motive := fun _ => BoxEdge d n × Bool) (e, fwd) s' i.succ) =
          s' :=
      funext fun i => Fin.cases_succ i
    rwa [htail]

/-- Every pair of vertices in `BoxVert d n` is connected by a walk of length at most
`(4 * n + 1) ^ d`. -/
theorem validWalks_nonempty {d n : ℕ} (u v : BoxVert d n) :
    (validWalks d n u v).Nonempty := by
  rcases exists_chain_of_eq (boxDist u v) u v rfl with ⟨s, hs⟩
  have hlen : boxDist u v ≤ boxVertBound d n :=
    Nat.le_trans (boxDist_le u v) (mul_le_succ_pow d (4 * n))
  let w : WalkUpTo d n (boxVertBound d n) :=
    ⟨⟨boxDist u v, Nat.lt_succ_of_le hlen⟩, s⟩
  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs⟩⟩

/-- Total passage time of a walk `w` in two-valued environment `ω : BoxEdge d n → Bool`,
where `false` assigns weight `a` and `true` assigns weight `b`. -/
def walkTime {d n M : ℕ} (a b : ℝ) (ω : BoxEdge d n → Bool) (w : WalkUpTo d n M) : ℝ :=
  ∑ i : Fin w.1.val, if ω (w.2 i).1 then b else a

/-- Minimal passage time `f(u, v, ω)` between vertices `u` and `v` in `V_{d,n}`. -/
def fppTime (d n : ℕ) (a b : ℝ) (ω : BoxEdge d n → Bool) (u v : BoxVert d n) : ℝ :=
  (validWalks d n u v).inf' (validWalks_nonempty u v) (walkTime a b ω)

/-- Override edge weights on `S ⊆ W_{d,n}` according to `θ : ↥S → Bool`. -/
def overrideEnv {d n : ℕ} (ω : BoxEdge d n → Bool) (S : Finset (BoxEdge d n))
    (θ : ↥S → Bool) : BoxEdge d n → Bool :=
  fun e => if h : e ∈ S then θ ⟨e, h⟩ else ω e

/-- Order-`|S|` environment derivative `∂_S f(u, v, ω)` of Matić–Radoičić–Stefanica Eq. (3):
`∑ θ : ↥S → Bool, (-1)^#{s ∈ S | θ s = false} * f(u, v, ω|_{S ← θ})`. -/
def envDeriv {d n : ℕ} (a b : ℝ) (u v : BoxVert d n)
    (ω : BoxEdge d n → Bool) (S : Finset (BoxEdge d n)) : ℝ :=
  ∑ θ : ↥S → Bool,
    (-1 : ℝ) ^ (Finset.univ.filter (fun s : ↥S => θ s = false)).card *
      fppTime d n a b (overrideEnv ω S θ) u v

/-- Central binomial bound `C(k - 2, ⌊(k - 1)/2⌋)` appearing in Conjecture 1.4. -/
def fppCentralBinom (k : ℕ) : ℕ :=
  Nat.choose (k - 2) ((k - 1) / 2)

/-- **Edge Perturbation Conjecture (FM569 / arXiv:2504.08938v4, Conjecture 1.4)**:
For every dimension `d ≥ 2`, half-width `n ≥ 1` (`V_{d,n} = [-2n, 2n]^d`), binary edge
weights `0 < a < b`, derivative order `k ≥ 2`, endpoints `u, v ∈ V_{d,n}`, edge subset
`S ⊆ W_{d,n}` with `|S| = k`, and environment `ω : W_{d,n} → Bool`, the order-`k`
environment derivative satisfies
`-(b - a) * C(k - 2, (k - 1) / 2) ≤ ∂_S f(u, v, ω) ≤ (b - a) * C(k - 2, (k - 1) / 2)`. -/
def EdgePerturbationConjecture : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (a b : ℝ), 0 < a → a < b →
    ∀ (k : ℕ), 2 ≤ k → ∀ (n : ℕ), 1 ≤ n →
    ∀ (u v : BoxVert d n) (S : Finset (BoxEdge d n)), S.card = k →
    ∀ (ω : BoxEdge d n → Bool),
      -(b - a) * (fppCentralBinom k : ℝ) ≤ envDeriv a b u v ω S ∧
        envDeriv a b u v ω S ≤ (b - a) * (fppCentralBinom k : ℝ)

theorem fppCentralBinom_2 : fppCentralBinom 2 = 1 := by decide
theorem fppCentralBinom_3 : fppCentralBinom 3 = 1 := by decide
theorem fppCentralBinom_4 : fppCentralBinom 4 = 2 := by decide
theorem fppCentralBinom_5 : fppCentralBinom 5 = 3 := by decide
theorem fppCentralBinom_6 : fppCentralBinom 6 = 6 := by decide

/-- On a singleton edge set `{e}`, `envDeriv` reduces to the first-order finite difference
`f(ω|_{e ↦ b}) - f(ω|_{e ↦ a})`. -/
theorem envDeriv_singleton {d n : ℕ} (a b : ℝ) (u v : BoxVert d n)
    (ω : BoxEdge d n → Bool) (e : BoxEdge d n) :
    envDeriv a b u v ω {e} =
      fppTime d n a b (Function.update ω e true) u v -
        fppTime d n a b (Function.update ω e false) u v := by
  let eqv : (↥({e} : Finset (BoxEdge d n)) → Bool) ≃ Bool :=
    { toFun := fun θ => θ ⟨e, Finset.mem_singleton_self e⟩
      invFun := fun val _ => val
      left_inv := fun θ => by
        funext ⟨x, hx⟩
        have hx' : x = e := Finset.mem_singleton.mp hx
        subst hx'
        rfl
      right_inv := fun _ => rfl }
  let g : Bool → ℝ := fun val =>
    if val then fppTime d n a b (Function.update ω e true) u v
    else -fppTime d n a b (Function.update ω e false) u v
  have hsum : envDeriv a b u v ω {e} = ∑ val : Bool, g val := by
    unfold envDeriv
    refine Fintype.sum_equiv eqv _ g fun θ => ?_
    have hov : overrideEnv ω {e} θ =
        Function.update ω e (θ ⟨e, Finset.mem_singleton_self e⟩) := by
      funext x
      by_cases hx : x = e
      · subst hx
        simp [overrideEnv, Function.update_self]
      · have hnot : x ∉ ({e} : Finset (BoxEdge d n)) :=
          fun h => hx (Finset.mem_singleton.mp h)
        simp [overrideEnv, hnot, Function.update_of_ne hx]
    cases hθ : θ ⟨e, Finset.mem_singleton_self e⟩
    · have hfilt :
          Finset.univ.filter (fun s : ↥({e} : Finset (BoxEdge d n)) => θ s = false) =
            Finset.univ := by
        ext ⟨x, hx⟩
        have hx' : x = e := Finset.mem_singleton.mp hx
        subst hx'
        simp [hθ]
      have hcard :
          (Finset.univ.filter (fun s : ↥({e} : Finset (BoxEdge d n)) => θ s = false)).card = 1 := by
        rw [hfilt, Finset.card_univ, Fintype.card_coe, Finset.card_singleton]
      rw [hov, hcard]
      simp [eqv, g, hθ]
    · have hfilt :
          Finset.univ.filter (fun s : ↥({e} : Finset (BoxEdge d n)) => θ s = false) = ∅ := by
        ext ⟨x, hx⟩
        have hx' : x = e := Finset.mem_singleton.mp hx
        subst hx'
        simp [hθ]
      have hcard :
          (Finset.univ.filter (fun s : ↥({e} : Finset (BoxEdge d n)) => θ s = false)).card = 0 := by
        rw [hfilt]
        rfl
      rw [hov, hcard]
      simp [eqv, g, hθ]
  rw [hsum, Fintype.sum_bool]
  simp [g, sub_eq_add_neg]

/-- Zero passage time from any vertex to itself under positive edge weights `0 < a < b`. -/
theorem fppTime_self_eq_zero {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ω : BoxEdge d n → Bool) (u : BoxVert d n) :
    fppTime d n a b ω u u = 0 := by
  have hne : (validWalks d n u u).Nonempty := validWalks_nonempty u u
  apply le_antisymm
  · let w0 : WalkUpTo d n (boxVertBound d n) :=
      ⟨⟨0, Nat.succ_pos _⟩, fun i => Fin.elim0 i⟩
    have hw0_mem : w0 ∈ validWalks d n u u := by
      simp [validWalks, w0, isChainFromTo]
    have hle : fppTime d n a b ω u u ≤ walkTime a b ω w0 :=
      Finset.inf'_le (walkTime a b ω) hw0_mem
    have hwt : walkTime a b ω w0 = 0 := by
      simp [walkTime, w0]
    exact hle.trans_eq hwt
  · refine Finset.le_inf' hne (walkTime a b ω) fun w _ => ?_
    unfold walkTime
    refine Finset.sum_nonneg fun i _ => ?_
    cases hω : ω (w.2 i).1 <;> simp
    · exact le_of_lt ha
    · exact le_of_lt (lt_trans ha hab)

end DriveCurated.Batch186.FM569
