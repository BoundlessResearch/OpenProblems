import Boundless.Problems.Curated.NonMcFiniteHereditaryOrMonotoneGraphClasses
import Mathlib

/-!
CS-F-LOG-0182 (Fischer–Makowsky, CSL 2024, Problem 34): a hereditary class of graphs whose
labeled speed is not MC-finite.

Construction: `Gr i` is the blow-up of the cycle `C_(i+5)` whose `t`-th part is an independent set
of size `2^t`. These graphs form an antichain for induced subgraphs, and each has an odd number of
labeled copies. For `S ⊆ ℕ`, `Cls S` consists of the graphs containing no `Gr k`, together with the
labeled copies of `Gr k` for `k ∈ S`. It is hereditary, and its speed at `|Gr i|` is
`u_i + [i ∈ S] c_i` with `c_i` odd. Data witnessing MC-finiteness modulo 2 are countable, while
the sets `S` are not, so some `Cls S` has a speed that is not MC-finite.
-/

namespace LOG0182

open DriveCurated.Batch273.SE1110
open Classical

noncomputable section

abbrev SG := DriveCurated.Batch273.SE1110.SimpleGraph

theorem SG.ext' {n : ℕ} {G H : SG n} (h : G.adj = H.adj) : G = H := by
  cases G; cases H; cases h; rfl

instance fintypeSG (n : ℕ) : Fintype (SG n) :=
  Fintype.ofInjective (fun G : SG n => G.adj) (fun _ _ h => SG.ext' h)

/-! ### The graphs `Gr i` -/

/-- Vertex type of `Gr i`: part `t < i + 5` has `2^t` vertices. -/
abbrev VT (i : ℕ) := Σ t : Fin (i + 5), Fin (2 ^ t.val)

def Nsz (i : ℕ) : ℕ := Fintype.card (VT i)

def eqv (i : ℕ) : Fin (Nsz i) ≃ VT i := (Fintype.equivFin (VT i)).symm

/-- Part of a vertex. -/
def pf (i : ℕ) (x : Fin (Nsz i)) : Fin (i + 5) := (eqv i x).1

def part (i : ℕ) (x : Fin (Nsz i)) : ZMod (i + 5) := ((pf i x).val : ZMod (i + 5))

def adjZ (L : ℕ) (a b : ZMod L) : Bool := decide (b - a = 1 ∨ a - b = 1)

theorem natCast_ne_zero (i c : ℕ) (hc0 : 0 < c) (hc : c < i + 5) : ((c : ℕ) : ZMod (i + 5)) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (ZMod (i + 5)) (i + 5)] at h
  have := Nat.le_of_dvd hc0 h
  omega

theorem one_ne (i : ℕ) : (1 : ZMod (i + 5)) ≠ 0 := by
  have := natCast_ne_zero i 1 (by norm_num) (by omega)
  simpa using this

theorem two_ne (i : ℕ) : (2 : ZMod (i + 5)) ≠ 0 := by
  have := natCast_ne_zero i 2 (by norm_num) (by omega)
  simpa using this

theorem four_ne (i : ℕ) : (4 : ZMod (i + 5)) ≠ 0 := by
  have := natCast_ne_zero i 4 (by norm_num) (by omega)
  simpa using this

theorem adjZ_symm (L : ℕ) (a b : ZMod L) : adjZ L a b = adjZ L b a := by
  unfold adjZ
  by_cases h : (b - a = 1 ∨ a - b = 1)
  · have h' : (a - b = 1 ∨ b - a = 1) := h.symm
    rw [decide_eq_true h, decide_eq_true h']
  · have h' : ¬ (a - b = 1 ∨ b - a = 1) := fun h'' => h h''.symm
    rw [decide_eq_false h, decide_eq_false h']

theorem adjZ_self (i : ℕ) (a : ZMod (i + 5)) : adjZ (i + 5) a a = false := by
  unfold adjZ
  have h : ¬ (a - a = 1 ∨ a - a = 1) := by
    rintro (h | h) <;> (rw [sub_self] at h; exact one_ne i h.symm)
  exact decide_eq_false h

def Gr (i : ℕ) : SG (Nsz i) where
  adj x y := adjZ (i + 5) (part i x) (part i y)
  symm _ _ := adjZ_symm _ _ _
  loopless _ := adjZ_self i _

theorem card_VT_succ (L : ℕ) : (∑ t : Fin L, 2 ^ t.val) + 1 = 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    omega

theorem Nsz_succ (i : ℕ) : Nsz i + 1 = 2 ^ (i + 5) := by
  have h : Nsz i = ∑ t : Fin (i + 5), 2 ^ t.val := by
    simp [Nsz, Fintype.card_sigma]
  rw [h]
  exact card_VT_succ (i + 5)

theorem Nsz_lt {i k : ℕ} (h : i < k) : Nsz i < Nsz k := by
  have h1 := Nsz_succ i
  have h2 := Nsz_succ k
  have : 2 ^ (i + 5) < 2 ^ (k + 5) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem Nsz_inj {i k : ℕ} (h : Nsz i = Nsz k) : i = k := by
  rcases lt_trichotomy i k with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (Nsz_lt hlt))
  · exact heq
  · exact absurd h (Nat.ne_of_gt (Nsz_lt hgt))

theorem le_of_Nsz_le {i k : ℕ} (h : Nsz i ≤ Nsz k) : i ≤ k := by
  by_contra hc
  have := Nsz_lt (show k < i by omega)
  omega

/-! ### Embedding lemmas -/

theorem ind_trans {a b c : ℕ} {A : SG a} {B : SG b} {C : SG c}
    (h1 : IsInducedSubgraph A B) (h2 : IsInducedSubgraph B C) : IsInducedSubgraph A C := by
  obtain ⟨f, finj, hf⟩ := h1
  obtain ⟨g, ginj, hg⟩ := h2
  exact ⟨fun u => g (f u), fun u v h => finj u v (ginj _ _ h), fun u v => (hf u v).trans (hg _ _)⟩

theorem ind_card {m n : ℕ} {H : SG m} {G : SG n} (h : IsInducedSubgraph H G) : m ≤ n := by
  obtain ⟨f, finj, _⟩ := h
  have := Fintype.card_le_of_injective f (fun u v h => finj u v h)
  simpa using this

theorem ind_bij {n : ℕ} {H G : SG n} (h : IsInducedSubgraph H G) : IsInducedSubgraph G H := by
  obtain ⟨f, finj, hf⟩ := h
  have hb : Function.Bijective f := Finite.injective_iff_bijective.1 (fun u v h => finj u v h)
  let e := Equiv.ofBijective f hb
  refine ⟨fun u => e.symm u, fun u v h => e.symm.injective h, fun u v => ?_⟩
  have := hf (e.symm u) (e.symm v)
  have hu : f (e.symm u) = u := e.apply_symm_apply u
  have hv : f (e.symm v) = v := e.apply_symm_apply v
  rw [hu, hv] at this
  exact this.symm

/-! ### Antichain -/

/-- A fixed vertex of part `t mod (i+5)`. -/
def wv' (i : ℕ) (s : Fin (i + 5)) : Fin (Nsz i) :=
  (eqv i).symm ⟨s, ⟨0, by positivity⟩⟩

def wv (i : ℕ) (t : ℕ) : Fin (Nsz i) := wv' i ⟨t % (i + 5), Nat.mod_lt _ (by omega)⟩

theorem part_wv (i t : ℕ) : part i (wv i t) = (t : ZMod (i + 5)) := by
  unfold part pf wv wv'
  rw [Equiv.apply_symm_apply]
  simp [ZMod.natCast_mod]

theorem wv_period (i : ℕ) : wv i (i + 5) = wv i 0 := by
  unfold wv
  congr 1
  ext
  simp

theorem antichain {i k : ℕ} (h : IsInducedSubgraph (Gr i) (Gr k)) : i = k := by
  have hik : i ≤ k := le_of_Nsz_le (ind_card h)
  obtain ⟨f, _, hf⟩ := h
  by_contra hne
  have hlt : i < k := lt_of_le_of_ne hik hne
  let q : ℕ → ZMod (k + 5) := fun t => part k (f (wv i t))
  have hq : ∀ s t : ℕ, adjZ (i + 5) (s : ZMod (i + 5)) (t : ZMod (i + 5)) =
      adjZ (k + 5) (q s) (q t) := by
    intro s t
    have := hf (wv i s) (wv i t)
    change adjZ (i + 5) (part i (wv i s)) (part i (wv i t)) =
      adjZ (k + 5) (part k (f (wv i s))) (part k (f (wv i t))) at this
    rw [part_wv, part_wv] at this
    exact this
  -- (a) consecutive images are in consecutive parts
  have ha : ∀ t, q (t + 1) - q t = 1 ∨ q (t + 1) - q t = -1 := by
    intro t
    have h1 : adjZ (i + 5) (t : ZMod (i + 5)) ((t + 1 : ℕ) : ZMod (i + 5)) = true := by
      unfold adjZ
      apply decide_eq_true
      left
      push_cast
      ring
    rw [hq] at h1
    rcases of_decide_eq_true h1 with h | h
    · exact Or.inl h
    · right
      linear_combination -h
  -- (b) the direction never changes
  have hb : ∀ t, q (t + 2) - q (t + 1) = q (t + 1) - q t := by
    intro t
    by_contra hne'
    have ha1 : q (t + 2) - q (t + 1) = 1 ∨ q (t + 2) - q (t + 1) = -1 := ha (t + 1)
    have ha2 : q (t + 3) - q (t + 2) = 1 ∨ q (t + 3) - q (t + 2) = -1 := ha (t + 2)
    have hrev : q (t + 2) = q t := by
      rcases ha t with h1 | h1 <;> rcases ha1 with h2 | h2
      · exact absurd (h2.trans h1.symm) hne'
      · linear_combination h1 + h2
      · linear_combination h1 + h2
      · exact absurd (h2.trans h1.symm) hne'
    have h3 : adjZ (k + 5) (q t) (q (t + 3)) = true := by
      rw [← hrev]
      unfold adjZ
      apply decide_eq_true
      rcases ha2 with h4 | h4
      · left; exact h4
      · right; linear_combination -h4
    rw [← hq] at h3
    rcases of_decide_eq_true h3 with h | h
    · apply two_ne i
      push_cast at h
      linear_combination h
    · apply four_ne i
      push_cast at h
      linear_combination -h
  -- (c) winding
  have hd : ∀ t, q (t + 1) - q t = q 1 - q 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => exact (hb t).trans ih
  have hlin : ∀ t : ℕ, q t = q 0 + (t : ZMod (k + 5)) * (q 1 - q 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := hd t
      push_cast
      linear_combination this + ih
  have hper : q (i + 5) = q 0 := by
    show part k (f (wv i (i + 5))) = part k (f (wv i 0))
    rw [wv_period]
  have hzero : ((i + 5 : ℕ) : ZMod (k + 5)) * (q 1 - q 0) = 0 := by
    have := hlin (i + 5)
    rw [hper] at this
    linear_combination -this
  have hcast : ((i + 5 : ℕ) : ZMod (k + 5)) = 0 := by
    rcases ha 0 with h0 | h0
    · simp only [zero_add] at h0
      rw [h0, mul_one] at hzero
      exact hzero
    · simp only [zero_add] at h0
      rw [h0] at hzero
      linear_combination -hzero
  exact natCast_ne_zero k (i + 5) (by omega) (by omega) hcast

/-! ### Parity of the number of labeled copies -/

theorem fact_two_mul (m : ℕ) : ∃ M, Odd M ∧ (2 * m).factorial = 2 ^ m * m.factorial * M := by
  induction m with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ m ih =>
    obtain ⟨M, hM, h⟩ := ih
    refine ⟨(2 * m + 1) * M, (odd_two_mul_add_one m).mul hM, ?_⟩
    have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ (2 * m), h, Nat.factorial_succ m]
    ring

theorem fact_pow_two (t : ℕ) : ∃ M, Odd M ∧ (2 ^ t).factorial = 2 ^ (2 ^ t - 1) * M := by
  induction t with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ t ih =>
    obtain ⟨M, hM, h⟩ := ih
    obtain ⟨M', hM', h'⟩ := fact_two_mul (2 ^ t)
    refine ⟨M * M', hM.mul hM', ?_⟩
    have e : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [e]
    have e2 : 2 * 2 ^ t - 1 = 2 ^ t + (2 ^ t - 1) := by omega
    rw [e2, h', h, pow_add]
    ring

theorem key_parity (L : ℕ) : ∃ a M₁ M₂, Odd M₁ ∧ Odd M₂ ∧ (2 ^ L - 1).factorial = 2 ^ a * M₁ ∧
    (∏ t ∈ Finset.range L, (2 ^ t).factorial) = 2 ^ a * M₂ := by
  induction L with
  | zero => exact ⟨0, 1, 1, odd_one, odd_one, by simp, by simp⟩
  | succ L ih =>
    obtain ⟨a, M₁, M₂, h1, h2, e1, e2⟩ := ih
    obtain ⟨A, hA, eA⟩ := fact_two_mul (2 ^ L - 1)
    obtain ⟨B, hB, eB⟩ := fact_pow_two L
    refine ⟨(2 ^ L - 1) + a, (2 * (2 ^ L - 1) + 1) * A * M₁, M₂ * B,
      ((odd_two_mul_add_one _).mul hA).mul h1, h2.mul hB, ?_, ?_⟩
    · have hp : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      have e : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by rw [pow_succ]; omega
      rw [e, Nat.factorial_succ, eA, e1, pow_add]
      ring
    · rw [Finset.prod_range_succ, e2, eB, pow_add]
      ring

/-! ### The permutation action and the orbit of `Gr i` -/

instance permAct (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (SG n) where
  smul σ G := ⟨fun u v => G.adj (σ⁻¹ u) (σ⁻¹ v), fun _ _ => G.symm _ _, fun _ => G.loopless _⟩
  one_smul G := SG.ext' (by funext u v; rfl)
  mul_smul σ τ G := SG.ext' (by funext u v; rfl)

theorem smul_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : SG n) (u v : Fin n) :
    (σ • G).adj u v = G.adj (σ⁻¹ u) (σ⁻¹ v) := rfl

theorem mem_orbit_iff {n : ℕ} (G H : SG n) :
    H ∈ MulAction.orbit (Equiv.Perm (Fin n)) G ↔ IsInducedSubgraph H G := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨fun u => σ⁻¹ u, fun u v h => σ⁻¹.injective h, fun u v => smul_adj σ G u v⟩
  · rintro ⟨f, finj, hf⟩
    have hb : Function.Bijective f := Finite.injective_iff_bijective.1 (fun u v h => finj u v h)
    refine ⟨(Equiv.ofBijective f hb)⁻¹, SG.ext' ?_⟩
    funext u v
    show ((Equiv.ofBijective f hb)⁻¹ • G).adj u v = H.adj u v
    rw [smul_adj, inv_inv]
    exact (hf u v).symm

def blockSub (i : ℕ) : Subgroup (Equiv.Perm (Fin (Nsz i))) where
  carrier := {g | pf i ∘ g = pf i}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    funext x
    show pf i (a (b x)) = pf i x
    rw [show pf i (a (b x)) = pf i (b x) from congrFun ha (b x)]
    exact congrFun hb x
  inv_mem' := by
    intro a ha
    funext x
    show pf i (a⁻¹ x) = pf i x
    have h := congrFun ha (a⁻¹ x)
    simp only [Function.comp_apply] at h
    rw [show a (a⁻¹ x) = x from Equiv.apply_symm_apply a x] at h
    exact h.symm

theorem blockSub_le (i : ℕ) : blockSub i ≤ MulAction.stabilizer (Equiv.Perm (Fin (Nsz i))) (Gr i) := by
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff]
  have hσ' : σ⁻¹ ∈ blockSub i := (blockSub i).inv_mem hσ
  have hp : ∀ x, part i (σ⁻¹ x) = part i x := by
    intro x
    unfold part
    rw [show pf i (σ⁻¹ x) = pf i x from congrFun hσ' x]
  apply SG.ext'
  funext u v
  rw [smul_adj]
  show adjZ (i + 5) (part i (σ⁻¹ u)) (part i (σ⁻¹ v)) = adjZ (i + 5) (part i u) (part i v)
  rw [hp, hp]

def fiberEquiv (i : ℕ) (t : Fin (i + 5)) : {x : VT i // x.1 = t} ≃ Fin (2 ^ t.val) where
  toFun x := Fin.cast (by rw [x.2]) x.1.2
  invFun y := ⟨⟨t, y⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨s, y⟩, h⟩
    subst h
    rfl
  right_inv := by
    intro y
    rfl

theorem fiber_card (i : ℕ) (t : Fin (i + 5)) :
    Nat.card {a : Fin (Nsz i) // pf i a = t} = 2 ^ t.val := by
  rw [Nat.card_congr ((eqv i).subtypeEquiv (p := fun a => pf i a = t)
    (q := fun x : VT i => x.1 = t) (fun a => Iff.rfl))]
  rw [Nat.card_congr (fiberEquiv i t)]
  simp

theorem blockSub_card (i : ℕ) :
    Nat.card (blockSub i) = ∏ t ∈ Finset.range (i + 5), (2 ^ t).factorial := by
  have h1 : Nat.card (blockSub i) = Nat.card {g : Equiv.Perm (Fin (Nsz i)) // pf i ∘ g = pf i} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun g => Iff.rfl))
  rw [h1, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
  refine Eq.trans ?_ (Fin.prod_univ_eq_prod_range (fun t => (2 ^ t).factorial) (i + 5))
  apply Finset.prod_congr rfl
  intro t _
  rw [← Nat.card_eq_fintype_card, fiber_card]

theorem orbit_odd (i : ℕ) : Odd (Nat.card (MulAction.orbit (Equiv.Perm (Fin (Nsz i))) (Gr i))) := by
  have hos : Nat.card (MulAction.orbit (Equiv.Perm (Fin (Nsz i))) (Gr i)) *
      Nat.card (MulAction.stabilizer (Equiv.Perm (Fin (Nsz i))) (Gr i)) = (Nsz i).factorial := by
    let _ : Fintype (MulAction.orbit (Equiv.Perm (Fin (Nsz i))) (Gr i)) := Fintype.ofFinite _
    let _ : Fintype (MulAction.stabilizer (Equiv.Perm (Fin (Nsz i))) (Gr i)) := Fintype.ofFinite _
    have := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin (Nsz i))) (Gr i)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin] at this
    exact this
  have hdvd := Subgroup.card_dvd_of_le (blockSub_le i)
  rw [blockSub_card] at hdvd
  obtain ⟨a, M₁, M₂, h1, h2, e1, e2⟩ := key_parity (i + 5)
  have hN : Nsz i = 2 ^ (i + 5) - 1 := by have := Nsz_succ i; omega
  rw [e2] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hfact : (Nsz i).factorial = 2 ^ a * M₁ := by rw [hN, e1]
  rw [hc, hfact] at hos
  have hpos : 0 < 2 ^ a := by positivity
  have key : Nat.card (MulAction.orbit (Equiv.Perm (Fin (Nsz i))) (Gr i)) * (M₂ * c) = M₁ := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← hos]
    ring
  exact Odd.of_dvd_nat h1 ⟨M₂ * c, key.symm⟩

/-! ### The class and its speed -/


def Cls (S : Set ℕ) : GraphClass := fun n H =>
  (∀ k, ¬ IsInducedSubgraph (Gr k) H) ∨ (∃ k ∈ S, n = Nsz k ∧ IsInducedSubgraph H (Gr k))

theorem hered (S : Set ℕ) : IsHereditary (Cls S) := by
  intro m n H G hG hHG
  rcases hG with hU | ⟨k, hkS, hn, hGk⟩
  · exact Or.inl (fun k hk => hU k (ind_trans hk hHG))
  · have hHk : IsInducedSubgraph H (Gr k) := ind_trans hHG hGk
    by_cases hm : m = Nsz k
    · exact Or.inr ⟨k, hkS, hm, hHk⟩
    · left
      intro j hj
      have hjk : IsInducedSubgraph (Gr j) (Gr k) := ind_trans hj hHk
      have hjeq : j = k := antichain hjk
      subst hjeq
      have h1 := ind_card hj
      have h2 := ind_card hHk
      omega

def memF (S : Set ℕ) (n : ℕ) : Finset (SG n) := Finset.univ.filter (fun H => Cls S n H)

def speed (S : Set ℕ) (n : ℕ) : ℕ := (memF S n).card

theorem mem_memF (S : Set ℕ) (n : ℕ) (H : SG n) : H ∈ memF S n ↔ Cls S n H := by
  simp [memF]

theorem flatMap_inj {α β : Type} (l : List α) (f g : α → List β)
    (hlen : ∀ a, (f a).length = (g a).length)
    (h : l.flatMap f = l.flatMap g) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (hlen x)
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact ih h2 a ha

theorem encode_inj (n : ℕ) : Function.Injective (encodeSimpleGraph : SG n → List Bool) := by
  intro G H h
  apply SG.ext'
  funext u v
  have h1 := flatMap_inj _ _ _ (fun a => by simp) h u (List.mem_finRange u)
  exact (List.map_inj_left.1 h1) v (List.mem_finRange v)

theorem hasSpeed (S : Set ℕ) : HasSpeed (Cls S) (speed S) := by
  intro n
  refine ⟨(memF S n).toList.map encodeSimpleGraph,
    (Finset.nodup_toList _).map (encode_inj n), by simp [speed], ?_⟩
  intro bs
  simp only [List.mem_map, Finset.mem_toList, mem_memF]

def Ufin (i : ℕ) : Finset (SG (Nsz i)) :=
  Finset.univ.filter (fun H => ∀ k, ¬ IsInducedSubgraph (Gr k) H)

def Ifin (i : ℕ) : Finset (SG (Nsz i)) :=
  Finset.univ.filter (fun H => IsInducedSubgraph H (Gr i))

theorem Ifin_odd (i : ℕ) : Odd (Ifin i).card := by
  have h : (Ifin i).card = Nat.card (MulAction.orbit (Equiv.Perm (Fin (Nsz i))) (Gr i)) := by
    rw [Ifin, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun H => (mem_orbit_iff (Gr i) H).symm))
  rw [h]
  exact orbit_odd i

theorem cls_at (S : Set ℕ) (i : ℕ) (H : SG (Nsz i)) :
    Cls S (Nsz i) H ↔ (∀ k, ¬ IsInducedSubgraph (Gr k) H) ∨ (i ∈ S ∧ IsInducedSubgraph H (Gr i)) := by
  constructor
  · rintro (hU | ⟨k, hkS, hn, hk⟩)
    · exact Or.inl hU
    · have hki : i = k := Nsz_inj hn
      subst hki
      exact Or.inr ⟨hkS, hk⟩
  · rintro (hU | ⟨hiS, hi⟩)
    · exact Or.inl hU
    · exact Or.inr ⟨i, hiS, rfl, hi⟩

theorem speed_at (S : Set ℕ) (i : ℕ) :
    speed S (Nsz i) = (Ufin i).card + (if i ∈ S then (Ifin i).card else 0) := by
  have hdisj : Disjoint (Ufin i) (Ifin i) := by
    rw [Finset.disjoint_left]
    intro H hU hI
    simp only [Ufin, Ifin, Finset.mem_filter, Finset.mem_univ, true_and] at hU hI
    exact hU i (ind_bij hI)
  by_cases hiS : i ∈ S
  · have : memF S (Nsz i) = Ufin i ∪ Ifin i := by
      ext H
      simp only [mem_memF, cls_at, Ufin, Ifin, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, hiS]
    rw [speed, this, Finset.card_union_of_disjoint hdisj]
    simp [hiS]
  · have : memF S (Nsz i) = Ufin i := by
      ext H
      simp only [mem_memF, cls_at, Ufin, Finset.mem_filter, Finset.mem_univ, true_and, hiS,
        false_and, or_false]
    rw [speed, this]
    simp [hiS]

/-! ### MC-finiteness data are countable -/

theorem linCombAux_mod (m : ℕ) (a b : ℕ → ℕ) : ∀ (cs : List ℕ) (idx : ℕ),
    (∀ k, idx ≤ k → k < idx + cs.length → a k % m = b k % m) →
    linCombAux a idx cs % m = linCombAux b idx cs % m
  | [], _, _ => rfl
  | c :: cs, idx, h => by
    have h0 : a idx ≡ b idx [MOD m] := h idx le_rfl (by simp)
    have ih : linCombAux a (idx + 1) cs ≡ linCombAux b (idx + 1) cs [MOD m] :=
      linCombAux_mod m a b cs (idx + 1)
        (fun k hk1 hk2 => h k (by omega) (by simp only [List.length_cons]; omega))
    simp only [linCombAux]
    exact (h0.mul_left c).add ih

theorem determ (m r p : ℕ) (cs : List ℕ) (hlen : cs.length = p) (a b : ℕ → ℕ)
    (ha : ∀ n, n ≥ r → a (n + p) % m = linComb cs a n % m)
    (hb : ∀ n, n ≥ r → b (n + p) % m = linComb cs b n % m)
    (hinit : ∀ n, n < r + p → a n % m = b n % m) : ∀ n, a n % m = b n % m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < r + p
    · exact hinit n hn
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + p := ⟨n - p, by omega⟩
      rw [ha k (by omega), hb k (by omega)]
      exact linCombAux_mod m a b cs k (fun j _ hj2 => ih j (by omega))

theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hf (fun n => !(f n n))
  have := congrFun hk k
  cases hfk : f k k <;> simp [hfk] at this

end

end LOG0182

open LOG0182 in
theorem BR.solution : DriveCurated.Batch273.SE1110.se1110_open_problem := by
  by_contra hcon
  have hall : ∀ S : Set ℕ, DriveCurated.Batch273.SE1110.IsMCFinite (speed S) := by
    intro S
    by_contra hS
    apply hcon
    unfold DriveCurated.Batch273.SE1110.se1110_open_problem
    exact ⟨Cls S, speed S, Or.inl (hered S), hasSpeed S, hS⟩
  choose r p cs _hp hlen hrec using fun g : ℕ → Bool => hall {k | g k = true} 2 (by norm_num)
  let F : (ℕ → Bool) → ℕ × ℕ × List ℕ × List ℕ := fun g =>
    (r g, p g, cs g, (List.range (r g + p g)).map (fun n => speed {k | g k = true} n % 2))
  have hF : Function.Injective F := by
    intro g g' h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [h1, h2] at h4
    have hinit := List.map_inj_left.1 h4
    have hagree : ∀ n, speed {k | g k = true} n % 2 = speed {k | g' k = true} n % 2 := by
      apply determ 2 (r g') (p g') (cs g') (hlen g') _ _ _ (hrec g')
      · intro n hn
        exact hinit n (List.mem_range.2 hn)
      · intro n hn
        have := hrec g n (by rw [h1]; exact hn)
        rw [h2, h3] at this
        exact this
    funext i
    have hc := Nat.odd_iff.1 (Ifin_odd i)
    have hi := hagree (Nsz i)
    rw [speed_at, speed_at] at hi
    cases hg : g i <;> cases hg' : g' i
    · rfl
    · exfalso
      simp [hg, hg'] at hi
      omega
    · exfalso
      simp [hg, hg'] at hi
      omega
    · rfl
  exact not_countable_nat_bool hF.countable
