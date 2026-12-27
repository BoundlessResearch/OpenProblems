import Boundless.Problems.Curated.TwoVertexConnectivityIdCertification
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Sort

namespace BRScratch0092

/-- Finite Ramsey statement for strictly increasing `K`-tuples. -/
def RamseyStmt (K : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] (m : ℕ), ∃ N : ℕ, ∀ χ : (Fin K → ℕ) → A,
    ∃ s : Fin m → ℕ, StrictMono s ∧ (∀ i, s i < N) ∧
      ∃ c : A, ∀ ι : Fin K → Fin m, StrictMono ι → χ (fun i => s (ι i)) = c

theorem ramsey_zero : RamseyStmt 0 := by
  intro A _ m
  refine ⟨m, fun χ => ⟨fun i => i.val, fun a b h => h, fun i => i.isLt, χ Fin.elim0, ?_⟩⟩
  intro ι _
  congr 1; funext i; exact i.elim0

theorem eh (K : ℕ) (hR : RamseyStmt K) (A : Type) [Fintype A] : ∀ L : ℕ, ∃ N : ℕ,
    ∀ χ : (Fin (K+1) → ℕ) → A, ∃ s : Fin L → ℕ, StrictMono s ∧ (∀ i, s i < N) ∧
      ∃ col : Fin L → A, ∀ j : Fin L, ∀ t : Fin K → Fin L, StrictMono t → (∀ i, j < t i) →
        χ (Fin.cons (s j) (fun i => s (t i))) = col j := by
  intro L
  induction L with
  | zero => exact ⟨0, fun χ => ⟨fun i => i.elim0, fun a _ _ => a.elim0, fun i => i.elim0,
      fun i => i.elim0, fun j => j.elim0⟩⟩
  | succ L ih =>
    obtain ⟨NL, hNL⟩ := ih
    obtain ⟨N', hN'⟩ := hR A NL
    refine ⟨N' + 1, fun χ => ?_⟩
    obtain ⟨r, hr, hrN, c0, hc0⟩ := hN' (fun t => χ (Fin.cons 0 (fun i => t i + 1)))
    let rr : ℕ → ℕ := fun x => if h : x < NL then r ⟨x, h⟩ + 1 else 0
    obtain ⟨s', hs', hs'N, col', hcol'⟩ := hNL (fun u => χ (fun i => rr (u i)))
    have hrr : ∀ j : Fin L, rr (s' j) = r ⟨s' j, hs'N j⟩ + 1 := by
      intro j; simp only [rr, hs'N j, dite_true]
    refine ⟨Fin.cons 0 (fun j => rr (s' j)), ?_, ?_, Fin.cons c0 col', ?_⟩
    · intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b => simp only [Fin.cons_zero, Fin.cons_succ, hrr]; omega
      | succ a =>
        cases b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ b =>
          simp only [Fin.cons_succ, hrr]
          have : s' a < s' b := hs' (Fin.succ_lt_succ_iff.mp hab)
          have := hr (show (⟨s' a, hs'N a⟩ : Fin NL) < ⟨s' b, hs'N b⟩ from this)
          omega
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp only [Fin.cons_succ, hrr]; have := hrN ⟨s' i, hs'N i⟩; omega
    · intro j t ht hjt
      -- write t i = succ (t' i)
      have hne : ∀ i, t i ≠ 0 := fun i h => by
        have := hjt i; rw [h] at this; exact Fin.not_lt_zero _ this
      let t' : Fin K → Fin L := fun i => (t i).pred (hne i)
      have ht' : ∀ i, t i = (t' i).succ := fun i => (Fin.succ_pred _ _).symm
      have ht'm : StrictMono t' := by
        intro a b hab
        have := ht hab
        rw [ht' a, ht' b] at this
        exact Fin.succ_lt_succ_iff.mp this
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        have := hc0 (fun i => ⟨s' (t' i), hs'N (t' i)⟩) (fun a b hab => hs' (ht'm hab))
        rw [← this]
        congr 1
        congr 1
        funext i
        rw [ht' i, Fin.cons_succ, hrr]
      | succ j =>
        simp only [Fin.cons_succ]
        have hj : ∀ i, j < t' i := by
          intro i
          have := hjt i
          rw [ht' i] at this
          exact Fin.succ_lt_succ_iff.mp this
        have := hcol' j t' ht'm hj
        rw [← this]
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ i => simp only [Fin.cons_succ]; rw [ht' i, Fin.cons_succ]

theorem ramsey_succ (K : ℕ) (hR : RamseyStmt K) : RamseyStmt (K+1) := by
  intro A _ m
  obtain ⟨N, hN⟩ := eh K hR A (Fintype.card A * m + 1)
  refine ⟨N, fun χ => ?_⟩
  obtain ⟨s, hs, hsN, col, hcol⟩ := hN χ
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin (Fintype.card A * m + 1)))) (t := (Finset.univ : Finset A))
    (f := col) (n := m) (fun _ _ => Finset.mem_univ _) (by simp)
  set F := Finset.univ.filter fun x => col x = c
  have hmF : m ≤ F.card := le_of_lt hc
  let jj : Fin m → Fin (Fintype.card A * m + 1) := fun i => F.orderEmbOfFin rfl (Fin.castLE hmF i)
  have hjj : StrictMono jj := fun a b hab => (F.orderEmbOfFin rfl).strictMono
    (show (Fin.castLE hmF a : Fin _) < Fin.castLE hmF b from hab)
  have hjjF : ∀ i, col (jj i) = c := fun i => by
    have := F.orderEmbOfFin_mem rfl (Fin.castLE hmF i)
    exact (Finset.mem_filter.mp this).2
  refine ⟨fun i => s (jj i), fun a b hab => hs (hjj hab), fun i => hsN _, c, ?_⟩
  intro ι hι
  have key := hcol (jj (ι 0)) (fun i => jj (ι i.succ)) (fun a b hab => hjj (hι (Fin.succ_lt_succ_iff.mpr hab)))
    (fun i => hjj (hι (Fin.succ_pos i)))
  rw [hjjF] at key
  rw [← key]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

theorem ramsey_fin : ∀ K, RamseyStmt K
  | 0 => ramsey_zero
  | K+1 => ramsey_succ K (ramsey_fin K)

end BRScratch0092

namespace BRScratch0092
open Boundless.Problems.Curated.TwoVertexConnectivityIdCertification
open Classical

/-- Graph on `Fin n` defined through positions `σ.symm x` and a relation on positions. -/
def pg {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : ℕ → ℕ → Prop) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (R (σ.symm x) (σ.symm y) ∨ R (σ.symm y) (σ.symm x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def cyc (n a b : ℕ) : Prop := b = a + 1 ∨ (a + 1 = n ∧ b = 0)

def vtx {n : ℕ} (hn : 0 < n) (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt _ hn⟩

theorem vtx_val {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) : (vtx hn a : ℕ) = a :=
  Nat.mod_eq_of_lt ha

theorem vtx_inj {n : ℕ} (hn : 0 < n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : vtx hn a = vtx hn b) : a = b := by
  have := congrArg Fin.val h
  rwa [vtx_val hn ha, vtx_val hn hb] at this

theorem vtx_self {n : ℕ} (hn : 0 < n) (x : Fin n) : vtx hn x.val = x :=
  Fin.ext (vtx_val hn x.isLt)

theorem pt_symm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    σ (vtx hn (σ.symm v).val) = v := by
  rw [vtx_self]; simp

theorem symm_pt {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) {a : ℕ} (ha : a < n) :
    ((σ.symm (σ (vtx hn a))) : ℕ) = a := by
  simp [vtx_val hn ha]

theorem adj_pt {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (R : ℕ → ℕ → Prop) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    (pg σ R).Adj (σ (vtx hn a)) (σ (vtx hn b)) ↔ a ≠ b ∧ (R a b ∨ R b a) := by
  show _ ≠ _ ∧ _ ↔ _
  rw [symm_pt hn σ ha, symm_pt hn σ hb]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by rw [h]), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (vtx_inj hn ha hb (σ.injective h)), h2⟩

theorem nbr_pair {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (R : ℕ → ℕ → Prop)
    {a a1 a2 : ℕ} (ha : a < n) (ha1 : a1 < n) (ha2 : a2 < n)
    (hR : ∀ b, b < n → ((a ≠ b ∧ (R a b ∨ R b a)) ↔ (b = a1 ∨ b = a2))) :
    (Finset.univ.filter fun y => (pg σ R).Adj (σ (vtx hn a)) y) =
      {σ (vtx hn a1), σ (vtx hn a2)} := by
  ext y
  rw [← pt_symm hn σ y]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [adj_pt hn σ R ha (σ.symm y).isLt, hR _ (σ.symm y).isLt]
  constructor
  · rintro (h | h) <;> [left; right] <;> rw [h]
  · rintro (h | h)
    · left
      have := vtx_inj hn (σ.symm y).isLt ha1 (σ.injective h)
      exact this
    · right
      exact vtx_inj hn (σ.symm y).isLt ha2 (σ.injective h)

theorem view_pair {n b I : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (R : ℕ → ℕ → Prop)
    (id : Fin n → Fin I) (cert : Fin n → Fin (2 ^ b))
    {a a1 a2 : ℕ} (ha : a < n) (ha1 : a1 < n) (ha2 : a2 < n)
    (hR : ∀ b, b < n → ((a ≠ b ∧ (R a b ∨ R b a)) ↔ (b = a1 ∨ b = a2))) :
    view (pg σ R) id cert (σ (vtx hn a)) =
      {(id (σ (vtx hn a1)), cert (σ (vtx hn a1))), (id (σ (vtx hn a2)), cert (σ (vtx hn a2)))} := by
  unfold view
  rw [nbr_pair hn σ R ha ha1 ha2 hR]
  simp [Finset.image_insert]

theorem view_congr_rel {n b I : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (R R' : ℕ → ℕ → Prop)
    (id : Fin n → Fin I) (cert : Fin n → Fin (2 ^ b)) {a : ℕ} (ha : a < n)
    (hR : ∀ b, b < n → ((R a b ∨ R b a) ↔ (R' a b ∨ R' b a))) :
    view (pg σ R) id cert (σ (vtx hn a)) = view (pg σ R') id cert (σ (vtx hn a)) := by
  unfold view
  congr 1
  ext y
  rw [← pt_symm hn σ y]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [adj_pt hn σ R ha (σ.symm y).isLt, adj_pt hn σ R' ha (σ.symm y).isLt, hR _ (σ.symm y).isLt]

/-- Graphs containing the Hamiltonian cycle through `σ` are 2-connected. -/
theorem cyc_two_conn {n : ℕ} (hn3 : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (R : ℕ → ℕ → Prop)
    (hR : ∀ a b, cyc n a b → R a b) : IsTwoConnected (pg σ R) := by
  have hn : 0 < n := by omega
  refine ⟨by omega, fun S hS => ?_⟩
  have hS1 : ∀ x ∈ S, ∀ y ∈ S, x = y := Finset.card_le_one.mp (by omega)
  obtain ⟨r, hr, hrS⟩ : ∃ r : ℕ, r < n ∧ ∀ x ∈ S, (σ.symm x : ℕ) = r := by
    by_cases h : S.Nonempty
    · obtain ⟨v, hv⟩ := h
      exact ⟨σ.symm v, (σ.symm v).isLt, fun x hx => by rw [hS1 x hx v hv]⟩
    · exact ⟨0, by omega, fun x hx => absurd ⟨x, hx⟩ h⟩
  let ap : ℕ → ℕ := fun t => if r + 1 + t < n then r + 1 + t else r + 1 + t - n
  have hap : ∀ t, t + 2 ≤ n → ap t < n ∧ ap t ≠ r := by
    intro t ht; simp only [ap]; split_ifs <;> omega
  let f : ℕ → Fin n := fun t => σ (vtx hn (ap t))
  have hfS : ∀ t, t + 2 ≤ n → f t ∉ S := by
    intro t ht hm
    have := hrS _ hm
    simp only [f] at this
    rw [symm_pt hn σ (hap t ht).1] at this
    exact (hap t ht).2 this
  have hadj : ∀ t, t + 3 ≤ n → (pg σ R).Adj (f t) (f (t+1)) := by
    intro t ht
    rw [adj_pt hn σ R (hap t (by omega)).1 (hap (t+1) (by omega)).1]
    refine ⟨?_, Or.inl (hR _ _ ?_)⟩
    · simp only [ap]; split_ifs <;> omega
    · simp only [ap, cyc]; split_ifs <;> omega
  have hreach : ∀ t (ht : t + 2 ≤ n), (deleteVerts (pg σ R) S).Reachable
      ⟨f 0, hfS 0 (by omega)⟩ ⟨f t, hfS t ht⟩ := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hadj t (by omega)))
  have hbase : ∀ x : {v : Fin n | v ∉ S}, (deleteVerts (pg σ R) S).Reachable
      ⟨f 0, hfS 0 (by omega)⟩ x := by
    rintro ⟨x, hx⟩
    set a := (σ.symm x : ℕ) with ha
    have hxa : x = σ (vtx hn a) := (pt_symm hn σ x).symm
    have han : a < n := (σ.symm x).isLt
    by_cases har : a = r
    · -- x is adjacent to f (n - 2)
      have h1 := hreach (n - 2) (by omega)
      refine h1.trans (SimpleGraph.Adj.reachable ?_)
      show (pg σ R).Adj (f (n-2)) x
      rw [hxa]
      simp only [f]
      rw [adj_pt hn σ R (hap (n-2) (by omega)).1 han]
      refine ⟨?_, Or.inl (hR _ _ ?_)⟩
      · simp only [ap]; split_ifs <;> omega
      · simp only [ap, cyc]; split_ifs <;> omega
    · have h1 := hreach (if r < a then a - r - 1 else a + n - r - 1) (by split_ifs <;> omega)
      convert h1 using 2
      rw [hxa]
      simp only [f, ap]
      congr 2
      split_ifs <;> omega
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y => (hbase x).symm.trans (hbase y), ⟨⟨f 0, hfS 0 (by omega)⟩⟩⟩

theorem reach_closed {V : Type} {G : SimpleGraph V} (Pd : V → Prop)
    (hcl : ∀ u v, G.Adj u v → Pd u → Pd v) {u v : V} (h : G.Reachable u v) (hu : Pd u) : Pd v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hcl _ _ hadj hu)

/-- The swapped relation: cycle edges `{A,A+1}`, `{B,B+1}` replaced by `{A,B+1}`, `{B,A+1}`. -/
def RH (n A B : ℕ) (ch : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  (cyc n a b ∧ a ≠ A ∧ a ≠ B) ∨ (a = A ∧ b = B + 1) ∨ (a = B ∧ b = A + 1) ∨ ch a b

def Rinst (n : ℕ) (ch : ℕ → ℕ → Prop) (a b : ℕ) : Prop := cyc n a b ∨ ch a b

theorem H_not {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (A B : ℕ) (ch : ℕ → ℕ → Prop)
    (hch : ∀ a b, ch a b → a = 0) (h1 : 1 ≤ A) (hAB : A + 1 ≤ B) (hBn : B + 2 ≤ n) :
    ¬ IsTwoConnected (pg σ (RH n A B ch)) := by
  rintro ⟨-, h⟩
  have hc := h {σ (vtx hn 0)} (by simp)
  have hx0 : σ (vtx hn (A+1)) ∉ ({σ (vtx hn 0)} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton]
    intro he
    have := vtx_inj hn (by omega) (by omega) (σ.injective he)
    omega
  have hy0 : σ (vtx hn 1) ∉ ({σ (vtx hn 0)} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton]
    intro he
    have := vtx_inj hn (by omega) (by omega) (σ.injective he)
    omega
  have hreach := hc.preconnected ⟨_, hx0⟩ ⟨_, hy0⟩
  let Pd : {v : Fin n | v ∉ ({σ (vtx hn 0)} : Finset (Fin n))} → Prop := fun z =>
    A + 1 ≤ (σ.symm z.1 : ℕ) ∧ (σ.symm z.1 : ℕ) ≤ B
  have hcl : ∀ u v, (deleteVerts (pg σ (RH n A B ch)) _).Adj u v → Pd u → Pd v := by
    intro u' v' hadj hPu
    obtain ⟨hu1, hu2⟩ := hPu
    have hadj' : (pg σ (RH n A B ch)).Adj u'.1 v'.1 := hadj
    have hv := v'.2
    set u := u'.1
    set v := v'.1
    have hv0 : (σ.symm v : ℕ) ≠ 0 := by
      intro h0
      apply hv
      simp only [Finset.mem_singleton]
      rw [← pt_symm hn σ v, h0]
    obtain ⟨-, hr⟩ := hadj'
    show A + 1 ≤ (σ.symm v : ℕ) ∧ (σ.symm v : ℕ) ≤ B
    have hun := (σ.symm u).isLt
    have hvn := (σ.symm v).isLt
    rcases hr with hr | hr
    · rcases hr with ⟨hc, h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | hc
      · unfold cyc at hc; omega
      · omega
      · omega
      · have := hch _ _ hc; omega
    · rcases hr with ⟨hc, h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | hc
      · unfold cyc at hc; omega
      · omega
      · omega
      · have := hch _ _ hc; omega
  have := reach_closed Pd hcl hreach ⟨by rw [symm_pt hn σ (by omega)], by rw [symm_pt hn σ (by omega)]; omega⟩
  obtain ⟨h5, -⟩ := this
  simp only [symm_pt hn σ (show 1 < n by omega)] at h5
  omega

/-- Extending an injective map from the first `K` points to a permutation. -/
theorem perm_ext {K n : ℕ} (hn : 0 < n) (hKn : K ≤ n) (f : Fin K → Fin n)
    (hf : Function.Injective f) : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin K, σ (vtx hn i) = f i := by
  let e : {x : Fin n // x.val < K} ≃ {y : Fin n // y ∈ Set.range f} :=
    Equiv.ofBijective (fun x => ⟨f ⟨x.1.val, x.2⟩, ⟨_, rfl⟩⟩) ⟨fun x y h => by
      have := hf (congrArg Subtype.val h)
      exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val this)),
      fun ⟨y, ⟨i, hi⟩⟩ => ⟨⟨⟨i.val, by omega⟩, i.isLt⟩, Subtype.ext (by simp [← hi])⟩⟩
  refine ⟨e.extendSubtype, fun i => ?_⟩
  have hi : (vtx hn i).val < K := by rw [vtx_val hn (by omega)]; exact i.isLt
  rw [Equiv.extendSubtype_apply_of_mem e _ hi]
  show f ⟨(vtx hn (i : ℕ)).val, hi⟩ = f i
  congr 1
  exact Fin.ext (vtx_val hn (by omega))

end BRScratch0092

namespace BRScratch0092
open Boundless.Problems.Curated.TwoVertexConnectivityIdCertification
open Classical

/-- Chords from position `0` (role `u_0`) to the positions of `w_r`, `P ≤ r < 2P`. -/
def ch (P a b : ℕ) : Prop := a = 0 ∧ b % 3 = 2 ∧ 3 * P + 2 ≤ b ∧ b < 6 * P

/-- Role (position in the identifier order) of the vertex with path index `i`. -/
def posN (Q i : ℕ) : ℕ :=
  if i % 3 = 0 then i / 3 else if i % 3 = 1 then Q + i / 3 else 2 * Q + i / 3

theorem posN_lt (Q i : ℕ) (hi : i < 3 * Q) : posN Q i < 3 * Q := by
  unfold posN; split_ifs <;> omega

theorem posN_inj (Q i j : ℕ) (hi : i < 3 * Q) (hj : j < 3 * Q) (h : posN Q i = posN Q j) :
    i = j := by
  unfold posN at h; split_ifs at h <;> omega

theorem posN0 (Q t : ℕ) : posN Q (3 * t) = t := by unfold posN; split_ifs <;> omega
theorem posN1 (Q t : ℕ) : posN Q (3 * t + 1) = Q + t := by unfold posN; split_ifs <;> omega
theorem posN2 (Q t : ℕ) : posN Q (3 * t + 2) = 2 * Q + t := by unfold posN; split_ifs <;> omega

def ia (Q q q' p : ℕ) : ℕ :=
  if p < Q + q then 2 * p else if p = Q + q then 2 * (Q + q')
  else if p < 2 * Q + q - 1 then 2 * (Q + q') + (p - Q - q) else 2 * p
def ib (q q' p : ℕ) : ℕ := if p < q' then p else if p = q' then 2 * q else 2 * p
def ic (Q q q' p : ℕ) : ℕ :=
  if p ≤ q' then 2 * p else if p < Q + q' then 2 * q' + (p - q')
  else if p = Q + q' then 2 * (Q + q) else 2 * p
def id' (Q q q' p : ℕ) : ℕ :=
  if p < q then 2 * p else if p = q then 2 * q' else if p < Q + q then 2 * q' + (p - q) else 2 * p


theorem ia_mono (Q q q' : ℕ) (h : 1 ≤ q ∧ q < q' ∧ q' ≤ 2 * q ∧ 2 * q' < Q) : ∀ a b, a < b → b < 3 * Q → ia Q q q' a < ia Q q q' b := by
  intro a b hab hb; unfold ia; split_ifs <;> omega
theorem ia_bd (Q q q' : ℕ) (h : 1 ≤ q ∧ q < q' ∧ q' ≤ 2 * q ∧ 2 * q' < Q) : ∀ p, p < 3 * Q → ia Q q q' p < 2 * (3 * Q) := by
  intro p hp; unfold ia; split_ifs <;> omega
theorem ib_mono (Q q q' : ℕ) (h : 1 ≤ q ∧ q < q' ∧ q' ≤ 2 * q ∧ 2 * q' < Q) : ∀ a b, a < b → b < 3 * Q → ib q q' a < ib q q' b := by
  intro a b hab hb; unfold ib; split_ifs <;> omega
theorem ib_bd (Q q q' : ℕ) (h : 1 ≤ q ∧ q < q' ∧ q' ≤ 2 * q ∧ 2 * q' < Q) : ∀ p, p < 3 * Q → ib q q' p < 2 * (3 * Q) := by
  intro p hp; unfold ib; split_ifs <;> omega
theorem ic_mono (Q q q' : ℕ) (h : 1 ≤ q ∧ q < q' ∧ q' ≤ 2 * q ∧ 2 * q' < Q) : ∀ a b, a < b → b < 3 * Q → ic Q q q' a < ic Q q q' b := by
  intro a b hab hb; unfold ic; split_ifs <;> omega
theorem ic_bd (Q q q' : ℕ) (h : 1 ≤ q ∧ q < q' ∧ q' ≤ 2 * q ∧ 2 * q' < Q) : ∀ p, p < 3 * Q → ic Q q q' p < 2 * (3 * Q) := by
  intro p hp; unfold ic; split_ifs <;> omega
theorem id_mono (Q q q' : ℕ) (h : 1 ≤ q ∧ q < q' ∧ q' ≤ 2 * q ∧ 2 * q' < Q) : ∀ a b, a < b → b < 3 * Q → id' Q q q' a < id' Q q q' b := by
  intro a b hab hb; unfold id'; split_ifs <;> omega
theorem id_bd (Q q q' : ℕ) (h : 1 ≤ q ∧ q < q' ∧ q' ≤ 2 * q ∧ 2 * q' < Q) : ∀ p, p < 3 * Q → id' Q q q' p < 2 * (3 * Q) := by
  intro p hp; unfold id'; split_ifs <;> omega
theorem rel_same (n A B P a : ℕ) (hA : A % 3 = 0) (hB : B % 3 = 0)
    (h2 : A + 3 ≤ B) (h3 : B + 3 ≤ n) (ha : a ≠ A ∧ a ≠ A + 1 ∧ a ≠ B ∧ a ≠ B + 1) (b : ℕ) :
    (RH n A B (ch P) a b ∨ RH n A B (ch P) b a) ↔
      (Rinst n (ch P) a b ∨ Rinst n (ch P) b a) := by
  have k1 : RH n A B (ch P) a b ↔ Rinst n (ch P) a b := by
    unfold RH Rinst
    constructor
    · rintro (⟨hc, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | hc)
      · exact Or.inl hc
      · omega
      · omega
      · exact Or.inr hc
    · rintro (hc | hc)
      · exact Or.inl ⟨hc, ha.1, ha.2.2.1⟩
      · exact Or.inr (Or.inr (Or.inr hc))
  have k2 : RH n A B (ch P) b a ↔ Rinst n (ch P) b a := by
    unfold RH Rinst
    constructor
    · rintro (⟨hc, -, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | hc)
      · exact Or.inl hc
      · omega
      · omega
      · exact Or.inr hc
    · rintro (hc | hc)
      · left
        unfold cyc at hc
        refine ⟨by unfold cyc; omega, ?_, ?_⟩ <;> omega
      · exact Or.inr (Or.inr (Or.inr hc))
  rw [k1, k2]

theorem main : Goal := by
  intro c b hc hall
  obtain ⟨P, hP⟩ : ∃ P, P = 4 ^ b + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4 * P := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * Q := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := ramsey_fin K (Fin K → Fin (2 ^ b)) (2 * K)
  obtain ⟨n, hn_def⟩ : ∃ n, n = N + K + 3 := ⟨_, rfl⟩
  have hn : 0 < n := by omega
  obtain ⟨V, hV⟩ := hall n (by omega)
  have hnc : n ≤ n ^ c := Nat.le_self_pow (by omega) n
  let idf : Fin n → Fin (n ^ c) := Fin.castLE hnc
  have hinj : Function.Injective idf := Fin.castLE_injective hnc
  have hcomp : ∀ σ : Equiv.Perm (Fin n), ∃ cert : Fin n → Fin (2 ^ b),
      ∀ v, V (idf v) (cert v) (view (pg σ (Rinst n (ch P))) idf cert v) = true :=
    fun σ => (hV _ idf hinj).mp (cyc_two_conn (by omega) σ _ (fun a b h => Or.inl h))
  choose certOf hcertOf using hcomp
  have hKQ : K = 3 * Q := hK
  let posF : Fin K → Fin K := fun i => ⟨posN Q i.1, by have := i.2; have := posN_lt Q i.1 (by omega); omega⟩
  have hsig : ∀ e : Fin K → ℕ, ∃ σ : Equiv.Perm (Fin n), StrictMono e → (∀ i, e i < n) →
      ∀ i : Fin K, σ (vtx hn i) = vtx hn (e (posF i)) := by
    intro e
    by_cases h : StrictMono e ∧ ∀ i, e i < n
    · obtain ⟨σ, hσ⟩ := perm_ext hn (by omega) (fun i => vtx hn (e (posF i))) (by
        intro i j hij
        have h1 := vtx_inj hn (h.2 _) (h.2 _) hij
        have h2 := h.1.injective h1
        have h3 : posN Q i.1 = posN Q j.1 := congrArg Fin.val h2
        exact Fin.ext (posN_inj Q _ _ (by omega) (by omega) h3))
      exact ⟨σ, fun _ _ => hσ⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose sigOf hsigOf using hsig
  obtain ⟨s, hs, hsN, lam, hlam⟩ :=
    hN (fun e p => certOf (sigOf e) (vtx hn (e p)))
  let S : ℕ → ℕ := fun x => if h : x < 2 * K then s ⟨x, h⟩ else 0
  let lamN : ℕ → Fin (2 ^ b) := fun p => if h : p < K then lam ⟨p, h⟩ else 0
  have inst : ∀ ι : ℕ → ℕ, (∀ a b, a < b → b < K → ι a < ι b) → (∀ p, p < K → ι p < 2 * K) →
      ∃ σ : Equiv.Perm (Fin n), ∃ cr : Fin n → Fin (2 ^ b),
        (∀ v, V (idf v) (cr v) (view (pg σ (Rinst n (ch P))) idf cr v) = true) ∧
        (∀ j, j < K → σ (vtx hn j) = vtx hn (S (ι (posN Q j)))) ∧
        (∀ j, j < K → cr (σ (vtx hn j)) = lamN (posN Q j)) := by
    intro ι hmono hbd
    let ιF : Fin K → Fin (2 * K) := fun p => ⟨ι p, hbd p p.2⟩
    have hιF : StrictMono ιF := fun a b hab => hmono _ _ hab b.2
    let e : Fin K → ℕ := fun i => s (ιF i)
    have he : StrictMono e := hs.comp hιF
    have heN : ∀ i, e i < n := fun i => by have := hsN (ιF i); show s (ιF i) < n; omega
    have hσ : ∀ j, j < K → sigOf e (vtx hn j) = vtx hn (S (ι (posN Q j))) := by
      intro j hj
      have := hsigOf e he heN ⟨j, hj⟩
      rw [this]
      have hpj : posN Q j < K := by have := posN_lt Q j (by omega); omega
      simp only [e, ιF, posF, S, hbd _ hpj, ↓reduceDIte]
    refine ⟨sigOf e, certOf (sigOf e), hcertOf _, hσ, ?_⟩
    intro j hj
    have hpj : posN Q j < K := by have := posN_lt Q j (by omega); omega
    rw [hσ j hj]
    have := congrFun (hlam ιF hιF) ⟨posN Q j, hpj⟩
    simp only [lamN, hpj, ↓reduceDIte, ← this, S, hbd _ hpj]
    rfl
  -- the pigeonhole step and the fooling graph
  have key : ∀ q q', P ≤ q → q < q' → q' < 2 * P → lamN q = lamN q' →
      lamN (Q + q) = lamN (Q + q') → False := by
    intro q q' hq1 hq2 hq3 hu hv
    have hP1 : 1 ≤ P := by omega
    have g1 : 1 ≤ q := by omega
    have g3 : q' ≤ 2 * q := by omega
    have g4 : 2 * q' < Q := by omega
    obtain ⟨σ1, c1, hc1, hσ1, hcp1⟩ := inst (fun p => 2 * p) (fun a b h _ => by omega)
      (fun p hp => by omega)
    obtain ⟨σa, ca, hca, hσa, hcpa⟩ := inst (ia Q q q')
      (fun a b h hb => ia_mono Q q q' ⟨g1, hq2, g3, g4⟩ a b h (by omega))
      (fun p hp => by have := ia_bd Q q q' ⟨g1, hq2, g3, g4⟩ p (by omega); omega)
    obtain ⟨σb, cb, hcb, hσb, hcpb⟩ := inst (ib q q')
      (fun a b h hb => ib_mono Q q q' ⟨g1, hq2, g3, g4⟩ a b h (by omega))
      (fun p hp => by have := ib_bd Q q q' ⟨g1, hq2, g3, g4⟩ p (by omega); omega)
    obtain ⟨σc, cc, hcc, hσc, hcpc⟩ := inst (ic Q q q')
      (fun a b h hb => ic_mono Q q q' ⟨g1, hq2, g3, g4⟩ a b h (by omega))
      (fun p hp => by have := ic_bd Q q q' ⟨g1, hq2, g3, g4⟩ p (by omega); omega)
    obtain ⟨σd, cd, hcd, hσd, hcpd⟩ := inst (id' Q q q')
      (fun a b h hb => id_mono Q q q' ⟨g1, hq2, g3, g4⟩ a b h (by omega))
      (fun p hp => by have := id_bd Q q q' ⟨g1, hq2, g3, g4⟩ p (by omega); omega)
    let H := pg σ1 (RH n (3 * q) (3 * q') (ch P))
    have hacc : ∀ v, V (idf v) (c1 v) (view H idf c1 v) = true := by
      intro v
      rw [← pt_symm hn σ1 v]
      have han : ((σ1.symm v : Fin n) : ℕ) < n := (σ1.symm v).isLt
      generalize ((σ1.symm v : Fin n) : ℕ) = a at han ⊢
      by_cases hmod : a = 3 * q ∨ a = 3 * q + 1 ∨ a = 3 * q' ∨ a = 3 * q' + 1
      · rcases hmod with rfl | rfl | rfl | rfl
        · -- u_q, from instance a
          rw [view_pair hn σ1 _ idf c1 (a1 := 3 * (q - 1) + 2) (a2 := 3 * q' + 1) (by omega)
            (by omega) (by omega) (fun b hb => by unfold RH cyc ch; omega)]
          have hh := hca (σa (vtx hn (3 * q)))
          rw [view_pair hn σa _ idf ca (a1 := 3 * (q - 1) + 2) (a2 := 3 * q + 1) (by omega)
            (by omega) (by omega) (fun b hb => by unfold Rinst cyc ch; omega)] at hh
          rw [hcpa _ (by omega), hcpa _ (by omega), hcpa _ (by omega)] at hh
          rw [hcp1 _ (by omega), hcp1 _ (by omega), hcp1 _ (by omega)]
          rw [hσ1 _ (by omega), hσ1 _ (by omega), hσ1 _ (by omega)]
          rw [hσa _ (by omega), hσa _ (by omega), hσa _ (by omega)] at hh
          simp only [posN0, posN1, posN2] at hh ⊢
          have e1 : ia Q q q' q = 2 * q := by unfold ia; split_ifs <;> omega
          have e2 : ia Q q q' (2 * Q + (q - 1)) = 2 * (2 * Q + (q - 1)) := by
            unfold ia; split_ifs <;> omega
          have e3 : ia Q q q' (Q + q) = 2 * (Q + q') := by unfold ia; split_ifs <;> omega
          rw [e1, e2, e3] at hh
          rw [← hv]
          exact hh
        · -- v_q, from instance d
          rw [view_pair hn σ1 _ idf c1 (a1 := 3 * q') (a2 := 3 * q + 2) (by omega)
            (by omega) (by omega) (fun b hb => by unfold RH cyc ch; omega)]
          have hh := hcd (σd (vtx hn (3 * q + 1)))
          rw [view_pair hn σd _ idf cd (a1 := 3 * q) (a2 := 3 * q + 2) (by omega)
            (by omega) (by omega) (fun b hb => by unfold Rinst cyc ch; omega)] at hh
          rw [hcpd _ (by omega), hcpd _ (by omega), hcpd _ (by omega)] at hh
          rw [hcp1 _ (by omega), hcp1 _ (by omega), hcp1 _ (by omega)]
          rw [hσ1 _ (by omega), hσ1 _ (by omega), hσ1 _ (by omega)]
          rw [hσd _ (by omega), hσd _ (by omega), hσd _ (by omega)] at hh
          simp only [posN0, posN1, posN2] at hh ⊢
          have e1 : id' Q q q' (Q + q) = 2 * (Q + q) := by unfold id'; split_ifs <;> omega
          have e2 : id' Q q q' q = 2 * q' := by unfold id'; split_ifs <;> omega
          have e3 : id' Q q q' (2 * Q + q) = 2 * (2 * Q + q) := by
            unfold id'; split_ifs <;> omega
          rw [e1, e2, e3] at hh
          rw [← hu]
          exact hh
        · -- u_q', from instance c
          rw [view_pair hn σ1 _ idf c1 (a1 := 3 * (q' - 1) + 2) (a2 := 3 * q + 1) (by omega)
            (by omega) (by omega) (fun b hb => by unfold RH cyc ch; omega)]
          have hh := hcc (σc (vtx hn (3 * q')))
          rw [view_pair hn σc _ idf cc (a1 := 3 * (q' - 1) + 2) (a2 := 3 * q' + 1) (by omega)
            (by omega) (by omega) (fun b hb => by unfold Rinst cyc ch; omega)] at hh
          rw [hcpc _ (by omega), hcpc _ (by omega), hcpc _ (by omega)] at hh
          rw [hcp1 _ (by omega), hcp1 _ (by omega), hcp1 _ (by omega)]
          rw [hσ1 _ (by omega), hσ1 _ (by omega), hσ1 _ (by omega)]
          rw [hσc _ (by omega), hσc _ (by omega), hσc _ (by omega)] at hh
          simp only [posN0, posN1, posN2] at hh ⊢
          have e1 : ic Q q q' q' = 2 * q' := by unfold ic; split_ifs <;> omega
          have e2 : ic Q q q' (2 * Q + (q' - 1)) = 2 * (2 * Q + (q' - 1)) := by
            unfold ic; split_ifs <;> omega
          have e3 : ic Q q q' (Q + q') = 2 * (Q + q) := by unfold ic; split_ifs <;> omega
          rw [e1, e2, e3] at hh
          rw [hv]
          exact hh
        · -- v_q', from instance b
          rw [view_pair hn σ1 _ idf c1 (a1 := 3 * q) (a2 := 3 * q' + 2) (by omega)
            (by omega) (by omega) (fun b hb => by unfold RH cyc ch; omega)]
          have hh := hcb (σb (vtx hn (3 * q' + 1)))
          rw [view_pair hn σb _ idf cb (a1 := 3 * q') (a2 := 3 * q' + 2) (by omega)
            (by omega) (by omega) (fun b hb => by unfold Rinst cyc ch; omega)] at hh
          rw [hcpb _ (by omega), hcpb _ (by omega), hcpb _ (by omega)] at hh
          rw [hcp1 _ (by omega), hcp1 _ (by omega), hcp1 _ (by omega)]
          rw [hσ1 _ (by omega), hσ1 _ (by omega), hσ1 _ (by omega)]
          rw [hσb _ (by omega), hσb _ (by omega), hσb _ (by omega)] at hh
          simp only [posN0, posN1, posN2] at hh ⊢
          have e1 : ib q q' (Q + q') = 2 * (Q + q') := by unfold ib; split_ifs <;> omega
          have e2 : ib q q' q' = 2 * q := by unfold ib; split_ifs <;> omega
          have e3 : ib q q' (2 * Q + q') = 2 * (2 * Q + q') := by unfold ib; split_ifs <;> omega
          rw [e1, e2, e3] at hh
          rw [hu]
          exact hh
      · rw [show view H idf c1 (σ1 (vtx hn a)) = view (pg σ1 (Rinst n (ch P))) idf c1
            (σ1 (vtx hn a)) from view_congr_rel hn σ1 _ _ idf c1 han
              (fun b _ => rel_same n (3 * q) (3 * q') P a (by omega) (by omega)
                (by omega) (by omega) (by omega) b)]
        exact hc1 _
    have h2 : IsTwoConnected H := (hV H idf hinj).mpr ⟨c1, hacc⟩
    exact H_not hn σ1 (3 * q) (3 * q') (ch P) (fun a b h => h.1) (by omega) (by omega)
      (by omega) h2
  have hcard : Fintype.card (Fin (2 ^ b) × Fin (2 ^ b)) < Fintype.card (Fin P) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have : 2 ^ b * 2 ^ b = 4 ^ b := by rw [← mul_pow]; rfl
    omega
  obtain ⟨x, y, hxy, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin P => (lamN (P + j), lamN (Q + (P + j)))) hcard
  simp only [Prod.mk.injEq] at hg
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key (P + x) (P + y) (by omega) (by have : (x : ℕ) < y := h; omega) (by omega) hg.1 hg.2
  · exact key (P + y) (P + x) (by omega) (by have : (y : ℕ) < x := h; omega) (by omega) hg.1.symm
      hg.2.symm

end BRScratch0092

theorem BR.solution : Boundless.Problems.Curated.TwoVertexConnectivityIdCertification.Goal :=
  BRScratch0092.main
