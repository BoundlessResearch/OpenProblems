import Boundless.Problems.Curated.VectorVsScalarNetworkCoding
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Boundless.Problems.Curated.VectorVsScalarNetworkCoding

namespace VSNet

def EAl : List ℕ := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 14, 14, 15]
def EBl : List ℕ := [1, 2, 3, 4, 2, 3, 4, 6, 7, 9, 11, 12, 16, 3, 4, 8, 9, 10, 14, 15, 16, 4, 5, 6, 10, 11, 13, 15, 5, 7, 8, 12, 13, 14, 6, 7, 8, 10, 13, 16, 7, 9, 10, 11, 14, 8, 9, 12, 15, 9, 10, 11, 14, 10, 13, 16, 12, 15, 12, 13, 15, 16, 13, 14, 16, 14, 15, 15, 16, 16]
def EA (j : ℕ) : ℕ := EAl.getD j 0
def EB (j : ℕ) : ℕ := EBl.getD j 0

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem key :
    ∀ x5 : Fin 5,
    x5 ≠ 3 →
    x5 ≠ 4 →
    ∀ x6 : Fin 5,
    x6 ≠ 1 →
    x6 ≠ 3 →
    x6 ≠ x5 →
    ∀ x7 : Fin 5,
    x7 ≠ 1 →
    x7 ≠ 4 →
    x7 ≠ x5 →
    x7 ≠ x6 →
    ∀ x8 : Fin 5,
    x8 ≠ 2 →
    x8 ≠ 4 →
    x8 ≠ x5 →
    x8 ≠ x7 →
    ∀ x9 : Fin 5,
    x9 ≠ 1 →
    x9 ≠ 2 →
    x9 ≠ x6 →
    x9 ≠ x7 →
    x9 ≠ x8 →
    ∀ x10 : Fin 5,
    x10 ≠ 2 →
    x10 ≠ 3 →
    x10 ≠ x5 →
    x10 ≠ x6 →
    x10 ≠ x8 →
    x10 ≠ x9 →
    ∀ x11 : Fin 5,
    x11 ≠ 1 →
    x11 ≠ 3 →
    x11 ≠ x6 →
    x11 ≠ x8 →
    ∀ x12 : Fin 5,
    x12 ≠ 1 →
    x12 ≠ 4 →
    x12 ≠ x7 →
    x12 ≠ x10 →
    x12 ≠ x11 →
    ∀ x13 : Fin 5,
    x13 ≠ 3 →
    x13 ≠ 4 →
    x13 ≠ x5 →
    x13 ≠ x9 →
    x13 ≠ x11 →
    x13 ≠ x12 →
    ∀ x14 : Fin 5,
    x14 ≠ 2 →
    x14 ≠ 4 →
    x14 ≠ x6 →
    x14 ≠ x8 →
    x14 ≠ x12 →
    x14 ≠ x13 →
    ∀ x15 : Fin 5,
    x15 ≠ 2 →
    x15 ≠ 3 →
    x15 ≠ x7 →
    x15 ≠ x10 →
    x15 ≠ x11 →
    x15 ≠ x13 →
    x15 ≠ x14 →
    ∀ x16 : Fin 5,
    x16 ≠ 1 →
    x16 ≠ 2 →
    x16 ≠ x5 →
    x16 ≠ x9 →
    x16 ≠ x11 →
    x16 ≠ x12 →
    x16 ≠ x14 →
    x16 ≠ x15 →
    False := by
  decide +kernel

theorem noColor (f : ℕ → Fin 5) (hE : ∀ j : Fin 70, f (EA j) ≠ f (EB j)) : False := by
-- clique facts
  have c01 : f 0 ≠ f 1 := hE ⟨0, by decide⟩
  have c02 : f 0 ≠ f 2 := hE ⟨1, by decide⟩
  have c03 : f 0 ≠ f 3 := hE ⟨2, by decide⟩
  have c04 : f 0 ≠ f 4 := hE ⟨3, by decide⟩
  have c12 : f 1 ≠ f 2 := hE ⟨4, by decide⟩
  have c13 : f 1 ≠ f 3 := hE ⟨5, by decide⟩
  have c14 : f 1 ≠ f 4 := hE ⟨6, by decide⟩
  have c23 : f 2 ≠ f 3 := hE ⟨13, by decide⟩
  have c24 : f 2 ≠ f 4 := hE ⟨14, by decide⟩
  have c34 : f 3 ≠ f 4 := hE ⟨21, by decide⟩
  let g : Fin 5 → Fin 5 := fun i => f i.val
  have hg : Function.Injective g := by
    intro i i' h
    by_contra hne
    fin_cases i <;> fin_cases i' <;> simp_all [g]
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  let f' : ℕ → Fin 5 := fun x => σ.symm (f x)
  have hc : ∀ i : Fin 5, f' i.val = i := fun i => Equiv.ofBijective_symm_apply_apply g _ i
  have hc0 : f' 0 = 0 := hc 0
  have hc1 : f' 1 = 1 := hc 1
  have hc2 : f' 2 = 2 := hc 2
  have hc3 : f' 3 = 3 := hc 3
  have hc4 : f' 4 = 4 := hc 4
  have hE' : ∀ j : Fin 70, f' (EA j) ≠ f' (EB j) := fun j h => hE j (σ.symm.injective h)
  exact key
    (f' 5)
    (fun h => hE' ⟨22, by decide⟩ (hc3.trans h.symm))
    (fun h => hE' ⟨28, by decide⟩ (hc4.trans h.symm))
    (f' 6)
    (fun h => hE' ⟨7, by decide⟩ (hc1.trans h.symm))
    (fun h => hE' ⟨23, by decide⟩ (hc3.trans h.symm))
    (hE' ⟨34, by decide⟩).symm
    (f' 7)
    (fun h => hE' ⟨8, by decide⟩ (hc1.trans h.symm))
    (fun h => hE' ⟨29, by decide⟩ (hc4.trans h.symm))
    (hE' ⟨35, by decide⟩).symm
    (hE' ⟨40, by decide⟩).symm
    (f' 8)
    (fun h => hE' ⟨15, by decide⟩ (hc2.trans h.symm))
    (fun h => hE' ⟨30, by decide⟩ (hc4.trans h.symm))
    (hE' ⟨36, by decide⟩).symm
    (hE' ⟨45, by decide⟩).symm
    (f' 9)
    (fun h => hE' ⟨9, by decide⟩ (hc1.trans h.symm))
    (fun h => hE' ⟨16, by decide⟩ (hc2.trans h.symm))
    (hE' ⟨41, by decide⟩).symm
    (hE' ⟨46, by decide⟩).symm
    (hE' ⟨49, by decide⟩).symm
    (f' 10)
    (fun h => hE' ⟨17, by decide⟩ (hc2.trans h.symm))
    (fun h => hE' ⟨24, by decide⟩ (hc3.trans h.symm))
    (hE' ⟨37, by decide⟩).symm
    (hE' ⟨42, by decide⟩).symm
    (hE' ⟨50, by decide⟩).symm
    (hE' ⟨53, by decide⟩).symm
    (f' 11)
    (fun h => hE' ⟨10, by decide⟩ (hc1.trans h.symm))
    (fun h => hE' ⟨25, by decide⟩ (hc3.trans h.symm))
    (hE' ⟨43, by decide⟩).symm
    (hE' ⟨51, by decide⟩).symm
    (f' 12)
    (fun h => hE' ⟨11, by decide⟩ (hc1.trans h.symm))
    (fun h => hE' ⟨31, by decide⟩ (hc4.trans h.symm))
    (hE' ⟨47, by decide⟩).symm
    (hE' ⟨56, by decide⟩).symm
    (hE' ⟨58, by decide⟩).symm
    (f' 13)
    (fun h => hE' ⟨26, by decide⟩ (hc3.trans h.symm))
    (fun h => hE' ⟨32, by decide⟩ (hc4.trans h.symm))
    (hE' ⟨38, by decide⟩).symm
    (hE' ⟨54, by decide⟩).symm
    (hE' ⟨59, by decide⟩).symm
    (hE' ⟨62, by decide⟩).symm
    (f' 14)
    (fun h => hE' ⟨18, by decide⟩ (hc2.trans h.symm))
    (fun h => hE' ⟨33, by decide⟩ (hc4.trans h.symm))
    (hE' ⟨44, by decide⟩).symm
    (hE' ⟨52, by decide⟩).symm
    (hE' ⟨63, by decide⟩).symm
    (hE' ⟨65, by decide⟩).symm
    (f' 15)
    (fun h => hE' ⟨19, by decide⟩ (hc2.trans h.symm))
    (fun h => hE' ⟨27, by decide⟩ (hc3.trans h.symm))
    (hE' ⟨48, by decide⟩).symm
    (hE' ⟨57, by decide⟩).symm
    (hE' ⟨60, by decide⟩).symm
    (hE' ⟨66, by decide⟩).symm
    (hE' ⟨67, by decide⟩).symm
    (f' 16)
    (fun h => hE' ⟨12, by decide⟩ (hc1.trans h.symm))
    (fun h => hE' ⟨20, by decide⟩ (hc2.trans h.symm))
    (hE' ⟨39, by decide⟩).symm
    (hE' ⟨55, by decide⟩).symm
    (hE' ⟨61, by decide⟩).symm
    (hE' ⟨64, by decide⟩).symm
    (hE' ⟨68, by decide⟩).symm
    (hE' ⟨69, by decide⟩).symm


theorem hEdge : ∀ j : Fin 70, EA j < 17 ∧ EB j < 17 ∧ EA j < EB j := by decide +kernel

theorem edge_bounds (j : ℕ) (hj : j < 70) : EA j < 17 ∧ EB j < 17 ∧ EA j < EB j := hEdge ⟨j, hj⟩

/-- Arcs: source `0` to middle nodes `1..17`; middle nodes `1 + EA e`, `1 + EB e` to terminal `18 + e`. -/
def adjP (u v : Fin 88) : Prop :=
  (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 17) ∨
  (18 ≤ v.val ∧ (u.val = 1 + EA (v.val - 18) ∨ u.val = 1 + EB (v.val - 18)))

def G : DiGraph 88 where
  adj := adjP
  loopless := by
    intro u h
    have hu := u.isLt
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2 | h2⟩
    · omega
    · have := edge_bounds (u.val - 18) (by omega); omega
    · have := edge_bounds (u.val - 18) (by omega); omega

def layer (u : Fin 88) : ℕ := if u.val = 0 then 0 else if u.val ≤ 17 then 1 else 2

theorem layer_lt {u v : Fin 88} (h : G.adj u v) : layer u < layer v := by
  have hv := v.isLt
  unfold layer
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩
  · split_ifs <;> omega
  · have := edge_bounds (v.val - 18) (by omega); split_ifs <;> omega
  · have := edge_bounds (v.val - 18) (by omega); split_ifs <;> omega

theorem tg_layer {a b : Fin 88} (hT : Relation.TransGen G.adj a b) : layer a < layer b := by
  induction hT with
  | single h => exact layer_lt h
  | tail _ h ih => exact lt_trans ih (layer_lt h)

theorem acyclic : Acyclic G := by
  intro u v huv hT
  have h1 := layer_lt huv
  have h2 := tg_layer hT
  omega

def T : Finset (Fin 88) := Finset.univ.filter (fun v : Fin 88 => 18 ≤ v.val)

theorem in_mid {w u : Fin 88} (hu1 : 1 ≤ u.val) (hu2 : u.val ≤ 17) : G.adj w u ↔ w.val = 0 := by
  constructor
  · rintro (⟨h, -, -⟩ | ⟨h, -⟩)
    · exact h
    · omega
  · intro h
    exact Or.inl ⟨h, hu1, hu2⟩

theorem in_term {w r : Fin 88} (hr : 18 ≤ r.val) :
    G.adj w r ↔ (w.val = 1 + EA (r.val - 18) ∨ w.val = 1 + EB (r.val - 18)) := by
  constructor
  · rintro (⟨-, -, h⟩ | ⟨-, h⟩)
    · omega
    · exact h
  · intro h
    exact Or.inr ⟨hr, h⟩

theorem tail_mid {u v : Fin 88} (h : G.adj u v) (hu : u.val ≠ 0) : 1 ≤ u.val ∧ u.val ≤ 17 := by
  have hv := v.isLt
  rcases h with ⟨h1, -, -⟩ | ⟨h1, h2 | h2⟩
  · exact absurd h1 hu
  · have := edge_bounds (v.val - 18) (by omega); omega
  · have := edge_bounds (v.val - 18) (by omega); omega

theorem ite_t {c : Prop} {h : Decidable c} (hc : c) {α : Sort _} {a b : α} :
    @ite α c h a b = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hc hn

theorem ite_f {c : Prop} {h : Decidable c} (hc : ¬ c) {α : Sort _} {a b : α} :
    @ite α c h a b = b := by
  cases h with
  | isTrue h' => exact absurd h' hc
  | isFalse _ => rfl

/-! ### The vector code over `ZMod 2`, `t = 2` -/

def rowsL : List (List ℕ) := [[1, 10], [2, 4], [3, 13], [5, 9], [7, 8], [6, 11], [1, 14], [3, 9], [1, 4], [7, 11], [2, 8], [3, 8], [1, 12], [4, 10], [2, 9], [1, 6], [5, 10]]
def DAL : List (List ℕ) := [[1, 0, 0, 2], [1, 1, 2, 3], [1, 3, 1, 1], [1, 2, 3, 0], [1, 1, 2, 3], [2, 1, 2, 2], [3, 1, 2, 0], [0, 1, 2, 3], [1, 1, 2, 1], [3, 1, 2, 2], [1, 1, 2, 0], [0, 1, 2, 2], [2, 1, 2, 1], [2, 3, 2, 2], [3, 2, 1, 0], [0, 1, 0, 2], [2, 3, 1, 1], [1, 0, 3, 0], [1, 0, 2, 1], [0, 1, 1, 3], [3, 2, 3, 2], [2, 1, 3, 0], [3, 2, 2, 1], [0, 3, 1, 2], [2, 0, 3, 0], [2, 2, 3, 0], [1, 3, 0, 3], [0, 1, 1, 2], [1, 3, 3, 2], [2, 2, 1, 2], [0, 1, 0, 2], [0, 3, 2, 2], [3, 2, 0, 2], [2, 0, 3, 2], [0, 3, 2, 1], [2, 2, 3, 2], [0, 1, 0, 3], [2, 0, 1, 0], [2, 1, 0, 1], [2, 3, 2, 3], [1, 1, 2, 1], [1, 2, 3, 3], [1, 0, 2, 0], [1, 1, 3, 0], [1, 0, 3, 1], [0, 1, 0, 2], [3, 2, 1, 1], [0, 1, 2, 2], [0, 1, 1, 2], [1, 3, 2, 2], [1, 0, 2, 0], [1, 1, 2, 0], [1, 0, 2, 1], [2, 0, 3, 0], [2, 3, 0, 3], [2, 1, 2, 1], [0, 1, 2, 2], [0, 1, 1, 2], [0, 1, 2, 2], [3, 2, 0, 2], [0, 1, 1, 2], [3, 2, 3, 2], [1, 2, 0, 2], [1, 0, 3, 1], [1, 3, 1, 3], [2, 0, 1, 2], [0, 1, 1, 3], [0, 1, 1, 2], [3, 1, 3, 1], [1, 3, 1, 3]]
def DBL : List (List ℕ) := [[0, 1, 2, 1], [0, 1, 3, 1], [0, 2, 1, 2], [0, 2, 3, 2], [1, 0, 0, 3], [1, 0, 0, 3], [1, 0, 0, 2], [1, 0, 0, 2], [1, 0, 0, 3], [1, 0, 0, 3], [1, 0, 0, 2], [1, 0, 0, 2], [1, 0, 0, 2], [3, 3, 2, 1], [3, 3, 1, 2], [1, 1, 2, 3], [3, 3, 1, 2], [1, 1, 3, 2], [1, 1, 2, 3], [1, 1, 3, 2], [3, 3, 2, 1], [2, 1, 2, 2], [3, 2, 3, 3], [1, 2, 1, 1], [2, 1, 2, 2], [2, 3, 2, 2], [1, 3, 1, 1], [1, 3, 1, 1], [1, 3, 2, 0], [2, 3, 1, 0], [1, 3, 2, 0], [1, 3, 2, 0], [3, 2, 1, 0], [2, 1, 3, 0], [1, 3, 3, 2], [3, 2, 2, 1], [1, 2, 2, 3], [3, 1, 1, 2], [2, 1, 1, 3], [2, 3, 3, 1], [0, 1, 3, 2], [0, 3, 2, 1], [0, 1, 3, 2], [0, 1, 3, 2], [0, 1, 3, 2], [1, 1, 2, 1], [2, 2, 1, 2], [1, 1, 3, 1], [1, 1, 3, 1], [0, 1, 0, 3], [0, 1, 0, 2], [0, 1, 0, 2], [0, 1, 0, 2], [3, 1, 2, 2], [2, 3, 1, 1], [2, 1, 3, 3], [1, 0, 2, 0], [1, 0, 2, 0], [1, 1, 2, 0], [2, 2, 1, 0], [1, 1, 3, 0], [2, 2, 3, 0], [0, 3, 1, 1], [0, 1, 2, 2], [0, 3, 1, 1], [3, 1, 0, 1], [1, 2, 0, 2], [1, 0, 2, 1], [2, 0, 3, 2], [0, 1, 1, 3]]

def P (x : ℕ) (i b j : Fin 2) : ZMod 2 :=
  (((rowsL.getD x []).getD i.val 0 / 2 ^ (2 * b.val + j.val) % 2 : ℕ) : ZMod 2)
def DA (e : ℕ) (a i l : Fin 2) : ZMod 2 :=
  (((DAL.getD e []).getD (2 * a.val + i.val) 0 / 2 ^ l.val % 2 : ℕ) : ZMod 2)
def DB (e : ℕ) (a i l : Fin 2) : ZMod 2 :=
  (((DBL.getD e []).getD (2 * a.val + i.val) 0 / 2 ^ l.val % 2 : ℕ) : ZMod 2)

def delta (a i b j : Fin 2) : ZMod 2 := if a = b ∧ i = j then 1 else 0

theorem hDec : ∀ e : Fin 70, ∀ a i b j : Fin 2,
    DA e a i 0 * P (EA e) 0 b j + DA e a i 1 * P (EA e) 1 b j +
      (DB e a i 0 * P (EB e) 0 b j + DB e a i 1 * P (EB e) 1 b j) = delta a i b j := by
  decide +kernel

theorem delta_sum (msg : Fin 2 → Fin 2 → ZMod 2) (a i : Fin 2) :
    ∑ b, ∑ j, delta a i b j * msg b j = msg a i := by
  fin_cases a <;> fin_cases i <;> simp [delta, Fin.sum_univ_two]

def nodeval (msg : Fin 2 → Fin 2 → ZMod 2) (x : ℕ) (i : Fin 2) : ZMod 2 :=
  ∑ b, ∑ j, P x i b j * msg b j

theorem decode (e : ℕ) (he : e < 70) (msg : Fin 2 → Fin 2 → ZMod 2) (a i : Fin 2) :
    msg a i = ∑ l, DA e a i l * nodeval msg (EA e) l + ∑ l, DB e a i l * nodeval msg (EB e) l := by
  have h := hDec ⟨e, he⟩ a i
  simp only at h
  rw [← delta_sum msg a i]
  simp only [nodeval, Fin.sum_univ_two]
  rw [← h 0 0, ← h 0 1, ← h 1 0, ← h 1 1]
  ring

def eVal (msg : Fin 2 → Fin 2 → ZMod 2) (u v : Fin 88) (i : Fin 2) : ZMod 2 :=
  if u.val = 0 then nodeval msg (v.val - 1) i else nodeval msg (u.val - 1) i

def vcode : VectorCode G 0 T (ZMod 2) 2 where
  edgeVal := eVal
  local_lin := by
    intro u v huv
    constructor
    · intro hu
      subst hu
      refine ⟨fun a i j => P (v.val - 1) i a j, ?_⟩
      intro msg i
      simp [eVal, nodeval]
    · intro hu
      have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
      have hum := tail_mid huv hu0
      refine ⟨fun _ i j => if i = j then 1 else 0, ?_⟩
      intro msg i
      rw [Fintype.sum_eq_single (0 : Fin 88)]
      · rw [ite_t ((in_mid hum.1 hum.2).2 rfl)]
        simp [eVal, hu0]
      · intro w hw
        rw [ite_f]
        intro h
        exact hw (Fin.ext ((in_mid hum.1 hum.2).1 h))
  decodable := by
    intro r hr
    have hr18 : 18 ≤ r.val := by simpa [T] using hr
    have hrl := r.isLt
    obtain ⟨hA, hB, hAB⟩ := edge_bounds (r.val - 18) (by omega)
    refine ⟨fun a w i l => if w.val = 1 + EA (r.val - 18) then DA (r.val - 18) a i l
      else DB (r.val - 18) a i l, ?_⟩
    intro msg a i
    rw [Fintype.sum_eq_add (⟨1 + EA (r.val - 18), by omega⟩ : Fin 88)
      (⟨1 + EB (r.val - 18), by omega⟩ : Fin 88)]
    · rw [ite_t ((in_term hr18).2 (Or.inl rfl)), ite_t ((in_term hr18).2 (Or.inr rfl))]
      have h1 : 1 + EB (r.val - 18) ≠ 1 + EA (r.val - 18) := by omega
      simp only [eVal, h1, ↓reduceIte, show 1 + EA (r.val - 18) ≠ 0 by omega,
        show 1 + EB (r.val - 18) ≠ 0 by omega, Nat.add_sub_cancel_left]
      exact decode _ (by omega) msg a i
    · intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    · rintro w ⟨hwA, hwB⟩
      rw [ite_f]
      intro h
      rcases (in_term hr18).1 h with h | h
      · exact hwA (Fin.ext h)
      · exact hwB (Fin.ext h)

/-! ### No scalar code over a field with at most 4 elements -/

theorem det_ne {Fs : Type} [Field Fs] (u0 w0 u1 w1 a0 a1 b0 b1 : Fs)
    (e1 : u0 * a0 + w0 * b0 = 1) (e2 : u1 * a0 + w1 * b0 = 0)
    (e4 : u1 * a1 + w1 * b1 = 1) : a0 * b1 - a1 * b0 ≠ 0 := by
  intro hd
  have h : (u0 * w1 - w0 * u1) * (a0 * b1 - a1 * b0) = 1 := by
    linear_combination (u1 * a1 + w1 * b1) * e1 + e4 - (u0 * a1 + w0 * b1) * e2
  rw [hd, mul_zero] at h
  exact zero_ne_one h

def col {Fs : Type} [Field Fs] [DecidableEq Fs] (c0 c1 : Fs) : Option Fs :=
  if c0 = 0 then none else some (c1 / c0)

theorem col_ne {Fs : Type} [Field Fs] [DecidableEq Fs] (a0 a1 b0 b1 : Fs)
    (h : a0 * b1 - a1 * b0 ≠ 0) : col a0 a1 ≠ col b0 b1 := by
  intro heq
  apply h
  unfold col at heq
  by_cases ha : a0 = 0 <;> by_cases hb : b0 = 0
  · rw [ha, hb]; ring
  · rw [ite_t ha, ite_f hb] at heq; exact absurd heq (by simp)
  · rw [ite_f ha, ite_t hb] at heq; exact absurd heq (by simp)
  · rw [ite_f ha, ite_f hb, Option.some.injEq, div_eq_div_iff ha hb] at heq
    linear_combination -heq

def mid (x : ℕ) : Fin 88 := ⟨(1 + x) % 88, Nat.mod_lt _ (by norm_num)⟩

theorem mid_val {x : ℕ} (hx : x < 17) : (mid x).val = 1 + x := Nat.mod_eq_of_lt (by omega)

theorem noScalar (Fs : Type) [Field Fs] [Fintype Fs] (hcard : Fintype.card Fs ≤ 4)
    (C : VectorCode G 0 T Fs 1) : False := by
  classical
  have hsrc : ∀ x : ℕ, ∃ c0 c1 : Fs, x < 17 →
      ∀ msg, C.edgeVal msg 0 (mid x) 0 = c0 * msg 0 0 + c1 * msg 1 0 := by
    intro x
    by_cases hx : x < 17
    · have hadj : G.adj 0 (mid x) := Or.inl ⟨rfl, by rw [mid_val hx]; omega, by rw [mid_val hx]; omega⟩
      obtain ⟨M, hM⟩ := (C.local_lin 0 (mid x) hadj).1 rfl
      refine ⟨M 0 0 0, M 1 0 0, fun _ msg => ?_⟩
      rw [hM]
      simp [Fin.sum_univ_two]
    · exact ⟨0, 0, fun h => absurd h hx⟩
  choose c0 c1 hc using hsrc
  have hout : ∀ x, x < 17 → ∀ r : Fin 88, G.adj (mid x) r → ∃ κ : Fs, ∀ msg,
      C.edgeVal msg (mid x) r 0 = κ * C.edgeVal msg 0 (mid x) 0 := by
    intro x hx r hr
    have h0 : mid x ≠ 0 := by
      intro h; have := congrArg Fin.val h; rw [mid_val hx] at this; simp at this
    obtain ⟨K, hK⟩ := (C.local_lin (mid x) r hr).2 h0
    refine ⟨K 0 0 0, fun msg => ?_⟩
    have hm1 : 1 ≤ (mid x).val := by rw [mid_val hx]; omega
    have hm2 : (mid x).val ≤ 17 := by rw [mid_val hx]; omega
    rw [hK, Fintype.sum_eq_single (0 : Fin 88)]
    · rw [ite_t ((in_mid hm1 hm2).2 rfl)]
      simp
    · intro w hw
      rw [ite_f]
      intro h
      exact hw (Fin.ext ((in_mid hm1 hm2).1 h))
  have hdet : ∀ e : ℕ, e < 70 →
      c0 (EA e) * c1 (EB e) - c1 (EA e) * c0 (EB e) ≠ 0 := by
    intro e he
    obtain ⟨hA, hB, hAB⟩ := edge_bounds e he
    let r : Fin 88 := ⟨18 + e, by omega⟩
    have hr18 : 18 ≤ r.val := by simp [r]
    have hre : r.val - 18 = e := by simp [r]
    have hrT : r ∈ T := by simp [T, r]
    obtain ⟨D, hD⟩ := C.decodable r hrT
    have hAr : G.adj (mid (EA e)) r := (in_term hr18).2 (Or.inl (by rw [mid_val hA, hre]))
    have hBr : G.adj (mid (EB e)) r := (in_term hr18).2 (Or.inr (by rw [mid_val hB, hre]))
    obtain ⟨κA, hκA⟩ := hout _ hA r hAr
    obtain ⟨κB, hκB⟩ := hout _ hB r hBr
    have hne : mid (EA e) ≠ mid (EB e) := by
      intro h; have := congrArg Fin.val h; rw [mid_val hA, mid_val hB] at this; omega
    have key : ∀ (msg : Fin 2 → Fin 1 → Fs) (a : Fin 2), msg a 0 =
        D a (mid (EA e)) 0 0 * (κA * (c0 (EA e) * msg 0 0 + c1 (EA e) * msg 1 0)) +
        D a (mid (EB e)) 0 0 * (κB * (c0 (EB e) * msg 0 0 + c1 (EB e) * msg 1 0)) := by
      intro msg a
      rw [hD msg a 0, Fintype.sum_eq_add (mid (EA e)) (mid (EB e)) hne]
      · rw [ite_t hAr, ite_t hBr]
        simp only [Fin.sum_univ_one]
        rw [hκA, hκB, hc _ hA, hc _ hB]
      · rintro w ⟨hwA, hwB⟩
        rw [ite_f]
        intro h
        rcases (in_term hr18).1 h with h | h
        · apply hwA; apply Fin.ext; rw [h, mid_val hA, hre]
        · apply hwB; apply Fin.ext; rw [h, mid_val hB, hre]
    have k1 := key (fun b _ => if b = 0 then 1 else 0) 0
    have k2 := key (fun b _ => if b = 0 then 1 else 0) 1
    have k4 := key (fun b _ => if b = 1 then 1 else 0) 1
    simp at k1 k2 k4
    exact det_ne (D 0 (mid (EA e)) 0 0 * κA) (D 0 (mid (EB e)) 0 0 * κB)
      (D 1 (mid (EA e)) 0 0 * κA) (D 1 (mid (EB e)) 0 0 * κB) _ _ _ _ (by linear_combination -k1) (by linear_combination -k2)
      (by linear_combination -k4)
  have hcardO : Fintype.card (Option Fs) ≤ Fintype.card (Fin 5) := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcardO
  refine noColor (fun x => emb (col (c0 x) (c1 x))) (fun e => ?_)
  intro h
  exact col_ne _ _ _ _ (hdet e e.isLt) (emb.injective h)

theorem solution : Goal := by
  refine ⟨88, G, 0, T, ZMod 2, inferInstance, inferInstance, 2, acyclic,
    ⟨⟨18, by norm_num⟩, by simp [T]⟩, by simp [T], le_refl _, ⟨vcode⟩, ?_⟩
  intro Fs _ _ h
  rw [ZMod.card] at h
  exact ⟨fun C => noScalar Fs (by simpa using h) C⟩

end VSNet

theorem BR.solution : Boundless.Problems.Curated.VectorVsScalarNetworkCoding.Goal :=
  VSNet.solution

