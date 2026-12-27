import Boundless.Problems.Zip.MulticastFieldMonotonicity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

open Boundless.Problems.Zip.MulticastFieldMonotonicity

namespace MFMcex

/-! The field with four elements, built by hand. -/

inductive GF4 | z | o | a | b
  deriving DecidableEq

instance : Fintype GF4 where
  elems := {GF4.z, GF4.o, GF4.a, GF4.b}
  complete := fun x => by cases x <;> decide

namespace GF4

def add : GF4 → GF4 → GF4
  | z, x => x
  | x, z => x
  | o, o => z
  | o, a => b
  | o, b => a
  | a, o => b
  | a, a => z
  | a, b => o
  | b, o => a
  | b, a => o
  | b, b => z

def mul : GF4 → GF4 → GF4
  | z, _ => z
  | _, z => z
  | o, x => x
  | x, o => x
  | a, a => b
  | a, b => o
  | b, a => o
  | b, b => a

def inv : GF4 → GF4
  | z => z
  | o => o
  | a => b
  | b => a

instance : Zero GF4 := ⟨z⟩
instance : One GF4 := ⟨o⟩
instance : Add GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Neg GF4 := ⟨id⟩
instance : Inv GF4 := ⟨inv⟩

instance : Field GF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_comm := by decide
  neg_add_cancel := by decide
  exists_pair_ne := ⟨z, o, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _

theorem card : Fintype.card GF4 = 4 := rfl

end GF4

/-! Determinants of three vectors and the linear algebra we need. -/

def det3 {F : Type} [CommRing F] (x y z : Fin 3 → F) : F :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

def adjv {F : Type} [CommRing F] (a b c x : Fin 3 → F) : Fin 3 → F :=
  ![det3 x b c, det3 a x c, det3 a b x]

theorem det3_adjv {F : Type} [CommRing F] (a b c x y z : Fin 3 → F) :
    det3 (adjv a b c x) (adjv a b c y) (adjv a b c z) = (det3 a b c) ^ 2 * det3 x y z := by
  simp only [det3, adjv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

theorem det3_scale {F : Type} [CommRing F] (s x y z : Fin 3 → F) :
    det3 (fun i => s i * x i) (fun i => s i * y i) (fun i => s i * z i)
      = s 0 * s 1 * s 2 * det3 x y z := by
  simp only [det3]
  ring

theorem det3_smul {F : Type} [CommRing F] (α β γ : F) (x y z : Fin 3 → F) :
    det3 (α • x) (β • y) (γ • z) = α * β * γ * det3 x y z := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]
  ring

theorem det3_lin {F : Type} [CommRing F] (x y z : Fin 3 → F) (a0 b0 c0 a1 b1 c1 a2 b2 c2 : F) :
    det3 (a0 • x + b0 • y + c0 • z) (a1 • x + b1 • y + c1 • z) (a2 • x + b2 • y + c2 • z)
      = det3 x y z * det3 ![a0, b0, c0] ![a1, b1, c1] ![a2, b2, c2] := by
  simp only [det3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- Cramer's rule: three vectors with nonzero determinant span `F^3`. -/
theorem span_of_det {F : Type} [Field F] (a b c : Fin 3 → F) (h : det3 a b c ≠ 0) :
    Submodule.span F {a, b, c} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (det3 x b c / det3 a b c) • a + (det3 a x c / det3 a b c) • b
      + (det3 a b x / det3 a b c) • c := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    fin_cases i <;> simp [det3] <;> ring
  rw [hx]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp

/-- Three vectors spanning `F^3` have nonzero determinant. -/
theorem det_of_span {F : Type} [Field F] (x y z : Fin 3 → F)
    (h : Submodule.span F {x, y, z} = ⊤) : det3 x y z ≠ 0 := by
  have mem : ∀ v : Fin 3 → F, ∃ α β γ : F, α • x + β • y + γ • z = v := by
    intro v
    have hv : v ∈ Submodule.span F {x, y, z} := h ▸ Submodule.mem_top
    rw [Submodule.mem_span_insert] at hv
    obtain ⟨α, w, hw, rfl⟩ := hv
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨β, γ, rfl⟩ := hw
    exact ⟨α, β, γ, by abel⟩
  obtain ⟨a0, b0, c0, h0⟩ := mem ![1, 0, 0]
  obtain ⟨a1, b1, c1, h1⟩ := mem ![0, 1, 0]
  obtain ⟨a2, b2, c2, h2⟩ := mem ![0, 0, 1]
  have key := det3_lin x y z a0 b0 c0 a1 b1 c1 a2 b2 c2
  rw [h0, h1, h2] at key
  intro hd
  rw [hd, zero_mul] at key
  simp [det3] at key

/-! The network: one source, 13 relay nodes (the points of PG(2,3)), and one sink for each of
the 234 non-collinear triples of points. -/

def PX : List ℕ := [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1]
def PY : List ℕ := [0, 1, 0, 1, 1, 2, 1, 1, 2, 0, 0, 1, 2]
def PZ : List ℕ := [0, 0, 1, 1, 2, 0, 0, 2, 1, 2, 1, 1, 2]
def TL : List ℕ := [0, 1, 2, 0, 1, 3, 0, 1, 4, 0, 1, 7, 0, 1, 8, 0, 1, 9, 0, 1, 10, 0, 1, 11, 0, 1, 12, 0, 2, 3, 0, 2, 4, 0, 2, 5, 0, 2, 6, 0, 2, 7, 0, 2, 8, 0, 2, 11, 0, 2, 12, 0, 3, 4, 0, 3, 5, 0, 3, 6, 0, 3, 7, 0, 3, 8, 0, 3, 9, 0, 3, 10, 0, 4, 5, 0, 4, 6, 0, 4, 9, 0, 4, 10, 0, 4, 11, 0, 4, 12, 0, 5, 7, 0, 5, 8, 0, 5, 9, 0, 5, 10, 0, 5, 11, 0, 5, 12, 0, 6, 7, 0, 6, 8, 0, 6, 9, 0, 6, 10, 0, 6, 11, 0, 6, 12, 0, 7, 9, 0, 7, 10, 0, 7, 11, 0, 7, 12, 0, 8, 9, 0, 8, 10, 0, 8, 11, 0, 8, 12, 0, 9, 11, 0, 9, 12, 0, 10, 11, 0, 10, 12, 1, 2, 3, 1, 2, 4, 1, 2, 5, 1, 2, 6, 1, 2, 8, 1, 2, 9, 1, 2, 10, 1, 2, 12, 1, 3, 4, 1, 3, 5, 1, 3, 6, 1, 3, 7, 1, 3, 9, 1, 3, 11, 1, 3, 12, 1, 4, 5, 1, 4, 6, 1, 4, 7, 1, 4, 8, 1, 4, 10, 1, 4, 11, 1, 5, 7, 1, 5, 8, 1, 5, 9, 1, 5, 10, 1, 5, 11, 1, 5, 12, 1, 6, 7, 1, 6, 8, 1, 6, 9, 1, 6, 10, 1, 6, 11, 1, 6, 12, 1, 7, 8, 1, 7, 9, 1, 7, 10, 1, 7, 12, 1, 8, 9, 1, 8, 11, 1, 8, 12, 1, 9, 10, 1, 9, 11, 1, 10, 11, 1, 10, 12, 1, 11, 12, 2, 3, 5, 2, 3, 7, 2, 3, 8, 2, 3, 9, 2, 3, 10, 2, 3, 11, 2, 3, 12, 2, 4, 5, 2, 4, 7, 2, 4, 8, 2, 4, 9, 2, 4, 10, 2, 4, 11, 2, 4, 12, 2, 5, 6, 2, 5, 7, 2, 5, 9, 2, 5, 10, 2, 5, 11, 2, 6, 7, 2, 6, 8, 2, 6, 9, 2, 6, 10, 2, 6, 11, 2, 6, 12, 2, 7, 8, 2, 7, 9, 2, 7, 10, 2, 7, 12, 2, 8, 9, 2, 8, 10, 2, 8, 11, 2, 9, 11, 2, 9, 12, 2, 10, 11, 2, 10, 12, 2, 11, 12, 3, 4, 5, 3, 4, 7, 3, 4, 8, 3, 4, 9, 3, 4, 10, 3, 4, 11, 3, 4, 12, 3, 5, 6, 3, 5, 8, 3, 5, 10, 3, 5, 11, 3, 5, 12, 3, 6, 7, 3, 6, 8, 3, 6, 9, 3, 6, 10, 3, 6, 11, 3, 6, 12, 3, 7, 8, 3, 7, 10, 3, 7, 11, 3, 7, 12, 3, 8, 9, 3, 8, 11, 3, 8, 12, 3, 9, 10, 3, 9, 11, 3, 9, 12, 3, 10, 11, 3, 10, 12, 4, 5, 6, 4, 5, 7, 4, 5, 8, 4, 5, 9, 4, 5, 12, 4, 6, 7, 4, 6, 8, 4, 6, 9, 4, 6, 10, 4, 6, 11, 4, 6, 12, 4, 7, 9, 4, 7, 10, 4, 7, 11, 4, 7, 12, 4, 8, 9, 4, 8, 10, 4, 8, 11, 4, 8, 12, 4, 9, 10, 4, 9, 11, 4, 10, 12, 4, 11, 12, 5, 6, 7, 5, 6, 8, 5, 6, 9, 5, 6, 10, 5, 6, 11, 5, 6, 12, 5, 7, 8, 5, 7, 10, 5, 7, 11, 5, 7, 12, 5, 8, 9, 5, 8, 10, 5, 8, 11, 5, 9, 10, 5, 9, 11, 5, 9, 12, 5, 10, 12, 5, 11, 12, 6, 7, 8, 6, 7, 9, 6, 7, 11, 6, 8, 10, 6, 8, 12, 6, 9, 10, 6, 9, 12, 6, 10, 11, 6, 11, 12, 7, 8, 9, 7, 8, 10, 7, 8, 11, 7, 8, 12, 7, 9, 10, 7, 9, 11, 7, 9, 12, 7, 10, 11, 7, 11, 12, 8, 9, 10, 8, 9, 12, 8, 10, 11, 8, 10, 12, 8, 11, 12, 9, 10, 11, 9, 10, 12, 9, 11, 12, 10, 11, 12]
def NV : Fin 22 → Fin 3 → GF4 := ![![GF4.z, GF4.z, GF4.o], ![GF4.z, GF4.o, GF4.z], ![GF4.z, GF4.o, GF4.o], ![GF4.z, GF4.o, GF4.a], ![GF4.z, GF4.o, GF4.b], ![GF4.o, GF4.z, GF4.z], ![GF4.o, GF4.z, GF4.o], ![GF4.o, GF4.z, GF4.a], ![GF4.o, GF4.z, GF4.b], ![GF4.o, GF4.o, GF4.z], ![GF4.o, GF4.o, GF4.o], ![GF4.o, GF4.o, GF4.a], ![GF4.o, GF4.o, GF4.b], ![GF4.o, GF4.a, GF4.z], ![GF4.o, GF4.a, GF4.o], ![GF4.o, GF4.a, GF4.a], ![GF4.o, GF4.a, GF4.b], ![GF4.o, GF4.b, GF4.z], ![GF4.o, GF4.b, GF4.o], ![GF4.o, GF4.b, GF4.a], ![GF4.o, GF4.b, GF4.b], ![GF4.z, GF4.z, GF4.z]]
def cB (x y z : Fin 22) : Bool := decide (det3 (NV x) (NV y) (NV z) ≠ 0)
def okL2 (x0 x1 x2 : Fin 22) : Bool :=
  cB x0 x1 x2
def okL3 (x0 x1 x2 x3 : Fin 22) : Bool :=
  cB x0 x1 x3 && cB x0 x2 x3 && cB x1 x2 x3
def okL4 (x0 x1 x2 x3 x4 : Fin 22) : Bool :=
  cB x0 x1 x4 && cB x0 x2 x4 && cB x0 x3 x4 && cB x1 x2 x4 && cB x1 x3 x4
def okL5 (x0 x1 x2 x3 x4 x5 : Fin 22) : Bool :=
  cB x0 x2 x5 && cB x0 x3 x5 && cB x0 x4 x5 && cB x1 x2 x5 && cB x1 x3 x5 && cB x1 x4 x5 && cB x2 x3 x5 && cB x2 x4 x5 && cB x3 x4 x5
def okL6 (x0 x1 x2 x3 x4 x5 x6 : Fin 22) : Bool :=
  cB x0 x2 x6 && cB x0 x3 x6 && cB x0 x4 x6 && cB x1 x2 x6 && cB x1 x3 x6 && cB x1 x4 x6 && cB x2 x5 x6 && cB x3 x5 x6 && cB x4 x5 x6
def okL7 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin 22) : Bool :=
  cB x0 x1 x7 && cB x0 x2 x7 && cB x0 x3 x7 && cB x0 x5 x7 && cB x0 x6 x7 && cB x1 x3 x7 && cB x1 x4 x7 && cB x1 x5 x7 && cB x1 x6 x7 && cB x2 x3 x7 && cB x2 x4 x7 && cB x2 x5 x7 && cB x2 x6 x7 && cB x3 x4 x7 && cB x3 x6 x7 && cB x4 x5 x7 && cB x4 x6 x7 && cB x5 x6 x7
def okL8 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin 22) : Bool :=
  cB x0 x1 x8 && cB x0 x2 x8 && cB x0 x3 x8 && cB x0 x5 x8 && cB x0 x6 x8 && cB x1 x2 x8 && cB x1 x4 x8 && cB x1 x5 x8 && cB x1 x6 x8 && cB x1 x7 x8 && cB x2 x3 x8 && cB x2 x4 x8 && cB x2 x6 x8 && cB x2 x7 x8 && cB x3 x4 x8 && cB x3 x5 x8 && cB x3 x6 x8 && cB x3 x7 x8 && cB x4 x5 x8 && cB x4 x6 x8 && cB x5 x6 x8 && cB x5 x7 x8 && cB x6 x7 x8
def okL9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Fin 22) : Bool :=
  cB x0 x1 x9 && cB x0 x3 x9 && cB x0 x4 x9 && cB x0 x5 x9 && cB x0 x6 x9 && cB x0 x7 x9 && cB x0 x8 x9 && cB x1 x2 x9 && cB x1 x3 x9 && cB x1 x5 x9 && cB x1 x6 x9 && cB x1 x7 x9 && cB x1 x8 x9 && cB x2 x3 x9 && cB x2 x4 x9 && cB x2 x5 x9 && cB x2 x6 x9 && cB x2 x7 x9 && cB x2 x8 x9 && cB x3 x4 x9 && cB x3 x6 x9 && cB x3 x8 x9 && cB x4 x5 x9 && cB x4 x6 x9 && cB x4 x7 x9 && cB x4 x8 x9 && cB x5 x6 x9 && cB x5 x8 x9 && cB x6 x7 x9 && cB x7 x8 x9
def okL10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Fin 22) : Bool :=
  cB x0 x1 x10 && cB x0 x3 x10 && cB x0 x4 x10 && cB x0 x5 x10 && cB x0 x6 x10 && cB x0 x7 x10 && cB x0 x8 x10 && cB x1 x2 x10 && cB x1 x4 x10 && cB x1 x5 x10 && cB x1 x6 x10 && cB x1 x7 x10 && cB x1 x9 x10 && cB x2 x3 x10 && cB x2 x4 x10 && cB x2 x5 x10 && cB x2 x6 x10 && cB x2 x7 x10 && cB x2 x8 x10 && cB x3 x4 x10 && cB x3 x5 x10 && cB x3 x6 x10 && cB x3 x7 x10 && cB x3 x9 x10 && cB x4 x6 x10 && cB x4 x7 x10 && cB x4 x8 x10 && cB x4 x9 x10 && cB x5 x6 x10 && cB x5 x7 x10 && cB x5 x8 x10 && cB x5 x9 x10 && cB x6 x8 x10 && cB x6 x9 x10 && cB x7 x8 x10 && cB x7 x9 x10 && cB x8 x9 x10
def okL11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Fin 22) : Bool :=
  cB x0 x1 x11 && cB x0 x2 x11 && cB x0 x4 x11 && cB x0 x5 x11 && cB x0 x6 x11 && cB x0 x7 x11 && cB x0 x8 x11 && cB x0 x9 x11 && cB x0 x10 x11 && cB x1 x3 x11 && cB x1 x4 x11 && cB x1 x5 x11 && cB x1 x6 x11 && cB x1 x8 x11 && cB x1 x9 x11 && cB x1 x10 x11 && cB x2 x3 x11 && cB x2 x4 x11 && cB x2 x5 x11 && cB x2 x6 x11 && cB x2 x8 x11 && cB x2 x9 x11 && cB x2 x10 x11 && cB x3 x4 x11 && cB x3 x5 x11 && cB x3 x6 x11 && cB x3 x7 x11 && cB x3 x8 x11 && cB x3 x9 x11 && cB x3 x10 x11 && cB x4 x6 x11 && cB x4 x7 x11 && cB x4 x8 x11 && cB x4 x9 x11 && cB x5 x6 x11 && cB x5 x7 x11 && cB x5 x8 x11 && cB x5 x9 x11 && cB x6 x7 x11 && cB x6 x10 x11 && cB x7 x8 x11 && cB x7 x9 x11 && cB x7 x10 x11 && cB x8 x10 x11 && cB x9 x10 x11
def okL12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Fin 22) : Bool :=
  cB x0 x1 x12 && cB x0 x2 x12 && cB x0 x4 x12 && cB x0 x5 x12 && cB x0 x6 x12 && cB x0 x7 x12 && cB x0 x8 x12 && cB x0 x9 x12 && cB x0 x10 x12 && cB x1 x2 x12 && cB x1 x3 x12 && cB x1 x5 x12 && cB x1 x6 x12 && cB x1 x7 x12 && cB x1 x8 x12 && cB x1 x10 x12 && cB x1 x11 x12 && cB x2 x3 x12 && cB x2 x4 x12 && cB x2 x6 x12 && cB x2 x7 x12 && cB x2 x9 x12 && cB x2 x10 x12 && cB x2 x11 x12 && cB x3 x4 x12 && cB x3 x5 x12 && cB x3 x6 x12 && cB x3 x7 x12 && cB x3 x8 x12 && cB x3 x9 x12 && cB x3 x10 x12 && cB x4 x5 x12 && cB x4 x6 x12 && cB x4 x7 x12 && cB x4 x8 x12 && cB x4 x10 x12 && cB x4 x11 x12 && cB x5 x6 x12 && cB x5 x7 x12 && cB x5 x9 x12 && cB x5 x10 x12 && cB x5 x11 x12 && cB x6 x8 x12 && cB x6 x9 x12 && cB x6 x11 x12 && cB x7 x8 x12 && cB x7 x9 x12 && cB x7 x11 x12 && cB x8 x9 x12 && cB x8 x10 x12 && cB x8 x11 x12 && cB x9 x10 x12 && cB x9 x11 x12 && cB x10 x11 x12


def tri (i : ℕ) : ℕ := TL.getD i 0 % 13

theorem tri_lt (i : ℕ) : tri i < 13 := Nat.mod_lt _ (by norm_num)

def tailF (e : Fin 715) : Fin 248 :=
  if e.val < 13 then ⟨0, by norm_num⟩
  else ⟨1 + tri (e.val - 13), by have := tri_lt (e.val - 13); omega⟩

def headF (e : Fin 715) : Fin 248 :=
  if h : e.val < 13 then ⟨1 + e.val, by omega⟩
  else ⟨14 + (e.val - 13) / 3, by omega⟩

def rankF (v : Fin 248) : ℕ := if v.val = 0 then 0 else if v.val < 14 then 1 else 2

theorem acyclicF (e : Fin 715) : rankF (tailF e) < rankF (headF e) := by
  have := tri_lt (e.val - 13)
  unfold rankF tailF headF
  by_cases h : e.val < 13
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp_all
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp_all
    omega

def cex : Net where
  V := 248
  E := 715
  ω := 3
  tail := tailF
  head := headF
  src := ⟨0, by norm_num⟩
  sinks := Finset.univ.filter (fun v : Fin 248 => 14 ≤ v.val)
  rank := rankF
  acyclic := acyclicF

theorem tail_val (f : Fin 715) :
    (tailF f).val = if f.val < 13 then 0 else 1 + tri (f.val - 13) := by
  unfold tailF
  split_ifs <;> rfl

theorem head_val (f : Fin 715) :
    (headF f).val = if f.val < 13 then 1 + f.val else 14 + (f.val - 13) / 3 := by
  unfold headF
  split_ifs <;> rfl

/-! Solvability over GF(3): every relay forwards its point of PG(2,3). -/

def ptv (p : ℕ) : Fin 3 → ZMod 3 := ![(PX.getD p 0 : ZMod 3), (PY.getD p 0 : ZMod 3),
  (PZ.getD p 0 : ZMod 3)]

theorem det3_ptv : ∀ k < 234,
    det3 (ptv (tri (3 * k))) (ptv (tri (3 * k + 1))) (ptv (tri (3 * k + 2))) ≠ 0 := by
  decide +kernel

def g3 (e : Fin 715) : Fin 3 → ZMod 3 := ptv (if e.val < 13 then e.val else tri (e.val - 13))

theorem sol_src (e : Fin 715) (he : tailF e ≠ ⟨0, by norm_num⟩) :
    g3 e ∈ Submodule.span (ZMod 3) (g3 '' {f | headF f = tailF e}) := by
  have hlt : ¬ e.val < 13 := by
    intro h
    apply he
    apply Fin.ext
    rw [tail_val]
    simp only [h, ↓reduceIte]
  have ht := tri_lt (e.val - 13)
  apply Submodule.subset_span
  refine ⟨⟨tri (e.val - 13), by omega⟩, ?_, ?_⟩
  · show headF _ = tailF e
    apply Fin.ext
    rw [head_val, tail_val]
    simp only [ht, hlt, ↓reduceIte]
  · unfold g3
    simp only [ht, hlt, ↓reduceIte]

theorem sol_sink (t : Fin 248) (ht : 14 ≤ t.val) :
    Submodule.span (ZMod 3) (g3 '' {f | headF f = t}) = ⊤ := by
  obtain ⟨k, hk⟩ : ∃ k, t.val = 14 + k := ⟨t.val - 14, by omega⟩
  have hk' : k < 234 := by have := t.isLt; omega
  rw [eq_top_iff, ← span_of_det _ _ _ (det3_ptv k hk')]
  apply Submodule.span_mono
  have hE : ∀ j, j < 3 → ∃ f : Fin 715, headF f = t ∧ g3 f = ptv (tri (3 * k + j)) := by
    intro j hj
    refine ⟨⟨13 + (3 * k + j), by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      rw [head_val, hk]
      simp only [show ¬ (13 + (3 * k + j) < 13) by omega, ↓reduceIte]
      omega
    · unfold g3
      simp only [show ¬ (13 + (3 * k + j) < 13) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · obtain ⟨f, hf, hg⟩ := hE 0 (by norm_num)
    exact ⟨f, hf, by simpa using hg⟩
  · obtain ⟨f, hf, hg⟩ := hE 1 (by norm_num)
    exact ⟨f, hf, hg⟩
  · obtain ⟨f, hf, hg⟩ := hE 2 (by norm_num)
    exact ⟨f, hf, hg⟩

theorem solvable3 : Solvable (ZMod 3) cex :=
  ⟨g3, fun e he => sol_src e he, fun t ht => sol_sink t (Finset.mem_filter.mp ht).2⟩

/-! Non-solvability over GF(4). -/

theorem hnorm3 : ∀ x0 x1 x2 : GF4, ∃ i : Fin 22, ∃ s : GF4,
    s ≠ 0 ∧ NV i 0 = s * x0 ∧ NV i 1 = s * x1 ∧ NV i 2 = s * x2 := by
  decide +kernel

theorem hnorm (x : Fin 3 → GF4) : ∃ i : Fin 22, ∃ s : GF4, s ≠ 0 ∧ NV i = s • x := by
  obtain ⟨i, s, hs, h0, h1, h2⟩ := hnorm3 (x 0) (x 1) (x 2)
  refine ⟨i, s, hs, ?_⟩
  funext j
  fin_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2

theorem fr0 : ∀ i : Fin 22, NV i 0 ≠ 0 → NV i 1 = 0 → NV i 2 = 0 → i = 5 := by
  decide +kernel
theorem fr1 : ∀ i : Fin 22, NV i 1 ≠ 0 → NV i 0 = 0 → NV i 2 = 0 → i = 1 := by
  decide +kernel
theorem fr2 : ∀ i : Fin 22, NV i 2 ≠ 0 → NV i 0 = 0 → NV i 1 = 0 → i = 0 := by
  decide +kernel
theorem fr3 : ∀ i : Fin 22, NV i 0 ≠ 0 → NV i 0 = NV i 1 → NV i 0 = NV i 2 → i = 10 := by
  decide +kernel

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
set_option maxRecDepth 100000 in
theorem key :
    ∀ x0 : Fin 22,
    x0 = 5 →
    ∀ x1 : Fin 22,
    x1 = 1 →
    ∀ x2 : Fin 22,
    x2 = 0 →
    okL2 x0 x1 x2 = true →
    ∀ x3 : Fin 22,
    x3 = 10 →
    okL3 x0 x1 x2 x3 = true →
    ∀ x4 : Fin 22,
    okL4 x0 x1 x2 x3 x4 = true →
    ∀ x5 : Fin 22,
    okL5 x0 x1 x2 x3 x4 x5 = true →
    ∀ x6 : Fin 22,
    okL6 x0 x1 x2 x3 x4 x5 x6 = true →
    ∀ x7 : Fin 22,
    okL7 x0 x1 x2 x3 x4 x5 x6 x7 = true →
    ∀ x8 : Fin 22,
    okL8 x0 x1 x2 x3 x4 x5 x6 x7 x8 = true →
    ∀ x9 : Fin 22,
    okL9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 = true →
    ∀ x10 : Fin 22,
    okL10 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 = true →
    ∀ x11 : Fin 22,
    okL11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 = true →
    ∀ x12 : Fin 22,
    okL12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 = true →
    False := by
  decide +kernel


set_option maxRecDepth 100000 in
theorem nogo (v : ℕ → Fin 3 → GF4)
    (hv : ∀ k < 234, det3 (v (tri (3 * k))) (v (tri (3 * k + 1))) (v (tri (3 * k + 2))) ≠ 0) :
    False := by
  have hD : det3 (v 0) (v 1) (v 2) ≠ 0 := hv 0 (by norm_num)
  have hw1 : det3 (v 3) (v 1) (v 2) ≠ 0 := by
    have e : det3 (v 3) (v 1) (v 2) = det3 (v 1) (v 2) (v 3) := by simp only [det3]; ring
    rw [e]; exact hv 54 (by norm_num)
  have hw2 : det3 (v 0) (v 3) (v 2) ≠ 0 := by
    have e : det3 (v 0) (v 3) (v 2) = - det3 (v 0) (v 2) (v 3) := by simp only [det3]; ring
    rw [e, neg_ne_zero]; exact hv 9 (by norm_num)
  have hw3 : det3 (v 0) (v 1) (v 3) ≠ 0 := hv 1 (by norm_num)
  set s : Fin 3 → GF4 := ![(det3 (v 3) (v 1) (v 2))⁻¹, (det3 (v 0) (v 3) (v 2))⁻¹,
    (det3 (v 0) (v 1) (v 3))⁻¹] with hs_def
  set u : ℕ → Fin 3 → GF4 := fun p i => s i * adjv (v 0) (v 1) (v 2) (v p) i with hu_def
  have hu : ∀ k < 234, det3 (u (tri (3 * k))) (u (tri (3 * k + 1))) (u (tri (3 * k + 2))) ≠ 0 := by
    intro k hk
    simp only [hu_def]
    rw [det3_scale, det3_adjv]
    simp only [hs_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hw1) (inv_ne_zero hw2))
      (inv_ne_zero hw3)) (mul_ne_zero (pow_ne_zero _ hD) (hv k hk))
  choose w sc hsc hws using fun p => hnorm (u p)
  have hdet : ∀ k < 234,
      det3 (NV (w (tri (3 * k)))) (NV (w (tri (3 * k + 1)))) (NV (w (tri (3 * k + 2)))) ≠ 0 := by
    intro k hk
    rw [hws, hws, hws, det3_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hsc _) (hsc _)) (hsc _)) (hu k hk)
  have comp : ∀ p (i : Fin 3), NV (w p) i = sc p * (s i * adjv (v 0) (v 1) (v 2) (v p) i) := by
    intro p i
    rw [hws p]
    rfl
  have z1 : ∀ x y : Fin 3 → GF4, det3 x x y = 0 := by intro x y; simp only [det3]; ring
  have z2 : ∀ x y : Fin 3 → GF4, det3 x y x = 0 := by intro x y; simp only [det3]; ring
  have z3 : ∀ x y : Fin 3 → GF4, det3 y x x = 0 := by intro x y; simp only [det3]; ring
  have hf0 : w 0 = 5 := by
    apply fr0
    · rw [comp]
      simp only [hs_def, adjv, Matrix.cons_val_zero]
      exact mul_ne_zero (hsc 0) (mul_ne_zero (inv_ne_zero hw1) hD)
    · rw [comp]; simp [adjv, z1]
    · rw [comp]; simp [adjv, z2]
  have hf1 : w 1 = 1 := by
    apply fr1
    · rw [comp]
      simp only [hs_def, adjv, Matrix.cons_val_one]
      exact mul_ne_zero (hsc 1) (mul_ne_zero (inv_ne_zero hw2) hD)
    · rw [comp]; simp [adjv, z1]
    · rw [comp]; simp [adjv, z3]
  have hf2 : w 2 = 0 := by
    apply fr2
    · rw [comp]
      simp only [hs_def, adjv, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact mul_ne_zero (hsc 2) (mul_ne_zero (inv_ne_zero hw3) hD)
    · rw [comp]; simp [adjv, z2]
    · rw [comp]; simp [adjv, z3]
  have c3 : ∀ i : Fin 3, NV (w 3) i = sc 3 := by
    intro i
    rw [comp]
    fin_cases i
    · simp [hs_def, adjv, inv_mul_cancel₀ hw1]
    · simp [hs_def, adjv, inv_mul_cancel₀ hw2]
    · simp [hs_def, adjv, inv_mul_cancel₀ hw3]
  have hf3 : w 3 = 10 := by
    apply fr3
    · rw [c3]; exact hsc 3
    · rw [c3, c3]
    · rw [c3, c3]
  exact key (w 0)
    hf0
    (w 1)
    hf1
    (w 2)
    hf2
    (by simp only [okL2, cB, decide_eq_true_eq]; exact hdet 0 (by norm_num))
    (w 3)
    hf3
    (by simp only [okL3, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 1 (by norm_num), hdet 9 (by norm_num), hdet 54 (by norm_num)⟩)
    (w 4)
    (by simp only [okL4, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 2 (by norm_num), hdet 10 (by norm_num), hdet 17 (by norm_num), hdet 55 (by norm_num), hdet 62 (by norm_num)⟩)
    (w 5)
    (by simp only [okL5, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 11 (by norm_num), hdet 18 (by norm_num), hdet 24 (by norm_num), hdet 56 (by norm_num), hdet 63 (by norm_num), hdet 69 (by norm_num), hdet 99 (by norm_num), hdet 106 (by norm_num), hdet 136 (by norm_num)⟩)
    (w 6)
    (by simp only [okL6, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 12 (by norm_num), hdet 19 (by norm_num), hdet 25 (by norm_num), hdet 57 (by norm_num), hdet 64 (by norm_num), hdet 70 (by norm_num), hdet 113 (by norm_num), hdet 143 (by norm_num), hdet 166 (by norm_num)⟩)
    (w 7)
    (by simp only [okL7, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 3 (by norm_num), hdet 13 (by norm_num), hdet 20 (by norm_num), hdet 30 (by norm_num), hdet 36 (by norm_num), hdet 65 (by norm_num), hdet 71 (by norm_num), hdet 75 (by norm_num), hdet 81 (by norm_num), hdet 100 (by norm_num), hdet 107 (by norm_num), hdet 114 (by norm_num), hdet 118 (by norm_num), hdet 137 (by norm_num), hdet 148 (by norm_num), hdet 167 (by norm_num), hdet 171 (by norm_num), hdet 189 (by norm_num)⟩)
    (w 8)
    (by simp only [okL8, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 4 (by norm_num), hdet 14 (by norm_num), hdet 21 (by norm_num), hdet 31 (by norm_num), hdet 37 (by norm_num), hdet 58 (by norm_num), hdet 72 (by norm_num), hdet 76 (by norm_num), hdet 82 (by norm_num), hdet 87 (by norm_num), hdet 101 (by norm_num), hdet 108 (by norm_num), hdet 119 (by norm_num), hdet 124 (by norm_num), hdet 138 (by norm_num), hdet 144 (by norm_num), hdet 149 (by norm_num), hdet 154 (by norm_num), hdet 168 (by norm_num), hdet 172 (by norm_num), hdet 190 (by norm_num), hdet 195 (by norm_num), hdet 207 (by norm_num)⟩)
    (w 9)
    (by simp only [okL9, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 5 (by norm_num), hdet 22 (by norm_num), hdet 26 (by norm_num), hdet 32 (by norm_num), hdet 38 (by norm_num), hdet 42 (by norm_num), hdet 46 (by norm_num), hdet 59 (by norm_num), hdet 66 (by norm_num), hdet 77 (by norm_num), hdet 83 (by norm_num), hdet 88 (by norm_num), hdet 91 (by norm_num), hdet 102 (by norm_num), hdet 109 (by norm_num), hdet 115 (by norm_num), hdet 120 (by norm_num), hdet 125 (by norm_num), hdet 128 (by norm_num), hdet 139 (by norm_num), hdet 150 (by norm_num), hdet 158 (by norm_num), hdet 169 (by norm_num), hdet 173 (by norm_num), hdet 177 (by norm_num), hdet 181 (by norm_num), hdet 191 (by norm_num), hdet 199 (by norm_num), hdet 208 (by norm_num), hdet 216 (by norm_num)⟩)
    (w 10)
    (by simp only [okL10, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 6 (by norm_num), hdet 23 (by norm_num), hdet 27 (by norm_num), hdet 33 (by norm_num), hdet 39 (by norm_num), hdet 43 (by norm_num), hdet 47 (by norm_num), hdet 60 (by norm_num), hdet 73 (by norm_num), hdet 78 (by norm_num), hdet 84 (by norm_num), hdet 89 (by norm_num), hdet 94 (by norm_num), hdet 103 (by norm_num), hdet 110 (by norm_num), hdet 116 (by norm_num), hdet 121 (by norm_num), hdet 126 (by norm_num), hdet 129 (by norm_num), hdet 140 (by norm_num), hdet 145 (by norm_num), hdet 151 (by norm_num), hdet 155 (by norm_num), hdet 161 (by norm_num), hdet 174 (by norm_num), hdet 178 (by norm_num), hdet 182 (by norm_num), hdet 185 (by norm_num), hdet 192 (by norm_num), hdet 196 (by norm_num), hdet 200 (by norm_num), hdet 202 (by norm_num), hdet 210 (by norm_num), hdet 212 (by norm_num), hdet 217 (by norm_num), hdet 220 (by norm_num), hdet 225 (by norm_num)⟩)
    (w 11)
    (by simp only [okL11, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 7 (by norm_num), hdet 15 (by norm_num), hdet 28 (by norm_num), hdet 34 (by norm_num), hdet 40 (by norm_num), hdet 44 (by norm_num), hdet 48 (by norm_num), hdet 50 (by norm_num), hdet 52 (by norm_num), hdet 67 (by norm_num), hdet 74 (by norm_num), hdet 79 (by norm_num), hdet 85 (by norm_num), hdet 92 (by norm_num), hdet 95 (by norm_num), hdet 96 (by norm_num), hdet 104 (by norm_num), hdet 111 (by norm_num), hdet 117 (by norm_num), hdet 122 (by norm_num), hdet 130 (by norm_num), hdet 131 (by norm_num), hdet 133 (by norm_num), hdet 141 (by norm_num), hdet 146 (by norm_num), hdet 152 (by norm_num), hdet 156 (by norm_num), hdet 159 (by norm_num), hdet 162 (by norm_num), hdet 164 (by norm_num), hdet 175 (by norm_num), hdet 179 (by norm_num), hdet 183 (by norm_num), hdet 186 (by norm_num), hdet 193 (by norm_num), hdet 197 (by norm_num), hdet 201 (by norm_num), hdet 203 (by norm_num), hdet 209 (by norm_num), hdet 214 (by norm_num), hdet 218 (by norm_num), hdet 221 (by norm_num), hdet 223 (by norm_num), hdet 227 (by norm_num), hdet 230 (by norm_num)⟩)
    (w 12)
    (by simp only [okL12, cB, decide_eq_true_eq, Bool.and_eq_true, and_assoc]; exact ⟨hdet 8 (by norm_num), hdet 16 (by norm_num), hdet 29 (by norm_num), hdet 35 (by norm_num), hdet 41 (by norm_num), hdet 45 (by norm_num), hdet 49 (by norm_num), hdet 51 (by norm_num), hdet 53 (by norm_num), hdet 61 (by norm_num), hdet 68 (by norm_num), hdet 80 (by norm_num), hdet 86 (by norm_num), hdet 90 (by norm_num), hdet 93 (by norm_num), hdet 97 (by norm_num), hdet 98 (by norm_num), hdet 105 (by norm_num), hdet 112 (by norm_num), hdet 123 (by norm_num), hdet 127 (by norm_num), hdet 132 (by norm_num), hdet 134 (by norm_num), hdet 135 (by norm_num), hdet 142 (by norm_num), hdet 147 (by norm_num), hdet 153 (by norm_num), hdet 157 (by norm_num), hdet 160 (by norm_num), hdet 163 (by norm_num), hdet 165 (by norm_num), hdet 170 (by norm_num), hdet 176 (by norm_num), hdet 180 (by norm_num), hdet 184 (by norm_num), hdet 187 (by norm_num), hdet 188 (by norm_num), hdet 194 (by norm_num), hdet 198 (by norm_num), hdet 204 (by norm_num), hdet 205 (by norm_num), hdet 206 (by norm_num), hdet 211 (by norm_num), hdet 213 (by norm_num), hdet 215 (by norm_num), hdet 219 (by norm_num), hdet 222 (by norm_num), hdet 224 (by norm_num), hdet 226 (by norm_num), hdet 228 (by norm_num), hdet 229 (by norm_num), hdet 231 (by norm_num), hdet 232 (by norm_num), hdet 233 (by norm_num)⟩)

theorem nsol_aux (g : Fin 715 → Fin 3 → GF4)
    (hsrc : ∀ e : Fin 715, tailF e ≠ ⟨0, by norm_num⟩ →
      g e ∈ Submodule.span GF4 (g '' {f | headF f = tailF e}))
    (hsink : ∀ t : Fin 248, 14 ≤ t.val → Submodule.span GF4 (g '' {f | headF f = t}) = ⊤) :
    False := by
  let v : ℕ → Fin 3 → GF4 := fun p => if hp : p < 715 then g ⟨p, hp⟩ else 0
  apply nogo v
  intro k hk
  have hedge : ∀ i, (hi : i < 702) → ∃ c : GF4, g ⟨13 + i, by omega⟩ = c • v (tri i) := by
    intro i hi
    have ht := tri_lt i
    have hne : tailF ⟨13 + i, by omega⟩ ≠ ⟨0, by norm_num⟩ := by
      intro h
      have := congrArg Fin.val h
      rw [tail_val] at this
      simp only [show ¬ (13 + i < 13) by omega, ↓reduceIte] at this
      omega
    have hmem := hsrc _ hne
    have hsub : g '' {f | headF f = tailF ⟨13 + i, by omega⟩} ⊆ {v (tri i)} := by
      rintro _ ⟨f, hf, rfl⟩
      have hfv := congrArg Fin.val hf
      rw [head_val, tail_val] at hfv
      simp only [show ¬ (13 + i < 13) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hfv
      have hf13 : f.val < 13 := by
        by_contra hc
        simp only [hc, ↓reduceIte] at hfv
        omega
      simp only [hf13, ↓reduceIte] at hfv
      have hfe : f = ⟨tri i, by omega⟩ := Fin.ext (by simp only; omega)
      show g f = v (tri i)
      simp only [v, show tri i < 715 by omega, ↓reduceDIte, hfe]
    have := Submodule.span_mono hsub hmem
    rw [Submodule.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc.symm⟩
  have hspan : Submodule.span GF4 {g ⟨13 + 3 * k, by omega⟩, g ⟨13 + (3 * k + 1), by omega⟩,
      g ⟨13 + (3 * k + 2), by omega⟩} = ⊤ := by
    have hs := hsink ⟨14 + k, by omega⟩ (by simp only; omega)
    rw [eq_top_iff, ← hs]
    apply Submodule.span_mono
    rintro _ ⟨f, hf, rfl⟩
    have hfv := congrArg Fin.val hf
    rw [head_val] at hfv
    have hf13 : ¬ f.val < 13 := by
      intro hc
      simp only [hc, ↓reduceIte] at hfv
      omega
    simp only [hf13, ↓reduceIte] at hfv
    have := f.isLt
    have h3 : f.val = 13 + 3 * k ∨ f.val = 13 + (3 * k + 1) ∨ f.val = 13 + (3 * k + 2) := by
      omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h3 with h | h | h
    · left; congr 1; exact Fin.ext h
    · right; left; congr 1; exact Fin.ext h
    · right; right; congr 1; exact Fin.ext h
  have hd := det_of_span _ _ _ hspan
  obtain ⟨c0, hc0⟩ := hedge (3 * k) (by omega)
  obtain ⟨c1, hc1⟩ := hedge (3 * k + 1) (by omega)
  obtain ⟨c2, hc2⟩ := hedge (3 * k + 2) (by omega)
  rw [hc0, hc1, hc2, det3_smul] at hd
  exact right_ne_zero_of_mul hd

theorem not_solvable4 : ¬ Solvable GF4 cex := by
  rintro ⟨g, hsrc, hsink⟩
  exact nsol_aux g (fun e he => hsrc e he)
    (fun t ht => hsink t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))

end MFMcex

theorem BR.solution : ¬ Goal := by
  intro hG
  exact MFMcex.not_solvable4
    (hG MFMcex.cex MFMcex.solvable3 MFMcex.GF4 (by rw [MFMcex.GF4.card]; norm_num))
