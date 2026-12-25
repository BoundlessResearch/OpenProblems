import Boundless.Problems.Curated.CorrelationClusteringStandardLPGap
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.OfScientific

namespace Dm0016Upper

abbrev D1 := List Int
abbrev D2 := List D1
abbrev D3 := List D2
abbrev D4 := List D3

def addD1 : D1 → D1 → D1
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: addD1 xs ys
def addD2 : D2 → D2 → D2
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addD1 x y :: addD2 xs ys
def addD3 : D3 → D3 → D3
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addD2 x y :: addD3 xs ys
def addD4 : D4 → D4 → D4
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addD3 x y :: addD4 xs ys

def mapD1 (f : Int → Int) : D1 → D1 := List.map f
def mapD2 (f : Int → Int) : D2 → D2 := List.map (mapD1 f)
def mapD3 (f : Int → Int) : D3 → D3 := List.map (mapD2 f)
def mapD4 (f : Int → Int) : D4 → D4 := List.map (mapD3 f)

def mulLinD3 (a0 a1 a2 : Int) (p : D3) : D3 :=
  let t0 : D3 := if a0 == 0 then [] else [] :: mapD3 (a0 * ·) p
  let t1 : D3 := if a1 == 0 then [] else p.map fun x => [] :: mapD2 (a1 * ·) x
  let t2 : D3 := if a2 == 0 then [] else p.map fun x => x.map fun y => 0 :: mapD1 (a2 * ·) y
  addD3 t0 (addD3 t1 t2)

def mulLinD4 (a0 a1 a2 a3 : Int) (p : D4) : D4 :=
  let t0 : D4 := if a0 == 0 then [] else [] :: mapD4 (a0 * ·) p
  let t1 : D4 := if a1 == 0 then [] else p.map fun x => [] :: mapD3 (a1 * ·) x
  let t2 : D4 := if a2 == 0 then [] else
    p.map fun x => x.map fun y => [] :: mapD2 (a2 * ·) y
  let t3 : D4 := if a3 == 0 then [] else
    p.map fun x => x.map fun y => y.map fun z => 0 :: mapD1 (a3 * ·) z
  addD4 (addD4 t0 t1) (addD4 t2 t3)

def powLinD3 (a0 a1 a2 : Int) : Nat → D3 → D3
  | 0, p => p | n + 1, p => powLinD3 a0 a1 a2 n (mulLinD3 a0 a1 a2 p)

def powLinD4 (a0 a1 a2 a3 : Int) : Nat → D4 → D4
  | 0, p => p | n + 1, p => powLinD4 a0 a1 a2 a3 n (mulLinD4 a0 a1 a2 a3 p)

def mulD1 (p q : D1) : D1 := p.foldr (fun c acc => addD1 (mapD1 (c * ·) q) (0 :: acc)) []
def mulD2 (p q : D2) : D2 := p.foldr (fun r acc => addD2 (q.map (mulD1 r)) ([] :: acc)) []
def mulD3 (p q : D3) : D3 := p.foldr (fun s acc => addD3 (q.map (mulD2 s)) ([] :: acc)) []

def trimD1 : D1 → D1
  | [] => []
  | x :: xs => let t := trimD1 xs; if t.isEmpty && x == 0 then [] else x :: t
def trimD2 : D2 → D2
  | [] => []
  | x :: xs => let h := trimD1 x; let t := trimD2 xs; if t.isEmpty && h.isEmpty then [] else h :: t
def trimD3 : D3 → D3
  | [] => []
  | x :: xs => let h := trimD2 x; let t := trimD3 xs; if t.isEmpty && h.isEmpty then [] else h :: t

def evalD1 (r : ℝ) : D1 → ℝ
  | [] => 0 | x :: xs => (x : ℝ) + r * evalD1 r xs
def evalD2 (r1 r2 : ℝ) : D2 → ℝ
  | [] => 0 | x :: xs => evalD1 r2 x + r1 * evalD2 r1 r2 xs
def evalD3 (r0 r1 r2 : ℝ) : D3 → ℝ
  | [] => 0 | x :: xs => evalD2 r1 r2 x + r0 * evalD3 r0 r1 r2 xs
def evalD4 (r0 r1 r2 r3 : ℝ) : D4 → ℝ
  | [] => 0 | x :: xs => evalD3 r1 r2 r3 x + r0 * evalD4 r0 r1 r2 r3 xs

theorem evalD1_add (r : ℝ) : ∀ a b, evalD1 r (addD1 a b) = evalD1 r a + evalD1 r b
  | [], b => by simp [addD1, evalD1]
  | _ :: _, [] => by simp [addD1, evalD1]
  | x :: xs, y :: ys => by
    simp [addD1, evalD1, evalD1_add r xs ys, Int.cast_add, mul_add, add_add_add_comm]

theorem evalD2_add (r1 r2 : ℝ) : ∀ a b, evalD2 r1 r2 (addD2 a b) = evalD2 r1 r2 a + evalD2 r1 r2 b
  | [], b => by simp [addD2, evalD2]
  | _ :: _, [] => by simp [addD2, evalD2]
  | x :: xs, y :: ys => by
    simp [addD2, evalD2, evalD1_add, evalD2_add r1 r2 xs ys, mul_add, add_add_add_comm]

theorem evalD3_add (r0 r1 r2 : ℝ) :
    ∀ a b, evalD3 r0 r1 r2 (addD3 a b) = evalD3 r0 r1 r2 a + evalD3 r0 r1 r2 b
  | [], b => by simp [addD3, evalD3]
  | _ :: _, [] => by simp [addD3, evalD3]
  | x :: xs, y :: ys => by
    simp [addD3, evalD3, evalD2_add, evalD3_add r0 r1 r2 xs ys, mul_add, add_add_add_comm]

theorem evalD4_add (r0 r1 r2 r3 : ℝ) :
    ∀ a b, evalD4 r0 r1 r2 r3 (addD4 a b) = evalD4 r0 r1 r2 r3 a + evalD4 r0 r1 r2 r3 b
  | [], b => by simp [addD4, evalD4]
  | _ :: _, [] => by simp [addD4, evalD4]
  | x :: xs, y :: ys => by
    simp [addD4, evalD4, evalD3_add, evalD4_add r0 r1 r2 r3 xs ys, mul_add, add_add_add_comm]

theorem evalD1_map (r : ℝ) (c : Int) : ∀ p, evalD1 r (mapD1 (c * ·) p) = (c : ℝ) * evalD1 r p
  | [] => by simp [mapD1, evalD1]
  | x :: xs => by
    change (↑(c * x) : ℝ) + r * evalD1 r (mapD1 (c * ·) xs) = ↑c * (↑x + r * evalD1 r xs)
    rw [evalD1_map r c xs, Int.cast_mul, mul_add, mul_left_comm]

theorem evalD2_map (r1 r2 : ℝ) (c : Int) :
    ∀ p, evalD2 r1 r2 (mapD2 (c * ·) p) = (c : ℝ) * evalD2 r1 r2 p
  | [] => by simp [mapD2, evalD2]
  | x :: xs => by
    change evalD1 r2 (mapD1 (c * ·) x) + r1 * evalD2 r1 r2 (mapD2 (c * ·) xs) =
      ↑c * (evalD1 r2 x + r1 * evalD2 r1 r2 xs)
    rw [evalD1_map, evalD2_map r1 r2 c xs, mul_add, mul_left_comm]

theorem evalD3_map (r0 r1 r2 : ℝ) (c : Int) :
    ∀ p, evalD3 r0 r1 r2 (mapD3 (c * ·) p) = (c : ℝ) * evalD3 r0 r1 r2 p
  | [] => by simp [mapD3, evalD3]
  | x :: xs => by
    change evalD2 r1 r2 (mapD2 (c * ·) x) + r0 * evalD3 r0 r1 r2 (mapD3 (c * ·) xs) =
      ↑c * (evalD2 r1 r2 x + r0 * evalD3 r0 r1 r2 xs)
    rw [evalD2_map, evalD3_map r0 r1 r2 c xs, mul_add, mul_left_comm]

theorem evalD4_map (r0 r1 r2 r3 : ℝ) (c : Int) :
    ∀ p, evalD4 r0 r1 r2 r3 (mapD4 (c * ·) p) = (c : ℝ) * evalD4 r0 r1 r2 r3 p
  | [] => by simp [mapD4, evalD4]
  | x :: xs => by
    change evalD3 r1 r2 r3 (mapD3 (c * ·) x) + r0 * evalD4 r0 r1 r2 r3 (mapD4 (c * ·) xs) =
      ↑c * (evalD3 r1 r2 r3 x + r0 * evalD4 r0 r1 r2 r3 xs)
    rw [evalD3_map, evalD4_map r0 r1 r2 r3 c xs, mul_add, mul_left_comm]

theorem evalD1_shift (r : ℝ) (p : D1) : evalD1 r (0 :: p) = r * evalD1 r p := by
  simp [evalD1]
theorem evalD2_shift (r1 r2 : ℝ) (p : D2) : evalD2 r1 r2 ([] :: p) = r1 * evalD2 r1 r2 p := by
  simp [evalD2, evalD1]
theorem evalD3_shift (r0 r1 r2 : ℝ) (p : D3) :
    evalD3 r0 r1 r2 ([] :: p) = r0 * evalD3 r0 r1 r2 p := by
  simp [evalD3, evalD2]
theorem evalD4_shift (r0 r1 r2 r3 : ℝ) (p : D4) :
    evalD4 r0 r1 r2 r3 ([] :: p) = r0 * evalD4 r0 r1 r2 r3 p := by
  simp [evalD4, evalD3]

theorem evalD1_mul_l (r : ℝ) (p q : D1) : evalD1 r (mulD1 p q) = evalD1 r p * evalD1 r q := by
  induction p with
  | nil => simp [mulD1, evalD1]
  | cons c cs ih =>
    simp only [mulD1, List.foldr_cons] at ih ⊢
    rw [evalD1_add, evalD1_map, evalD1_shift, ih]
    simp only [evalD1, add_mul, mul_assoc]

theorem evalD2_mul (r1 r2 : ℝ) (p q : D2) :
    evalD2 r1 r2 (mulD2 p q) = evalD2 r1 r2 p * evalD2 r1 r2 q := by
  induction p with
  | nil => simp [mulD2, evalD2]
  | cons a as ih =>
    have hm : ∀ qs : D2, evalD2 r1 r2 (qs.map (mulD1 a)) = evalD1 r2 a * evalD2 r1 r2 qs := by
      intro qs; induction qs with
      | nil => simp [evalD2]
      | cons q1 q2 ihq =>
        simp only [List.map_cons, evalD2, evalD1_mul_l, ihq, mul_add]
        simp only [mul_left_comm]
    simp only [mulD2, List.foldr_cons] at ih ⊢
    rw [evalD2_add, hm, evalD2_shift, ih]
    simp only [evalD2, add_mul, mul_assoc]

theorem evalD3_mul (r0 r1 r2 : ℝ) (p q : D3) :
    evalD3 r0 r1 r2 (mulD3 p q) = evalD3 r0 r1 r2 p * evalD3 r0 r1 r2 q := by
  induction p with
  | nil => simp [mulD3, evalD3]
  | cons a as ih =>
    have hm : ∀ qs : D3,
        evalD3 r0 r1 r2 (qs.map (mulD2 a)) = evalD2 r1 r2 a * evalD3 r0 r1 r2 qs := by
      intro qs; induction qs with
      | nil => simp [evalD3]
      | cons q1 q2 ihq =>
        simp only [List.map_cons, evalD3, evalD2_mul, ihq, mul_add]
        simp only [mul_left_comm]
    simp only [mulD3, List.foldr_cons] at ih ⊢
    rw [evalD3_add, hm, evalD3_shift, ih]
    simp only [evalD3, add_mul, mul_assoc]

theorem evalD1_trim (r : ℝ) : ∀ p, evalD1 r (trimD1 p) = evalD1 r p
  | [] => rfl
  | x :: xs => by
    simp only [trimD1]
    split
    next h =>
      have ht : trimD1 xs = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).1
      have hx : x = 0 := by simpa using (Bool.and_eq_true _ _ |>.mp h).2
      have ih := evalD1_trim r xs
      rw [ht, evalD1] at ih
      simp [evalD1, hx, ← ih]
    next => simp [evalD1, evalD1_trim r xs]

theorem evalD2_trim (r1 r2 : ℝ) : ∀ p, evalD2 r1 r2 (trimD2 p) = evalD2 r1 r2 p
  | [] => rfl
  | x :: xs => by
    simp only [trimD2]
    split
    next h =>
      have hh : trimD1 x = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).2
      have ht : trimD2 xs = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).1
      have ih1 := evalD1_trim r2 x; rw [hh, evalD1] at ih1
      have ih2 := evalD2_trim r1 r2 xs; rw [ht, evalD2] at ih2
      simp [evalD2, ← ih1, ← ih2]
    next => simp [evalD2, evalD1_trim, evalD2_trim r1 r2 xs]

theorem evalD3_trim (r0 r1 r2 : ℝ) : ∀ p, evalD3 r0 r1 r2 (trimD3 p) = evalD3 r0 r1 r2 p
  | [] => rfl
  | x :: xs => by
    simp only [trimD3]
    split
    next h =>
      have hh : trimD2 x = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).2
      have ht : trimD3 xs = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).1
      have ih1 := evalD2_trim r1 r2 x; rw [hh, evalD2] at ih1
      have ih2 := evalD3_trim r0 r1 r2 xs; rw [ht, evalD3] at ih2
      simp [evalD3, ← ih1, ← ih2]
    next => simp [evalD3, evalD2_trim, evalD3_trim r0 r1 r2 xs]

theorem evalD2_map1_shift (r1 r2 : ℝ) (a : Int) : ∀ p : D2,
    evalD2 r1 r2 (p.map fun y => 0 :: mapD1 (a * ·) y) = (a : ℝ) * r2 * evalD2 r1 r2 p
  | [] => by simp [evalD2]
  | y :: ys => by
    simp only [List.map_cons, evalD2, evalD1_shift, evalD1_map, evalD2_map1_shift r1 r2 a ys]
    rw [mul_comm (↑a : ℝ) r2, mul_left_comm r1 (r2 * ↑a), ← mul_assoc r2 (↑a : ℝ), ← mul_add]

theorem evalD3_map2_shift (r0 r1 r2 : ℝ) (a : Int) : ∀ p : D3,
    evalD3 r0 r1 r2 (p.map fun x => [] :: mapD2 (a * ·) x) = (a : ℝ) * r1 * evalD3 r0 r1 r2 p
  | [] => by simp [evalD3]
  | x :: xs => by
    simp only [List.map_cons, evalD3, evalD2_shift, evalD2_map, evalD3_map2_shift r0 r1 r2 a xs]
    rw [mul_comm (↑a : ℝ) r1, mul_left_comm r0 (r1 * ↑a), ← mul_assoc r1 (↑a : ℝ), ← mul_add]

theorem evalD3_map1_shift (r0 r1 r2 : ℝ) (a : Int) : ∀ p : D3,
    evalD3 r0 r1 r2 (p.map fun x => x.map fun y => 0 :: mapD1 (a * ·) y) =
      (a : ℝ) * r2 * evalD3 r0 r1 r2 p
  | [] => by simp [evalD3]
  | x :: xs => by
    simp only [List.map_cons, evalD3, evalD2_map1_shift, evalD3_map1_shift r0 r1 r2 a xs]
    rw [mul_add, mul_left_comm r0 ((↑a : ℝ) * r2)]

theorem evalD4_map3_shift (r0 r1 r2 r3 : ℝ) (a : Int) : ∀ p : D4,
    evalD4 r0 r1 r2 r3 (p.map fun x => [] :: mapD3 (a * ·) x) =
      (a : ℝ) * r1 * evalD4 r0 r1 r2 r3 p
  | [] => by simp [evalD4]
  | x :: xs => by
    simp only [List.map_cons, evalD4, evalD3_shift, evalD3_map, evalD4_map3_shift r0 r1 r2 r3 a xs]
    rw [mul_comm (↑a : ℝ) r1, mul_left_comm r0 (r1 * ↑a), ← mul_assoc r1 (↑a : ℝ), ← mul_add]

theorem evalD4_map2_shift (r0 r1 r2 r3 : ℝ) (a : Int) : ∀ p : D4,
    evalD4 r0 r1 r2 r3 (p.map fun x => x.map fun y => [] :: mapD2 (a * ·) y) =
      (a : ℝ) * r2 * evalD4 r0 r1 r2 r3 p
  | [] => by simp [evalD4]
  | x :: xs => by
    simp only [List.map_cons, evalD4, evalD3_map2_shift, evalD4_map2_shift r0 r1 r2 r3 a xs]
    rw [mul_add, mul_left_comm r0 ((↑a : ℝ) * r2)]

theorem evalD4_map1_shift (r0 r1 r2 r3 : ℝ) (a : Int) : ∀ p : D4,
    evalD4 r0 r1 r2 r3 (p.map fun x => x.map fun y => y.map fun z => 0 :: mapD1 (a * ·) z) =
      (a : ℝ) * r3 * evalD4 r0 r1 r2 r3 p
  | [] => by simp [evalD4]
  | x :: xs => by
    simp only [List.map_cons, evalD4, evalD3_map1_shift, evalD4_map1_shift r0 r1 r2 r3 a xs]
    rw [mul_add, mul_left_comm r0 ((↑a : ℝ) * r3)]

theorem evalD3_mulLin (r0 r1 r2 : ℝ) (a0 a1 a2 : Int) (p : D3) :
    evalD3 r0 r1 r2 (mulLinD3 a0 a1 a2 p) =
      ((a0 : ℝ) * r0 + (a1 : ℝ) * r1 + (a2 : ℝ) * r2) * evalD3 r0 r1 r2 p := by
  simp only [mulLinD3, evalD3_add]
  have h0 : evalD3 r0 r1 r2 (if a0 == 0 then [] else [] :: mapD3 (a0 * ·) p) =
      (a0 : ℝ) * r0 * evalD3 r0 r1 r2 p := by
    by_cases h : a0 = 0
    · simp [h, evalD3]
    · simp [beq_false_of_ne h, evalD3_shift, evalD3_map, mul_comm (↑a0 : ℝ) r0, mul_assoc]
  have h1 : evalD3 r0 r1 r2 (if a1 == 0 then [] else p.map fun x => [] :: mapD2 (a1 * ·) x) =
      (a1 : ℝ) * r1 * evalD3 r0 r1 r2 p := by
    by_cases h : a1 = 0
    · simp [h, evalD3]
    · simp [beq_false_of_ne h, evalD3_map2_shift]
  have h2 : evalD3 r0 r1 r2
      (if a2 == 0 then [] else p.map fun x => x.map fun y => 0 :: mapD1 (a2 * ·) y) =
      (a2 : ℝ) * r2 * evalD3 r0 r1 r2 p := by
    by_cases h : a2 = 0
    · simp [h, evalD3]
    · simp [beq_false_of_ne h, evalD3_map1_shift]
  rw [h0, h1, h2, add_mul, add_mul, add_assoc]

theorem evalD4_mulLin (r0 r1 r2 r3 : ℝ) (a0 a1 a2 a3 : Int) (p : D4) :
    evalD4 r0 r1 r2 r3 (mulLinD4 a0 a1 a2 a3 p) =
      ((a0 : ℝ) * r0 + (a1 : ℝ) * r1 + (a2 : ℝ) * r2 + (a3 : ℝ) * r3) * evalD4 r0 r1 r2 r3 p := by
  simp only [mulLinD4, evalD4_add]
  have h0 : evalD4 r0 r1 r2 r3 (if a0 == 0 then [] else [] :: mapD4 (a0 * ·) p) =
      (a0 : ℝ) * r0 * evalD4 r0 r1 r2 r3 p := by
    by_cases h : a0 = 0
    · simp [h, evalD4]
    · simp [beq_false_of_ne h, evalD4_shift, evalD4_map, mul_comm (↑a0 : ℝ) r0, mul_assoc]
  have h1 : evalD4 r0 r1 r2 r3 (if a1 == 0 then [] else p.map fun x => [] :: mapD3 (a1 * ·) x) =
      (a1 : ℝ) * r1 * evalD4 r0 r1 r2 r3 p := by
    by_cases h : a1 = 0
    · simp [h, evalD4]
    · simp [beq_false_of_ne h, evalD4_map3_shift]
  have h2 : evalD4 r0 r1 r2 r3
      (if a2 == 0 then [] else p.map fun x => x.map fun y => [] :: mapD2 (a2 * ·) y) =
      (a2 : ℝ) * r2 * evalD4 r0 r1 r2 r3 p := by
    by_cases h : a2 = 0
    · simp [h, evalD4]
    · simp [beq_false_of_ne h, evalD4_map2_shift]
  have h3 : evalD4 r0 r1 r2 r3 (if a3 == 0 then [] else
      p.map fun x => x.map fun y => y.map fun z => 0 :: mapD1 (a3 * ·) z) =
      (a3 : ℝ) * r3 * evalD4 r0 r1 r2 r3 p := by
    by_cases h : a3 = 0
    · simp [h, evalD4]
    · simp [beq_false_of_ne h, evalD4_map1_shift]
  simp only [h0, h1, h2, h3, add_mul, add_assoc]

inductive Expr3 where
  | c : Int → Expr3 | var : Fin 3 → Expr3
  | add : Expr3 → Expr3 → Expr3 | sub : Expr3 → Expr3 → Expr3 | mul : Expr3 → Expr3 → Expr3
def sqE (e : Expr3) : Expr3 := .mul e e

def exprToD3 : Expr3 → D3
  | .c k => if k == 0 then [] else [[[k]]]
  | .var 0 => [[], [[1]]] | .var 1 => [[[], [1]]] | .var 2 => [[[0, 1]]]
  | .add a b => addD3 (exprToD3 a) (exprToD3 b)
  | .sub a b => addD3 (exprToD3 a) (mapD3 (-1 * ·) (exprToD3 b))
  | .mul a b => mulD3 (exprToD3 a) (exprToD3 b)

def evalExpr3 (x y z : ℝ) : Expr3 → ℝ
  | .c k => (k : ℝ) | .var 0 => x | .var 1 => y | .var 2 => z
  | .add a b => evalExpr3 x y z a + evalExpr3 x y z b
  | .sub a b => evalExpr3 x y z a - evalExpr3 x y z b
  | .mul a b => evalExpr3 x y z a * evalExpr3 x y z b

theorem evalD3_exprToD3 (x y z : ℝ) : ∀ e : Expr3, evalD3 x y z (exprToD3 e) = evalExpr3 x y z e
  | .c k => by by_cases hk : k = 0 <;> simp [exprToD3, evalExpr3, evalD3, evalD2, evalD1, hk]
  | .var 0 => by simp [exprToD3, evalExpr3, evalD3, evalD2, evalD1]
  | .var 1 => by simp [exprToD3, evalExpr3, evalD3, evalD2, evalD1]
  | .var 2 => by simp [exprToD3, evalExpr3, evalD3, evalD2, evalD1]
  | .add a b => by
    simp [exprToD3, evalExpr3, evalD3_add, evalD3_exprToD3 x y z a,
      evalD3_exprToD3 x y z b]
  | .sub a b => by
    dsimp [exprToD3, evalExpr3]
    rw [evalD3_add, evalD3_map, evalD3_exprToD3 x y z a, evalD3_exprToD3 x y z b]
    simp [sub_eq_add_neg]
  | .mul a b => by
    simp [exprToD3, evalExpr3, evalD3_mul, evalD3_exprToD3 x y z a,
      evalD3_exprToD3 x y z b]

theorem expr3_eq_of_decide (e1 e2 : Expr3)
    (h : (trimD3 (exprToD3 e1) == trimD3 (exprToD3 e2)) = true) (x y z : ℝ) :
    evalExpr3 x y z e1 = evalExpr3 x y z e2 := by
  have heq : trimD3 (exprToD3 e1) = trimD3 (exprToD3 e2) := beq_iff_eq.mp h
  rw [← evalD3_exprToD3, ← evalD3_trim, heq, evalD3_trim, evalD3_exprToD3]

inductive H3 where
  | zero : H3 | cs : Nat → Int → H3 | muls : Nat → H3 → H3
  | mulv : Fin 3 → H3 → H3 | add : H3 → H3 → H3

def hToExpr3 : H3 → Expr3
  | .zero => .c 0 | .cs _ k => .c k | .muls _ h => hToExpr3 h
  | .mulv v h => .mul (.var v) (hToExpr3 h) | .add a b => .add (hToExpr3 a) (hToExpr3 b)

def evalRealH3 (x y z : ℝ) : H3 → ℝ
  | .zero => 0 | .cs _ k => (k : ℝ) | .muls _ h => evalRealH3 x y z h
  | .mulv 0 h => x * evalRealH3 x y z h | .mulv 1 h => y * evalRealH3 x y z h
  | .mulv 2 h => z * evalRealH3 x y z h | .add a b => evalRealH3 x y z a + evalRealH3 x y z b

theorem evalExpr3_hToExpr3 (x y z : ℝ) : ∀ h : H3, evalExpr3 x y z (hToExpr3 h) = evalRealH3 x y z h
  | .zero => by simp [hToExpr3, evalExpr3, evalRealH3]
  | .cs _ _ => rfl
  | .muls _ h => evalExpr3_hToExpr3 x y z h
  | .mulv 0 h => by simp [hToExpr3, evalExpr3, evalRealH3, evalExpr3_hToExpr3 x y z h]
  | .mulv 1 h => by simp [hToExpr3, evalExpr3, evalRealH3, evalExpr3_hToExpr3 x y z h]
  | .mulv 2 h => by simp [hToExpr3, evalExpr3, evalRealH3, evalExpr3_hToExpr3 x y z h]
  | .add a b => by
    simp [hToExpr3, evalExpr3, evalRealH3, evalExpr3_hToExpr3 x y z a,
      evalExpr3_hToExpr3 x y z b]

def okH : Nat → H3 → Bool
  | _, .zero => true
  | d, .cs rem _ => rem == d
  | d, .muls k h => decide (k ≤ d) && okH (d - k) h
  | d, .mulv _ h => decide (1 ≤ d) && okH (d - 1) h
  | d, .add a b => okH d a && okH d b

def evalHD3 (vx vy vz : Int × Int × Int) (M : Int) : H3 → D3
  | .zero => []
  | .cs rem c => powLinD3 M M M rem [[[c]]]
  | .muls k h => powLinD3 M M M k (evalHD3 vx vy vz M h)
  | .mulv 0 h => mulLinD3 vx.1 vx.2.1 vx.2.2 (evalHD3 vx vy vz M h)
  | .mulv 1 h => mulLinD3 vy.1 vy.2.1 vy.2.2 (evalHD3 vx vy vz M h)
  | .mulv 2 h => mulLinD3 vz.1 vz.2.1 vz.2.2 (evalHD3 vx vy vz M h)
  | .add a b => addD3 (evalHD3 vx vy vz M a) (evalHD3 vx vy vz M b)

def evalHD4 (vx vy vz : Int × Int × Int × Int) (M : Int) : H3 → D4
  | .zero => []
  | .cs rem c => powLinD4 M M M M rem [[[[c]]]]
  | .muls k h => powLinD4 M M M M k (evalHD4 vx vy vz M h)
  | .mulv 0 h => mulLinD4 vx.1 vx.2.1 vx.2.2.1 vx.2.2.2 (evalHD4 vx vy vz M h)
  | .mulv 1 h => mulLinD4 vy.1 vy.2.1 vy.2.2.1 vy.2.2.2 (evalHD4 vx vy vz M h)
  | .mulv 2 h => mulLinD4 vz.1 vz.2.1 vz.2.2.1 vz.2.2.2 (evalHD4 vx vy vz M h)
  | .add a b => addD4 (evalHD4 vx vy vz M a) (evalHD4 vx vy vz M b)

def nnD1 : D1 → Bool
  | [] => true
  | c :: t => match c with | .ofNat _ => nnD1 t | .negSucc _ => false
def nnD2 : D2 → Bool | [] => true | x :: t => nnD1 x && nnD2 t
def nnD3 : D3 → Bool | [] => true | x :: t => nnD2 x && nnD3 t
def nnD4 : D4 → Bool | [] => true | x :: t => nnD3 x && nnD4 t

theorem nnD1_nonneg (r : ℝ) (hr : 0 ≤ r) : ∀ p, nnD1 p = true → 0 ≤ evalD1 r p
  | [], _ => le_rfl
  | c :: cs, h => by
    cases c with
    | ofNat n =>
      simp only [nnD1] at h
      exact add_nonneg (by simp) (mul_nonneg hr (nnD1_nonneg r hr cs h))
    | negSucc _ => simp [nnD1] at h

theorem nnD2_nonneg (r1 r2 : ℝ) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) :
    ∀ p, nnD2 p = true → 0 ≤ evalD2 r1 r2 p
  | [], _ => le_rfl
  | x :: xs, h => by
    have ha := Bool.and_eq_true _ _ |>.mp h
    exact add_nonneg (nnD1_nonneg r2 h2 x ha.1) (mul_nonneg h1 (nnD2_nonneg r1 r2 h1 h2 xs ha.2))

theorem nnD3_nonneg (r0 r1 r2 : ℝ) (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) :
    ∀ p, nnD3 p = true → 0 ≤ evalD3 r0 r1 r2 p
  | [], _ => le_rfl
  | x :: xs, h => by
    have ha := Bool.and_eq_true _ _ |>.mp h
    exact add_nonneg (nnD2_nonneg r1 r2 h1 h2 x ha.1)
      (mul_nonneg h0 (nnD3_nonneg r0 r1 r2 h0 h1 h2 xs ha.2))

theorem nnD4_nonneg (r0 r1 r2 r3 : ℝ) (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) (h3 : 0 ≤ r3) :
    ∀ p, nnD4 p = true → 0 ≤ evalD4 r0 r1 r2 r3 p
  | [], _ => le_rfl
  | x :: xs, h => by
    have ha := Bool.and_eq_true _ _ |>.mp h
    exact add_nonneg (nnD3_nonneg r1 r2 r3 h1 h2 h3 x ha.1)
      (mul_nonneg h0 (nnD4_nonneg r0 r1 r2 r3 h0 h1 h2 h3 xs ha.2))

theorem evalD3_powLin (r0 r1 r2 : ℝ) (a0 a1 a2 : Int) (n : Nat) (p : D3) :
    evalD3 r0 r1 r2 (powLinD3 a0 a1 a2 n p) =
      ((a0 : ℝ) * r0 + (a1 : ℝ) * r1 + (a2 : ℝ) * r2) ^ n * evalD3 r0 r1 r2 p := by
  induction n generalizing p with
  | zero => simp [powLinD3]
  | succ k ih =>
    simp only [powLinD3, ih, evalD3_mulLin, pow_succ]; simp only [mul_left_comm, mul_assoc]

theorem evalD4_powLin (r0 r1 r2 r3 : ℝ) (a0 a1 a2 a3 : Int) (n : Nat) (p : D4) :
    evalD4 r0 r1 r2 r3 (powLinD4 a0 a1 a2 a3 n p) =
      ((a0 : ℝ) * r0 + (a1 : ℝ) * r1 + (a2 : ℝ) * r2 + (a3 : ℝ) * r3) ^ n *
        evalD4 r0 r1 r2 r3 p := by
  induction n generalizing p with
  | zero => simp [powLinD4]
  | succ k ih =>
    simp only [powLinD4, ih, evalD4_mulLin, pow_succ]; simp only [mul_left_comm, mul_assoc]

theorem evalHD3_sound (vx vy vz : Int × Int × Int) (M : Int) (w0 w1 w2 x y z : ℝ)
    (hsum : w0 + w1 + w2 = 1)
    (hx : (M : ℝ) * x = (vx.1 : ℝ) * w0 + (vx.2.1 : ℝ) * w1 + (vx.2.2 : ℝ) * w2)
    (hy : (M : ℝ) * y = (vy.1 : ℝ) * w0 + (vy.2.1 : ℝ) * w1 + (vy.2.2 : ℝ) * w2)
    (hz : (M : ℝ) * z = (vz.1 : ℝ) * w0 + (vz.2.1 : ℝ) * w1 + (vz.2.2 : ℝ) * w2) :
    ∀ (d : Nat) (h : H3), okH d h = true →
      evalD3 w0 w1 w2 (evalHD3 vx vy vz M h) = (M : ℝ) ^ d * evalRealH3 x y z h
  | _, .zero, _ => by simp [evalHD3, evalRealH3, evalD3]
  | d, .cs rem c, hok => by
    have hrem : rem = d := by simpa [okH] using hok
    subst hrem
    simp only [evalHD3, evalD3_powLin, evalRealH3, evalD3, evalD2, evalD1,
      add_zero, mul_zero, ← mul_add, hsum, mul_one]
  | d, .muls k h, hok => by
    have hk : k ≤ d := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
    have hsub : okH (d - k) h = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have ih := evalHD3_sound vx vy vz M w0 w1 w2 x y z hsum hx hy hz (d - k) h hsub
    simp only [evalHD3, evalD3_powLin, evalRealH3]
    rw [ih, ← mul_add, ← mul_add, hsum, mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  | d, .mulv 0 h, hok => by
    have h1 : 1 ≤ d := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
    have hsub : okH (d - 1) h = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have ih := evalHD3_sound vx vy vz M w0 w1 w2 x y z hsum hx hy hz (d - 1) h hsub
    simp only [evalHD3, evalD3_mulLin, evalRealH3]
    rw [ih, ← hx, mul_assoc, mul_left_comm x, ← mul_assoc (M : ℝ), ← pow_succ',
      Nat.sub_add_cancel h1]
  | d, .mulv 1 h, hok => by
    have h1 : 1 ≤ d := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
    have hsub : okH (d - 1) h = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have ih := evalHD3_sound vx vy vz M w0 w1 w2 x y z hsum hx hy hz (d - 1) h hsub
    simp only [evalHD3, evalD3_mulLin, evalRealH3]
    rw [ih, ← hy, mul_assoc, mul_left_comm y, ← mul_assoc (M : ℝ), ← pow_succ',
      Nat.sub_add_cancel h1]
  | d, .mulv 2 h, hok => by
    have h1 : 1 ≤ d := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
    have hsub : okH (d - 1) h = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have ih := evalHD3_sound vx vy vz M w0 w1 w2 x y z hsum hx hy hz (d - 1) h hsub
    simp only [evalHD3, evalD3_mulLin, evalRealH3]
    rw [ih, ← hz, mul_assoc, mul_left_comm z, ← mul_assoc (M : ℝ), ← pow_succ',
      Nat.sub_add_cancel h1]
  | d, .add a b, hok => by
    have ha := Bool.and_eq_true _ _ |>.mp hok
    have iha := evalHD3_sound vx vy vz M w0 w1 w2 x y z hsum hx hy hz d a ha.1
    have ihb := evalHD3_sound vx vy vz M w0 w1 w2 x y z hsum hx hy hz d b ha.2
    simp only [evalHD3, evalD3_add, evalRealH3, iha, ihb, mul_add]

theorem evalHD4_sound (vx vy vz : Int × Int × Int × Int) (M : Int) (w0 w1 w2 w3 x y z : ℝ)
    (hsum : w0 + w1 + w2 + w3 = 1)
    (hx : (M : ℝ) * x = (vx.1:ℝ)*w0 + (vx.2.1:ℝ)*w1 + (vx.2.2.1:ℝ)*w2 + (vx.2.2.2:ℝ)*w3)
    (hy : (M : ℝ) * y = (vy.1:ℝ)*w0 + (vy.2.1:ℝ)*w1 + (vy.2.2.1:ℝ)*w2 + (vy.2.2.2:ℝ)*w3)
    (hz : (M : ℝ) * z = (vz.1:ℝ)*w0 + (vz.2.1:ℝ)*w1 + (vz.2.2.1:ℝ)*w2 + (vz.2.2.2:ℝ)*w3) :
    ∀ (d : Nat) (h : H3), okH d h = true →
      evalD4 w0 w1 w2 w3 (evalHD4 vx vy vz M h) = (M : ℝ) ^ d * evalRealH3 x y z h
  | _, .zero, _ => by simp [evalHD4, evalRealH3, evalD4]
  | d, .cs rem c, hok => by
    have hrem : rem = d := by simpa [okH] using hok
    subst hrem
    simp only [evalHD4, evalD4_powLin, evalRealH3, evalD4, evalD3, evalD2, evalD1,
      add_zero, mul_zero, ← mul_add, hsum, mul_one]
  | d, .muls k h, hok => by
    have hk : k ≤ d := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
    have hsub : okH (d - k) h = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have ih := evalHD4_sound vx vy vz M w0 w1 w2 w3 x y z hsum hx hy hz (d - k) h hsub
    simp only [evalHD4, evalD4_powLin, evalRealH3]
    rw [ih, ← mul_add, ← mul_add, ← mul_add, hsum, mul_one, ← mul_assoc,
      ← pow_add, Nat.add_sub_of_le hk]
  | d, .mulv 0 h, hok => by
    have h1 : 1 ≤ d := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
    have hsub : okH (d - 1) h = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have ih := evalHD4_sound vx vy vz M w0 w1 w2 w3 x y z hsum hx hy hz (d - 1) h hsub
    simp only [evalHD4, evalD4_mulLin, evalRealH3]
    rw [ih, ← hx, mul_assoc, mul_left_comm x, ← mul_assoc (M : ℝ), ← pow_succ',
      Nat.sub_add_cancel h1]
  | d, .mulv 1 h, hok => by
    have h1 : 1 ≤ d := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
    have hsub : okH (d - 1) h = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have ih := evalHD4_sound vx vy vz M w0 w1 w2 w3 x y z hsum hx hy hz (d - 1) h hsub
    simp only [evalHD4, evalD4_mulLin, evalRealH3]
    rw [ih, ← hy, mul_assoc, mul_left_comm y, ← mul_assoc (M : ℝ), ← pow_succ',
      Nat.sub_add_cancel h1]
  | d, .mulv 2 h, hok => by
    have h1 : 1 ≤ d := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hok).1
    have hsub : okH (d - 1) h = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have ih := evalHD4_sound vx vy vz M w0 w1 w2 w3 x y z hsum hx hy hz (d - 1) h hsub
    simp only [evalHD4, evalD4_mulLin, evalRealH3]
    rw [ih, ← hz, mul_assoc, mul_left_comm z, ← mul_assoc (M : ℝ), ← pow_succ',
      Nat.sub_add_cancel h1]
  | d, .add a b, hok => by
    have ha := Bool.and_eq_true _ _ |>.mp hok
    have iha := evalHD4_sound vx vy vz M w0 w1 w2 w3 x y z hsum hx hy hz d a ha.1
    have ihb := evalHD4_sound vx vy vz M w0 w1 w2 w3 x y z hsum hx hy hz d b ha.2
    simp only [evalHD4, evalD4_add, evalRealH3, iha, ihb, mul_add]

inductive Tree3 where | leaf : Tree3 | split : Fin 3 → Fin 3 → Tree3 → Tree3 → Tree3

def upd3 (v : Int × Int × Int) : Fin 3 → Fin 3 → Int × Int × Int
  | 0, 1 => (v.1 + v.2.1, 2 * v.2.1, 2 * v.2.2)
  | 0, 2 => (v.1 + v.2.2, 2 * v.2.1, 2 * v.2.2)
  | 1, 0 => (2 * v.1, v.2.1 + v.1, 2 * v.2.2)
  | 1, 2 => (2 * v.1, v.2.1 + v.2.2, 2 * v.2.2)
  | 2, 0 => (2 * v.1, 2 * v.2.1, v.2.2 + v.1)
  | 2, 1 => (2 * v.1, 2 * v.2.1, v.2.2 + v.2.1)
  | _, _ => v

def checkTree3 (vx vy vz : Int × Int × Int) (M : Int) (h : H3) : Tree3 → Bool
  | .leaf => nnD3 (evalHD3 vx vy vz M h)
  | .split i j l r => i != j &&
    checkTree3 (upd3 vx i j) (upd3 vy i j) (upd3 vz i j) (2 * M) h l &&
    checkTree3 (upd3 vx j i) (upd3 vy j i) (upd3 vz j i) (2 * M) h r

def wAt (w0 w1 w2 : ℝ) : Fin 3 → ℝ | 0 => w0 | 1 => w1 | 2 => w2
def wSub (w0 w1 w2 : ℝ) (i j : Fin 3) (k : Fin 3) : ℝ :=
  if k = i then 2 * wAt w0 w1 w2 i
  else if k = j then wAt w0 w1 w2 j - wAt w0 w1 w2 i
  else wAt w0 w1 w2 k

theorem add_cancel_mid (p q r s : ℝ) : p + q + (r - q) + s = p + r + s := by
  rw [sub_eq_add_neg, add_assoc p q, add_comm r (-q), ← add_assoc q (-q), add_neg_cancel,
    zero_add, add_assoc]

theorem sum_sub_add (a b c : ℝ) : a + a + (b - a) + c = a + b + c := by
  rw [sub_eq_add_neg, add_assoc a a, add_comm b (-a), ← add_assoc a (-a), add_neg_cancel,
    zero_add]

theorem upd3_dot_base (a b c w0 w1 w2 : ℝ) :
    (a + b) * (2 * w0) + (2 * b) * (w1 - w0) + (2 * c) * w2 =
      2 * (a * w0 + b * w1 + c * w2) := by
  have h1 : (a + b) * (2 * w0) = 2 * (a * w0) + 2 * (b * w0) := by
    rw [add_mul, mul_left_comm a 2 w0, mul_left_comm b 2 w0]
  have h2 : (2 * b) * (w1 - w0) = 2 * (b * w1) - 2 * (b * w0) := by
    rw [mul_sub, mul_assoc 2 b w1, mul_assoc 2 b w0]
  rw [h1, h2, add_cancel_mid, mul_assoc 2 c w2, ← mul_add, ← mul_add]

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => exact Or.inl (Fin.ext rfl)
  | 1 => exact Or.inr (Or.inl (Fin.ext rfl))
  | 2 => exact Or.inr (Or.inr (Fin.ext rfl))
  | _ + 3 => exact absurd hk (by omega)

theorem upd3_prop (vx vy vz : Int × Int × Int) (M : Int) (i j : Fin 3) (hij : i ≠ j)
    (w0 w1 w2 x y z : ℝ) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w0 + w1 + w2 = 1)
    (hle : wAt w0 w1 w2 i ≤ wAt w0 w1 w2 j)
    (hx : (M : ℝ) * x = (vx.1 : ℝ) * w0 + (vx.2.1 : ℝ) * w1 + (vx.2.2 : ℝ) * w2)
    (hy : (M : ℝ) * y = (vy.1 : ℝ) * w0 + (vy.2.1 : ℝ) * w1 + (vy.2.2 : ℝ) * w2)
    (hz : (M : ℝ) * z = (vz.1 : ℝ) * w0 + (vz.2.1 : ℝ) * w1 + (vz.2.2 : ℝ) * w2) :
    let u0 := wSub w0 w1 w2 i j 0
    let u1 := wSub w0 w1 w2 i j 1
    let u2 := wSub w0 w1 w2 i j 2
    0 ≤ u0 ∧ 0 ≤ u1 ∧ 0 ≤ u2 ∧ u0 + u1 + u2 = 1 ∧
    ((2 * M : Int) : ℝ) * x =
      ((upd3 vx i j).1 : ℝ) * u0 + ((upd3 vx i j).2.1 : ℝ) * u1 + ((upd3 vx i j).2.2 : ℝ) * u2 ∧
    ((2 * M : Int) : ℝ) * y =
      ((upd3 vy i j).1 : ℝ) * u0 + ((upd3 vy i j).2.1 : ℝ) * u1 + ((upd3 vy i j).2.2 : ℝ) * u2 ∧
    ((2 * M : Int) : ℝ) * z =
      ((upd3 vz i j).1 : ℝ) * u0 + ((upd3 vz i j).2.1 : ℝ) * u1 + ((upd3 vz i j).2.2 : ℝ) * u2 := by
  have hd : ∀ v : Int × Int × Int, ∀ r : ℝ,
      (M : ℝ) * r = (v.1 : ℝ) * w0 + (v.2.1 : ℝ) * w1 + (v.2.2 : ℝ) * w2 →
      ((2 * M : Int) : ℝ) * r =
        ((upd3 v i j).1 : ℝ) * wSub w0 w1 w2 i j 0 +
        ((upd3 v i j).2.1 : ℝ) * wSub w0 w1 w2 i j 1 +
        ((upd3 v i j).2.2 : ℝ) * wSub w0 w1 w2 i j 2 := by
    intro v r hr
    rw [Int.cast_mul, Int.cast_ofNat, mul_assoc, hr]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd rfl hij
    · simp only
        [upd3, wSub, wAt, Fin.reduceEq, ↓reduceIte, Int.cast_add, Int.cast_mul,
         Int.cast_ofNat]
      exact (upd3_dot_base _ _ _ w0 w1 w2).symm
    · simp only
        [upd3, wSub, wAt, Fin.reduceEq, ↓reduceIte, Int.cast_add, Int.cast_mul,
         Int.cast_ofNat]
      have h0 : 2 * ((v.1 : ℝ) * w0 + v.2.1 * w1 + v.2.2 * w2) =
          2 * (v.1 * w0 + v.2.2 * w2 + v.2.1 * w1) := by ac_rfl
      rw [h0, (upd3_dot_base (v.1 : ℝ) v.2.2 v.2.1 w0 w2 w1).symm,
        mul_comm (2 : ℝ) (v.2.2 : ℝ)]; ac_rfl
    · simp only
        [upd3, wSub, wAt, Fin.reduceEq, ↓reduceIte, Int.cast_add, Int.cast_mul,
         Int.cast_ofNat]
      have h0 : 2 * ((v.1 : ℝ) * w0 + v.2.1 * w1 + v.2.2 * w2) =
          2 * (v.2.1 * w1 + v.1 * w0 + v.2.2 * w2) := by ac_rfl
      rw [h0, (upd3_dot_base (v.2.1 : ℝ) v.1 v.2.2 w1 w0 w2).symm,
        mul_comm (2 : ℝ) (v.1 : ℝ)]; ac_rfl
    · exact absurd rfl hij
    · simp only
        [upd3, wSub, wAt, Fin.reduceEq, ↓reduceIte, Int.cast_add, Int.cast_mul,
         Int.cast_ofNat]
      have h0 : 2 * ((v.1 : ℝ) * w0 + v.2.1 * w1 + v.2.2 * w2) =
          2 * (v.2.1 * w1 + v.2.2 * w2 + v.1 * w0) := by ac_rfl
      rw [h0, (upd3_dot_base (v.2.1 : ℝ) v.2.2 v.1 w1 w2 w0).symm,
        mul_comm (2 : ℝ) (v.2.2 : ℝ)]; ac_rfl
    · simp only
        [upd3, wSub, wAt, Fin.reduceEq, ↓reduceIte, Int.cast_add, Int.cast_mul,
         Int.cast_ofNat]
      have h0 : 2 * ((v.1 : ℝ) * w0 + v.2.1 * w1 + v.2.2 * w2) =
          2 * (v.2.2 * w2 + v.1 * w0 + v.2.1 * w1) := by ac_rfl
      rw [h0, (upd3_dot_base (v.2.2 : ℝ) v.1 v.2.1 w2 w0 w1).symm,
        mul_comm (2 : ℝ) (v.1 : ℝ)]; ac_rfl
    · simp only
        [upd3, wSub, wAt, Fin.reduceEq, ↓reduceIte, Int.cast_add, Int.cast_mul,
         Int.cast_ofNat]
      have h0 : 2 * ((v.1 : ℝ) * w0 + v.2.1 * w1 + v.2.2 * w2) =
          2 * (v.2.2 * w2 + v.2.1 * w1 + v.1 * w0) := by ac_rfl
      rw [h0, (upd3_dot_base (v.2.2 : ℝ) v.2.1 v.1 w2 w1 w0).symm,
        mul_comm (2 : ℝ) (v.2.1 : ℝ)]; ac_rfl
    · exact absurd rfl hij
  have hn : 0 ≤ wSub w0 w1 w2 i j 0 ∧ 0 ≤ wSub w0 w1 w2 i j 1 ∧
      0 ≤ wSub w0 w1 w2 i j 2 ∧
      wSub w0 w1 w2 i j 0 + wSub w0 w1 w2 i j 1 + wSub w0 w1 w2 i j 2 = 1 := by
    have hsub : ∀ p q r : ℝ, p + q + r = 1 → p + p + (q - p) + r = 1 := fun p q r h => by
      rw [sum_sub_add, h]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd rfl hij
    · simp only [wSub, wAt, Fin.reduceEq, ↓reduceIte] at hle ⊢
      refine ⟨mul_nonneg zero_le_two hw0, sub_nonneg.mpr hle, hw2, ?_⟩
      rw [two_mul]; exact hsub w0 w1 w2 hsum
    · simp only [wSub, wAt, Fin.reduceEq, ↓reduceIte] at hle ⊢
      refine ⟨mul_nonneg zero_le_two hw0, hw1, sub_nonneg.mpr hle, ?_⟩
      rw [two_mul, show w0 + w0 + w1 + (w2 - w0) = w0 + w0 + (w2 - w0) + w1 by
        simp only [sub_eq_add_neg]; ac_rfl]
      exact hsub w0 w2 w1 (by rw [← hsum]; ac_rfl)
    · simp only [wSub, wAt, Fin.reduceEq, ↓reduceIte] at hle ⊢
      refine ⟨sub_nonneg.mpr hle, mul_nonneg zero_le_two hw1, hw2, ?_⟩
      rw [two_mul, show w0 - w1 + (w1 + w1) + w2 = w1 + w1 + (w0 - w1) + w2 by
        simp only [sub_eq_add_neg]; ac_rfl]
      exact hsub w1 w0 w2 (by rw [← hsum]; ac_rfl)
    · exact absurd rfl hij
    · simp only [wSub, wAt, Fin.reduceEq, ↓reduceIte] at hle ⊢
      refine ⟨hw0, mul_nonneg zero_le_two hw1, sub_nonneg.mpr hle, ?_⟩
      rw [two_mul, show w0 + (w1 + w1) + (w2 - w1) = w1 + w1 + (w2 - w1) + w0 by
        simp only [sub_eq_add_neg]; ac_rfl]
      exact hsub w1 w2 w0 (by rw [← hsum]; ac_rfl)
    · simp only [wSub, wAt, Fin.reduceEq, ↓reduceIte] at hle ⊢
      refine ⟨sub_nonneg.mpr hle, hw1, mul_nonneg zero_le_two hw2, ?_⟩
      rw [two_mul, show w0 - w2 + w1 + (w2 + w2) = w2 + w2 + (w0 - w2) + w1 by
        simp only [sub_eq_add_neg]; ac_rfl]
      exact hsub w2 w0 w1 (by rw [← hsum]; ac_rfl)
    · simp only [wSub, wAt, Fin.reduceEq, ↓reduceIte] at hle ⊢
      refine ⟨hw0, sub_nonneg.mpr hle, mul_nonneg zero_le_two hw2, ?_⟩
      rw [two_mul, show w0 + (w1 - w2) + (w2 + w2) = w2 + w2 + (w1 - w2) + w0 by
        simp only [sub_eq_add_neg]; ac_rfl]
      exact hsub w2 w1 w0 (by rw [← hsum]; ac_rfl)
    · exact absurd rfl hij
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hd vx x hx, hd vy y hy, hd vz z hz⟩

theorem checkTree3_sound (d : Nat) (h : H3) (hok : okH d h = true) :
    ∀ (t : Tree3) (vx vy vz : Int × Int × Int) (M : Int), 0 < (M : ℝ) →
      ∀ (w0 w1 w2 x y z : ℝ), 0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → w0 + w1 + w2 = 1 →
      (M : ℝ) * x = (vx.1 : ℝ) * w0 + (vx.2.1 : ℝ) * w1 + (vx.2.2 : ℝ) * w2 →
      (M : ℝ) * y = (vy.1 : ℝ) * w0 + (vy.2.1 : ℝ) * w1 + (vy.2.2 : ℝ) * w2 →
      (M : ℝ) * z = (vz.1 : ℝ) * w0 + (vz.2.1 : ℝ) * w1 + (vz.2.2 : ℝ) * w2 →
      checkTree3 vx vy vz M h t = true → 0 ≤ evalRealH3 x y z h
  | .leaf, vx, vy, vz, M, hM, w0, w1, w2, x, y, z, hw0, hw1, hw2, hsum, hx, hy, hz, hchk => by
    have hnn : 0 ≤ evalD3 w0 w1 w2 (evalHD3 vx vy vz M h) := nnD3_nonneg w0 w1 w2 hw0 hw1 hw2 _ hchk
    rw [evalHD3_sound vx vy vz M w0 w1 w2 x y z hsum hx hy hz d h hok] at hnn
    exact nonneg_of_mul_nonneg_right hnn (pow_pos hM d)
  | .split i j l r, vx, vy, vz, M, hM, w0, w1, w2, x, y, z, hw0, hw1, hw2,
      hsum, hx, hy, hz, hchk => by
    simp only [checkTree3, Bool.and_eq_true] at hchk
    have hij : i ≠ j := by intro he; simp [he] at hchk
    have hM2 : (0 : ℝ) < ((2 * M : Int) : ℝ) := by
      rw [Int.cast_mul, Int.cast_ofNat]; exact mul_pos zero_lt_two hM
    rcases le_total (wAt w0 w1 w2 i) (wAt w0 w1 w2 j) with hle | hge
    · obtain ⟨u0, u1, u2, usum, ux, uy, uz⟩ :=
        upd3_prop vx vy vz M i j hij w0 w1 w2 x y z hw0 hw1 hw2 hsum hle hx hy hz
      exact checkTree3_sound d h hok l _ _ _ (2 * M) hM2 _ _ _ x y z u0 u1 u2 usum ux uy uz hchk.1.2
    · obtain ⟨u0, u1, u2, usum, ux, uy, uz⟩ :=
        upd3_prop vx vy vz M j i hij.symm w0 w1 w2 x y z hw0 hw1 hw2 hsum hge hx hy hz
      exact checkTree3_sound d h hok r _ _ _ (2 * M) hM2 _ _ _ x y z u0 u1 u2 usum ux uy uz hchk.2

theorem powerset_prod_sum {α : Type*} [DecidableEq α] (U : Finset α) (f g : α → ℝ) :
    ∑ A ∈ U.powerset, (∏ v ∈ A, f v) * (∏ v ∈ U \ A, g v) = ∏ v ∈ U, (f v + g v) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have h1 : ∑ x ∈ s.powerset, (∏ v ∈ x, f v) * (∏ v ∈ insert a s \ x, g v) =
          g a * ∑ x ∈ s.powerset, (∏ v ∈ x, f v) * (∏ v ∈ s \ x, g v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have has : a ∉ s \ x := fun h => ha (Finset.mem_sdiff.mp h).1
        rw [Finset.insert_sdiff_of_notMem _ hax, Finset.prod_insert has, mul_left_comm]
      have h2 : ∑ x ∈ s.powerset, (∏ v ∈ insert a x, f v) * (∏ v ∈ insert a s \ insert a x, g v) =
          f a * ∑ x ∈ s.powerset, (∏ v ∈ x, f v) * (∏ v ∈ s \ x, g v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hs : s \ insert a x = s \ x := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun h => ⟨h.1, fun hzx => h.2 (Or.inr hzx)⟩,
            fun h => ⟨h.1, fun hzx => hzx.elim (fun hza => ha (hza ▸ h.1)) h.2⟩⟩
        rw [Finset.prod_insert hax, Finset.insert_sdiff_insert, hs, mul_assoc]
      rw [h1, h2, ih, Finset.prod_insert ha, add_mul, add_comm (f a * _)]
    · intro x hx y hy hxy
      have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
      have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
      exact Finset.ext fun z => by
        by_cases hza : z = a
        · subst hza; exact iff_of_false hax hay
        · have := congrArg (z ∈ ·) hxy; simpa [hza] using this
    · rw [Finset.disjoint_left]
      intro x hx himg
      rcases Finset.mem_image.mp himg with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx (Finset.mem_insert_self a y))

def substZ (k : Int) : Expr3 → Expr3
  | .var 2 => .c k
  | .c c => .c c
  | .var v => .var v
  | .add a b => .add (substZ k a) (substZ k b)
  | .sub a b => .sub (substZ k a) (substZ k b)
  | .mul a b => .mul (substZ k a) (substZ k b)

theorem evalExpr3_substZ (x y z : ℝ) (k : Int) :
    ∀ e : Expr3, evalExpr3 x y z (substZ k e) = evalExpr3 x y (k : ℝ) e
  | .c _ => rfl
  | .var 0 => rfl | .var 1 => rfl | .var 2 => rfl
  | .add a b => by
    simp [substZ, evalExpr3, evalExpr3_substZ x y z k a, evalExpr3_substZ x y z k b]
  | .sub a b => by
    simp [substZ, evalExpr3, evalExpr3_substZ x y z k a, evalExpr3_substZ x y z k b]
  | .mul a b => by
    simp [substZ, evalExpr3, evalExpr3_substZ x y z k a, evalExpr3_substZ x y z k b]

def qScale (s : Bool) (seg : Fin 3) : Int := if s && seg == 1 then 408321 else 1

def qExpr (s : Bool) (seg : Fin 3) (v : Fin 3) : Expr3 :=
  if s then
    match seg with
    | 0 => .c 0
    | 1 => sqE (.sub (.mul (.c 2000) (.var v)) (.c 380))
    | 2 => .c 1
  else .var v

def lExpr (s : Bool) (v : Fin 3) : Expr3 :=
  if s then .var v else .sub (.c 1) (.var v)

def edgeGapExpr (s0 s1 s2 : Bool) (seg0 seg1 seg2 : Fin 3) (e e1 e2 : Fin 3) : Expr3 :=
  let se := match e with | 0 => s0 | 1 => s1 | 2 => s2
  let sA := match e1 with | 0 => s0 | 1 => s1 | 2 => s2
  let sB := match e2 with | 0 => s0 | 1 => s1 | 2 => s2
  let gE := match e with | 0 => seg0 | 1 => seg1 | 2 => seg2
  let gA := match e1 with | 0 => seg0 | 1 => seg1 | 2 => seg2
  let gB := match e2 with | 0 => seg0 | 1 => seg1 | 2 => seg2
  let Q1 := qScale sA gA
  let Q2 := qScale sB gB
  let Qe := qScale se gE
  let q1 := qExpr sA gA e1
  let q2 := qExpr sB gB e2
  let o1 := .sub (.c Q1) q1
  let o2 := .sub (.c Q2) q2
  let tl := .mul (.c (103 * Qe)) (.mul (.sub (.c (Q1 * Q2)) (.mul q1 q2)) (lExpr se e))
  let tc := .mul (.c (50 * Qe))
    (if se then .add (.mul q1 o2) (.mul o1 q2) else .mul o1 o2)
  .sub tl tc

def triGapExpr (s0 s1 s2 : Bool) (seg0 seg1 seg2 : Fin 3) : Expr3 :=
  .add (edgeGapExpr s0 s1 s2 seg0 seg1 seg2 0 1 2)
    (.add (edgeGapExpr s0 s1 s2 seg0 seg1 seg2 1 0 2)
      (edgeGapExpr s0 s1 s2 seg0 seg1 seg2 2 0 1))

abbrev LinForm := Int × Int × Int × Int

def evalLF (x y z : ℝ) (f : LinForm) : ℝ :=
  (f.1 : ℝ) * x + (f.2.1 : ℝ) * y + (f.2.2.1 : ℝ) * z + (f.2.2.2 : ℝ)

def dotLF4 (v : Int × Int × Int × Int) (f0 f1 f2 f3 : LinForm) : LinForm :=
  (v.1 * f0.1 + v.2.1 * f1.1 + v.2.2.1 * f2.1 + v.2.2.2 * f3.1,
   v.1 * f0.2.1 + v.2.1 * f1.2.1 + v.2.2.1 * f2.2.1 + v.2.2.2 * f3.2.1,
   v.1 * f0.2.2.1 + v.2.1 * f1.2.2.1 + v.2.2.1 * f2.2.2.1 + v.2.2.2 * f3.2.2.1,
   v.1 * f0.2.2.2 + v.2.1 * f1.2.2.2 + v.2.2.1 * f2.2.2.2 + v.2.2.2 * f3.2.2.2)

def addLF4 (f0 f1 f2 f3 : LinForm) : LinForm :=
  (f0.1 + f1.1 + f2.1 + f3.1, f0.2.1 + f1.2.1 + f2.2.1 + f3.2.1,
   f0.2.2.1 + f1.2.2.1 + f2.2.2.1 + f3.2.2.1, f0.2.2.2 + f1.2.2.2 + f2.2.2.2 + f3.2.2.2)

def checkInv4 (Q M : Int) (vx vy vz : Int × Int × Int × Int)
    (f0 f1 f2 f3 : LinForm) : Bool :=
  (addLF4 f0 f1 f2 f3 == (0, 0, 0, Q)) &&
  (dotLF4 vx f0 f1 f2 f3 == (Q * M, 0, 0, 0)) &&
  (dotLF4 vy f0 f1 f2 f3 == (0, Q * M, 0, 0)) &&
  (dotLF4 vz f0 f1 f2 f3 == (0, 0, Q * M, 0))

theorem sum4x4 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : ℝ) :
    (a0 + b0 + c0 + d0) + (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) + (a3 + b3 + c3 + d3) =
      (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) + (c0 + c1 + c2 + c3) + (d0 + d1 + d2 + d3) := by
  ac_rfl

theorem sum3x4 (a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : ℝ) :
    (a0 + b0 + c0 + d0) + (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) =
      (a0 + a1 + a2) + (b0 + b1 + b2) + (c0 + c1 + c2) + (d0 + d1 + d2) := by
  ac_rfl

theorem dotLF4_eq (x y z : ℝ) (v : Int × Int × Int × Int) (f0 f1 f2 f3 : LinForm) :
    (v.1 : ℝ) * evalLF x y z f0 + (v.2.1 : ℝ) * evalLF x y z f1 +
      (v.2.2.1 : ℝ) * evalLF x y z f2 + (v.2.2.2 : ℝ) * evalLF x y z f3 =
      evalLF x y z (dotLF4 v f0 f1 f2 f3) := by
  simp only [evalLF, dotLF4, Int.cast_add, Int.cast_mul, mul_add, add_mul]
  simp only [← mul_assoc, mul_right_comm _ _ x, mul_right_comm _ _ y, mul_right_comm _ _ z]
  exact sum4x4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem addLF4_eq (x y z : ℝ) (f0 f1 f2 f3 : LinForm) :
    evalLF x y z f0 + evalLF x y z f1 + evalLF x y z f2 + evalLF x y z f3 =
      evalLF x y z (addLF4 f0 f1 f2 f3) := by
  simp only [evalLF, addLF4, Int.cast_add, add_mul]
  exact sum4x4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem evalHD4_linForm (d : Nat) (h : H3) (hok : okH d h = true)
    (Q M : Int) (hQ : 0 < (Q : ℝ)) (hM : 0 < (M : ℝ))
    (vx vy vz : Int × Int × Int × Int) (f0 f1 f2 f3 : LinForm)
    (hinv : checkInv4 Q M vx vy vz f0 f1 f2 f3 = true)
    (hnn : nnD4 (evalHD4 vx vy vz M h) = true) (x y z : ℝ)
    (hf0 : 0 ≤ evalLF x y z f0) (hf1 : 0 ≤ evalLF x y z f1)
    (hf2 : 0 ≤ evalLF x y z f2) (hf3 : 0 ≤ evalLF x y z f3) :
    0 ≤ evalRealH3 x y z h := by
  simp only [checkInv4, Bool.and_eq_true] at hinv
  have hs := beq_iff_eq.mp hinv.1.1.1
  have hx := beq_iff_eq.mp hinv.1.1.2
  have hy := beq_iff_eq.mp hinv.1.2
  have hz := beq_iff_eq.mp hinv.2
  let w0 := evalLF x y z f0 / Q
  let w1 := evalLF x y z f1 / Q
  let w2 := evalLF x y z f2 / Q
  let w3 := evalLF x y z f3 / Q
  have hQ0 : (Q : ℝ) ≠ 0 := ne_of_gt hQ
  have hw0 : 0 ≤ w0 := div_nonneg hf0 (le_of_lt hQ)
  have hw1 : 0 ≤ w1 := div_nonneg hf1 (le_of_lt hQ)
  have hw2 : 0 ≤ w2 := div_nonneg hf2 (le_of_lt hQ)
  have hw3 : 0 ≤ w3 := div_nonneg hf3 (le_of_lt hQ)
  have hsum : w0 + w1 + w2 + w3 = 1 := by
    have ha := addLF4_eq x y z f0 f1 f2 f3
    conv at ha => rhs; rw [hs]; simp [evalLF]
    calc w0 + w1 + w2 + w3
        = (evalLF x y z f0 + evalLF x y z f1 + evalLF x y z f2 + evalLF x y z f3) / Q := by
          simp only [w0, w1, w2, w3, add_div]
      _ = (Q : ℝ) / Q := by rw [ha]
      _ = 1 := div_self hQ0
  have hlin : ∀ v : Int × Int × Int × Int, ∀ r : ℝ, ∀ k0 k1 k2 : Int,
      dotLF4 v f0 f1 f2 f3 = (k0, k1, k2, 0) →
      (k0 : ℝ) * x + (k1 : ℝ) * y + (k2 : ℝ) * z = (Q : ℝ) * ((M : ℝ) * r) →
      (M : ℝ) * r = (v.1 : ℝ) * w0 + (v.2.1 : ℝ) * w1 +
        (v.2.2.1 : ℝ) * w2 + (v.2.2.2 : ℝ) * w3 := by
    intro v r k0 k1 k2 hdot heq
    have hd := dotLF4_eq x y z v f0 f1 f2 f3
    conv at hd => rhs; rw [hdot]; simp only [evalLF, Int.cast_zero, add_zero]
    have hmul : (Q : ℝ) * ((M : ℝ) * r) =
        (Q : ℝ) * ((v.1 : ℝ) * w0 + (v.2.1 : ℝ) * w1 +
          (v.2.2.1 : ℝ) * w2 + (v.2.2.2 : ℝ) * w3) := by
      rw [← heq, ← hd]
      simp only [w0, w1, w2, w3, mul_add, mul_left_comm (Q : ℝ)]
      rw [mul_div_cancel₀ _ hQ0, mul_div_cancel₀ _ hQ0, mul_div_cancel₀ _ hQ0,
        mul_div_cancel₀ _ hQ0]
    exact mul_left_cancel₀ hQ0 hmul
  have hx' : (M : ℝ) * x = (vx.1:ℝ)*w0 + (vx.2.1:ℝ)*w1 + (vx.2.2.1:ℝ)*w2 + (vx.2.2.2:ℝ)*w3 :=
    hlin vx x (Q * M) 0 0 hx
      (by simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_mul]; ac_rfl)
  have hy' : (M : ℝ) * y = (vy.1:ℝ)*w0 + (vy.2.1:ℝ)*w1 + (vy.2.2.1:ℝ)*w2 + (vy.2.2.2:ℝ)*w3 :=
    hlin vy y 0 (Q * M) 0 hy
      (by simp only [Int.cast_zero, zero_mul, zero_add, add_zero, Int.cast_mul]; ac_rfl)
  have hz' : (M : ℝ) * z = (vz.1:ℝ)*w0 + (vz.2.1:ℝ)*w1 + (vz.2.2.1:ℝ)*w2 + (vz.2.2.2:ℝ)*w3 :=
    hlin vz z 0 0 (Q * M) hz
      (by simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_mul]; ac_rfl)
  have hpos := nnD4_nonneg w0 w1 w2 w3 hw0 hw1 hw2 hw3 _ hnn
  rw [evalHD4_sound vx vy vz M w0 w1 w2 w3 x y z hsum hx' hy' hz' d h hok] at hpos
  exact nonneg_of_mul_nonneg_right hpos (pow_pos hM d)

def dotLF3 (v : Int × Int × Int) (f0 f1 f2 : LinForm) : LinForm :=
  (v.1 * f0.1 + v.2.1 * f1.1 + v.2.2 * f2.1,
   v.1 * f0.2.1 + v.2.1 * f1.2.1 + v.2.2 * f2.2.1,
   v.1 * f0.2.2.1 + v.2.1 * f1.2.2.1 + v.2.2 * f2.2.2.1,
   v.1 * f0.2.2.2 + v.2.1 * f1.2.2.2 + v.2.2 * f2.2.2.2)

def addLF3 (f0 f1 f2 : LinForm) : LinForm :=
  (f0.1 + f1.1 + f2.1, f0.2.1 + f1.2.1 + f2.2.1,
   f0.2.2.1 + f1.2.2.1 + f2.2.2.1, f0.2.2.2 + f1.2.2.2 + f2.2.2.2)

def checkInv3 (Q : Int) (vx vy vz : Int × Int × Int)
    (tx ty tz f0 f1 f2 : LinForm) : Bool :=
  (addLF3 f0 f1 f2 == (0, 0, 0, Q)) &&
  (dotLF3 vx f0 f1 f2 == tx) &&
  (dotLF3 vy f0 f1 f2 == ty) &&
  (dotLF3 vz f0 f1 f2 == tz)

theorem dotLF3_eq (x y z : ℝ) (v : Int × Int × Int) (f0 f1 f2 : LinForm) :
    (v.1 : ℝ) * evalLF x y z f0 + (v.2.1 : ℝ) * evalLF x y z f1 +
      (v.2.2 : ℝ) * evalLF x y z f2 = evalLF x y z (dotLF3 v f0 f1 f2) := by
  simp only [evalLF, dotLF3, Int.cast_add, Int.cast_mul, mul_add, add_mul]
  simp only [← mul_assoc, mul_right_comm _ _ x, mul_right_comm _ _ y, mul_right_comm _ _ z]
  exact sum3x4 _ _ _ _ _ _ _ _ _ _ _ _

theorem addLF3_eq (x y z : ℝ) (f0 f1 f2 : LinForm) :
    evalLF x y z f0 + evalLF x y z f1 + evalLF x y z f2 =
      evalLF x y z (addLF3 f0 f1 f2) := by
  simp only [evalLF, addLF3, Int.cast_add, add_mul]
  exact sum3x4 _ _ _ _ _ _ _ _ _ _ _ _

theorem checkTree3_linForm (d : Nat) (h : H3) (hok : okH d h = true)
    (Q M : Int) (hQ : 0 < (Q : ℝ)) (hM : 0 < (M : ℝ))
    (vx vy vz : Int × Int × Int) (tx ty tz f0 f1 f2 : LinForm) (t : Tree3)
    (hinv : checkInv3 Q vx vy vz tx ty tz f0 f1 f2 = true)
    (hchk : checkTree3 vx vy vz M h t = true) (x y z : ℝ)
    (htx : evalLF x y z tx = (Q : ℝ) * ((M : ℝ) * x))
    (hty : evalLF x y z ty = (Q : ℝ) * ((M : ℝ) * y))
    (htz : evalLF x y z tz = (Q : ℝ) * ((M : ℝ) * z))
    (hf0 : 0 ≤ evalLF x y z f0) (hf1 : 0 ≤ evalLF x y z f1) (hf2 : 0 ≤ evalLF x y z f2) :
    0 ≤ evalRealH3 x y z h := by
  simp only [checkInv3, Bool.and_eq_true] at hinv
  have hs := beq_iff_eq.mp hinv.1.1.1
  have hx := beq_iff_eq.mp hinv.1.1.2
  have hy := beq_iff_eq.mp hinv.1.2
  have hz := beq_iff_eq.mp hinv.2
  let w0 := evalLF x y z f0 / Q
  let w1 := evalLF x y z f1 / Q
  let w2 := evalLF x y z f2 / Q
  have hQ0 : (Q : ℝ) ≠ 0 := ne_of_gt hQ
  have hw0 : 0 ≤ w0 := div_nonneg hf0 (le_of_lt hQ)
  have hw1 : 0 ≤ w1 := div_nonneg hf1 (le_of_lt hQ)
  have hw2 : 0 ≤ w2 := div_nonneg hf2 (le_of_lt hQ)
  have hsum : w0 + w1 + w2 = 1 := by
    have ha := addLF3_eq x y z f0 f1 f2
    conv at ha => rhs; rw [hs]; simp [evalLF]
    calc w0 + w1 + w2 = (evalLF x y z f0 + evalLF x y z f1 + evalLF x y z f2) / Q := by
          simp only [w0, w1, w2, add_div]
      _ = (Q : ℝ) / Q := by rw [ha]
      _ = 1 := div_self hQ0
  have hlin : ∀ v : Int × Int × Int, ∀ tf : LinForm, ∀ r : ℝ,
      dotLF3 v f0 f1 f2 = tf → evalLF x y z tf = (Q : ℝ) * ((M : ℝ) * r) →
      (M : ℝ) * r = (v.1 : ℝ) * w0 + (v.2.1 : ℝ) * w1 + (v.2.2 : ℝ) * w2 := by
    intro v tf r hdot heq
    have hd := dotLF3_eq x y z v f0 f1 f2
    conv at hd => rhs; rw [hdot, heq]
    have hmul : (Q : ℝ) * ((M : ℝ) * r) =
        (Q : ℝ) * ((v.1 : ℝ) * w0 + (v.2.1 : ℝ) * w1 + (v.2.2 : ℝ) * w2) := by
      rw [← hd]
      simp only [w0, w1, w2, mul_add, mul_left_comm (Q : ℝ)]
      rw [mul_div_cancel₀ _ hQ0, mul_div_cancel₀ _ hQ0, mul_div_cancel₀ _ hQ0]
    exact mul_left_cancel₀ hQ0 hmul
  exact checkTree3_sound d h hok t vx vy vz M hM w0 w1 w2 x y z hw0 hw1 hw2 hsum
    (hlin vx tx x hx htx) (hlin vy ty y hy hty) (hlin vz tz z hz htz) hchk

def e_pair : Expr3 := (.sub (.mul (.c (103 * 408321)) (.var 0)) (.mul (.c 50) (sqE (.sub
    (.mul (.c 2000) (.var 0)) (.c 380)))))
def h_pair : H3 := (.add (.mulv 0 (.add (.mulv 0 (.cs 0 (-200000000))) (.cs 1 (118057063))))
    (.cs 2 (-7220000)))
theorem ok_pair : okH 2 h_pair = true := by decide
theorem eq_pair : (trimD3 (exprToD3 e_pair) ==
    trimD3 (exprToD3 (hToExpr3 h_pair))) = true := by decide
theorem nn_pair : checkTree3 (380, 1019, 380) (0, 0, 0) (0, 0, 0) 2000 h_pair .leaf =
    true := by decide
def h_mmm : H3 := (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 2 (.cs 0 (309))) (.cs 1
    (-153)))) (.muls 1 (.add (.mulv 2 (.cs 0 (-153))) (.cs 1 (-3)))))) (.muls 1 (.add (.mulv
    1 (.add (.mulv 2 (.cs 0 (-153))) (.cs 1 (-3)))) (.muls 1 (.add (.mulv 2 (.cs 0 (-3)))
    (.cs 1 (159)))))))
theorem ok_mmm : okH 3 h_mmm = true := by decide
theorem eq_mmm : (trimD3 (exprToD3 (triGapExpr false false false 0 0 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_mmm))) = true := by decide
theorem nn_mmm : nnD4 (evalHD4 (0, 0, 0, 1) (0, 0, 1, 1) (0, 1, 1, 1) 1 h_mmm) =
    true := by decide
theorem inv_mmm : checkInv4 1 1 (0, 0, 0, 1) (0, 0, 1, 1) (0, 1, 1, 1)
    (0, 0, -1, 1) (0, -1, 1, 0) (-1, 1, 0, 0) (1, 0, 0, 0) = true := by decide
def h_pmm_0 : H3 := (.add (.mulv 0 (.add (.mulv 1 (.mulv 2 (.cs 0 (-103)))) (.cs 2 (103))))
    (.muls 1 (.add (.mulv 1 (.add (.mulv 2 (.cs 0 (100))) (.cs 1 (-103)))) (.muls 1 (.add
    (.mulv 2 (.cs 0 (-103))) (.cs 1 (106)))))))
theorem ok_pmm_0 : okH 3 h_pmm_0 = true := by decide
theorem eq_pmm_0 : (trimD3 (exprToD3 (triGapExpr true false false 0 0 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_pmm_0))) = true := by decide
theorem nn_pmm_0_0 : nnD4 (evalHD4 (0, 0, 0, 19) (0, 0, 100, 100) (0, 100, 100, 100) 100
    h_pmm_0) = true := by decide
theorem inv_pmm_0_0 : checkInv4 19 100 (0, 0, 0, 19) (0, 0, 100, 100) (0, 100, 100, 100) (0,
    0, -19, 19) (0, -19, 19, 0) (-100, 19, 0, 0) (100, 0, 0, 0) = true := by decide
theorem nn_pmm_0_1 : nnD4 (evalHD4 (0, 0, 19, 19) (0, 0, 0, 100) (0, 100, 100, 100) 100
    h_pmm_0) = true := by decide
theorem inv_pmm_0_1 : checkInv4 19 100 (0, 0, 19, 19) (0, 0, 0, 100) (0, 100, 100, 100) (0,
    0, -19, 19) (-100, 0, 19, 0) (100, -19, 0, 0) (0, 19, 0, 0) = true := by decide
theorem nn_pmm_0_2 : nnD4 (evalHD4 (0, 19, 19, 19) (0, 0, 0, 100) (0, 0, 100, 100) 100
    h_pmm_0) = true := by decide
theorem inv_pmm_0_2 : checkInv4 19 100 (0, 19, 19, 19) (0, 0, 0, 100) (0, 0, 100, 100)
    (-100, 0, 0, 19) (100, 0, -19, 0) (0, -19, 19, 0) (0, 19, 0, 0) = true := by decide
def h_pmm_1 : H3 := (.add (.mulv 0 (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 2 (.cs 0
    (824000000))) (.cs 1 (-612000000)))) (.muls 1 (.add (.mulv 2 (.cs 0 (-612000000))) (.cs
    1 (400000000)))))) (.muls 1 (.add (.mulv 1 (.add (.mulv 2 (.cs 0 (-355177063))) (.cs 1
    (232560000)))) (.muls 1 (.add (.mulv 2 (.cs 0 (232560000))) (.cs 1 (-109942937))))))))
    (.muls 2 (.add (.mulv 1 (.add (.mulv 2 (.cs 0 (70578500))) (.cs 1 (-64150263)))) (.muls
    1 (.add (.mulv 2 (.cs 0 (-64150263))) (.cs 1 (57722026)))))))
theorem ok_pmm_1 : okH 4 h_pmm_1 = true := by decide
theorem eq_pmm_1 : (trimD3 (exprToD3 (triGapExpr true false false 1 0 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_pmm_1))) = true := by decide
theorem nn_pmm_1_0 : nnD4 (evalHD4 (380, 380, 380, 1019) (0, 0, 2000, 2000) (0, 2000, 2000,
    2000) 2000 h_pmm_1) = true := by decide
theorem inv_pmm_1_0 : checkInv4 639 2000 (380, 380, 380, 1019) (0, 0, 2000, 2000) (0, 2000,
    2000, 2000) (0, 0, -639, 639) (0, -639, 639, 0) (-2000, 639, 0, 380) (2000, 0, 0, -380)
    = true := by decide
theorem nn_pmm_1_1 : nnD4 (evalHD4 (380, 380, 1019, 1019) (0, 0, 0, 2000) (0, 2000, 2000,
    2000) 2000 h_pmm_1) = true := by decide
theorem inv_pmm_1_1 : checkInv4 639 2000 (380, 380, 1019, 1019) (0, 0, 0, 2000) (0, 2000,
    2000, 2000) (0, 0, -639, 639) (-2000, 0, 639, 380) (2000, -639, 0, -380) (0, 639, 0, 0)
    = true := by decide
theorem nn_pmm_1_2 : nnD4 (evalHD4 (380, 1019, 1019, 1019) (0, 0, 0, 2000) (0, 0, 2000,
    2000) 2000 h_pmm_1) = true := by decide
theorem inv_pmm_1_2 : checkInv4 639 2000 (380, 1019, 1019, 1019) (0, 0, 0, 2000) (0, 0,
    2000, 2000) (-2000, 0, 0, 1019) (2000, 0, -639, -380) (0, -639, 639, 0) (0, 639, 0, 0) =
    true := by decide
def h_pmm_2 : H3 := (.add (.mulv 0 (.add (.mulv 1 (.mulv 2 (.cs 0 (-103)))) (.cs 2 (103))))
    (.muls 1 (.add (.mulv 1 (.add (.mulv 2 (.cs 0 (306))) (.cs 1 (-256)))) (.muls 1 (.add
    (.mulv 2 (.cs 0 (-256))) (.cs 1 (206)))))))
theorem ok_pmm_2 : okH 3 h_pmm_2 = true := by decide
theorem eq_pmm_2 : (trimD3 (exprToD3 (triGapExpr true false false 2 0 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_pmm_2))) = true := by decide
theorem nn_pmm_2_0 : nnD4 (evalHD4 (1019, 1019, 1019, 2000) (0, 0, 2000, 2000) (0, 2000,
    2000, 2000) 2000 h_pmm_2) = true := by decide
theorem inv_pmm_2_0 : checkInv4 981 2000 (1019, 1019, 1019, 2000) (0, 0, 2000, 2000) (0,
    2000, 2000, 2000) (0, 0, -981, 981) (0, -981, 981, 0) (-2000, 981, 0, 1019) (2000, 0, 0,
    -1019) = true := by decide
theorem nn_pmm_2_1 : nnD4 (evalHD4 (1019, 1019, 2000, 2000) (0, 0, 0, 2000) (0, 2000, 2000,
    2000) 2000 h_pmm_2) = true := by decide
theorem inv_pmm_2_1 : checkInv4 981 2000 (1019, 1019, 2000, 2000) (0, 0, 0, 2000) (0, 2000,
    2000, 2000) (0, 0, -981, 981) (-2000, 0, 981, 1019) (2000, -981, 0, -1019) (0, 981, 0,
    0) = true := by decide
theorem nn_pmm_2_2 : nnD4 (evalHD4 (1019, 2000, 2000, 2000) (0, 0, 0, 2000) (0, 0, 2000,
    2000) 2000 h_pmm_2) = true := by decide
theorem inv_pmm_2_2 : checkInv4 981 2000 (1019, 2000, 2000, 2000) (0, 0, 0, 2000) (0, 0,
    2000, 2000) (-2000, 0, 0, 2000) (2000, 0, -981, -1019) (0, -981, 981, 0) (0, 981, 0, 0)
    = true := by decide
def h_ppm_00 : H3 := (.muls 3 (.add (.mulv 0 (.cs 0 (103))) (.add (.mulv 1 (.cs 0 (103)))
    (.add (.mulv 2 (.cs 0 (-203))) (.cs 1 (53))))))
theorem ok_ppm_00 : okH 4 h_ppm_00 = true := by decide
theorem eq_ppm_00 : (trimD3 (exprToD3 (triGapExpr true true false 0 0 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppm_00))) = true := by decide
def h_negB_00 : H3 := (.cs 0 (203))
theorem ok_negB_00 : okH 0 h_negB_00 = true := by decide
theorem lin_00 : (trimD3 (exprToD3 (triGapExpr true true false 0 0 0)) ==
    trimD3 (exprToD3 (.add (substZ 0 (triGapExpr true true false 0 0 0))
      (.mul (.var 2) (.sub (substZ 1 (triGapExpr true true false 0 0 0))
        (substZ 0 (triGapExpr true true false 0 0 0))))))) = true := by decide
theorem eq_negB_00 : (trimD3 (exprToD3 (.sub (substZ 0 (triGapExpr true true false 0 0 0))
    (substZ 1 (triGapExpr true true false 0 0 0)))) ==
    trimD3 (exprToD3 (hToExpr3 h_negB_00))) = true := by decide
theorem nn_negB_00_0 : checkTree3 (0, 0, 19) (0, 19, 19) (0, 0, 0) 100 h_negB_00 .leaf =
    true := by decide
theorem inv_negB_00_0 : checkInv3 19 (0, 0, 19) (0, 19, 19) (0, 0, 0) (1900, 0, 0, 0) (0,
    1900, 0, 0) (0, 0, 0, 0) (0, -100, 0, 19) (-100, 100, 0, 0) (100, 0, 0, 0) = true := by
    decide
theorem nn_negB_00_1 : checkTree3 (0, 19, 19) (0, 0, 19) (0, 0, 0) 100 h_negB_00 .leaf =
    true := by decide
theorem inv_negB_00_1 : checkInv3 19 (0, 19, 19) (0, 0, 19) (0, 0, 0) (1900, 0, 0, 0) (0,
    1900, 0, 0) (0, 0, 0, 0) (-100, 0, 0, 19) (100, -100, 0, 0) (0, 100, 0, 0) = true := by
    decide
theorem nn_ppm_00_A0 : checkTree3 (0, 0, 19) (0, 19, 19) (0, 19, 38) 100 h_ppm_00 .leaf =
    true := by decide
theorem inv_ppm_00_A0 : checkInv3 19 (0, 0, 19) (0, 19, 19) (0, 19, 38) (1900, 0, 0, 0) (0,
    1900, 0, 0) (1900, 1900, 0, 0) (0, -100, 0, 19) (-100, 100, 0, 0) (100, 0, 0, 0) = true
    := by decide
theorem nn_ppm_00_A1 : checkTree3 (0, 19, 19) (0, 0, 19) (0, 19, 38) 100 h_ppm_00 .leaf =
    true := by decide
theorem inv_ppm_00_A1 : checkInv3 19 (0, 19, 19) (0, 0, 19) (0, 19, 38) (1900, 0, 0, 0) (0,
    1900, 0, 0) (1900, 1900, 0, 0) (-100, 0, 0, 19) (100, -100, 0, 0) (0, 100, 0, 0) = true
    := by decide
def h_ppm_01 : H3 := (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 1 (.mulv 2 (.cs 0
    (-412000000)))) (.muls 1 (.mulv 2 (.cs 0 (156560000)))))) (.muls 2 (.add (.mulv 2 (.cs 0
    (-14873200))) (.cs 1 (42057063)))))) (.muls 1 (.add (.mulv 1 (.add (.mulv 1 (.mulv 2
    (.cs 0 (400000000)))) (.muls 1 (.add (.mulv 2 (.cs 0 (-152000000))) (.cs 1
    (42057063)))))) (.muls 2 (.add (.mulv 2 (.cs 0 (-68449163))) (.cs 1 (21641013)))))))
theorem ok_ppm_01 : okH 4 h_ppm_01 = true := by decide
theorem eq_ppm_01 : (trimD3 (exprToD3 (triGapExpr true true false 0 1 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppm_01))) = true := by decide
def h_negB_01 : H3 := (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 1 (.cs 0 (412000000))) (.cs
    1 (-156560000)))) (.cs 2 (14873200)))) (.muls 1 (.add (.mulv 1 (.add (.mulv 1 (.cs 0
    (-400000000))) (.cs 1 (152000000)))) (.cs 2 (68449163)))))
theorem ok_negB_01 : okH 3 h_negB_01 = true := by decide
theorem lin_01 : (trimD3 (exprToD3 (triGapExpr true true false 0 1 0)) ==
    trimD3 (exprToD3 (.add (substZ 0 (triGapExpr true true false 0 1 0))
      (.mul (.var 2) (.sub (substZ 1 (triGapExpr true true false 0 1 0))
        (substZ 0 (triGapExpr true true false 0 1 0))))))) = true := by decide
theorem eq_negB_01 : (trimD3 (exprToD3 (.sub (substZ 0 (triGapExpr true true false 0 1 0))
    (substZ 1 (triGapExpr true true false 0 1 0)))) ==
    trimD3 (exprToD3 (hToExpr3 h_negB_01))) = true := by decide
theorem nn_negB_01_0 : checkTree3 (0, 0, 380) (380, 1019, 1019) (0, 0, 0) 2000 h_negB_01
    .leaf = true := by decide
theorem inv_negB_01_0 : checkInv3 12141 (0, 0, 380) (380, 1019, 1019) (0, 0, 0) (24282000,
    0, 0, 0) (0, 24282000, 0, 0) (0, 0, 0, 0) (0, -38000, 0, 19361) (-63900, 38000, 0,
    -7220) (63900, 0, 0, 0) = true := by decide
theorem nn_negB_01_1 : checkTree3 (0, 380, 380) (380, 380, 1019) (0, 0, 0) 2000 h_negB_01
    .leaf = true := by decide
theorem inv_negB_01_1 : checkInv3 12141 (0, 380, 380) (380, 380, 1019) (0, 0, 0) (24282000,
    0, 0, 0) (0, 24282000, 0, 0) (0, 0, 0, 0) (-63900, 0, 0, 12141) (63900, -38000, 0, 7220)
    (0, 38000, 0, -7220) = true := by decide
theorem nn_ppm_01_A0 : checkTree3 (0, 0, 380) (380, 1019, 1019) (380, 1019, 1399) 2000
    h_ppm_01 .leaf = true := by decide
theorem inv_ppm_01_A0 : checkInv3 12141 (0, 0, 380) (380, 1019, 1019) (380, 1019, 1399)
    (24282000, 0, 0, 0) (0, 24282000, 0, 0) (24282000, 24282000, 0, 0) (0, -38000, 0, 19361)
    (-63900, 38000, 0, -7220) (63900, 0, 0, 0) = true := by decide
theorem nn_ppm_01_A1 : checkTree3 (0, 380, 380) (380, 380, 1019) (380, 760, 1399) 2000
    h_ppm_01 .leaf = true := by decide
theorem inv_ppm_01_A1 : checkInv3 12141 (0, 380, 380) (380, 380, 1019) (380, 760, 1399)
    (24282000, 0, 0, 0) (0, 24282000, 0, 0) (24282000, 24282000, 0, 0) (-63900, 0, 0, 12141)
    (63900, -38000, 0, 7220) (0, 38000, 0, -7220) = true := by decide
def h_ppm_02 : H3 := (.muls 2 (.add (.mulv 0 (.add (.mulv 2 (.cs 0 (-103))) (.cs 1 (103))))
    (.muls 1 (.add (.mulv 1 (.cs 0 (103))) (.add (.mulv 2 (.cs 0 (-103))) (.cs 1 (53)))))))
theorem ok_ppm_02 : okH 4 h_ppm_02 = true := by decide
theorem eq_ppm_02 : (trimD3 (exprToD3 (triGapExpr true true false 0 2 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppm_02))) = true := by decide
def h_negB_02 : H3 := (.add (.mulv 0 (.cs 0 (103))) (.cs 1 (103)))
theorem ok_negB_02 : okH 1 h_negB_02 = true := by decide
theorem lin_02 : (trimD3 (exprToD3 (triGapExpr true true false 0 2 0)) ==
    trimD3 (exprToD3 (.add (substZ 0 (triGapExpr true true false 0 2 0))
      (.mul (.var 2) (.sub (substZ 1 (triGapExpr true true false 0 2 0))
        (substZ 0 (triGapExpr true true false 0 2 0))))))) = true := by decide
theorem eq_negB_02 : (trimD3 (exprToD3 (.sub (substZ 0 (triGapExpr true true false 0 2 0))
    (substZ 1 (triGapExpr true true false 0 2 0)))) ==
    trimD3 (exprToD3 (hToExpr3 h_negB_02))) = true := by decide
theorem nn_negB_02_0 : checkTree3 (0, 0, 380) (1019, 2000, 2000) (0, 0, 0) 2000 h_negB_02
    .leaf = true := by decide
theorem inv_negB_02_0 : checkInv3 18639 (0, 0, 380) (1019, 2000, 2000) (0, 0, 0) (37278000,
    0, 0, 0) (0, 37278000, 0, 0) (0, 0, 0, 0) (0, -38000, 0, 38000) (-98100, 38000, 0,
    -19361) (98100, 0, 0, 0) = true := by decide
theorem nn_negB_02_1 : checkTree3 (0, 380, 380) (1019, 1019, 2000) (0, 0, 0) 2000 h_negB_02
    .leaf = true := by decide
theorem inv_negB_02_1 : checkInv3 18639 (0, 380, 380) (1019, 1019, 2000) (0, 0, 0)
    (37278000, 0, 0, 0) (0, 37278000, 0, 0) (0, 0, 0, 0) (-98100, 0, 0, 18639) (98100,
    -38000, 0, 19361) (0, 38000, 0, -19361) = true := by decide
theorem nn_ppm_02_A0 : checkTree3 (0, 0, 380) (1019, 2000, 2000) (1019, 2000, 2380) 2000
    h_ppm_02 .leaf = true := by decide
theorem inv_ppm_02_A0 : checkInv3 18639 (0, 0, 380) (1019, 2000, 2000) (1019, 2000, 2380)
    (37278000, 0, 0, 0) (0, 37278000, 0, 0) (37278000, 37278000, 0, 0) (0, -38000, 0, 38000)
    (-98100, 38000, 0, -19361) (98100, 0, 0, 0) = true := by decide
theorem nn_ppm_02_A1 : checkTree3 (0, 380, 380) (1019, 1019, 2000) (1019, 1399, 2380) 2000
    h_ppm_02 .leaf = true := by decide
theorem inv_ppm_02_A1 : checkInv3 18639 (0, 380, 380) (1019, 1019, 2000) (1019, 1399, 2380)
    (37278000, 0, 0, 0) (0, 37278000, 0, 0) (37278000, 37278000, 0, 0) (-98100, 0, 0, 18639)
    (98100, -38000, 0, 19361) (0, 38000, 0, -19361) = true := by decide
theorem nn_ppm_02_B0 : checkTree3 (0, 0, 380) (1019, 2000, 2000) (2000, 2000, 2000) 2000
    h_ppm_02 .leaf = true := by decide
theorem inv_ppm_02_B0 : checkInv3 18639 (0, 0, 380) (1019, 2000, 2000) (2000, 2000, 2000)
    (37278000, 0, 0, 0) (0, 37278000, 0, 0) (0, 0, 0, 37278000) (0, -38000, 0, 38000)
    (-98100, 38000, 0, -19361) (98100, 0, 0, 0) = true := by decide
theorem nn_ppm_02_B1 : checkTree3 (0, 380, 380) (1019, 1019, 2000) (2000, 2000, 2000) 2000
    h_ppm_02 .leaf = true := by decide
theorem inv_ppm_02_B1 : checkInv3 18639 (0, 380, 380) (1019, 1019, 2000) (2000, 2000, 2000)
    (37278000, 0, 0, 0) (0, 37278000, 0, 0) (0, 0, 0, 37278000) (-98100, 0, 0, 18639)
    (98100, -38000, 0, 19361) (0, 38000, 0, -19361) = true := by decide
def h_ppm_11 : H3 := (.add (.mulv 0 (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 1 (.add
    (.mulv 2 (.cs 0 (1648000000000000))) (.cs 1 (-2448000000000000)))) (.muls 1 (.add (.mulv
    2 (.cs 0 (-794468252000000))) (.cs 1 (930240000000000)))))) (.muls 2 (.add (.mulv 2 (.cs
    0 (222821200000000))) (.cs 1 (-88372800000000)))))) (.muls 1 (.add (.mulv 1 (.add (.mulv
    1 (.add (.mulv 2 (.cs 0 (-794468252000000))) (.cs 1 (930240000000000)))) (.muls 1 (.add
    (.mulv 2 (.cs 0 (365824671520000))) (.cs 1 (-353491200000000)))))) (.muls 2 (.add (.mulv
    2 (.cs 0 (-90745095897200))) (.cs 1 (50754446021223)))))))) (.muls 2 (.add (.mulv 1
    (.add (.mulv 1 (.add (.mulv 2 (.cs 0 (222821200000000))) (.cs 1 (-88372800000000))))
    (.muls 1 (.add (.mulv 2 (.cs 0 (-90745095897200))) (.cs 1 (50754446021223)))))) (.muls 2
    (.add (.mulv 2 (.cs 0 (-19905385365323))) (.cs 1 (5646221989173)))))))
theorem ok_ppm_11 : okH 5 h_ppm_11 = true := by decide
theorem eq_ppm_11 : (trimD3 (exprToD3 (triGapExpr true true false 1 1 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppm_11))) = true := by decide
def h_negB_11 : H3 := (.add (.mulv 0 (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 1 (.cs 0
    (-1648000000000000))) (.cs 1 (794468252000000)))) (.cs 2 (-222821200000000)))) (.muls 1
    (.add (.mulv 1 (.add (.mulv 1 (.cs 0 (794468252000000))) (.cs 1 (-365824671520000))))
    (.cs 2 (90745095897200)))))) (.muls 2 (.add (.mulv 1 (.add (.mulv 1 (.cs 0
    (-222821200000000))) (.cs 1 (90745095897200)))) (.cs 2 (19905385365323)))))
theorem ok_negB_11 : okH 4 h_negB_11 = true := by decide
theorem lin_11 : (trimD3 (exprToD3 (triGapExpr true true false 1 1 0)) ==
    trimD3 (exprToD3 (.add (substZ 0 (triGapExpr true true false 1 1 0))
      (.mul (.var 2) (.sub (substZ 1 (triGapExpr true true false 1 1 0))
        (substZ 0 (triGapExpr true true false 1 1 0))))))) = true := by decide
theorem eq_negB_11 : (trimD3 (exprToD3 (.sub (substZ 0 (triGapExpr true true false 1 1 0))
    (substZ 1 (triGapExpr true true false 1 1 0)))) ==
    trimD3 (exprToD3 (hToExpr3 h_negB_11))) = true := by decide
theorem nn_negB_11_0 : checkTree3 (380, 380, 1019) (380, 1019, 1019) (0, 0, 0) 2000
    h_negB_11 .leaf = true := by decide
theorem inv_negB_11_0 : checkInv3 639 (380, 380, 1019) (380, 1019, 1019) (0, 0, 0) (1278000,
    0, 0, 0) (0, 1278000, 0, 0) (0, 0, 0, 0) (0, -2000, 0, 1019) (-2000, 2000, 0, 0) (2000,
    0, 0, -380) = true := by decide
theorem nn_negB_11_1 : checkTree3 (380, 1019, 1019) (380, 380, 1019) (0, 0, 0) 2000
    h_negB_11 .leaf = true := by decide
theorem inv_negB_11_1 : checkInv3 639 (380, 1019, 1019) (380, 380, 1019) (0, 0, 0) (1278000,
    0, 0, 0) (0, 1278000, 0, 0) (0, 0, 0, 0) (-2000, 0, 0, 1019) (2000, -2000, 0, 0) (0,
    2000, 0, -380) = true := by decide
theorem nn_ppm_11_A0 : checkTree3 (380, 380, 981) (380, 1019, 1019) (760, 1399, 2000) 2000
    h_ppm_11 (.split 0 2 .leaf .leaf) = true := by decide
theorem inv_ppm_11_A0 : checkInv3 384039 (380, 380, 981) (380, 1019, 1019) (760, 1399, 2000)
    (768078000, 0, 0, 0) (0, 768078000, 0, 0) (768078000, 768078000, 0, 0) (0, -1202000, 0,
    612419) (-1278000, 1202000, 0, 14440) (1278000, 0, 0, -242820) = true := by decide
theorem nn_ppm_11_A1 : checkTree3 (380, 981, 1000) (380, 1019, 1000) (760, 2000, 2000) 2000
    h_ppm_11 (.split 0 1 .leaf (.split 0 2 .leaf .leaf)) = true := by decide
theorem inv_ppm_11_A1 : checkInv3 589 (380, 981, 1000) (380, 1019, 1000) (760, 2000, 2000)
    (1178000, 0, 0, 0) (0, 1178000, 0, 0) (1178000, 1178000, 0, 0) (-950, -950, 0, 950)
    (-31000, 31000, 0, 0) (31950, -30050, 0, -361) = true := by decide
theorem nn_ppm_11_B0 : checkTree3 (981, 1000, 1019) (1019, 1000, 1019) (2000, 2000, 2000)
    2000 h_ppm_11 .leaf = true := by decide
theorem inv_ppm_11_B0 : checkInv3 19 (981, 1000, 1019) (1019, 1000, 1019) (2000, 2000, 2000)
    (38000, 0, 0, 0) (0, 38000, 0, 0) (0, 0, 0, 38000) (-1000, 1000, 0, 0) (0, -2000, 0,
    1019) (1000, 1000, 0, -1000) = true := by decide
def h_ppm_12 : H3 := (.add (.mulv 0 (.add (.mulv 0 (.add (.mulv 1 (.mulv 2 (.cs 0
    (-412000000)))) (.muls 1 (.add (.mulv 2 (.cs 0 (812000000))) (.cs 1 (-612000000))))))
    (.muls 1 (.add (.mulv 1 (.mulv 2 (.cs 0 (156560000)))) (.muls 1 (.add (.mulv 2 (.cs 0
    (-350617063))) (.cs 1 (274617063)))))))) (.muls 2 (.add (.mulv 1 (.add (.mulv 2 (.cs 0
    (-14873200))) (.cs 1 (42057063)))) (.muls 1 (.add (.mulv 2 (.cs 0 (-12743863))) (.cs 1
    (-452187)))))))
theorem ok_ppm_12 : okH 4 h_ppm_12 = true := by decide
theorem eq_ppm_12 : (trimD3 (exprToD3 (triGapExpr true true false 1 2 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppm_12))) = true := by decide
def h_negB_12 : H3 := (.add (.mulv 0 (.add (.mulv 0 (.add (.mulv 1 (.cs 0 (412000000))) (.cs
    1 (-812000000)))) (.muls 1 (.add (.mulv 1 (.cs 0 (-156560000))) (.cs 1 (350617063))))))
    (.muls 2 (.add (.mulv 1 (.cs 0 (14873200))) (.cs 1 (12743863)))))
theorem ok_negB_12 : okH 3 h_negB_12 = true := by decide
theorem lin_12 : (trimD3 (exprToD3 (triGapExpr true true false 1 2 0)) ==
    trimD3 (exprToD3 (.add (substZ 0 (triGapExpr true true false 1 2 0))
      (.mul (.var 2) (.sub (substZ 1 (triGapExpr true true false 1 2 0))
        (substZ 0 (triGapExpr true true false 1 2 0))))))) = true := by decide
theorem eq_negB_12 : (trimD3 (exprToD3 (.sub (substZ 0 (triGapExpr true true false 1 2 0))
    (substZ 1 (triGapExpr true true false 1 2 0)))) ==
    trimD3 (exprToD3 (hToExpr3 h_negB_12))) = true := by decide
theorem nn_negB_12_0 : checkTree3 (380, 380, 1019) (1019, 2000, 2000) (0, 0, 0) 2000
    h_negB_12 .leaf = true := by decide
theorem inv_negB_12_0 : checkInv3 69651 (380, 380, 1019) (1019, 2000, 2000) (0, 0, 0)
    (139302000, 0, 0, 0) (0, 139302000, 0, 0) (0, 0, 0, 0) (0, -142000, 0, 142000) (-218000,
    142000, 0, -30929) (218000, 0, 0, -41420) = true := by decide
theorem nn_negB_12_1 : checkTree3 (380, 1019, 1019) (1019, 1019, 2000) (0, 0, 0) 2000
    h_negB_12 .leaf = true := by decide
theorem inv_negB_12_1 : checkInv3 69651 (380, 1019, 1019) (1019, 1019, 2000) (0, 0, 0)
    (139302000, 0, 0, 0) (0, 139302000, 0, 0) (0, 0, 0, 0) (-218000, 0, 0, 111071) (218000,
    -142000, 0, 30929) (0, 142000, 0, -72349) = true := by decide
theorem nn_ppm_12_A0 : checkTree3 (380, 981, 380) (1019, 1019, 1620) (1399, 2000, 2000) 2000
    h_ppm_12 .leaf = true := by decide
theorem inv_ppm_12_A0 : checkInv3 601 (380, 981, 380) (1019, 1019, 1620) (1399, 2000, 2000)
    (1202000, 0, 0, 0) (0, 1202000, 0, 0) (1202000, 1202000, 0, 0) (-2000, -2000, 0, 2000)
    (2000, 0, 0, -380) (0, 2000, 0, -1019) = true := by decide
theorem nn_ppm_12_B0 : checkTree3 (380, 380, 1019) (1019, 2000, 2000) (2000, 2000, 2000)
    2000 h_ppm_12 .leaf = true := by decide
theorem inv_ppm_12_B0 : checkInv3 69651 (380, 380, 1019) (1019, 2000, 2000) (2000, 2000,
    2000) (139302000, 0, 0, 0) (0, 139302000, 0, 0) (0, 0, 0, 139302000) (0, -142000, 0,
    142000) (-218000, 142000, 0, -30929) (218000, 0, 0, -41420) = true := by decide
theorem nn_ppm_12_B1 : checkTree3 (380, 1019, 1019) (1019, 1019, 2000) (2000, 2000, 2000)
    2000 h_ppm_12 .leaf = true := by decide
theorem inv_ppm_12_B1 : checkInv3 69651 (380, 1019, 1019) (1019, 1019, 2000) (2000, 2000,
    2000) (139302000, 0, 0, 0) (0, 139302000, 0, 0) (0, 0, 0, 139302000) (-218000, 0, 0,
    111071) (218000, -142000, 0, 30929) (0, 142000, 0, -72349) = true := by decide
def h_ppm_22 : H3 := (.muls 2 (.add (.mulv 0 (.add (.mulv 2 (.cs 0 (-103))) (.cs 1 (103))))
    (.add (.mulv 1 (.add (.mulv 2 (.cs 0 (-103))) (.cs 1 (103)))) (.muls 1 (.add (.mulv 2
    (.cs 0 (100))) (.cs 1 (-100)))))))
theorem ok_ppm_22 : okH 4 h_ppm_22 = true := by decide
theorem eq_ppm_22 : (trimD3 (exprToD3 (triGapExpr true true false 2 2 0)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppm_22))) = true := by decide
def h_negB_22 : H3 := (.add (.mulv 0 (.cs 0 (103))) (.add (.mulv 1 (.cs 0 (103))) (.cs 1
    (-100))))
theorem ok_negB_22 : okH 1 h_negB_22 = true := by decide
theorem lin_22 : (trimD3 (exprToD3 (triGapExpr true true false 2 2 0)) ==
    trimD3 (exprToD3 (.add (substZ 0 (triGapExpr true true false 2 2 0))
      (.mul (.var 2) (.sub (substZ 1 (triGapExpr true true false 2 2 0))
        (substZ 0 (triGapExpr true true false 2 2 0))))))) = true := by decide
theorem eq_negB_22 : (trimD3 (exprToD3 (.sub (substZ 0 (triGapExpr true true false 2 2 0))
    (substZ 1 (triGapExpr true true false 2 2 0)))) ==
    trimD3 (exprToD3 (hToExpr3 h_negB_22))) = true := by decide
theorem nn_negB_22_0 : checkTree3 (1019, 1019, 2000) (1019, 2000, 2000) (0, 0, 0) 2000
    h_negB_22 .leaf = true := by decide
theorem inv_negB_22_0 : checkInv3 981 (1019, 1019, 2000) (1019, 2000, 2000) (0, 0, 0)
    (1962000, 0, 0, 0) (0, 1962000, 0, 0) (0, 0, 0, 0) (0, -2000, 0, 2000) (-2000, 2000, 0,
    0) (2000, 0, 0, -1019) = true := by decide
theorem nn_negB_22_1 : checkTree3 (1019, 2000, 2000) (1019, 1019, 2000) (0, 0, 0) 2000
    h_negB_22 .leaf = true := by decide
theorem inv_negB_22_1 : checkInv3 981 (1019, 2000, 2000) (1019, 1019, 2000) (0, 0, 0)
    (1962000, 0, 0, 0) (0, 1962000, 0, 0) (0, 0, 0, 0) (-2000, 0, 0, 2000) (2000, -2000, 0,
    0) (0, 2000, 0, -1019) = true := by decide
theorem eq_ppm_22_at1 : (trimD3 (exprToD3 (substZ 1
    (triGapExpr true true false 2 2 0))) == trimD3 (exprToD3 (.c 0))) = true := by
  decide
def h_ppp_001 : H3 := (.add (.mulv 0 (.cs 1 (42057063))) (.add (.mulv 1 (.cs 1 (42057063)))
    (.add (.mulv 2 (.add (.mulv 2 (.cs 0 (-400000000))) (.cs 1 (194057063)))) (.cs 2
    (-14440000)))))
theorem ok_ppp_001 : okH 2 h_ppp_001 = true := by decide
theorem eq_ppp_001 : (trimD3 (exprToD3 (triGapExpr true true true 0 0 1)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppp_001))) = true := by decide
theorem nn_ppp_001_0 : checkTree3 (19, 0, 38) (19, 38, 38) (38, 38, 76) 200 h_ppp_001 .leaf
    = true := by decide
theorem inv_ppp_001_0 : checkInv3 19 (19, 0, 38) (19, 38, 38) (38, 38, 76) (0, -3800, 3800,
    0) (0, 3800, 0, 0) (0, 0, 3800, 0) (0, -200, 0, 38) (0, 200, -100, 0) (0, 0, 100, -19) =
    true := by decide
def h_ppp_011 : H3 := (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 1 (.add (.mulv 2 (.add
    (.mulv 2 (.cs 0 (-1648000000000000))) (.cs 1 (626240000000000)))) (.cs 2
    (-59492800000000)))) (.muls 1 (.add (.mulv 2 (.add (.mulv 2 (.cs 0 (626240000000000)))
    (.cs 1 (-237971200000000)))) (.cs 2 (22607264000000)))))) (.muls 2 (.add (.mulv 2 (.add
    (.mulv 2 (.cs 0 (-59492800000000))) (.cs 1 (22607264000000)))) (.cs 2
    (15025091941223)))))) (.muls 1 (.add (.mulv 1 (.add (.mulv 1 (.add (.mulv 2 (.add (.mulv
    2 (.cs 0 (1600000000000000))) (.cs 1 (-608000000000000)))) (.cs 2 (-105568400000000))))
    (.muls 1 (.add (.mulv 2 (.add (.mulv 2 (.cs 0 (-608000000000000))) (.cs 1
    (231040000000000)))) (.cs 2 (57288774021223)))))) (.muls 2 (.add (.mulv 2 (.add (.mulv 2
    (.cs 0 (-105568400000000))) (.cs 1 (57288774021223)))) (.cs 2 (-9707174480000)))))))
theorem ok_ppp_011 : okH 5 h_ppp_011 = true := by decide
theorem eq_ppp_011 : (trimD3 (exprToD3 (triGapExpr true true true 0 1 1)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppp_011))) = true := by decide
theorem nn_ppp_011_0 : checkTree3 (0, 380, 380) (380, 380, 639) (380, 760, 1019) 2000
    h_ppp_011 .leaf = true := by decide
theorem inv_ppp_011_0 : checkInv3 4921 (0, 380, 380) (380, 380, 639) (380, 760, 1019) (0,
    -9842000, 9842000, 0) (0, 9842000, 0, 0) (0, 0, 9842000, 0) (0, 25900, -25900, 4921) (0,
    -63900, 25900, 7220) (0, 38000, 0, -7220) = true := by decide
theorem nn_ppp_011_1 : checkTree3 (0, 380, 0) (380, 639, 1019) (380, 1019, 1019) 2000
    h_ppp_011 (.split 0 2 (.split 1 2 (.split 0 2 .leaf .leaf) (.split 0 1 (.split 1 2 .leaf
    .leaf) .leaf)) .leaf) = true := by decide
theorem inv_ppp_011_1 : checkInv3 12141 (0, 380, 0) (380, 639, 1019) (380, 1019, 1019) (0,
    -24282000, 24282000, 0) (0, 24282000, 0, 0) (0, 0, 24282000, 0) (0, 0, -38000, 19361)
    (0, -63900, 63900, 0) (0, 63900, -25900, -7220) = true := by decide
def h_ppp_012 : H3 := (.muls 2 (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 1 (.cs 0
    (-412000000))) (.cs 1 (156560000)))) (.cs 2 (27183863)))) (.muls 2 (.add (.mulv 1 (.cs 0
    (42057063))) (.add (.mulv 2 (.cs 0 (42057063))) (.cs 1 (-40832100)))))))
theorem ok_ppp_012 : okH 5 h_ppp_012 = true := by decide
theorem eq_ppp_012 : (trimD3 (exprToD3 (triGapExpr true true true 0 1 2)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppp_012))) = true := by decide
theorem nn_ppp_012_0 : checkTree3 (380, 0, 380) (639, 1019, 1019) (1019, 1019, 1399) 2000
    h_ppp_012 (.split 0 1 .leaf (.split 0 2 .leaf (.split 0 1 .leaf .leaf))) = true := by
    decide
theorem inv_ppp_012_0 : checkInv3 380 (380, 0, 380) (639, 1019, 1019) (1019, 1019, 1399) (0,
    -760000, 760000, 0) (0, 760000, 0, 0) (0, 0, 760000, 0) (0, -2000, 0, 1019) (0, 2000,
    -2000, 380) (0, 0, 2000, -1019) = true := by decide
def h_ppp_112 : H3 := (.add (.mulv 0 (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 1 (.add
    (.mulv 2 (.cs 0 (-1648000000000000))) (.cs 1 (1600000000000000)))) (.muls 1 (.add (.mulv
    2 (.cs 0 (626240000000000))) (.cs 1 (-776228252000000)))))) (.muls 2 (.add (.mulv 2 (.cs
    0 (-59492800000000))) (.cs 1 (57760000000000)))))) (.muls 1 (.add (.mulv 1 (.add (.mulv
    1 (.add (.mulv 2 (.cs 0 (626240000000000))) (.cs 1 (-776228252000000)))) (.muls 1 (.add
    (.mulv 2 (.cs 0 (-237971200000000))) (.cs 1 (358893471520000)))))) (.muls 2 (.add (.mulv
    2 (.cs 0 (22607264000000))) (.cs 1 (-10849057875977)))))))) (.muls 2 (.add (.mulv 1
    (.add (.mulv 1 (.add (.mulv 2 (.cs 0 (-59492800000000))) (.cs 1 (57760000000000))))
    (.muls 1 (.add (.mulv 2 (.cs 0 (22607264000000))) (.cs 1 (-10849057875977)))))) (.muls 2
    (.add (.mulv 2 (.cs 0 (15025091941223))) (.cs 1 (-14587467904100)))))))
theorem ok_ppp_112 : okH 5 h_ppp_112 = true := by decide
theorem eq_ppp_112 : (trimD3 (exprToD3 (triGapExpr true true true 1 1 2)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppp_112))) = true := by decide
theorem nn_ppp_112_0 : checkTree3 (760, 760, 1019) (1278, 2038, 2038) (2038, 2038, 2038)
    4000 h_ppp_112 .leaf = true := by decide
theorem inv_ppp_112_0 : checkInv3 98420 (760, 760, 1019) (1278, 2038, 2038) (2038, 2038,
    2038) (393680000, 0, 0, 0) (0, 393680000, 0, 0) (0, 0, 0, 200579960) (0, -518000, 0,
    263921) (-1520000, 518000, 0, 123299) (1520000, 0, 0, -288800) = true := by decide
theorem nn_ppp_112_1 : checkTree3 (760, 1019, 1019) (1278, 1019, 2038) (2038, 2038, 2038)
    4000 h_ppp_112 .leaf = true := by decide
theorem inv_ppp_112_1 : checkInv3 263921 (760, 1019, 1019) (1278, 1019, 2038) (2038, 2038,
    2038) (1055684000, 0, 0, 0) (0, 1055684000, 0, 0) (0, 0, 0, 537870998) (-4076000, 0, 0,
    1038361) (3040000, -1036000, 0, -246598) (1036000, 1036000, 0, -527842) = true := by
    decide
theorem nn_ppp_112_2 : checkTree3 (1019, 1019, 2038) (1019, 2038, 2038) (2038, 2038, 2038)
    4000 h_ppp_112 .leaf = true := by decide
theorem inv_ppp_112_2 : checkInv3 1019 (1019, 1019, 2038) (1019, 2038, 2038) (2038, 2038,
    2038) (4076000, 0, 0, 0) (0, 4076000, 0, 0) (0, 0, 0, 2076722) (0, -4000, 0, 2038)
    (-4000, 4000, 0, 0) (4000, 0, 0, -1019) = true := by decide
def h_ppp_111 : H3 := (.add (.mulv 0 (.add (.mulv 0 (.add (.mulv 1 (.add (.mulv 1 (.add
    (.mulv 2 (.cs 0 (-672913008000000000000))) (.cs 1 (653313600000000000000)))) (.add
    (.mulv 2 (.add (.mulv 2 (.cs 0 (-672913008000000000000))) (.cs 1
    (511413886080000000000)))) (.cs 2 (-272551327588800000000))))) (.muls 1 (.add (.mulv 2
    (.add (.mulv 2 (.cs 0 (653313600000000000000))) (.cs 1 (-272551327588800000000)))) (.cs
    2 (-19521173696400000000)))))) (.add (.mulv 1 (.add (.mulv 1 (.add (.mulv 2 (.add (.mulv
    2 (.cs 0 (-672913008000000000000))) (.cs 1 (511413886080000000000)))) (.cs 2
    (-272551327588800000000)))) (.muls 1 (.add (.mulv 2 (.add (.mulv 2 (.cs 0
    (511413886080000000000))) (.cs 1 (-291505915065600000000)))) (.cs 2
    (112800525127488000000)))))) (.muls 2 (.add (.mulv 2 (.add (.mulv 2 (.cs 0
    (-272551327588800000000))) (.cs 1 (112800525127488000000)))) (.cs 2
    (13553106571164116583))))))) (.muls 1 (.add (.mulv 1 (.add (.mulv 1 (.add (.mulv 2 (.add
    (.mulv 2 (.cs 0 (653313600000000000000))) (.cs 1 (-272551327588800000000)))) (.cs 2
    (-19521173696400000000)))) (.muls 1 (.add (.mulv 2 (.add (.mulv 2 (.cs 0
    (-272551327588800000000))) (.cs 1 (112800525127488000000)))) (.cs 2
    (13553106571164116583)))))) (.muls 2 (.add (.mulv 2 (.add (.mulv 2 (.cs 0
    (-19521173696400000000))) (.cs 1 (13553106571164116583)))) (.cs 2
    (-4668357561288120000)))))))
theorem ok_ppp_111 : okH 5 h_ppp_111 = true := by decide
theorem eq_ppp_111 : (trimD3 (exprToD3 (triGapExpr true true true 1 1 1)) ==
    trimD3 (exprToD3 (hToExpr3 h_ppp_111))) = true := by decide
theorem nn_ppp_111_0 : nnD4 (evalHD4 (760, 2038, 1019, 760) (760, 2038, 1019, 1278) (760,
    2038, 2038, 2038) 4000 h_ppp_111) = true := by decide
theorem inv_ppp_111_0 : checkInv4 168645519 4000 (760, 2038, 1019, 760) (760, 2038, 1019,
    1278) (760, 2038, 2038, 2038) (0, 0, -527842000, 268935499) (331002000, 331002000,
    -134162000, -100289980) (971280000, -1633284000, 662004000, 0) (-1302282000, 1302282000,
    0, 0) = true := by decide
theorem nn_ppp_111_1 : nnD4 (evalHD4 (380, 1019, 380, 380) (380, 1019, 639, 1019) (380,
    1019, 1019, 1019) 2000 h_ppp_111) = true := by decide
theorem inv_ppp_111_1 : checkInv4 12141 2000 (380, 1019, 380, 380) (380, 1019, 639, 1019)
    (380, 1019, 1019, 1019) (0, 0, -38000, 19361) (38000, 0, 0, -7220) (0, -63900, 63900, 0)
    (-38000, 63900, -25900, 0) = true := by decide
theorem nn_ppp_111_2 : nnD4 (evalHD4 (760, 1019, 760, 760) (760, 1019, 760, 1278) (760,
    2038, 1520, 2038) 4000 h_ppp_111) = true := by decide
theorem inv_ppp_111_2 : checkInv4 4921 4000 (760, 1019, 760, 760) (760, 1019, 760, 1278)
    (760, 2038, 1520, 2038) (25900, 25900, -25900, 0) (76000, 0, 0, -14440) (-63900, -63900,
    25900, 19361) (-38000, 38000, 0, 0) = true := by decide

open Finset

theorem two06_eq : (2.06 : ℝ) = (103 : ℝ) / 50 := by
  change OfScientific.ofScientific 206 true 2 = (103 : ℝ) / 50
  rw [Lean.Grind.LawfulOfScientific.ofScientific_def]
  simp only [ite_true]
  rw [div_eq_div_iff (by exact_mod_cast (by decide : (10 ^ 2 : ℕ) ≠ 0))
    (by exact_mod_cast (by decide : (50 : ℕ) ≠ 0))]
  exact_mod_cast (by decide : 206 * 50 = 103 * 10 ^ 2)

theorem a_le_b : (19 : ℝ) / 100 ≤ 1019 / 2000 := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))]
  exact_mod_cast (by decide : 19 * 2000 ≤ 1019 * 100)

open Classical in
noncomputable def fp (s : Bool) (t : ℝ) : ℝ :=
  if s then
    if t < 19 / 100 then 0
    else if t ≤ 1019 / 2000 then (2000 * t - 380) ^ 2 / 408321
    else 1
  else t

def lR (s : Bool) (t : ℝ) : ℝ := if s then t else 1 - t

def pBad (s : Bool) (q : ℝ) : ℝ := if s then q else 1 - q

noncomputable def edgeGapR (se sA sB : Bool) (xe xA xB : ℝ) : ℝ :=
  let qA := fp sA xA
  let qB := fp sB xB
  (103 / 50 : ℝ) * (1 - qA * qB) * lR se xe -
    if se then qA * (1 - qB) + (1 - qA) * qB else (1 - qA) * (1 - qB)

noncomputable def triGapR (s0 s1 s2 : Bool) (x y z : ℝ) : ℝ :=
  edgeGapR s0 s1 s2 x y z + (edgeGapR s1 s0 s2 y x z + edgeGapR s2 s0 s1 z x y)

noncomputable def pairGapR (s : Bool) (t : ℝ) : ℝ :=
  (103 / 50 : ℝ) * lR s t - pBad s (fp s t)

theorem edgeGapR_symm (se sA sB : Bool) (xe xA xB : ℝ) :
    edgeGapR se sA sB xe xA xB = edgeGapR se sB sA xe xB xA := by
  dsimp only [edgeGapR]
  cases se
  · simp only [Bool.false_eq_true, ite_false]
    rw [mul_comm (fp sA xA), mul_comm (1 - fp sA xA) (1 - fp sB xB)]
  · simp only [ite_true]
    rw [mul_comm (fp sA xA), mul_comm (fp sA xA) (1 - fp sB xB),
      mul_comm (1 - fp sA xA) (fp sB xB), add_comm]

theorem triGapR_swap01 (s0 s1 s2 : Bool) (x y z : ℝ) :
    triGapR s0 s1 s2 x y z = triGapR s1 s0 s2 y x z := by
  simp only [triGapR]
  rw [← add_assoc, add_comm (edgeGapR s0 s1 s2 x y z), add_assoc, edgeGapR_symm s2 s0 s1]

theorem triGapR_swap12 (s0 s1 s2 : Bool) (x y z : ℝ) :
    triGapR s0 s1 s2 x y z = triGapR s0 s2 s1 x z y := by
  simp only [triGapR]
  rw [edgeGapR_symm s0 s1 s2, add_comm (edgeGapR s1 s0 s2 y x z) (edgeGapR s2 s0 s1 z x y)]

def qMatch (s : Bool) (seg : Fin 3) (t : ℝ) : Prop :=
  if s then
    match seg with
    | 0 => fp true t = 0
    | 1 => fp true t = (2000 * t - 380) ^ 2 / 408321
    | 2 => fp true t = 1
  else True

theorem qMatch_pos_bound (t : ℝ) :
    (t < 19 / 100 ∧ qMatch true 0 t) ∨
    ((19 / 100 ≤ t ∧ t ≤ 1019 / 2000) ∧ qMatch true 1 t) ∨
    (1019 / 2000 < t ∧ qMatch true 2 t) := by
  classical
  by_cases h1 : t < 19 / 100
  · exact Or.inl ⟨h1, by simp [qMatch, fp, h1]⟩
  · have hge : (19 : ℝ) / 100 ≤ t := le_of_not_gt h1
    by_cases h2 : t ≤ 1019 / 2000
    · exact Or.inr (Or.inl ⟨⟨hge, h2⟩, by simp [qMatch, fp, h1, h2]⟩)
    · exact Or.inr (Or.inr ⟨lt_of_not_ge h2, by simp [qMatch, fp, h1, h2]⟩)

theorem qMatch_at_b : qMatch true 2 (1019 / 2000 : ℝ) := by
  classical
  have hb1 : ¬ ((1019 / 2000 : ℝ) < 19 / 100) := not_lt.mpr a_le_b
  have hnum : (2000 : ℝ) * (1019 / 2000) - 380 = 639 := by
    rw [mul_div_cancel₀ _ (by exact_mod_cast (by decide : (2000 : ℕ) ≠ 0)), sub_eq_iff_eq_add]
    exact_mod_cast (by decide : 1019 = 639 + 380)
  simp only [qMatch, fp, ↓reduceIte, hb1, le_refl, hnum]
  rw [div_eq_one_iff_eq (by exact_mod_cast (by decide : (408321 : ℕ) ≠ 0))]
  exact_mod_cast (by decide : 639 ^ 2 = 408321)

theorem mul_bound_lo (t : ℝ) (ha : (19 : ℝ) / 100 ≤ t) : 0 ≤ 2000 * t - 380 := by
  have h0 : (380 : ℝ) ≤ 2000 * t := by
    have hmul := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg 2000)
    rw [Nat.cast_ofNat] at hmul
    have heq : (2000 : ℝ) * (19 / 100) = 380 := by
      rw [mul_div_assoc', div_eq_iff (by exact_mod_cast (by decide : (100 : ℕ) ≠ 0))]
      exact_mod_cast (by decide : 2000 * 19 = 380 * 100)
    exact heq ▸ hmul
  exact sub_nonneg.mpr h0

theorem mul_2000_le (t : ℝ) (hb : t ≤ (1019 : ℝ) / 2000) : 2000 * t ≤ 1019 := by
  have hmul := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg 2000)
  rw [Nat.cast_ofNat] at hmul
  rwa [mul_div_cancel₀ _ (by exact_mod_cast (by decide : (2000 : ℕ) ≠ 0))] at hmul

theorem mul_bound_hi (t : ℝ) (hb : t ≤ (1019 : ℝ) / 2000) : 2000 * t - 380 ≤ 639 := by
  have h0 := mul_2000_le t hb
  have heq : (1019 : ℝ) - 380 = 639 := by
    rw [sub_eq_iff_eq_add]; exact_mod_cast (by decide : 1019 = 639 + 380)
  exact heq ▸ sub_le_sub_right h0 380

theorem fp_bounds (s : Bool) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ fp s t ∧ fp s t ≤ 1 := by
  cases s with
  | false => simp [fp, h0, h1]
  | true =>
    classical
    by_cases ha : t < 19 / 100
    · simp [fp, ha]
    · by_cases hb : t ≤ 1019 / 2000
      · simp only [fp, ↓reduceIte, ha, hb]
        have hd : (0 : ℝ) < 408321 := Nat.cast_pos.mpr (by decide)
        refine ⟨div_nonneg (sq_nonneg _) (le_of_lt hd), (div_le_one hd).mpr ?_⟩
        have hlo := mul_bound_lo t (le_of_not_gt ha)
        have hhi := mul_bound_hi t hb
        have hsq := pow_le_pow_left₀ hlo hhi 2
        have heq : (639 : ℝ) ^ 2 = 408321 := by exact_mod_cast (by decide : 639 ^ 2 = 408321)
        exact hsq.trans_eq heq
      · simp [fp, ha, hb]

theorem qScale_pos (s : Bool) (seg : Fin 3) : (0 : ℝ) < (qScale s seg : ℝ) := by
  have h : 0 < qScale s seg := by revert s seg; decide
  exact Int.cast_pos.mpr h

def vVal (x y z : ℝ) : Fin 3 → ℝ | 0 => x | 1 => y | 2 => z

theorem qMatch_eq (s : Bool) (seg : Fin 3) (x y z : ℝ) (v : Fin 3)
    (hm : qMatch s seg (vVal x y z v)) :
    (qScale s seg : ℝ) * fp s (vVal x y z v) = evalExpr3 x y z (qExpr s seg v) := by
  cases s with
  | false =>
    simp only [qScale, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul,
      fp, qExpr]
    rcases fin3_cases v with rfl | rfl | rfl <;> rfl
  | true =>
    simp only [qMatch, ↓reduceIte] at hm
    rcases fin3_cases seg with rfl | rfl | rfl
    · simp [qScale, qExpr, hm, evalExpr3]
    · simp only [qScale, Bool.true_and, beq_self_eq_true, ↓reduceIte, qExpr, sqE, evalExpr3,
        Int.cast_ofNat]
      rw [hm, mul_div_cancel₀ _ (by exact_mod_cast (by decide : (408321 : ℕ) ≠ 0))]
      rcases fin3_cases v with rfl | rfl | rfl <;>
        simp only [vVal, sq, evalExpr3]
    · simp [qScale, qExpr, hm, evalExpr3]

theorem lExpr_eq (s : Bool) (x y z : ℝ) (v : Fin 3) :
    evalExpr3 x y z (lExpr s v) = lR s (vVal x y z v) := by
  cases s <;> rcases fin3_cases v with rfl | rfl | rfl <;> simp [lExpr, lR, vVal, evalExpr3]

theorem edgeGapExpr_eq (s0 s1 s2 : Bool) (seg0 seg1 seg2 : Fin 3) (x y z : ℝ)
    (hm0 : qMatch s0 seg0 x) (hm1 : qMatch s1 seg1 y) (hm2 : qMatch s2 seg2 z)
    (e e1 e2 : Fin 3) :
    let se := match e with | 0 => s0 | 1 => s1 | 2 => s2
    let sA := match e1 with | 0 => s0 | 1 => s1 | 2 => s2
    let sB := match e2 with | 0 => s0 | 1 => s1 | 2 => s2
    let gE := match e with | 0 => seg0 | 1 => seg1 | 2 => seg2
    let gA := match e1 with | 0 => seg0 | 1 => seg1 | 2 => seg2
    let gB := match e2 with | 0 => seg0 | 1 => seg1 | 2 => seg2
    evalExpr3 x y z (edgeGapExpr s0 s1 s2 seg0 seg1 seg2 e e1 e2) =
      (50 : ℝ) * (qScale se gE : ℝ) * (qScale sA gA : ℝ) * (qScale sB gB : ℝ) *
        edgeGapR se sA sB (vVal x y z e) (vVal x y z e1) (vVal x y z e2) := by
  dsimp only [edgeGapExpr]
  set se := match e with | 0 => s0 | 1 => s1 | 2 => s2
  set sA := match e1 with | 0 => s0 | 1 => s1 | 2 => s2
  set sB := match e2 with | 0 => s0 | 1 => s1 | 2 => s2
  set gE := match e with | 0 => seg0 | 1 => seg1 | 2 => seg2
  set gA := match e1 with | 0 => seg0 | 1 => seg1 | 2 => seg2
  set gB := match e2 with | 0 => seg0 | 1 => seg1 | 2 => seg2
  have mA : qMatch sA gA (vVal x y z e1) := by
    rcases fin3_cases e1 with rfl | rfl | rfl <;> assumption
  have mB : qMatch sB gB (vVal x y z e2) := by
    rcases fin3_cases e2 with rfl | rfl | rfl <;> assumption
  have eqA := qMatch_eq sA gA x y z e1 mA
  have eqB := qMatch_eq sB gB x y z e2 mB
  set Q1 := (qScale sA gA : ℝ)
  set Q2 := (qScale sB gB : ℝ)
  set Qe := (qScale se gE : ℝ)
  have hQ1 : Q1 ≠ 0 := ne_of_gt (qScale_pos sA gA)
  have hQ2 : Q2 ≠ 0 := ne_of_gt (qScale_pos sB gB)
  have hq1 : fp sA (vVal x y z e1) = evalExpr3 x y z (qExpr sA gA e1) / Q1 :=
    eq_div_of_mul_eq hQ1 (by rw [mul_comm]; exact eqA)
  have hq2 : fp sB (vVal x y z e2) = evalExpr3 x y z (qExpr sB gB e2) / Q2 :=
    eq_div_of_mul_eq hQ2 (by rw [mul_comm]; exact eqB)
  set E1 := evalExpr3 x y z (qExpr sA gA e1)
  set E2 := evalExpr3 x y z (qExpr sB gB e2)
  set LE := evalExpr3 x y z (lExpr se e)
  have hLE : lR se (vVal x y z e) = LE := (lExpr_eq se x y z e).symm
  dsimp only [evalExpr3, edgeGapR]
  rw [hLE, hq1, hq2]
  simp only [Int.cast_mul, Int.cast_ofNat]
  have h50 : (50 : ℝ) * (103 / 50 : ℝ) = 103 := by
    rw [mul_div_cancel₀ _ (by exact_mod_cast (by decide : (50 : ℕ) ≠ 0))]
  have hProd1 : Q1 * Q2 * (1 - (E1 / Q1) * (E2 / Q2)) = Q1 * Q2 - E1 * E2 := by
    rw [mul_sub, mul_one, mul_comm (E1 / Q1) (E2 / Q2)]
    rw [div_mul_div_comm, mul_comm Q2 Q1]
    have hmul : Q1 * Q2 ≠ 0 := mul_ne_zero hQ1 hQ2
    rw [mul_div_cancel₀ _ hmul, mul_comm E2 E1]
  have hLpart : (50 * Qe * Q1 * Q2) * ((103 / 50 : ℝ) * (1 - (E1 / Q1) * (E2 / Q2)) * LE) =
      103 * Qe * ((Q1 * Q2 - E1 * E2) * LE) := by
    calc (50 * Qe * Q1 * Q2) * ((103 / 50 : ℝ) * (1 - (E1 / Q1) * (E2 / Q2)) * LE)
        = Qe * ((50 * (103 / 50 : ℝ)) * (Q1 * Q2 * (1 - (E1 / Q1) * (E2 / Q2)) * LE)) := by
          ac_rfl
      _ = Qe * (103 * ((Q1 * Q2 - E1 * E2) * LE)) := by rw [h50, hProd1]
      _ = 103 * Qe * ((Q1 * Q2 - E1 * E2) * LE) := by ac_rfl
  have hO1 : Q1 * (1 - E1 / Q1) = Q1 - E1 := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hQ1]
  have hO2 : Q2 * (1 - E2 / Q2) = Q2 - E2 := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hQ2]
  have hcA : Q1 * Q2 * ((E1 / Q1) * (1 - E2 / Q2)) = E1 * (Q2 - E2) := by
    calc Q1 * Q2 * ((E1 / Q1) * (1 - E2 / Q2))
        = (Q1 * (E1 / Q1)) * (Q2 * (1 - E2 / Q2)) := by ac_rfl
      _ = E1 * (Q2 - E2) := by rw [mul_div_cancel₀ _ hQ1, hO2]
  have hcB : Q1 * Q2 * ((1 - E1 / Q1) * (E2 / Q2)) = (Q1 - E1) * E2 := by
    calc Q1 * Q2 * ((1 - E1 / Q1) * (E2 / Q2))
        = (Q1 * (1 - E1 / Q1)) * (Q2 * (E2 / Q2)) := by ac_rfl
      _ = (Q1 - E1) * E2 := by rw [hO1, mul_div_cancel₀ _ hQ2]
  have hcF : Q1 * Q2 * ((1 - E1 / Q1) * (1 - E2 / Q2)) = (Q1 - E1) * (Q2 - E2) := by
    calc Q1 * Q2 * ((1 - E1 / Q1) * (1 - E2 / Q2))
        = (Q1 * (1 - E1 / Q1)) * (Q2 * (1 - E2 / Q2)) := by ac_rfl
      _ = (Q1 - E1) * (Q2 - E2) := by rw [hO1, hO2]
  rw [mul_sub, hLpart]
  obtain hse | hse : se = false ∨ se = true := by cases se <;> simp
  · have hR : (50 * Qe * Q1 * Q2) * ((1 - E1 / Q1) * (1 - E2 / Q2)) =
        50 * Qe * ((Q1 - E1) * (Q2 - E2)) := by
      rw [← hcF]; ac_rfl
    dsimp only [Q1, Q2, Qe, E1, E2, LE, se] at hR ⊢
    dsimp only [se] at hse
    simp only [hse, Bool.false_eq_true, ↓reduceIte, evalExpr3] at hR ⊢
    rw [hR]
  · have hR : (50 * Qe * Q1 * Q2) * ((E1 / Q1) * (1 - E2 / Q2) + (1 - E1 / Q1) * (E2 / Q2)) =
        50 * Qe * (E1 * (Q2 - E2) + (Q1 - E1) * E2) := by
      calc (50 * Qe * Q1 * Q2) * ((E1 / Q1) * (1 - E2 / Q2) + (1 - E1 / Q1) * (E2 / Q2))
          = 50 * Qe * ((Q1 * Q2) * ((E1 / Q1) * (1 - E2 / Q2) + (1 - E1 / Q1) * (E2 / Q2))) := by
            ac_rfl
        _ = 50 * Qe * (Q1 * Q2 * ((E1 / Q1) * (1 - E2 / Q2)) +
              Q1 * Q2 * ((1 - E1 / Q1) * (E2 / Q2))) := by
            rw [mul_add (Q1 * Q2)]
        _ = 50 * Qe * (E1 * (Q2 - E2) + (Q1 - E1) * E2) := by rw [hcA, hcB]
    dsimp only [Q1, Q2, Qe, E1, E2, LE, se] at hR ⊢
    dsimp only [se] at hse
    simp only [hse, ↓reduceIte, evalExpr3] at hR ⊢
    rw [hR]

theorem triGapExpr_eq (s0 s1 s2 : Bool) (seg0 seg1 seg2 : Fin 3) (x y z : ℝ)
    (hm0 : qMatch s0 seg0 x) (hm1 : qMatch s1 seg1 y) (hm2 : qMatch s2 seg2 z) :
    evalExpr3 x y z (triGapExpr s0 s1 s2 seg0 seg1 seg2) =
      (50 : ℝ) * (qScale s0 seg0 : ℝ) * (qScale s1 seg1 : ℝ) * (qScale s2 seg2 : ℝ) *
        triGapR s0 s1 s2 x y z := by
  have h0 := edgeGapExpr_eq s0 s1 s2 seg0 seg1 seg2 x y z hm0 hm1 hm2 0 1 2
  have h1 := edgeGapExpr_eq s0 s1 s2 seg0 seg1 seg2 x y z hm0 hm1 hm2 1 0 2
  have h2 := edgeGapExpr_eq s0 s1 s2 seg0 seg1 seg2 x y z hm0 hm1 hm2 2 0 1
  dsimp only [vVal] at h0 h1 h2
  dsimp only [triGapExpr, evalExpr3, triGapR]
  rw [h0, h1, h2]
  have hf1 : (50 : ℝ) * (qScale s1 seg1 : ℝ) * (qScale s0 seg0 : ℝ) * (qScale s2 seg2 : ℝ) =
      (50 : ℝ) * (qScale s0 seg0 : ℝ) * (qScale s1 seg1 : ℝ) * (qScale s2 seg2 : ℝ) := by ac_rfl
  have hf2 : (50 : ℝ) * (qScale s2 seg2 : ℝ) * (qScale s0 seg0 : ℝ) * (qScale s1 seg1 : ℝ) =
      (50 : ℝ) * (qScale s0 seg0 : ℝ) * (qScale s1 seg1 : ℝ) * (qScale s2 seg2 : ℝ) := by ac_rfl
  rw [hf1, hf2, ← mul_add, ← mul_add]

theorem triGapR_of_h (s0 s1 s2 : Bool) (seg0 seg1 seg2 : Fin 3) (h : H3)
    (heq : (trimD3 (exprToD3 (triGapExpr s0 s1 s2 seg0 seg1 seg2)) ==
      trimD3 (exprToD3 (hToExpr3 h))) = true)
    (x y z : ℝ) (hm0 : qMatch s0 seg0 x) (hm1 : qMatch s1 seg1 y) (hm2 : qMatch s2 seg2 z)
    (hnn : 0 ≤ evalRealH3 x y z h) : 0 ≤ triGapR s0 s1 s2 x y z := by
  have he := expr3_eq_of_decide _ _ heq x y z
  rw [triGapExpr_eq s0 s1 s2 seg0 seg1 seg2 x y z hm0 hm1 hm2, evalExpr3_hToExpr3] at he
  have hpos : (0 : ℝ) <
      50 * (qScale s0 seg0 : ℝ) * (qScale s1 seg1 : ℝ) * (qScale s2 seg2 : ℝ) :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (by decide))
      (qScale_pos s0 seg0)) (qScale_pos s1 seg1)) (qScale_pos s2 seg2)
  exact nonneg_of_mul_nonneg_right (he ▸ hnn) hpos

theorem ppm_step (seg0 seg1 : Fin 3) (hB : H3)
    (hlin : (trimD3 (exprToD3 (triGapExpr true true false seg0 seg1 0)) ==
      trimD3 (exprToD3 (.add (substZ 0 (triGapExpr true true false seg0 seg1 0))
        (.mul (.var 2) (.sub (substZ 1 (triGapExpr true true false seg0 seg1 0))
          (substZ 0 (triGapExpr true true false seg0 seg1 0))))))) = true)
    (heqB : (trimD3 (exprToD3 (.sub (substZ 0 (triGapExpr true true false seg0 seg1 0))
      (substZ 1 (triGapExpr true true false seg0 seg1 0)))) ==
      trimD3 (exprToD3 (hToExpr3 hB))) = true)
    (x y z zMax : ℝ) (hm0 : qMatch true seg0 x) (hm1 : qMatch true seg1 y)
    (hle : z ≤ zMax) (hBnn : 0 ≤ evalRealH3 x y 0 hB)
    (hMax : 0 ≤ evalExpr3 x y zMax (triGapExpr true true false seg0 seg1 0)) :
    0 ≤ triGapR true true false x y z := by
  have hpos : (0 : ℝ) <
      50 * (qScale true seg0 : ℝ) * (qScale true seg1 : ℝ) * (qScale false 0 : ℝ) :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (by decide))
      (qScale_pos true seg0)) (qScale_pos true seg1)) (qScale_pos false 0)
  have hE : ∀ t : ℝ, evalExpr3 x y t (triGapExpr true true false seg0 seg1 0) =
      evalExpr3 x y 0 (triGapExpr true true false seg0 seg1 0) +
        t * (evalExpr3 x y 1 (triGapExpr true true false seg0 seg1 0) -
          evalExpr3 x y 0 (triGapExpr true true false seg0 seg1 0)) := by
    intro t
    have hl := expr3_eq_of_decide _ _ hlin x y t
    dsimp only [evalExpr3] at hl
    rw [evalExpr3_substZ, evalExpr3_substZ] at hl
    simp only [Int.cast_zero, Int.cast_one] at hl
    exact hl
  have hnegB : evalExpr3 x y 0 (triGapExpr true true false seg0 seg1 0) -
      evalExpr3 x y 1 (triGapExpr true true false seg0 seg1 0) = evalRealH3 x y 0 hB := by
    have hb := expr3_eq_of_decide _ _ heqB x y 0
    dsimp only [evalExpr3] at hb
    rw [evalExpr3_substZ, evalExpr3_substZ, evalExpr3_hToExpr3] at hb
    simp only [Int.cast_zero, Int.cast_one] at hb
    exact hb
  have hid : evalExpr3 x y z (triGapExpr true true false seg0 seg1 0) =
      evalExpr3 x y zMax (triGapExpr true true false seg0 seg1 0) +
        (zMax - z) * evalRealH3 x y 0 hB := by
    rw [hE z, hE zMax, ← hnegB]
    set A := evalExpr3 x y 0 (triGapExpr true true false seg0 seg1 0)
    set B := evalExpr3 x y 1 (triGapExpr true true false seg0 seg1 0)
    rw [← neg_sub B A, mul_neg, ← neg_mul, add_assoc A, ← add_mul,
      sub_eq_add_neg zMax z, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  have hnnE : 0 ≤ evalExpr3 x y z (triGapExpr true true false seg0 seg1 0) := by
    rw [hid]
    exact add_nonneg hMax (mul_nonneg (sub_nonneg.mpr hle) hBnn)
  rw [triGapExpr_eq true true false seg0 seg1 0 x y z hm0 hm1 trivial] at hnnE
  exact nonneg_of_mul_nonneg_right hnnE hpos

theorem ht_mul (k Q M : Int) (h : k = Q * M) (t : ℝ) :
    (k : ℝ) * t = (Q : ℝ) * ((M : ℝ) * t) := by
  rw [h, Int.cast_mul, mul_assoc]

theorem ht_add (k Q M : Int) (h : k = Q * M) (x y : ℝ) :
    (k : ℝ) * x + (k : ℝ) * y = (Q : ℝ) * ((M : ℝ) * (x + y)) := by
  rw [h, Int.cast_mul, mul_add, mul_assoc, mul_assoc, ← mul_add (Q : ℝ)]

theorem ht_sub (k Q M : Int) (h : k = Q * M) (y z : ℝ) :
    -(k : ℝ) * y + (k : ℝ) * z = (Q : ℝ) * ((M : ℝ) * (z - y)) := by
  rw [h, Int.cast_mul, neg_mul, mul_assoc (Q : ℝ) (M : ℝ) y,
    mul_assoc (Q : ℝ) (M : ℝ) z, add_comm, ← sub_eq_add_neg,
    ← mul_sub (Q : ℝ), ← mul_sub (M : ℝ)]

theorem ht_b (k Q : Int) (h : k * 2000 = Q * 4000 * 1019) :
    (k : ℝ) = (Q : ℝ) * ((4000 : ℝ) * (1019 / 2000)) := by
  rw [mul_div_assoc' (4000 : ℝ) 1019 2000, mul_div_assoc' (Q : ℝ),
    ← mul_assoc (Q : ℝ), eq_div_iff (by exact_mod_cast (by decide : (2000 : ℕ) ≠ 0))]
  exact_mod_cast h

theorem evalLF_neg (x y z : ℝ) (f : LinForm) :
    evalLF x y z (-f.1, -f.2.1, -f.2.2.1, -f.2.2.2) = -evalLF x y z f := by
  simp only [evalLF, Int.cast_neg, neg_mul]
  rw [neg_add, neg_add, neg_add]

theorem evalLF_smul (k : Int) (x y z : ℝ) (f : LinForm) :
    evalLF x y z (k * f.1, k * f.2.1, k * f.2.2.1, k * f.2.2.2) =
      (k : ℝ) * evalLF x y z f := by
  simp only [evalLF, Int.cast_mul, mul_add, mul_assoc]

theorem lf_scale_nn (k : Int) (hk : 0 ≤ k) (f big : LinForm)
    (h : (k * f.1, k * f.2.1, k * f.2.2.1, k * f.2.2.2) = big)
    (x y z : ℝ) (hf : 0 ≤ evalLF x y z f) : 0 ≤ evalLF x y z big := by
  rw [← h, evalLF_smul]
  exact mul_nonneg (by exact_mod_cast hk) hf

theorem rat_add_nonneg (k m p q : Int) (hq : 0 < q) (hk : 0 ≤ k)
    (hchk : decide (0 ≤ k * p + q * m) = true) (r : ℝ) (hr : (p : ℝ) / q ≤ r) :
    0 ≤ (k : ℝ) * r + (m : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hkp : 0 ≤ (k * p + q * m : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hchk)
  have hdiv : (0 : ℝ) ≤ (k : ℝ) * ((p : ℝ) / q) + (m : ℝ) := by
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqR
    have heq : (k : ℝ) * ((p : ℝ) / q) + (m : ℝ) = ((k * p + q * m : ℝ)) / q := by
      rw [mul_div_assoc', add_div, mul_div_cancel_left₀ _ hq0]
    rw [heq]; exact div_nonneg hkp (le_of_lt hqR)
  have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact le_trans hdiv (add_le_add (mul_le_mul_of_nonneg_left hr hkR) le_rfl)

theorem rat_le_nonneg (k m p q : Int) (hq : 0 < q) (hk : k ≤ 0)
    (hchk : decide (0 ≤ k * p + q * m) = true) (r : ℝ) (hr : r ≤ (p : ℝ) / q) :
    0 ≤ (k : ℝ) * r + (m : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hkp : 0 ≤ (k * p + q * m : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hchk)
  have hdiv : (0 : ℝ) ≤ (k : ℝ) * ((p : ℝ) / q) + (m : ℝ) := by
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqR
    have heq : (k : ℝ) * ((p : ℝ) / q) + (m : ℝ) = ((k * p + q * m : ℝ)) / q := by
      rw [mul_div_assoc', add_div, mul_div_cancel_left₀ _ hq0]
    rw [heq]; exact div_nonneg hkp (le_of_lt hqR)
  have hnk : (0 : ℝ) ≤ (-k : Int) := by exact_mod_cast (Int.neg_nonneg.mpr hk)
  have hmul : (k : ℝ) * ((p : ℝ) / q) ≤ (k : ℝ) * r := by
    rw [← neg_le_neg_iff, ← neg_mul, ← neg_mul]
    exact mul_le_mul_of_nonneg_left hr (by simpa using hnk)
  exact le_trans hdiv (add_le_add hmul le_rfl)

theorem lf_x_ge (k m p q : Int) (hq : 0 < q) (hk : 0 ≤ k)
    (hc : decide (0 ≤ k * p + q * m) = true) (x y z : ℝ) (hx : (p : ℝ) / q ≤ x) :
    0 ≤ evalLF x y z (k, 0, 0, m) := by
  simpa [evalLF] using rat_add_nonneg k m p q hq hk hc x hx

theorem lf_x_le (k m p q : Int) (hq : 0 < q) (hk : k ≤ 0)
    (hc : decide (0 ≤ k * p + q * m) = true) (x y z : ℝ) (hx : x ≤ (p : ℝ) / q) :
    0 ≤ evalLF x y z (k, 0, 0, m) := by
  simpa [evalLF] using rat_le_nonneg k m p q hq hk hc x hx

theorem lf_y_ge (k m p q : Int) (hq : 0 < q) (hk : 0 ≤ k)
    (hc : decide (0 ≤ k * p + q * m) = true) (x y z : ℝ) (hy : (p : ℝ) / q ≤ y) :
    0 ≤ evalLF x y z (0, k, 0, m) := by
  simpa [evalLF] using rat_add_nonneg k m p q hq hk hc y hy

theorem lf_y_le (k m p q : Int) (hq : 0 < q) (hk : k ≤ 0)
    (hc : decide (0 ≤ k * p + q * m) = true) (x y z : ℝ) (hy : y ≤ (p : ℝ) / q) :
    0 ≤ evalLF x y z (0, k, 0, m) := by
  simpa [evalLF] using rat_le_nonneg k m p q hq hk hc y hy

theorem lf_z_ge (k m p q : Int) (hq : 0 < q) (hk : 0 ≤ k)
    (hc : decide (0 ≤ k * p + q * m) = true) (x y z : ℝ) (hz : (p : ℝ) / q ≤ z) :
    0 ≤ evalLF x y z (0, 0, k, m) := by
  simpa [evalLF] using rat_add_nonneg k m p q hq hk hc z hz

theorem lf_z_le (k m p q : Int) (hq : 0 < q) (hk : k ≤ 0)
    (hc : decide (0 ≤ k * p + q * m) = true) (x y z : ℝ) (hz : z ≤ (p : ℝ) / q) :
    0 ≤ evalLF x y z (0, 0, k, m) := by
  simpa [evalLF] using rat_le_nonneg k m p q hq hk hc z hz

theorem lf_diff_xy (k : Int) (hk : 0 ≤ k) (x y z : ℝ) (h : x ≤ y) :
    0 ≤ evalLF x y z (-k, k, 0, 0) := by
  have heq : evalLF x y z (-k, k, 0, 0) = (k : ℝ) * (y - x) := by
    simp only [evalLF, Int.cast_neg, Int.cast_zero, zero_mul, add_zero]
    rw [mul_sub, sub_eq_add_neg, neg_mul, add_comm]
  rw [heq]; exact mul_nonneg (by exact_mod_cast hk) (sub_nonneg.mpr h)

theorem lf_diff_yz (k : Int) (hk : 0 ≤ k) (x y z : ℝ) (h : y ≤ z) :
    0 ≤ evalLF x y z (0, -k, k, 0) := by
  have heq : evalLF x y z (0, -k, k, 0) = (k : ℝ) * (z - y) := by
    simp only [evalLF, Int.cast_neg, Int.cast_zero, zero_mul, zero_add, add_zero]
    rw [mul_sub, sub_eq_add_neg, neg_mul, add_comm]
  rw [heq]; exact mul_nonneg (by exact_mod_cast hk) (sub_nonneg.mpr h)

theorem lf_xy_sum_le (k m p q : Int) (hq : 0 < q) (hk : k ≤ 0)
    (hc : decide (0 ≤ k * p + q * m) = true) (x y z : ℝ) (h : x + y ≤ (p : ℝ) / q) :
    0 ≤ evalLF x y z (k, k, 0, m) := by
  have heq : evalLF x y z (k, k, 0, m) = (k : ℝ) * (x + y) + (m : ℝ) := by
    simp only [evalLF, Int.cast_zero, zero_mul, add_zero, mul_add]
  rw [heq]; exact rat_le_nonneg k m p q hq hk hc (x + y) h

theorem lf_xy_sum_ge (k m p q : Int) (hq : 0 < q) (hk : 0 ≤ k)
    (hc : decide (0 ≤ k * p + q * m) = true) (x y z : ℝ) (h : (p : ℝ) / q ≤ x + y) :
    0 ≤ evalLF x y z (k, k, 0, m) := by
  have heq : evalLF x y z (k, k, 0, m) = (k : ℝ) * (x + y) + (m : ℝ) := by
    simp only [evalLF, Int.cast_zero, zero_mul, add_zero, mul_add]
  rw [heq]; exact rat_add_nonneg k m p q hq hk hc (x + y) h

theorem lf_xy_ge_z (k : Int) (hk : 0 ≤ k) (x y z : ℝ) (h : z ≤ x + y) :
    0 ≤ evalLF x y z (k, k, -k, 0) := by
  have heq : evalLF x y z (k, k, -k, 0) = (k : ℝ) * (x + y - z) := by
    simp only [evalLF, Int.cast_neg, Int.cast_zero, add_zero]
    rw [mul_sub, mul_add, sub_eq_add_neg, add_assoc, neg_mul, ← add_assoc]
  rw [heq]; exact mul_nonneg (by exact_mod_cast hk) (sub_nonneg.mpr h)

theorem lf_zy_le (k m p q : Int) (hq : 0 < q) (hk : 0 ≤ k)
    (hc : decide (0 ≤ (-k) * p + q * m) = true) (x y z : ℝ) (h : z - y ≤ (p : ℝ) / q) :
    0 ≤ evalLF x y z (0, k, -k, m) := by
  have heq : evalLF x y z (0, k, -k, m) = ((-k : Int) : ℝ) * (z - y) + (m : ℝ) := by
    simp only [evalLF, Int.cast_neg, Int.cast_zero, zero_mul, zero_add, neg_mul]
    rw [mul_sub, sub_eq_add_neg, neg_add, neg_neg, add_comm (-(↑k * z)), add_assoc]
  rw [heq]
  exact rat_le_nonneg (-k) m p q hq (Int.neg_nonpos_of_nonneg hk) hc (z - y) h

theorem lf_two_y_ge_z (x y z : ℝ) (hxy : x ≤ y) (hxz : z ≤ x + y) :
    0 ≤ evalLF (z - y) y z (0, 200, -100, 0) := by
  have h1 : 0 ≤ y - x + (x + y - z) := add_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxz)
  have heq : evalLF (z - y) y z (0, 200, -100, 0) = (100 : ℝ) * (y - x + (x + y - z)) := by
    simp only [evalLF, Int.cast_zero, zero_mul, zero_add, add_zero, Int.cast_neg, Int.cast_ofNat,
      neg_mul]
    rw [mul_add (100 : ℝ), mul_sub, mul_sub, mul_add, ← add_sub_assoc, ← add_assoc,
      sub_add_cancel,
      show (200 : ℝ) = 100 + 100 from by exact_mod_cast (by decide : 200 = 100 + 100),
      add_mul, sub_eq_add_neg]
  rw [heq]; exact mul_nonneg (Nat.cast_nonneg 100) h1

theorem pairGapR_nonneg (s : Bool) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ pairGapR s t := by
  dsimp only [pairGapR]
  cases s with
  | false =>
    simp only [lR, pBad, fp, Bool.false_eq_true, ite_false]
    have h50 : (50 : ℝ) ≠ 0 := by exact_mod_cast (by decide : (50 : ℕ) ≠ 0)
    have h53 : (103 / 50 : ℝ) - 1 = 53 / 50 := by
      rw [sub_eq_iff_eq_add, div_add_one h50, add_comm (53 : ℝ) 50]
      congr 1; exact_mod_cast (by decide : 50 + 53 = 103)
    rw [← sub_one_mul (103 / 50 : ℝ) (1 - t), h53]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg 53) (Nat.cast_nonneg 50)) (sub_nonneg.mpr h1)
  | true =>
    rcases qMatch_pos_bound t with ⟨_, hm⟩ | ⟨⟨ha, hb⟩, hm⟩ | ⟨hb, hm⟩
    · dsimp only [qMatch] at hm; simp only [ite_true] at hm
      simp only [lR, pBad, hm, ite_true, sub_zero]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg 103) (Nat.cast_nonneg 50)) h0
    · dsimp only [qMatch] at hm; simp only [ite_true] at hm
      simp only [lR, pBad, hm, ite_true]
      have hpos : (0 : ℝ) < (50 : ℝ) * 408321 :=
        mul_pos (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
      have he := expr3_eq_of_decide _ _ eq_pair t 0 0
      rw [evalExpr3_hToExpr3] at he
      have hE : evalExpr3 t 0 0 e_pair = (50 : ℝ) * 408321 *
          ((103 / 50 : ℝ) * t - (2000 * t - 380) ^ 2 / 408321) := by
        dsimp only [e_pair, sqE, evalExpr3]
        simp only [Int.cast_mul, Int.cast_ofNat]
        have h50 : (50 : ℝ) ≠ 0 := by exact_mod_cast (by decide : (50 : ℕ) ≠ 0)
        have h4 : (408321 : ℝ) ≠ 0 := by exact_mod_cast (by decide : (408321 : ℕ) ≠ 0)
        have ht1 : (50 : ℝ) * 408321 * ((103 / 50 : ℝ) * t) = 103 * 408321 * t := by
          rw [← mul_assoc, mul_right_comm (50 : ℝ) 408321 (103 / 50), mul_div_cancel₀ _ h50]
        have ht2 : (50 : ℝ) * 408321 * ((2000 * t - 380) ^ 2 / 408321) =
            50 * ((2000 * t - 380) * (2000 * t - 380)) := by
          rw [mul_assoc, mul_div_cancel₀ _ h4, sq]
        rw [mul_sub ((50 : ℝ) * 408321), ht1, ht2]
      have htree : 0 ≤ evalRealH3 t 0 0 h_pair := by
        have h639 : (0 : ℝ) < 639 := Nat.cast_pos.mpr (by decide)
        let w0 := (1019 - 2000 * t) / 639
        let w1 := (2000 * t - 380) / 639
        have hw0 : 0 ≤ w0 := div_nonneg (sub_nonneg.mpr (mul_2000_le t hb)) (le_of_lt h639)
        have hw1 : 0 ≤ w1 := div_nonneg (mul_bound_lo t ha) (le_of_lt h639)
        have hsum : w0 + w1 + 0 = 1 := by
          rw [add_zero, ← add_div, div_eq_one_iff_eq (ne_of_gt h639)]
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-(2000 * t)),
            neg_add_cancel, zero_add, ← sub_eq_add_neg, sub_eq_iff_eq_add]
          exact_mod_cast (by decide : 1019 = 639 + 380)
        have hx : (2000 : ℝ) * t = (380 : Int) * w0 + (1019 : Int) * w1 + (380 : Int) * 0 := by
          have h1019 : (1019 : ℝ) = 380 + 639 := by exact_mod_cast (by decide : 1019 = 380 + 639)
          have h639eq : (1019 : ℝ) - 380 = 639 :=
            sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h1019)
          rw [Int.cast_ofNat, Int.cast_ofNat]
          simp only [w0, w1, mul_zero, add_zero]
          rw [mul_div_assoc' 380, mul_div_assoc' 1019, ← add_div, eq_div_iff (ne_of_gt h639),
            mul_comm (2000 * t) 639, mul_sub, mul_sub, mul_comm (1019 : ℝ) 380]
          simp only [sub_eq_add_neg]
          rw [add_assoc (380 * 1019),
            add_left_comm (-(380 * (2000 * t))),
            add_comm (-(380 * (2000 * t))),
            add_left_comm (1019 * (2000 * t)) (-(380 * 1019)),
            ← add_assoc (380 * 1019), add_neg_cancel, zero_add, ← sub_eq_add_neg,
            ← sub_mul, h639eq]
        exact checkTree3_sound 2 h_pair ok_pair .leaf (380, 1019, 380) (0, 0, 0) (0, 0, 0)
          2000 (Nat.cast_pos.mpr (by decide)) w0 w1 0 t 0 0 hw0 hw1 le_rfl hsum hx
          (by simp) (by simp) nn_pair
      rw [← he, hE] at htree
      exact nonneg_of_mul_nonneg_right htree hpos
    · dsimp only [qMatch] at hm; simp only [ite_true] at hm
      simp only [lR, pBad, hm, ite_true]
      have hr := rat_add_nonneg 103 (-50) 1019 2000 (by decide) (by decide) (by decide) t
        (le_of_lt hb)
      have h50 : (0 : ℝ) < 50 := Nat.cast_pos.mpr (by decide)
      have heq : (103 / 50 : ℝ) * t - 1 = ((103 : ℝ) * t + ((-50 : Int) : ℝ)) / 50 := by
        rw [sub_eq_add_neg, add_div, ← div_mul_eq_mul_div,
          Int.cast_neg, Int.cast_ofNat, neg_div, div_self (ne_of_gt h50)]
      rw [heq]; exact div_nonneg hr (le_of_lt h50)

theorem triGapR_fff (x y z : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz1 : z ≤ 1) :
    0 ≤ triGapR false false false x y z := by
  refine triGapR_of_h false false false 0 0 0 h_mmm eq_mmm x y z trivial trivial trivial ?_
  refine evalHD4_linForm 3 h_mmm ok_mmm 1 1 (Nat.cast_pos.mpr (by decide))
    (Nat.cast_pos.mpr (by decide))
    (0, 0, 0, 1) (0, 0, 1, 1) (0, 1, 1, 1) _ _ _ _ inv_mmm nn_mmm x y z ?_ ?_ ?_ ?_
  · exact lf_z_le (-1) 1 1 1 (by decide) (by decide) (by decide) x y z (by simpa using hz1)
  · exact lf_diff_yz 1 (by decide) x y z hyz
  · exact lf_diff_xy 1 (by decide) x y z hxy
  · simpa [evalLF] using hx0

theorem pmm_seg (seg : Fin 3) (h : H3) (okh : okH (if seg == 1 then 4 else 3) h = true)
    (heq : (trimD3 (exprToD3 (triGapExpr true false false seg 0 0)) ==
      trimD3 (exprToD3 (hToExpr3 h))) = true)
    (Q M : Int) (hQ : 0 < (Q : ℝ)) (hM : 0 < (M : ℝ))
    (dY dZ f0_0 f2_0 f3_0 f0_1 f3_1 f0_2 f2_2 f3_2 : LinForm)
    (v0x v0y v0z v1x v1y v1z v2x v2y v2z : Int × Int × Int × Int)
    (hi0 : checkInv4 Q M v0x v0y v0z f0_0 f2_0 dY f3_0 = true)
    (hn0 : nnD4 (evalHD4 v0x v0y v0z M h) = true)
    (hi1 : checkInv4 Q M v1x v1y v1z f0_1 dZ (-dY.1, -dY.2.1, -dY.2.2.1, -dY.2.2.2) f3_1 = true)
    (hn1 : nnD4 (evalHD4 v1x v1y v1z M h) = true)
    (hi2 : checkInv4 Q M v2x v2y v2z f0_2 (-dZ.1, -dZ.2.1, -dZ.2.2.1, -dZ.2.2.2) f2_2 f3_2 = true)
    (hn2 : nnD4 (evalHD4 v2x v2y v2z M h) = true)
    (x y z : ℝ) (hm0 : qMatch true seg x)
    (hf00 : 0 ≤ evalLF x y z f0_0) (hf20 : 0 ≤ evalLF x y z f2_0) (hf30 : 0 ≤ evalLF x y z f3_0)
    (hf01 : 0 ≤ evalLF x y z f0_1) (hf31 : 0 ≤ evalLF x y z f3_1)
    (hf02 : 0 ≤ evalLF x y z f0_2) (hf22 : 0 ≤ evalLF x y z f2_2) (hf32 : 0 ≤ evalLF x y z f3_2) :
    0 ≤ triGapR true false false x y z := by
  refine triGapR_of_h true false false seg 0 0 h heq x y z hm0 trivial trivial ?_
  rcases le_total 0 (evalLF x y z dY) with hY | hY
  · exact evalHD4_linForm _ h okh Q M hQ hM v0x v0y v0z _ _ _ _ hi0 hn0 x y z hf00 hf20 hY hf30
  · rcases le_total 0 (evalLF x y z dZ) with hZ | hZ
    · have hYn : 0 ≤ evalLF x y z (-dY.1, -dY.2.1, -dY.2.2.1, -dY.2.2.2) := by
        rw [evalLF_neg]; exact neg_nonneg.mpr hY
      exact evalHD4_linForm _ h okh Q M hQ hM v1x v1y v1z _ _ _ _ hi1 hn1 x y z hf01 hZ hYn hf31
    · have hZn : 0 ≤ evalLF x y z (-dZ.1, -dZ.2.1, -dZ.2.2.1, -dZ.2.2.2) := by
        rw [evalLF_neg]; exact neg_nonneg.mpr hZ
      exact evalHD4_linForm _ h okh Q M hQ hM v2x v2y v2z _ _ _ _ hi2 hn2 x y z hf02 hZn hf22 hf32

theorem triGapR_tff (x y z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hyz : y ≤ z)
    (hz1 : z ≤ 1) : 0 ≤ triGapR true false false x y z := by
  rcases qMatch_pos_bound x with ⟨hxa, hm⟩ | ⟨⟨hax, hxb⟩, hm⟩ | ⟨hbx, hm⟩
  · exact pmm_seg 0 h_pmm_0 ok_pmm_0 eq_pmm_0 19 100
      (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
      (-100, 19, 0, 0) (-100, 0, 19, 0)
      (0, 0, -19, 19) (0, -19, 19, 0) (100, 0, 0, 0)
      (0, 0, -19, 19) (0, 19, 0, 0)
      (-100, 0, 0, 19) (0, -19, 19, 0) (0, 19, 0, 0)
      _ _ _ _ _ _ _ _ _ inv_pmm_0_0 nn_pmm_0_0 inv_pmm_0_1 nn_pmm_0_1 inv_pmm_0_2 nn_pmm_0_2
      x y z hm
      (lf_z_le (-19) 19 1 1 (by decide) (by decide) (by decide) x y z (by simpa using hz1))
      (lf_diff_yz 19 (by decide) x y z hyz)
      (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 100) hx0)
      (lf_z_le (-19) 19 1 1 (by decide) (by decide) (by decide) x y z (by simpa using hz1))
      (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 19) hy0)
      (lf_x_le (-100) 19 19 100 (by decide) (by decide) (by decide) x y z (le_of_lt hxa))
      (lf_diff_yz 19 (by decide) x y z hyz)
      (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 19) hy0)
  · exact pmm_seg 1 h_pmm_1 ok_pmm_1 eq_pmm_1 639 2000
      (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
      (-2000, 639, 0, 380) (-2000, 0, 639, 380)
      (0, 0, -639, 639) (0, -639, 639, 0) (2000, 0, 0, -380)
      (0, 0, -639, 639) (0, 639, 0, 0)
      (-2000, 0, 0, 1019) (0, -639, 639, 0) (0, 639, 0, 0)
      _ _ _ _ _ _ _ _ _ inv_pmm_1_0 nn_pmm_1_0 inv_pmm_1_1 nn_pmm_1_1 inv_pmm_1_2 nn_pmm_1_2
      x y z hm
      (lf_z_le (-639) 639 1 1 (by decide) (by decide) (by decide) x y z (by simpa using hz1))
      (lf_diff_yz 639 (by decide) x y z hyz)
      (lf_x_ge 2000 (-380) 19 100 (by decide) (by decide) (by decide) x y z hax)
      (lf_z_le (-639) 639 1 1 (by decide) (by decide) (by decide) x y z (by simpa using hz1))
      (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 639) hy0)
      (lf_x_le (-2000) 1019 1019 2000 (by decide) (by decide) (by decide) x y z hxb)
      (lf_diff_yz 639 (by decide) x y z hyz)
      (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 639) hy0)
  · exact pmm_seg 2 h_pmm_2 ok_pmm_2 eq_pmm_2 981 2000
      (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
      (-2000, 981, 0, 1019) (-2000, 0, 981, 1019)
      (0, 0, -981, 981) (0, -981, 981, 0) (2000, 0, 0, -1019)
      (0, 0, -981, 981) (0, 981, 0, 0)
      (-2000, 0, 0, 2000) (0, -981, 981, 0) (0, 981, 0, 0)
      _ _ _ _ _ _ _ _ _ inv_pmm_2_0 nn_pmm_2_0 inv_pmm_2_1 nn_pmm_2_1 inv_pmm_2_2 nn_pmm_2_2
      x y z hm
      (lf_z_le (-981) 981 1 1 (by decide) (by decide) (by decide) x y z (by simpa using hz1))
      (lf_diff_yz 981 (by decide) x y z hyz)
      (lf_x_ge 2000 (-1019) 1019 2000 (by decide) (by decide) (by decide) x y z (le_of_lt hbx))
      (lf_z_le (-981) 981 1 1 (by decide) (by decide) (by decide) x y z (by simpa using hz1))
      (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 981) hy0)
      (lf_x_le (-2000) 2000 1 1 (by decide) (by decide) (by decide) x y z (by simpa using hx1))
      (lf_diff_yz 981 (by decide) x y z hyz)
      (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 981) hy0)

theorem negB_split (d : Nat) (h : H3) (okh : okH d h = true) (Q M : Int)
    (hQ : 0 < (Q : ℝ)) (hM : 0 < (M : ℝ)) (diag : LinForm)
    (f0_0 f2_0 f0_1 f2_1 : LinForm)
    (v0x v0y v0z v1x v1y v1z : Int × Int × Int) (tx0 ty0 tz0 tx1 ty1 tz1 : LinForm)
    (t0 t1 : Tree3)
    (hi0 : checkInv3 Q v0x v0y v0z tx0 ty0 tz0 f0_0 diag f2_0 = true)
    (hc0 : checkTree3 v0x v0y v0z M h t0 = true)
    (hi1 : checkInv3 Q v1x v1y v1z tx1 ty1 tz1 f0_1
      (-diag.1, -diag.2.1, -diag.2.2.1, -diag.2.2.2) f2_1 = true)
    (hc1 : checkTree3 v1x v1y v1z M h t1 = true)
    (x y : ℝ)
    (htx0 : evalLF x y 0 tx0 = (Q : ℝ) * ((M : ℝ) * x))
    (hty0 : evalLF x y 0 ty0 = (Q : ℝ) * ((M : ℝ) * y))
    (htz0 : evalLF x y 0 tz0 = 0)
    (htx1 : evalLF x y 0 tx1 = (Q : ℝ) * ((M : ℝ) * x))
    (hty1 : evalLF x y 0 ty1 = (Q : ℝ) * ((M : ℝ) * y))
    (htz1 : evalLF x y 0 tz1 = 0)
    (h00 : 0 ≤ evalLF x y 0 f0_0) (h20 : 0 ≤ evalLF x y 0 f2_0)
    (h01 : 0 ≤ evalLF x y 0 f0_1) (h21 : 0 ≤ evalLF x y 0 f2_1) :
    0 ≤ evalRealH3 x y 0 h := by
  rcases le_total 0 (evalLF x y 0 diag) with hd | hd
  · exact checkTree3_linForm d h okh Q M hQ hM v0x v0y v0z tx0 ty0 tz0 _ _ _ t0 hi0 hc0
      x y 0 htx0 hty0 (by simpa using htz0) h00 hd h20
  · have hdn : 0 ≤ evalLF x y 0 (-diag.1, -diag.2.1, -diag.2.2.1, -diag.2.2.2) := by
      rw [evalLF_neg]; exact neg_nonneg.mpr hd
    exact checkTree3_linForm d h okh Q M hQ hM v1x v1y v1z tx1 ty1 tz1 _ _ _ t1 hi1 hc1
      x y 0 htx1 hty1 (by simpa using htz1) h01 hdn h21

theorem triGapR_ttf_ordered (x y z : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hz1 : z ≤ 1) (hzsum : z ≤ x + y) : 0 ≤ triGapR true true false x y z := by
  have hy0 : 0 ≤ y := hx0.trans hxy
  rcases qMatch_pos_bound x with ⟨hxa, hmx⟩ | ⟨⟨hax, hxb⟩, hmx⟩ | ⟨hbx, hmx⟩
  · rcases qMatch_pos_bound y with ⟨hya, hmy⟩ | ⟨⟨hay, hyb⟩, hmy⟩ | ⟨hby, hmy⟩
    · have hB := negB_split 0 h_negB_00 ok_negB_00 19 100
        (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
        (-100, 100, 0, 0) (0, -100, 0, 19) (100, 0, 0, 0) (-100, 0, 0, 19) (0, 100, 0, 0)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv_negB_00_0 nn_negB_00_0 inv_negB_00_1 nn_negB_00_1 x y
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (lf_y_le (-100) 19 19 100 (by decide) (by decide) (by decide) x y 0 (le_of_lt hya))
        (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 100) hx0)
        (lf_x_le (-100) 19 19 100 (by decide) (by decide) (by decide) x y 0 (le_of_lt hxa))
        (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 100) hy0)
      refine ppm_step 0 0 h_negB_00 lin_00 eq_negB_00 x y z (x + y) hmx hmy hzsum hB ?_
      rw [expr3_eq_of_decide _ _ eq_ppm_00, evalExpr3_hToExpr3]
      exact checkTree3_linForm 4 h_ppm_00 ok_ppm_00 19 100
        (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
        _ _ _ _ _ _ _ _ _ .leaf inv_ppm_00_A0 nn_ppm_00_A0 x y (x + y)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
        (by simp [evalLF]; exact ht_add _ _ _ (by decide) x y)
        (lf_y_le (-100) 19 19 100 (by decide) (by decide) (by decide) x y (x + y) (le_of_lt hya))
        (lf_diff_xy 100 (by decide) x y (x + y) hxy)
        (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 100) hx0)
    · have hB := negB_split 3 h_negB_01 ok_negB_01 12141 2000
        (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
        (-63900, 38000, 0, -7220) (0, -38000, 0, 19361) (63900, 0, 0, 0)
        (-63900, 0, 0, 12141) (0, 38000, 0, -7220)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv_negB_01_0 nn_negB_01_0 inv_negB_01_1 nn_negB_01_1 x y
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (lf_y_le (-38000) 19361 1019 2000 (by decide) (by decide) (by decide) x y 0 hyb)
        (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 63900) hx0)
        (lf_x_le (-63900) 12141 19 100 (by decide) (by decide) (by decide) x y 0 (le_of_lt hxa))
        (lf_y_ge 38000 (-7220) 19 100 (by decide) (by decide) (by decide) x y 0 hay)
      refine ppm_step 0 1 h_negB_01 lin_01 eq_negB_01 x y z (x + y) hmx hmy hzsum hB ?_
      rw [expr3_eq_of_decide _ _ eq_ppm_01, evalExpr3_hToExpr3]
      rcases le_total 0 (evalLF x y (x + y) (-63900, 38000, 0, -7220)) with hd | hd
      · exact checkTree3_linForm 4 h_ppm_01 ok_ppm_01 12141 2000
          (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
          _ _ _ _ _ _ _ _ _ .leaf inv_ppm_01_A0 nn_ppm_01_A0 x y (x + y)
          (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
          (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
          (by simp [evalLF]; exact ht_add _ _ _ (by decide) x y)
          (lf_y_le (-38000) 19361 1019 2000 (by decide) (by decide) (by decide) x y (x + y) hyb)
          hd
          (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 63900) hx0)
      · exact checkTree3_linForm 4 h_ppm_01 ok_ppm_01 12141 2000
          (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
          _ _ _ _ _ _ _ _ _ .leaf inv_ppm_01_A1 nn_ppm_01_A1 x y (x + y)
          (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
          (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
          (by simp [evalLF]; exact ht_add _ _ _ (by decide) x y)
          (lf_x_le (-63900) 12141 19 100 (by decide) (by decide) (by decide)
            x y (x + y) (le_of_lt hxa))
          (by have := neg_nonneg.mpr hd; rwa [← evalLF_neg] at this)
          (lf_y_ge 38000 (-7220) 19 100 (by decide) (by decide) (by decide) x y (x + y) hay)
    · have hB := negB_split 1 h_negB_02 ok_negB_02 18639 2000
        (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
        (-98100, 38000, 0, -19361) (0, -38000, 0, 38000) (98100, 0, 0, 0)
        (-98100, 0, 0, 18639) (0, 38000, 0, -19361)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv_negB_02_0 nn_negB_02_0 inv_negB_02_1 nn_negB_02_1 x y
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (lf_y_le (-38000) 38000 1 1 (by decide) (by decide) (by decide) x y 0 (by simpa using hy1))
        (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 98100) hx0)
        (lf_x_le (-98100) 18639 19 100 (by decide) (by decide) (by decide) x y 0 (le_of_lt hxa))
        (lf_y_ge 38000 (-19361) 1019 2000 (by decide) (by decide) (by decide) x y 0 (le_of_lt hby))
      rcases le_total (x + y) 1 with hxy1 | hxy1
      · refine ppm_step 0 2 h_negB_02 lin_02 eq_negB_02 x y z (x + y) hmx hmy hzsum hB ?_
        rw [expr3_eq_of_decide _ _ eq_ppm_02, evalExpr3_hToExpr3]
        rcases le_total 0 (evalLF x y (x + y) (-98100, 38000, 0, -19361)) with hd | hd
        · exact checkTree3_linForm 4 h_ppm_02 ok_ppm_02 18639 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ .leaf inv_ppm_02_A0 nn_ppm_02_A0 x y (x + y)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact ht_add _ _ _ (by decide) x y)
            (lf_y_le (-38000) 38000 1 1 (by decide) (by decide) (by decide)
              x y (x + y) (by simpa using hy1))
            hd
            (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 98100) hx0)
        · exact checkTree3_linForm 4 h_ppm_02 ok_ppm_02 18639 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ .leaf inv_ppm_02_A1 nn_ppm_02_A1 x y (x + y)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact ht_add _ _ _ (by decide) x y)
            (lf_x_le (-98100) 18639 19 100 (by decide) (by decide) (by decide)
              x y (x + y) (le_of_lt hxa))
            (by have := neg_nonneg.mpr hd; rwa [← evalLF_neg] at this)
            (lf_y_ge 38000 (-19361) 1019 2000 (by decide) (by decide) (by decide)
              x y (x + y) (le_of_lt hby))
      · refine ppm_step 0 2 h_negB_02 lin_02 eq_negB_02 x y z 1 hmx hmy hz1 hB ?_
        rw [expr3_eq_of_decide _ _ eq_ppm_02, evalExpr3_hToExpr3]
        rcases le_total 0 (evalLF x y 1 (-98100, 38000, 0, -19361)) with hd | hd
        · exact checkTree3_linForm 4 h_ppm_02 ok_ppm_02 18639 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ .leaf inv_ppm_02_B0 nn_ppm_02_B0 x y 1
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact_mod_cast (by decide : 18639 * 2000 = 37278000))
            (lf_y_le (-38000) 38000 1 1 (by decide) (by decide) (by decide)
              x y 1 (by simpa using hy1))
            hd
            (by simpa [evalLF] using mul_nonneg (Nat.cast_nonneg 98100) hx0)
        · exact checkTree3_linForm 4 h_ppm_02 ok_ppm_02 18639 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ .leaf inv_ppm_02_B1 nn_ppm_02_B1 x y 1
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact_mod_cast (by decide : 18639 * 2000 = 37278000))
            (lf_x_le (-98100) 18639 19 100 (by decide) (by decide) (by decide) x y 1 (le_of_lt hxa))
            (by have := neg_nonneg.mpr hd; rwa [← evalLF_neg] at this)
            (lf_y_ge 38000 (-19361) 1019 2000 (by decide) (by decide) (by decide)
              x y 1 (le_of_lt hby))
  · rcases qMatch_pos_bound y with ⟨hya, _⟩ | ⟨⟨_, hyb⟩, hmy⟩ | ⟨hby, hmy⟩
    · exact absurd ((hax.trans hxy).trans_lt hya) (lt_irrefl _)
    · have hB := negB_split 4 h_negB_11 ok_negB_11 639 2000
        (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
        (-2000, 2000, 0, 0) (0, -2000, 0, 1019) (2000, 0, 0, -380)
        (-2000, 0, 0, 1019) (0, 2000, 0, -380)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv_negB_11_0 nn_negB_11_0 inv_negB_11_1 nn_negB_11_1 x y
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (lf_y_le (-2000) 1019 1019 2000 (by decide) (by decide) (by decide) x y 0 hyb)
        (lf_x_ge 2000 (-380) 19 100 (by decide) (by decide) (by decide) x y 0 hax)
        (lf_x_le (-2000) 1019 1019 2000 (by decide) (by decide) (by decide) x y 0 hxb)
        (lf_y_ge 2000 (-380) 19 100 (by decide) (by decide) (by decide) x y 0 (hax.trans hxy))
      rcases le_total (x + y) 1 with hxy1 | hxy1
      · refine ppm_step 1 1 h_negB_11 lin_11 eq_negB_11 x y z (x + y) hmx hmy hzsum hB ?_
        rw [expr3_eq_of_decide _ _ eq_ppm_11, evalExpr3_hToExpr3]
        rcases le_total 0 (evalLF x y (x + y) (-1278000, 1202000, 0, 14440)) with hd | hd
        · exact checkTree3_linForm 5 h_ppm_11 ok_ppm_11 384039 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ _ inv_ppm_11_A0 nn_ppm_11_A0 x y (x + y)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact ht_add _ _ _ (by decide) x y)
            (lf_y_le (-1202000) 612419 1019 2000 (by decide) (by decide) (by decide)
              x y (x + y) hyb)
            hd
            (lf_x_ge 1278000 (-242820) 19 100 (by decide) (by decide) (by decide) x y (x + y) hax)
        · have hf2 : 0 ≤ evalLF x y (x + y) (31950, -30050, 0, -361) := by
            have hneg : 0 ≤ evalLF x y (x + y) (1278000, -1202000, 0, -14440) := by
              have h0 := neg_nonneg.mpr hd
              rwa [← evalLF_neg] at h0
            have hs := evalLF_smul 40 x y (x + y) (31950, -30050, 0, -361)
            dsimp only at hs
            have heq :
                ((40 : Int) * 31950, (40 : Int) * -30050, (40 : Int) * 0, (40 : Int) * -361) =
                (1278000, -1202000, 0, -14440) := by decide
            rw [heq] at hs
            exact nonneg_of_mul_nonneg_right (hs ▸ hneg) (Nat.cast_pos.mpr (by decide))
          exact checkTree3_linForm 5 h_ppm_11 ok_ppm_11 589 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ _ inv_ppm_11_A1 nn_ppm_11_A1 x y (x + y)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact ht_add _ _ _ (by decide) x y)
            (lf_xy_sum_le (-950) 950 1 1 (by decide) (by decide) (by decide)
              x y (x + y) (by simpa using hxy1))
            (lf_diff_xy 31000 (by decide) x y (x + y) hxy)
            hf2
      · refine ppm_step 1 1 h_negB_11 lin_11 eq_negB_11 x y z 1 hmx hmy hz1 hB ?_
        rw [expr3_eq_of_decide _ _ eq_ppm_11, evalExpr3_hToExpr3]
        exact checkTree3_linForm 5 h_ppm_11 ok_ppm_11 19 2000
          (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
          _ _ _ _ _ _ _ _ _ .leaf inv_ppm_11_B0 nn_ppm_11_B0 x y 1
          (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
          (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
          (by simp [evalLF]; exact_mod_cast (by decide : 19 * 2000 = 38000))
          (lf_diff_xy 1000 (by decide) x y 1 hxy)
          (lf_y_le (-2000) 1019 1019 2000 (by decide) (by decide) (by decide) x y 1 hyb)
          (lf_xy_sum_ge 1000 (-1000) 1 1 (by decide) (by decide) (by decide)
            x y 1 (by simpa using hxy1))
    · have hB := negB_split 3 h_negB_12 ok_negB_12 69651 2000
        (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
        (-218000, 142000, 0, -30929) (0, -142000, 0, 142000) (218000, 0, 0, -41420)
        (-218000, 0, 0, 111071) (0, 142000, 0, -72349)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv_negB_12_0 nn_negB_12_0 inv_negB_12_1 nn_negB_12_1 x y
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (lf_y_le (-142000) 142000 1 1 (by decide) (by decide) (by decide)
          x y 0 (by simpa using hy1))
        (lf_x_ge 218000 (-41420) 19 100 (by decide) (by decide) (by decide) x y 0 hax)
        (lf_x_le (-218000) 111071 1019 2000 (by decide) (by decide) (by decide) x y 0 hxb)
        (lf_y_ge 142000 (-72349) 1019 2000 (by decide) (by decide) (by decide) x y 0 (le_of_lt hby))
      rcases le_total (x + y) 1 with hxy1 | hxy1
      · refine ppm_step 1 2 h_negB_12 lin_12 eq_negB_12 x y z (x + y) hmx hmy hzsum hB ?_
        rw [expr3_eq_of_decide _ _ eq_ppm_12, evalExpr3_hToExpr3]
        exact checkTree3_linForm 4 h_ppm_12 ok_ppm_12 601 2000
          (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
          _ _ _ _ _ _ _ _ _ .leaf inv_ppm_12_A0 nn_ppm_12_A0 x y (x + y)
          (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
          (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
          (by simp [evalLF]; exact ht_add _ _ _ (by decide) x y)
          (lf_xy_sum_le (-2000) 2000 1 1 (by decide) (by decide) (by decide)
            x y (x + y) (by simpa using hxy1))
          (lf_x_ge 2000 (-380) 19 100 (by decide) (by decide) (by decide) x y (x + y) hax)
          (lf_y_ge 2000 (-1019) 1019 2000 (by decide) (by decide) (by decide)
            x y (x + y) (le_of_lt hby))
      · refine ppm_step 1 2 h_negB_12 lin_12 eq_negB_12 x y z 1 hmx hmy hz1 hB ?_
        rw [expr3_eq_of_decide _ _ eq_ppm_12, evalExpr3_hToExpr3]
        rcases le_total 0 (evalLF x y 1 (-218000, 142000, 0, -30929)) with hd | hd
        · exact checkTree3_linForm 4 h_ppm_12 ok_ppm_12 69651 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ .leaf inv_ppm_12_B0 nn_ppm_12_B0 x y 1
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact_mod_cast (by decide : 69651 * 2000 = 139302000))
            (lf_y_le (-142000) 142000 1 1 (by decide) (by decide) (by decide)
              x y 1 (by simpa using hy1))
            hd
            (lf_x_ge 218000 (-41420) 19 100 (by decide) (by decide) (by decide) x y 1 hax)
        · exact checkTree3_linForm 4 h_ppm_12 ok_ppm_12 69651 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ .leaf inv_ppm_12_B1 nn_ppm_12_B1 x y 1
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact_mod_cast (by decide : 69651 * 2000 = 139302000))
            (lf_x_le (-218000) 111071 1019 2000 (by decide) (by decide) (by decide) x y 1 hxb)
            (by have := neg_nonneg.mpr hd; rwa [← evalLF_neg] at this)
            (lf_y_ge 142000 (-72349) 1019 2000 (by decide) (by decide) (by decide)
              x y 1 (le_of_lt hby))
  · rcases qMatch_pos_bound y with ⟨hya, _⟩ | ⟨⟨_, hyb⟩, _⟩ | ⟨hby, hmy⟩
    · exact absurd (((a_le_b.trans_lt hbx).trans_le hxy).trans hya) (lt_irrefl _)
    · exact absurd ((hbx.trans_le hxy).trans_le hyb) (lt_irrefl _)
    · have hB := negB_split 1 h_negB_22 ok_negB_22 981 2000
        (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
        (-2000, 2000, 0, 0) (0, -2000, 0, 2000) (2000, 0, 0, -1019)
        (-2000, 0, 0, 2000) (0, 2000, 0, -1019)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv_negB_22_0 nn_negB_22_0 inv_negB_22_1 nn_negB_22_1 x y
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
        (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y) (by simp [evalLF])
        (lf_y_le (-2000) 2000 1 1 (by decide) (by decide) (by decide) x y 0 (by simpa using hy1))
        (lf_x_ge 2000 (-1019) 1019 2000 (by decide) (by decide) (by decide) x y 0 (le_of_lt hbx))
        (lf_x_le (-2000) 2000 1 1 (by decide) (by decide) (by decide)
          x y 0 (by simpa using hxy.trans hy1))
        (lf_y_ge 2000 (-1019) 1019 2000 (by decide) (by decide) (by decide) x y 0 (le_of_lt hby))
      refine ppm_step 2 2 h_negB_22 lin_22 eq_negB_22 x y z 1 hmx hmy hz1 hB ?_
      have hz := expr3_eq_of_decide _ _ eq_ppm_22_at1 x y 0
      dsimp only [evalExpr3] at hz
      rw [evalExpr3_substZ, Int.cast_one] at hz
      rw [hz]; exact le_rfl

theorem triGapR_ttf (x y z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz1 : z ≤ 1) (hzsum : z ≤ x + y) : 0 ≤ triGapR true true false x y z := by
  rcases le_total x y with hxy | hyx
  · exact triGapR_ttf_ordered x y z hx0 hxy hy1 hz1 hzsum
  · rw [triGapR_swap01]
    exact triGapR_ttf_ordered y x z hy0 hyx hx1 hz1 (by rwa [add_comm])

theorem triGapR_ttt_seg22 (x y z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hyb : (1019 : ℝ) / 2000 ≤ y) (hzb : (1019 : ℝ) / 2000 ≤ z)
    (hmy : fp true y = 1) (hmz : fp true z = 1) : 0 ≤ triGapR true true true x y z := by
  have hqx := fp_bounds true x hx0 hx1
  have h1qx : 0 ≤ 1 - fp true x := sub_nonneg.mpr hqx.2
  have hygap : 0 ≤ (103 / 50 : ℝ) * y - 1 := by
    have hr := rat_add_nonneg 103 (-50) 1019 2000 (by decide) (by decide) (by decide) y hyb
    have h50 : (0 : ℝ) < 50 := Nat.cast_pos.mpr (by decide)
    have heq : (103 / 50 : ℝ) * y - 1 = ((103 : ℝ) * y + ((-50 : Int) : ℝ)) / 50 := by
      rw [sub_eq_add_neg, add_div, ← div_mul_eq_mul_div,
        Int.cast_neg, Int.cast_ofNat, neg_div, div_self (ne_of_gt h50)]
    rw [heq]; exact div_nonneg hr (le_of_lt h50)
  have hzgap : 0 ≤ (103 / 50 : ℝ) * z - 1 := by
    have hr := rat_add_nonneg 103 (-50) 1019 2000 (by decide) (by decide) (by decide) z hzb
    have h50 : (0 : ℝ) < 50 := Nat.cast_pos.mpr (by decide)
    have heq : (103 / 50 : ℝ) * z - 1 = ((103 : ℝ) * z + ((-50 : Int) : ℝ)) / 50 := by
      rw [sub_eq_add_neg, add_div, ← div_mul_eq_mul_div,
        Int.cast_neg, Int.cast_ofNat, neg_div, div_self (ne_of_gt h50)]
    rw [heq]; exact div_nonneg hr (le_of_lt h50)
  simp only [triGapR, edgeGapR, hmy, hmz, lR, ite_true, sub_self, mul_zero, zero_mul, mul_one,
    add_zero, zero_add]
  have hid : ∀ t : ℝ, (103 / 50 : ℝ) * (1 - fp true x) * t - (1 - fp true x) =
      (1 - fp true x) * ((103 / 50 : ℝ) * t - 1) := fun t => by
    calc (103 / 50 : ℝ) * (1 - fp true x) * t - (1 - fp true x)
        = (1 - fp true x) * ((103 / 50 : ℝ) * t) - (1 - fp true x) * 1 := by
          rw [mul_one, mul_comm (103 / 50 : ℝ), mul_assoc]
      _ = (1 - fp true x) * ((103 / 50 : ℝ) * t - 1) := by rw [mul_sub, mul_one]
  rw [hid y, hid z]
  exact add_nonneg (mul_nonneg h1qx hygap) (mul_nonneg h1qx hzgap)

theorem triGapR_mono0_seg0 (x' x y z : ℝ) (hx' : fp true x' = 0) (hx : fp true x = 0)
    (hle : x' ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hnn : 0 ≤ triGapR true true true x' y z) : 0 ≤ triGapR true true true x y z := by
  have hyb := fp_bounds true y hy0 hy1
  have hzb := fp_bounds true z hz0 hz1
  have h1q : 0 ≤ 1 - fp true y * fp true z :=
    sub_nonneg.mpr ((mul_le_mul hyb.2 hzb.2 hzb.1 zero_le_one).trans_eq (one_mul 1))
  have hinc : 0 ≤ (103 / 50 : ℝ) * (1 - fp true y * fp true z) * (x - x') :=
    mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg 103)
      (Nat.cast_nonneg 50)) h1q) (sub_nonneg.mpr hle)
  have heq : triGapR true true true x y z =
      triGapR true true true x' y z + (103 / 50 : ℝ) * (1 - fp true y * fp true z) * (x - x') := by
    dsimp only [triGapR, edgeGapR, lR]
    simp only [ite_true, hx, hx', zero_mul, sub_zero]
    set K := (103 / 50 : ℝ) * (1 - fp true y * fp true z)
    have hc : K * x = K * x' + K * (x - x') := by
      rw [mul_sub, add_comm (K * x'), sub_add_cancel]
    rw [hc]; simp only [sub_eq_add_neg]; ac_rfl
  rw [heq]; exact add_nonneg hnn hinc

theorem triGapR_mono2_seg2 (x y z' z : ℝ) (hz' : fp true z' = 1) (hz : fp true z = 1)
    (hle : z' ≤ z) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hnn : 0 ≤ triGapR true true true x y z') : 0 ≤ triGapR true true true x y z := by
  have hxb := fp_bounds true x hx0 hx1
  have hyb := fp_bounds true y hy0 hy1
  have h1q : 0 ≤ 1 - fp true x * fp true y :=
    sub_nonneg.mpr ((mul_le_mul hxb.2 hyb.2 hyb.1 zero_le_one).trans_eq (one_mul 1))
  have hinc : 0 ≤ (103 / 50 : ℝ) * (1 - fp true x * fp true y) * (z - z') :=
    mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg 103)
      (Nat.cast_nonneg 50)) h1q) (sub_nonneg.mpr hle)
  have heq : triGapR true true true x y z =
      triGapR true true true x y z' + (103 / 50 : ℝ) * (1 - fp true x * fp true y) * (z - z') := by
    dsimp only [triGapR, edgeGapR, lR]
    simp only [ite_true, hz, hz', sub_self, mul_zero, mul_one]
    set K := (103 / 50 : ℝ) * (1 - fp true x * fp true y)
    have hc : K * z = K * z' + K * (z - z') := by
      rw [mul_sub, add_comm (K * z'), sub_add_cancel]
    rw [hc]; simp only [sub_eq_add_neg]; ac_rfl
  rw [heq]; exact add_nonneg hnn hinc

theorem triGapR_ttt_ordered (x y z : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz1 : z ≤ 1)
    (hzsum : z ≤ x + y) : 0 ≤ triGapR true true true x y z := by
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hz0 : 0 ≤ z := hy0.trans hyz
  have hy1 : y ≤ 1 := hyz.trans hz1
  have hx1 : x ≤ 1 := hxy.trans hy1
  rcases qMatch_pos_bound x with ⟨hxa, hmx⟩ | ⟨⟨hax, hxb⟩, hmx⟩ | ⟨hbx, hmx⟩
  · rcases qMatch_pos_bound y with ⟨hya, hmy⟩ | ⟨⟨hay, hyb⟩, hmy⟩ | ⟨hby, hmy⟩
    · rcases qMatch_pos_bound z with ⟨hza, hmz⟩ | ⟨⟨haz, hzb⟩, hmz⟩ | ⟨hbz, hmz⟩
      · have hqx : fp true x = 0 := hmx
        have hqy : fp true y = 0 := hmy
        have hqz : fp true z = 0 := hmz
        simp only [triGapR, edgeGapR, lR, ite_true, hqx, hqy, hqz, mul_zero, sub_zero, mul_one,
          add_zero]
        exact add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg 103) (Nat.cast_nonneg 50)) hx0)
          (add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg 103) (Nat.cast_nonneg 50)) hy0)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg 103) (Nat.cast_nonneg 50)) hz0))
      · have hx'le : z - y ≤ x := sub_le_iff_le_add.mpr hzsum
        have hx'lt : z - y < 19 / 100 := hx'le.trans_lt hxa
        rcases qMatch_pos_bound (z - y) with ⟨_, hmx'⟩ | ⟨⟨hax', _⟩, _⟩ | ⟨hbx', _⟩
        · refine triGapR_mono0_seg0 (z - y) x y z hmx' hmx hx'le hy0 hy1 hz0 hz1 ?_
          refine triGapR_of_h true true true 0 0 1 h_ppp_001 eq_ppp_001 (z - y) y z hmx' hmy hmz ?_
          exact checkTree3_linForm 2 h_ppp_001 ok_ppp_001 19 200
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ .leaf inv_ppp_001_0 nn_ppp_001_0 (z - y) y z
            (by simp only [evalLF, Int.cast_zero, zero_mul, zero_add, add_zero, Int.cast_neg,
                Int.cast_ofNat]
                exact ht_sub _ _ _ (by decide) y z)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) z)
            (lf_y_le (-200) 38 19 100 (by decide) (by decide) (by decide)
              (z - y) y z (le_of_lt hya))
            (lf_two_y_ge_z x y z hxy hzsum)
            (lf_z_ge 100 (-19) 19 100 (by decide) (by decide) (by decide) (z - y) y z haz)
        · exact absurd (hx'lt.trans_le hax') (lt_irrefl _)
        · exact absurd ((a_le_b.trans_lt hbx').trans hx'lt) (lt_irrefl _)
      · have hnot : ¬ (z ≤ x + y) := by
          have h19 : (19 : ℝ) / 100 + 19 / 100 = 38 / 100 := by
            rw [← add_div]; congr 1; exact_mod_cast (by decide : 19 + 19 = 38)
          have h38b : (38 : ℝ) / 100 ≤ 1019 / 2000 := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))]
            exact_mod_cast (by decide : 38 * 2000 ≤ 1019 * 100)
          exact not_le.mpr (((add_lt_add hxa hya).trans_eq h19).trans_le
            (h38b.trans (le_of_lt hbz)))
        exact absurd hzsum hnot
    · rcases qMatch_pos_bound z with ⟨hza, _⟩ | ⟨⟨haz, hzb⟩, hmz⟩ | ⟨hbz, hmz⟩
      · exact absurd ((hay.trans hyz).trans_lt hza) (lt_irrefl _)
      · have hx'le : z - y ≤ x := sub_le_iff_le_add.mpr hzsum
        have hx'lt : z - y < 19 / 100 := hx'le.trans_lt hxa
        rcases qMatch_pos_bound (z - y) with ⟨_, hmx'⟩ | ⟨⟨hax', _⟩, _⟩ | ⟨hbx', _⟩
        · refine triGapR_mono0_seg0 (z - y) x y z hmx' hmx hx'le hy0 hy1 hz0 hz1 ?_
          refine triGapR_of_h true true true 0 1 1 h_ppp_011 eq_ppp_011 (z - y) y z hmx' hmy hmz ?_
          rcases le_total 0 (evalLF (z - y) y z (0, -63900, 25900, 7220)) with hd | hd
          · exact checkTree3_linForm 5 h_ppp_011 ok_ppp_011 4921 2000
              (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
              _ _ _ _ _ _ _ _ _ _ inv_ppp_011_0 nn_ppp_011_0 (z - y) y z
              (by simp only [evalLF, Int.cast_zero, zero_mul, zero_add, add_zero, Int.cast_neg,
                  Int.cast_ofNat]
                  exact ht_sub _ _ _ (by decide) y z)
              (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
              (by simp [evalLF]; exact ht_mul _ _ _ (by decide) z)
              (lf_zy_le 25900 4921 19 100 (by decide) (by decide) (by decide)
                (z - y) y z (le_of_lt hx'lt))
              hd
              (lf_y_ge 38000 (-7220) 19 100 (by decide) (by decide) (by decide) (z - y) y z hay)
          · exact checkTree3_linForm 5 h_ppp_011 ok_ppp_011 12141 2000
              (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
              _ _ _ _ _ _ _ _ _ _ inv_ppp_011_1 nn_ppp_011_1 (z - y) y z
              (by simp only [evalLF, Int.cast_zero, zero_mul, zero_add, add_zero, Int.cast_neg,
                  Int.cast_ofNat]
                  exact ht_sub _ _ _ (by decide) y z)
              (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
              (by simp [evalLF]; exact ht_mul _ _ _ (by decide) z)
              (lf_z_le (-38000) 19361 1019 2000 (by decide) (by decide) (by decide)
                (z - y) y z hzb)
              (lf_diff_yz 63900 (by decide) (z - y) y z hyz)
              (by have := neg_nonneg.mpr hd; rwa [← evalLF_neg] at this)
        · exact absurd (hx'lt.trans_le hax') (lt_irrefl _)
        · exact absurd ((a_le_b.trans_lt hbx').trans hx'lt) (lt_irrefl _)
      · have hx'le : z - y ≤ x := sub_le_iff_le_add.mpr hzsum
        have hx'lt : z - y < 19 / 100 := hx'le.trans_lt hxa
        rcases qMatch_pos_bound (z - y) with ⟨_, hmx'⟩ | ⟨⟨hax', _⟩, _⟩ | ⟨hbx', _⟩
        · refine triGapR_mono0_seg0 (z - y) x y z hmx' hmx hx'le hy0 hy1 hz0 hz1 ?_
          refine triGapR_of_h true true true 0 1 2 h_ppp_012 eq_ppp_012 (z - y) y z hmx' hmy hmz ?_
          exact checkTree3_linForm 5 h_ppp_012 ok_ppp_012 380 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ _ inv_ppp_012_0 nn_ppp_012_0 (z - y) y z
            (by simp only [evalLF, Int.cast_zero, zero_mul, zero_add, add_zero, Int.cast_neg,
                Int.cast_ofNat]
                exact ht_sub _ _ _ (by decide) y z)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) z)
            (lf_y_le (-2000) 1019 1019 2000 (by decide) (by decide) (by decide) (z - y) y z hyb)
            (lf_zy_le 2000 380 19 100 (by decide) (by decide) (by decide)
              (z - y) y z (le_of_lt hx'lt))
            (lf_z_ge 2000 (-1019) 1019 2000 (by decide) (by decide) (by decide)
              (z - y) y z (le_of_lt hbz))
        · exact absurd (hx'lt.trans_le hax') (lt_irrefl _)
        · exact absurd ((a_le_b.trans_lt hbx').trans hx'lt) (lt_irrefl _)
    · rcases qMatch_pos_bound z with ⟨hza, _⟩ | ⟨⟨_, hzb⟩, _⟩ | ⟨hbz, hmz⟩
      · exact absurd ((a_le_b.trans_lt hby).trans_le hyz |>.trans hza) (lt_irrefl _)
      · exact absurd ((hby.trans_le hyz).trans_le hzb) (lt_irrefl _)
      · exact triGapR_ttt_seg22 x y z hx0 hx1 (le_of_lt hby) (le_of_lt hbz) hmy hmz
  · rcases qMatch_pos_bound y with ⟨hya, _⟩ | ⟨⟨_, hyb⟩, hmy⟩ | ⟨hby, hmy⟩
    · exact absurd ((hax.trans hxy).trans_lt hya) (lt_irrefl _)
    · rcases qMatch_pos_bound z with ⟨hza, _⟩ | ⟨⟨_, hzb⟩, hmz⟩ | ⟨hbz, hmz⟩
      · exact absurd (((hax.trans hxy).trans hyz).trans_lt hza) (lt_irrefl _)
      · refine triGapR_of_h true true true 1 1 1 h_ppp_111 eq_ppp_111 x y z hmx hmy hmz ?_
        rcases le_total 0 (evalLF x y z (-38000, 63900, -25900, 0)) with hA | hA
        · exact evalHD4_linForm 5 h_ppp_111 ok_ppp_111 12141 2000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ inv_ppp_111_1 nn_ppp_111_1 x y z
            (lf_z_le (-38000) 19361 1019 2000 (by decide) (by decide) (by decide) x y z hzb)
            (lf_x_ge 38000 (-7220) 19 100 (by decide) (by decide) (by decide) x y z hax)
            (lf_diff_yz 63900 (by decide) x y z hyz)
            hA
        · rcases le_total 0 (evalLF x y z (-63900, -63900, 25900, 19361)) with hB | hB
          · exact evalHD4_linForm 5 h_ppp_111 ok_ppp_111 4921 4000
              (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
              _ _ _ _ _ _ _ inv_ppp_111_2 nn_ppp_111_2 x y z
              (lf_xy_ge_z 25900 (by decide) x y z hzsum)
              (lf_x_ge 76000 (-14440) 19 100 (by decide) (by decide) (by decide) x y z hax)
              hB
              (lf_diff_xy 38000 (by decide) x y z hxy)
          · have hf1 := lf_scale_nn 5180 (by decide) (63900, 63900, -25900, -19361)
              (331002000, 331002000, -134162000, -100289980) (by decide) x y z
              (by have h := neg_nonneg.mpr hB; rwa [← evalLF_neg] at h)
            have hf2 := lf_scale_nn 25560 (by decide) (38000, -63900, 25900, 0)
              (971280000, -1633284000, 662004000, 0) (by decide) x y z
              (by have h := neg_nonneg.mpr hA; rwa [← evalLF_neg] at h)
            exact evalHD4_linForm 5 h_ppp_111 ok_ppp_111 168645519 4000
              (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
              _ _ _ _ _ _ _ inv_ppp_111_0 nn_ppp_111_0 x y z
              (lf_z_le (-527842000) 268935499 1019 2000 (by decide) (by decide) (by decide)
                x y z hzb)
              hf1 hf2 (lf_diff_xy 1302282000 (by decide) x y z hxy)
      · refine triGapR_mono2_seg2 x y (1019 / 2000) z qMatch_at_b hmz (le_of_lt hbz)
          hx0 hx1 hy0 hy1 ?_
        refine triGapR_of_h true true true 1 1 2 h_ppp_112 eq_ppp_112 x y (1019 / 2000)
          hmx hmy qMatch_at_b ?_
        have hbzsum : (1019 : ℝ) / 2000 ≤ x + y := (le_of_lt hbz).trans hzsum
        rcases le_total x (1019 / 4000) with hxmid | hxmid
        · rcases le_total 0 (evalLF x y (1019 / 2000) (-1520000, 518000, 0, 123299)) with hd | hd
          · exact checkTree3_linForm 5 h_ppp_112 ok_ppp_112 98420 4000
              (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
              _ _ _ _ _ _ _ _ _ .leaf inv_ppp_112_0 nn_ppp_112_0 x y (1019 / 2000)
              (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
              (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
              (by simp only [evalLF, Int.cast_zero, zero_mul, zero_add, Int.cast_ofNat]
                  exact ht_b 200579960 98420 (by decide))
              (lf_y_le (-518000) 263921 1019 2000 (by decide) (by decide) (by decide)
                x y (1019 / 2000) hyb)
              hd
              (lf_x_ge 1520000 (-288800) 19 100 (by decide) (by decide) (by decide)
                x y (1019 / 2000) hax)
          · have hf1 := lf_scale_nn 2 (by decide) (1520000, -518000, 0, -123299)
              (3040000, -1036000, 0, -246598) (by decide) x y (1019 / 2000)
              (by have h := neg_nonneg.mpr hd; rwa [← evalLF_neg] at h)
            exact checkTree3_linForm 5 h_ppp_112 ok_ppp_112 263921 4000
              (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
              _ _ _ _ _ _ _ _ _ .leaf inv_ppp_112_1 nn_ppp_112_1 x y (1019 / 2000)
              (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
              (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
              (by simp only [evalLF, Int.cast_zero, zero_mul, zero_add, Int.cast_ofNat]
                  exact ht_b 537870998 263921 (by decide))
              (lf_x_le (-4076000) 1038361 1019 4000 (by decide) (by decide) (by decide)
                x y (1019 / 2000) hxmid)
              hf1
              (lf_xy_sum_ge 1036000 (-527842) 1019 2000 (by decide) (by decide) (by decide)
                x y (1019 / 2000) hbzsum)
        · exact checkTree3_linForm 5 h_ppp_112 ok_ppp_112 1019 4000
            (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
            _ _ _ _ _ _ _ _ _ .leaf inv_ppp_112_2 nn_ppp_112_2 x y (1019 / 2000)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) x)
            (by simp [evalLF]; exact ht_mul _ _ _ (by decide) y)
            (by simp only [evalLF, Int.cast_zero, zero_mul, zero_add, Int.cast_ofNat]
                exact ht_b 2076722 1019 (by decide))
            (lf_y_le (-4000) 2038 1019 2000 (by decide) (by decide) (by decide)
              x y (1019 / 2000) hyb)
            (lf_diff_xy 4000 (by decide) x y (1019 / 2000) hxy)
            (lf_x_ge 4000 (-1019) 1019 4000 (by decide) (by decide) (by decide)
              x y (1019 / 2000) hxmid)
    · rcases qMatch_pos_bound z with ⟨hza, _⟩ | ⟨⟨_, hzb⟩, _⟩ | ⟨hbz, hmz⟩
      · exact absurd ((a_le_b.trans_lt hby).trans_le hyz |>.trans hza) (lt_irrefl _)
      · exact absurd ((hby.trans_le hyz).trans_le hzb) (lt_irrefl _)
      · exact triGapR_ttt_seg22 x y z hx0 hx1 (le_of_lt hby) (le_of_lt hbz) hmy hmz
  · rcases qMatch_pos_bound y with ⟨hya, _⟩ | ⟨⟨_, hyb⟩, _⟩ | ⟨hby, hmy⟩
    · exact absurd (((a_le_b.trans_lt hbx).trans_le hxy).trans hya) (lt_irrefl _)
    · exact absurd ((hbx.trans_le hxy).trans_le hyb) (lt_irrefl _)
    · rcases qMatch_pos_bound z with ⟨hza, _⟩ | ⟨⟨_, hzb⟩, _⟩ | ⟨hbz, hmz⟩
      · exact absurd ((a_le_b.trans_lt hby).trans_le hyz |>.trans hza) (lt_irrefl _)
      · exact absurd ((hby.trans_le hyz).trans_le hzb) (lt_irrefl _)
      · exact triGapR_ttt_seg22 x y z hx0 hx1 (le_of_lt hby) (le_of_lt hbz) hmy hmz

theorem triGapR_nonneg (s0 s1 s2 : Bool) (x y z : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hxy : x ≤ y + z) (hyx : y ≤ x + z) (hzxy : z ≤ x + y) :
    0 ≤ triGapR s0 s1 s2 x y z := by
  have fff_all : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      0 ≤ triGapR false false false a b c := by
    intro a b c ha0 ha1 hb0 hb1 hc0 hc1
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact triGapR_fff a b c ha0 hab hbc hc1
      · rcases le_total a c with hac | hca
        · rw [triGapR_swap12]; exact triGapR_fff a c b ha0 hac hcb hb1
        · rw [triGapR_swap12, triGapR_swap01]; exact triGapR_fff c a b hc0 hca hab hb1
    · rcases le_total a c with hac | hca
      · rw [triGapR_swap01]; exact triGapR_fff b a c hb0 hba hac hc1
      · rcases le_total b c with hbc | hcb
        · rw [triGapR_swap01, triGapR_swap12]; exact triGapR_fff b c a hb0 hbc hca ha1
        · rw [triGapR_swap12, triGapR_swap01, triGapR_swap12]
          exact triGapR_fff c b a hc0 hcb hba ha1
  have tff_all : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      0 ≤ triGapR true false false a b c := by
    intro a b c ha0 ha1 hb0 _ hc0 hc1
    rcases le_total b c with hbc | hcb
    · exact triGapR_tff a b c ha0 ha1 hb0 hbc hc1
    · rw [triGapR_swap12]; exact triGapR_tff a c b ha0 ha1 hc0 hcb ‹_›
  have ttt_all : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      a ≤ b + c → b ≤ a + c → c ≤ a + b → 0 ≤ triGapR true true true a b c := by
    intro a b c ha0 ha1 hb0 hb1 hc0 hc1 habc hbac hcab
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact triGapR_ttt_ordered a b c ha0 hab hbc hc1 hcab
      · rcases le_total a c with hac | hca
        · rw [triGapR_swap12]; exact triGapR_ttt_ordered a c b ha0 hac hcb hb1 hbac
        · rw [triGapR_swap12, triGapR_swap01]
          exact triGapR_ttt_ordered c a b hc0 hca hab hb1 (add_comm a c ▸ hbac)
    · rcases le_total a c with hac | hca
      · rw [triGapR_swap01]; exact triGapR_ttt_ordered b a c hb0 hba hac hc1 (add_comm a b ▸ hcab)
      · rcases le_total b c with hbc | hcb
        · rw [triGapR_swap01, triGapR_swap12]
          exact triGapR_ttt_ordered b c a hb0 hbc hca ha1 habc
        · rw [triGapR_swap12, triGapR_swap01, triGapR_swap12]
          exact triGapR_ttt_ordered c b a hc0 hcb hba ha1 (add_comm b c ▸ habc)
  cases s0 <;> cases s1 <;> cases s2
  · exact fff_all x y z hx0 hx1 hy0 hy1 hz0 hz1
  · rw [triGapR_swap12, triGapR_swap01]; exact tff_all z x y hz0 hz1 hx0 hx1 hy0 hy1
  · rw [triGapR_swap01]; exact tff_all y x z hy0 hy1 hx0 hx1 hz0 hz1
  · rw [triGapR_swap01, triGapR_swap12]; exact triGapR_ttf y z x hy0 hy1 hz0 hz1 hx1 hxy
  · exact tff_all x y z hx0 hx1 hy0 hy1 hz0 hz1
  · rw [triGapR_swap12]; exact triGapR_ttf x z y hx0 hx1 hz0 hz1 hy1 hyx
  · exact triGapR_ttf x y z hx0 hx1 hy0 hy1 hz1 hzxy
  · exact ttt_all x y z hx0 hx1 hy0 hy1 hz0 hz1 hxy hyx hzxy

theorem prod_nonneg_of {α : Type*} {s : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

def pairsOn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2)

def triplesOn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
  (univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2)

noncomputable def lpCostOn {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Fin n → Bool)
    (x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ p ∈ pairsOn S, lR (σ p.1 p.2) (x p.1 p.2)

noncomputable def wt {n : ℕ} (U : Finset (Fin n)) (q : Fin n → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  (∏ v ∈ A, q v) * (∏ v ∈ U \ A, (1 - q v))

theorem wt_nonneg {n : ℕ} (U : Finset (Fin n)) (q : Fin n → ℝ)
    (hq : ∀ v ∈ U, 0 ≤ q v ∧ q v ≤ 1) (A : Finset (Fin n)) (hA : A ∈ U.powerset) :
    0 ≤ wt U q A := by
  have hAU : A ⊆ U := Finset.mem_powerset.mp hA
  refine mul_nonneg ?_ ?_
  · exact prod_nonneg_of fun v hv => (hq v (hAU hv)).1
  · exact prod_nonneg_of fun v hv =>
      sub_nonneg.mpr (hq v (Finset.mem_sdiff.mp hv).1).2

theorem wt_sum_eq_one {n : ℕ} (U : Finset (Fin n)) (q : Fin n → ℝ) :
    ∑ A ∈ U.powerset, wt U q A = 1 := by
  simp only [wt, powerset_prod_sum]
  exact Finset.prod_eq_one fun v _ => add_sub_cancel _ _

theorem expect_one_elem {n : ℕ} (U : Finset (Fin n)) (q : Fin n → ℝ)
    (v : Fin n) (hv : v ∈ U) (c0 c1 : ℝ) :
    ∑ A ∈ U.powerset, wt U q A * (if v ∈ A then c1 else c0) =
      q v * c1 + (1 - q v) * c0 := by
  let U' := U.erase v
  have hvU' : v ∉ U' := Finset.notMem_erase v U
  have hU : insert v U' = U := Finset.insert_erase hv
  rw [← hU, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · have hA : ∑ B ∈ U'.powerset, wt (insert v U') q B * (if v ∈ B then c1 else c0) =
        (1 - q v) * c0 * ∑ B ∈ U'.powerset, wt U' q B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hvB : v ∉ B := fun h => hvU' (Finset.mem_powerset.mp hB h)
      have hvU'B : v ∉ U' \ B := fun h => hvU' (Finset.mem_sdiff.mp h).1
      simp only [ite_eq_right_of_eq_false _ _ (eq_false hvB), wt,
        Finset.insert_sdiff_of_notMem _ hvB,
        Finset.prod_insert hvU'B]
      ac_rfl
    have hB : ∑ B ∈ U'.powerset,
          wt (insert v U') q (insert v B) * (if v ∈ insert v B then c1 else c0) =
        q v * c1 * ∑ B ∈ U'.powerset, wt U' q B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hvB : v ∉ B := fun h => hvU' (Finset.mem_powerset.mp hB h)
      have hs : U' \ insert v B = U' \ B := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun h => ⟨h.1, fun hz => h.2 (Or.inr hz)⟩,
          fun h => ⟨h.1, fun hz => hz.elim (fun hzv => hvU' (hzv ▸ h.1)) h.2⟩⟩
      simp only [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_insert_self v B)), wt,
        Finset.prod_insert hvB, Finset.insert_sdiff_insert, hs]
      ac_rfl
    rw [hA, hB, wt_sum_eq_one, mul_one, mul_one, add_comm]
  · intro x hx y hy hxy
    have hvx : v ∉ x := fun h => hvU' (Finset.mem_powerset.mp hx h)
    have hvy : v ∉ y := fun h => hvU' (Finset.mem_powerset.mp hy h)
    exact Finset.ext fun z => by
      by_cases hzv : z = v
      · subst hzv; exact iff_of_false hvx hvy
      · have := congrArg (z ∈ ·) hxy; simpa [hzv] using this
  · rw [Finset.disjoint_left]
    intro B hB himg
    rcases Finset.mem_image.mp himg with ⟨_, _, rfl⟩
    exact hvU' (Finset.mem_powerset.mp hB (Finset.mem_insert_self v _))

theorem expect_two_elem {n : ℕ} (U : Finset (Fin n)) (q : Fin n → ℝ)
    (u v : Fin n) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (g : Bool → Bool → ℝ) :
    ∑ A ∈ U.powerset, wt U q A * g (decide (u ∈ A)) (decide (v ∈ A)) =
      q u * q v * g true true + q u * (1 - q v) * g true false +
      (1 - q u) * q v * g false true + (1 - q u) * (1 - q v) * g false false := by
  let U' := U.erase u
  have huU' : u ∉ U' := Finset.notMem_erase u U
  have hvU' : v ∈ U' := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hU : insert u U' = U := Finset.insert_erase hu
  rw [← hU, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · have hA : ∑ B ∈ U'.powerset,
          wt (insert u U') q B * g (decide (u ∈ B)) (decide (v ∈ B)) =
        (1 - q u) * ∑ B ∈ U'.powerset, wt U' q B *
          (if v ∈ B then g false true else g false false) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have huB : u ∉ B := fun h => huU' (Finset.mem_powerset.mp hB h)
      have huU'B : u ∉ U' \ B := fun h => huU' (Finset.mem_sdiff.mp h).1
      simp only [decide_eq_false huB, wt, Finset.insert_sdiff_of_notMem _ huB,
        Finset.prod_insert huU'B]
      by_cases hvB : v ∈ B
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hvB), decide_eq_true hvB]; ac_rfl
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hvB), decide_eq_false hvB]; ac_rfl
    have hB : ∑ B ∈ U'.powerset,
          wt (insert u U') q (insert u B) *
            g (decide (u ∈ insert u B)) (decide (v ∈ insert u B)) =
        q u * ∑ B ∈ U'.powerset, wt U' q B *
          (if v ∈ B then g true true else g true false) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have huB : u ∉ B := fun h => huU' (Finset.mem_powerset.mp hB h)
      have hs : U' \ insert u B = U' \ B := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun h => ⟨h.1, fun hz => h.2 (Or.inr hz)⟩,
          fun h => ⟨h.1, fun hz => hz.elim (fun hzu => huU' (hzu ▸ h.1)) h.2⟩⟩
      have hv_ins : (v ∈ insert u B) ↔ (v ∈ B) := by
        simp [Finset.mem_insert, huv.symm]
      simp only [decide_eq_true (Finset.mem_insert_self u B), wt, Finset.prod_insert huB,
        Finset.insert_sdiff_insert, hs, hv_ins]
      by_cases hvB : v ∈ B
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hvB), decide_eq_true hvB]; ac_rfl
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hvB), decide_eq_false hvB]; ac_rfl
    rw [hA, hB, expect_one_elem U' q v hvU', expect_one_elem U' q v hvU']
    simp only [mul_add, ← mul_assoc]; ac_rfl
  · intro x hx y hy hxy
    have hux : u ∉ x := fun h => huU' (Finset.mem_powerset.mp hx h)
    have huy : u ∉ y := fun h => huU' (Finset.mem_powerset.mp hy h)
    exact Finset.ext fun z => by
      by_cases hzu : z = u
      · subst hzu; exact iff_of_false hux huy
      · have := congrArg (z ∈ ·) hxy; simpa [hzu] using this
  · rw [Finset.disjoint_left]
    intro B hB himg
    rcases Finset.mem_image.mp himg with ⟨_, _, rfl⟩
    exact huU' (Finset.mem_powerset.mp hB (Finset.mem_insert_self u _))

theorem sum_prod_eq {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (∑ x : α × β, f x) = ∑ a : α, ∑ b : β, f (a, b) := by
  rw [← univ_product_univ, sum_product]

theorem tri_sum_id {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin n → Fin n → ℝ) :
    (∑ w ∈ S, ∑ p ∈ pairsOn (S.erase w), g w p.1 p.2) =
      ∑ t ∈ triplesOn S, (g t.1 t.2.1 t.2.2 + g t.2.1 t.1 t.2.2 + g t.2.2 t.1 t.2.1) := by
  have hL : (∑ w ∈ S, ∑ p ∈ pairsOn (S.erase w), g w p.1 p.2) =
      ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        if w ∈ S ∧ u ∈ S ∧ v ∈ S ∧ u < v ∧ w ≠ u ∧ w ≠ v then g w u v else 0 := by
    have hS : S = univ.filter (· ∈ S) := by rw [filter_mem_eq_inter, univ_inter]
    conv_lhs => arg 1; rw [hS]
    rw [sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ S
    · simp only [hw, true_and, ↓reduceIte, pairsOn]
      rw [sum_filter, sum_prod_eq]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        rw [Finset.mem_erase, Finset.mem_erase] at h1
        exact h2 ⟨h1.1.2, h1.2.1.2, h1.2.2, h1.1.1.symm, h1.2.1.1.symm⟩
      · exfalso
        exact h1 ⟨Finset.mem_erase.mpr ⟨h2.2.2.2.1.symm, h2.1⟩,
          Finset.mem_erase.mpr ⟨h2.2.2.2.2.symm, h2.2.1⟩, h2.2.2.1⟩
      · rfl
    · simp [hw]
  have split1 : ∀ w u v : Fin n,
      (if w ∈ S ∧ u ∈ S ∧ v ∈ S ∧ u < v ∧ w ≠ u ∧ w ≠ v then g w u v else 0) =
      (if w ∈ S ∧ u ∈ S ∧ v ∈ S ∧ w < u ∧ u < v then g w u v else 0) +
      ((if u ∈ S ∧ w ∈ S ∧ v ∈ S ∧ u < w ∧ w < v then g w u v else 0) +
       (if u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ u < v ∧ v < w then g w u v else 0)) := by
    intro w u v
    by_cases hm : w ∈ S ∧ u ∈ S ∧ v ∈ S
    · simp only [hm, true_and]
      split_ifs <;> try simp [add_zero, zero_add]
      all_goals (exfalso; simp only [Fin.lt_def] at *; omega)
    · have h1 : ¬ (w ∈ S ∧ u ∈ S ∧ v ∈ S ∧ u < v ∧ w ≠ u ∧ w ≠ v) :=
        fun h => hm ⟨h.1, h.2.1, h.2.2.1⟩
      have h2 : ¬ (w ∈ S ∧ u ∈ S ∧ v ∈ S ∧ w < u ∧ u < v) := fun h => hm ⟨h.1, h.2.1, h.2.2.1⟩
      have h3 : ¬ (u ∈ S ∧ w ∈ S ∧ v ∈ S ∧ u < w ∧ w < v) := fun h => hm ⟨h.2.1, h.1, h.2.2.1⟩
      have h4 : ¬ (u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ u < v ∧ v < w) := fun h => hm ⟨h.2.2.1, h.1, h.2.1⟩
      simp [h1, h2, h3, h4]
  rw [hL]
  simp only [split1, sum_add_distrib]
  have s1 : (∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      if w ∈ S ∧ u ∈ S ∧ v ∈ S ∧ w < u ∧ u < v then g w u v else 0) =
      ∑ t ∈ triplesOn S, g t.1 t.2.1 t.2.2 := by
    symm; dsimp only [triplesOn]; rw [sum_filter, sum_prod_eq]
    refine sum_congr rfl fun a _ => ?_; rw [sum_prod_eq]
  have s2 : (∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      if u ∈ S ∧ w ∈ S ∧ v ∈ S ∧ u < w ∧ w < v then g w u v else 0) =
      ∑ t ∈ triplesOn S, g t.2.1 t.1 t.2.2 := by
    rw [sum_comm]; symm; dsimp only [triplesOn]; rw [sum_filter, sum_prod_eq]
    refine sum_congr rfl fun a _ => ?_; rw [sum_prod_eq]
  have s3 : (∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      if u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ u < v ∧ v < w then g w u v else 0) =
      ∑ t ∈ triplesOn S, g t.2.2 t.1 t.2.1 := by
    rw [sum_comm]
    conv_lhs => arg 2; ext u; rw [sum_comm]
    symm; dsimp only [triplesOn]; rw [sum_filter, sum_prod_eq]
    refine sum_congr rfl fun a _ => ?_; rw [sum_prod_eq]
  rw [s1, s2, s3]
  simp only [← sum_add_distrib, add_assoc]

def stepCost {n : ℕ} (T : Finset (Fin n)) (σ : Fin n → Fin n → Bool) (p : Fin n × Fin n) : ℝ :=
  if p.1 ∈ T ∧ p.2 ∈ T then 0
  else if (p.1 ∈ T ↔ p.2 ∈ T) then (if σ p.1 p.2 then 0 else 1)
  else if σ p.1 p.2 then 1 else 0

theorem lpCostOn_step_eq {n : ℕ} (S T : Finset (Fin n)) (hT : T ⊆ S)
    (σ : Fin n → Fin n → Bool) (cT : Fin n → ℕ) :
    lpCostOn S σ
      (Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.clusterMatrix
        (fun v => if v ∈ T then cT v + 1 else 0)) =
      (∑ p ∈ pairsOn S, stepCost T σ p) +
      lpCostOn T σ
        (Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.clusterMatrix cT) := by
  dsimp only [lpCostOn, Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.clusterMatrix]
  have hT_sub : ∑ p ∈ pairsOn T,
      lR (σ p.1 p.2) (if cT p.1 = cT p.2 then 0 else 1) =
      ∑ p ∈ pairsOn S, if p.1 ∈ T ∧ p.2 ∈ T then
        lR (σ p.1 p.2) (if cT p.1 = cT p.2 then 0 else 1) else 0 := by
    dsimp only [pairsOn]
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1T : p.1 ∈ T <;> by_cases h2T : p.2 ∈ T <;> by_cases hlt : p.1 < p.2
    · simp [h1T, h2T, hlt, hT h1T, hT h2T]
    · simp [h1T, h2T, hlt]
    · simp [h1T, h2T, hlt]
    · simp [h1T, h2T, hlt]
    · simp [h1T, h2T, hlt]
    · simp [h1T, h2T, hlt]
    · simp [h1T, h2T, hlt]
    · simp [h1T, h2T, hlt]
  rw [hT_sub, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  dsimp only [stepCost, lR]
  by_cases h1 : p.1 ∈ T <;> by_cases h2 : p.2 ∈ T <;> by_cases hs : σ p.1 p.2
  · simp [h1, h2, hs]
  · simp [h1, h2, hs]
  · simp [h1, h2, hs]
  · simp [h1, h2, hs]
  · simp [h1, h2, hs]
  · simp [h1, h2, hs]
  · simp [h1, h2, hs]
  · simp [h1, h2, hs]

theorem lpCostOn_sub_filter {n : ℕ} (S T : Finset (Fin n)) (hT : T ⊆ S)
    (σ : Fin n → Fin n → Bool) (x : Fin n → Fin n → ℝ) :
    lpCostOn T σ x = ∑ p ∈ pairsOn S,
      if p.1 ∈ T ∧ p.2 ∈ T then lR (σ p.1 p.2) (x p.1 p.2) else 0 := by
  dsimp only [lpCostOn, pairsOn]
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h1T : p.1 ∈ T <;> by_cases h2T : p.2 ∈ T <;> by_cases hlt : p.1 < p.2
  · simp [h1T, h2T, hlt, hT h1T, hT h2T]
  · simp [h1T, h2T, hlt]
  · simp [h1T, h2T, hlt]
  · simp [h1T, h2T, hlt]
  · simp [h1T, h2T, hlt]
  · simp [h1T, h2T, hlt]
  · simp [h1T, h2T, hlt]
  · simp [h1T, h2T, hlt]

theorem pair_step_expect_diag {n : ℕ} (S : Finset (Fin n)) (w : Fin n) (_hw : w ∈ S)
    (σ : Fin n → Fin n → Bool) (hσ : ∀ u v, σ u v = σ v u)
    (x : Fin n → Fin n → ℝ) (hx : ∀ u v, x u v = x v u) (p : Fin n × Fin n)
    (hp : p ∈ pairsOn S) (hdiag : p.1 = w ∨ p.2 = w) :
    let q := fun z => fp (σ w z) (x w z)
    ∑ T ∈ (S.erase w).powerset, wt (S.erase w) q T *
      ((103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2) - stepCost T σ p -
        if p.1 ∈ T ∧ p.2 ∈ T then (103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2) else 0) =
      pairGapR (σ p.1 p.2) (x p.1 p.2) := by
  intro q
  have hpm : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by simpa [pairsOn] using hp
  have hp1S : p.1 ∈ S := hpm.1
  have hp2S : p.2 ∈ S := hpm.2.1
  have hlt : p.1 < p.2 := hpm.2.2
  have hw_not_T : ∀ T ∈ (S.erase w).powerset, w ∉ T := fun T hT h =>
    Finset.notMem_erase w S (Finset.mem_powerset.mp hT h)
  let L := (103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2)
  have hcomb : ∀ b : Bool, ∀ r : ℝ,
      r * (L - if b then 1 else 0) + (1 - r) * (L - if b then 0 else 1) =
        L - (if b then r else 1 - r) := by
    intro b r
    have hr1 : r + (1 - r) = 1 := add_sub_cancel r 1
    cases b
    · simp only [Bool.false_eq_true, ite_false, sub_zero, mul_sub, mul_one, ← add_sub_assoc,
        ← add_mul, hr1, one_mul]
    · simp only [ite_true, sub_zero, mul_sub, mul_one, sub_add_eq_add_sub, ← add_mul, hr1,
        one_mul]
  rcases hdiag with rfl | rfl
  · have h2U : p.2 ∈ S.erase p.1 := Finset.mem_erase.mpr ⟨(ne_of_lt hlt).symm, hp2S⟩
    have heq : ∑ T ∈ (S.erase p.1).powerset, wt (S.erase p.1) q T *
        (L - stepCost T σ p - if p.1 ∈ T ∧ p.2 ∈ T then L else 0) =
        ∑ T ∈ (S.erase p.1).powerset, wt (S.erase p.1) q T *
          (if p.2 ∈ T then L - (if σ p.1 p.2 then 1 else 0)
            else L - (if σ p.1 p.2 then 0 else 1)) := by
      refine sum_congr rfl fun T hT => ?_
      have h1T : p.1 ∉ T := hw_not_T T hT
      dsimp only [stepCost]
      by_cases h2T : p.2 ∈ T <;> simp [h1T, h2T, L]
    rw [heq, expect_one_elem (S.erase p.1) q p.2 h2U]
    dsimp only [pairGapR, pBad, q]
    exact hcomb (σ p.1 p.2) (fp (σ p.1 p.2) (x p.1 p.2))
  · have h1U : p.1 ∈ S.erase p.2 := Finset.mem_erase.mpr ⟨ne_of_lt hlt, hp1S⟩
    have heq : ∑ T ∈ (S.erase p.2).powerset, wt (S.erase p.2) q T *
        (L - stepCost T σ p - if p.1 ∈ T ∧ p.2 ∈ T then L else 0) =
        ∑ T ∈ (S.erase p.2).powerset, wt (S.erase p.2) q T *
          (if p.1 ∈ T then L - (if σ p.1 p.2 then 1 else 0)
            else L - (if σ p.1 p.2 then 0 else 1)) := by
      refine sum_congr rfl fun T hT => ?_
      have h2T : p.2 ∉ T := hw_not_T T hT
      dsimp only [stepCost]
      by_cases h1T : p.1 ∈ T <;> simp [h1T, h2T, L]
    rw [heq, expect_one_elem (S.erase p.2) q p.1 h1U]
    dsimp only [pairGapR, pBad, q]
    rw [hσ p.2 p.1, hx p.2 p.1]
    exact hcomb (σ p.1 p.2) (fp (σ p.1 p.2) (x p.1 p.2))

theorem pair_step_expect_off {n : ℕ} (S : Finset (Fin n)) (w : Fin n)
    (σ : Fin n → Fin n → Bool) (x : Fin n → Fin n → ℝ) (p : Fin n × Fin n)
    (hp : p ∈ pairsOn (S.erase w)) :
    let q := fun z => fp (σ w z) (x w z)
    ∑ T ∈ (S.erase w).powerset, wt (S.erase w) q T *
      ((103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2) - stepCost T σ p -
        if p.1 ∈ T ∧ p.2 ∈ T then (103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2) else 0) =
      edgeGapR (σ p.1 p.2) (σ w p.1) (σ w p.2) (x p.1 p.2) (x w p.1) (x w p.2) := by
  intro q
  have hmem : p.1 ∈ S.erase w ∧ p.2 ∈ S.erase w ∧ p.1 < p.2 := by simpa [pairsOn] using hp
  let L := (103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2)
  let g : Bool → Bool → ℝ
    | true, true => 0
    | true, false => L - (if σ p.1 p.2 then 1 else 0)
    | false, true => L - (if σ p.1 p.2 then 1 else 0)
    | false, false => L - (if σ p.1 p.2 then 0 else 1)
  have heq : ∑ T ∈ (S.erase w).powerset, wt (S.erase w) q T *
      (L - stepCost T σ p - if p.1 ∈ T ∧ p.2 ∈ T then L else 0) =
      ∑ T ∈ (S.erase w).powerset, wt (S.erase w) q T *
        g (decide (p.1 ∈ T)) (decide (p.2 ∈ T)) := by
    refine sum_congr rfl fun T _ => ?_
    congr 1
    dsimp only [g, stepCost]
    by_cases h1 : p.1 ∈ T <;> by_cases h2 : p.2 ∈ T <;> simp [h1, h2, L]
  rw [heq, expect_two_elem (S.erase w) q p.1 p.2 hmem.1 hmem.2.1 (ne_of_lt hmem.2.2) g]
  dsimp only [g, edgeGapR, q]
  set q1 := fp (σ w p.1) (x w p.1)
  set q2 := fp (σ w p.2) (x w p.2)
  have h1q : q1 * (1 - q2) + (1 - q1) * q2 + (1 - q1) * (1 - q2) = 1 - q1 * q2 := by
    have hL : (1 - q1) * q2 + (1 - q1) * (1 - q2) = 1 - q1 := by
      rw [← mul_add, add_sub_cancel, mul_one]
    have hc : q1 * (1 - q2) = q1 - q1 * q2 := by rw [mul_sub, mul_one]
    rw [add_assoc, hL, hc]
    calc q1 - q1 * q2 + (1 - q1) = (q1 + -q1) + (1 + -(q1 * q2)) := by
          simp only [sub_eq_add_neg]; ac_rfl
      _ = 1 - q1 * q2 := by rw [add_neg_cancel, zero_add, sub_eq_add_neg]
  cases hσp : σ p.1 p.2
  · simp only [Bool.false_eq_true, ite_false, mul_zero, zero_add, sub_zero]
    rw [mul_sub ((1 - q1) * (1 - q2)) L 1, mul_one, ← add_sub_assoc, ← add_mul, ← add_mul, h1q]
    dsimp only [L, lR]; rw [hσp]; simp only [Bool.false_eq_true, ite_false,
      mul_comm (1 - q1 * q2) _, mul_assoc]
  · simp only [ite_true, mul_zero, zero_add, sub_zero]
    rw [mul_sub (q1 * (1 - q2)) L 1, mul_one, mul_sub ((1 - q1) * q2) L 1, mul_one,
      sub_add_sub_comm, ← add_mul (q1 * (1 - q2)) ((1 - q1) * q2) L,
      sub_add_eq_add_sub, ← add_mul _ ((1 - q1) * (1 - q2)) L, h1q]
    dsimp only [L, lR]; rw [hσp]; simp only [ite_true, mul_comm (1 - q1 * q2) _, mul_assoc]

theorem pivot_exists {n : ℕ} (σ : Fin n → Fin n → Bool) (hσ : ∀ u v, σ u v = σ v u)
    (x : Fin n → Fin n → ℝ)
    (hx : Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.Feasible x) :
    ∀ k (S : Finset (Fin n)), S.card = k →
      ∃ c : Fin n → ℕ,
        lpCostOn S σ
          (Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.clusterMatrix c) ≤
          (103 / 50 : ℝ) * lpCostOn S σ x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard
    by_cases hk : k ≤ 1
    · have hempty : pairsOn S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hm : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by simpa [pairsOn] using hp
        have h2 : 1 < S.card :=
          Finset.one_lt_card.mpr ⟨p.1, hm.1, p.2, hm.2.1, ne_of_lt hm.2.2⟩
        omega
      refine ⟨fun _ => 0, ?_⟩
      simp [lpCostOn, hempty]
    · have hk2 : 2 ≤ S.card := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let G : Fin n → Finset (Fin n) → ℝ := fun w T =>
        (103 / 50 : ℝ) * lpCostOn S σ x - (∑ p ∈ pairsOn S, stepCost T σ p) -
          (103 / 50 : ℝ) * lpCostOn T σ x
      have hGsum : 0 ≤ ∑ w ∈ S, ∑ T ∈ (S.erase w).powerset,
          wt (S.erase w) (fun z => fp (σ w z) (x w z)) T * G w T := by
        have hterm : ∀ w ∈ S,
            (∑ T ∈ (S.erase w).powerset, wt (S.erase w) (fun z => fp (σ w z) (x w z)) T * G w T) =
              (∑ p ∈ pairsOn S, if p.1 = w then pairGapR (σ p.1 p.2) (x p.1 p.2) else 0) +
              (∑ p ∈ pairsOn S, if p.2 = w then pairGapR (σ p.1 p.2) (x p.1 p.2) else 0) +
              ∑ p ∈ pairsOn (S.erase w),
                edgeGapR (σ p.1 p.2) (σ w p.1) (σ w p.2) (x p.1 p.2) (x w p.1) (x w p.2) := by
          intro w hw
          let q := fun z => fp (σ w z) (x w z)
          have hsub : ∀ T ∈ (S.erase w).powerset, T ⊆ S := fun T hT =>
            (Finset.mem_powerset.mp hT).trans (Finset.erase_subset w S)
          have hGeq : ∑ T ∈ (S.erase w).powerset, wt (S.erase w) q T * G w T =
              ∑ T ∈ (S.erase w).powerset, ∑ p ∈ pairsOn S, wt (S.erase w) q T *
                ((103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2) - stepCost T σ p -
                  if p.1 ∈ T ∧ p.2 ∈ T then
                    (103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2) else 0) := by
            refine sum_congr rfl fun T hT => ?_
            rw [← Finset.mul_sum]
            congr 1
            dsimp only [G]
            rw [lpCostOn_sub_filter S T (hsub T hT) σ x]
            dsimp only [lpCostOn]
            rw [Finset.mul_sum, Finset.mul_sum]
            rw [← sum_sub_distrib, ← sum_sub_distrib]
            refine sum_congr rfl fun p _ => ?_
            split_ifs <;> simp
          rw [hGeq, Finset.sum_comm]
          have hsplit : ∀ p ∈ pairsOn S,
              (∑ T ∈ (S.erase w).powerset, wt (S.erase w) q T *
                ((103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2) - stepCost T σ p -
                  if p.1 ∈ T ∧ p.2 ∈ T then
                    (103 / 50 : ℝ) * lR (σ p.1 p.2) (x p.1 p.2) else 0)) =
              (if p.1 = w then pairGapR (σ p.1 p.2) (x p.1 p.2) else 0) +
              (if p.2 = w then pairGapR (σ p.1 p.2) (x p.1 p.2) else 0) +
              if p ∈ pairsOn (S.erase w) then
                edgeGapR (σ p.1 p.2) (σ w p.1) (σ w p.2) (x p.1 p.2) (x w p.1) (x w p.2)
              else 0 := by
            intro p hp
            have hpm : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by simpa [pairsOn] using hp
            have hne : p.1 ≠ p.2 := ne_of_lt hpm.2.2
            by_cases h1 : p.1 = w
            · have h2 : p.2 ≠ w := fun h => hne (h1.trans h.symm)
              have hnot : p ∉ pairsOn (S.erase w) := by
                simp [pairsOn, Finset.mem_erase, h1]
              simp only [h1, ite_true, ite_eq_right_of_eq_false _ _ (eq_false h2),
                ite_eq_right_of_eq_false _ _ (eq_false hnot), add_zero]
              simpa [h1] using pair_step_expect_diag S w hw σ hσ x hx.1 p hp (Or.inl h1)
            · by_cases h2 : p.2 = w
              · have hnot : p ∉ pairsOn (S.erase w) := by
                  simp [pairsOn, Finset.mem_erase, h2]
                simp only [ite_eq_right_of_eq_false _ _ (eq_false h1), h2, ite_true,
                  ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_add, add_zero]
                simpa [h2] using pair_step_expect_diag S w hw σ hσ x hx.1 p hp (Or.inr h2)
              · have hpU : p ∈ pairsOn (S.erase w) := by
                  simp only [pairsOn, Finset.mem_filter, Finset.mem_univ,
                    Finset.mem_erase, true_and]
                  exact ⟨⟨h1, hpm.1⟩, ⟨h2, hpm.2.1⟩, hpm.2.2⟩
                simp only [ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_right_of_eq_false _ _ (eq_false h2),
                  ite_eq_left_of_eq_true _ _ (eq_true hpU),
                  zero_add]
                exact pair_step_expect_off S w σ x p hpU
          rw [sum_congr rfl hsplit]
          simp only [sum_add_distrib]
          congr 1
          have hsubP : pairsOn (S.erase w) ⊆ pairsOn S := by
            intro p hp
            have hpm : p.1 ∈ S.erase w ∧ p.2 ∈ S.erase w ∧ p.1 < p.2 := by
              simpa [pairsOn] using hp
            simp only [pairsOn, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Finset.erase_subset w S hpm.1,
              Finset.erase_subset w S hpm.2.1, hpm.2.2⟩
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubP]
        have hw1 : ∑ w ∈ S, ∑ p ∈ pairsOn S,
            (if p.1 = w then pairGapR (σ p.1 p.2) (x p.1 p.2) else 0) =
            ∑ p ∈ pairsOn S, pairGapR (σ p.1 p.2) (x p.1 p.2) := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun p hp => ?_
          have hp1S : p.1 ∈ S := (by simpa [pairsOn] using hp : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2).1
          simp [hp1S]
        have hw2 : ∑ w ∈ S, ∑ p ∈ pairsOn S,
            (if p.2 = w then pairGapR (σ p.1 p.2) (x p.1 p.2) else 0) =
            ∑ p ∈ pairsOn S, pairGapR (σ p.1 p.2) (x p.1 p.2) := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun p hp => ?_
          have hp2S : p.2 ∈ S := (by simpa [pairsOn] using hp : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2).2.1
          simp [hp2S]
        have htri : ∑ w ∈ S, ∑ p ∈ pairsOn (S.erase w),
            edgeGapR (σ p.1 p.2) (σ w p.1) (σ w p.2) (x p.1 p.2) (x w p.1) (x w p.2) =
            ∑ t ∈ triplesOn S,
              triGapR (σ t.2.1 t.2.2) (σ t.1 t.2.2) (σ t.1 t.2.1)
                (x t.2.1 t.2.2) (x t.1 t.2.2) (x t.1 t.2.1) := by
          rw [tri_sum_id S (fun w u v =>
            edgeGapR (σ u v) (σ w u) (σ w v) (x u v) (x w u) (x w v))]
          refine sum_congr rfl fun t _ => ?_
          dsimp only [triGapR]
          rw [hσ t.2.1 t.1, hx.1 t.2.1 t.1, hσ t.2.2 t.1, hx.1 t.2.2 t.1,
            hσ t.2.2 t.2.1, hx.1 t.2.2 t.2.1]
          rw [edgeGapR_symm (σ t.2.1 t.2.2) (σ t.1 t.2.1) (σ t.1 t.2.2)]
          rw [edgeGapR_symm (σ t.1 t.2.1) (σ t.1 t.2.2) (σ t.2.1 t.2.2)]
          rw [edgeGapR_symm (σ t.1 t.2.2) (σ t.1 t.2.1) (σ t.2.1 t.2.2)]
          ac_rfl
        rw [sum_congr rfl hterm]
        simp only [sum_add_distrib]
        rw [hw1, hw2, htri]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · exact sum_nonneg fun p _ => pairGapR_nonneg _ _
            (hx.2.2.1 p.1 p.2).1 (hx.2.2.1 p.1 p.2).2
        · exact sum_nonneg fun p _ => pairGapR_nonneg _ _
            (hx.2.2.1 p.1 p.2).1 (hx.2.2.1 p.1 p.2).2
        · exact sum_nonneg fun t _ => triGapR_nonneg
            (σ t.2.1 t.2.2) (σ t.1 t.2.2) (σ t.1 t.2.1)
            (x t.2.1 t.2.2) (x t.1 t.2.2) (x t.1 t.2.1)
            (hx.2.2.1 t.2.1 t.2.2).1 (hx.2.2.1 t.2.1 t.2.2).2
            (hx.2.2.1 t.1 t.2.2).1 (hx.2.2.1 t.1 t.2.2).2
            (hx.2.2.1 t.1 t.2.1).1 (hx.2.2.1 t.1 t.2.1).2
            (by have h := hx.2.2.2 t.2.1 t.1 t.2.2; rwa [hx.1 t.2.1 t.1, add_comm] at h)
            (by have h := hx.2.2.2 t.1 t.2.1 t.2.2; rwa [add_comm (x t.1 t.2.1)] at h)
            (by have h := hx.2.2.2 t.1 t.2.2 t.2.1; rwa [hx.1 t.2.2 t.2.1, add_comm] at h)
      have hex : ∃ w ∈ S, ∃ T ∈ (S.erase w).powerset, 0 ≤ G w T := by
        by_contra hno
        have hlt : ∀ w ∈ S, ∀ T ∈ (S.erase w).powerset, G w T < 0 := fun w hw T hT =>
          lt_of_not_ge fun hge => hno ⟨w, hw, T, hT, hge⟩
        rcases hSne with ⟨w0, hw0⟩
        have hsum1 : ∑ T ∈ (S.erase w0).powerset,
            wt (S.erase w0) (fun z => fp (σ w0 z) (x w0 z)) T = 1 :=
          wt_sum_eq_one _ _
        have hposT : ∃ T0 ∈ (S.erase w0).powerset,
            0 < wt (S.erase w0) (fun z => fp (σ w0 z) (x w0 z)) T0 := by
          by_contra hn
          have hle0 : ∀ T ∈ (S.erase w0).powerset,
              wt (S.erase w0) (fun z => fp (σ w0 z) (x w0 z)) T ≤ 0 := fun T _ =>
            le_of_not_gt fun hgt => hn ⟨T, ‹_›, hgt⟩
          have hs0 := Finset.sum_nonpos hle0
          rw [hsum1] at hs0
          exact absurd hs0 (not_le.mpr zero_lt_one)
        rcases hposT with ⟨T0, hT0, hw0pos⟩
        have hwt_nn : ∀ w ∈ S, ∀ T ∈ (S.erase w).powerset,
            0 ≤ wt (S.erase w) (fun z => fp (σ w z) (x w z)) T := fun w _ T hT =>
          wt_nonneg _ _ (fun z _ => fp_bounds _ _ (hx.2.2.1 w z).1 (hx.2.2.1 w z).2) T hT
        have hw_nonpos : ∀ w ∈ S,
            ∑ T ∈ (S.erase w).powerset,
              wt (S.erase w) (fun z => fp (σ w z) (x w z)) T * G w T ≤ 0 := fun w hw =>
          Finset.sum_nonpos fun T hT =>
            mul_nonpos_of_nonneg_of_nonpos (hwt_nn w hw T hT) (le_of_lt (hlt w hw T hT))
        have hw0_neg : ∑ T ∈ (S.erase w0).powerset,
            wt (S.erase w0) (fun z => fp (σ w0 z) (x w0 z)) T * G w0 T < 0 := by
          have hsingle : wt (S.erase w0) (fun z => fp (σ w0 z) (x w0 z)) T0 * G w0 T0 < 0 :=
            mul_neg_of_pos_of_neg hw0pos (hlt w0 hw0 T0 hT0)
          have hrest : ∑ T ∈ (S.erase w0).powerset.erase T0,
              wt (S.erase w0) (fun z => fp (σ w0 z) (x w0 z)) T * G w0 T ≤ 0 :=
            Finset.sum_nonpos fun T hT =>
              mul_nonpos_of_nonneg_of_nonpos
                (hwt_nn w0 hw0 T (Finset.erase_subset _ _ hT))
                (le_of_lt (hlt w0 hw0 T (Finset.erase_subset _ _ hT)))
          rw [← Finset.add_sum_erase _ _ hT0]
          exact add_neg_of_neg_of_nonpos hsingle hrest
        have htot_neg : ∑ w ∈ S, ∑ T ∈ (S.erase w).powerset,
            wt (S.erase w) (fun z => fp (σ w z) (x w z)) T * G w T < 0 := by
          rw [← Finset.add_sum_erase _ _ hw0]
          exact add_neg_of_neg_of_nonpos hw0_neg
            (Finset.sum_nonpos fun w hw => hw_nonpos w (Finset.erase_subset _ _ hw))
        exact absurd hGsum (not_le.mpr htot_neg)
      rcases hex with ⟨w, hw, T, hT, hGnn⟩
      have hTcard : T.card < k := by
        have hsub := Finset.mem_powerset.mp hT
        exact (Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem hw).trans_eq hcard)
      obtain ⟨cT, hcT⟩ := ih T.card hTcard T rfl
      refine ⟨fun v => if v ∈ T then cT v + 1 else 0, ?_⟩
      have hTsub : T ⊆ S := (Finset.mem_powerset.mp hT).trans (Finset.erase_subset w S)
      rw [lpCostOn_step_eq S T hTsub σ cT]
      have h1 : (∑ p ∈ pairsOn S, stepCost T σ p) +
          lpCostOn T σ
            (Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.clusterMatrix cT) ≤
          (∑ p ∈ pairsOn S, stepCost T σ p) + (103 / 50 : ℝ) * lpCostOn T σ x :=
        add_le_add (le_refl _) hcT
      have h2 : (∑ p ∈ pairsOn S, stepCost T σ p) + (103 / 50 : ℝ) * lpCostOn T σ x ≤
          (103 / 50 : ℝ) * lpCostOn S σ x := by
        have hG0 : (∑ p ∈ pairsOn S, stepCost T σ p) + (103 / 50 : ℝ) * lpCostOn T σ x ≤
            (103 / 50 : ℝ) * lpCostOn S σ x := by
          have h1 : 0 ≤ (103 / 50 : ℝ) * lpCostOn S σ x - (∑ p ∈ pairsOn S, stepCost T σ p) -
              (103 / 50 : ℝ) * lpCostOn T σ x := hGnn
          have h2 := sub_nonneg.mp h1
          rw [add_comm]; exact le_sub_iff_add_le.mp h2
        exact hG0
      exact h1.trans h2

theorem solution :
    Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.Upper := by
  intro n σ hσ x hx
  obtain ⟨c, hc⟩ := pivot_exists σ hσ x hx n univ (Finset.card_fin n)
  refine ⟨c, ?_⟩
  rw [two06_eq]
  simpa [lpCostOn, pairsOn,
    Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.lpCost, lR] using hc

end Dm0016Upper

theorem BR.solution : Boundless.Problems.Curated.CorrelationClusteringStandardLPGap.Upper :=
  Dm0016Upper.solution
