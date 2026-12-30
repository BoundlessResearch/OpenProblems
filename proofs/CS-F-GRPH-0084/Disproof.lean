/-
Disproof of CS-F-GRPH-0084 (TxGraffiti Conjecture 3: independent domination
versus saturation in regular graphs).

We exhibit a 50-vertex 3-regular simple graph G (the 15-variable, 20-clause
3-SAT formula graph with 30 literal vertices and 20 clause vertices) whose
15 literal-pair edges form a maximal matching (giving saturationNumber G <= 15),
while an exact integer Farkas-dual branch-and-bound certificate (587 leaves)
verified purely in the Lean kernel establishes indepDominationNumber G >= 16.
-/
import Boundless.Problems.FC.TxGraffiti3

namespace TxGraffiti3Disproof

open SimpleGraph
open Boundless.Problems.FC.TxGraffiti3

private def pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | 15 => 32768
  | 16 => 65536
  | 17 => 131072
  | 18 => 262144
  | 19 => 524288
  | 20 => 1048576
  | 21 => 2097152
  | 22 => 4194304
  | 23 => 8388608
  | 24 => 16777216
  | 25 => 33554432
  | 26 => 67108864
  | 27 => 134217728
  | 28 => 268435456
  | 29 => 536870912
  | 30 => 1073741824
  | 31 => 2147483648
  | 32 => 4294967296
  | 33 => 8589934592
  | 34 => 17179869184
  | 35 => 34359738368
  | 36 => 68719476736
  | 37 => 137438953472
  | 38 => 274877906944
  | 39 => 549755813888
  | 40 => 1099511627776
  | 41 => 2199023255552
  | 42 => 4398046511104
  | 43 => 8796093022208
  | 44 => 17592186044416
  | 45 => 35184372088832
  | 46 => 70368744177664
  | 47 => 140737488355328
  | 48 => 281474976710656
  | 49 => 562949953421312
  | _ => 0

private def adjList : Nat → List Nat
  | 0 => [1, 38, 49]
  | 1 => [0, 30, 32]
  | 2 => [3, 40, 45]
  | 3 => [2, 33, 35]
  | 4 => [5, 35, 46]
  | 5 => [4, 36, 41]
  | 6 => [7, 31, 42]
  | 7 => [6, 39, 44]
  | 8 => [9, 34, 49]
  | 9 => [8, 36, 38]
  | 10 => [11, 34, 37]
  | 11 => [10, 33, 49]
  | 12 => [13, 39, 45]
  | 13 => [12, 43, 44]
  | 14 => [15, 42, 43]
  | 15 => [14, 40, 47]
  | 16 => [17, 32, 36]
  | 17 => [16, 30, 41]
  | 18 => [19, 31, 48]
  | 19 => [18, 42, 47]
  | 20 => [21, 30, 38]
  | 21 => [20, 41, 46]
  | 22 => [23, 37, 40]
  | 23 => [22, 47, 48]
  | 24 => [25, 31, 44]
  | 25 => [24, 43, 48]
  | 26 => [27, 32, 46]
  | 27 => [26, 33, 45]
  | 28 => [29, 37, 39]
  | 29 => [28, 34, 35]
  | 30 => [1, 17, 20]
  | 31 => [6, 18, 24]
  | 32 => [1, 16, 26]
  | 33 => [3, 11, 27]
  | 34 => [8, 10, 29]
  | 35 => [3, 4, 29]
  | 36 => [5, 9, 16]
  | 37 => [10, 22, 28]
  | 38 => [0, 9, 20]
  | 39 => [7, 12, 28]
  | 40 => [2, 15, 22]
  | 41 => [5, 17, 21]
  | 42 => [6, 14, 19]
  | 43 => [13, 14, 25]
  | 44 => [7, 13, 24]
  | 45 => [2, 12, 27]
  | 46 => [4, 21, 26]
  | 47 => [15, 19, 23]
  | 48 => [18, 23, 25]
  | _ => [0, 8, 11]

private def closedNb : Nat → List Nat
  | 0 => [0, 1, 38, 49]
  | 1 => [1, 0, 30, 32]
  | 2 => [2, 3, 40, 45]
  | 3 => [3, 2, 33, 35]
  | 4 => [4, 5, 35, 46]
  | 5 => [5, 4, 36, 41]
  | 6 => [6, 7, 31, 42]
  | 7 => [7, 6, 39, 44]
  | 8 => [8, 9, 34, 49]
  | 9 => [9, 8, 36, 38]
  | 10 => [10, 11, 34, 37]
  | 11 => [11, 10, 33, 49]
  | 12 => [12, 13, 39, 45]
  | 13 => [13, 12, 43, 44]
  | 14 => [14, 15, 42, 43]
  | 15 => [15, 14, 40, 47]
  | 16 => [16, 17, 32, 36]
  | 17 => [17, 16, 30, 41]
  | 18 => [18, 19, 31, 48]
  | 19 => [19, 18, 42, 47]
  | 20 => [20, 21, 30, 38]
  | 21 => [21, 20, 41, 46]
  | 22 => [22, 23, 37, 40]
  | 23 => [23, 22, 47, 48]
  | 24 => [24, 25, 31, 44]
  | 25 => [25, 24, 43, 48]
  | 26 => [26, 27, 32, 46]
  | 27 => [27, 26, 33, 45]
  | 28 => [28, 29, 37, 39]
  | 29 => [29, 28, 34, 35]
  | 30 => [30, 1, 17, 20]
  | 31 => [31, 6, 18, 24]
  | 32 => [32, 1, 16, 26]
  | 33 => [33, 3, 11, 27]
  | 34 => [34, 8, 10, 29]
  | 35 => [35, 3, 4, 29]
  | 36 => [36, 5, 9, 16]
  | 37 => [37, 10, 22, 28]
  | 38 => [38, 0, 9, 20]
  | 39 => [39, 7, 12, 28]
  | 40 => [40, 2, 15, 22]
  | 41 => [41, 5, 17, 21]
  | 42 => [42, 6, 14, 19]
  | 43 => [43, 13, 14, 25]
  | 44 => [44, 7, 13, 24]
  | 45 => [45, 2, 12, 27]
  | 46 => [46, 4, 21, 26]
  | 47 => [47, 15, 19, 23]
  | 48 => [48, 18, 23, 25]
  | _ => [49, 0, 8, 11]

private def cnbMask : Nat → Nat
  | 0 => 563224831328259
  | 1 => 5368709123
  | 2 => 36283883716620
  | 3 => 42949672972
  | 4 => 70403103916080
  | 5 => 2267742732336
  | 6 => 4400193994944
  | 7 => 18141941858496
  | 8 => 562967133291264
  | 9 => 343597384448
  | 10 => 154618825728
  | 11 => 562958543358976
  | 12 => 35734127915008
  | 13 => 26388279078912
  | 14 => 13194139582464
  | 15 => 141837000032256
  | 16 => 73014640640
  | 17 => 2200097193984
  | 18 => 281477124980736
  | 19 => 145135535652864
  | 20 => 275954794496
  | 21 => 72567770578944
  | 22 => 1236963164160
  | 23 => 422212477648896
  | 24 => 17594383859712
  | 25 => 290271120064512
  | 26 => 70373240471552
  | 27 => 35193163350016
  | 28 => 688000073728
  | 29 => 52344913920
  | 30 => 1074921474
  | 31 => 2164523072
  | 32 => 4362141698
  | 33 => 8724154376
  | 34 => 17716741376
  | 35 => 34896609304
  | 36 => 68719542816
  | 37 => 137711584256
  | 38 => 274878956033
  | 39 => 550024253568
  | 40 => 1099515854852
  | 41 => 2199025483808
  | 42 => 4398047051840
  | 43 => 8796126601216
  | 44 => 17592202829952
  | 45 => 35184506310660
  | 46 => 70368813383696
  | 47 => 140737497300992
  | 48 => 281475018915840
  | _ => 562949953423617

private def hasBit (m i : Nat) : Bool := Nat.testBit m i

private def addBit (m i : Nat) : Nat := m ||| pow2 i

private def addListBits (m : Nat) : List Nat → Nat
  | [] => m
  | x :: xs => addListBits (addBit m x) xs

private def leB (a b : Nat) : Bool := Nat.beq (a - b) 0
private def ltB (a b : Nat) : Bool := Nat.beq ((a + 1) - b) 0

private def adjBool (u v : Fin 50) : Bool :=
  hasBit (cnbMask u.val) v.val && !Nat.beq u.val v.val

private theorem adjBool_symm : ∀ u v : Fin 50, adjBool u v = adjBool v u := by
  decide

private theorem adjBool_irrefl : ∀ u : Fin 50, adjBool u u = false := by
  decide

private def G : SimpleGraph (Fin 50) where
  Adj u v := adjBool u v = true
  symm := by
    constructor
    intro u v h
    rw [adjBool_symm]
    exact h
  loopless := by
    constructor
    intro u h
    rw [adjBool_irrefl] at h
    exact Bool.noConfusion h

private instance : DecidableRel G.Adj :=
  fun u v => inferInstanceAs (Decidable (adjBool u v = true))

private theorem G_deg : ∀ v : Fin 50, G.degree v = 3 := by
  decide

-- Part 1: Upper bound saturationNumber G <= 15 via the 15 literal-pair edges.

private def pairEdge (i : Fin 15) : Sym2 (Fin 50) :=
  s(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)

private def matchM : Finset (Sym2 (Fin 50)) :=
  (Finset.univ : Finset (Fin 15)).image pairEdge

private theorem pairEdge_inj : Function.Injective pairEdge := by
  intro i j hij
  have h := Sym2.eq_iff.mp hij
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · have : 2 * i.val = 2 * j.val := congrArg Fin.val h1
    exact Fin.ext (by omega)
  · have : 2 * i.val = 2 * j.val + 1 := congrArg Fin.val h1
    omega

private theorem matchM_card : matchM.card = 15 := by
  rw [matchM, Finset.card_image_of_injective _ pairEdge_inj, Finset.card_fin]

private theorem pairEdge_adj :
    ∀ i : Fin 15, adjBool ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = true := by
  decide

private theorem adj_has_lt30 :
    ∀ u v : Fin 50, adjBool u v = true → u.val < 30 ∨ v.val < 30 := by
  decide

private theorem matchM_isEdgeMatching : IsEdgeMatching G matchM := by
  constructor
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact pairEdge_adj i
  · intro e1 he1 e2 he2
    rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨j, _, rfl⟩
    by_cases hij : i = j
    · left; rw [hij]
    · right
      intro v ⟨hv1, hv2⟩
      have h1 := Sym2.mem_iff.mp hv1
      have h2 := Sym2.mem_iff.mp hv2
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
        (have hv := congrArg Fin.val h2; dsimp only at hv; omega)

private theorem mem_pairEdge_of_lt30 (u : Fin 50) (hu : u.val < 30) :
    u ∈ pairEdge ⟨u.val / 2, by omega⟩ := by
  rw [pairEdge, Sym2.mem_iff]
  by_cases heven : u.val % 2 = 0
  · left; exact Fin.ext (by dsimp only; omega)
  · right; exact Fin.ext (by dsimp only; omega)

private theorem matchM_isMaximal : IsMaximalEdgeMatching G matchM := by
  refine ⟨matchM_isEdgeMatching, ?_⟩
  intro e he hnotM hmatch
  induction e using Sym2.ind with
  | _ u v =>
    have huv : adjBool u v = true := he
    rcases adj_has_lt30 u v huv with hu | hv
    · let i : Fin 15 := ⟨u.val / 2, by omega⟩
      have hpi : pairEdge i ∈ matchM := Finset.mem_image_of_mem pairEdge (Finset.mem_univ i)
      have hdisj := hmatch.2 s(u, v) (Finset.mem_insert_self _ _) (pairEdge i)
        (Finset.mem_insert_of_mem hpi)
      rcases hdisj with heq | hno
      · exact hnotM (heq ▸ hpi)
      · exact hno u ⟨Sym2.mem_mk_left u v, mem_pairEdge_of_lt30 u hu⟩
    · let i : Fin 15 := ⟨v.val / 2, by omega⟩
      have hpi : pairEdge i ∈ matchM := Finset.mem_image_of_mem pairEdge (Finset.mem_univ i)
      have hdisj := hmatch.2 s(u, v) (Finset.mem_insert_self _ _) (pairEdge i)
        (Finset.mem_insert_of_mem hpi)
      rcases hdisj with heq | hno
      · exact hnotM (heq ▸ hpi)
      · exact hno v ⟨Sym2.mem_mk_right u v, mem_pairEdge_of_lt30 v hv⟩

private theorem sat_le_15 : saturationNumber G ≤ 15 :=
  Nat.sInf_le ⟨matchM, matchM_isMaximal, matchM_card⟩

-- Part 2: Explicit 16-vertex independent dominating set witness (nonemptiness).

private def witList : List (Fin 50) :=
  [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨30, by omega⟩, ⟨31, by omega⟩, ⟨32, by omega⟩, ⟨33, by omega⟩, ⟨35, by omega⟩, ⟨37, by omega⟩, ⟨42, by omega⟩, ⟨46, by omega⟩, ⟨48, by omega⟩]

private def witD : Finset (Fin 50) := witList.toFinset

private theorem witD_card : witD.card = 16 := by
  decide

private theorem witD_indep_bool :
    ∀ u ∈ witD, ∀ v ∈ witD, u ≠ v → adjBool u v = false := by
  decide

private theorem witD_dom_bool :
    ∀ v : Fin 50, v ∈ witD ∨ ∃ w ∈ witD, adjBool v w = true := by
  decide

private theorem exists_ids_16 : ∃ D : Finset (Fin 50), IsNIndepDominatingSet G 16 D := by
  refine ⟨witD, ⟨?_, ?_, witD_card⟩⟩
  · intro u hu v hv huv hadj
    have hfalse := witD_indep_bool u hu v hv huv
    change adjBool u v = true at hadj
    rw [hfalse] at hadj
    exact Bool.noConfusion hadj
  · intro v
    exact witD_dom_bool v

-- Part 3: Pure-kernel integer Farkas-dual branch-and-bound certificate for i(G) >= 16.

private def allNotIn (inM : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (!hasBit inM x) && allNotIn inM xs

private def allOtherOut (w outM : Nat) : List Nat → Bool
  | [] => true
  | u :: us => (Nat.beq u w || hasBit outM u) && allOtherOut w outM us

private def sumA : List (Nat × Nat) → Nat
  | [] => 0
  | (_, a) :: xs => a + sumA xs

private def sumB : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, b) :: xs => b + sumB xs

private def sumAAt (w : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (v, a) :: xs => (if hasBit (cnbMask v) w then a else 0) + sumAAt w xs

private def sumBAt (w : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (a, b, wt) :: xs => (if Nat.beq w a || Nat.beq w b then wt else 0) + sumBAt w xs

private def checkDomW (inM : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (v, _) :: xs => ltB v 50 && allNotIn inM (closedNb v) && checkDomW inM xs

private def checkEdgeW : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (a, b, _) :: xs =>
    ltB a 50 && ltB b 50 && hasBit (cnbMask a) b && (!Nat.beq a b) && checkEdgeW xs

private def checkFreeVerts (inM outM M : Nat)
    (dw : List (Nat × Nat)) (ew : List (Nat × Nat × Nat)) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let ok := if hasBit inM n || hasBit outM n then true
              else leB (sumAAt n dw) (M + sumBAt n ew)
    ok && checkFreeVerts inM outM M dw ew n

private inductive C where
  | fk : Nat → List (Nat × Nat) → List (Nat × Nat × Nat) → C
  | fc : Nat → Nat → C → C
  | br : Nat → C → C → C

private def checkC (inM outM k : Nat) : C → Bool
  | C.fk M dw ew =>
    checkDomW inM dw && checkEdgeW ew &&
    checkFreeVerts inM outM M dw ew 50 &&
    ltB ((15 - k) * M + sumB ew) (sumA dw)
  | C.fc v w t =>
    ltB v 50 && ltB w 50 &&
    allNotIn inM (closedNb v) &&
    hasBit (cnbMask v) w &&
    (!hasBit inM w) && (!hasBit outM w) &&
    allOtherOut w outM (closedNb v) &&
    checkC (addBit inM w) (addListBits outM (adjList w)) (k + 1) t
  | C.br w tIn tOut =>
    ltB w 50 && (!hasBit inM w) && (!hasBit outM w) &&
    checkC (addBit inM w) (addListBits outM (adjList w)) (k + 1) tIn &&
    checkC inM (addBit outM w) k tOut

private theorem pow2_eq : ∀ i : Fin 50, pow2 i.val = 2 ^ i.val := by
  decide

private theorem cnbMask_iff_mem_closedNb :
    ∀ u v : Fin 50, hasBit (cnbMask u.val) v.val = true ↔ v.val ∈ closedNb u.val := by
  decide

private theorem adjList_iff_adj :
    ∀ u v : Fin 50, v.val ∈ adjList u.val ↔ adjBool u v = true := by
  decide

private theorem self_mem_closedNb :
    ∀ u : Fin 50, u.val ∈ closedNb u.val := by
  decide

private theorem adj_mem_closedNb :
    ∀ u v : Fin 50, adjBool u v = true → v.val ∈ closedNb u.val := by
  decide

private theorem adjList_lt50 :
    ∀ u : Fin 50, ∀ x ∈ adjList u.val, x < 50 := by
  decide

private theorem leB_true {a b : Nat} (h : leB a b = true) : a ≤ b := by
  have h0 : a - b = 0 := Nat.eq_of_beq_eq_true h
  omega

private theorem ltB_true {a b : Nat} (h : ltB a b = true) : a < b := by
  have h0 : (a + 1) - b = 0 := Nat.eq_of_beq_eq_true h
  omega

private theorem hasBit_addBit {m i j : Nat} (hi : i < 50) :
    hasBit (addBit m i) j = (hasBit m j || decide (i = j)) := by
  unfold hasBit addBit
  rw [pow2_eq ⟨i, hi⟩, Nat.testBit_or, Nat.testBit_two_pow]

private theorem hasBit_addListBits_of_lt50 (m : Nat) (xs : List Nat) (hxs : ∀ x ∈ xs, x < 50)
    (j : Nat) :
    hasBit (addListBits m xs) j = true ↔ hasBit m j = true ∨ j ∈ xs := by
  induction xs generalizing m with
  | nil => simp [addListBits]
  | cons x xs ih =>
    simp only [addListBits]
    have hx : x < 50 := hxs x (List.mem_cons.mpr (Or.inl rfl))
    have hxs' : ∀ y ∈ xs, y < 50 := fun y hy => hxs y (List.mem_cons.mpr (Or.inr hy))
    rw [ih (addBit m x) hxs', hasBit_addBit hx]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((hm | rfl) | hmem)
      · exact Or.inl hm
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hmem)
    · rintro (hm | (rfl | hmem))
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hmem

private theorem allNotIn_spec {inM : Nat} {xs : List Nat}
    (h : allNotIn inM xs = true) : ∀ x ∈ xs, hasBit inM x = false := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allNotIn, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

private theorem allOtherOut_spec {w outM : Nat} {xs : List Nat}
    (h : allOtherOut w outM xs = true) :
    ∀ u ∈ xs, u ≠ w → hasBit outM u = true := by
  induction xs with
  | nil => intro u hu; cases hu
  | cons y ys ih =>
    simp only [allOtherOut, Bool.and_eq_true, Bool.or_eq_true] at h
    intro u hu hne
    rcases List.mem_cons.mp hu with rfl | hmem
    · rcases h.1 with hbeq | hout
      · exact absurd (Nat.eq_of_beq_eq_true hbeq) hne
      · exact hout
    · exact ih h.2 u hmem hne

private theorem checkFreeVerts_spec {inM outM M : Nat}
    {dw : List (Nat × Nat)} {ew : List (Nat × Nat × Nat)} :
    ∀ n : Nat, checkFreeVerts inM outM M dw ew n = true →
      ∀ w : Nat, w < n → hasBit inM w = false → hasBit outM w = false →
        sumAAt w dw ≤ M + sumBAt w ew := by
  intro n
  induction n with
  | zero => intro _ w hw; omega
  | succ n ih =>
    intro h w hw hin hout
    simp only [checkFreeVerts, Bool.and_eq_true] at h
    by_cases heq : w = n
    · subst heq
      have h1 := h.1
      rw [hin, hout] at h1
      exact leB_true h1
    · exact ih h.2 w (by omega) hin hout

private def inSet (inM : Nat) : Finset (Fin 50) :=
  Finset.univ.filter (fun x : Fin 50 => hasBit inM x.val = true)

private theorem inSet_addBit {inM w : Nat} (hw : w < 50) :
    inSet (addBit inM w) = insert ⟨w, hw⟩ (inSet inM) := by
  ext x
  simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    hasBit_addBit hw, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (Fin.ext h.symm)
  · rintro (rfl | h)
    · exact Or.inr rfl
    · exact Or.inl h

private theorem card_inSet_addBit {inM w : Nat} (hw : w < 50) (hnot : hasBit inM w = false) :
    (inSet (addBit inM w)).card = (inSet inM).card + 1 := by
  rw [inSet_addBit hw]
  have hnm : ⟨w, hw⟩ ∉ inSet inM := by
    simp [inSet, hnot]
  rw [Finset.card_insert_eq_ite]; simp [hnm]

private theorem single_le_sum_nat {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → Nat) {a : α} (ha : a ∈ s) : f a ≤ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => cases ha
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hat
    · omega
    · have := ih hat
      omega

private theorem sum_le_sum_nat {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → Nat) (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have h1 : f b ≤ g b := h b (Finset.mem_insert_self b t)
    have h2 : ∑ x ∈ t, f x ≤ ∑ x ∈ t, g x := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

private theorem sumA_le_sum_sumAAt
    (R : Finset (Fin 50))
    (dw : List (Nat × Nat))
    (hcov : ∀ p ∈ dw, ∃ w ∈ R, hasBit (cnbMask p.1) w.val = true) :
    sumA dw ≤ ∑ w ∈ R, sumAAt w.val dw := by
  induction dw with
  | nil => simp [sumA, sumAAt]
  | cons p xs ih =>
    rcases p with ⟨v, a⟩
    simp only [sumA, sumAAt, Finset.sum_add_distrib]
    have h1 : a ≤ ∑ w ∈ R, (if hasBit (cnbMask v) w.val = true then a else 0) := by
      rcases hcov (v, a) (List.mem_cons.mpr (Or.inl rfl)) with ⟨w, hwR, hbw⟩
      calc a = (if hasBit (cnbMask v) w.val = true then a else 0) := by simp [hbw]
        _ ≤ ∑ u ∈ R, (if hasBit (cnbMask v) u.val = true then a else 0) :=
          single_le_sum_nat R (fun u => if hasBit (cnbMask v) u.val = true then a else 0) hwR
    have h2 : sumA xs ≤ ∑ w ∈ R, sumAAt w.val xs :=
      ih (fun q hq => hcov q (List.mem_cons.mpr (Or.inr hq)))
    exact Nat.add_le_add h1 h2

private theorem sum_sumBAt_le_sumB
    (R : Finset (Fin 50))
    (hR_indep : G.IsIndepSet (R : Set (Fin 50)))
    (ew : List (Nat × Nat × Nat))
    (he : checkEdgeW ew = true) :
    ∑ w ∈ R, sumBAt w.val ew ≤ sumB ew := by
  induction ew with
  | nil => simp [sumB, sumBAt]
  | cons e xs ih =>
    rcases e with ⟨a, b, wt⟩
    simp only [checkEdgeW, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at he
    rcases he with ⟨ha, hb, hmask, hne, hxs⟩
    have ha50 : a < 50 := ltB_true ha
    have hb50 : b < 50 := ltB_true hb
    have hab_ne : a ≠ b := fun h => by
      have : Nat.beq a b = true := by rw [h]; exact Nat.beq_refl b
      rw [this] at hne
      exact Bool.noConfusion hne
    have hadj : G.Adj ⟨a, ha50⟩ ⟨b, hb50⟩ := by
      show adjBool ⟨a, ha50⟩ ⟨b, hb50⟩ = true
      simp only [adjBool, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hmask, hne⟩
    simp only [sumB, sumBAt, Finset.sum_add_distrib]
    have h1 : (∑ w ∈ R, (if (Nat.beq w.val a || Nat.beq w.val b) = true then wt else 0)) ≤ wt := by
      let fa : Fin 50 := ⟨a, ha50⟩
      let fb : Fin 50 := ⟨b, hb50⟩
      have hnotboth : ¬ (fa ∈ R ∧ fb ∈ R) := by
        rintro ⟨hfa, hfb⟩
        exact hR_indep hfa hfb (fun h => hab_ne (congrArg Fin.val h)) hadj
      by_cases hfa : fa ∈ R
      · have hfb : fb ∉ R := fun h => hnotboth ⟨hfa, h⟩
        have heq : (∑ w ∈ R, (if (Nat.beq w.val a || Nat.beq w.val b) = true then wt else 0)) =
            (if (Nat.beq fa.val a || Nat.beq fa.val b) = true then wt else 0) := by
          apply Finset.sum_eq_single fa
          · intro w hwR hwne
            have hwa : Nat.beq w.val a = false := by
              cases h : Nat.beq w.val a
              · rfl
              · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) hwne
            have hwb : Nat.beq w.val b = false := by
              cases h : Nat.beq w.val b
              · rfl
              · have : w = fb := Fin.ext (Nat.eq_of_beq_eq_true h)
                exact absurd (this ▸ hwR) hfb
            simp [hwa, hwb]
          · intro h; exact absurd hfa h
        rw [heq]
        split_ifs <;> omega
      · by_cases hfb : fb ∈ R
        · have heq : (∑ w ∈ R, (if (Nat.beq w.val a || Nat.beq w.val b) = true then wt else 0)) =
              (if (Nat.beq fb.val a || Nat.beq fb.val b) = true then wt else 0) := by
            apply Finset.sum_eq_single fb
            · intro w hwR hwne
              have hwa : Nat.beq w.val a = false := by
                cases h : Nat.beq w.val a
                · rfl
                · have : w = fa := Fin.ext (Nat.eq_of_beq_eq_true h)
                  exact absurd (this ▸ hwR) hfa
              have hwb : Nat.beq w.val b = false := by
                cases h : Nat.beq w.val b
                · rfl
                · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) hwne
              simp [hwa, hwb]
            · intro h; exact absurd hfb h
          rw [heq]
          split_ifs <;> omega
        · have heq : (∑ w ∈ R, (if (Nat.beq w.val a || Nat.beq w.val b) = true then wt else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro w hwR
            have hwa : Nat.beq w.val a = false := by
              cases h : Nat.beq w.val a
              · rfl
              · have : w = fa := Fin.ext (Nat.eq_of_beq_eq_true h)
                exact absurd (this ▸ hwR) hfa
            have hwb : Nat.beq w.val b = false := by
              cases h : Nat.beq w.val b
              · rfl
              · have : w = fb := Fin.ext (Nat.eq_of_beq_eq_true h)
                exact absurd (this ▸ hwR) hfb
            simp [hwa, hwb]
          omega
    have h2 := ih hxs
    exact Nat.add_le_add h1 h2

private theorem checkC_sound
    (D : Finset (Fin 50))
    (hIndep : G.IsIndepSet (D : Set (Fin 50)))
    (hDom : IsDominating G (D : Set (Fin 50)))
    (hCard : D.card ≤ 15) :
    ∀ (t : C) (inM outM k : Nat),
      (inSet inM).card = k →
      inSet inM ⊆ D →
      (∀ x : Fin 50, hasBit outM x.val = true → x ∉ D) →
      checkC inM outM k t = true → False := by
  intro t
  induction t with
  | fk M dw ew =>
    intro inM outM k hk hinD houtD hchk
    simp only [checkC, Bool.and_eq_true, and_assoc] at hchk
    rcases hchk with ⟨hdw, hew, hfree, hlt⟩
    let R : Finset (Fin 50) := D \ inSet inM
    have hRsub : R ⊆ D := Finset.sdiff_subset
    have hRcard : R.card ≤ 15 - k := by
      have h1 : R.card + (inSet inM).card = D.card := Finset.card_sdiff_add_card_eq_card hinD
      omega
    have hRindep : G.IsIndepSet (R : Set (Fin 50)) := by
      intro u hu v hv huv
      exact hIndep (hRsub hu) (hRsub hv) huv
    have hcov : ∀ p ∈ dw, ∃ w ∈ R, hasBit (cnbMask p.1) w.val = true := by
      have haux : ∀ l : List (Nat × Nat), checkDomW inM l = true →
          ∀ p ∈ l, ∃ w ∈ R, hasBit (cnbMask p.1) w.val = true := by
        intro l
        induction l with
        | nil => intro _ p hp; cases hp
        | cons q qs ih =>
          intro hq p hp
          simp only [checkDomW, Bool.and_eq_true, and_assoc] at hq
          rcases List.mem_cons.mp hp with rfl | hmem
          · have hv50 : p.1 < 50 := ltB_true hq.1
            let vf : Fin 50 := ⟨p.1, hv50⟩
            have hnotin := allNotIn_spec hq.2.1
            rcases hDom vf with hvD | ⟨w, hwD, hadj⟩
            · have hv_cnb : vf.val ∈ closedNb p.1 := self_mem_closedNb vf
              have hvR : vf ∈ R := by
                refine Finset.mem_sdiff.mpr ⟨hvD, ?_⟩
                simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
                have hfb := hnotin vf.val hv_cnb
                rw [hfb]
                exact Bool.noConfusion
              exact ⟨vf, hvR, (cnbMask_iff_mem_closedNb vf vf).mpr hv_cnb⟩
            · have hw_cnb : w.val ∈ closedNb p.1 := adj_mem_closedNb vf w hadj
              have hwR : w ∈ R := by
                refine Finset.mem_sdiff.mpr ⟨hwD, ?_⟩
                simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
                have hfb := hnotin w.val hw_cnb
                rw [hfb]
                exact Bool.noConfusion
              exact ⟨w, hwR, (cnbMask_iff_mem_closedNb vf w).mpr hw_cnb⟩
          · exact ih hq.2.2 p hmem
      exact haux dw hdw
    have hstep1 : sumA dw ≤ ∑ w ∈ R, sumAAt w.val dw := sumA_le_sum_sumAAt R dw hcov
    have hstep2 : ∑ w ∈ R, sumAAt w.val dw ≤ ∑ w ∈ R, (M + sumBAt w.val ew) := by
      apply sum_le_sum_nat
      intro w hwR
      have hwD : w ∈ D := (Finset.mem_sdiff.mp hwR).1
      have hwNotIn : hasBit inM w.val = false := by
        cases h : hasBit inM w.val
        · rfl
        · exfalso
          exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hwNotOut : hasBit outM w.val = false := by
        cases h : hasBit outM w.val
        · rfl
        · exact absurd hwD (houtD w h)
      exact checkFreeVerts_spec 50 hfree w.val w.isLt hwNotIn hwNotOut
    have hstep3 : ∑ w ∈ R, (M + sumBAt w.val ew) = R.card * M + ∑ w ∈ R, sumBAt w.val ew := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hstep4 : ∑ w ∈ R, sumBAt w.val ew ≤ sumB ew :=
      sum_sumBAt_le_sumB R hRindep ew hew
    have hstep5 : R.card * M ≤ (15 - k) * M := Nat.mul_le_mul_right M hRcard
    have hstrict : (15 - k) * M + sumB ew < sumA dw := ltB_true hlt
    omega
  | fc v w sub ih =>
    intro inM outM k hk hinD houtD hchk
    simp only [checkC, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hchk
    rcases hchk with ⟨hv, hw, hnotin, hwcnb, hwnin, hwnout, hother, hsub⟩
    have hv50 : v < 50 := ltB_true hv
    have hw50 : w < 50 := ltB_true hw
    let vf : Fin 50 := ⟨v, hv50⟩
    let wf : Fin 50 := ⟨w, hw50⟩
    have hwD : wf ∈ D := by
      have houtSpec := allOtherOut_spec hother
      rcases hDom vf with hvD | ⟨u, huD, hadj⟩
      · by_cases hvw : v = w
        · have : vf = wf := Fin.ext hvw
          exact this ▸ hvD
        · exfalso
          exact houtD vf (houtSpec v (self_mem_closedNb vf) hvw) hvD
      · have hu_cnb : u.val ∈ closedNb v := adj_mem_closedNb vf u hadj
        by_cases huw : u.val = w
        · have : u = wf := Fin.ext huw
          exact this ▸ huD
        · exfalso
          exact houtD u (houtSpec u.val hu_cnb huw) huD
    have hk' : (inSet (addBit inM w)).card = k + 1 := by
      rw [card_inSet_addBit hw50 hwnin, hk]
    have hinD' : inSet (addBit inM w) ⊆ D := by
      rw [inSet_addBit hw50]
      exact Finset.insert_subset hwD hinD
    have houtD' : ∀ x : Fin 50, hasBit (addListBits outM (adjList w)) x.val = true → x ∉ D := by
      intro x hx hxD
      rw [hasBit_addListBits_of_lt50 outM (adjList w) (adjList_lt50 wf)] at hx
      rcases hx with hout | hadj
      · exact houtD x hout hxD
      · have hGadj : G.Adj wf x := (adjList_iff_adj wf x).mp hadj
        have hne : wf ≠ x := G.ne_of_adj hGadj
        exact hIndep hwD hxD hne hGadj
    exact ih (addBit inM w) (addListBits outM (adjList w)) (k + 1) hk' hinD' houtD' hsub
  | br w tIn tOut ihi iho =>
    intro inM outM k hk hinD houtD hchk
    simp only [checkC, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hchk
    rcases hchk with ⟨hw, hwnin, hwnout, hti, hto⟩
    have hw50 : w < 50 := ltB_true hw
    let wf : Fin 50 := ⟨w, hw50⟩
    by_cases hwD : wf ∈ D
    · have hk' : (inSet (addBit inM w)).card = k + 1 := by
        rw [card_inSet_addBit hw50 hwnin, hk]
      have hinD' : inSet (addBit inM w) ⊆ D := by
        rw [inSet_addBit hw50]
        exact Finset.insert_subset hwD hinD
      have houtD' : ∀ x : Fin 50, hasBit (addListBits outM (adjList w)) x.val = true → x ∉ D := by
        intro x hx hxD
        rw [hasBit_addListBits_of_lt50 outM (adjList w) (adjList_lt50 wf)] at hx
        rcases hx with hout | hadj
        · exact houtD x hout hxD
        · have hGadj : G.Adj wf x := (adjList_iff_adj wf x).mp hadj
          have hne : wf ≠ x := G.ne_of_adj hGadj
          exact hIndep hwD hxD hne hGadj
      exact ihi (addBit inM w) (addListBits outM (adjList w)) (k + 1) hk' hinD' houtD' hti
    · have houtD' : ∀ x : Fin 50, hasBit (addBit outM w) x.val = true → x ∉ D := by
        intro x hx hxD
        rw [hasBit_addBit hw50, Bool.or_eq_true, decide_eq_true_eq] at hx
        rcases hx with hout | hwx
        · exact houtD x hout hxD
        · have : wf = x := Fin.ext hwx
          exact hwD (this ▸ hxD)
      exact iho inM (addBit outM w) k hk hinD houtD' hto

private theorem checkC_br_intro {inM outM k w : Nat} {tIn tOut : C}
    (hpre : (ltB w 50 && (!hasBit inM w) && (!hasBit outM w)) = true)
    (hi : checkC (addBit inM w) (addListBits outM (adjList w)) (k + 1) tIn = true)
    (ho : checkC inM (addBit outM w) k tOut = true) :
    checkC inM outM k (C.br w tIn tOut) = true := by
  simp only [checkC, hpre, hi, ho]
  rfl

private def sub_0 : C := C.br 7 (C.br 24 (C.br 8 (C.br 27 (C.fk 4 [(0,1),(3,4),(11,4),(16,3),(18,4),(22,4),(30,1),(32,1),(38,3),(46,4)] []) (C.br 37 (C.fk 60 [(0,24),(1,12),(11,60),(16,24),(17,24),(18,20),(19,20),(20,12),(21,12),(23,20),(26,12),(30,12),(32,12),(38,24),(40,60),(46,36),(47,20),(48,20)] []) (C.br 16 (C.br 2 (C.fk 4 [(0,2),(1,2),(10,2),(18,3),(20,2),(21,2),(22,2),(26,2),(27,2),(33,2),(37,2),(47,1),(48,1)] []) (C.fk 12 [(0,5),(1,5),(2,4),(3,8),(10,12),(18,4),(19,4),(20,5),(21,4),(23,4),(26,8),(27,4),(30,1),(38,1),(40,8),(47,4),(48,4)] [])) (C.br 26 (C.fc 16 17 (C.br 2 (C.fk 2 [(1,2),(18,1),(21,2),(33,2),(37,2),(47,1),(48,1)] []) (C.fk 2 [(1,2),(3,2),(10,2),(18,1),(21,2),(40,2),(47,1),(48,1)] []))) (C.fc 27 33 (C.fc 10 10 (C.fk 4 [(2,4),(17,4),(18,1),(19,1),(23,1),(32,4),(38,4),(46,4),(47,1),(48,1)] []))))))) (C.br 21 (C.br 10 (C.fk 12 [(2,4),(3,2),(9,12),(16,4),(17,2),(18,4),(19,4),(22,2),(23,4),(26,2),(27,4),(30,6),(32,6),(33,6),(40,6),(47,3),(48,3),(49,12)] []) (C.br 18 (C.fk 4 [(1,1),(2,4),(9,4),(11,1),(16,1),(17,3),(26,1),(27,3),(37,4),(47,4),(49,3)] []) (C.fk 4 [(1,1),(2,4),(9,4),(11,1),(16,1),(17,3),(19,4),(26,1),(27,3),(37,4),(48,4),(49,3)] []))) (C.br 0 (C.fc 8 9 (C.br 2 (C.fk 2 [(16,2),(18,1),(20,2),(33,2),(37,2),(46,2),(47,1),(48,1)] []) (C.fk 2 [(3,2),(10,2),(16,2),(18,1),(20,2),(40,2),(46,2),(47,1),(48,1)] []))) (C.br 3 (C.fk 2 [(0,1),(1,1),(8,1),(9,1),(10,2),(16,1),(17,1),(18,1),(21,2),(27,2),(40,2),(47,1),(48,1)] []) (C.br 9 (C.fk 2 [(0,2),(2,2),(16,2),(19,1),(20,2),(33,2),(37,2),(46,2),(47,1),(48,1)] []) (C.fc 8 49 (C.fc 9 38 (C.fc 21 46 (C.fk 6 [(1,2),(2,6),(10,6),(16,2),(17,2),(18,2),(19,2),(23,2),(27,6),(30,2),(32,2),(47,2),(48,2)] []))))))))) (C.br 1 (C.fk 4 [(2,3),(8,3),(10,1),(17,4),(20,3),(25,4),(26,3),(31,4),(33,1),(37,3),(38,1),(40,1),(46,1),(47,4),(49,1)] []) (C.fk 60 [(0,28),(1,24),(2,32),(8,28),(9,28),(10,28),(16,24),(17,24),(21,44),(25,60),(27,32),(30,12),(31,60),(32,12),(33,28),(37,32),(38,4),(40,28),(46,16),(47,60),(49,4)] []))) (C.br 8 (C.br 16 (C.br 0 (C.br 2 (C.fk 2 [(6,2),(19,1),(30,2),(33,2),(37,2),(44,2),(46,2),(47,1),(48,1)] []) (C.fk 2 [(3,2),(6,2),(10,2),(19,1),(30,2),(40,2),(44,2),(46,2),(47,1),(48,1)] [])) (C.br 2 (C.fk 2 [(1,2),(6,2),(19,1),(33,2),(37,2),(38,2),(44,2),(46,2),(47,1),(48,1)] []) (C.fk 2 [(1,2),(3,2),(6,2),(10,2),(19,1),(38,2),(40,2),(44,2),(46,2),(47,1),(48,1)] []))) (C.br 1 (C.fc 16 17 (C.br 2 (C.fk 2 [(6,2),(19,1),(33,2),(37,2),(38,2),(44,2),(46,2),(47,1),(48,1)] []) (C.fk 2 [(3,2),(6,2),(10,2),(19,1),(38,2),(40,2),(44,2),(46,2),(47,1),(48,1)] []))) (C.br 2 (C.fk 2 [(0,2),(6,2),(17,2),(19,1),(21,2),(32,2),(33,2),(37,2),(44,2),(47,1),(48,1)] []) (C.fk 2 [(0,2),(3,2),(6,2),(10,2),(17,2),(19,1),(21,2),(32,2),(40,2),(44,2),(47,1),(48,1)] [])))) (C.br 27 (C.br 0 (C.fc 8 9 (C.fk 1 [(3,1),(6,1),(11,1),(19,1),(22,1),(30,1),(32,1),(44,1),(46,1)] [])) (C.fk 6 [(1,2),(3,6),(6,6),(9,6),(16,2),(17,2),(19,3),(30,2),(32,2),(37,6),(44,6),(46,6),(47,3),(48,3),(49,6)] [])) (C.br 18 (C.fc 6 6 (C.fk 12 [(0,1),(1,4),(2,10),(8,4),(9,8),(10,2),(16,6),(17,6),(20,2),(21,10),(25,12),(26,2),(27,10),(33,2),(37,10),(40,2),(47,12),(49,7)] [])) (C.fk 61 [(0,20),(1,22),(2,39),(6,60),(8,22),(9,38),(10,21),(16,26),(17,26),(19,60),(20,3),(21,48),(26,3),(27,39),(30,9),(32,9),(33,21),(37,39),(40,21),(44,60),(46,9),(48,60),(49,18)] []))))

private theorem ok_0 : checkC 536891424 51247818252304 4 sub_0 = true := rfl

private def sub_1 : C := C.br 48 (C.fc 43 43 (C.br 46 (C.br 8 (C.fk 12 [(0,3),(1,3),(2,12),(6,4),(7,4),(16,6),(17,3),(20,3),(24,4),(27,12),(30,3),(31,4),(32,3),(37,12),(38,6),(44,4),(47,12)] []) (C.fk 12 [(1,2),(2,12),(6,4),(7,4),(8,2),(9,10),(10,2),(16,5),(17,2),(19,8),(20,2),(24,4),(27,12),(30,5),(31,4),(32,5),(37,10),(44,4),(47,4),(49,10)] [])) (C.br 8 (C.fk 4 [(0,4),(2,1),(3,3),(6,2),(10,3),(11,1),(15,2),(17,4),(21,4),(22,1),(24,2),(26,4),(42,2),(44,2),(47,2)] []) (C.fk 24 [(1,3),(2,9),(3,15),(6,12),(9,24),(11,3),(15,12),(16,3),(17,21),(21,24),(22,3),(24,12),(26,18),(27,6),(37,21),(42,12),(44,12),(47,12),(49,21)] [])))) (C.br 46 (C.br 16 (C.br 30 (C.fk 120 [(0,40),(2,105),(3,15),(6,17),(7,26),(8,40),(9,40),(10,95),(14,42),(15,15),(18,59),(19,10),(23,95),(24,17),(27,120),(31,26),(37,25),(38,40),(42,51),(43,78),(44,77),(48,25),(49,40)] [(11,33,15)]) (C.fk 6 [(1,6),(2,6),(6,1),(7,1),(8,6),(10,6),(14,2),(18,3),(19,1),(20,6),(23,6),(24,1),(27,6),(31,1),(42,2),(43,4),(44,4),(48,1)] [(23,47,1)])) (C.br 9 (C.fk 6 [(0,6),(2,6),(6,1),(7,1),(10,6),(14,2),(16,6),(18,3),(19,1),(20,6),(23,5),(24,1),(27,6),(31,1),(42,2),(43,4),(44,4),(48,1)] []) (C.fk 6 [(2,6),(6,1),(7,1),(8,6),(10,6),(14,2),(17,6),(18,3),(19,1),(23,6),(24,1),(27,6),(31,1),(32,6),(38,6),(42,2),(43,4),(44,4),(48,1)] [(23,47,1)]))) (C.br 30 (C.fc 21 21 (C.fk 120 [(0,40),(2,105),(3,15),(6,17),(7,26),(8,40),(9,40),(10,95),(14,42),(15,15),(16,120),(18,59),(19,10),(23,95),(24,17),(27,120),(31,26),(37,25),(38,40),(42,51),(43,78),(44,77),(48,25),(49,40)] [(11,33,15)])) (C.br 23 (C.fk 1001 [(0,436),(1,309),(2,182),(3,818),(6,182),(7,273),(8,436),(9,436),(14,182),(15,818),(17,1000),(18,364),(19,364),(21,873),(24,182),(26,691),(27,182),(31,273),(37,1000),(38,127),(42,273),(43,818),(44,545),(46,127),(49,127)] []) (C.br 0 (C.br 6 (C.fk 2 [(2,1),(3,1),(9,2),(10,1),(11,1),(14,1),(17,2),(18,1),(20,2),(22,1),(23,1),(26,2),(43,1),(44,2),(47,1),(48,1)] []) (C.fk 4 [(2,1),(3,3),(7,4),(9,4),(10,3),(11,1),(15,1),(17,4),(20,4),(22,1),(23,3),(26,4),(31,4),(42,4),(43,4)] [])) (C.br 8 (C.br 7 (C.fk 4 [(1,4),(2,1),(3,3),(10,3),(11,1),(15,1),(17,4),(22,1),(23,3),(31,4),(38,4),(42,4),(43,4),(46,4)] []) (C.fk 121 [(1,120),(2,59),(3,59),(6,53),(7,26),(10,59),(11,59),(14,53),(17,120),(18,41),(22,59),(23,56),(31,26),(33,3),(37,3),(38,120),(40,3),(42,15),(43,67),(44,94),(46,120),(47,64),(48,53)] [])) (C.fk 121 [(1,120),(2,67),(3,53),(7,27),(9,120),(10,53),(14,53),(15,53),(17,120),(18,40),(21,120),(23,53),(27,120),(31,27),(37,67),(42,67),(43,67),(44,93),(47,13),(48,53),(49,120)] [(11,33,53)]))))))

private theorem ok_1 : checkC 536875040 38053678702608 3 sub_1 = true := rfl

private def sub_2 : C := C.fc 4 4 (C.br 26 (C.br 0 (C.br 3 (C.br 10 (C.br 22 (C.br 25 (C.fk 4 [(8,4),(14,3),(18,1),(30,4),(31,3),(42,1),(44,4),(47,1)] []) (C.fk 2 [(6,1),(7,1),(8,2),(24,1),(30,2),(43,2),(47,2),(48,2)] [])) (C.br 47 (C.fc 22 40 (C.fk 12 [(6,2),(7,5),(8,12),(14,7),(18,5),(24,2),(25,2),(30,12),(31,2),(42,2),(43,2),(44,5),(48,5)] [])) (C.fk 6 [(6,1),(7,2),(8,6),(19,4),(23,6),(24,1),(30,6),(31,2),(40,6),(42,1),(43,5),(44,3)] []))) (C.fc 11 11 (C.br 25 (C.fk 4 [(8,4),(14,3),(18,1),(30,4),(31,3),(37,4),(42,1),(44,4),(47,1)] []) (C.fk 6 [(6,3),(7,2),(8,6),(15,1),(19,2),(24,3),(25,2),(30,6),(37,6),(40,2),(42,1),(43,4),(44,1),(47,3),(48,4)] [(22,23,2)])))) (C.br 15 (C.fc 2 2 (C.fk 6 [(6,2),(8,6),(18,2),(19,2),(30,6),(31,2),(33,6),(37,6),(42,2),(43,6),(44,4)] [])) (C.br 23 (C.fk 12 [(2,12),(6,2),(7,5),(8,12),(14,2),(18,5),(19,5),(24,2),(25,2),(30,12),(31,2),(33,12),(37,12),(42,2),(43,7),(44,5)] []) (C.fk 12 [(2,12),(6,2),(7,5),(8,12),(14,10),(24,2),(30,12),(31,5),(33,12),(37,12),(43,2),(44,5),(47,12),(48,7)] [])))) (C.br 25 (C.fk 4 [(1,4),(2,4),(14,3),(16,4),(18,1),(23,3),(31,3),(37,1),(38,4),(42,1),(44,4),(47,1),(49,4)] []) (C.fk 6 [(1,6),(2,5),(3,1),(6,3),(7,2),(15,1),(16,6),(19,2),(24,3),(25,2),(37,6),(38,6),(42,1),(43,4),(44,1),(47,3),(48,3),(49,6)] []))) (C.br 43 (C.fk 24 [(0,11),(2,3),(3,21),(6,9),(9,12),(11,1),(15,20),(17,12),(18,5),(22,1),(24,9),(26,23),(27,1),(30,12),(32,1),(36,11),(37,23),(38,1),(42,15),(44,15),(47,4),(48,19),(49,12)] []) (C.br 10 (C.br 0 (C.fk 6 [(2,6),(6,1),(7,3),(8,6),(14,3),(18,2),(19,1),(23,2),(24,1),(25,1),(27,6),(30,6),(31,2),(32,6),(43,3),(44,2),(47,3),(48,1)] []) (C.br 44 (C.fk 6 [(2,3),(3,3),(6,1),(14,2),(15,1),(17,3),(18,1),(19,1),(22,2),(23,1),(25,4),(26,3),(27,3),(30,3),(31,4),(32,3),(38,6),(42,1),(43,2),(47,3),(49,6)] []) (C.fk 12 [(2,6),(3,6),(7,10),(14,7),(15,1),(17,6),(18,5),(19,5),(22,5),(23,4),(24,5),(25,3),(26,6),(27,6),(30,6),(31,2),(32,6),(38,12),(43,4),(44,2),(47,2),(49,12)] []))) (C.br 11 (C.fc 27 27 (C.br 0 (C.fk 6 [(3,6),(6,1),(7,4),(8,6),(14,2),(15,3),(18,3),(19,2),(24,1),(25,3),(30,6),(31,1),(32,6),(37,6),(43,1),(44,1),(47,1)] []) (C.br 14 (C.fk 6 [(0,6),(3,6),(6,5),(8,6),(16,6),(19,2),(25,4),(31,1),(37,6),(44,1),(47,4),(48,2)] []) (C.fc 43 25 (C.fk 2 [(0,2),(3,2),(8,2),(14,1),(15,1),(16,2),(18,1),(23,1),(31,1),(37,1),(42,1),(44,2)] []))))) (C.fc 10 37 (C.br 7 (C.br 47 (C.fk 6 [(9,3),(11,3),(14,6),(17,3),(18,2),(24,2),(25,2),(26,3),(27,3),(30,3),(31,2),(32,3),(38,3),(40,6),(48,2),(49,3)] []) (C.fk 12 [(2,12),(9,6),(11,6),(14,7),(17,6),(18,2),(19,5),(23,7),(24,5),(25,2),(26,6),(27,6),(30,6),(31,5),(32,6),(38,6),(43,5),(47,5),(49,6)] [])) (C.br 1 (C.fc 26 27 (C.fc 11 49 (C.fk 4 [(3,4),(6,3),(7,1),(14,1),(17,4),(18,1),(23,1),(25,1),(38,4),(43,3),(44,3),(47,3)] []))) (C.fk 24 [(0,6),(2,24),(6,11),(7,8),(9,12),(11,6),(14,8),(18,8),(19,5),(23,8),(25,3),(26,6),(27,18),(30,24),(31,5),(32,18),(36,6),(38,6),(43,16),(44,16),(47,11),(48,5),(49,12)] []))))))))

private theorem ok_2 : checkC 538972160 108353704435744 3 sub_2 = true := rfl

private def sub_3 : C := C.br 43 (C.br 44 (C.br 6 (C.br 16 (C.fc 41 41 (C.fk 12 [(0,3),(1,3),(2,12),(4,12),(8,6),(9,3),(10,4),(18,4),(19,4),(20,3),(23,4),(27,12),(30,6),(37,8),(38,3),(47,4),(48,4),(49,3)] [])) (C.fk 60 [(0,9),(1,9),(2,28),(3,24),(4,60),(8,9),(10,11),(15,24),(16,9),(18,28),(19,4),(20,51),(21,9),(23,4),(27,28),(32,41),(33,7),(36,51),(37,49),(40,7),(41,51),(47,28),(48,28),(49,41)] [(26,46,9)])) (C.br 4 (C.fk 120 [(0,13),(1,27),(2,53),(3,53),(6,53),(8,27),(9,13),(10,27),(15,53),(16,27),(20,93),(21,27),(23,13),(26,53),(27,53),(31,67),(32,13),(33,13),(36,80),(37,93),(40,13),(41,93),(42,67),(47,53),(48,53),(49,80)] []) (C.fc 4 46 (C.fk 12 [(0,1),(1,3),(2,10),(3,2),(5,5),(6,2),(8,5),(9,1),(10,8),(15,2),(16,3),(20,7),(23,8),(27,12),(30,2),(31,10),(32,6),(36,3),(37,4),(38,3),(41,7),(42,10),(47,2),(48,2),(49,5)] [(11,33,2)])))) (C.br 18 (C.fc 24 24 (C.fk 120 [(0,7),(1,56),(2,99),(4,120),(7,120),(8,56),(9,7),(10,42),(16,42),(20,106),(23,21),(27,99),(32,21),(33,21),(36,56),(37,78),(40,21),(41,120),(47,99),(49,56)] [(17,30,42)])) (C.fk 60 [(0,5),(1,27),(2,44),(4,60),(7,60),(8,27),(9,5),(10,16),(16,16),(19,60),(20,49),(24,60),(27,44),(32,16),(33,16),(36,27),(37,44),(40,16),(41,60),(48,60),(49,27)] [(17,30,16)]))) (C.br 7 (C.br 27 (C.br 30 (C.fc 41 41 (C.fk 24 [(0,4),(3,24),(8,4),(9,10),(10,8),(11,6),(14,16),(18,7),(19,7),(22,6),(23,8),(24,8),(25,7),(31,8),(32,24),(37,10),(38,10),(42,1),(43,7),(46,24),(47,8),(48,1),(49,10)] [])) (C.br 22 (C.br 14 (C.fk 2 [(1,2),(3,2),(4,2),(8,2),(10,2),(20,2),(24,1),(31,1),(41,2),(47,2),(48,1)] []) (C.fc 43 25 (C.fk 1 [(1,1),(3,1),(4,1),(10,1),(15,1),(20,1),(31,1),(36,1),(41,1),(42,1)] []))) (C.br 0 (C.fc 20 20 (C.fk 2 [(3,2),(4,2),(8,2),(11,2),(14,1),(15,1),(18,1),(19,1),(22,1),(24,1),(25,1),(32,2),(41,2)] [])) (C.fk 12 [(1,12),(3,12),(4,12),(14,7),(18,2),(19,2),(20,12),(23,5),(24,5),(25,2),(31,5),(36,12),(37,12),(41,12),(42,2),(43,2),(47,5),(48,2),(49,12)] [])))) (C.br 47 (C.br 4 (C.br 2 (C.fk 12 [(0,7),(1,2),(8,2),(14,12),(18,4),(20,7),(21,2),(22,12),(24,4),(25,4),(26,10),(27,2),(30,2),(31,4),(33,10),(36,12),(41,10),(48,4),(49,2)] [(9,38,2)]) (C.fk 12 [(0,7),(1,2),(3,12),(8,2),(10,12),(14,12),(18,4),(20,7),(21,2),(24,4),(25,4),(26,10),(27,2),(30,2),(31,4),(36,12),(40,12),(41,10),(48,4),(49,2)] [(11,33,2),(9,38,2)])) (C.fc 4 46 (C.fc 27 33 (C.br 30 (C.fc 41 41 (C.fk 6 [(0,2),(2,6),(8,2),(9,2),(10,6),(14,6),(18,2),(24,2),(25,2),(31,2),(32,6),(38,2),(48,2),(49,2)] [])) (C.fk 6 [(1,3),(2,6),(5,2),(8,3),(10,6),(14,6),(16,1),(18,2),(20,5),(24,2),(25,2),(30,1),(31,2),(32,2),(36,3),(41,4),(48,2),(49,3)] []))))) (C.br 19 (C.fk 120 [(0,7),(1,56),(2,99),(4,120),(8,56),(9,7),(10,42),(14,99),(16,42),(20,106),(23,21),(27,99),(31,120),(32,21),(33,21),(36,56),(37,78),(40,21),(41,120),(43,21),(48,99),(49,56)] [(17,30,42)]) (C.br 14 (C.fc 19 18 (C.fc 47 23 (C.fk 24 [(0,4),(1,9),(4,22),(5,2),(8,9),(9,4),(16,2),(20,15),(25,24),(26,2),(27,11),(32,11),(33,13),(36,11),(37,24),(40,24),(41,22),(49,11)] []))) (C.fc 42 42 (C.fc 43 25 (C.fk 12 [(0,1),(1,4),(3,12),(4,12),(8,5),(9,1),(10,12),(15,12),(16,1),(20,9),(23,12),(27,5),(31,12),(32,7),(36,4),(38,1),(41,12),(49,5)] [(17,30,1),(11,33,5)]))))))) (C.br 9 (C.br 2 (C.br 31 (C.fc 7 44 (C.fk 12 [(0,5),(1,2),(4,10),(5,2),(11,2),(14,4),(15,4),(16,3),(19,4),(20,12),(22,2),(25,12),(26,2),(27,5),(32,5),(33,5),(37,10),(41,10),(42,4),(47,4),(49,5)] [(17,30,2)])) (C.br 0 (C.fk 2 [(4,2),(6,2),(15,1),(18,1),(20,2),(32,2),(33,2),(37,2),(41,2),(43,1),(44,2),(47,1),(48,1)] []) (C.fk 6 [(0,2),(1,2),(4,6),(6,6),(15,3),(16,2),(18,3),(20,6),(27,4),(32,2),(33,2),(37,6),(41,6),(43,3),(44,6),(47,3),(48,3),(49,4)] [(17,30,2)]))) (C.br 47 (C.fk 12 [(0,8),(3,12),(4,8),(5,4),(6,5),(7,5),(10,12),(14,7),(16,4),(18,5),(20,12),(25,2),(26,4),(27,4),(31,2),(32,4),(40,12),(41,8),(43,5),(44,7),(48,5),(49,4)] [(11,33,4)]) (C.br 1 (C.fc 20 20 (C.fk 6 [(3,6),(5,6),(6,4),(7,2),(15,4),(16,6),(18,2),(19,2),(25,2),(26,6),(37,6),(43,2),(44,4),(47,2),(48,2),(49,6)] [])) (C.br 11 (C.fc 0 0 (C.fc 3 3 (C.fk 6 [(4,6),(6,4),(7,2),(15,4),(18,2),(19,2),(20,6),(25,2),(27,6),(37,6),(41,6),(43,2),(44,4),(47,2),(48,2)] []))) (C.br 14 (C.fk 2 [(0,2),(3,2),(4,2),(6,2),(10,2),(19,1),(20,2),(32,2),(40,2),(41,2),(44,2),(47,1),(48,1)] []) (C.fc 43 25 (C.fc 44 44 (C.fk 4 [(0,4),(3,4),(4,4),(6,1),(10,4),(15,4),(18,1),(19,1),(20,4),(23,4),(31,1),(32,4),(41,4),(42,1)] [])))))))) (C.br 0 (C.fc 8 8 (C.fk 4 [(2,4),(4,4),(6,3),(7,1),(10,4),(14,1),(18,1),(20,4),(23,1),(25,1),(27,4),(36,4),(41,4),(43,3),(44,3),(47,3)] [])) (C.fk 4 [(1,4),(2,4),(4,4),(6,3),(7,1),(8,4),(10,4),(14,1),(18,1),(23,1),(25,1),(27,4),(36,4),(38,4),(41,4),(43,3),(44,3),(47,3)] []))))

private theorem ok_3 : checkC 536875008 35785938051104 2 sub_3 = true := rfl

private def sub_4 : C := C.fc 39 39 (C.br 2 (C.br 32 (C.br 24 (C.fk 12 [(0,4),(4,3),(5,3),(8,2),(9,4),(10,6),(13,12),(15,12),(17,4),(18,12),(20,1),(21,3),(22,6),(27,12),(30,6),(36,4),(38,2),(41,1),(46,6),(49,6)] []) (C.br 46 (C.fk 12 [(0,3),(5,6),(8,3),(9,3),(10,6),(14,8),(17,3),(18,4),(19,4),(20,3),(23,4),(24,4),(27,12),(30,6),(36,3),(37,6),(38,3),(41,3),(43,4),(44,8),(47,4),(48,4),(49,6)] []) (C.fk 6 [(0,3),(4,3),(9,3),(10,3),(14,4),(17,3),(18,2),(19,2),(21,3),(23,2),(24,2),(27,6),(30,3),(36,3),(37,3),(43,2),(44,4),(46,3),(47,2),(48,2),(49,3)] []))) (C.br 16 (C.br 5 (C.br 14 (C.fk 12 [(0,2),(1,5),(8,5),(9,5),(11,2),(13,12),(19,7),(20,2),(21,2),(22,2),(25,7),(26,2),(27,2),(30,5),(33,7),(37,10),(38,2),(46,7),(47,5),(48,5),(49,2)] []) (C.fk 60 [(0,13),(1,31),(8,26),(9,26),(10,15),(11,13),(14,30),(15,30),(18,45),(19,15),(20,13),(21,23),(22,45),(23,15),(24,30),(26,13),(27,23),(30,16),(33,24),(38,8),(43,30),(44,30),(46,24),(49,8)] [])) (C.fk 60 [(0,11),(1,16),(4,49),(5,11),(8,22),(9,22),(10,33),(11,11),(13,5),(14,31),(15,11),(18,24),(19,18),(20,11),(22,11),(23,13),(24,18),(25,5),(26,11),(27,49),(30,33),(37,16),(38,16),(41,49),(43,18),(44,36),(47,18),(48,18),(49,16)] [])) (C.br 1 (C.br 27 (C.fk 121 [(4,63),(5,21),(8,26),(9,21),(10,26),(11,21),(13,10),(14,63),(15,21),(16,42),(17,78),(18,47),(19,37),(20,63),(21,21),(22,21),(23,26),(24,37),(25,10),(36,37),(37,73),(38,37),(43,37),(44,73),(46,37),(47,37),(48,37),(49,73)] []) (C.fk 12 [(4,5),(5,5),(8,11),(10,4),(14,8),(16,5),(17,7),(18,4),(19,4),(20,12),(23,4),(24,4),(26,7),(27,5),(33,7),(36,1),(37,8),(43,4),(44,8),(47,4),(48,4),(49,1)] [])) (C.fc 32 26 (C.fk 4 [(1,4),(4,4),(8,4),(13,1),(14,1),(15,2),(16,4),(18,2),(19,1),(21,4),(24,1),(25,1),(33,4),(37,4),(43,1),(44,2),(47,1),(48,1)] []))))) (C.br 9 (C.fk 1001 [(0,889),(1,111),(3,1000),(4,556),(5,444),(10,889),(11,111),(14,528),(16,778),(17,222),(18,472),(19,472),(20,667),(21,333),(22,111),(23,472),(24,472),(26,111),(40,417),(43,472),(44,528),(45,1000),(47,56),(48,56)] [(27,33,111)]) (C.br 11 (C.fc 3 3 (C.fc 8 8 (C.fk 12 [(0,5),(1,4),(4,5),(5,4),(13,3),(14,3),(15,6),(16,7),(17,3),(18,6),(19,3),(20,4),(21,4),(24,3),(25,3),(30,1),(32,1),(36,1),(37,12),(38,3),(41,1),(43,3),(44,6),(45,12),(46,3),(47,3),(48,3)] []))) (C.br 10 (C.fk 120 [(0,26),(1,48),(3,120),(4,46),(5,32),(8,94),(9,26),(13,15),(14,45),(15,30),(16,45),(17,31),(18,60),(19,45),(20,22),(21,32),(22,60),(23,30),(24,45),(25,15),(30,19),(32,27),(36,17),(38,46),(40,30),(41,25),(43,45),(44,60),(45,120),(46,41),(47,15),(48,15)] []) (C.fc 10 37 (C.fk 12 [(0,1),(1,4),(3,12),(4,2),(5,4),(8,9),(9,3),(11,2),(14,6),(16,2),(17,4),(18,3),(19,9),(20,1),(21,1),(23,9),(24,6),(26,2),(30,3),(32,3),(36,3),(38,7),(40,12),(41,3),(43,6),(44,6),(45,12),(46,6)] [(27,33,2),(15,47,6)]))))))

private theorem ok_4 : checkC 536870976 4452002041984 2 sub_4 = true := rfl

private def sub_5 : C := C.br 49 (C.br 10 (C.br 38 (C.br 1 (C.fk 60 [(4,15),(5,15),(6,16),(12,16),(13,44),(15,52),(16,30),(17,15),(18,16),(19,20),(21,15),(22,60),(24,16),(25,32),(31,12),(33,60),(36,15),(39,44),(41,15),(42,24),(46,30),(48,12)] [(14,43,16),(23,47,12)]) (C.fk 61 [(1,17),(4,9),(5,26),(6,16),(12,16),(13,44),(15,52),(16,9),(18,16),(19,20),(21,26),(22,60),(24,16),(25,32),(30,43),(31,12),(32,34),(33,60),(36,17),(39,44),(41,9),(42,24),(46,26),(48,12)] [(14,43,16),(23,47,12)])) (C.br 7 (C.fc 12 13 (C.fk 6 [(1,2),(4,3),(5,1),(9,4),(14,3),(15,3),(16,1),(17,2),(18,3),(19,3),(20,1),(21,1),(22,6),(24,3),(25,3),(30,1),(32,3),(33,6),(38,2),(41,2),(46,2)] [])) (C.fc 39 39 (C.br 14 (C.fc 6 31 (C.fk 2 [(1,1),(4,1),(9,1),(17,1),(19,2),(22,2),(25,2),(32,1),(33,2),(38,1),(41,1),(44,2),(46,1)] [])) (C.fk 6 [(1,2),(4,3),(5,1),(9,4),(13,6),(15,6),(16,1),(17,2),(20,1),(21,1),(22,6),(30,1),(31,6),(32,3),(33,6),(38,2),(41,2),(42,6),(46,2)] []))))) (C.fc 10 37 (C.br 24 (C.br 38 (C.br 1 (C.br 16 (C.fk 24 [(4,8),(5,8),(6,7),(7,17),(12,7),(13,17),(14,7),(15,10),(18,7),(19,3),(21,8),(23,3),(33,24),(41,8),(42,7),(46,8),(47,7),(48,14)] []) (C.fk 12 [(6,3),(7,9),(12,3),(13,9),(14,3),(15,5),(17,12),(18,3),(19,2),(23,2),(33,12),(36,12),(42,3),(46,12),(47,3),(48,7)] [])) (C.br 14 (C.fc 6 7 (C.fc 12 13 (C.fk 24 [(1,7),(4,3),(5,10),(16,3),(18,8),(19,8),(21,10),(23,8),(30,17),(32,14),(33,24),(36,7),(41,3),(46,10),(47,8),(48,8)] []))) (C.fk 2 [(1,1),(5,1),(7,2),(13,2),(15,2),(21,1),(30,1),(32,1),(33,2),(36,1),(42,2),(46,1),(48,2)] []))) (C.br 14 (C.fc 6 7 (C.fc 12 13 (C.br 5 (C.fc 9 9 (C.fk 6 [(1,2),(16,2),(17,2),(18,2),(19,2),(21,4),(23,2),(30,2),(32,2),(33,6),(46,2),(47,2),(48,2)] [])) (C.fk 60 [(1,14),(4,51),(5,9),(9,42),(16,9),(17,14),(18,20),(19,20),(20,23),(21,9),(23,20),(30,9),(32,37),(33,60),(38,18),(41,28),(47,20),(48,20)] [])))) (C.fk 6 [(1,2),(4,3),(5,1),(7,6),(9,4),(13,6),(15,6),(16,1),(17,2),(20,1),(21,1),(30,1),(32,3),(33,6),(38,2),(41,2),(42,6),(46,2),(48,6)] []))) (C.br 38 (C.br 1 (C.br 16 (C.br 7 (C.fc 12 13 (C.fk 12 [(4,4),(5,4),(14,5),(15,2),(19,2),(21,4),(23,2),(24,2),(25,10),(31,10),(33,12),(41,4),(42,5),(46,4),(47,5)] [])) (C.fc 39 39 (C.fk 24 [(4,8),(5,8),(6,7),(14,3),(15,10),(19,3),(21,8),(25,21),(31,17),(33,24),(41,8),(42,10),(44,24),(46,8),(47,10),(48,3)] []))) (C.fk 24 [(12,7),(13,10),(14,3),(15,7),(17,24),(23,7),(24,7),(25,10),(31,17),(33,24),(36,24),(39,17),(42,14),(44,7),(46,24),(47,10),(48,7)] [])) (C.br 7 (C.fc 12 13 (C.fk 61 [(1,17),(4,9),(5,26),(14,24),(15,12),(16,9),(19,12),(21,26),(23,12),(24,12),(25,48),(30,43),(31,48),(32,34),(33,60),(36,17),(41,9),(42,24),(46,26),(47,24)] [])) (C.fc 39 39 (C.fk 61 [(1,17),(4,9),(5,26),(6,17),(14,9),(15,26),(16,9),(19,9),(21,26),(25,51),(30,43),(31,43),(32,34),(33,60),(36,17),(41,9),(42,26),(44,60),(46,26),(47,26),(48,9)] [])))) (C.br 7 (C.fc 12 13 (C.br 5 (C.fc 9 9 (C.fk 12 [(1,4),(14,5),(15,2),(16,4),(17,4),(19,2),(21,8),(23,2),(24,2),(25,10),(30,4),(31,10),(32,4),(33,12),(42,5),(46,4),(47,5)] [])) (C.br 27 (C.br 14 (C.fk 6 [(1,1),(4,5),(5,1),(9,4),(16,1),(17,1),(20,2),(21,1),(25,6),(30,1),(31,6),(32,4),(38,2),(41,3),(47,6)] []) (C.fk 6 [(1,1),(4,5),(5,1),(9,4),(15,6),(16,1),(17,1),(20,2),(21,1),(25,6),(30,1),(31,6),(32,4),(38,2),(41,3),(42,6)] [])) (C.fc 33 33 (C.fk 12 [(4,9),(5,3),(9,9),(14,5),(15,2),(17,3),(19,2),(20,6),(23,2),(24,2),(25,10),(26,3),(30,3),(31,10),(32,9),(38,3),(41,6),(42,5),(47,5)] []))))) (C.fc 39 39 (C.br 14 (C.fc 6 31 (C.fk 6 [(1,2),(4,3),(5,1),(9,4),(16,1),(17,2),(19,6),(20,1),(21,1),(25,6),(30,1),(32,3),(33,6),(38,2),(41,2),(44,6),(46,2)] [])) (C.fk 6 [(1,2),(4,3),(5,1),(9,4),(15,6),(16,1),(17,2),(20,1),(21,1),(25,6),(30,1),(31,6),(32,3),(33,6),(38,2),(41,2),(42,6),(44,6),(46,2)] [])))))))) (C.br 10 (C.br 27 (C.br 7 (C.fc 12 13 (C.br 14 (C.br 18 (C.br 1 (C.fc 49 8 (C.fk 4 [(4,1),(16,3),(25,4),(36,1),(38,4),(41,1),(46,3),(47,4)] [])) (C.fk 6 [(0,6),(4,2),(5,2),(8,6),(21,2),(25,6),(30,4),(32,6),(41,2),(46,2),(47,6)] [])) (C.br 1 (C.fc 49 8 (C.fk 4 [(4,1),(16,3),(19,4),(22,4),(31,4),(36,1),(38,4),(41,1),(46,3)] [])) (C.fk 6 [(0,6),(4,2),(5,2),(8,6),(19,6),(21,2),(22,6),(30,4),(31,6),(32,6),(41,2),(46,2)] []))) (C.br 1 (C.fc 49 8 (C.fk 4 [(4,1),(15,4),(16,3),(22,4),(25,4),(36,1),(38,4),(41,1),(42,4),(46,3)] [])) (C.fk 6 [(0,6),(4,2),(5,2),(8,6),(15,6),(21,2),(22,6),(24,6),(30,4),(32,6),(41,2),(42,6),(46,2)] [])))) (C.fc 39 39 (C.br 14 (C.fc 6 31 (C.fk 2 [(0,1),(1,1),(4,1),(5,1),(8,2),(16,1),(19,2),(20,1),(21,1),(22,2),(25,2),(44,2)] [])) (C.br 13 (C.fk 12 [(0,6),(1,3),(4,6),(5,4),(6,4),(8,10),(15,12),(16,7),(17,2),(18,4),(20,5),(21,4),(22,12),(24,4),(25,8),(30,1),(32,2),(36,1),(38,1),(41,1),(42,8),(46,2),(49,2)] []) (C.fk 12 [(0,6),(1,3),(4,6),(5,4),(6,6),(8,10),(15,12),(16,7),(17,2),(18,6),(20,5),(21,4),(22,12),(30,1),(32,2),(36,1),(38,1),(41,1),(42,6),(43,12),(44,12),(46,2),(49,2)] []))))) (C.fc 33 33 (C.br 38 (C.fc 8 8 (C.br 7 (C.fc 12 13 (C.fk 12 [(1,5),(5,5),(14,6),(15,6),(16,2),(17,2),(18,6),(19,6),(21,2),(22,12),(24,6),(25,6),(26,2),(30,5),(32,2),(36,5),(41,2),(46,7)] [])) (C.fc 39 39 (C.fk 61 [(1,24),(5,24),(6,40),(13,33),(15,60),(16,12),(17,12),(18,13),(19,20),(21,12),(22,60),(25,27),(26,12),(30,24),(31,7),(32,12),(36,24),(41,12),(44,27),(46,36),(48,20)] [(23,47,20)])))) (C.br 32 (C.fc 0 0 (C.fk 60 [(4,30),(5,15),(6,16),(8,60),(12,16),(13,44),(15,52),(17,15),(18,16),(19,20),(20,15),(21,15),(22,60),(24,16),(25,32),(30,30),(31,12),(39,44),(41,15),(42,24),(46,15),(48,12)] [(14,43,16),(23,47,12)])) (C.br 7 (C.fc 12 13 (C.fk 6 [(0,6),(4,2),(5,3),(8,6),(14,3),(15,3),(16,3),(17,2),(18,3),(19,3),(20,5),(22,6),(24,3),(25,3),(26,5),(32,1),(41,1)] [(1,30,1),(21,46,1)])) (C.fc 39 39 (C.fk 61 [(0,60),(4,18),(5,30),(6,40),(8,60),(13,33),(15,60),(16,30),(17,18),(18,13),(19,20),(20,54),(22,60),(25,27),(26,48),(31,7),(32,12),(41,12),(44,27),(48,20)] [(1,30,12),(21,46,6),(23,47,20)]))))))) (C.br 46 (C.br 5 (C.br 23 (C.fc 37 37 (C.fk 24 [(0,7),(1,3),(6,7),(8,17),(12,10),(13,12),(15,24),(16,14),(17,3),(18,7),(19,17),(20,10),(24,10),(25,12),(27,24),(30,7),(32,7),(38,7),(39,14),(44,2),(49,7)] [])) (C.br 18 (C.br 16 (C.fk 61 [(0,24),(1,12),(6,9),(8,48),(12,17),(13,26),(20,24),(22,60),(24,26),(25,26),(27,60),(30,24),(38,12),(39,43),(42,51),(43,9),(44,9),(47,60),(49,12)] []) (C.fk 24 [(0,8),(6,3),(8,16),(12,7),(13,10),(16,8),(17,16),(20,8),(22,24),(24,10),(25,10),(27,24),(32,16),(38,8),(39,17),(42,21),(43,3),(44,3),(47,24),(49,8)] [])) (C.br 7 (C.fc 12 13 (C.fk 24 [(0,7),(1,3),(8,17),(14,8),(15,8),(16,14),(17,3),(19,8),(20,10),(22,24),(27,24),(30,7),(31,24),(32,7),(38,7),(42,8),(47,8),(48,24),(49,7)] [])) (C.fc 39 39 (C.fk 120 [(0,34),(1,17),(6,24),(8,86),(13,96),(14,24),(15,48),(16,69),(17,17),(19,24),(20,51),(22,120),(27,120),(30,34),(31,96),(32,34),(38,34),(42,48),(44,24),(47,48),(48,120),(49,34)] []))))) (C.br 38 (C.fc 8 8 (C.fk 60 [(1,60),(6,16),(10,60),(12,16),(13,44),(15,22),(19,5),(23,16),(24,16),(25,16),(27,60),(31,27),(36,60),(39,44),(41,60),(42,38),(47,16),(48,27)] [])) (C.br 23 (C.fc 37 37 (C.fk 4 [(0,3),(5,1),(6,1),(8,3),(12,2),(13,2),(15,4),(16,1),(18,1),(19,3),(20,4),(24,2),(25,2),(27,4),(32,1),(36,1),(39,2),(41,3),(49,1)] [])) (C.br 18 (C.fk 24 [(0,16),(5,8),(6,3),(8,16),(12,7),(13,10),(16,8),(20,24),(22,24),(24,10),(25,10),(27,24),(32,8),(36,8),(39,17),(41,16),(42,21),(43,3),(44,3),(47,24),(49,8)] []) (C.fk 6 [(0,4),(5,2),(8,4),(13,6),(15,3),(16,2),(19,3),(20,6),(22,6),(27,6),(31,6),(32,2),(36,2),(39,6),(41,4),(42,3),(48,6),(49,2)] []))))) (C.br 20 (C.br 7 (C.fc 12 13 (C.br 4 (C.br 15 (C.fk 2 [(0,2),(8,2),(11,2),(24,1),(26,2),(31,1),(37,2),(41,2),(42,2),(48,1)] []) (C.fk 6 [(0,6),(8,6),(11,6),(14,4),(15,2),(18,2),(24,2),(25,2),(26,6),(31,2),(37,6),(41,6),(47,4),(48,2)] [])) (C.fc 4 5 (C.fc 46 26 (C.br 14 (C.fk 6 [(0,6),(8,6),(11,6),(17,6),(18,2),(24,2),(25,2),(31,2),(37,6),(47,4),(48,2)] []) (C.fk 2 [(0,2),(8,2),(11,2),(15,2),(17,2),(24,1),(31,1),(37,2),(42,2),(48,1)] [])))))) (C.fc 39 39 (C.fk 4 [(0,4),(4,4),(6,3),(8,4),(11,4),(13,3),(15,3),(17,4),(25,1),(26,4),(31,1),(37,4),(42,1),(44,1),(47,1),(48,3)] []))) (C.br 1 (C.br 7 (C.fc 12 13 (C.br 15 (C.fk 2 [(4,2),(11,2),(16,2),(21,2),(24,1),(26,2),(31,1),(37,2),(38,2),(42,2),(48,1)] []) (C.fk 6 [(4,6),(11,6),(14,6),(16,6),(18,2),(21,6),(24,2),(25,2),(26,6),(31,2),(37,6),(38,6),(47,4),(48,2)] []))) (C.fc 39 39 (C.fk 4 [(4,4),(6,3),(11,4),(13,3),(15,3),(16,4),(21,4),(25,1),(26,4),(31,1),(37,4),(38,4),(42,1),(44,1),(47,1),(48,3)] []))) (C.br 7 (C.fc 12 13 (C.br 15 (C.fk 2 [(0,2),(4,2),(8,2),(11,2),(21,2),(24,1),(26,2),(30,2),(31,1),(37,2),(42,2),(48,1)] []) (C.fk 6 [(0,6),(4,6),(8,6),(11,6),(14,6),(18,2),(21,6),(24,2),(25,2),(26,6),(30,6),(31,2),(37,6),(47,4),(48,2)] []))) (C.fc 39 39 (C.fk 4 [(0,4),(4,4),(6,3),(8,4),(11,4),(13,3),(15,3),(21,4),(25,1),(30,4),(31,1),(32,4),(37,4),(42,1),(44,1),(47,1),(48,3)] [])))))))

private theorem ok_5 : checkC 536870916 36335691763784 2 sub_5 = true := rfl

private def sub_6 : C := C.br 7 (C.br 13 (C.br 14 (C.br 9 (C.fk 4 [(0,4),(3,4),(4,4),(10,4),(16,4),(19,1),(20,4),(24,3),(31,1),(40,4),(45,4),(47,3),(48,1)] []) (C.fk 24 [(0,5),(1,10),(3,24),(4,9),(5,6),(8,19),(9,5),(10,24),(16,9),(17,6),(19,8),(20,4),(21,6),(24,16),(30,4),(31,8),(32,5),(36,3),(38,9),(40,24),(41,5),(45,24),(46,8),(47,16),(48,8)] [])) (C.br 9 (C.br 40 (C.fc 14 42 (C.fk 2 [(3,2),(4,2),(16,1),(18,1),(20,1),(25,1),(30,1),(31,1),(32,1),(37,2),(45,2),(47,2),(49,2)] [])) (C.fk 1001 [(0,783),(1,109),(2,109),(3,891),(4,543),(5,435),(10,783),(11,109),(15,609),(16,717),(17,217),(20,630),(21,326),(22,109),(23,391),(24,500),(26,109),(30,43),(31,500),(32,65),(37,109),(40,391),(41,22),(42,1000),(45,891),(46,22),(48,500),(49,109)] [])) (C.br 23 (C.br 4 (C.fk 4 [(1,3),(3,4),(8,4),(15,4),(21,1),(25,4),(30,1),(36,4),(37,4),(38,1),(41,3),(42,4),(45,4)] []) (C.fk 60 [(0,7),(1,18),(3,60),(4,20),(5,32),(8,53),(9,7),(15,60),(16,21),(17,18),(20,11),(21,1),(25,60),(30,13),(32,21),(37,60),(38,35),(41,8),(42,60),(45,60),(46,39)] [])) (C.br 4 (C.fk 4 [(1,3),(3,4),(8,4),(10,4),(15,2),(21,1),(23,2),(24,2),(30,1),(31,2),(36,4),(38,1),(40,2),(41,3),(42,4),(45,4),(48,2)] []) (C.fk 60 [(0,7),(1,18),(3,60),(4,20),(5,32),(8,53),(9,7),(10,60),(15,30),(16,21),(17,18),(20,11),(21,1),(23,30),(24,30),(30,13),(31,30),(32,21),(38,35),(40,30),(41,8),(42,60),(45,60),(46,39),(48,30)] []))))) (C.fc 12 45 (C.fc 13 43 (C.br 5 (C.fk 60 [(0,16),(1,11),(3,60),(8,27),(9,16),(10,44),(15,60),(16,22),(17,22),(20,11),(21,16),(24,60),(26,11),(30,16),(32,16),(37,16),(38,16),(42,60),(46,33),(48,60),(49,16)] []) (C.fk 6 [(0,1),(3,6),(4,4),(5,2),(8,1),(9,1),(10,2),(15,6),(20,3),(24,6),(26,3),(30,2),(32,3),(36,3),(37,4),(38,1),(41,4),(42,6),(48,6),(49,4)] [(21,46,1)]))))) (C.fc 39 39 (C.br 4 (C.br 9 (C.br 0 (C.fk 6 [(3,6),(6,2),(10,6),(13,5),(15,2),(20,3),(23,3),(25,1),(30,3),(31,4),(32,6),(40,3),(41,3),(42,4),(44,1),(45,6),(47,1),(48,2)] []) (C.br 21 (C.br 13 (C.fk 6 [(0,3),(1,3),(3,6),(6,2),(10,3),(15,2),(16,3),(17,3),(23,1),(24,1),(25,2),(31,3),(37,3),(40,2),(42,4),(45,6),(47,2),(48,3),(49,3)] []) (C.fk 121 [(0,60),(1,60),(3,120),(6,68),(10,60),(13,52),(15,38),(16,60),(17,60),(18,22),(19,15),(23,22),(25,22),(31,30),(37,60),(40,38),(42,38),(43,45),(44,68),(45,120),(47,45),(48,52),(49,60)] [])) (C.fk 4 [(3,4),(6,3),(13,3),(15,3),(20,4),(25,1),(31,1),(32,4),(37,4),(41,4),(42,1),(44,1),(45,4),(47,1),(48,3),(49,4)] []))) (C.br 8 (C.fk 24 [(0,16),(3,24),(6,8),(10,20),(11,4),(13,19),(15,8),(18,3),(21,8),(22,4),(23,8),(25,5),(26,4),(30,8),(31,13),(36,24),(38,8),(40,12),(41,16),(42,16),(44,5),(45,24),(47,4),(48,8)] [(27,33,4)]) (C.fc 8 49 (C.fk 2 [(1,2),(3,2),(6,1),(10,2),(13,2),(15,1),(23,1),(31,1),(36,2),(38,2),(40,1),(41,2),(42,1),(45,2),(48,1)] [])))) (C.br 16 (C.br 9 (C.fk 4 [(3,4),(5,4),(6,3),(13,3),(15,3),(25,1),(30,4),(31,1),(37,4),(42,1),(44,1),(45,4),(46,4),(47,1),(48,3),(49,4)] []) (C.fk 6 [(1,3),(3,6),(5,6),(6,2),(8,6),(10,6),(13,5),(15,2),(23,3),(25,1),(30,3),(31,4),(38,3),(40,3),(42,4),(44,1),(45,6),(46,6),(47,1),(48,2)] [])) (C.br 5 (C.br 9 (C.fk 4 [(3,4),(6,3),(13,3),(15,3),(17,4),(21,4),(25,1),(31,1),(32,4),(37,4),(42,1),(44,1),(45,4),(47,1),(48,3),(49,4)] []) (C.fk 24 [(0,6),(1,6),(3,24),(6,8),(8,18),(9,6),(10,24),(13,15),(15,6),(16,6),(17,18),(19,3),(21,12),(23,10),(24,5),(25,4),(31,11),(32,12),(38,12),(40,14),(42,13),(43,5),(44,4),(45,24),(46,12),(47,4),(48,10)] [])) (C.fc 4 46 (C.fk 12 [(3,12),(6,7),(13,8),(15,7),(18,1),(20,12),(25,4),(31,4),(32,12),(36,12),(37,12),(41,12),(42,5),(44,4),(45,12),(47,5),(48,7),(49,12)] []))))))

private theorem ok_6 : checkC 536870912 51808047172 1 sub_6 = true := rfl

private def sub_7 : C := C.br 31 (C.br 14 (C.fk 60 [(1,21),(5,12),(9,34),(11,47),(16,14),(17,23),(19,60),(21,18),(22,60),(25,60),(29,47),(30,16),(32,23),(34,13),(35,13),(38,26),(41,7),(44,60),(46,35),(49,13)] []) (C.fk 60 [(1,21),(5,12),(9,34),(11,47),(15,60),(16,14),(17,23),(21,18),(22,60),(25,60),(29,47),(30,16),(32,23),(34,13),(35,13),(38,26),(41,7),(42,60),(44,60),(46,35),(49,13)] [])) (C.br 1 (C.br 14 (C.fc 6 6 (C.fk 6 [(5,2),(11,3),(13,6),(16,2),(17,2),(19,6),(20,2),(22,6),(25,6),(29,3),(34,3),(35,3),(36,2),(38,4),(41,2),(46,1),(49,3)] [])) (C.br 6 (C.br 22 (C.br 20 (C.fk 2 [(9,2),(11,2),(15,2),(17,2),(18,2),(24,1),(29,2),(43,1),(44,1),(46,2)] []) (C.fk 12 [(5,2),(11,6),(13,2),(14,2),(15,10),(16,10),(17,2),(18,10),(19,2),(21,8),(24,5),(25,2),(29,6),(34,6),(35,6),(38,12),(43,5),(44,5),(46,4),(49,6)] [])) (C.fk 12 [(5,4),(11,5),(14,6),(15,6),(16,4),(17,4),(18,9),(19,3),(20,4),(22,9),(23,3),(24,6),(29,8),(34,4),(35,4),(36,4),(37,3),(38,8),(41,4),(43,6),(44,6),(46,4),(49,7)] [])) (C.fc 6 42 (C.br 20 (C.fk 2 [(9,2),(11,2),(13,1),(15,2),(17,2),(18,2),(22,2),(24,1),(29,2),(43,1),(46,2)] []) (C.fk 12 [(5,2),(11,6),(13,5),(15,12),(16,10),(17,2),(18,10),(21,8),(22,12),(24,5),(25,2),(29,6),(31,2),(34,6),(35,6),(38,12),(43,5),(44,2),(46,4),(49,6)] []))))) (C.br 4 (C.fc 29 34 (C.br 48 (C.fk 2 [(1,1),(6,2),(9,2),(11,2),(21,1),(24,2),(30,1),(32,1),(37,2),(41,1),(43,2),(47,2)] []) (C.fk 61 [(1,17),(6,60),(9,51),(11,60),(13,24),(15,48),(17,9),(18,48),(20,9),(21,26),(24,12),(25,24),(30,26),(32,43),(36,9),(37,60),(41,26),(43,12),(44,24),(47,12),(48,12)] []))) (C.fc 35 35 (C.fk 24 [(0,24),(5,24),(6,23),(13,8),(15,18),(18,18),(19,4),(22,24),(24,8),(25,7),(30,24),(31,1),(32,24),(34,24),(43,8),(44,7),(46,24),(47,1)] [(14,42,3),(23,48,1)]))))

private theorem ok_7 : checkC 549890031620 36293346070664 3 sub_7 = true := rfl

private def sub_8 : C := C.br 9 (C.br 21 (C.br 49 (C.br 47 (C.br 44 (C.fc 12 12 (C.fk 6 [(1,2),(5,6),(6,2),(14,2),(16,2),(17,2),(18,2),(22,6),(25,2),(30,2),(31,2),(32,2),(34,6),(42,2),(43,2),(48,2)] [])) (C.fk 6 [(1,2),(5,6),(7,6),(12,6),(14,6),(16,2),(17,2),(18,3),(22,6),(24,3),(30,2),(32,2),(34,6),(48,3)] [])) (C.fk 24 [(1,8),(5,24),(6,5),(7,14),(12,24),(15,24),(16,8),(17,8),(19,24),(23,24),(24,14),(25,5),(28,24),(30,8),(31,5),(32,8),(34,24),(43,5)] [(14,42,5),(13,44,5),(18,48,5)])) (C.br 0 (C.fk 2 [(5,2),(7,1),(11,2),(12,2),(14,1),(15,1),(18,1),(19,1),(22,2),(24,1),(25,1),(29,2),(30,2),(32,2)] []) (C.fc 0 1 (C.fc 49 11 (C.fc 34 34 (C.br 47 (C.fk 60 [(5,60),(6,4),(7,28),(12,44),(14,42),(17,60),(18,23),(22,60),(24,19),(25,14),(31,14),(39,16),(42,14),(43,4),(44,12),(48,23)] []) (C.fk 4 [(5,4),(6,1),(7,2),(12,4),(15,4),(17,4),(19,4),(23,4),(24,2),(25,1),(28,4),(31,1),(43,1)] [(14,42,1),(13,44,1),(18,48,1)]))))))) (C.br 47 (C.fk 60 [(6,4),(7,28),(12,44),(14,42),(18,23),(20,60),(22,60),(24,19),(25,14),(31,14),(32,60),(34,60),(39,16),(41,60),(42,14),(43,4),(44,12),(46,60),(48,23),(49,60)] []) (C.fk 4 [(6,1),(7,2),(12,4),(15,4),(19,4),(20,4),(23,4),(24,2),(25,1),(28,4),(31,1),(32,4),(34,4),(41,4),(43,1),(46,4),(49,4)] [(14,42,1),(13,44,1),(18,48,1)]))) (C.br 4 (C.br 48 (C.br 6 (C.fk 2 [(1,1),(9,1),(11,2),(12,2),(14,2),(19,2),(22,2),(24,2),(29,2),(32,1),(36,1),(38,1),(41,2)] []) (C.fk 24 [(1,13),(7,24),(9,10),(11,24),(12,24),(14,8),(15,8),(17,3),(19,8),(20,3),(21,5),(22,24),(29,24),(30,5),(31,24),(32,6),(36,14),(38,11),(41,16),(42,8),(47,8)] [])) (C.br 6 (C.br 0 (C.fk 1 [(8,1),(11,1),(12,1),(14,1),(18,1),(23,1),(24,1),(28,1),(30,1),(32,1),(36,1),(41,1)] [(16,17,1)]) (C.fk 2 [(1,2),(11,1),(12,2),(14,2),(18,2),(23,2),(24,2),(28,2),(34,1),(36,2),(38,2),(41,2),(49,1)] [])) (C.br 10 (C.fc 28 28 (C.fk 4 [(1,2),(7,4),(8,4),(12,4),(15,4),(18,4),(20,1),(22,4),(25,4),(30,1),(32,1),(36,4),(38,2),(41,3)] [(16,17,1)])) (C.br 8 (C.fc 11 11 (C.fc 29 28 (C.fk 4 [(0,3),(7,4),(12,4),(15,4),(18,4),(21,1),(22,4),(25,4),(30,1),(36,4),(38,1),(41,3)] []))) (C.fc 34 34 (C.fk 24 [(1,13),(6,3),(7,21),(9,10),(11,24),(12,24),(14,8),(15,5),(17,3),(18,13),(20,3),(21,5),(23,19),(24,3),(25,16),(28,24),(30,5),(31,5),(32,6),(36,14),(38,11),(41,16),(42,11),(48,5)] [])))))) (C.fc 35 35 (C.br 0 (C.fk 4 [(5,4),(7,2),(8,4),(11,4),(12,3),(14,2),(15,1),(18,1),(19,1),(22,1),(23,1),(24,1),(25,1),(28,3),(30,4),(31,1),(32,4),(39,1),(43,1),(46,4),(47,1),(48,1)] []) (C.fk 120 [(1,80),(5,80),(6,17),(7,86),(11,120),(12,120),(14,51),(15,69),(17,40),(18,51),(19,51),(22,120),(24,34),(25,69),(28,120),(31,17),(32,40),(34,120),(36,40),(38,120),(46,120)] [(10,37,120)]))))

private theorem ok_8 : checkC 134217732 36842833444872 2 sub_8 = true := rfl

private def sub_9 : C := C.fc 3 3 (C.br 21 (C.br 40 (C.br 11 (C.fk 1001 [(0,143),(1,429),(7,552),(9,429),(12,877),(14,664),(16,429),(17,286),(18,223),(19,221),(23,338),(24,443),(25,218),(29,429),(30,286),(31,334),(32,143),(34,571),(36,143),(37,1000),(38,429),(42,114),(43,118),(44,5),(47,441),(48,221)] [(28,39,429)]) (C.br 10 (C.fc 29 28 (C.br 0 (C.fk 4 [(7,2),(8,4),(12,4),(14,3),(18,1),(19,1),(23,1),(24,2),(25,1),(30,4),(31,1),(32,4),(47,2),(48,1)] []) (C.fk 6 [(1,2),(7,4),(12,6),(14,5),(16,2),(17,2),(18,2),(19,1),(23,2),(24,2),(25,1),(30,2),(31,2),(32,2),(38,6),(47,3),(48,1),(49,6)] []))) (C.fc 11 49 (C.fc 34 34 (C.fk 61 [(1,20),(6,4),(7,28),(12,32),(14,34),(16,20),(17,20),(18,15),(19,13),(23,24),(24,21),(25,9),(30,20),(31,19),(32,20),(37,60),(38,60),(42,9),(43,17),(44,11),(47,24),(48,13)] []))))) (C.br 47 (C.fc 40 22 (C.br 13 (C.fk 24 [(1,8),(7,19),(9,13),(11,19),(14,24),(16,8),(17,8),(18,9),(24,9),(25,5),(28,5),(29,19),(30,8),(31,5),(32,8),(34,5),(38,11),(48,9),(49,5)] []) (C.fk 24 [(1,8),(6,8),(7,1),(9,13),(11,19),(12,17),(13,7),(14,5),(16,8),(17,8),(18,10),(24,2),(25,4),(28,5),(29,19),(30,8),(31,4),(32,8),(34,5),(38,11),(42,11),(43,8),(44,14),(48,10),(49,5)] []))) (C.br 22 (C.br 42 (C.fc 15 15 (C.br 11 (C.fk 120 [(0,17),(1,51),(7,51),(9,51),(13,21),(16,51),(17,34),(18,73),(24,11),(25,36),(28,69),(29,51),(30,34),(31,36),(32,17),(34,69),(36,17),(38,51),(43,62),(44,36),(48,11)] []) (C.br 10 (C.fc 29 28 (C.fk 2 [(0,1),(1,1),(7,2),(8,1),(9,1),(12,2),(16,1),(17,1),(18,1),(25,1),(31,1)] [])) (C.fc 10 34 (C.fc 11 49 (C.fk 12 [(1,4),(13,6),(16,4),(17,4),(18,6),(24,3),(25,3),(28,12),(30,4),(31,3),(32,4),(38,12),(43,3),(44,3),(48,3)] [])))))) (C.br 7 (C.fc 28 28 (C.br 14 (C.fc 47 19 (C.fk 7 [(0,2),(1,3),(8,2),(9,3),(10,4),(11,2),(13,6),(16,3),(17,3),(30,1),(31,6),(32,1),(34,1),(38,1),(48,6),(49,1)] [])) (C.fc 15 15 (C.fc 42 19 (C.fk 7 [(0,2),(1,3),(8,2),(9,3),(10,4),(11,2),(12,6),(16,3),(17,3),(30,1),(31,6),(32,1),(34,1),(38,1),(48,6),(49,1)] []))))) (C.br 10 (C.fc 29 28 (C.br 0 (C.fk 1 [(6,1),(8,1),(12,1),(15,1),(19,1),(25,1),(30,1),(32,1)] []) (C.fk 4 [(1,1),(6,4),(12,4),(15,4),(16,1),(17,1),(19,4),(25,4),(30,1),(32,1),(38,4),(49,4)] []))) (C.fk 24 [(1,9),(6,24),(9,6),(11,24),(12,6),(13,12),(15,24),(16,9),(17,6),(19,24),(24,6),(25,12),(28,18),(29,6),(30,9),(32,6),(34,18),(36,3),(38,15),(44,6),(48,6)] [(18,31,6)])))) (C.fc 40 15 (C.br 13 (C.br 1 (C.fk 6 [(6,1),(7,5),(11,2),(17,6),(18,1),(19,5),(22,4),(23,2),(24,4),(25,2),(28,1),(29,4),(34,2),(37,1),(38,6),(49,4)] []) (C.fk 4 [(6,1),(7,3),(9,1),(11,3),(18,1),(19,3),(22,3),(23,1),(24,2),(25,2),(28,1),(29,3),(30,4),(32,4),(34,1),(38,3),(49,1)] [])) (C.fk 24 [(1,8),(6,8),(9,14),(11,18),(12,24),(16,8),(17,8),(18,8),(19,8),(22,8),(23,16),(29,21),(30,8),(31,8),(32,8),(34,3),(37,3),(38,10),(42,8),(43,24),(44,16),(49,6)] [])))))) (C.br 30 (C.fc 21 41 (C.br 40 (C.br 10 (C.fc 29 28 (C.fk 6 [(0,2),(7,4),(8,2),(9,2),(12,6),(14,5),(18,2),(19,1),(23,2),(24,2),(25,1),(31,2),(32,6),(38,2),(47,3),(48,1),(49,2)] [])) (C.fk 6 [(7,3),(11,6),(12,3),(14,3),(18,2),(19,1),(23,2),(24,2),(25,1),(31,2),(32,6),(34,6),(37,6),(38,6),(42,1),(43,2),(44,1),(47,2),(48,1)] [])) (C.br 47 (C.fc 40 22 (C.fk 24 [(7,4),(9,8),(11,16),(12,12),(13,8),(14,10),(18,9),(24,9),(25,6),(28,8),(29,16),(31,6),(32,24),(34,8),(38,16),(42,14),(44,3),(48,9),(49,8)] [])) (C.br 14 (C.fc 40 22 (C.fc 47 19 (C.fk 4 [(0,1),(6,4),(8,1),(9,1),(10,2),(11,1),(13,4),(28,4),(32,4),(34,1),(38,2),(48,4),(49,1)] []))) (C.fc 15 15 (C.br 23 (C.fk 60 [(6,24),(7,36),(9,29),(11,31),(12,48),(13,12),(18,24),(19,36),(24,12),(25,48),(29,58),(32,60),(34,2),(37,26),(38,31),(49,29)] [(28,39,24)]) (C.br 13 (C.fk 4 [(6,1),(7,3),(9,1),(11,3),(18,1),(19,3),(22,3),(23,1),(24,2),(25,2),(28,1),(29,3),(32,4),(34,1),(38,3),(49,1)] []) (C.fk 6 [(6,2),(9,2),(11,4),(12,5),(13,1),(18,2),(19,1),(22,4),(23,2),(28,2),(29,4),(31,1),(32,6),(34,2),(38,4),(42,2),(43,5),(44,5),(48,1),(49,2)] [(7,39,1)])))))))) (C.br 38 (C.fc 21 41 (C.fc 30 1 (C.br 40 (C.br 13 (C.fk 4 [(7,4),(8,1),(10,1),(14,4),(18,1),(23,1),(24,3),(25,1),(29,1),(36,4),(37,3),(47,3),(49,3)] []) (C.fk 61 [(6,13),(7,23),(8,12),(10,12),(12,60),(14,27),(18,17),(19,13),(23,23),(24,13),(25,7),(29,36),(31,17),(36,60),(37,48),(42,7),(43,27),(44,23),(47,23),(48,13),(49,48)] [(28,39,23)])) (C.br 42 (C.fk 12 [(7,6),(11,5),(12,2),(13,3),(15,12),(18,6),(22,11),(24,1),(25,4),(29,7),(31,4),(34,5),(36,12),(37,1),(39,4),(43,5),(44,2),(48,1),(49,7)] []) (C.br 11 (C.br 25 (C.fk 4 [(6,2),(8,4),(13,3),(14,3),(18,1),(19,2),(22,1),(23,2),(28,3),(31,1),(36,4),(39,1),(40,1),(42,1),(44,1)] []) (C.fk 24 [(6,14),(8,24),(12,7),(13,10),(15,10),(19,10),(22,7),(24,10),(25,10),(28,10),(36,24),(37,7),(39,7),(40,10),(42,10),(43,3),(44,3),(47,3),(48,14)] [])) (C.br 6 (C.fk 12 [(11,6),(12,6),(13,3),(14,5),(15,5),(18,7),(19,4),(22,9),(23,2),(24,7),(25,3),(28,3),(29,6),(34,6),(36,12),(39,3),(40,1),(43,1),(44,2),(49,6)] []) (C.fk 1001 [(6,665),(7,213),(11,500),(12,287),(13,591),(15,530),(19,354),(22,500),(23,73),(24,73),(25,543),(28,500),(29,500),(31,262),(34,500),(36,1000),(40,427),(42,604),(44,122),(47,43),(48,384),(49,500)] [(14,43,134)]))))))) (C.fc 20 20 (C.br 40 (C.br 10 (C.fc 29 28 (C.fk 4 [(0,2),(7,2),(9,2),(12,4),(14,3),(18,1),(19,1),(23,1),(24,2),(25,1),(31,1),(32,2),(36,2),(41,4),(47,2),(48,1),(49,2)] [])) (C.fk 6 [(1,6),(7,3),(11,6),(12,3),(14,3),(18,2),(19,1),(23,2),(24,2),(25,1),(31,2),(34,6),(36,6),(37,6),(41,6),(42,1),(43,2),(44,1),(47,2),(48,1)] [])) (C.br 47 (C.fc 40 22 (C.fk 24 [(1,16),(7,4),(9,8),(11,16),(12,12),(13,8),(14,10),(18,9),(24,9),(25,6),(28,8),(29,16),(31,6),(32,8),(34,8),(36,16),(41,24),(42,14),(44,3),(48,9),(49,8)] [])) (C.br 22 (C.br 42 (C.fc 15 15 (C.fk 4 [(1,3),(7,3),(9,1),(11,3),(18,3),(25,1),(28,1),(29,3),(31,1),(32,1),(34,1),(36,3),(41,4),(43,3),(44,1),(49,1)] [])) (C.fk 6 [(1,4),(6,6),(9,2),(11,4),(12,4),(13,2),(15,6),(19,6),(24,1),(25,4),(28,2),(29,4),(32,2),(34,2),(36,4),(41,6),(48,1),(49,2)] [(18,31,1)])) (C.fc 40 15 (C.br 13 (C.fk 4 [(1,3),(6,1),(7,3),(9,1),(11,3),(18,1),(19,3),(22,3),(23,1),(24,2),(25,2),(28,1),(29,3),(32,1),(34,1),(36,3),(41,4),(49,1)] []) (C.fk 6 [(1,4),(6,2),(9,2),(11,4),(12,6),(18,2),(19,2),(22,2),(23,4),(29,5),(31,2),(32,2),(34,1),(36,4),(37,1),(41,6),(42,2),(43,6),(44,4),(49,2)] []))))))))))

private theorem ok_9 : checkC 134217744 105596669919268 2 sub_9 = true := rfl

private def sub_10 : C := C.br 28 (C.br 3 (C.br 6 (C.br 12 (C.br 18 (C.fk 61 [(0,7),(1,10),(4,20),(5,33),(8,19),(9,12),(10,26),(11,19),(16,15),(17,20),(20,13),(22,30),(30,18),(32,25),(34,15),(38,29),(40,30),(41,7),(43,60),(44,60),(46,40),(47,30),(49,15)] []) (C.fk 61 [(0,7),(1,10),(4,20),(5,33),(8,19),(9,12),(10,26),(11,19),(14,30),(16,15),(17,20),(19,60),(20,13),(22,30),(30,18),(32,25),(34,15),(38,29),(40,30),(41,7),(43,30),(44,60),(46,40),(48,30),(49,15)] [])) (C.fc 12 13 (C.br 10 (C.br 5 (C.br 0 (C.fk 2 [(9,2),(14,2),(18,1),(19,1),(22,1),(23,1),(24,2),(30,2),(32,2),(46,2)] []) (C.fk 2 [(1,1),(14,2),(17,1),(18,1),(19,1),(22,1),(23,1),(24,2),(32,1),(38,2),(46,2),(49,2)] [])) (C.fc 4 46 (C.fk 4 [(1,1),(5,2),(8,2),(14,4),(16,1),(18,4),(20,2),(22,4),(24,4),(30,1),(32,2),(36,1),(38,1),(41,2),(49,2)] []))) (C.fk 24 [(0,2),(1,7),(4,7),(5,14),(9,2),(10,2),(11,22),(14,24),(16,7),(17,7),(19,24),(20,5),(22,24),(24,24),(30,5),(32,10),(34,22),(38,14),(41,2),(46,17)] [])))) (C.br 10 (C.br 5 (C.br 0 (C.fk 4 [(7,4),(9,4),(12,4),(14,2),(18,2),(22,3),(25,2),(30,4),(31,2),(32,4),(40,1),(42,1),(46,4),(47,1)] []) (C.fk 12 [(1,6),(6,1),(7,11),(12,12),(14,5),(15,3),(17,6),(18,4),(19,4),(22,7),(23,3),(24,3),(25,5),(31,4),(32,6),(38,12),(40,2),(42,2),(43,2),(46,12),(47,2),(49,12)] [(13,44,2)])) (C.fc 4 46 (C.br 30 (C.fc 41 41 (C.fk 12 [(0,4),(7,12),(8,4),(9,4),(12,12),(14,5),(15,3),(18,3),(19,4),(22,7),(23,3),(24,1),(25,6),(31,5),(32,12),(38,4),(40,2),(42,3),(43,1),(47,2),(49,4)] [(13,44,1)])) (C.fk 6 [(1,3),(5,2),(7,6),(8,3),(12,6),(14,1),(16,1),(20,5),(22,2),(25,3),(30,1),(31,3),(32,2),(36,3),(40,4),(41,4),(42,5),(47,1),(48,3),(49,3)] [])))) (C.br 16 (C.fk 6 [(1,3),(5,6),(7,6),(9,3),(11,6),(12,6),(14,3),(15,1),(18,2),(19,1),(22,4),(23,1),(24,1),(25,3),(30,3),(31,3),(34,3),(38,3),(40,1),(42,2),(46,6),(47,1)] [(24,44,1)]) (C.fk 60 [(4,12),(5,24),(7,60),(11,60),(12,60),(14,30),(16,12),(17,36),(18,20),(20,12),(22,40),(25,30),(30,12),(31,30),(32,48),(34,60),(36,24),(38,36),(40,20),(42,30),(46,48),(47,10),(48,10)] [])))) (C.fc 2 40 (C.fc 3 35 (C.br 1 (C.br 8 (C.fk 4 [(5,2),(7,2),(11,4),(12,4),(14,3),(16,2),(17,2),(18,1),(19,1),(23,1),(24,2),(25,1),(31,1),(38,4),(46,4),(47,2),(48,1)] []) (C.fk 4 [(5,2),(7,2),(12,4),(14,3),(16,2),(17,2),(18,1),(19,1),(23,1),(24,2),(25,1),(31,1),(34,4),(38,4),(46,4),(47,2),(48,1),(49,4)] [])) (C.br 10 (C.fk 120 [(0,42),(1,7),(5,92),(7,72),(8,42),(9,42),(12,120),(14,90),(17,21),(18,30),(19,24),(23,36),(24,48),(25,30),(30,92),(31,42),(32,113),(38,35),(41,7),(42,6),(46,120),(47,60),(48,24),(49,35)] [(20,21,7),(16,36,14)]) (C.fk 121 [(0,27),(1,27),(5,80),(7,72),(9,27),(10,27),(11,93),(12,120),(14,90),(17,13),(18,30),(19,24),(23,36),(24,48),(25,30),(30,80),(31,42),(32,93),(34,93),(36,13),(38,67),(41,27),(42,6),(43,18),(46,120),(47,60),(48,24)] [(20,21,27),(13,43,18)])))))) (C.br 42 (C.br 13 (C.br 23 (C.br 16 (C.fk 6 [(0,2),(3,6),(5,6),(7,6),(8,2),(9,2),(15,6),(18,6),(25,6),(30,4),(37,6),(38,2),(46,6),(49,2)] []) (C.br 1 (C.fk 2 [(3,2),(5,1),(7,2),(15,2),(17,2),(18,2),(20,1),(25,2),(36,1),(37,2),(38,1),(46,2),(49,2)] [(21,41,1)]) (C.fc 32 32 (C.fk 4 [(0,3),(3,4),(5,3),(7,4),(8,1),(15,4),(17,1),(18,4),(25,4),(30,3),(36,1),(37,4),(38,1),(46,4)] [])))) (C.br 1 (C.fk 6 [(2,6),(5,3),(7,6),(16,3),(17,3),(18,2),(24,2),(25,2),(29,6),(31,2),(37,6),(38,6),(46,6),(47,6),(48,2),(49,6)] []) (C.br 0 (C.fk 4 [(3,4),(5,4),(7,4),(8,4),(11,4),(18,1),(22,4),(24,1),(25,1),(30,4),(31,1),(32,4),(46,4),(47,4),(48,1)] []) (C.br 5 (C.fk 6 [(0,3),(2,6),(7,6),(9,3),(18,2),(24,2),(25,2),(29,6),(30,6),(31,2),(32,6),(37,6),(46,6),(47,6),(48,2),(49,3)] []) (C.fk 60 [(0,11),(1,16),(2,60),(5,38),(7,60),(9,11),(17,5),(18,20),(24,20),(25,20),(29,60),(30,38),(31,20),(32,44),(36,11),(37,60),(38,38),(41,16),(46,60),(47,60),(48,20),(49,49)] [(20,21,16)]))))) (C.br 18 (C.br 1 (C.fk 2 [(2,2),(5,1),(12,2),(16,1),(17,1),(29,2),(37,2),(38,2),(43,2),(44,2),(46,2),(47,2),(49,2)] []) (C.fk 120 [(0,40),(2,120),(5,93),(8,13),(9,53),(11,13),(12,120),(17,27),(29,120),(30,93),(32,120),(37,120),(38,27),(43,120),(44,120),(46,120),(47,120),(49,53)] [(10,34,13),(16,36,27)])) (C.br 1 (C.fk 2 [(2,2),(5,1),(12,2),(16,1),(17,1),(18,2),(29,2),(37,2),(38,2),(43,2),(44,2),(46,2),(47,2),(49,2)] []) (C.fk 120 [(0,40),(2,120),(5,93),(8,13),(9,53),(11,13),(12,120),(17,27),(18,120),(29,120),(30,93),(32,120),(37,120),(38,27),(43,120),(44,120),(46,120),(47,120),(49,53)] [(10,34,13),(16,36,27)])))) (C.br 19 (C.br 21 (C.br 0 (C.fk 4 [(2,1),(3,3),(5,4),(6,1),(8,4),(11,4),(13,3),(14,1),(15,3),(23,3),(28,3),(29,1),(30,4),(31,3),(32,4),(37,1),(39,1),(44,1),(48,1)] [(10,34,1)]) (C.br 1 (C.fk 4 [(2,4),(5,4),(6,1),(12,3),(14,4),(17,4),(29,4),(31,3),(37,4),(38,4),(39,1),(44,1),(48,4),(49,4)] []) (C.fk 4 [(2,4),(5,4),(6,1),(12,3),(14,4),(29,4),(30,4),(31,3),(32,4),(37,4),(38,4),(39,1),(44,1),(48,4),(49,4)] []))) (C.fc 46 46 (C.br 8 (C.fc 29 35 (C.fc 2 40 (C.br 5 (C.fk 12 [(0,3),(1,3),(6,8),(11,12),(12,4),(14,12),(16,6),(17,3),(20,3),(23,12),(28,12),(30,3),(31,4),(32,3),(38,6),(44,8)] [(7,39,4)]) (C.fk 12 [(0,2),(1,5),(5,2),(6,8),(11,12),(12,4),(14,12),(20,5),(23,12),(28,12),(30,2),(31,4),(32,2),(36,10),(38,5),(41,10),(44,8)] [(7,39,4)])))) (C.br 1 (C.br 5 (C.fk 4 [(2,4),(6,1),(12,3),(14,4),(17,4),(20,4),(29,4),(31,3),(37,4),(39,1),(44,1),(48,4),(49,4)] []) (C.fk 4 [(2,1),(3,3),(6,1),(13,3),(14,1),(15,3),(20,4),(23,3),(28,3),(29,1),(31,3),(34,3),(36,4),(37,1),(39,1),(41,4),(44,1),(48,1),(49,4)] [])) (C.br 17 (C.fc 32 32 (C.fk 4 [(2,4),(5,4),(6,1),(12,3),(14,4),(20,4),(29,4),(31,3),(37,4),(39,1),(44,1),(48,4),(49,4)] [])) (C.fk 4 [(2,1),(3,3),(6,1),(9,4),(13,3),(14,1),(28,3),(29,1),(30,4),(31,3),(32,4),(34,3),(37,1),(39,1),(40,3),(41,4),(44,1),(48,4),(49,4)] [])))))) (C.br 1 (C.br 36 (C.fk 12 [(2,10),(3,2),(6,4),(11,2),(12,4),(13,4),(14,4),(17,12),(18,3),(19,5),(23,1),(24,4),(25,4),(28,4),(29,10),(34,2),(37,8),(38,12),(39,4),(40,2),(42,8),(44,4),(46,12),(47,6),(48,4),(49,10)] []) (C.fk 12 [(2,10),(3,2),(5,12),(6,4),(11,2),(12,4),(13,4),(14,4),(16,12),(18,3),(19,5),(23,1),(24,4),(25,4),(28,4),(29,10),(34,2),(37,8),(38,12),(39,4),(40,2),(42,8),(44,4),(46,12),(47,6),(48,4),(49,10)] [])) (C.br 10 (C.fc 28 39 (C.fc 29 35 (C.fc 2 40 (C.br 6 (C.fk 24 [(0,8),(1,1),(5,18),(8,8),(9,8),(14,24),(17,4),(18,24),(24,24),(30,18),(32,23),(38,7),(41,1),(46,24),(47,24),(49,7)] [(20,21,1),(16,36,3)]) (C.fc 6 31 (C.fc 19 47 (C.fc 42 14 (C.fk 24 [(0,8),(1,1),(5,18),(8,8),(9,8),(17,4),(30,18),(32,23),(38,7),(41,1),(44,24),(46,24),(48,24),(49,7)] [(20,21,1),(16,36,3)])))))))) (C.br 36 (C.fc 32 32 (C.fk 60 [(3,60),(6,12),(11,60),(12,6),(13,24),(17,60),(18,30),(19,24),(24,18),(25,24),(28,24),(34,60),(37,36),(38,60),(39,30),(40,24),(42,48),(43,12),(44,18),(46,60),(47,54),(48,6)] [(15,47,18)])) (C.fk 120 [(2,120),(5,120),(6,36),(7,18),(9,120),(11,120),(12,63),(13,24),(14,54),(18,39),(19,48),(23,6),(24,45),(25,42),(28,6),(29,120),(30,120),(32,120),(37,114),(39,33),(42,66),(44,33),(46,120),(47,66),(48,33)] []))))))

private theorem ok_10 : checkC 134217728 35193566003220 1 sub_10 = true := rfl

private def sub_11 : C := C.br 14 (C.br 38 (C.br 5 (C.fc 35 35 (C.br 6 (C.fk 6 [(1,2),(10,6),(16,2),(17,2),(18,2),(19,2),(21,6),(23,2),(30,2),(32,2),(39,6),(44,6),(47,2),(48,2),(49,6)] []) (C.fk 60 [(1,20),(6,33),(7,27),(10,60),(12,33),(13,27),(16,20),(17,20),(18,3),(19,19),(21,60),(23,3),(24,5),(25,35),(30,20),(31,19),(32,20),(47,38),(48,19),(49,60)] []))) (C.br 17 (C.fc 36 36 (C.fk 12 [(1,12),(6,5),(7,4),(10,12),(12,7),(13,4),(18,1),(19,4),(21,12),(23,1),(24,3),(25,5),(31,3),(35,12),(39,1),(44,1),(47,7),(48,4),(49,12)] [])) (C.fk 12 [(6,5),(7,4),(10,12),(12,7),(13,4),(18,1),(19,4),(23,1),(24,3),(25,5),(26,12),(30,12),(31,3),(35,12),(36,12),(39,1),(41,12),(44,1),(47,7),(48,4),(49,12)] []))) (C.br 32 (C.br 6 (C.br 4 (C.fk 24 [(0,24),(12,14),(13,7),(17,8),(18,7),(19,14),(20,8),(21,8),(22,10),(23,7),(24,14),(25,7),(28,7),(29,7),(30,8),(34,17),(36,24),(37,7),(39,3),(41,8),(44,3),(47,3),(48,3)] []) (C.fc 35 35 (C.fk 12 [(0,8),(5,8),(8,4),(12,4),(13,5),(17,4),(18,2),(19,7),(22,3),(23,2),(24,4),(25,5),(28,5),(30,8),(34,8),(36,4),(37,4),(38,4),(39,3),(44,3),(46,12),(47,3),(48,3)] []))) (C.br 24 (C.fc 6 7 (C.fk 12 [(0,12),(13,12),(17,5),(18,4),(19,4),(20,2),(21,5),(23,4),(28,12),(30,5),(34,12),(35,12),(36,12),(41,2),(46,2),(47,4),(48,4)] [(4,5,2)])) (C.br 21 (C.fk 4 [(0,4),(6,1),(13,3),(19,1),(22,1),(25,4),(28,3),(30,4),(31,3),(34,4),(35,4),(36,4),(39,1),(44,1),(47,3)] []) (C.fk 2 [(0,2),(6,1),(7,1),(9,1),(12,1),(13,1),(19,1),(20,2),(22,1),(25,2),(29,1),(31,1),(34,1),(35,1),(36,1),(37,1),(41,2),(46,2),(47,1)] [(4,5,1)])))) (C.br 25 (C.br 4 (C.fc 26 26 (C.br 13 (C.fk 12 [(0,8),(6,5),(7,7),(9,4),(10,1),(17,4),(18,7),(19,5),(20,4),(21,4),(22,5),(23,7),(28,5),(29,7),(30,4),(34,4),(36,8),(41,4),(49,4)] []) (C.fk 12 [(0,8),(6,2),(9,4),(10,3),(12,10),(13,2),(17,4),(18,5),(19,2),(20,4),(21,4),(22,2),(23,5),(28,2),(29,5),(30,4),(31,5),(34,4),(36,8),(37,5),(41,4),(44,10),(47,5),(49,4)] []))) (C.fc 35 35 (C.br 8 (C.fk 1000 [(0,808),(5,346),(7,333),(10,1000),(12,333),(13,333),(16,308),(17,269),(18,333),(20,615),(21,77),(23,1000),(26,923),(30,115),(31,667),(32,77),(36,346),(38,192),(39,333),(41,308),(44,333)] []) (C.br 9 (C.fk 1 [(5,1),(6,1),(13,1),(16,1),(19,1),(20,1),(22,1),(26,1),(34,1),(49,1)] []) (C.fc 9 36 (C.br 17 (C.fk 4 [(1,4),(6,1),(7,1),(8,4),(12,1),(13,2),(18,1),(19,1),(20,4),(22,1),(23,1),(26,4),(28,1),(31,2),(37,2),(39,1),(44,1),(47,2)] []) (C.fk 4 [(6,3),(7,1),(12,1),(13,3),(18,1),(19,3),(22,3),(23,1),(26,4),(28,1),(30,4),(34,4),(41,4),(49,4)] []))))))) (C.br 21 (C.fc 26 26 (C.br 30 (C.fk 4 [(0,2),(6,3),(7,1),(8,2),(12,2),(13,2),(16,4),(19,3),(22,2),(24,1),(25,3),(34,2),(35,4),(37,2),(38,2),(47,1),(48,1)] []) (C.br 4 (C.fk 120 [(1,120),(6,78),(7,42),(9,120),(10,7),(12,71),(13,49),(17,120),(18,14),(19,106),(22,106),(23,14),(24,28),(25,92),(28,7),(29,113)] []) (C.fc 35 35 (C.fk 6 [(1,6),(5,6),(6,4),(7,2),(8,6),(12,4),(13,2),(17,6),(19,3),(24,2),(25,3),(37,6),(47,3),(48,3)] []))))) (C.br 5 (C.fc 35 35 (C.fk 60 [(0,60),(6,35),(7,19),(9,60),(10,60),(12,38),(13,19),(16,60),(19,27),(20,60),(24,19),(25,33),(26,60),(31,5),(39,3),(44,3),(47,33),(48,27)] [])) (C.fk 6 [(0,6),(6,5),(7,1),(12,2),(13,4),(19,5),(20,6),(22,4),(24,1),(25,5),(26,6),(28,2),(34,6),(35,6),(36,6),(41,6),(47,1),(48,1)] [])))))) (C.br 13 (C.br 38 (C.br 5 (C.fc 35 35 (C.fk 6 [(1,2),(10,6),(14,3),(15,3),(16,2),(17,2),(21,6),(23,3),(24,3),(30,2),(31,3),(32,2),(39,6),(42,3),(48,3),(49,6)] [])) (C.fk 120 [(1,57),(5,12),(10,90),(14,30),(15,90),(17,6),(18,30),(21,45),(22,60),(23,30),(24,60),(25,30),(26,57),(29,30),(30,57),(31,30),(32,6),(35,90),(36,108),(39,120),(41,57),(42,90),(46,18),(48,30),(49,120)] [(28,37,30)])) (C.br 10 (C.br 36 (C.fk 24 [(1,6),(6,6),(7,6),(8,24),(14,3),(15,21),(17,12),(18,9),(19,3),(20,6),(22,24),(24,9),(25,15),(26,18),(28,18),(29,6),(35,18),(38,18),(41,12),(42,12),(46,6)] []) (C.fk 6 [(0,4),(5,4),(7,6),(9,4),(14,3),(15,3),(16,3),(17,1),(18,3),(19,3),(20,3),(21,1),(22,6),(24,3),(25,3),(26,3),(29,6),(30,2),(36,2),(46,2),(49,2)] [])) (C.br 4 (C.br 19 (C.fc 14 15 (C.fk 12 [(0,8),(6,5),(7,7),(9,4),(10,1),(17,4),(20,4),(21,4),(22,5),(23,7),(24,7),(25,5),(26,12),(28,5),(29,7),(30,4),(34,4),(36,8),(41,4),(49,4)] [])) (C.br 0 (C.br 6 (C.fc 14 15 (C.fc 19 18 (C.fk 4 [(9,1),(10,1),(17,1),(20,1),(21,1),(23,4),(25,4),(26,4),(30,1),(34,3),(36,3),(39,4),(41,1)] []))) (C.fc 42 42 (C.fk 6 [(7,6),(9,2),(15,6),(17,2),(18,2),(20,2),(21,2),(22,2),(24,2),(25,2),(26,6),(29,2),(30,2),(31,2),(34,4),(36,4),(37,4),(41,2),(48,2)] []))) (C.br 21 (C.fc 38 9 (C.fc 34 34 (C.fc 49 49 (C.fk 2 [(15,2),(17,2),(18,1),(22,2),(24,1),(25,1),(26,2),(39,2),(42,2)] [])))) (C.fk 2 [(0,2),(15,2),(18,1),(20,2),(22,2),(24,1),(25,1),(26,2),(34,2),(36,2),(39,2),(41,2),(42,2)] [])))) (C.fc 35 35 (C.br 30 (C.br 19 (C.fc 14 15 (C.fk 2 [(0,2),(7,1),(9,1),(10,1),(21,1),(23,1),(24,1),(26,1),(31,1),(32,1),(34,1),(36,1),(37,1),(39,1),(41,1),(48,1)] [])) (C.fk 6 [(0,6),(5,2),(15,6),(16,2),(18,3),(21,2),(22,6),(24,3),(25,3),(26,2),(32,2),(34,6),(36,2),(39,6),(41,2),(42,6),(46,2)] [])) (C.br 0 (C.br 16 (C.fc 30 20 (C.fk 4 [(9,4),(10,4),(14,1),(15,3),(18,1),(23,1),(24,2),(31,1),(37,3),(39,4),(41,4),(42,3),(46,4),(48,2)] [(28,37,3)])) (C.fk 60 [(6,4),(7,14),(14,16),(15,44),(17,60),(18,19),(19,12),(20,60),(22,42),(23,4),(24,23),(25,23),(28,4),(31,14),(32,60),(34,60),(36,60),(37,14),(39,42),(42,28),(48,14)] [])) (C.br 19 (C.fc 14 15 (C.fk 2 [(0,1),(1,1),(5,1),(7,1),(10,1),(17,1),(20,1),(23,1),(24,1),(26,1),(31,1),(34,1),(36,1),(37,1),(38,1),(39,1),(46,1),(48,1),(49,1)] [])) (C.fk 6 [(0,6),(5,2),(15,6),(16,2),(17,2),(18,3),(20,2),(22,6),(24,3),(25,3),(26,4),(34,6),(36,2),(38,4),(39,6),(41,2),(42,6),(46,2)] [])))))))) (C.br 38 (C.br 5 (C.fc 35 35 (C.fk 12 [(1,4),(6,3),(10,3),(12,12),(14,3),(15,9),(16,4),(17,4),(18,6),(21,12),(23,3),(30,4),(31,3),(32,4),(37,9),(42,6),(43,9),(44,9),(48,3),(49,12)] [])) (C.fk 120 [(1,51),(5,34),(6,17),(10,34),(12,120),(15,120),(17,17),(18,77),(21,17),(22,77),(23,34),(26,51),(29,86),(30,51),(31,26),(32,17),(35,34),(36,86),(37,9),(41,51),(42,77),(43,120),(44,103),(46,51),(48,9),(49,120)] [(24,25,9),(19,47,34)])) (C.br 7 (C.fc 12 12 (C.fk 60 [(0,44),(5,11),(9,16),(15,60),(16,5),(17,22),(20,27),(21,5),(22,16),(26,49),(28,44),(29,16),(30,11),(31,60),(32,5),(34,60),(35,44),(36,27),(38,16),(41,22),(42,60),(43,60),(46,5)] [(8,34,16)])) (C.br 8 (C.br 30 (C.fc 0 0 (C.fk 6 [(5,2),(6,2),(10,6),(12,6),(15,6),(16,2),(18,4),(21,2),(23,2),(26,2),(29,4),(32,2),(35,2),(36,2),(41,2),(42,4),(43,6),(44,6),(46,2)] [(19,47,2)])) (C.fk 6 [(0,6),(5,3),(6,2),(10,6),(12,6),(15,6),(17,3),(18,4),(20,6),(23,2),(26,6),(29,3),(35,3),(36,3),(42,4),(43,6),(44,6)] [(19,47,2)])) (C.fk 6 [(6,3),(9,6),(12,6),(15,6),(17,2),(18,3),(20,2),(21,2),(22,6),(26,2),(30,2),(32,4),(34,6),(35,6),(41,2),(42,3),(43,6),(44,6),(49,6)] [])))))

private theorem ok_11 : checkC 8589934596 36284554807304 2 sub_11 = true := rfl

private def sub_12 : C := C.br 5 (C.fc 35 35 (C.br 8 (C.br 14 (C.br 7 (C.br 47 (C.fk 60 [(0,24),(1,12),(2,60),(13,60),(16,24),(17,24),(18,20),(20,12),(21,12),(24,20),(25,20),(26,12),(28,60),(30,12),(31,20),(32,12),(38,24),(46,36),(48,20)] []) (C.fk 12 [(0,5),(1,2),(2,12),(10,12),(13,12),(16,5),(17,5),(19,12),(20,2),(21,2),(23,12),(24,12),(26,2),(28,12),(30,2),(32,2),(38,5),(46,7)] [(22,37,12)])) (C.br 16 (C.fk 12 [(0,4),(1,4),(6,10),(7,2),(10,12),(18,2),(19,5),(20,4),(23,2),(25,2),(26,12),(28,2),(30,4),(38,4),(40,12),(44,10),(45,12),(47,5),(48,5)] [(22,37,2)]) (C.fk 61 [(0,26),(1,9),(6,48),(7,12),(10,60),(16,17),(17,43),(18,12),(19,24),(20,9),(21,26),(23,12),(25,12),(26,9),(28,12),(32,26),(38,26),(40,60),(44,48),(45,60),(46,26),(47,24),(48,24)] [(22,37,12)]))) (C.br 24 (C.br 16 (C.fk 60 [(0,20),(1,20),(2,12),(6,24),(7,24),(10,60),(18,12),(19,24),(20,20),(23,24),(26,60),(28,12),(30,20),(38,20),(39,12),(40,48),(42,12),(43,60),(45,48),(47,12),(48,24)] [(22,37,12)]) (C.fk 61 [(0,26),(1,9),(2,12),(6,24),(7,24),(10,60),(16,17),(17,43),(18,12),(19,24),(20,9),(21,26),(23,24),(26,9),(28,12),(32,26),(38,26),(39,12),(40,48),(42,12),(43,60),(45,48),(46,26),(47,12),(48,24)] [(22,37,12)])) (C.br 6 (C.fk 60 [(0,24),(1,12),(2,60),(10,60),(14,40),(16,24),(17,24),(18,20),(19,20),(20,12),(21,12),(23,20),(24,20),(26,12),(30,12),(32,12),(38,24),(39,60),(43,20),(44,40),(46,36),(47,20),(48,20)] []) (C.fk 60 [(0,24),(1,12),(7,40),(10,60),(15,20),(16,24),(17,24),(20,12),(21,12),(23,40),(25,20),(26,12),(28,20),(30,12),(31,60),(32,12),(38,24),(40,40),(42,60),(43,40),(44,20),(45,60),(46,36)] [(22,37,20)])))) (C.fk 1001 [(1,143),(2,399),(6,198),(7,22),(9,1000),(13,421),(14,172),(15,83),(16,286),(17,286),(18,143),(19,208),(20,143),(21,429),(23,482),(24,301),(25,84),(26,143),(28,1000),(30,429),(31,358),(32,429),(34,1000),(40,518),(42,422),(43,323),(44,256),(45,601),(46,429),(47,227),(48,291),(49,1000)] [(0,38,143),(12,39,22)]))) (C.br 32 (C.br 13 (C.fc 45 45 (C.br 10 (C.br 40 (C.fk 24 [(0,21),(5,7),(7,24),(8,3),(14,24),(17,10),(18,8),(21,7),(23,8),(24,16),(25,8),(29,24),(30,14),(36,17),(38,3),(46,17),(47,16)] []) (C.fk 24 [(0,21),(5,7),(7,24),(8,3),(14,12),(15,12),(17,10),(18,12),(19,12),(21,7),(22,24),(24,12),(25,12),(29,24),(30,14),(36,17),(38,3),(46,17)] [])) (C.br 22 (C.fc 10 34 (C.br 15 (C.fk 12 [(6,3),(17,4),(18,3),(19,3),(20,4),(21,4),(24,3),(25,6),(28,12),(30,4),(31,3),(35,12),(36,12),(41,4),(42,6),(48,3),(49,12)] []) (C.fk 12 [(6,2),(14,10),(15,2),(17,4),(18,2),(20,4),(21,4),(24,2),(25,5),(28,12),(30,4),(31,5),(35,12),(36,12),(41,4),(47,10),(48,5),(49,12)] []))) (C.br 0 (C.fk 6 [(7,6),(14,3),(17,2),(19,3),(20,2),(21,2),(23,6),(24,6),(30,2),(34,6),(35,6),(36,6),(37,6),(40,6),(41,2)] [(15,47,3)]) (C.br 6 (C.fk 4 [(0,3),(10,1),(14,4),(17,1),(18,3),(19,1),(20,1),(21,1),(22,3),(23,1),(24,4),(30,1),(34,3),(35,4),(36,4),(39,4),(41,1),(49,1)] []) (C.fk 2 [(0,2),(7,2),(17,1),(21,1),(23,2),(30,1),(31,2),(34,2),(35,2),(36,2),(37,2),(40,2),(42,2)] [])))))) (C.br 8 (C.fc 36 36 (C.br 17 (C.br 7 (C.fk 4 [(0,4),(2,2),(10,1),(12,2),(13,2),(14,1),(19,1),(21,4),(23,2),(24,2),(28,4),(31,2),(35,4),(40,2),(42,2),(43,1),(47,1),(48,1)] [(22,37,1)]) (C.fk 60 [(0,60),(2,37),(6,28),(7,16),(10,60),(14,14),(18,19),(19,14),(21,60),(23,23),(25,4),(31,12),(35,60),(39,37),(40,23),(42,4),(43,42),(44,44),(45,23),(47,23),(48,14)] [])) (C.br 7 (C.fk 4 [(0,4),(2,2),(10,1),(12,2),(13,2),(14,1),(19,1),(23,2),(24,2),(28,4),(30,4),(31,2),(35,4),(40,2),(41,4),(42,2),(43,1),(47,1),(48,1)] [(22,37,1)]) (C.fk 60 [(0,60),(2,44),(6,28),(7,16),(10,60),(14,14),(18,19),(19,14),(23,23),(25,4),(30,60),(31,12),(35,60),(39,44),(40,16),(41,60),(42,4),(43,42),(44,44),(45,16),(47,23),(48,14)] [])))) (C.br 22 (C.fc 2 45 (C.br 6 (C.fk 12 [(10,12),(13,2),(14,2),(15,5),(17,4),(18,5),(19,2),(20,4),(21,4),(25,2),(28,12),(30,4),(35,12),(36,12),(41,4),(43,5),(44,10),(47,5),(48,5),(49,12)] []) (C.fk 60 [(6,36),(10,60),(13,36),(15,30),(17,20),(18,6),(20,20),(21,20),(25,18),(28,60),(30,20),(31,18),(35,60),(36,60),(41,20),(42,24),(43,6),(44,24),(47,30),(48,36),(49,60)] []))) (C.br 7 (C.br 47 (C.fc 40 40 (C.fk 6 [(12,6),(17,2),(18,2),(20,2),(21,2),(24,2),(25,2),(28,6),(30,2),(31,2),(34,6),(35,6),(36,6),(41,2),(42,6),(48,2),(49,6)] [])) (C.fk 6 [(2,2),(12,4),(13,2),(14,1),(17,2),(19,3),(20,2),(21,2),(23,5),(24,3),(28,6),(30,2),(31,3),(34,6),(35,6),(36,6),(40,4),(41,2),(42,2),(43,3),(47,1),(49,6)] [])) (C.br 14 (C.fc 40 40 (C.fk 12 [(6,12),(17,4),(18,2),(19,5),(20,4),(21,4),(23,2),(25,2),(28,12),(30,4),(34,12),(35,12),(36,12),(41,4),(44,12),(45,12),(47,5),(48,5),(49,12)] [(24,31,2)])) (C.br 12 (C.fc 2 40 (C.br 17 (C.fk 4 [(6,3),(18,1),(20,4),(23,3),(28,4),(34,4),(35,4),(36,4),(42,1),(43,4),(44,4),(47,1),(49,4)] []) (C.fk 4 [(6,3),(18,1),(23,3),(28,4),(30,4),(34,4),(35,4),(36,4),(41,4),(42,1),(43,4),(44,4),(47,1),(49,4)] []))) (C.fc 45 45 (C.br 0 (C.br 48 (C.fc 43 43 (C.fk 4 [(6,4),(9,4),(17,1),(20,1),(21,1),(22,4),(30,1),(34,4),(35,4),(39,4),(41,1),(44,4),(47,4)] [])) (C.fk 6 [(6,3),(9,6),(17,2),(18,3),(20,2),(21,2),(23,6),(30,2),(34,6),(35,6),(39,6),(40,6),(41,2),(42,3),(43,6),(44,6)] [])) (C.fc 49 49 (C.br 48 (C.fc 43 43 (C.fk 4 [(6,4),(17,1),(20,1),(21,1),(22,4),(30,1),(34,4),(35,4),(36,4),(39,4),(41,1),(44,4),(47,4)] [])) (C.fk 6 [(6,3),(17,2),(18,3),(20,2),(21,2),(23,6),(30,2),(34,6),(35,6),(36,6),(39,6),(40,6),(41,2),(42,3),(43,6),(44,6)] []))))))))))) (C.br 39 (C.fc 45 45 (C.br 13 (C.br 42 (C.br 0 (C.br 17 (C.fc 32 26 (C.fk 6 [(4,4),(5,2),(8,2),(15,4),(18,2),(21,6),(22,2),(24,2),(25,2),(29,2),(31,2),(34,2),(36,4),(37,4),(47,2),(48,2)] [])) (C.fk 4 [(8,4),(15,1),(16,4),(18,1),(24,1),(25,1),(26,4),(30,4),(31,1),(35,4),(37,4),(41,4),(47,3),(48,1)] [])) (C.fk 12 [(1,12),(5,3),(10,8),(15,7),(16,5),(18,1),(20,3),(22,1),(23,4),(24,5),(25,1),(26,12),(29,3),(31,5),(34,1),(35,9),(36,4),(37,3),(38,9),(40,4),(41,9),(47,1),(48,5),(49,12)] [(8,9,1),(17,30,3)])) (C.fk 12 [(0,6),(1,3),(5,2),(6,12),(14,12),(17,2),(19,12),(20,4),(21,1),(22,12),(25,12),(26,12),(29,1),(30,3),(34,11),(35,11),(36,10),(38,2),(41,7),(49,1)] [(4,46,1)])) (C.br 31 (C.fc 44 44 (C.br 17 (C.fk 12 [(1,12),(5,2),(8,2),(10,2),(14,3),(15,4),(19,4),(20,12),(22,6),(25,9),(26,12),(29,2),(34,6),(35,10),(36,10),(37,4),(40,2),(42,4),(47,3),(48,3)] []) (C.fk 4 [(10,4),(15,1),(16,4),(19,2),(23,1),(26,4),(30,4),(35,4),(40,3),(41,4),(42,2),(43,1),(48,3),(49,4)] []))) (C.br 14 (C.fc 6 6 (C.fc 13 44 (C.fk 24 [(0,7),(9,7),(10,24),(17,3),(19,24),(20,10),(21,3),(25,24),(26,21),(30,10),(32,3),(35,24),(36,17),(40,24),(41,10),(49,17)] []))) (C.br 21 (C.fc 26 26 (C.fk 12 [(0,4),(4,8),(5,4),(6,12),(8,2),(10,1),(14,1),(15,8),(17,4),(18,10),(22,4),(23,1),(29,4),(30,8),(34,4),(36,8),(37,7),(38,2),(43,11),(44,12),(47,3),(48,1),(49,5)] [(19,42,1)])) (C.fk 12 [(0,3),(1,1),(5,1),(6,12),(8,1),(10,7),(15,5),(18,9),(20,9),(21,1),(22,3),(23,3),(26,11),(29,1),(30,2),(32,1),(34,3),(35,11),(36,11),(37,2),(40,3),(41,10),(43,12),(44,12),(47,3),(49,8)] [])))))) (C.br 0 (C.br 17 (C.fc 32 26 (C.br 15 (C.fc 2 45 (C.fk 6 [(4,6),(6,1),(7,1),(13,2),(18,1),(19,3),(21,6),(22,2),(23,4),(24,2),(25,1),(28,4),(31,2),(34,6),(36,6),(39,2),(42,2),(43,3),(44,1)] [])) (C.br 23 (C.fc 40 40 (C.fk 12 [(4,12),(6,2),(7,5),(14,2),(18,5),(19,5),(21,12),(24,2),(25,2),(28,12),(31,2),(34,12),(36,12),(42,2),(43,7),(44,5),(45,12)] [])) (C.fk 12 [(4,12),(6,2),(7,5),(14,10),(21,12),(24,2),(28,12),(31,5),(34,12),(36,12),(40,12),(43,2),(44,5),(45,12),(47,12),(48,7)] [])))) (C.br 15 (C.fc 2 45 (C.fk 6 [(6,1),(7,1),(8,6),(13,2),(16,6),(18,1),(19,3),(22,2),(23,4),(24,2),(25,1),(26,6),(28,4),(30,6),(31,2),(35,6),(39,2),(41,6),(42,2),(43,3),(44,1)] [])) (C.br 23 (C.fc 40 40 (C.fk 12 [(6,2),(7,5),(8,12),(14,2),(16,12),(18,5),(19,5),(24,2),(25,2),(26,12),(28,12),(30,12),(31,2),(35,12),(41,12),(42,2),(43,7),(44,5),(45,12)] [])) (C.fk 12 [(6,2),(7,5),(14,10),(16,12),(24,2),(26,12),(28,12),(30,12),(31,5),(34,12),(35,12),(40,12),(41,12),(43,2),(44,5),(45,12),(47,12),(48,7)] [])))) (C.br 4 (C.fc 26 26 (C.br 8 (C.fc 29 28 (C.fc 10 10 (C.fk 6 [(1,6),(2,1),(6,2),(7,2),(13,1),(14,1),(15,1),(18,2),(19,2),(22,2),(23,2),(24,1),(25,1),(31,1),(36,6),(38,6),(40,2),(41,6),(42,1),(43,3),(44,2),(45,5),(47,1),(48,1)] []))) (C.fc 49 49 (C.fk 12 [(1,12),(2,4),(6,3),(7,3),(9,6),(13,2),(14,3),(15,1),(16,6),(18,3),(19,3),(21,6),(22,2),(23,5),(24,3),(25,2),(28,10),(31,3),(34,12),(38,6),(39,2),(40,5),(41,6),(42,3),(43,5),(44,4),(45,8),(47,3),(48,2)] [])))) (C.fc 35 35 (C.br 1 (C.br 36 (C.br 14 (C.fk 4 [(6,1),(7,2),(10,1),(17,4),(18,1),(19,1),(23,1),(24,1),(25,1),(26,4),(28,4),(31,1),(38,4),(40,4),(44,1),(45,4),(47,2),(48,1),(49,4)] [(22,37,1)]) (C.br 6 (C.fk 4 [(2,4),(10,4),(14,3),(17,4),(18,1),(19,1),(23,1),(24,1),(26,4),(38,4),(39,4),(43,1),(44,3),(47,1),(48,1),(49,4)] []) (C.fk 1 [(7,1),(10,1),(17,1),(23,1),(26,1),(28,1),(31,1),(38,1),(40,1),(42,1),(43,1),(45,1),(49,1)] [(22,37,1)]))) (C.fc 5 41 (C.fc 16 16 (C.br 14 (C.fk 4 [(6,1),(7,2),(10,1),(18,1),(19,1),(20,4),(23,1),(24,1),(25,1),(28,4),(31,1),(40,4),(44,1),(45,4),(46,4),(47,2),(48,1),(49,4)] [(22,37,1)]) (C.br 6 (C.fk 4 [(2,4),(10,4),(14,3),(18,1),(19,1),(20,4),(23,1),(24,1),(39,4),(43,1),(44,3),(46,4),(47,1),(48,1),(49,4)] []) (C.fk 1 [(7,1),(10,1),(20,1),(23,1),(28,1),(31,1),(40,1),(42,1),(43,1),(45,1),(46,1),(49,1)] [(22,37,1)])))))) (C.fc 1 30 (C.br 14 (C.fk 4 [(6,1),(7,2),(10,1),(16,4),(18,1),(19,1),(23,1),(24,1),(25,1),(26,4),(28,4),(31,1),(38,4),(40,4),(41,4),(44,1),(45,4),(47,2),(48,1),(49,4)] [(22,37,1)]) (C.br 6 (C.fk 4 [(2,4),(10,4),(14,3),(16,4),(18,1),(19,1),(23,1),(24,1),(26,4),(38,4),(39,4),(41,4),(43,1),(44,3),(47,1),(48,1),(49,4)] []) (C.fk 1 [(7,1),(10,1),(16,1),(23,1),(26,1),(28,1),(31,1),(38,1),(40,1),(41,1),(42,1),(43,1),(45,1),(49,1)] [(22,37,1)]))))))))))

private theorem ok_12 : checkC 8589934592 671090700 1 sub_12 = true := rfl

private def sub_13 : C := C.fc 33 3 (C.fc 29 28 (C.br 22 (C.br 15 (C.br 25 (C.br 6 (C.br 5 (C.fk 60 [(0,16),(1,11),(8,27),(9,16),(16,22),(17,22),(19,60),(20,11),(21,16),(26,11),(30,16),(32,16),(38,16),(44,60),(45,60),(46,33),(49,16)] []) (C.fk 6 [(0,1),(4,4),(5,2),(8,1),(9,1),(19,6),(20,3),(26,3),(30,2),(32,3),(36,3),(38,1),(41,4),(44,6),(45,6),(49,4)] [(21,46,1)])) (C.br 5 (C.fk 60 [(0,16),(1,11),(7,60),(8,27),(9,16),(16,22),(17,22),(20,11),(21,16),(26,11),(30,16),(31,60),(32,16),(38,16),(42,60),(45,60),(46,33),(49,16)] []) (C.fk 6 [(0,1),(4,4),(5,2),(7,6),(8,1),(9,1),(20,3),(26,3),(30,2),(31,6),(32,3),(36,3),(38,1),(41,4),(42,6),(45,6),(49,4)] [(21,46,1)]))) (C.br 5 (C.fk 60 [(0,16),(1,11),(8,27),(9,16),(16,22),(17,22),(20,11),(21,16),(24,60),(26,11),(30,16),(32,16),(38,16),(42,60),(43,60),(45,60),(46,33),(48,60),(49,16)] []) (C.fk 6 [(0,1),(4,4),(5,2),(8,1),(9,1),(20,3),(24,6),(26,3),(30,2),(32,3),(36,3),(38,1),(41,4),(42,6),(43,6),(45,6),(48,6),(49,4)] [(21,46,1)]))) (C.br 7 (C.br 5 (C.br 14 (C.fk 2 [(0,1),(1,1),(8,1),(9,1),(13,2),(16,1),(17,1),(21,2),(24,1),(27,2),(31,1),(47,2),(48,1)] []) (C.fc 15 47 (C.fc 42 42 (C.fk 2 [(0,1),(1,1),(8,1),(9,1),(13,2),(16,1),(17,1),(18,1),(21,2),(24,1),(27,2),(48,1)] [])))) (C.br 12 (C.fc 27 26 (C.fc 4 4 (C.fk 2 [(1,2),(8,2),(14,2),(16,2),(21,2),(24,1),(31,1),(47,2),(48,1)] []))) (C.fc 45 45 (C.fk 6 [(0,1),(4,4),(5,2),(8,1),(9,1),(13,6),(15,3),(20,3),(24,3),(26,3),(30,2),(31,3),(32,3),(36,3),(38,1),(41,4),(42,3),(47,3),(48,3),(49,4)] [(21,46,1)])))) (C.br 6 (C.br 5 (C.fk 60 [(0,16),(1,11),(8,27),(9,16),(14,60),(16,22),(17,22),(20,11),(21,16),(26,11),(30,16),(32,16),(38,16),(44,60),(45,60),(46,33),(47,60),(48,60),(49,16)] []) (C.fk 6 [(0,1),(4,4),(5,2),(8,1),(9,1),(14,6),(20,3),(26,3),(30,2),(32,3),(36,3),(38,1),(41,4),(44,6),(45,6),(47,6),(48,6),(49,4)] [(21,46,1)])) (C.fc 7 44 (C.br 5 (C.br 8 (C.fk 60 [(0,24),(1,12),(6,20),(12,60),(14,20),(15,20),(16,24),(17,24),(20,12),(21,12),(25,40),(26,12),(30,12),(31,40),(32,12),(38,24),(42,20),(46,36),(47,40),(48,20)] []) (C.fk 12 [(1,2),(6,4),(8,2),(9,10),(12,12),(14,4),(15,4),(16,3),(17,3),(20,2),(21,5),(25,8),(26,2),(30,5),(31,8),(32,5),(42,4),(46,5),(47,8),(48,4),(49,10)] [])) (C.br 4 (C.fk 6 [(0,2),(6,2),(9,2),(12,6),(14,2),(15,2),(17,2),(20,2),(21,2),(25,4),(26,6),(30,2),(31,4),(36,4),(41,2),(42,2),(47,4),(48,2),(49,4)] []) (C.fc 4 46 (C.fc 27 45 (C.br 30 (C.fc 41 41 (C.fk 6 [(0,2),(6,2),(8,2),(9,2),(14,2),(15,2),(25,4),(31,4),(32,6),(38,2),(42,2),(47,4),(48,2),(49,2)] [])) (C.fk 6 [(1,3),(5,2),(6,2),(8,3),(14,2),(15,2),(16,1),(20,5),(25,4),(30,1),(31,4),(32,2),(36,3),(41,4),(42,2),(47,4),(48,2),(49,3)] [])))))))))) (C.br 44 (C.br 47 (C.fc 22 40 (C.br 5 (C.br 8 (C.fk 60 [(0,24),(1,12),(6,20),(12,60),(14,20),(16,24),(17,24),(18,20),(20,12),(21,12),(25,20),(26,12),(30,12),(31,20),(32,12),(38,24),(42,20),(43,20),(46,36),(48,20)] []) (C.fk 12 [(1,2),(6,4),(8,2),(9,10),(12,12),(14,4),(16,3),(17,3),(18,4),(20,2),(21,5),(25,4),(26,2),(30,5),(31,4),(32,5),(42,4),(43,4),(46,5),(48,4),(49,10)] [])) (C.br 4 (C.fk 6 [(0,2),(6,2),(9,2),(12,6),(14,2),(17,2),(18,2),(20,2),(21,2),(25,2),(26,6),(30,2),(31,2),(36,4),(41,2),(42,2),(43,2),(48,2),(49,4)] []) (C.fc 4 46 (C.fc 27 45 (C.br 30 (C.fc 41 41 (C.fk 6 [(0,2),(6,2),(8,2),(9,2),(14,2),(18,2),(25,2),(31,2),(32,6),(38,2),(42,2),(43,2),(48,2),(49,2)] [])) (C.fk 6 [(1,3),(5,2),(6,2),(8,3),(14,2),(16,1),(18,2),(20,5),(25,2),(30,1),(31,2),(32,2),(36,3),(41,4),(42,2),(43,2),(48,2),(49,3)] []))))))) (C.br 18 (C.fc 23 23 (C.br 5 (C.fk 60 [(0,16),(1,11),(6,60),(8,27),(9,16),(12,60),(16,22),(17,22),(20,11),(21,16),(25,60),(26,11),(30,16),(32,16),(38,16),(40,60),(46,33),(49,16)] []) (C.fk 6 [(0,1),(4,4),(5,2),(6,6),(8,1),(9,1),(12,6),(20,3),(25,6),(26,3),(30,2),(32,3),(36,3),(38,1),(40,6),(41,4),(49,4)] [(21,46,1)]))) (C.br 5 (C.fk 60 [(0,16),(1,11),(8,27),(9,16),(12,60),(16,22),(17,22),(19,60),(20,11),(21,16),(23,60),(26,11),(30,16),(31,60),(32,16),(38,16),(40,60),(43,60),(46,33),(49,16)] []) (C.fk 6 [(0,1),(4,4),(5,2),(8,1),(9,1),(12,6),(19,6),(20,3),(23,6),(26,3),(30,2),(31,6),(32,3),(36,3),(38,1),(40,6),(41,4),(43,6),(49,4)] [(21,46,1)])))) (C.br 42 (C.fc 7 7 (C.br 23 (C.br 5 (C.fk 60 [(0,16),(1,11),(8,27),(9,16),(16,22),(17,22),(18,60),(20,11),(21,16),(25,60),(26,11),(30,16),(32,16),(38,16),(40,60),(45,60),(46,33),(49,16)] []) (C.fk 6 [(0,1),(4,4),(5,2),(8,1),(9,1),(18,6),(20,3),(25,6),(26,3),(30,2),(32,3),(36,3),(38,1),(40,6),(41,4),(45,6),(49,4)] [(21,46,1)])) (C.fc 22 40 (C.fc 47 47 (C.br 5 (C.fk 2 [(0,1),(1,1),(8,1),(9,1),(13,2),(16,1),(17,1),(18,1),(21,2),(24,1),(27,2),(48,1)] []) (C.fk 12 [(0,2),(1,1),(4,7),(5,5),(8,3),(9,2),(13,2),(16,1),(17,1),(20,6),(24,1),(26,5),(27,2),(30,4),(31,11),(32,5),(36,4),(38,2),(41,6),(43,10),(45,10),(48,1),(49,7)] [])))))) (C.br 49 (C.br 32 (C.fc 27 45 (C.br 13 (C.fk 12 [(4,5),(5,2),(7,12),(9,7),(14,12),(17,5),(19,12),(20,2),(21,2),(23,12),(24,12),(30,5),(36,2),(38,2),(40,12),(41,2),(46,5)] [(15,47,12)]) (C.fc 13 43 (C.br 18 (C.fc 24 24 (C.fc 42 6 (C.fk 12 [(4,5),(5,2),(9,7),(17,5),(20,2),(21,2),(23,12),(30,5),(36,2),(38,2),(40,12),(41,2),(46,5)] []))) (C.fk 12 [(4,5),(5,2),(7,12),(9,7),(17,5),(19,12),(20,2),(21,2),(24,12),(30,5),(36,2),(38,2),(40,12),(41,2),(46,5),(48,12)] []))))) (C.br 1 (C.br 5 (C.fk 4 [(7,3),(9,4),(13,3),(14,1),(17,4),(18,1),(19,2),(21,3),(22,1),(23,2),(24,3),(26,1),(27,3),(40,3),(42,1),(44,1),(45,1),(48,1)] []) (C.fk 4 [(4,3),(5,1),(7,3),(13,3),(14,1),(16,1),(17,1),(18,1),(19,2),(20,2),(22,1),(23,2),(24,3),(26,1),(27,3),(36,2),(38,2),(40,3),(41,2),(42,1),(44,1),(45,1),(48,1)] [])) (C.fc 1 30 (C.fk 121 [(4,13),(7,77),(13,26),(14,43),(16,120),(18,43),(19,51),(21,13),(22,43),(23,69),(24,60),(26,94),(27,26),(31,17),(38,120),(40,77),(41,107),(42,26),(43,51),(44,43),(45,94),(48,9)] [])))) (C.br 38 (C.fc 8 8 (C.br 6 (C.br 48 (C.fc 22 40 (C.fc 24 24 (C.fk 12 [(1,5),(5,5),(14,12),(16,2),(17,2),(21,2),(26,2),(30,5),(32,2),(36,5),(41,2),(45,12),(46,7),(47,12)] []))) (C.fk 6 [(1,4),(4,1),(13,6),(16,2),(18,6),(21,5),(23,6),(24,6),(27,6),(30,2),(36,4),(40,6),(41,1)] [])) (C.fc 7 7 (C.fk 4 [(1,2),(13,3),(16,1),(19,1),(21,3),(23,3),(24,2),(26,1),(27,3),(30,2),(31,2),(36,3),(40,4),(41,1),(42,3),(43,1),(45,1),(48,1)] [])))) (C.br 0 (C.br 5 (C.br 6 (C.fk 6 [(9,6),(14,3),(16,2),(17,2),(18,3),(19,3),(20,2),(21,2),(22,3),(23,3),(24,3),(26,2),(30,2),(32,2),(40,3),(43,3),(44,3),(45,6),(46,2)] []) (C.fc 7 7 (C.fk 4 [(9,4),(13,3),(16,3),(17,1),(19,1),(20,3),(21,1),(23,3),(24,2),(26,1),(27,3),(31,2),(40,4),(42,3),(43,1),(45,1),(48,1)] []))) (C.br 12 (C.fc 27 26 (C.fc 4 4 (C.fk 24 [(7,18),(8,24),(14,12),(16,24),(18,9),(19,12),(20,24),(22,12),(23,12),(24,12),(25,3),(31,3),(40,12),(42,3),(43,9),(44,6)] []))) (C.fc 45 45 (C.fk 120 [(4,86),(5,34),(7,90),(8,120),(13,90),(14,30),(17,17),(18,30),(19,60),(20,51),(21,17),(22,30),(23,60),(24,90),(26,17),(30,51),(32,103),(40,90),(41,51),(42,30),(44,30),(48,30)] [])))) (C.fc 0 1 (C.fc 49 8 (C.fc 38 20 (C.br 6 (C.fk 6 [(5,2),(14,3),(16,2),(17,2),(18,3),(19,3),(22,3),(23,3),(24,3),(26,6),(36,2),(40,3),(41,2),(43,3),(44,3),(45,6)] []) (C.fc 7 7 (C.fk 4 [(4,2),(5,2),(13,2),(16,2),(17,2),(19,1),(23,3),(24,2),(26,2),(27,2),(31,2),(40,4),(42,3),(43,1),(45,2),(48,1)] [])))))))))))))

private theorem ok_13 : checkC 1024 163879847936 1 sub_13 = true := rfl

private def sub_14 : C := C.br 26 (C.br 37 (C.br 35 (C.fc 33 11 (C.br 36 (C.br 0 (C.br 23 (C.br 7 (C.fk 12 [(2,3),(12,6),(13,3),(14,3),(15,3),(17,4),(18,3),(19,6),(20,4),(21,4),(24,6),(25,3),(30,4),(31,3),(34,12),(40,6),(41,4),(42,3),(43,3),(45,3)] []) (C.fk 6 [(2,3),(6,3),(7,3),(15,3),(17,2),(18,3),(19,3),(20,2),(21,2),(25,3),(30,2),(34,6),(39,3),(41,2),(43,3),(44,3),(45,3)] [])) (C.br 14 (C.br 25 (C.fc 23 47 (C.fk 6 [(7,2),(12,2),(13,2),(17,2),(18,6),(20,2),(21,2),(30,2),(34,6),(39,2),(40,6),(41,2),(44,2)] [])) (C.fk 24 [(6,10),(7,7),(12,14),(13,7),(17,8),(20,8),(21,8),(24,7),(25,7),(30,8),(31,7),(34,24),(39,3),(40,24),(41,8),(44,3),(47,24),(48,17)] [])) (C.br 43 (C.fk 120 [(2,35),(6,35),(7,14),(12,71),(15,14),(17,40),(19,28),(20,40),(21,40),(23,42),(24,71),(30,40),(31,14),(34,120),(39,35),(40,71),(41,40),(42,56),(44,35),(45,14),(47,35),(48,78)] []) (C.br 6 (C.fc 14 15 (C.fc 23 48 (C.fc 19 19 (C.fc 43 13 (C.fc 24 24 (C.fc 39 39 (C.fk 3 [(17,1),(20,1),(21,1),(30,1),(34,2),(41,1),(45,2)] []))))))) (C.br 18 (C.fc 23 47 (C.fc 14 42 (C.fk 12 [(7,5),(12,2),(13,5),(17,4),(20,4),(21,4),(25,10),(30,4),(34,12),(39,5),(40,12),(41,4),(43,2),(44,2)] []))) (C.fk 6 [(2,6),(7,3),(13,3),(14,3),(17,2),(20,2),(21,2),(23,3),(30,2),(31,6),(34,6),(39,3),(41,2),(42,3),(43,3),(47,3),(48,3)] [])))))) (C.br 23 (C.fk 60 [(1,60),(2,9),(6,15),(7,30),(12,26),(13,5),(14,9),(15,25),(18,24),(19,29),(24,14),(25,28),(31,7),(34,60),(38,60),(39,4),(40,26),(41,60),(42,7),(43,18),(44,11),(45,25)] []) (C.br 14 (C.fk 12 [(1,12),(6,4),(7,4),(12,6),(13,4),(18,1),(23,1),(24,2),(25,3),(31,4),(34,12),(38,12),(39,2),(40,12),(41,12),(44,2),(47,11),(48,6)] []) (C.br 43 (C.fk 25 [(1,24),(2,7),(6,7),(7,3),(12,14),(15,3),(19,6),(23,8),(24,14),(31,3),(34,24),(38,24),(39,7),(40,14),(41,24),(42,11),(44,7),(45,3),(47,7),(48,16)] []) (C.br 2 (C.br 6 (C.fc 14 15 (C.fc 23 48 (C.fc 19 19 (C.fc 43 13 (C.fc 24 24 (C.fc 39 39 (C.fk 1 [(1,1),(34,1),(38,1),(41,1)] []))))))) (C.fk 6 [(1,6),(7,3),(13,3),(14,2),(15,4),(18,2),(23,2),(25,2),(31,4),(34,6),(38,6),(39,3),(41,6),(42,4),(43,3)] [])) (C.br 6 (C.fc 14 15 (C.fc 2 45 (C.fc 23 48 (C.fc 19 19 (C.fc 39 39 (C.fc 43 13 (C.fc 24 24 (C.fk 1 [(1,1),(34,1),(38,1),(41,1)] [])))))))) (C.fk 1 [(1,1),(7,1),(23,1),(31,1),(34,1),(38,1),(40,1),(41,1),(42,1),(43,1),(45,1)] []))))))) (C.br 23 (C.br 7 (C.fk 12 [(0,5),(1,5),(2,3),(5,10),(12,6),(13,3),(14,3),(15,3),(16,10),(18,3),(19,6),(20,5),(21,2),(24,6),(25,3),(30,2),(31,3),(34,12),(36,2),(38,2),(40,6),(42,3),(43,3),(45,3)] []) (C.fk 12 [(0,5),(1,5),(5,12),(6,6),(7,6),(15,6),(16,12),(18,6),(19,6),(20,5),(21,2),(25,6),(30,2),(34,12),(38,2),(39,6),(40,6),(43,6),(44,6),(45,6)] [(17,41,2)])) (C.br 14 (C.br 25 (C.fc 23 47 (C.fk 12 [(0,5),(1,5),(5,10),(7,4),(12,4),(13,4),(16,10),(18,12),(20,5),(21,2),(30,2),(34,12),(36,2),(38,2),(39,4),(40,12),(44,4)] [])) (C.fk 120 [(0,48),(1,48),(5,120),(6,51),(7,34),(12,69),(13,34),(16,120),(20,48),(21,24),(24,34),(25,34),(30,24),(31,34),(34,120),(38,24),(39,17),(40,120),(44,17),(47,120),(48,86)] [(17,41,24)])) (C.br 43 (C.fk 1001 [(0,400),(1,400),(2,294),(5,1000),(6,294),(7,118),(12,588),(15,118),(16,1000),(19,235),(20,400),(21,200),(23,353),(24,588),(30,200),(31,118),(34,1000),(38,200),(39,294),(40,588),(42,471),(44,294),(45,118),(47,294),(48,647)] [(17,41,200)]) (C.br 2 (C.br 6 (C.fc 14 15 (C.fc 23 48 (C.fc 19 19 (C.fc 43 13 (C.fc 24 24 (C.fc 39 39 (C.fk 2 [(0,1),(1,1),(5,2),(16,2),(20,1),(34,2)] []))))))) (C.br 18 (C.fc 23 47 (C.fc 14 42 (C.fk 12 [(0,5),(1,5),(5,10),(7,5),(12,2),(13,5),(16,10),(20,5),(21,2),(25,10),(30,2),(34,12),(36,2),(38,2),(39,5),(43,2),(44,2)] []))) (C.fk 12 [(0,5),(1,5),(5,12),(7,5),(12,2),(13,5),(15,12),(16,12),(20,5),(21,2),(30,2),(31,12),(34,12),(38,2),(39,5),(42,12),(43,2),(44,2),(48,12)] [(24,25,2),(17,41,2)]))) (C.br 6 (C.fc 14 15 (C.fc 2 45 (C.fc 23 48 (C.fc 19 19 (C.fc 39 39 (C.fc 43 13 (C.fc 24 24 (C.fk 2 [(0,1),(1,1),(5,2),(16,2),(20,1),(34,2)] [])))))))) (C.fk 2 [(0,1),(1,1),(5,2),(7,2),(16,2),(20,1),(23,2),(31,2),(34,2),(40,2),(42,2),(43,2),(45,2)] [])))))))) (C.fc 29 34 (C.br 0 (C.fc 11 11 (C.br 30 (C.br 14 (C.fk 12 [(4,12),(6,5),(7,4),(9,12),(12,7),(13,4),(16,12),(18,1),(19,4),(21,12),(23,1),(24,3),(25,5),(31,3),(39,1),(40,12),(44,1),(47,7),(48,4)] [(5,36,12)]) (C.br 2 (C.fc 35 4 (C.br 6 (C.fk 2 [(9,2),(14,1),(15,1),(18,2),(24,1),(39,2),(41,2),(43,1),(44,1)] []) (C.fk 12 [(7,4),(9,12),(12,1),(13,4),(15,12),(18,4),(23,4),(24,2),(25,2),(31,6),(39,6),(41,12),(42,12),(43,5),(44,1),(48,2)] [(19,47,4)]))) (C.fc 3 3 (C.fk 4 [(4,4),(7,1),(9,4),(14,1),(16,4),(18,1),(19,2),(21,4),(23,3),(24,1),(31,1),(39,1),(40,4),(42,1),(43,3),(44,2),(45,4)] [(12,13,1),(5,36,4),(15,47,1)])))) (C.br 14 (C.fk 12 [(4,12),(6,5),(7,4),(9,12),(12,7),(13,4),(17,12),(18,1),(19,4),(20,12),(23,1),(24,3),(25,5),(31,3),(39,1),(40,12),(44,1),(47,7),(48,4)] []) (C.br 2 (C.fc 35 4 (C.br 6 (C.fk 2 [(9,2),(14,1),(15,1),(17,2),(18,2),(20,2),(24,1),(39,2),(43,1),(44,1)] []) (C.fk 12 [(7,4),(9,12),(12,1),(13,4),(15,12),(17,12),(18,4),(20,12),(23,4),(24,2),(25,2),(31,6),(39,6),(42,12),(43,5),(44,1),(48,2)] [(19,47,4)]))) (C.fc 3 3 (C.fk 4 [(4,4),(7,1),(9,4),(14,1),(17,4),(18,1),(19,2),(20,4),(23,3),(24,1),(31,1),(39,1),(40,4),(42,1),(43,3),(44,2),(45,4)] [(12,13,1),(15,47,1)])))))) (C.br 47 (C.br 42 (C.br 18 (C.fk 120 [(0,27),(1,93),(4,27),(7,30),(9,27),(11,93),(12,30),(13,30),(16,53),(17,13),(20,13),(21,53),(24,30),(25,60),(33,27),(35,93),(36,40),(38,53),(39,60),(40,120),(41,53),(43,30),(44,30)] []) (C.fk 61 [(0,13),(1,47),(4,13),(7,24),(9,13),(11,47),(12,12),(13,24),(16,27),(17,7),(18,12),(20,7),(21,27),(31,48),(33,13),(35,47),(36,20),(38,27),(39,24),(40,60),(41,27),(43,12),(44,12),(48,48)] [])) (C.br 17 (C.fc 1 1 (C.fk 6 [(4,6),(6,1),(7,1),(9,6),(11,6),(12,3),(13,1),(14,4),(18,2),(21,6),(24,2),(25,1),(31,1),(39,2),(40,6),(42,2),(44,2),(48,3)] [])) (C.fk 6 [(1,6),(6,1),(7,1),(11,6),(12,3),(13,1),(14,4),(16,6),(18,2),(24,2),(25,1),(31,1),(35,6),(38,6),(39,2),(40,6),(41,6),(42,2),(44,2),(48,3)] []))) (C.br 14 (C.br 17 (C.fc 1 1 (C.fk 12 [(4,12),(6,5),(7,3),(9,12),(11,12),(12,7),(13,3),(19,9),(21,12),(23,9),(24,3),(25,3),(31,3),(39,2),(40,12),(44,2),(47,3)] [])) (C.fk 12 [(1,12),(6,5),(7,3),(11,12),(12,7),(13,3),(16,12),(19,9),(23,9),(24,3),(25,3),(31,3),(35,12),(38,12),(39,2),(40,12),(41,12),(44,2),(47,3)] [])) (C.fk 60 [(1,60),(3,60),(4,60),(7,12),(9,40),(11,60),(12,8),(13,12),(15,60),(16,40),(19,36),(21,40),(23,60),(24,28),(31,24),(38,20),(39,40),(41,20),(42,24),(43,32),(44,8)] [(5,36,20)])))))) (C.br 12 (C.fc 28 28 (C.br 8 (C.fc 10 11 (C.br 43 (C.br 0 (C.br 20 (C.br 44 (C.fk 1001 [(2,98),(3,366),(4,98),(5,366),(6,512),(15,260),(16,366),(17,366),(18,309),(19,179),(22,106),(23,358),(31,179),(35,537),(36,268),(40,537),(41,268),(42,309),(47,203),(48,333)] []) (C.fk 120 [(2,6),(3,42),(4,6),(5,42),(7,88),(15,29),(16,42),(17,42),(18,32),(19,36),(22,13),(23,36),(24,88),(35,71),(36,36),(40,71),(41,36),(42,32),(44,32),(47,19),(48,52)] [])) (C.fk 12 [(6,4),(7,1),(15,4),(18,3),(19,3),(21,12),(22,1),(23,4),(24,4),(30,12),(31,1),(35,12),(36,12),(40,7),(42,5),(44,7),(47,1),(48,5)] [])) (C.br 44 (C.br 6 (C.fk 61 [(0,14),(1,46),(2,11),(3,14),(4,11),(5,14),(15,7),(16,28),(17,14),(18,25),(19,18),(21,14),(22,7),(23,18),(35,35),(36,18),(38,46),(40,35),(41,18),(47,18),(48,18)] []) (C.fk 4 [(0,1),(1,3),(2,1),(3,1),(4,1),(5,1),(6,1),(15,1),(16,2),(17,1),(21,1),(23,2),(31,3),(35,2),(36,1),(38,3),(40,2),(41,1),(42,3),(47,1),(48,1)] [])) (C.fk 120 [(0,27),(1,93),(2,17),(3,27),(4,17),(5,27),(7,91),(15,21),(16,55),(17,27),(18,29),(19,38),(21,27),(22,6),(23,38),(24,91),(35,76),(36,38),(38,93),(40,76),(41,38),(42,29),(44,29),(47,23),(48,53)] []))) (C.br 0 (C.br 20 (C.br 6 (C.br 2 (C.fk 2 [(14,2),(17,1),(18,2),(22,2),(35,2),(36,1),(41,1),(44,2)] []) (C.fk 24 [(2,9),(3,15),(4,9),(5,11),(14,6),(16,11),(17,11),(18,9),(19,9),(22,3),(23,9),(36,2),(40,12),(41,2),(43,18),(44,24),(47,6),(48,6)] [])) (C.br 3 (C.br 4 (C.fk 2 [(7,2),(14,1),(18,1),(22,2),(25,1),(31,1),(36,2),(41,2),(43,1)] []) (C.fc 4 5 (C.br 24 (C.fc 7 7 (C.fc 43 14 (C.fk 2 [(17,2),(18,1),(40,2),(47,1),(48,1)] []))) (C.fk 4 [(7,4),(14,1),(17,4),(22,3),(25,4),(31,4),(40,1),(42,3),(47,1)] [])))) (C.br 2 (C.fk 6 [(6,1),(7,5),(14,2),(15,3),(16,3),(18,3),(19,2),(22,6),(24,1),(25,4),(31,1),(35,6),(36,3),(41,3),(43,1),(47,1)] [(23,48,1)]) (C.fc 2 40 (C.fc 3 35 (C.fk 60 [(5,20),(6,9),(7,51),(14,42),(16,20),(17,20),(18,14),(19,9),(23,14),(24,9),(25,23),(31,28),(36,20),(41,20),(43,18),(47,37),(48,9)] [])))))) (C.br 7 (C.br 18 (C.fk 2 [(2,1),(21,2),(23,1),(24,2),(30,2),(35,1),(36,2),(40,1),(42,2),(47,1)] []) (C.fk 4 [(14,1),(19,3),(21,4),(22,2),(30,4),(31,4),(35,4),(36,4),(40,2),(43,3),(47,1),(48,1)] [])) (C.br 22 (C.fk 4 [(2,4),(4,4),(6,3),(15,2),(18,1),(21,4),(30,4),(42,1),(43,1),(44,4),(47,2),(48,3)] []) (C.fk 12 [(6,5),(7,5),(14,2),(18,5),(19,5),(21,12),(22,5),(23,5),(25,2),(30,12),(31,2),(35,12),(36,12),(40,12),(43,10),(44,7),(47,2)] [(15,40,5)])))) (C.br 7 (C.br 24 (C.fc 43 14 (C.br 2 (C.fk 2 [(1,2),(16,1),(18,2),(22,2),(35,2),(36,1),(38,2),(41,1)] []) (C.fk 24 [(0,6),(1,18),(2,8),(3,16),(4,8),(5,6),(16,13),(17,6),(18,8),(19,8),(21,6),(23,8),(36,5),(38,18),(40,16),(41,5),(47,8),(48,8)] []))) (C.br 14 (C.fk 2 [(1,2),(16,1),(25,2),(31,2),(35,2),(36,1),(38,2),(40,2),(41,1),(47,2)] []) (C.fc 43 25 (C.fk 12 [(0,3),(1,9),(2,5),(3,3),(4,5),(5,3),(14,3),(15,2),(16,7),(17,3),(21,3),(22,2),(23,7),(31,12),(35,3),(36,2),(38,9),(40,3),(41,2),(42,9),(47,3)] [])))) (C.br 19 (C.fk 4 [(1,4),(2,2),(4,2),(6,4),(14,2),(16,3),(23,2),(35,2),(36,1),(38,4),(40,2),(41,1),(43,2),(44,4),(48,2)] []) (C.br 31 (C.fc 7 44 (C.fk 4 [(0,1),(1,3),(2,1),(3,1),(4,1),(5,1),(16,2),(17,1),(19,1),(21,1),(22,1),(23,1),(25,3),(35,2),(36,1),(38,3),(40,2),(41,1),(42,3),(43,1),(47,2)] [])) (C.fk 24 [(0,7),(1,17),(2,10),(3,7),(4,10),(5,7),(6,24),(16,14),(17,7),(18,24),(21,7),(22,7),(35,7),(36,3),(38,17),(40,7),(41,3),(43,24),(44,24),(47,17)] []))))))) (C.fc 34 34 (C.br 0 (C.fc 11 11 (C.br 47 (C.fk 60 [(3,60),(6,12),(7,24),(9,60),(14,36),(17,20),(18,24),(20,20),(21,20),(22,60),(24,12),(25,12),(30,20),(31,12),(41,20),(42,12),(43,12),(44,24),(48,24)] []) (C.br 43 (C.fk 24 [(2,3),(3,21),(4,3),(6,7),(7,7),(9,24),(15,21),(17,8),(18,3),(19,14),(20,8),(21,8),(23,24),(24,7),(30,8),(31,7),(41,8),(42,3),(44,10),(47,3)] [(23,48,3)]) (C.br 9 (C.fk 6 [(3,6),(5,6),(6,2),(7,3),(15,4),(16,6),(18,1),(19,4),(20,6),(22,2),(23,3),(24,2),(25,2),(31,1),(43,2),(44,1),(47,1)] []) (C.fc 9 36 (C.br 17 (C.fk 4 [(2,4),(4,4),(7,3),(14,1),(19,3),(21,4),(23,3),(25,1),(31,1),(43,3),(44,1),(47,1)] []) (C.fk 4 [(2,4),(4,4),(7,3),(14,1),(19,3),(23,3),(25,1),(30,4),(31,1),(41,4),(43,3),(44,1),(47,1)] []))))))) (C.br 47 (C.br 17 (C.fc 1 1 (C.fk 12 [(3,12),(5,12),(6,2),(7,5),(11,12),(14,7),(18,5),(21,12),(22,12),(24,2),(25,2),(31,2),(42,2),(43,2),(44,5),(48,5)] [])) (C.fk 12 [(1,12),(3,12),(6,2),(7,5),(11,12),(14,7),(16,12),(18,5),(22,12),(24,2),(25,2),(31,2),(38,12),(41,12),(42,2),(43,2),(44,5),(48,5)] [])) (C.br 18 (C.fk 24 [(1,24),(2,16),(4,16),(6,8),(7,8),(9,13),(11,24),(14,8),(16,13),(21,13),(23,16),(24,8),(25,8),(35,8),(38,11),(40,8),(41,11),(42,8),(43,8),(44,8),(47,8)] [(5,36,3)]) (C.br 6 (C.fc 19 19 (C.fk 2 [(1,2),(2,1),(4,1),(9,1),(11,2),(14,1),(16,1),(21,1),(23,1),(35,1),(38,1),(40,1),(41,1),(43,1),(44,2),(48,1)] [])) (C.fk 6 [(1,6),(2,6),(4,6),(7,6),(9,4),(11,6),(16,4),(19,6),(21,4),(23,6),(31,6),(38,2),(41,2),(43,6)] [(5,36,2)])))))))) (C.br 43 (C.br 44 (C.br 6 (C.br 8 (C.fc 10 11 (C.br 0 (C.br 20 (C.fk 1001 [(3,333),(5,333),(12,476),(15,548),(16,333),(17,333),(18,619),(19,71),(22,310),(23,71),(28,524),(35,667),(36,333),(37,476),(40,143),(41,333),(45,524),(47,310),(48,310)] []) (C.fk 12 [(12,3),(15,5),(18,7),(19,2),(21,12),(22,3),(23,2),(28,9),(30,12),(35,12),(36,12),(37,3),(40,3),(45,9),(47,3),(48,3)] [])) (C.br 5 (C.fk 12 [(1,12),(12,3),(15,5),(16,12),(18,7),(19,2),(21,12),(22,3),(23,2),(28,9),(35,12),(37,3),(40,3),(45,9),(47,3),(48,3)] []) (C.fk 12 [(1,12),(4,12),(12,3),(15,5),(18,7),(19,2),(22,3),(23,2),(28,9),(36,12),(37,3),(38,12),(40,3),(41,12),(45,9),(47,3),(48,3)] [])))) (C.fc 34 34 (C.br 0 (C.fc 11 11 (C.fk 24 [(4,16),(9,24),(12,7),(15,10),(17,8),(18,14),(19,3),(20,8),(21,8),(22,7),(23,3),(28,17),(30,8),(35,8),(37,7),(40,7),(41,8),(45,17),(47,7),(48,7)] [])) (C.br 17 (C.fc 1 1 (C.fk 12 [(4,12),(9,12),(11,12),(12,3),(15,5),(18,7),(19,2),(21,12),(22,3),(23,2),(28,9),(37,3),(40,3),(45,9),(47,3),(48,3)] [])) (C.fk 12 [(1,12),(11,12),(12,3),(15,5),(16,12),(18,7),(19,2),(22,3),(23,2),(28,9),(35,12),(37,3),(38,12),(40,3),(41,12),(45,9),(47,3),(48,3)] []))))) (C.br 40 (C.fc 37 28 (C.fc 12 45 (C.fk 60 [(0,34),(1,23),(3,26),(4,34),(5,11),(11,26),(16,40),(17,11),(20,23),(21,31),(23,60),(30,3),(31,60),(33,34),(34,60),(36,9),(38,3),(41,6),(42,60)] []))) (C.fk 6 [(1,5),(11,6),(15,6),(16,2),(21,4),(22,6),(28,6),(30,1),(31,6),(34,6),(35,6),(36,4),(38,1),(41,2),(42,6),(45,6)] []))) (C.br 40 (C.fc 37 28 (C.fc 12 45 (C.br 36 (C.fk 12 [(0,6),(1,3),(4,12),(7,10),(17,3),(18,2),(19,5),(20,3),(21,3),(23,5),(24,10),(30,3),(33,12),(34,12),(38,3),(41,6),(42,2),(44,2),(47,2),(48,5)] []) (C.fk 12 [(1,6),(3,12),(5,12),(7,10),(11,12),(16,12),(18,2),(19,5),(20,6),(23,5),(24,10),(34,12),(38,6),(42,2),(44,2),(47,2),(48,5)] [])))) (C.br 6 (C.fc 24 24 (C.fk 6 [(1,5),(11,6),(15,6),(16,2),(18,6),(21,4),(22,6),(28,6),(30,1),(34,6),(35,6),(36,4),(38,1),(41,2),(45,6)] [])) (C.fk 6 [(1,5),(7,6),(11,6),(15,6),(16,2),(21,4),(24,6),(30,1),(34,6),(35,6),(36,4),(37,6),(38,1),(41,2),(42,6),(45,6),(48,6)] [])))) (C.br 15 (C.br 24 (C.fc 13 13 (C.fk 6 [(1,5),(6,6),(11,6),(16,2),(18,6),(21,4),(22,6),(28,6),(30,1),(34,6),(35,6),(36,4),(38,1),(41,2),(45,6)] [])) (C.br 6 (C.fk 6 [(1,5),(11,6),(13,6),(16,2),(19,6),(21,4),(22,6),(25,6),(28,6),(30,1),(34,6),(35,6),(36,4),(38,1),(41,2),(45,6)] []) (C.fk 6 [(1,5),(11,6),(13,6),(16,2),(21,4),(22,6),(25,6),(28,6),(30,1),(31,6),(34,6),(35,6),(36,4),(38,1),(41,2),(42,6),(45,6)] []))) (C.br 2 (C.fc 33 11 (C.br 13 (C.br 21 (C.br 0 (C.fk 4 [(6,1),(7,3),(14,3),(15,1),(18,1),(22,1),(24,1),(25,3),(28,1),(30,4),(34,4),(35,4),(36,4),(37,3),(47,3)] []) (C.fk 4 [(1,4),(6,1),(7,3),(14,3),(15,1),(16,4),(18,1),(22,1),(24,1),(25,3),(28,1),(34,4),(35,4),(37,3),(38,4),(47,3)] [])) (C.br 20 (C.br 5 (C.fc 35 35 (C.fk 4 [(1,4),(6,1),(7,3),(9,4),(14,3),(15,1),(17,4),(18,1),(22,1),(24,1),(25,3),(28,1),(37,3),(47,3)] [])) (C.fk 4 [(1,4),(4,4),(6,1),(7,3),(14,3),(15,1),(18,1),(22,1),(24,1),(25,3),(28,1),(34,4),(36,4),(37,3),(41,4),(47,3)] [])) (C.fc 21 41 (C.fk 4 [(4,4),(6,1),(7,3),(14,3),(15,1),(16,4),(18,1),(22,1),(24,1),(25,3),(28,1),(30,4),(34,4),(37,3),(38,4),(47,3)] [])))) (C.fc 12 39 (C.fc 13 44 (C.fc 37 22 (C.fk 12 [(0,5),(1,4),(5,1),(9,1),(14,12),(16,3),(17,2),(20,3),(21,4),(25,12),(29,1),(30,2),(31,12),(34,11),(35,11),(36,7),(38,2),(41,4),(47,12)] [])))))) (C.fc 45 45 (C.br 36 (C.br 0 (C.fc 11 11 (C.fk 24 [(4,24),(6,5),(7,5),(8,24),(13,24),(14,19),(15,5),(17,8),(18,5),(20,8),(21,8),(25,14),(28,19),(30,8),(31,14),(37,5),(40,19),(41,8),(47,19),(48,5)] [(24,44,5)])) (C.fk 6 [(1,6),(4,6),(6,2),(7,1),(13,5),(14,5),(18,1),(25,3),(28,5),(31,3),(33,6),(34,6),(37,1),(38,6),(40,6),(41,6),(43,1),(47,5),(48,2)] [(22,23,1),(19,42,1)])) (C.br 0 (C.fc 11 11 (C.fk 6 [(3,6),(5,6),(6,2),(7,1),(9,6),(13,5),(14,5),(16,6),(18,1),(20,6),(25,3),(28,5),(31,3),(37,1),(40,6),(43,1),(47,5),(48,2)] [(22,23,1),(19,42,1)])) (C.fk 6 [(1,6),(3,6),(5,6),(6,2),(7,1),(11,6),(13,5),(14,5),(16,6),(18,1),(25,3),(28,5),(31,3),(34,6),(37,1),(38,6),(40,6),(43,1),(47,5),(48,2)] [(22,23,1),(19,42,1)]))))))))) (C.fc 27 45 (C.br 9 (C.fc 34 34 (C.br 4 (C.fc 3 3 (C.fc 26 32 (C.br 13 (C.br 22 (C.br 15 (C.fk 12 [(0,12),(6,3),(17,4),(18,3),(19,3),(20,4),(21,4),(24,3),(25,6),(28,12),(30,4),(31,3),(41,4),(42,6),(48,3)] []) (C.fk 12 [(0,12),(6,2),(7,5),(14,10),(15,2),(17,4),(18,2),(20,4),(21,4),(24,2),(25,5),(28,7),(30,4),(31,5),(41,4),(47,10),(48,5)] [])) (C.fk 12 [(0,12),(7,9),(14,3),(17,4),(18,3),(19,6),(20,4),(21,4),(22,3),(23,6),(24,9),(30,4),(37,9),(39,3),(40,9),(41,4),(42,3),(48,3)] [])) (C.br 6 (C.br 14 (C.fc 13 44 (C.fk 4 [(0,4),(17,1),(20,1),(21,1),(25,4),(30,1),(39,4),(40,4),(41,1),(47,4)] [])) (C.fk 60 [(0,60),(14,11),(15,16),(17,20),(18,33),(19,16),(20,20),(21,20),(22,22),(23,16),(30,20),(39,60),(40,22),(41,20),(43,49),(44,60),(47,11),(48,11)] [])) (C.br 42 (C.fk 60 [(0,60),(7,6),(13,12),(15,24),(17,20),(18,36),(20,20),(21,20),(22,18),(23,18),(24,6),(28,36),(30,20),(31,18),(37,6),(39,18),(40,18),(41,20),(43,48),(44,36),(47,18),(48,6)] []) (C.br 7 (C.fc 13 43 (C.fc 42 19 (C.fk 4 [(0,4),(15,4),(17,1),(20,1),(21,1),(28,4),(30,1),(31,4),(41,1),(48,4)] []))) (C.fc 6 31 (C.fc 44 44 (C.fk 24 [(0,24),(14,10),(15,3),(17,8),(19,17),(20,8),(21,8),(22,10),(23,3),(25,10),(30,8),(39,24),(40,10),(41,8),(42,7),(43,3),(48,10)] []))))))))) (C.br 13 (C.br 22 (C.br 15 (C.fk 12 [(3,12),(5,12),(6,3),(11,12),(16,4),(18,3),(19,3),(20,4),(24,3),(25,6),(26,4),(28,12),(30,8),(31,3),(32,4),(42,6),(46,8),(48,3)] []) (C.fk 12 [(3,12),(5,12),(6,2),(11,12),(14,10),(15,2),(16,4),(18,2),(20,4),(24,2),(25,5),(26,4),(28,12),(30,8),(31,5),(32,4),(46,8),(47,10),(48,5)] [])) (C.fk 12 [(3,12),(5,12),(7,12),(11,12),(14,3),(16,4),(18,3),(19,9),(20,4),(23,6),(24,9),(25,3),(26,4),(30,8),(32,4),(37,12),(40,12),(46,8)] [(15,47,3)])) (C.br 6 (C.br 14 (C.fc 13 44 (C.fk 4 [(3,4),(5,4),(11,4),(16,1),(19,4),(20,1),(25,4),(26,1),(30,3),(32,1),(39,4),(40,4),(46,3)] [])) (C.fk 60 [(3,60),(5,60),(11,60),(14,11),(15,16),(16,20),(18,33),(19,16),(20,20),(22,22),(23,16),(26,20),(30,40),(32,20),(39,60),(40,22),(43,49),(44,60),(46,40),(47,11),(48,11)] [])) (C.br 18 (C.br 15 (C.fc 42 42 (C.fk 4 [(3,4),(5,4),(11,4),(16,1),(20,1),(23,4),(26,1),(28,4),(30,3),(32,1),(43,4),(44,4),(46,3)] [])) (C.fk 4 [(3,4),(5,4),(6,2),(11,4),(13,1),(16,1),(20,1),(24,1),(25,1),(26,1),(28,4),(30,3),(32,1),(40,4),(42,2),(43,2),(44,2),(46,3),(47,4)] [])) (C.br 25 (C.fc 13 44 (C.fc 31 31 (C.fk 12 [(3,12),(5,12),(11,12),(14,3),(15,3),(16,4),(19,3),(20,4),(22,6),(23,3),(26,4),(30,8),(32,4),(39,12),(40,3),(42,6),(46,8),(47,3)] []))) (C.br 14 (C.fc 13 44 (C.fc 6 31 (C.fc 25 48 (C.fk 4 [(3,4),(5,4),(11,4),(16,1),(20,1),(26,1),(30,3),(32,1),(39,4),(40,4),(46,3),(47,4)] [])))) (C.fc 43 43 (C.fk 4 [(3,4),(5,4),(7,4),(11,4),(15,4),(16,1),(20,1),(26,1),(30,3),(31,4),(32,1),(37,4),(42,4),(46,3),(48,4)] []))))))))) (C.br 5 (C.br 13 (C.br 22 (C.br 15 (C.br 25 (C.fk 60 [(0,9),(1,15),(3,60),(6,20),(9,9),(10,9),(11,51),(16,21),(17,21),(18,20),(19,20),(20,6),(26,6),(28,60),(30,18),(31,20),(32,18),(34,51),(38,36),(42,20),(46,54)] []) (C.fk 24 [(0,4),(1,6),(3,24),(9,4),(10,4),(11,20),(16,8),(17,8),(20,2),(24,24),(26,2),(28,24),(30,7),(32,7),(34,20),(38,14),(42,24),(46,22),(48,24)] [])) (C.br 18 (C.fc 47 47 (C.fk 24 [(0,4),(1,6),(3,24),(9,4),(10,4),(11,20),(14,24),(16,8),(17,8),(20,2),(25,24),(26,2),(28,24),(30,7),(32,7),(34,20),(38,14),(46,22)] [])) (C.fk 24 [(0,4),(1,6),(3,24),(9,4),(10,4),(11,20),(14,24),(16,8),(17,8),(20,2),(26,2),(28,24),(30,7),(31,24),(32,7),(34,20),(38,14),(46,22),(47,24),(48,24)] []))) (C.br 6 (C.fk 24 [(0,4),(1,6),(3,24),(9,4),(11,24),(14,24),(16,8),(17,8),(18,24),(20,2),(22,24),(24,24),(26,2),(30,7),(32,7),(34,24),(38,14),(39,24),(46,22)] [(8,49,4)]) (C.fk 24 [(0,4),(1,6),(3,24),(7,24),(9,4),(11,24),(16,8),(17,8),(20,2),(23,24),(24,24),(26,2),(30,7),(32,7),(34,24),(37,24),(38,14),(40,24),(42,24),(46,22)] [(8,49,4)]))) (C.br 6 (C.br 14 (C.fc 13 44 (C.fk 24 [(0,4),(1,6),(3,24),(9,4),(11,24),(16,8),(17,8),(19,24),(20,2),(25,24),(26,2),(30,7),(32,7),(34,24),(38,14),(39,24),(40,24),(46,22)] [(8,49,4)])) (C.br 40 (C.fc 14 43 (C.fk 60 [(0,9),(1,15),(3,60),(9,9),(11,60),(16,21),(17,21),(18,20),(19,20),(20,6),(23,20),(26,6),(30,18),(32,18),(34,60),(38,36),(39,60),(44,60),(46,54),(47,20),(48,20)] [(8,49,9)])) (C.fk 24 [(0,4),(1,6),(3,24),(9,4),(11,24),(15,24),(16,8),(17,8),(18,24),(20,2),(22,24),(26,2),(30,7),(32,7),(34,24),(38,14),(39,24),(43,24),(44,24),(46,22)] [(8,49,4)]))) (C.br 18 (C.br 15 (C.fc 42 42 (C.fk 24 [(0,4),(1,6),(3,24),(9,4),(11,24),(16,8),(17,8),(20,2),(23,24),(26,2),(28,24),(30,7),(32,7),(34,24),(38,14),(43,24),(44,24),(46,22)] [(8,49,4)])) (C.fk 24 [(0,4),(1,6),(3,24),(6,12),(9,4),(11,24),(13,6),(16,8),(17,8),(20,2),(24,6),(25,6),(26,2),(28,24),(30,7),(32,7),(34,24),(38,14),(40,24),(42,12),(43,12),(44,12),(46,22),(47,24)] [(8,49,4)])) (C.br 15 (C.br 19 (C.fk 60 [(0,9),(1,15),(3,60),(6,20),(7,20),(9,9),(11,60),(13,20),(16,21),(17,21),(20,6),(23,40),(26,6),(28,40),(30,18),(31,40),(32,18),(34,60),(37,20),(38,36),(43,40),(44,20),(46,54),(48,20)] [(8,49,9)]) (C.fc 19 42 (C.fk 60 [(0,9),(1,15),(3,60),(7,20),(9,9),(11,60),(13,20),(16,21),(17,21),(18,20),(20,6),(22,20),(23,20),(26,6),(28,20),(30,18),(31,40),(32,18),(34,60),(37,20),(38,36),(39,20),(43,40),(44,20),(46,54),(48,20)] [(8,49,9)]))) (C.br 23 (C.fc 40 40 (C.fk 24 [(0,4),(1,6),(3,24),(7,24),(9,4),(11,24),(16,8),(17,8),(19,24),(20,2),(26,2),(30,7),(31,24),(32,7),(34,24),(37,24),(38,14),(43,24),(46,22)] [(8,49,4)])) (C.br 19 (C.fk 60 [(0,9),(1,15),(3,60),(6,20),(7,20),(9,9),(11,60),(13,20),(14,40),(15,20),(16,21),(17,21),(20,6),(26,6),(28,40),(30,18),(31,40),(32,18),(34,60),(37,20),(38,36),(40,40),(44,20),(46,54),(48,60)] [(8,49,9)]) (C.fc 47 47 (C.fk 24 [(0,4),(1,6),(3,24),(9,4),(11,24),(13,24),(16,8),(17,8),(20,2),(26,2),(30,7),(31,24),(32,7),(34,24),(38,14),(39,24),(40,24),(42,24),(46,22),(48,24)] [(8,49,4)])))))))) (C.br 13 (C.br 22 (C.br 15 (C.br 25 (C.br 0 (C.fc 11 11 (C.fk 12 [(3,12),(5,6),(6,4),(8,12),(18,4),(19,4),(20,3),(26,6),(28,12),(30,9),(31,4),(32,6),(36,6),(41,3),(42,4),(46,6)] [])) (C.fk 24 [(1,14),(3,24),(5,7),(6,8),(11,24),(17,3),(18,8),(19,8),(26,7),(28,24),(30,7),(31,8),(32,3),(34,24),(36,17),(38,24),(41,14),(42,8),(46,17)] [(20,21,7)])) (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(17,2),(24,12),(26,5),(28,12),(30,5),(32,2),(34,12),(36,7),(38,7),(41,5),(42,12),(46,7),(48,12)] [])) (C.br 18 (C.fc 47 47 (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(14,12),(17,2),(25,12),(26,5),(28,12),(30,5),(32,2),(34,12),(36,7),(38,7),(41,5),(46,7)] [])) (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(14,12),(17,2),(26,5),(28,12),(30,5),(31,12),(32,2),(34,12),(36,7),(38,7),(41,5),(46,7),(47,12),(48,12)] []))) (C.br 6 (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(14,12),(17,2),(18,12),(22,12),(24,12),(26,5),(30,5),(32,2),(34,12),(36,7),(38,7),(39,12),(41,5),(46,7)] []) (C.fk 12 [(1,5),(3,12),(5,5),(7,12),(11,12),(17,2),(23,12),(24,12),(26,5),(30,5),(32,2),(34,12),(36,7),(37,12),(38,7),(40,12),(41,5),(42,12),(46,7)] []))) (C.br 6 (C.br 14 (C.fc 13 44 (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(17,2),(19,12),(25,12),(26,5),(30,5),(32,2),(34,12),(36,7),(38,7),(39,12),(40,12),(41,5),(46,7)] [])) (C.br 40 (C.fc 14 43 (C.br 0 (C.fc 11 11 (C.fk 12 [(3,12),(5,6),(8,12),(18,4),(19,4),(20,3),(23,4),(26,6),(30,9),(32,6),(36,6),(37,12),(41,3),(44,12),(46,6),(47,4),(48,4)] [])) (C.fk 24 [(1,14),(3,24),(5,7),(11,24),(17,3),(18,8),(19,8),(23,8),(26,7),(30,7),(32,3),(34,24),(36,17),(38,24),(39,24),(41,14),(44,24),(46,17),(47,8),(48,8)] [(20,21,7)]))) (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(15,12),(17,2),(18,12),(22,12),(26,5),(30,5),(32,2),(34,12),(36,7),(38,7),(39,12),(41,5),(43,12),(44,12),(46,7)] []))) (C.br 42 (C.br 7 (C.fc 13 43 (C.fk 60 [(1,12),(3,60),(5,24),(11,60),(15,60),(24,60),(26,24),(28,60),(30,24),(32,24),(34,60),(36,36),(38,48),(41,36),(46,36),(48,60)] [(20,21,12)])) (C.br 0 (C.fc 11 11 (C.fk 12 [(3,12),(5,6),(7,2),(8,12),(15,5),(18,10),(20,3),(22,5),(23,2),(26,6),(30,9),(31,2),(32,6),(36,6),(37,2),(39,10),(40,2),(41,3),(43,12),(44,10),(46,6),(47,5)] [])) (C.fk 1000 [(1,571),(3,1000),(5,286),(7,200),(11,1000),(15,400),(17,143),(18,800),(22,400),(23,200),(26,286),(30,286),(31,200),(32,143),(34,1000),(36,714),(37,200),(38,1000),(39,800),(40,200),(41,571),(43,1000),(44,800),(46,714),(47,400)] [(20,21,286)]))) (C.br 7 (C.fc 13 43 (C.fc 42 19 (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(15,12),(17,2),(26,5),(28,12),(30,5),(31,12),(32,2),(34,12),(36,7),(38,7),(41,5),(46,7),(48,12)] []))) (C.fc 6 31 (C.fc 44 44 (C.br 25 (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(14,12),(17,2),(19,12),(22,12),(26,5),(30,5),(32,2),(34,12),(36,7),(38,7),(39,12),(41,5),(46,7)] []) (C.fk 12 [(1,5),(3,12),(5,5),(11,12),(17,2),(19,12),(26,5),(30,5),(32,2),(34,12),(36,7),(38,7),(39,12),(40,12),(41,5),(43,12),(46,7),(48,12)] [])))))))))))

private theorem ok_14 : checkC 0 9261024256 0 sub_14 = true := rfl

private def rootCert : C := C.br 29 (C.br 12 (C.br 5 (C.br 14 (sub_0) (sub_1)) (C.br 21 (sub_2) (sub_3))) (C.br 6 (sub_4) (C.br 2 (sub_5) (sub_6)))) (C.br 27 (C.br 2 (C.br 39 (sub_7) (sub_8)) (C.br 4 (sub_9) (sub_10))) (C.br 33 (C.br 2 (sub_11) (sub_12)) (C.br 10 (sub_13) (sub_14))))

private theorem rootCert_ok : checkC 0 0 0 rootCert = true :=
  (checkC_br_intro rfl (checkC_br_intro rfl (checkC_br_intro rfl (checkC_br_intro rfl ok_0 ok_1) (checkC_br_intro rfl ok_2 ok_3)) (checkC_br_intro rfl ok_4 (checkC_br_intro rfl ok_5 ok_6))) (checkC_br_intro rfl (checkC_br_intro rfl (checkC_br_intro rfl ok_7 ok_8) (checkC_br_intro rfl ok_9 ok_10)) (checkC_br_intro rfl (checkC_br_intro rfl ok_11 ok_12) (checkC_br_intro rfl ok_13 ok_14))))

private theorem no_ids_le_15 (D : Finset (Fin 50))
    (hIndep : G.IsIndepSet (D : Set (Fin 50)))
    (hDom : IsDominating G (D : Set (Fin 50))) :
    16 ≤ D.card := by
  by_contra hlt
  have hle : D.card ≤ 15 := by omega
  have hin0 : inSet 0 = ∅ := by
    ext x
    simp [inSet, hasBit]
  have hcard0 : (inSet 0).card = 0 := by rw [hin0]; rfl
  have hsub0 : inSet 0 ⊆ D := by rw [hin0]; exact Finset.empty_subset D
  have hout0 : ∀ x : Fin 50, hasBit 0 x.val = true → x ∉ D := by
    intro x hx
    simp [hasBit] at hx
  exact checkC_sound D hIndep hDom hle rootCert 0 0 0 hcard0 hsub0 hout0 rootCert_ok

private theorem indepDom_ge_16 : 16 ≤ indepDominationNumber G := by
  apply le_csInf
  · exact ⟨16, exists_ids_16⟩
  · rintro n ⟨D, hD⟩
    rw [← hD.card_eq]
    exact no_ids_le_15 D hD.isIndep hD.isDominating

end TxGraffiti3Disproof

theorem BR.solution : ¬ Boundless.Problems.FC.TxGraffiti3.Goal := by
  intro hGoal
  have h := hGoal (Fin 50) TxGraffiti3Disproof.G 3 TxGraffiti3Disproof.G_deg (by omega)
  have h1 := TxGraffiti3Disproof.indepDom_ge_16
  have h2 := TxGraffiti3Disproof.sat_le_15
  omega
