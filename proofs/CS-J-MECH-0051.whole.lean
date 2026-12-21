import Boundless.Problems.ReserveLean.W7Tournament
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Reserve.W7.Tournament Finset
namespace LossRule
set_option maxHeartbeats 4000000

/- The two score components are the value at size three and the slope.
   Counts h,t refer to one-loss and two-loss teams. A player has d losses
   and beats p and q members of those respective sets. -/
def val (k h t d p q : ℕ) : ℕ :=
  let x := if d = 1 then 1 else 0
  let y := if d = 2 then 1 else 0
  if h = 0 then
    if k = 0 then (7332 - 1040*t) + 2418*y + 351*q else 520*q
  else if h = 1 then
    if k = 0 then (3146 - 624*t) + 8346*x + 4212*p + 936*y + 468*q
    else 1040*x + 3146*p + 312*q
  else if h = 2 then
    if k = 0 then (1040 - 520*t) + 4002*x + 5334*p + 204*(x*p) + 1104*y + 228*q
    else 624*x + 2314*p + 416*(x*p) + 260*q
  else if k = 0 then 7332*x else 2444*x

def cap (k : ℕ) := if k = 0 then 21996 else 7332
def win (k h t p q e f : ℕ) :=
  if e = 0 then cap k else
  val k (h + (if e = 1 then 1 else 0) + (if f = 0 then 1 else 0))
    (t + (if e = 2 then 1 else 0) + (if f = 1 then 1 else 0)) e
    (p + (if f = 0 then 1 else 0)) (q + (if f = 1 then 1 else 0))
def lose (k h t r s e f : ℕ) :=
  if e = 0 then 0 else
  val k (h + (if e = 1 then 1 else 0) + (if f = 0 then 1 else 0))
    (t + (if e = 2 then 1 else 0) + (if f = 1 then 1 else 0)) (f+1) r s

def ok (k h t p r q s e f : ℕ) : Bool :=
  let a := win k h t p q e f
  let b := lose k h t r s e f
  let c := lose k h t p q f e
  let d := win k h t r s f e
  decide (c ≤ a ∧ d + 2*c ≤ b + 2*a)

/- Exhaustive local inequalities. Outside the flipped pair, internal edges
   and losses against the pair must fit in the available loss counts. -/
def test (h t : ℕ) : Bool :=
  (List.range (h+1)).all fun p =>
  (List.range (h+1)).all fun r =>
  if h*h + 2*(p+r) ≤ 3*h then
  (List.range (t+1)).all fun q =>
  (List.range (t+1)).all fun s =>
  if (h+t)*(h+t) + 2*(p+r+q+s) ≤ 3*h+5*t then
  (List.range 4).all fun e =>
  if e = 3 ∨ h+t ≤ p+q+e then
  (List.range 4).all fun f =>
  if f = 3 ∨ h+t ≤ r+s+f then
    ok 0 h t p r q s e f && ok 1 h t p r q s e f
  else true else true else true else true

theorem tested : ((List.range 4).all fun h => (List.range 6).all (test h)) = true := by
  decide +kernel

theorem smallCheck {h t p r q s e f : ℕ}
    (bh : h < 4) (bt : t < 6) (bp : p ≤ h) (br : r ≤ h) (bq : q ≤ t) (bs : s ≤ t)
    (u : h*h + 2*(p+r) ≤ 3*h) (v : (h+t)*(h+t) + 2*(p+r+q+s) ≤ 3*h+5*t)
    (be : e ≤ 3) (bf : f ≤ 3) (we : e = 3 ∨ h+t ≤ p+q+e) (wf : f = 3 ∨ h+t ≤ r+s+f) :
    ok 0 h t p r q s e f && ok 1 h t p r q s e f := by
  have z := List.all_eq_true.mp (List.all_eq_true.mp tested h (List.mem_range.mpr bh)) t
    (List.mem_range.mpr bt)
  unfold test at z
  have z₁ := List.all_eq_true.mp (List.all_eq_true.mp z p (List.mem_range.mpr (by omega))) r
    (List.mem_range.mpr (by omega))
  rw [ite_eq_left u] at z₁
  have z₂ := List.all_eq_true.mp (List.all_eq_true.mp z₁ q (List.mem_range.mpr (by omega))) s
    (List.mem_range.mpr (by omega))
  rw [ite_eq_left v] at z₂
  have z₃ := List.all_eq_true.mp z₂ e (List.mem_range.mpr (by omega))
  rw [ite_eq_left we] at z₃
  have z₄ := List.all_eq_true.mp z₃ f (List.mem_range.mpr (by omega))
  rwa [ite_eq_left wf] at z₄

theorem clip (k h t p r q s e f : ℕ) :
    ok k h t p r q s (min e 3) (min f 3) = ok k h t p r q s e f := by
  have w (a b : ℕ) (x y : ℕ) : win k h t x y (min a 3) (min b 3) = win k h t x y a b ∧
      lose k h t x y (min b 3) (min a 3) = lose k h t x y b a := by
    have da (i : ℕ) (hi : i ≤ 2) : min a 3 = i ↔ a = i := by omega
    have db (i : ℕ) (hi : i ≤ 2) : min b 3 = i ↔ b = i := by omega
    have dc (i : ℕ) (hi : i ≤ 2) : min a 3 + 1 = i ↔ a + 1 = i := by omega
    simp only [win, lose, val, da 0 (by decide), da 1 (by decide), da 2 (by decide),
      db 0 (by decide), db 1 (by decide), db 2 (by decide), dc 1 (by decide), dc 2 (by decide),
      and_self]
  simp only [ok, (w e f p q).1, (w e f p q).2, (w f e r s).1, (w f e r s).2]

variable {n : ℕ} (G : Tournament n) (S : Finset (Fin n))
def edge (i j : Fin n) : ℕ := if G.beats i j then 1 else 0
def degree (j : Fin n) := ∑ i, edge G i j
def out (i : Fin n) := ∑ j ∈ S, edge G i j
def layer (k : ℕ) := S.filter fun i => degree G i = k
def countL (k : ℕ) := (layer G S k).card
def points (k : ℕ) (i : Fin n) := out G (layer G S k) i

theorem loop (i : Fin n) : edge G i i = 0 := by simp [edge,G.irrefl]

theorem pairEdge {i j : Fin n} (d : i ≠ j) : edge G i j + edge G j i = 1 := by
  unfold edge
  rw [G.complete i j d]
  cases G.beats j i <;> decide

theorem totalEdges :
    2 * (∑ i ∈ S, out G S i) + S.card = S.card*S.card := by
  have h : (∑ i ∈ S, ∑ j ∈ S, (edge G i j + edge G j i + if i = j then 1 else 0)) =
      ∑ _i ∈ S, ∑ _j ∈ S, (1 : ℕ) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases d : i = j
    · subst j; simp [loop]
    · simp [d, pairEdge G d]
  simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  rw [show (∑ i ∈ S, if i ∈ S then 1 else 0) = S.card by
    calc
      _ = ∑ _i ∈ S, (1 : ℕ) := sum_congr rfl fun _ hi => ite_eq_left hi
      _ = _ := by simp] at h
  rw [sum_comm (f := fun i j => edge G j i)] at h
  unfold out
  omega

theorem totalPoints (k : ℕ) : ∑ i, points G S k i = countL G S k * k := by
  unfold points out
  rw [sum_comm]
  have h : (∑ j ∈ layer G S k, degree G j) = ∑ _j ∈ layer G S k, k :=
    sum_congr rfl fun _ hj => (mem_filter.mp hj).2
  simpa [degree, countL] using h

theorem outBound (i : Fin n) : out G S i ≤ S.card := by
  calc
    _ ≤ ∑ _j ∈ S, (1 : ℕ) := by
      apply sum_le_sum
      intro j _
      unfold edge
      split <;> decide
    _ = _ := by simp

def low := layer G S 1 ∪ layer G S 2

theorem separate : Disjoint (layer G S 1) (layer G S 2) := by
  apply disjoint_left.mpr
  intro i hi hj
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  omega

theorem lowCard : (low G S).card = countL G S 1 + countL G S 2 :=
  card_union_of_disjoint (separate G S)

theorem lowOut (i : Fin n) : out G (low G S) i = points G S 1 i + points G S 2 i :=
  sum_union (separate G S)

theorem subTotal (U : Finset (Fin n)) :
    U.card*U.card ≤ U.card + 2*(∑ i, out G U i) := by
  have e := totalEdges G U
  have a : ∑ i ∈ U, out G U i ≤ ∑ i, out G U i :=
    sum_le_sum_of_subset (subset_univ _)
  omega

theorem bounds :
    let h := countL G S 1
    let t := countL G S 2
    h*h ≤ 3*h ∧ (h+t)*(h+t) ≤ 3*h + 5*t := by
  have x := subTotal G (layer G S 1)
  have y := subTotal G (low G S)
  simp only [← show countL G S 1 = (layer G S 1).card from rfl,
    ← show points G S 1 = out G (layer G S 1) from rfl, totalPoints] at x
  simp only [lowCard, lowOut, sum_add_distrib, totalPoints] at y
  dsimp only
  omega

theorem limits {h t : ℕ} (x : h*h ≤ 3*h) (y : (h+t)*(h+t) ≤ 3*h+5*t) :
    h < 4 ∧ t < 6 ∧ (h = 2 → t ≤ 2) := by
  constructor
  · by_contra! z
    nlinarith
  constructor
  · by_contra! z
    nlinarith
  · intro d
    subst h
    by_contra! z
    nlinarith

def part (k : ℕ) (i : Fin n) : ℕ :=
  if countL G univ 0 = 0 then
    val k (countL G univ 1) (countL G univ 2) (degree G i)
      (points G univ 1 i) (points G univ 2 i)
  else if degree G i = 0 then cap k else 0

def mass (i : Fin n) := part G 0 i + (n-3) * part G 1 i
def denom (m : ℕ) := 21996 + (m-3) * 7332
def rule (m : ℕ) : Rule m := fun T i => (mass T i : ℚ) / denom m

theorem noWinnerSize (hn : 0 < n) (z : countL G univ 0 = 0) : 3 ≤ n := by
  have a : ∀ j, 1 ≤ degree G j := by
    intro j
    by_contra! hj
    have e : j ∈ layer G univ 0 := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have : (layer G univ 0).card = 0 := z
    rw [card_eq_zero.mp this] at e
    exact notMem_empty _ e
  have b := sum_le_sum (s := univ) (fun j _ => a j)
  simp only [degree,sum_const,card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at b
  rw [sum_comm] at b
  have e := totalEdges G univ
  rw [card_fin] at e
  unfold out at e
  by_contra! c
  have hp : 0 < n := by omega
  nlinarith

theorem totalNoWinner (hn : 0 < n) (z : countL G univ 0 = 0) :
    ∑ i, mass G i = denom n := by
  have hn3 := noWinnerSize G hn z
  have hb := bounds G univ
  have hl := limits hb.1 hb.2
  have xs (k : ℕ) : (∑ i, if degree G i = k then 1 else 0) = countL G univ k := by
    simp [countL, layer]
  have xp : 2 * (∑ i, (if degree G i = 1 then 1 else 0) * points G univ 1 i) +
      countL G univ 1 = countL G univ 1 * countL G univ 1 := by
    simpa only [countL, points, layer, sum_filter, ite_mul, one_mul, zero_mul] using
      totalEdges G (layer G univ 1)
  have a := totalPoints G univ 1
  have b := totalPoints G univ 2
  have m : countL G univ 1 = 0 ∨ countL G univ 1 = 1 ∨
      countL G univ 1 = 2 ∨ countL G univ 1 = 3 := by omega
  rcases m with h|h|h|h <;>
    simp only [mass,part,z,ite_true,val,h,show (0:ℕ) ≠ 1 by decide,
      show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
      show (2:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,
      show (3:ℕ) ≠ 2 by decide,ite_false, sum_add_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, Nat.cast_id, card_fin, xs, denom] <;>
    rw [h] at xp a <;>
    try omega
  · rw [b]
    have u : 7332 - 1040*countL G univ 2 + 1040*countL G univ 2 = 7332 := by omega
    have w : n-3+3=n := by omega
    nlinarith only [congrArg (fun x => n*x) u, w, congrArg (fun x => x*countL G univ 2) w]
  · rw [a,b]
    have u : 3146 - 624*countL G univ 2 + 624*countL G univ 2 = 3146 := by omega
    have w : n-3+3=n := by omega
    nlinarith only [congrArg (fun x => n*x) u, w, congrArg (fun x => x*countL G univ 2) w]
  · have e : (∑ i, (if degree G i = 1 then 1 else 0) * points G univ 1 i) = 1 := by omega
    rw [a,b,e]
    have u : 1040 - 520*countL G univ 2 + 520*countL G univ 2 = 1040 := by omega
    have w : n-3+3=n := by omega
    nlinarith only [congrArg (fun x => n*x) u, w, congrArg (fun x => x*countL G univ 2) w]

theorem winnerCount : countL G univ 0 ≤ 1 := by
  have h := subTotal G (layer G univ 0)
  change countL G univ 0 * countL G univ 0 ≤ countL G univ 0 + 2*(∑ i, points G univ 0 i) at h
  rw [totalPoints] at h
  by_contra! c
  nlinarith

theorem normal (hn : 0 < n) : ∑ i, mass G i = denom n := by
  by_cases z : countL G univ 0 = 0
  · exact totalNoWinner G hn z
  have e : countL G univ 0 = 1 := by have := winnerCount G; omega
  have s (k : ℕ) : ∑ i, part G k i = cap k := by
    simp only [part, z, ite_false, ← sum_filter]
    change ∑ _i ∈ layer G univ 0, cap k = _
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ← show countL G univ 0 =
      (layer G univ 0).card from rfl, e, one_mul]
  simp only [mass, sum_add_distrib, ← mul_sum, s]
  rfl

theorem positiveD (m : ℕ) : 0 < (denom m : ℚ) := by
  unfold denom
  positivity

theorem distRule (hn : 0 < n) : distribution (rule n) := by
  intro T
  constructor
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) (positiveD n).le
  · rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    change ∑ i, (mass T i : ℚ) / denom n = 1
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, normal T hn]
    exact mul_inv_cancel₀ (positiveD n).ne'

theorem winner : condorcet (rule n) := by
  intro T i hi
  have e : degree T i = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases d : j = i
    · subst j; exact loop T _
    · simp [edge,T.complete j i d,hi j d]
  have z : countL T univ 0 ≠ 0 :=
    (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, e⟩⟩ : 0 < (layer T univ 0).card).ne'
  have u : mass T i = denom n := by simp [mass,part,z,e,denom,cap]
  change (mass T i : ℚ) / denom n = 1
  rw [u, div_self (positiveD n).ne']

def rest (a b : Fin n) := ((univ : Finset (Fin n)).erase b).erase a
def vs (i : Fin n) := ∑ j ∈ S, edge G j i

variable {a b : Fin n}
theorem splitSum (d : a ≠ b) (g : Fin n → ℕ) :
    ∑ i, g i = (∑ i ∈ rest a b, g i) + g a + g b := by
  unfold rest
  rw [sum_erase_add _ g (mem_erase.mpr ⟨d, mem_univ _⟩), sum_erase_add _ g (mem_univ _)]

theorem splitCount (d : a ≠ b) (k : ℕ) :
    countL G univ k = countL G (rest a b) k +
    (if degree G a = k then 1 else 0) + (if degree G b = k then 1 else 0) := by
  simp only [countL, layer, card_filter]
  exact splitSum d _

theorem splitPoints (d : a ≠ b) (k : ℕ) (i : Fin n) :
    points G univ k i = points G (rest a b) k i +
    (if degree G a = k then edge G i a else 0) + (if degree G b = k then edge G i b else 0) := by
  simp only [points, layer, out, sum_filter]
  exact splitSum d _

theorem apart {i : Fin n} (hi : i ∈ rest a b) : i ≠ a ∧ i ≠ b := by
  simp [rest] at hi
  exact hi

theorem outside (i : Fin n) (hi : i ∉ S) :
    countL G S 1 + countL G S 2 ≤ points G S 1 i + points G S 2 i + vs G S i := by
  have sub : low G S ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have e : ∑ j ∈ low G S, (edge G i j + edge G j i) = ∑ _j ∈ low G S, (1:ℕ) := by
    apply sum_congr rfl
    intro j hj
    exact pairEdge G (fun he => hi (he.symm ▸ sub hj))
  rw [sum_add_distrib] at e
  have v : vs G (low G S) i ≤ vs G S i := sum_le_sum_of_subset sub
  change out G (low G S) i + vs G (low G S) i = _ at e
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, lowCard, lowOut] at e
  omega

theorem twoMore (d : a ≠ b) (U : Finset (Fin n)) (sub : U ⊆ rest a b) :
    U.card * U.card + 2*(out G U a + out G U b) ≤ U.card + 2*(∑ i, out G U i) := by
  have l : ∑ i ∈ U, out G U i ≤ ∑ i ∈ rest a b, out G U i := sum_le_sum_of_subset sub
  rw [splitSum d (out G U)]
  have := totalEdges G U
  omega

theorem localCheck (d : a ≠ b) :
    let R := rest a b
    let h := countL G R 1
    let t := countL G R 2
    let p := points G R 1 a
    let r := points G R 1 b
    let q := points G R 2 a
    let s := points G R 2 b
    let e := vs G R a
    let f := vs G R b
    ok 0 h t p r q s e f && ok 1 h t p r q s e f := by
  let R := rest a b
  have x := twoMore G d (layer G R 1) (filter_subset _ _)
  have y := twoMore G d (low G R) (union_subset (filter_subset _ _) (filter_subset _ _))
  simp only [← show countL G R 1 = (layer G R 1).card from rfl,
    ← show points G R 1 = out G (layer G R 1) from rfl, totalPoints] at x
  simp only [lowCard, lowOut, sum_add_distrib, totalPoints] at y
  have hb := bounds G R
  have hl := limits hb.1 hb.2
  have xe := outside G R a (by simp [R, rest])
  have xf := outside G R b (by simp [R, rest])
  have v := smallCheck hl.1 hl.2.1 (outBound G (layer G R 1) a) (outBound G (layer G R 1) b)
    (outBound G (layer G R 2) a) (outBound G (layer G R 2) b)
    (by change countL G R 1 * countL G R 1 + 2*(points G R 1 a + points G R 1 b) ≤ _; omega)
    (by change _ + 2*(points G R 1 a + points G R 1 b + points G R 2 a + points G R 2 b) ≤ _; omega)
    (min_le_right (vs G R a) 3) (min_le_right (vs G R b) 3)
    (by change _ ∨ _ ≤ points G R 1 a + points G R 2 a + _; omega)
    (by change _ ∨ _ ≤ points G R 1 b + points G R 2 b + _; omega)
  rw [clip, clip] at v
  exact v

theorem view (d : a ≠ b) (ab : G.beats a b = true) (k : ℕ) :
    let R := rest a b
    let h := countL G R 1
    let t := countL G R 2
    let e := vs G R a
    let f := vs G R b
    if countL G R 0 = 0 then
      part G k a = win k h t (points G R 1 a) (points G R 2 a) e f ∧
      part G k b = lose k h t (points G R 1 b) (points G R 2 b) e f
    else part G k a = 0 ∧ part G k b = 0 := by
  have w : edge G a b = 1 := by simp [edge,ab]
  have l : edge G b a = 0 := by have := pairEdge G d; omega
  have da : degree G a = vs G (rest a b) a := by
    unfold degree vs
    rw [splitSum d, loop, l, add_zero, add_zero]
  have db : degree G b = vs G (rest a b) b + 1 := by
    unfold degree vs
    rw [splitSum d, w, loop, add_zero]
  have z := splitCount G d 0
  rw [da,db] at z
  have wz := winnerCount G
  dsimp only
  by_cases c : countL G (rest a b) 0 = 0
  · rw [ite_eq_left c]
    by_cases e : vs G (rest a b) a = 0
    · have g : countL G univ 0 ≠ 0 := by simp [c, e] at z; omega
      simp [win,lose,part,g,da,db,e]
    · have g : countL G univ 0 = 0 := by simpa [c,e] using z
      have m : vs G (rest a b) b + 1 = 2 ↔ vs G (rest a b) b = 1 := by omega
      simp only [part,g,ite_true,win,lose,e,ite_false,splitCount G d,splitPoints G d,
        da, db, loop, w, l, ite_self, add_zero,m, show vs G (rest a b) b + 1 = 1 ↔ vs G (rest a b) b = 0 by omega, and_self]
  · have g : countL G univ 0 ≠ 0 := by omega
    have e : vs G (rest a b) a ≠ 0 := by
      intro v
      simp [v] at z
      omega
    simp [part,c,g,e,da,db]

variable {U : Tournament n}
theorem pairPart (d : a ≠ b) (adj : adjacent a b G U)
    (ab : G.beats a b = true) (ba : U.beats a b = false)
    {k : ℕ} (hk : k = 0 ∨ k = 1) :
    part U k a ≤ part G k a ∧ part U k b + 2*part U k a ≤ part G k b + 2*part G k a := by
  have same (i : Fin n) (hi : i ∈ rest a b) (j : Fin n) : edge U j i = edge G j i := by
    obtain ⟨xa,xb⟩ := apart hi
    unfold edge
    rw [adj j i (by simp [xa,xb])]
  have dg (i : Fin n) (hi : i ∈ rest a b) : degree U i = degree G i :=
    sum_congr rfl (fun j _ => same i hi j)
  have lay (m : ℕ) : layer U (rest a b) m = layer G (rest a b) m := by
    apply filter_congr
    intro i hi
    rw [dg i hi]
  have pt (m : ℕ) (i : Fin n) : points U (rest a b) m i = points G (rest a b) m i := by
    unfold points
    rw [lay]
    exact sum_congr rfl fun j hj => same j (mem_filter.mp hj).1 i
  have ct (m : ℕ) : countL U (rest a b) m = countL G (rest a b) m := by
    unfold countL
    rw [lay]
  have v (i : Fin n) : vs U (rest a b) i = vs G (rest a b) i := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨xa,xb⟩ := apart hj
    unfold edge
    rw [adj j i (by simp [xa,xb])]
  have rev : rest b a = rest a b := by unfold rest; rw [erase_right_comm]
  have x := view G d ab k
  have y := view U d.symm (by rw [U.complete b a d.symm, ba]; rfl) k
  simp only [rev,pt,ct,v] at y
  dsimp only at x
  by_cases z : countL G (rest a b) 0 = 0
  · rw [ite_eq_left z] at x y
    rw [x.1,x.2,y.1,y.2]
    have ck := Bool.and_eq_true_iff.mp (localCheck G d)
    rcases hk with h|h <;> subst k
    · exact of_decide_eq_true ck.1
    · exact of_decide_eq_true ck.2
  · simp only [z,ite_false] at x y
    simp [x,y]

theorem pairRule (d : a ≠ b) (adj : adjacent a b G U)
    (ab : G.beats a b = true) (ba : U.beats a b = false) :
    rule n U a ≤ rule n G a ∧
      rule n U b - rule n G b ≤ 2 * (rule n G a - rule n U a) := by
  obtain ⟨x,y⟩ := pairPart G d adj ab ba (Or.inl rfl)
  obtain ⟨u,v⟩ := pairPart G d adj ab ba (Or.inr rfl)
  have m : mass U a ≤ mass G a := Nat.add_le_add x (Nat.mul_le_mul_left (n-3) u)
  have w : mass U b + 2*mass U a ≤ mass G b + 2*mass G a := by
    unfold mass
    linarith only [y, Nat.mul_le_mul_left (n-3) v]
  have w' : (mass U b : ℚ) + 2*mass U a ≤ (mass G b : ℚ) + 2*mass G a := by
    exact_mod_cast w
  constructor
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr m) (positiveD n).le
  · unfold rule
    rw [← sub_div, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (positiveD n).le
    linarith only [w']

end LossRule

theorem BR.solution : Reserve.W7.Tournament.UniversalNMOne := by
  intro n hn
  refine ⟨LossRule.rule n, LossRule.distRule hn, LossRule.winner, ?_, ?_⟩
  · intro G U a b d adj ab ba
    exact (LossRule.pairRule G d adj ab ba).1
  · intro G U a b d adj ab ba
    exact (LossRule.pairRule G d adj ab ba).2
