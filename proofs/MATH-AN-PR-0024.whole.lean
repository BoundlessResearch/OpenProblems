/-
Odd random roommates | Boundless Research MATH-AN-PR-0024 (whole)
Human contributor and operator: Han Wu (@mimaowang).
OpenAI Codex assisted with the mathematics, Lean proof and checks.
Statement: Boundless Research (contact email: boundlessresearchteam@gmail.com).
The fixed-point estimate in B. Pittel, On random stable partitions,
Lemmas 2.1 and 4.2, motivates the argument below.
-/
import Boundless.Problems.ReserveLean.W9OddRoommates
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Sort

/-!
We count preference profiles by lifting them to an equally weighted space of
finite score matrices. We keep the unmatched person in the blocking test.
Theorem `OddRoom.exponential` gives a finite bound. Theorem `OddRoom.all_powers`
gives decay faster than every inverse power. The last declaration specializes
this result to the exact Boundless proposition.
-/

noncomputable section
open Finset Filter
open scoped Classical
open Reserve.W9.Roommates
namespace OddRoom

variable {n b : ℕ}

/-! ### Uniform rankings from finite scores

Each row has distinct scores. Ignore the self score and put self last.
Permuting the names in each row while fixing its owner acts transitively
on valid rankings. Thus every profile has the same number of lifts.
-/

abbrev Draw (n b : ℕ) := Fin n → (Fin n ↪ Fin b)
abbrev Vec (n b : ℕ) := Fin n → Fin b
abbrev Mate (n : ℕ) := Fin n → Fin n

def key (d : Draw n b) (i j : Fin n) : ℕ := if i = j then b else (d i j).val

theorem key_inj (d : Draw n b) (i : Fin n) : Function.Injective (key d i) := by
  intro j k he
  unfold key at he
  split at he <;> split at he
  · grind
  · exact ((d i k).isLt.ne he.symm).elim
  · exact ((d i j).isLt.ne he).elim
  · exact (d i).injective (Fin.ext he)

def below (d : Draw n b) (i j : Fin n) : Finset (Fin n) :=
  univ.filter fun k => key d i k < key d i j

def pos (d : Draw n b) (i j : Fin n) : Fin n :=
  ⟨(below d i j).card, by
    have h : below d i j ⊂ univ := by
      refine ⟨subset_univ _, fun h => ?_⟩
      have := h (mem_univ j)
      simp [below] at this
    simpa using card_lt_card h⟩

theorem pos_lt (d : Draw n b) (i j k : Fin n) :
    pos d i j < pos d i k ↔ key d i j < key d i k := by
  change (below d i j).card < (below d i k).card ↔ _
  constructor
  · intro h
    by_contra! h'
    exact h.not_ge (card_le_card (monotone_filter_right _ fun _ _ ha => lt_of_lt_of_le ha h'))
  · intro h
    apply card_lt_card
    refine ⟨monotone_filter_right _ (fun _ _ ha => lt_trans ha h), fun H => ?_⟩
    have := H (show j ∈ below d i k by simp [below, h])
    simp [below] at this

theorem pos_inj (d : Draw n b) (i : Fin n) : Function.Injective (pos d i) := by
  intro j k he
  apply key_inj d i
  exact le_antisymm (not_lt.mp fun h => (ne_of_lt ((pos_lt ..).mpr h)) he.symm)
    (not_lt.mp fun h => (ne_of_lt ((pos_lt ..).mpr h)) he)

theorem self_pos (d : Draw n b) (i : Fin n) : (pos d i i).val = n - 1 := by
  have hh : below d i i = univ.erase i := by
    ext j
    by_cases e : i = j
    · simp [e, below]
    · simp [below, key, e, Ne.symm e]
  simp [pos, hh]

def encode (r : Fin n → Fin n → Fin n) : Fin (n ^ (n*n)) :=
  finFunctionFinEquiv (fun z : Fin (n*n) => r (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2)

theorem rank_at (p : Fin (n ^ (n*n))) (i j : Fin n) :
    rank n p i j = (finFunctionFinEquiv.symm p (finProdFinEquiv (i, j))).val := by
  unfold rank digit
  change p.val / n ^ (i.val * n + j.val) % n = p.val / n ^ (j.val + n * i.val) % n
  rw [Nat.mul_comm i.val n, Nat.add_comm (n * i.val)]

theorem rank_encode (r : Fin n → Fin n → Fin n) (i j : Fin n) :
    rank n (encode r) i j = (r i j).val := by
  rw [rank_at]
  simp only [encode, Equiv.symm_apply_apply]

theorem code_eq {p q : ℕ} (hp : p < n ^ (n*n)) (hq : q < n ^ (n*n))
    (h : ∀ i j : Fin n, rank n p i j = rank n q i j) : p = q := by
  let a : Fin (n ^ (n*n)) := ⟨p, hp⟩
  let d : Fin (n ^ (n*n)) := ⟨q, hq⟩
  suffices a = d by exact congrArg Fin.val this
  apply finFunctionFinEquiv.symm.injective
  funext z
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective z
  exact Fin.ext ((rank_at a i j).symm.trans ((h i j).trans (rank_at d i j)))

def profiles (n : ℕ) (C : ℕ → Prop) :=
  (range (n ^ (n*n))).filter fun p => ValidProfile n p ∧ C p

theorem count_eq (n : ℕ) (C : ℕ → Prop) :
    countProfiles n C = (profiles n C).card := by
  classical
  unfold countProfiles profiles
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  simp [List.toFinset_filter]
  congr 2
  ext x
  simp

def code (d : Draw n b) : ℕ := (encode (pos d)).val

theorem code_rank (d : Draw n b) (i j : Fin n) :
    rank n (code d) i j = (pos d i j).val := rank_encode ..

theorem code_valid (d : Draw n b) : ValidProfile n (code d) := by
  intro i hi
  constructor
  · exact (code_rank d ⟨i, hi⟩ ⟨i, hi⟩).trans (self_pos ..)
  intro j hj k hk he
  let a : Fin n := ⟨i, hi⟩
  let u : Fin n := ⟨j, hj⟩
  let v : Fin n := ⟨k, hk⟩
  exact congrArg Fin.val (pos_inj d a (show pos d a u = pos d a v from
    Fin.ext ((code_rank d a u).symm.trans (he.trans (code_rank d a v)))))

def perm (p : ℕ) (hp : ValidProfile n p) (i : Fin n) : Equiv.Perm (Fin n) :=
  let r := fun j : Fin n => (⟨rank n p i j, Nat.mod_lt _ (Nat.zero_le i.val |>.trans_lt i.isLt)⟩ : Fin n)
  Equiv.ofBijective r (Finite.injective_iff_bijective.mp
    (fun j k h => Fin.ext ((hp i i.isLt).2 j j.isLt k k.isLt (congrArg Fin.val h))))

def act (s : Fin n → Equiv.Perm (Fin n)) (d : Draw n b) : Draw n b :=
  fun i => (s i).toEmbedding.trans (d i)

theorem act_pos (s : Fin n → Equiv.Perm (Fin n)) (hs : ∀ i, s i i = i)
    (d : Draw n b) (i j : Fin n) : pos (act s d) i j = pos d i (s i j) := by
  have h (a : Fin n) : key (act s d) i a = key d i (s i a) := by
    have e : i = s i a ↔ i = a := by
      rw [← (s i).injective.eq_iff (a := i) (b := a), hs]
    simp only [key, e]
    rfl
  apply Fin.ext
  change (below (act s d) i j).card = (below d i (s i j)).card
  have he : (below (act s d) i j).image (s i) = below d i (s i j) := by
    ext a
    obtain ⟨r, rfl⟩ := (s i).surjective a
    simp [mem_image, (s i).injective.eq_iff, below, h]
  rw [← he, card_image_of_injective _ (s i).injective]

def fiber (n b p : ℕ) : Finset (Draw n b) := univ.filter fun d => code d = p

theorem fiber_le {p q : ℕ} (hp : ValidProfile n p) (hq : ValidProfile n q)
    (hq' : q < n ^ (n*n)) : (fiber n b p).card ≤ (fiber n b q).card := by
  let s := fun i => (perm q hq i).trans (perm p hp i).symm
  have perm_val (r : ℕ) (hr : ValidProfile n r) (i j : Fin n) :
      (perm r hr i j).val = rank n r i j := rfl
  have sq (i j) : perm p hp i (s i j) = perm q hq i j := Equiv.apply_symm_apply ..
  have fixs (i) : s i i = i := by
    apply (perm p hp i).injective
    rw [sq]
    apply Fin.ext
    rw [perm_val, perm_val, (hp i i.isLt).1, (hq i i.isLt).1]
  apply card_le_card_of_injOn (act s)
  · intro d hd
    have he := (mem_filter.mp hd).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, code_eq (encode (pos (act s d))).isLt hq' ?_⟩
    intro i j
    rw [code_rank,
      act_pos s fixs, ← code_rank, he, ← perm_val p hp, sq, perm_val]
  · intro d _ e _ he
    funext i
    apply Function.Embedding.ext
    intro j
    obtain ⟨k, rfl⟩ := (s i).surjective j
    exact congrArg (fun r : Draw n b => r i k) he

def wins (n p : ℕ) : Prop := ∃ a < n ^ n, Stable n p a
def successful (n b : ℕ) : Finset (Draw n b) := univ.filter fun d => wins n (code d)

theorem scale_count (n b : ℕ) (hb : n ≤ b) :
    ∃ w : ℕ, countProfiles n (fun _ => True) * w = (b.descFactorial n)^n ∧
      countProfiles n (wins n) * w = (successful n b).card := by
  let d : Draw n b := fun _ => Fin.castLEEmb hb
  have hf (p : ℕ) (hp : p < n ^ (n*n)) (hv : ValidProfile n p) :
      (fiber n b p).card = (fiber n b (code d)).card :=
    le_antisymm (fiber_le hv (code_valid d) (encode (pos d)).isLt)
      (fiber_le (code_valid d) hv hp)
  have eqn (C : ℕ → Prop) : countProfiles n C * (fiber n b (code d)).card =
      (univ.filter (fun y : Draw n b => C (code y))).card := by
    have hmap : Set.MapsTo (@code n b) (↑(univ.filter (fun y : Draw n b => C (code y))))
        (↑(profiles n C)) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_range.mpr (encode (pos y)).isLt, code_valid y, (mem_filter.mp hy).2⟩
    rw [card_eq_sum_card_fiberwise hmap, count_eq, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp, hv, hc⟩ := mem_filter.mp hp
    rw [← hf p (mem_range.mp hp) hv]
    congr 1
    ext y
    by_cases e : code y = p <;> simp [fiber, e, hc]
  refine ⟨_, ?_, eqn (wins n)⟩
  rw [eqn (fun _ => True)]
  simp [Draw, Fintype.card_embedding_eq]

/-! ### Counting candidate involutions

A map in `pairs S` pairs the members of S and fixes everyone outside S.
Branch on the partner of one member and remove both from S.
-/

def pairs (S : Finset (Fin n)) : Finset (Fin n → Fin n) :=
  univ.filter fun f => Function.Involutive f ∧ ∀ i, f i ≠ i ↔ i ∈ S

theorem pmem {S : Finset (Fin n)} {f : Fin n → Fin n} :
    f ∈ pairs S ↔ Function.Involutive f ∧ ∀ i, f i ≠ i ↔ i ∈ S := by
  simp [pairs]

theorem branch {S : Finset (Fin n)} (i j : Fin n) :
    ((pairs S).filter (fun f => f i = j)).card ≤ (pairs ((S.erase i).erase j)).card := by
  let cut (f : Fin n → Fin n) (k : Fin n) := if k = i ∨ k = j then k else f k
  apply card_le_card_of_injOn cut
  · intro f hf
    obtain ⟨hf, e⟩ := mem_filter.mp hf
    obtain ⟨inv, hs⟩ := pmem.mp hf
    have rev : f j = i := e ▸ inv i
    apply pmem.mpr
    constructor
    · intro k
      by_cases hi : k = i ∨ k = j
      · simp [cut, hi]
      have h : ¬(f k = i ∨ f k = j) := by
        rintro (h|h)
        · exact hi (Or.inr (inv.injective (h.trans rev.symm)))
        · exact hi (Or.inl (inv.injective (h.trans e.symm)))
      simp [cut, hi, h, inv k]
    · intro k
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp [cut, hi, hj, hs]
  · intro f hf g hg he
    obtain ⟨af, ef⟩ := mem_filter.mp hf
    obtain ⟨ag, eg⟩ := mem_filter.mp hg
    funext k
    by_cases hi : k = i
    · rw [hi, ef, eg]
    by_cases hj : k = j
    · rw [hj]; exact (ef ▸ (pmem.mp af).1 i : f j = i).trans (eg ▸ (pmem.mp ag).1 i : g j = i).symm
    simpa [cut, hi, hj] using congrFun he k

theorem pair_bound (m : ℕ) (S : Finset (Fin n)) (hs : S.card = 2*m) :
    (pairs S).card ≤ 2^m * m.factorial := by
  induction m generalizing S with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (by simpa using hs)
    have sub : pairs S ⊆ {id} := by
      intro f hf
      apply mem_singleton.mpr
      funext i
      have := (pmem.mp hf).2 i
      simpa [h] using this
    simpa using card_le_card sub
  | succ m ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have hmap : Set.MapsTo (fun f : Fin n → Fin n => f i) ↑(pairs S) ↑(S.erase i) := by
      intro f hf
      obtain ⟨inv, h⟩ := pmem.mp hf
      have ne := (h i).mpr hi
      exact mem_erase.mpr ⟨ne, (h (f i)).mp (by rw [inv i]; exact Ne.symm ne)⟩
    rw [card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ _j ∈ S.erase i, 2^m * m.factorial := by
        refine sum_le_sum fun j hj => (branch i j).trans (ih _ ?_)
        rw [card_erase_of_mem hj, card_erase_of_mem hi]
        omega
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, card_erase_of_mem hi, pow_succ, Nat.factorial_succ]
        calc
          _ ≤ (2*(m+1))*(2^m*m.factorial) := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring

/-! ### Blocking pairs at fixed partner scores

Fix the unmatched person u and the involution f. Keep the dummy self score
of u in the vector x, but use b as u's comparison threshold. In particular
u always prefers a distinct person to remaining single.
-/

def good (b : ℕ) (f : Mate n) : Finset (Draw n b) :=
  univ.filter fun d => ∀ i j : Fin n, i ≠ j →
    ¬(key d i j < key d i (f i) ∧ key d j i < key d j (f j))

theorem cover (n b : ℕ) : (successful n b).card ≤
    ∑ u : Fin n, ∑ f ∈ pairs (univ.erase u), (good b f).card := by
  let T (u : Fin n) := (pairs (univ.erase u)).biUnion (good b)
  have sub : successful n b ⊆ univ.biUnion T := by
    intro d hd
    obtain ⟨a, _, ha⟩ := (mem_filter.mp hd).2
    obtain ⟨inv, ⟨v, hv, h⟩, hs⟩ := ha
    let u : Fin n := ⟨v, hv⟩
    let f : Mate n := fun i => ⟨digit n a i, Nat.mod_lt _ ((Nat.zero_le v).trans_lt hv)⟩
    refine mem_biUnion.mpr ⟨u, mem_univ _, mem_biUnion.mpr ⟨f, pmem.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact fun i => Fin.ext (inv i i.isLt)
    · intro i
      have eq : f i = i ↔ i = u := by rw [Fin.ext_iff, Fin.ext_iff (a := i)]; exact h i i.isLt
      simp [eq]
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      intro i j hij hbad
      have no := hs i i.isLt j j.isLt (fun he => hij (Fin.ext he))
      apply no
      change rank n (code d) i j < rank n (code d) i (f i) ∧
        rank n (code d) j i < rank n (code d) j (f j)
      rw [code_rank, code_rank, code_rank, code_rank]
      exact ⟨(pos_lt ..).mpr hbad.1, (pos_lt ..).mpr hbad.2⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))

theorem fix_one {u : Fin n} {f : Mate n} (hf : f ∈ pairs (univ.erase u)) (i : Fin n) :
    f i = i ↔ i = u := by
  simpa using not_congr ((pmem.mp hf).2 i)

def selected (f : Mate n) (d : Draw n b) : Vec n b := fun i => d i (f i)
def layer (f : Mate n) (x : Vec n b) := (good b f).filter fun d => selected f d = x
def level (u : Fin n) (x : Vec n b) (i : Fin n) : ℕ := if i = u then b else (x i).val
def low (b k : ℕ) := univ.filter fun j : Fin b => j.val < k

theorem card_low {k : ℕ} (hk : k ≤ b) : (low b k).card = k := by
  rw [← card_range k]
  apply card_bij (fun i _ => i.val)
  · simp [low]
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    exact ⟨⟨j, lt_of_lt_of_le (mem_range.mp hj) hk⟩, by simp [low, mem_range.mp hj], rfl⟩

def box (u : Fin n) (f : Mate n) (x : Vec n b) (i j : Fin n) : Finset (Fin b × Fin b) :=
  if f i = j then {(x i, x j)}
  else if i = j then univ
  else univ \ (low b (level u x i) ×ˢ low b (level u x j))

theorem in_box {u : Fin n} {f : Mate n} {x : Vec n b} {d : Draw n b}
    (hf : f ∈ pairs (univ.erase u)) (hd : d ∈ layer f x) (i j : Fin n) :
    (d i j, d j i) ∈ box u f x i j := by
  obtain ⟨hg, e⟩ := mem_filter.mp hd
  have score (k) : d k (f k) = x k := congrFun e k
  have eq (k) : key d k (f k) = level u x k := by
    simp only [key, level, score, eq_comm (a := k) (b := f k), fix_one hf]
  unfold box
  split
  · rename_i h
    subst j
    simp only [mem_singleton, Prod.mk.injEq]
    exact ⟨score i, by simpa [(pmem.mp hf).1 i] using score (f i)⟩
  split
  · exact mem_univ _
  · rename_i h
    have no := (mem_filter.mp hg).2 i j h
    rw [eq, eq] at no
    simpa [low, key, h, Ne.symm h] using no

/-- Pack two matrices into one array of score pairs. Use the upper triangle
for one matrix and the lower triangle for the other. This counts each
unordered pair twice when we square the layer size. -/
def pack (de : Draw n b × Draw n b) (p : Fin n × Fin n) : Fin b × Fin b :=
  if p.1 < p.2 then (de.1 p.1 p.2, de.1 p.2 p.1)
  else if p.2 < p.1 then (de.2 p.1 p.2, de.2 p.2 p.1)
  else (de.1 p.1 p.2, de.2 p.1 p.2)

theorem pack_inj : Function.Injective (@pack n b) := by
  intro d e h
  apply Prod.ext <;> funext i <;> apply Function.Embedding.ext <;> intro j
  · rcases lt_trichotomy i j with hl | he | hg
    · simpa [pack, hl] using congrArg Prod.fst (congrFun h (i, j))
    · subst j; simpa [pack] using congrArg Prod.fst (congrFun h (i, i))
    · simpa [pack, hg] using congrArg Prod.snd (congrFun h (j, i))
  · rcases lt_trichotomy i j with hl | he | hg
    · simpa [pack, hl, hl.not_gt] using congrArg Prod.snd (congrFun h (j, i))
    · subst j; simpa [pack] using congrArg Prod.snd (congrFun h (i, i))
    · simpa [pack, hg, hg.not_gt] using congrArg Prod.fst (congrFun h (i, j))

theorem layer_sq {u : Fin n} {f : Mate n} (hf : f ∈ pairs (univ.erase u)) (x : Vec n b) :
    (layer f x).card ^ 2 ≤ ∏ i, ∏ j, (box u f x i j).card := by
  let B := fun p : Fin n × Fin n => box u f x p.1 p.2
  have le : (layer f x ×ˢ layer f x).card ≤ (Fintype.piFinset B).card := by
    apply card_le_card_of_injOn pack _ pack_inj.injOn
    intro de hd
    obtain ⟨h, k⟩ := mem_product.mp hd
    apply Fintype.mem_piFinset.mpr
    rintro ⟨i, j⟩
    change pack de (i, j) ∈ box u f x i j
    rcases lt_trichotomy i j with hl | he | hg
    · simpa only [pack, ite_eq_left hl] using in_box hf h i j
    · subst j
      by_cases he : f i = i
      · have ee (d : Draw n b) (hd : d ∈ layer f x) : d i i = x i := by
          simpa only [selected, he] using congrFun (mem_filter.mp hd).2 i
        simp [pack, box, he, ee de.1 h, ee de.2 k]
      · simp [pack, box, he]
    · simpa only [pack, ite_eq_right hg.not_gt, ite_eq_left hg] using in_box hf k i j
  rw [card_product, Fintype.card_piFinset, Fintype.prod_prod_type] at le
  exact (sq _).le.trans le

/-! ### Cost of ruling out a blocking pair

For a matched person i let yᵢ be the fraction of scores below the
partner score. Set yᵤ = 0 to omit u from the sum S. Each edge to u
contributes yᵢ + yᵢ² / 4 in each direction. These contributions more
than absorb the diagonal and partner corrections, leaving S² + S/2.
-/

def y (u : Fin n) (x : Vec n b) (i : Fin n) : ℝ :=
  if i = u then 0 else (x i).val / (b : ℝ)

theorem y_bounds (u : Fin n) (x : Vec n b) (i : Fin n) :
    0 ≤ y u x i ∧ y u x i ≤ 1 := by
  unfold y
  split
  · norm_num
  have hv : ((x i).val : ℝ) < b := by exact_mod_cast (x i).isLt
  have hb : 0 < (b : ℝ) := lt_of_le_of_lt (by positivity) hv
  exact ⟨by positivity, (div_le_one hb).mpr hv.le⟩

def charge (u : Fin n) (f : Mate n) (r : Fin n → ℝ) (i j : Fin n) : ℝ :=
  r i * r j + (if i = u then r j + r j ^ 2 / 4 else 0) +
    (if j = u then r i + r i ^ 2 / 4 else 0) -
    (if j = i then r i ^ 2 else 0) -
    (if j = f i then (r i ^ 2 + r j ^ 2) / 2 else 0)

theorem charge_sum {u : Fin n} {f : Mate n} (hf : f ∈ pairs (univ.erase u)) (x : Vec n b) :
    (∑ i, y u x i)^2 + (∑ i, y u x i)/2 ≤ ∑ i, ∑ j, charge u f (y u x) i j := by
  let r := y u x
  have hp : (∑ i, r (f i)^2) = ∑ i, r i^2 :=
    (Equiv.ofBijective f (pmem.mp hf).1.bijective).sum_comp (fun i => r i^2)
  have he : (∑ i, r i^2) ≤ ∑ i, r i := by
    refine sum_le_sum fun i _ => ?_
    have h : 0 ≤ r i ∧ r i ≤ 1 := y_bounds u x i
    nlinarith [h.1, h.2]
  have row (i : Fin n) : (∑ j, charge u f r i j) =
      r i * (∑ j, r j) + (if i = u then ∑ j, (r j + r j ^ 2 / 4) else 0) +
      (r i + r i ^ 2 / 4) - r i ^ 2 - (r i ^ 2 + r (f i) ^ 2) / 2 := by
    simp only [charge, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ,
      ite_true]
    split <;> simp [sum_add_distrib]
  have sum_div (g : Fin n → ℝ) (a : ℝ) : (∑ i, g i) / a = ∑ i, g i / a := by
    simp only [div_eq_mul_inv, sum_mul]
  change (∑ i, r i)^2 + (∑ i, r i)/2 ≤ ∑ i, ∑ j, charge u f r i j
  simp_rw [row]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul,
    sum_ite_eq', ite_eq_left (mem_univ _), sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib, hp]
  nlinarith

theorem exp_bound {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    1 - z ≤ Real.exp (-(z + z^2/4)) := by
  let a := -z/2-z^2/8
  have ha : 0 ≤ a+1 := by unfold a; nlinarith
  have hz : 1-z ≤ (a+1)^2 := by
    unfold a
    nlinarith only [sq_nonneg (z^2), mul_nonneg (sq_nonneg z) h0]
  refine hz.trans ((pow_le_pow_left₀ ha (Real.add_one_le_exp a) 2).trans_eq ?_)
  rw [sq, ← Real.exp_add]
  congr 1
  unfold a
  ring

theorem level_bound (u : Fin n) (x : Vec n b) (i : Fin n) : level u x i ≤ b := by
  unfold level
  split
  · exact le_rfl
  · exact (x i).isLt.le

theorem box_bound {u : Fin n} {f : Mate n} (hf : f ∈ pairs (univ.erase u))
    (x : Vec n b) (i j : Fin n) :
    ((box u f x i j).card : ℝ) ≤ (if f i = j then 1 else (b : ℝ)^2) *
      Real.exp (-charge u f (y u x) i j) := by
  have hub := (fix_one hf u).mpr rfl
  have hju : f i = u ↔ i = u :=
    ⟨fun he => (pmem.mp hf).1.injective (he.trans hub.symm), fun he => he ▸ hub⟩
  have hb : 0 < (b : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (x i).isLt
  by_cases h : f i = j
  · subst j
    have nonpos : charge u f (y u x) i (f i) ≤ 0 := by
      by_cases e : i = u
      · simp [e, hub, charge, y]
      simp only [charge, hju, fix_one hf, e, ite_false, ite_true]
      nlinarith [sq_nonneg (y u x i - y u x (f i))]
    simpa [box] using Real.one_le_exp_iff.mpr (neg_nonneg.mpr nonpos)
  by_cases e : i = j
  · subst j
    have hi := mt (fix_one hf i).mpr h
    simp [box, h, charge, hi, Ne.symm h, sq]
  let z := (level u x i : ℝ)/b * ((level u x j : ℝ)/b)
  have le : z ≤ 1 := by
    refine (mul_le_mul ?_ ?_ (by positivity) zero_le_one).trans_eq (one_mul _)
    · exact (div_le_one hb).mpr (by exact_mod_cast level_bound u x i)
    · exact (div_le_one hb).mpr (by exact_mod_cast level_bound u x j)
  have cost : charge u f (y u x) i j ≤ z + z^2/4 := by
    by_cases hi : i = u
    · have hj : j ≠ u := hi ▸ Ne.symm e
      simp [charge, hi, hj, y, z, level, hb.ne', hub]
    by_cases hj : j = u
    · simp [charge, hi, hj, y, z, level, hb.ne', Ne.symm hi, Ne.symm (mt hju.mp hi)]
    simp [charge, hi, hj, y, z, level, Ne.symm e, Ne.symm h]
    positivity
  have eq : ((box u f x i j).card : ℝ) = (b:ℝ)^2 * (1-z) := by
    simp only [box, ite_eq_right h, ite_eq_right e, card_sdiff_of_subset (subset_univ _),
      card_product, card_low (level_bound u x i), card_low (level_bound u x j),
      card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.cast_sub (Nat.mul_le_mul (level_bound u x i) (level_bound u x j))]
    push_cast
    unfold z
    field_simp
  rw [eq, ite_eq_right h]
  exact mul_le_mul_of_nonneg_left ((exp_bound (show 0 ≤ z by unfold z; positivity) le).trans
    (Real.exp_le_exp.mpr (neg_le_neg cost))) (sq_nonneg _)

/-! ### Separating rows by a tangent bound at the square root of 2m -/

theorem prod_except (i : Fin n) (v w : ℝ) :
    (∏ j, if i = j then v else w) = v * w ^ (n-1) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have hh : (∏ j ∈ univ.erase i, if i = j then v else w) = ∏ _j ∈ univ.erase i, w := by
    exact prod_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)
  rw [hh]
  simp

theorem total_sq {u : Fin n} {f : Mate n} (hf : f ∈ pairs (univ.erase u)) (x : Vec n b) :
    ((layer f x).card : ℝ)^2 ≤ (((b:ℝ)^(n-1))^n)^2 * Real.exp (-(∑ i, ∑ j, charge u f (y u x) i j)) := by
  have le : ((layer f x).card : ℝ)^2 ≤ ∏ i, ∏ j, ((box u f x i j).card : ℝ) := by
    exact_mod_cast layer_sq hf x
  apply le.trans
  refine (prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (fun i _ => prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => box_bound hf x i j))).trans_eq ?_
  simp_rw [prod_mul_distrib]
  simp_rw [prod_except, one_mul, ← Real.exp_sum, ← sum_neg_distrib]
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  ring

def weight (u : Fin n) (a : ℝ) (i : Fin n) (v : Fin b) : ℝ :=
  Real.exp (-(a * (if i = u then 0 else (v.val : ℝ)/b)))

theorem layer_bound {u : Fin n} {f : Mate n} (hf : f ∈ pairs (univ.erase u))
    (x : Vec n b) (m : ℕ) :
    ((layer f x).card : ℝ) ≤ ((b:ℝ)^(n-1))^n * Real.exp m *
      ∏ i, weight u (Real.sqrt (2*m)+1/4) i (x i) := by
  let s := ∑ i, y u x i
  let a := Real.sqrt (2*m)+1/4
  have eqw : (∏ i, weight u a i (x i)) = Real.exp (-(a*s)) := by
    simp only [s, weight, y, mul_sum, ← Real.exp_sum, ← sum_neg_distrib]
  have eq : (Real.sqrt (2*m))^2 = 2*(m:ℝ) := Real.sq_sqrt (by positivity)
  have h := charge_sum hf x
  change s^2 + s/2 ≤ _ at h
  have keyle : -(∑ i, ∑ j, charge u f (y u x) i j) ≤ (m + -(a*s)) + (m + -(a*s)) := by
    unfold a
    nlinarith only [h, eq, sq_nonneg (s - Real.sqrt (2*m))]
  rw [eqw, mul_assoc, ← Real.exp_add]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  exact (total_sq hf x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr keyle) (sq_nonneg _))

/-! ### Finite grid and factorial estimates -/

theorem exp_grid {a : ℝ} (ha : 0 < a) (hb : 0 < (b : ℝ)) :
    (∑ j : Fin b, Real.exp (-(a*((j.val : ℝ)/b)))) ≤ 1 + (b:ℝ)/a := by
  let g := fun j : ℕ => Real.exp (-(a*((j:ℝ)/b)))
  have h (j : ℕ) : g j ≤ (1+(b:ℝ)/a) * (g j - g (j+1)) := by
    have h1 : (a/(b:ℝ)+1)*g (j+1) ≤ g j := by
      refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
      unfold g
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (b:ℝ)/a by positivity)
    have h3 : (b:ℝ)/a * (a/(b:ℝ)+1) = 1+(b:ℝ)/a := by field_simp
    rw [← mul_assoc, h3] at h2
    linarith
  change (∑ j : Fin b, g j.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [← mul_sum, sum_range_sub', show g 0 = 1 by simp [g]]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

theorem normalization (n b : ℕ) (hb : 0 < (b:ℝ)) (h : n ≤ b) (h' : 2*n^3 ≤ b) :
    (b:ℝ)^(n*n) ≤ 2 * ((b.descFactorial n : ℝ)^n) := by
  have hn : (n:ℝ) ≤ b := by exact_mod_cast h
  have h2 : 2*(n:ℝ)^3 ≤ b := by exact_mod_cast h'
  have ha : -2 ≤ -((n:ℝ)/b) := by
    linarith [(div_le_one hb).mpr hn]
  have he := one_add_mul_le_pow ha (n*n)
  have hx : (1:ℝ)/2 ≤ 1 + ((n*n:ℕ) : ℝ) * -((n:ℝ)/b) := by
    push_cast
    field_simp
    linarith
  have hl : ((b:ℝ)-n)^n ≤ (b.descFactorial n:ℝ) := by
    rw [← Nat.cast_sub h]
    exact_mod_cast (Nat.pow_le_pow_left (show b-n ≤ b+1-n by omega) n).trans
      (Nat.pow_sub_le_descFactorial b n)
  have hh := mul_le_mul_of_nonneg_right (hx.trans he) (show 0 ≤ (b:ℝ)^(n*n) by positivity)
  rw [← mul_pow, show (1 + -((n:ℝ)/b))*(b:ℝ) = b-n by field_simp; ring, pow_mul ((b:ℝ)-n)] at hh
  have hhh := hh.trans (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hn) _) hl n)
  linarith

theorem step_exp (m : ℕ) :
    (m:ℝ)^(m+1) * Real.exp 1 ≤ ((m:ℝ)+1)^(m+1) := by
  have hp : 0 < (m:ℝ)+1 := by positivity
  have h : (m:ℝ) ≤ ((m:ℝ)+1)*Real.exp (-1/((m:ℝ)+1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le)
    field_simp
    linarith
  have h' := pow_le_pow_left₀ (by positivity) h (m+1)
  apply (mul_le_mul_of_nonneg_right h' (Real.exp_pos 1).le).trans_eq
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  have h0 : ((m+1:ℕ):ℝ)*(-1/((m:ℝ)+1))+1 = 0 := by push_cast; field_simp; ring
  rw [h0, Real.exp_zero, mul_one]

theorem factorial_exp (m : ℕ) (h : 1 ≤ m) :
    (m.factorial:ℝ) * Real.exp m ≤ Real.exp 1 * m * (m:ℝ)^m := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add]
    calc
      _ = ((m:ℝ)+1) * ((m.factorial:ℝ)*Real.exp m) * Real.exp 1 := by ring
      _ ≤ ((m:ℝ)+1) * (Real.exp 1 * m * (m:ℝ)^m) * Real.exp 1 := by gcongr
      _ = Real.exp 1 * ((m:ℝ)+1) * ((m:ℝ)^(m+1)*Real.exp 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (step_exp m) (by positivity)

/-! ### Sum over partner scores, candidate pairings and the lone agent -/

theorem grid_bound (u : Fin n) (d : ℝ) (hd : 0 < d) (hb : 0 < (b:ℝ))
    (hb' : 8 * d * (d+1/8) ≤ b) (i : Fin n) :
    (∑ j : Fin b, weight u (d+1/8) i j) ≤
        if u = i then (b:ℝ) else (b:ℝ)/d := by
  by_cases e : u = i
  · simp [weight, e]
  simp only [weight, ite_eq_right (Ne.symm e), ite_eq_right e]
  apply (exp_grid (a:=d+1/8) (by positivity) hb).trans
  field_simp
  linarith

theorem weight_sum (u : Fin n) (d : ℝ) (hd : 0 < d) (hb : 0 < (b:ℝ))
    (hb' : 8 * d * (d+1/8) ≤ b) :
    (∑ x : Vec n b, ∏ i, weight u (d+1/8) i (x i)) ≤ (b:ℝ) * ((b:ℝ)/d)^(n-1) := by
  have h := prod_le_prod₀
    (fun i (_ : i ∈ univ) => sum_nonneg (fun j _ =>
      show 0 ≤ weight u (d+1/8) i (j : Fin b) from (Real.exp_pos _).le))
    (fun i _ => grid_bound u d hd hb hb' i)
  rw [Fintype.prod_sum, prod_except] at h
  exact h

def slope (m : ℕ) : ℝ := Real.sqrt (2*m)+1/8

theorem slope_pos (m : ℕ) : 0 < slope m := by unfold slope; positivity

theorem per_matching {u : Fin n} {f : Mate n} (hf : f ∈ pairs (univ.erase u))
    (m : ℕ) (hb : 0 < (b:ℝ)) (hb' : 8 * slope m * (slope m+1/8) ≤ b) :
    ((good b f).card : ℝ) ≤ (b:ℝ)^(n*n) * Real.exp m / (slope m)^(n-1) := by
  have eq : ((good b f).card : ℝ) = ∑ x : Vec n b, ((layer f x).card : ℝ) := by
    have h : Set.MapsTo (selected (b:=b) f) ↑(good b f) ↑(univ : Finset (Vec n b)) :=
      fun _ _ => mem_univ _
    rw [card_eq_sum_card_fiberwise h, Nat.cast_sum]
    rfl
  rw [eq]
  have a : Real.sqrt (2*m)+1/4 = slope m + 1/8 := by unfold slope; ring
  apply (sum_le_sum (fun x _ => layer_bound hf x m)).trans
  rw [← mul_sum, a]
  apply (mul_le_mul_of_nonneg_left (weight_sum u _ (slope_pos m) hb hb') (by positivity)).trans_eq
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel ((Nat.zero_le u.val).trans_lt u.isLt)
  rw [div_pow, ← pow_mul]
  have he : (n-1)*n + ((n-1)+1) = n*n := by
    rw [hn, ← Nat.succ_mul, Nat.succ_eq_add_one, hn]
  conv_rhs => rw [← he, pow_add, pow_succ]
  ring

theorem union_bound (m : ℕ) (hb : 0 < (b:ℝ)) (hb' : 8 * slope m * (slope m+1/8) ≤ b)
    (hn : n = 2*m+1) :
    ((successful n b).card : ℝ) ≤ (n:ℝ) * (2^m * (m.factorial:ℝ)) *
      ((b:ℝ)^(n*n) * Real.exp m / (slope m)^(2*m)) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (cover n b)
  simp only [Nat.cast_sum] at h
  have hn' : n-1=2*m := by omega
  apply h.trans
  let W := (b:ℝ)^(n*n) * Real.exp m / (slope m)^(2*m)
  have hw : 0 ≤ W := by have := slope_pos m; unfold W; positivity
  calc
    _ ≤ ∑ _u : Fin n, 2^m * (m.factorial:ℝ) * W := by
      refine sum_le_sum fun u _ => ?_
      have hs : (univ.erase u).card = 2*m := by simp [hn']
      have hc : ((pairs (univ.erase u)).card:ℝ) ≤ 2^m * (m.factorial:ℝ) := by
        exact_mod_cast pair_bound m _ hs
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hw)
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun f hf => by simpa only [hn', W] using per_matching hf m hb hb'
    _ = _ := by simp [W, mul_assoc]

/-- A large enough score alphabet costs a factor of at most two when
we drop the distinctness restrictions to obtain a product bound. -/
theorem finite_bound (m n : ℕ) (hn : n = 2*m+1) :
    0 < countProfiles n (fun _ => True) ∧
    (countProfiles n (wins n) : ℝ) * (slope m)^(2*m) ≤
      (countProfiles n (fun _ => True) : ℝ) *
      (2*n * (2^m * (m.factorial:ℝ)) * Real.exp m) := by
  obtain ⟨c, hc⟩ := exists_nat_gt (8 * slope m * (slope m+1/8))
  let b := c+n+2*n^3+1
  have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by unfold b; omega)
  have hnb : n ≤ b := by unfold b; omega
  have hbb : 2*n^3 ≤ b := by unfold b; omega
  have hb' := hc.le.trans (Nat.cast_le (α:=ℝ) |>.mpr (show c ≤ b by unfold b; omega))
  obtain ⟨w, hall, hwin⟩ := scale_count n b hnb
  have hp : 0 < countProfiles n (fun _ => True) * w := by
    rw [hall]
    exact pow_pos (Nat.descFactorial_pos.mpr hnb) _
  have hw : 0 < (w:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_left hp
  refine ⟨Nat.pos_of_mul_pos_right hp, ?_⟩
  have h1 := union_bound m hb hb' hn
  have h2 := normalization n b hb hnb hbb
  have hs := slope_pos m
  have he1 : (countProfiles n (fun _ => True) : ℝ) * w = (b.descFactorial n : ℝ)^n := by
    exact_mod_cast hall
  have he2 : (countProfiles n (wins n) : ℝ) * w = ((successful n b).card:ℝ) := by
    exact_mod_cast hwin
  apply (mul_le_mul_iff_left₀ hw).mp
  rw [mul_right_comm _ _ (w:ℝ), he2, mul_right_comm (countProfiles n (fun _ => True) : ℝ),
    he1]
  calc
    _ ≤ ((n:ℝ)*(2^m * (m.factorial:ℝ)) *
        ((b:ℝ)^(n*n) * Real.exp m / (slope m)^(2*m))) * (slope m)^(2*m) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (b:ℝ)^(n*n) * (n * (2^m * (m.factorial:ℝ)) * Real.exp m) := by field_simp
    _ ≤ 2 * ((b.descFactorial n : ℝ)^n) * (n * (2^m * (m.factorial:ℝ)) * Real.exp m) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-! ### The rate and the limit for the original profile counts -/

theorem exp_ratio {r : ℝ} {m : ℕ} (hr : 1 ≤ r) (he : r^2 = 2*m) :
    r^(2*m) ≤ (r+1/8)^(2*m) * Real.exp (-(r/9)) := by
  have hr' : 0 < r := by linarith
  have h : r ≤ (r+1/8)*Real.exp (-1/(9*r)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    linarith
  have h1 := pow_le_pow_left₀ hr'.le h (2*m)
  rw [mul_pow, ← Real.exp_nat_mul] at h1
  push_cast at h1
  rw [← he, show r^2 * (-1/(9*r)) = -(r/9) by field_simp] at h1
  exact h1

theorem exponential (m n : ℕ) (hn : n = 2*m+1) (hm : 1 ≤ m) :
    ((countProfiles n (wins n)) : ℝ) ≤
      (countProfiles n (fun _ => True) : ℝ) *
      (2*n*Real.exp 1*m * Real.exp (-(Real.sqrt (2*m)/9))) := by
  let r := Real.sqrt (2*m)
  have hr : r^2 = 2*(m:ℝ) := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ r := by
    have : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have h0 : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith
  have h2 : (2:ℝ)^m * (m:ℝ)^m = r^(2*m) := by rw [pow_mul, hr, mul_pow]
  have h3 : r^(2*m) ≤ (slope m)^(2*m)*Real.exp (-(r/9)) := exp_ratio h1 hr
  obtain ⟨_, hf⟩ := finite_bound m n hn
  apply (mul_le_mul_iff_left₀ (pow_pos (slope_pos m) (2*m))).mp
  apply hf.trans
  rw [mul_assoc (countProfiles n (fun _ => True) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = 2*n * (2:ℝ)^m * ((m.factorial:ℝ)*Real.exp m) := by ring
    _ ≤ 2*n * (2:ℝ)^m * (Real.exp 1 * m * (m:ℝ)^m) :=
      mul_le_mul_of_nonneg_left (factorial_exp m hm) (by positivity)
    _ = 2*n*Real.exp 1*m * r^(2*m) := by rw [← h2]; ring
    _ ≤ 2*n*Real.exp 1*m * ((slope m)^(2*m)*Real.exp (-(r/9))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by unfold r; ring

theorem all_powers (p k : ℕ) : ∃ c : ℕ, ∀ m ≥ c,
    let n := 2*m+1
    k * n^p * countProfiles n (wins n) < countProfiles n (fun _ => True) := by
  let C := (k:ℝ) * 2 * Real.exp 1 * 162^(p+2)
  have hC := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*(p+2))).const_mul C
  rw [mul_zero] at hC
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hC.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  obtain ⟨c, hc⟩ := exists_nat_gt ((9*a)^2)
  refine ⟨c+1, fun m hm => ?_⟩
  let n := 2*m+1
  let t := Real.sqrt (2*m)/9
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 81*t^2 = 2*m := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hcm : (c:ℝ) ≤ m := by exact_mod_cast (show c ≤ m by omega)
  have hat : a ≤ t := by nlinarith
  have hnt : (n:ℝ) ≤ 162*t^2 := by unfold n; push_cast; linarith
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by unfold n; omega)
  have hsmall : (k:ℝ) * (n:ℝ)^p * (2*n*Real.exp 1*m * Real.exp (-t)) < 1 := by
    calc
      _ = (k:ℝ) * 2 * Real.exp 1 * ((n:ℝ)^p*n*m) * Real.exp (-t) := by ring
      _ ≤ (k:ℝ) * 2 * Real.exp 1 * ((n:ℝ)^p*n*n) * Real.exp (-t) := by gcongr
      _ = (k:ℝ) * 2 * Real.exp 1 * (n:ℝ)^(p+2) * Real.exp (-t) := by ring
      _ ≤ (k:ℝ) * 2 * Real.exp 1 * (162*t^2)^(p+2) * Real.exp (-t) := by gcongr
      _ = C * (t^(2*(p+2)) * Real.exp (-t)) := by unfold C; rw [mul_pow, pow_mul]; ring
      _ < 1 := ha t hat
  have hp : 0 < (countProfiles n (fun _ => True) : ℝ) := by
    exact_mod_cast (finite_bound m n rfl).1
  have hfinal : (k:ℝ) * (n:ℝ)^p * countProfiles n (wins n) <
      (countProfiles n (fun _ => True) : ℝ) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exponential m n rfl (by omega)) (by positivity))
    rw [mul_left_comm]
    exact mul_lt_of_lt_one_right hp hsmall
  exact_mod_cast hfinal

end OddRoom
end

theorem BR.solution : Reserve.W9.Roommates.OddSolvabilityTendsToZero := by
  intro k _
  obtain ⟨c, hc⟩ := OddRoom.all_powers 0 k
  refine ⟨c, fun m hm => ?_⟩
  have h := hc m hm
  dsimp only at h
  rw [pow_zero, mul_one] at h
  exact h
