import Boundless.Problems.Curated.CS_E_DB_0052

/-
Statement file from the Boundless Research problem reserve (lean/w22-db-rpq-resilience.lean), unmodified below this
comment except that 6 top-level sanity check(s) (examples, theorems about sample values,
guard and evaluation commands) were removed: they define nothing the statement uses. The problem records citing it are problems/reserve-*/ with this module in
formal.module.
-/

/- Exact executable semantics of SET resilience for the fixed Boolean RPQ
   abc | bcd.  Edges are database facts (source,label,destination), not
   independently deletable IDs.  Repeated input facts are normalized away.
   Walks may repeat vertices and edges; no endpoints are fixed.
   This is a model, not a claim of polynomial-time computability: exhaustive
   deletion-mask enumeration is deliberately exponential. -/
namespace Reserve.W22DB.RPQResilience

inductive Label where | a | b | c | d
  deriving BEq, DecidableEq, Repr

structure Fact (n : Nat) where
  src : Fin n
  label : Label
  dst : Fin n
  deriving BEq, DecidableEq, Repr

abbrev Database (n : Nat) := List (Fact n)

def normalize {n : Nat} (db : Database n) : Database n := db.eraseDups

def walks {n : Nat} (db : Database n) :
    List Label → Fin n → Fin n → Bool
  | [], u, v => u == v
  | l::ls, u, v => db.any (fun e =>
      e.src == u && e.label == l && walks db ls e.dst v)

def containsWord {n : Nat} (db : Database n) (word : List Label) : Bool :=
  (List.finRange n).any (fun u => (List.finRange n).any (fun v => walks db word u v))

def query {n : Nat} (db : Database n) : Bool :=
  containsWord db [.a,.b,.c] || containsWord db [.b,.c,.d]

def deleteMask {n : Nat} (db : Database n) (mask : Nat) : Database n :=
  (db.zipIdx.filter (fun p => (mask / 2^p.2) % 2 == 0)).map Prod.fst

def resilience {n : Nat} (input : Database n) : Nat :=
  let db := normalize input
  (List.range (2^db.length)).foldl (fun best mask =>
    let remaining := deleteMask db mask
    if query remaining then best else min best (db.length - remaining.length)) db.length

def budget {n : Nat} (input : Database n) (k : Nat) : Bool :=
  decide (resilience input ≤ k)

def f (u : Nat) (hu : u < 4) (l : Label) (v : Nat) (hv : v < 4) : Fact 4 :=
  ⟨⟨u,hu⟩,l,⟨v,hv⟩⟩

def pathABC : Database 4 :=
  [f 0 (by decide) .a 1 (by decide), f 1 (by decide) .b 2 (by decide),
   f 2 (by decide) .c 3 (by decide)]

def cycleABC : Database 4 :=
  [f 0 (by decide) .a 1 (by decide), f 1 (by decide) .b 2 (by decide),
   f 2 (by decide) .c 0 (by decide)]
end Reserve.W22DB.RPQResilience


namespace Even104DB
open Reserve.W22DB.RPQResilience
variable {n : Nat}

def E (d : Database n) (l : Label) (x y : Fin n) : Prop :=
  ∃ e ∈ d, (e.src == x) = true ∧ (e.label == l) = true ∧ e.dst = y

theorem step (d : Database n) (l : Label) (ls : List Label) (x y : Fin n) :
    walks d (l :: ls) x y = true ↔
      ∃ z, E d l x z ∧ walks d ls z y = true := by
  rw [walks, List.any_eq_true]
  simp only [Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨e, he, hx, hl, h⟩
    exact ⟨e.dst, ⟨e, he, hx, hl, rfl⟩, h⟩
  · rintro ⟨z, ⟨e, he, hx, hl, rfl⟩, h⟩
    exact ⟨e, he, hx, hl, h⟩

theorem triple (d : Database n) (la lb lc : Label) :
    containsWord d [la,lb,lc] = true ↔
      ∃ u x y z, E d la u x ∧ E d lb x y ∧ E d lc y z := by
  unfold containsWord
  simp only [List.any_eq_true, List.mem_finRange, true_and, step]
  constructor
  · rintro ⟨u, v, x, h1, y, h2, z, h3, _⟩
    exact ⟨u, x, y, z, h1, h2, h3⟩
  · rintro ⟨u, x, y, z, h1, h2, h3⟩
    exact ⟨u, z, x, h1, y, h2, z, h3, by simp [walks]⟩

def Live (d : Database n) (y : Fin n) : Prop :=
  (∃ x, E d .b x y) ∧ (∃ z, E d .c y z)

def Clean (d : Database n) (y : Fin n) : Prop :=
  (∀ x, E d .b x y → ¬ ∃ u, E d .a u x) ∧
  (∀ z, E d .c y z → ¬ ∃ v, E d .d z v)

theorem safe_iff (d : Database n) :
    query d = false ↔ ∀ y, Live d y → Clean d y := by
  have eq : query d = true ↔
      (∃ u x y z, E d .a u x ∧ E d .b x y ∧ E d .c y z) ∨
      (∃ x y z v, E d .b x y ∧ E d .c y z ∧ E d .d z v) := by
    rw [query, Bool.or_eq_true, triple, triple]
  constructor
  · intro h y hy
    obtain ⟨⟨x,hb⟩,⟨z,hc⟩⟩ := hy
    constructor
    · rintro w hw ⟨u,ha⟩
      have bad := eq.mpr (Or.inl ⟨u,w,y,z,ha,hw,hc⟩)
      simp [h] at bad
    · rintro w hw ⟨v,hd⟩
      have bad := eq.mpr (Or.inr ⟨x,y,w,v,hb,hw,hd⟩)
      simp [h] at bad
  · intro h
    cases hq : query d with
    | false => rfl
    | true =>
      exfalso
      rcases eq.mp hq with ⟨u,x,y,z,ha,hb,hc⟩ | ⟨x,y,z,v,hb,hc,hd⟩
      · exact (h y ⟨⟨x,hb⟩,⟨z,hc⟩⟩).1 x hb ⟨u,ha⟩
      · exact (h y ⟨⟨x,hb⟩,⟨z,hc⟩⟩).2 z hc ⟨v,hd⟩

theorem mem_edge (d : Database n) (l : Label) (x y : Fin n) :
    E d l x y ↔ (⟨x,l,y⟩ : Fact n) ∈ d := by
  constructor
  · rintro ⟨⟨u,i,v⟩,hm,hx,hl,hy⟩
    change (u == x) = true at hx
    change (i == l) = true at hl
    have hi : i = l := by cases i <;> cases l <;> first | rfl | contradiction
    change v = y at hy
    simpa only [eq_of_beq hx, hi, hy] using hm
  · intro h
    exact ⟨⟨x,l,y⟩,h,by simp,by cases l <;> rfl,rfl⟩

structure Cut (n : Nat) where
  X : Fin n → Bool
  Z : Fin n → Bool
  Y : Fin n → Bool
  aux : Fin n → Bool

def keep (s : Cut n) (e : Fact n) : Bool :=
  match e.label with
  | .a => !(s.X e.dst)
  | .b => if s.Y e.dst then s.X e.src else s.aux e.dst
  | .c => if s.Y e.src then s.Z e.dst else !(s.aux e.src)
  | .d => !(s.Z e.src)

theorem kept (s : Cut n) (d : Database n) (l : Label) (x y : Fin n)
    (h : E (d.filter (keep s)) l x y) : keep s ⟨x,l,y⟩ = true :=
  (List.mem_filter.mp ((mem_edge _ _ _ _).mp h)).2

theorem cut_safe (s : Cut n) (d : Database n) :
    query (d.filter (keep s)) = false := by
  apply (safe_iff _).mpr
  rintro y ⟨⟨x,hb⟩,⟨z,hc⟩⟩
  have hy : s.Y y = true := by
    cases h : s.Y y with
    | true => rfl
    | false =>
      have h1 := kept s d _ _ _ hb
      have h2 := kept s d _ _ _ hc
      simp [keep, h] at h1 h2
      simp [h1] at h2
  constructor
  · rintro w hw ⟨u,ha⟩
    have h1 := kept s d _ _ _ hw
    have h2 := kept s d _ _ _ ha
    simp [keep, hy] at h1
    simp [keep, h1] at h2
  · rintro w hw ⟨v,hd⟩
    have h1 := kept s d _ _ _ hw
    have h2 := kept s d _ _ _ hd
    simp [keep, hy] at h1
    simp [keep, h1] at h2

noncomputable def fromSafe (r : Database n) : Cut n := by
  classical
  exact ⟨fun x => decide (¬ ∃ u, E r .a u x),
    fun z => decide (¬ ∃ v, E r .d z v),
    fun y => decide (Live r y),
    fun y => decide (∃ x, E r .b x y)⟩

theorem retain (r : Database n) (h : query r = false) :
    r.filter (keep (fromSafe r)) = r := by
  classical
  apply List.filter_eq_self.mpr
  rintro ⟨x,l,y⟩ hm
  have he := (mem_edge r l x y).mpr hm
  have clean := (safe_iff _).mp h
  cases l with
  | a =>
    have ex : ∃ u, E r .a u y := ⟨x,he⟩
    simp [keep, fromSafe, ex]
  | d =>
    have ex : ∃ v, E r .d x v := ⟨y,he⟩
    simp [keep, fromSafe, ex]
  | b =>
    by_cases hy : Live r y
    · have ha := (clean y hy).1 x he
      simp [keep, fromSafe, hy]
      exact fun u hu => ha ⟨u,hu⟩
    · have ex : ∃ u, E r .b u y := ⟨x,he⟩
      simp [keep, fromSafe, hy, ex]
  | c =>
    by_cases hx : Live r x
    · have hd := (clean x hx).2 y he
      simp [keep, fromSafe, hx]
      exact fun v hv => hd ⟨v,hv⟩
    · have hn : ¬ ∃ u, E r .b u x := fun hex => hx ⟨hex,⟨y,he⟩⟩
      simp [keep, fromSafe, hx, hn]

theorem mask_cons (e : Fact n) (d : Database n) (b : Nat) :
    deleteMask (e::d) b =
      if b % 2 = 0 then e :: deleteMask d (b/2) else deleteMask d (b/2) := by
  unfold deleteMask
  rw [List.zipIdx_cons, List.zipIdx_succ, List.filter_cons]
  simp only [List.filter_map, Nat.pow_zero, Nat.div_one, beq_iff_eq]
  have h : (fun p : Fact n × Nat => (b / 2^(p.2+1)) % 2 == 0) =
      (fun p : Fact n × Nat => ((b/2) / 2^p.2) % 2 == 0) := by
    funext p
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]
  simp only [Function.comp_def, h]
  split <;> simp only [List.map_cons, List.map_map, Function.comp_def]

theorem mask_sub (d : Database n) (b : Nat) : (deleteMask d b).Sublist d := by
  induction d generalizing b with
  | nil => simp [deleteMask]
  | cons e d ih =>
    rw [mask_cons]
    split
    · exact List.Sublist.cons_cons _ (ih _)
    · exact List.Sublist.cons _ (ih _)

theorem encode (d : Database n) (p : Fact n → Bool) :
    ∃ b < 2^d.length, deleteMask d b = d.filter p := by
  induction d with
  | nil => exact ⟨0,by simp,by simp [deleteMask]⟩
  | cons e d ih =>
    obtain ⟨b,hb,he⟩ := ih
    rw [List.length_cons, Nat.two_pow_succ]
    cases h : p e with
    | false =>
      refine ⟨2*b+1,by omega,?_⟩
      rw [mask_cons, ite_eq_right (by omega), show (2*b+1)/2 = b by omega, he]
      simp [h]
    | true =>
      refine ⟨2*b,by omega,?_⟩
      rw [mask_cons, ite_eq_left (by omega), show (2*b)/2 = b by omega, he]
      simp [h]

def update (d : Database n) (best mask : Nat) :=
  let left := deleteMask d mask
  if query left then best else min best (d.length - left.length)

theorem fold_iff (d : Database n) (k best : Nat) (ms : List Nat) :
    ms.foldl (update d) best ≤ k ↔ best ≤ k ∨
      ∃ i ∈ ms, query (deleteMask d i) = false ∧ d.length - (deleteMask d i).length ≤ k := by
  induction ms generalizing best with
  | nil => simp
  | cons b ms ih =>
    rw [List.foldl_cons, ih]
    have ht (a c : Nat) : min a c ≤ k ↔ a ≤ k ∨ c ≤ k := by omega
    cases h : query (deleteMask d b) <;> simp [update, h, ht, or_assoc]

inductive Node (n : Nat) where
  | source | sink
  | middle : Fin n → Node n
  | aux : Fin n → Node n
  | left : Fin n → Node n
  | right : Fin n → Node n

abbrev Arc (n : Nat) := Node n × Node n

def arcs (e : Fact n) : List (Arc n) :=
  match e.label with
  | .a => [(.left e.dst, .sink)]
  | .b => [(.source, .aux e.dst), (.middle e.dst, .left e.src)]
  | .c => [(.aux e.src, .middle e.src), (.middle e.src, .right e.dst)]
  | .d => [(.right e.src, .sink)]

def side (s : Cut n) : Node n → Bool
  | .source => true
  | .sink => false
  | .middle y => s.Y y
  | .aux y => s.aux y
  | .left x => s.X x
  | .right z => s.Z z

def canon (s : Cut n) : Cut n :=
  {s with aux := fun y => s.Y y || s.aux y}

def crosses (s : Cut n) (a : Arc n) : Bool :=
  side s a.1 && !(side s a.2)

def capacity (s : Cut n) (d : Database n) : Nat :=
  ((d.flatMap arcs).filter (crosses s)).length

theorem arc_cost (s : Cut n) (e : Fact n) :
    ((arcs e).filter (crosses (canon s))).length =
      (if keep s e then 0 else 1) ∧
    ((arcs e).filter (crosses (canon s))).length ≤
      ((arcs e).filter (crosses s)).length := by
  obtain ⟨x,l,y⟩ := e
  cases l with
  | a => cases hx : s.X y <;> simp [arcs, crosses, side, canon, keep, hx]
  | d => cases hz : s.Z x <;> simp [arcs, crosses, side, canon, keep, hz]
  | b =>
    cases hm : s.Y y <;> cases hu : s.aux y <;> cases hx : s.X x <;>
      simp [arcs, crosses, side, canon, keep, hm, hu, hx]
  | c =>
    cases hm : s.Y x <;> cases hu : s.aux x <;> cases hz : s.Z y <;>
      simp [arcs, crosses, side, canon, keep, hm, hu, hz]

theorem capacity_spec (s : Cut n) (d : Database n) :
    capacity (canon s) d + (d.filter (keep s)).length = d.length ∧
    capacity (canon s) d ≤ capacity s d := by
  induction d with
  | nil => simp [capacity]
  | cons e d ih =>
    have ha := arc_cost s e
    unfold capacity at *
    simp only [List.flatMap_cons, List.filter_append, List.length_append,
      List.filter_cons, List.length_cons]
    obtain ⟨hc,hle⟩ := ha
    cases h : keep s e <;> simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hc ⊢ <;> omega

theorem budget_iff (input : Database n) (k : Nat) :
    budget input k = true ↔ ∃ s : Cut n, capacity s (normalize input) ≤ k := by
  let d := normalize input
  rw [budget, decide_eq_true_eq]
  change (List.range (2^d.length)).foldl (update d) d.length ≤ k ↔
    ∃ s : Cut n, capacity s d ≤ k
  rw [fold_iff]
  constructor
  · rintro (h | ⟨i,_,hs,hc⟩)
    · let s := fromSafe d
      have hw := capacity_spec s d
      exact ⟨canon s,by omega⟩
    · let r := deleteMask d i
      let s := fromSafe r
      have hsub : r.Sublist d := mask_sub d i
      have hle := (hsub.filter (keep s)).length_le
      have hr : r.filter (keep s) = r := retain r hs
      rw [hr] at hle
      have hw := capacity_spec s d
      change d.length - r.length ≤ k at hc
      exact ⟨canon s,by omega⟩
  · rintro ⟨s,hc⟩
    obtain ⟨i,hi,he⟩ := encode d (keep s)
    right
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    rw [he]
    have hw := capacity_spec s d
    exact ⟨cut_safe s d,by omega⟩

theorem network_size (d : Database n) :
    (d.flatMap arcs).length ≤ 2*d.length := by
  induction d with
  | nil => simp
  | cons e d ih =>
    have h : (arcs e).length ≤ 2 := by
      cases hl : e.label <;> simp [arcs, hl]
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem resilience_is_min_cut (input : Database n) :
    (∃ s : Cut n, capacity s (normalize input) = resilience input) ∧
    (∀ s : Cut n, resilience input ≤ capacity s (normalize input)) := by
  have lower (s : Cut n) : resilience input ≤ capacity s (normalize input) := by
    have h := (budget_iff input (capacity s (normalize input))).mpr ⟨s, Nat.le_refl _⟩
    exact of_decide_eq_true h
  have h : budget input (resilience input) = true :=
    decide_eq_true (Nat.le_refl _)
  obtain ⟨s,hs⟩ := (budget_iff _ _).mp h
  exact ⟨⟨s,Nat.le_antisymm hs (lower s)⟩, lower⟩

end Even104DB


namespace DBSpecAudit
open Reserve.W22DB.RPQResilience Even104DB
variable {n : Nat}

def tag : Label → Boundless.Curated.CS_E_DB_0052.Label
  | .a => .a
  | .b => .b
  | .c => .c
  | .d => .d

def F (e : Fact n) : Boundless.Curated.CS_E_DB_0052.Fact n :=
  ⟨e.src, tag e.label, e.dst⟩

theorem inj {e f : Fact n} (h : F e = F f) : e = f := by
  rcases e with ⟨x,i,y⟩
  rcases f with ⟨u,j,v⟩
  cases i <;> cases j <;> simp [F, tag] at h ⊢ <;> assumption

local instance : LawfulBEq (Fact n) where
  rfl := by
    rintro ⟨x,i,y⟩
    change (x == x && (i == i && y == y)) = true
    cases i <;> simp <;> rfl
  eq_of_beq := by
    rintro ⟨x,i,y⟩ ⟨u,j,v⟩ h
    change (x == u && (i == j && y == v)) = true at h
    have hl : (i == j) = true ↔ i = j := by
      cases i <;> cases j <;> decide
    simpa only [Bool.and_eq_true, hl, beq_iff_eq, Fact.mk.injEq] using h

theorem normND (l : Database n) : (normalize l).Nodup := by
  suffices ∀ acc : Database n, acc.Nodup →
      (List.eraseDupsBy.loop (fun x y => x == y) l acc).Nodup from this [] (by simp)
  induction l with
  | nil =>
    intro acc h
    rw [List.eraseDupsBy.loop.eq_1]
    exact List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) h)
  | cons a l ih =>
    intro acc h
    rw [List.eraseDupsBy.loop.eq_2]
    split
    · exact ih _ h
    · rename_i he
      apply ih
      refine List.nodup_cons.mpr ⟨?_,h⟩
      intro ha
      have hh : acc.any (fun b => a == b) = true :=
        List.any_eq_true.mpr ⟨a,ha,by simp⟩
      simp [he] at hh

theorem mappedND {d : Database n} (hd : d.Nodup) : (d.map F).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (inj eq)) hd)

theorem memF (e : Fact n) (l : Database n) : F e ∈ l.map F ↔ e ∈ l := by
  rw [List.mem_map]
  exact ⟨fun ⟨_,h,eq⟩ => inj eq ▸ h, fun h => ⟨e,h,rfl⟩⟩

theorem count (d : Database n) (p : Fact n → Bool) :
    (d.filter p).length + (d.filter fun e => !(p e)).length = d.length := by
  induction d with
  | nil => rfl
  | cons e d ih =>
    cases h : p e <;> simp [h] <;> omega

theorem safe (l r : Database n) (ds : Boundless.Curated.CS_E_DB_0052.Database n)
    (hm : ∀ e : Fact n, e ∈ r ↔ e ∈ l ∧ F e ∉ ds) :
    query r = false ↔
      ¬ (Boundless.Curated.CS_E_DB_0052.hasWalk (l.map F) ds .a .b .c ∨
         Boundless.Curated.CS_E_DB_0052.hasWalk (l.map F) ds .b .c .d) := by
  have ht (i j k : Label) : containsWord r [i,j,k] = true ↔
      Boundless.Curated.CS_E_DB_0052.hasWalk (l.map F) ds (tag i) (tag j) (tag k) := by
    have edge (lab : Label) (x y : Fin n) : E r lab x y ↔
        Boundless.Curated.CS_E_DB_0052.survives (l.map F) ds ⟨x,tag lab,y⟩ := by
      rw [mem_edge, hm]
      exact and_congr (memF _ _).symm Iff.rfl
    rw [triple]
    simp only [edge, Boundless.Curated.CS_E_DB_0052.hasWalk]
  rw [← Bool.not_eq_true, query, Bool.or_eq_true, ht, ht]
  rfl

theorem sameDecision (l : Database n) (k : Nat) :
    Boundless.Curated.CS_E_DB_0052.withinBudget (l.map F) k ↔ budget l k = true := by
  rw [budget_iff]
  let d := normalize l
  have hD (e : Fact n) : e ∈ d ↔ e ∈ l := List.mem_eraseDups
  have nd : d.Nodup := normND l
  constructor
  · rintro ⟨ds,_,_,hk,hs⟩
    let p : Fact n → Bool := fun e => decide (F e ∉ ds)
    let r := d.filter p
    have hm (e : Fact n) : e ∈ r ↔ e ∈ l ∧ F e ∉ ds := by
      simp only [r, List.mem_filter, p, hD, decide_eq_true_eq]
    have hsafe := (safe l r ds hm).mpr hs
    have hsub : (d.filter fun e => !(p e)).map F ⊆ ds := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
      simpa [p] using (List.mem_filter.mp he).2
    have hle := (mappedND (nd.sublist List.filter_sublist)).length_le_of_subset hsub
    rw [List.length_map] at hle
    let s := fromSafe r
    have hs' : r.filter (keep s) = r := retain r hsafe
    have sub : r.Sublist d := List.filter_sublist
    have hlen := (sub.filter (keep s)).length_le
    rw [hs'] at hlen
    have hc := (capacity_spec s d).1
    have hcnt : r.length + (d.filter fun e => !(p e)).length = d.length := count d p
    refine ⟨canon s, ?_⟩
    change capacity (canon s) d ≤ k
    omega
  · rintro ⟨s,hc⟩
    let r := d.filter (keep s)
    let gone := d.filter fun e => !(keep s e)
    have hm (e : Fact n) : e ∈ r ↔ e ∈ l ∧ F e ∉ gone.map F := by
      rw [memF]
      simp only [r, gone, List.mem_filter, hD]
      cases h : keep s e <;> simp <;> grind
    refine ⟨gone.map F, mappedND (nd.sublist List.filter_sublist), ?_, ?_,
      (safe l r _ hm).mp (cut_safe s d)⟩
    · intro z hz
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
      exact (memF e l).mpr ((hD e).mp (List.mem_filter.mp he).1)
    · rw [List.length_map]
      have hcnt : (d.filter (keep s)).length + gone.length = d.length := count d (keep s)
      have hw := capacity_spec s d
      change capacity s d ≤ k at hc
      omega

end DBSpecAudit


namespace DBInputAudit
open Reserve.W22DB.RPQResilience Even104DB DBSpecAudit
variable {n : Nat}

def revLabel : Boundless.Curated.CS_E_DB_0052.Label → Label
  | .a => .a
  | .b => .b
  | .c => .c
  | .d => .d

def G (e : Boundless.Curated.CS_E_DB_0052.Fact n) : Fact n :=
  ⟨e.src, revLabel e.label, e.dst⟩

theorem fromNew (db : Boundless.Curated.CS_E_DB_0052.Database n) :
    (db.map G).map F = db := by
  induction db with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons, List.map_cons, ih]
    obtain ⟨_, tag', _⟩ := e
    cases tag' <;> rfl

theorem fromOld (db : Database n) : (db.map F).map G = db := by
  induction db with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons, List.map_cons, ih]
    obtain ⟨_, tag', _⟩ := e
    cases tag' <;> rfl

theorem allInputs (db : Boundless.Curated.CS_E_DB_0052.Database n) (k : Nat) :
    Boundless.Curated.CS_E_DB_0052.withinBudget db k ↔
      ∃ s : Cut n, capacity s (normalize (db.map G)) ≤ k := by
  have h := (sameDecision (db.map G) k).trans (budget_iff (db.map G) k)
  rw [fromNew] at h
  exact h

theorem sameTarget :
    Boundless.Curated.CS_E_DB_0052.OpenProblem ↔
      ∃ (q : Nat) (m : Boundless.Curated.CS_E_DB_0052.Machine q) (c d : Nat),
        ∀ (n : Nat) (db : Boundless.Curated.CS_E_DB_0052.Database n) (k : Nat),
          let input := Boundless.Curated.CS_E_DB_0052.encode db k
          ∃ answer : Bool,
            Boundless.Curated.CS_E_DB_0052.run m (c * (input.length + 1) ^ d)
              m.start [] input = some answer ∧
            (answer = true ↔ ∃ s : Cut n, capacity s (normalize (db.map G)) ≤ k) := by
  unfold Boundless.Curated.CS_E_DB_0052.OpenProblem
  simp only [allInputs]

end DBInputAudit


namespace DBSizeAudit
open Even104DB DBInputAudit Reserve.W22DB.RPQResilience
variable {n : Nat}

deriving instance DecidableEq for Node

theorem dedup (d : Database n) : (normalize d).length ≤ d.length := by
  suffices ∀ acc : Database n,
      (List.eraseDupsBy.loop (fun x y => x == y) d acc).length ≤
        d.length + acc.length from this []
  induction d with
  | nil =>
    intro acc
    rw [List.eraseDupsBy.loop.eq_1, List.length_reverse, List.length_nil, Nat.zero_add]
    exact Nat.le_refl _
  | cons e d ih =>
    intro acc
    rw [List.eraseDupsBy.loop.eq_2, List.length_cons]
    have h := ih acc
    have h' := ih (e :: acc)
    rw [List.length_cons] at h'
    split <;> omega

def endpoints (a : List (Arc n)) : List (Node n) :=
  a.map Prod.fst ++ a.map Prod.snd

def shore (w : List (Node n)) : Cut n where
  X x := decide (Node.left x ∈ w)
  Z z := decide (Node.right z ∈ w)
  Y y := decide (Node.middle y ∈ w)
  aux y := decide (Node.aux y ∈ w)

theorem agree (s : Cut n) (p : List (Node n)) (v : Node n) (hv : v ∈ p) :
    side (shore (p.filter (side s))) v = side s v := by
  cases v <;> simp [side, shore, List.mem_filter, hv]

theorem project (s : Cut n) (d : Database n) :
    capacity (shore ((endpoints (d.flatMap arcs)).filter (side s))) d =
      capacity s d := by
  unfold capacity
  apply congrArg List.length
  apply List.filter_congr
  intro a ha
  have h₁ : a.1 ∈ endpoints (d.flatMap arcs) :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) ha)
  have h₂ : a.2 ∈ endpoints (d.flatMap arcs) :=
    List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) ha)
  unfold crosses
  rw [agree s _ _ h₁, agree s _ _ h₂]

theorem compressed (db : Boundless.Curated.CS_E_DB_0052.Database n) (k : Nat) :
    let d := normalize (db.map G)
    let a := d.flatMap arcs
    Boundless.Curated.CS_E_DB_0052.withinBudget db k ↔
      ∃ w : List (Node n), w.Sublist (endpoints a) ∧
        capacity (shore w) d ≤ min k a.length := by
  dsimp only
  rw [allInputs]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨(endpoints ((normalize (db.map G)).flatMap arcs)).filter (side s),
      List.filter_sublist, ?_⟩
    rw [project]
    exact Nat.le_min.mpr ⟨hs, List.length_filter_le _ _⟩
  · rintro ⟨w,_,hw⟩
    exact ⟨shore w, Nat.le_trans hw (Nat.min_le_left _ _)⟩

open Boundless.Curated.CS_E_DB_0052 in
theorem sizes (db : Boundless.Curated.CS_E_DB_0052.Database n) (k : Nat) :
    let a := (normalize (db.map G)).flatMap arcs
    let L := (Boundless.Curated.CS_E_DB_0052.encode db k).length
    3 * db.length + 2 ≤ L ∧ a.length ≤ 2 * db.length ∧
      (endpoints a).length + 2 ≤ 4 * db.length + 2 ∧
      min k a.length ≤ L := by
  have hr : 3 * db.length ≤ (db.flatMap encodeFact).length := by
    induction db with
    | nil => simp
    | cons e t ih =>
      have he : 3 ≤ (encodeFact e).length := by
        simp only [encodeFact, field, List.length_append, List.length_cons,
          List.length_nil, List.length_map]
        omega
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  have hd := dedup (db.map G)
  rw [List.length_map] at hd
  have ha := network_size (normalize (db.map G))
  have hf (x : Nat) : 1 ≤ (field x).length := by
    simp [field]
  have hn := hf n
  have hk := hf k
  simp only [Boundless.Curated.CS_E_DB_0052.encode, endpoints, List.length_append,
    List.length_map]
  omega

end DBSizeAudit


namespace DBFlow
open Even104DB DBSizeAudit DBInputAudit Reserve.W22DB.RPQResilience
variable {n : Nat}

def cost (s : Cut n) (a : List (Arc n)) := (a.filter (crosses s)).length

def front (w : List (Node n)) (e : Arc n) : Bool :=
  decide (e.1 ∈ w) && !(decide (e.2 ∈ w))

def grow : Nat → List (Node n) → List (Arc n) → Option (Node n × List (Arc n))
  | 0, _, _ => none
  | fuel+1, w, a =>
    if Node.sink ∈ w then some (.sink, a)
    else match a.find? (front w) with
      | none => none
      | some (u,v) =>
        match grow fuel (v :: w) (a.erase (u,v)) with
        | none => none
        | some (x,b) =>
          if x = v then some (u, (v,u) :: b)
          else some (x, (u,v) :: b)

def Good (w : List (Node n)) (a : List (Arc n)) :
    Option (Node n × List (Arc n)) → Prop
  | none => ∃ s : Cut n, cost s a = 0 ∧ ∀ x ∈ w, side s x = true
  | some (x,b) => x ∈ w ∧ b.length = a.length ∧
      ∀ s : Cut n, cost s a = cost s b + (side s x).toNat

theorem stay (s : Cut n) (e : Arc n) (b : List (Arc n)) :
    cost s (e :: b) = cost s b + (crosses s e).toNat := by
  unfold cost
  cases h : crosses s e <;> simp [h]

theorem turn (s : Cut n) (u v : Node n) :
    (crosses s (u,v)).toNat + (side s v).toNat =
    (crosses s (v,u)).toNat + (side s u).toNat := by
  unfold crosses
  cases hu : side s u <;> cases hv : side s v <;> rfl

theorem closed (w : List (Node n)) (a : List (Arc n))
    (hs : Node.source ∈ w) (ht : Node.sink ∉ w)
    (h : a.find? (front w) = none) : Good w a none := by
  have eq (x : Node n) : side (shore w) x = decide (x ∈ w) := by
    cases x <;> simp [side,shore,hs,ht]
  refine ⟨shore w, ?_, fun x hx => by simp [eq,hx]⟩
  have hz : a.filter (crosses (shore w)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simpa only [crosses, eq, front] using List.find?_eq_none.mp h e he
  simp [cost,hz]

theorem grow_ok (fuel : Nat) (w : List (Node n)) (a : List (Arc n))
    (hs : Node.source ∈ w) (hlt : a.length < fuel) : Good w a (grow fuel w a) := by
  induction fuel generalizing w a with
  | zero => omega
  | succ f ih =>
    rw [grow]
    by_cases ht : Node.sink ∈ w
    · rw [ite_eq_left ht]
      exact ⟨ht, rfl, fun s => by simp [side]⟩
    rw [ite_eq_right ht]
    cases he : a.find? (front w) with
    | none => exact closed w a hs ht he
    | some e =>
      obtain ⟨u,v⟩ := e
      have hu : u ∈ w := by
        have h := List.find?_some he
        simp [front] at h
        exact h.1
      have perm := List.perm_cons_erase (List.mem_of_find?_eq_some he)
      have len := perm.length_eq
      rw [List.length_cons] at len
      have hc (s : Cut n) :
          cost s a = cost s (a.erase (u,v)) + (crosses s (u,v)).toNat :=
        (List.Perm.length_eq (perm.filter (crosses s))).trans (stay s (u,v) _)
      have h := ih (v :: w) (a.erase (u,v)) (by simp [hs]) (by omega)
      dsimp only
      cases hr : grow f (v :: w) (a.erase (u,v)) with
      | none =>
        rw [hr] at h
        obtain ⟨s, hz, all⟩ := h
        refine ⟨s, ?_, fun x hx => all x (List.mem_cons_of_mem _ hx)⟩
        have hv := all v (by simp)
        simp [hc s, hz, crosses, hv]
      | some p =>
        obtain ⟨x,b⟩ := p
        rw [hr] at h
        obtain ⟨hx, hb, all⟩ := h
        by_cases hxv : x = v
        · subst x
          simp only [↓reduceIte, Good, List.length_cons]
          refine ⟨hu, by omega, fun s => ?_⟩
          rw [hc s, stay, all]
          have := turn s u v
          omega
        · simp only [ite_eq_right hxv, Good, List.length_cons]
          refine ⟨(List.mem_cons.mp hx).resolve_left hxv, by omega, fun s => ?_⟩
          rw [hc s, stay, all]
          omega

def augment : Nat → List (Arc n) → Nat
  | 0, _ => 0
  | fuel+1, a =>
    match grow (a.length+1) [.source] a with
    | none => 0
    | some (_,b) => augment fuel b + 1

theorem optimal (fuel : Nat) (a : List (Arc n))
    (bound : ∃ s : Cut n, cost s a < fuel) :
    (∃ s : Cut n, cost s a = augment fuel a) ∧
    (∀ s : Cut n, augment fuel a ≤ cost s a) := by
  induction fuel generalizing a with
  | zero =>
    obtain ⟨_,h⟩ := bound
    omega
  | succ f ih =>
    have h := grow_ok (a.length+1) [.source] a (by simp) (by omega)
    rw [augment]
    cases he : grow (a.length+1) [.source] a with
    | none =>
      rw [he] at h
      obtain ⟨s,hz,_⟩ := h
      exact ⟨⟨s,hz⟩, fun _ => Nat.zero_le _⟩
    | some p =>
      obtain ⟨x,b⟩ := p
      rw [he] at h
      obtain ⟨hx,_,all⟩ := h
      simp only [List.mem_singleton] at hx
      subst x
      have step (s : Cut n) : cost s a = cost s b + 1 := all s
      obtain ⟨s,hs⟩ := bound
      rw [step] at hs
      obtain ⟨⟨t,ht⟩,low⟩ := ih b ⟨s,by omega⟩
      dsimp only
      exact ⟨⟨t,by rw [step,ht]⟩, fun u => by rw [step]; exact Nat.succ_le_succ (low u)⟩

def value (a : List (Arc n)) := augment (a.length+1) a

theorem value_iff (a : List (Arc n)) (k : Nat) :
    value a ≤ k ↔ ∃ s : Cut n, cost s a ≤ k := by
  have h : cost (shore []) a ≤ a.length := List.length_filter_le _ _
  obtain ⟨⟨s,hs⟩,low⟩ := optimal (a.length+1) a ⟨shore [], Nat.lt_succ_of_le h⟩
  constructor
  · exact fun hk => ⟨s,by rw [hs]; exact hk⟩
  · rintro ⟨t,ht⟩
    exact Nat.le_trans (low t) ht

def answer (db : Boundless.Curated.CS_E_DB_0052.Database n) (k : Nat) : Bool :=
  decide (value ((normalize (db.map G)).flatMap arcs) ≤ k)

theorem answer_ok (db : Boundless.Curated.CS_E_DB_0052.Database n) (k : Nat) :
    answer db k = true ↔ Boundless.Curated.CS_E_DB_0052.withinBudget db k := by
  rw [answer, decide_eq_true_eq, value_iff, allInputs]
  rfl

theorem value_exact (db : Database n) :
    value ((normalize db).flatMap arcs) = resilience db := by
  apply Nat.le_antisymm
  · apply (value_iff _ _).mpr
    obtain ⟨s,hs⟩ := (resilience_is_min_cut db).1
    exact ⟨s,Nat.le_of_eq hs⟩
  · obtain ⟨s,hs⟩ := (value_iff ((normalize db).flatMap arcs) _).mp (Nat.le_refl _)
    exact Nat.le_trans ((resilience_is_min_cut db).2 s) hs

end DBFlow


namespace DBFields
open Boundless.Curated.CS_E_DB_0052

def bits (x : Nat) := (Nat.toDigits 2 x).map (fun c => c == '1')

def acc (z : Nat) (b : Bool) := 2*z + b.toNat

theorem digit (x : Nat) : acc (x / 2) ((x%2).digitChar == '1') = x := by
  have hd := Nat.div_add_mod x 2
  have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hm with h | h
  · rw [h]
    change 2 * (x/2) + 0 = x
    omega
  · rw [h]
    change 2 * (x/2) + 1 = x
    omega

theorem core (t x : Nat) (a : List Char) (h : x < t) :
    ((Nat.toDigitsCore 2 t x a).map (fun c => c == '1')).foldl acc 0 =
      (a.map (fun c => c == '1')).foldl acc x := by
  induction t generalizing x a with
  | zero => omega
  | succ t ih =>
    simp only [Nat.toDigitsCore.eq_2]
    split
    · rename_i hz
      rw [List.map_cons, List.foldl_cons]
      have hx := digit x
      rw [hz] at hx
      rw [hx]
    · rw [ih _ _ (by omega), List.map_cons, List.foldl_cons, digit]

theorem decode (x : Nat) : (bits x).foldl acc 0 = x :=
  core (x+1) x [] (by omega)

theorem inject (x y : Nat) : bits x = bits y ↔ x = y := by
  constructor
  · intro h
    exact (decode x).symm.trans ((congrArg (fun l : List Bool => l.foldl acc 0) h).trans (decode y))
  · exact congrArg bits

def word (xs : List Bool) : Stack := xs.map Symbol.bit ++ [.sep]

theorem field_eq (x : Nat) : field x = word (bits x) := by
  simp [field, word, bits, Function.comp_def]

variable {q : Nat}

def liftAct : Action q → Action (q+1)
  | .halt b => .halt b
  | .move j a b => .move j.succ a b

abbrev Entry (q : Nat) := Option Symbol → Option Symbol → Action (q+1)

def prependState (m : Machine q) (p : Entry q) : Machine (q+1) where
  start := 0
  step i := Fin.cases (motive := fun _ => Entry q) p
    (fun j l r => liftAct (m.step j l r)) i

theorem embed (m : Machine q) (p : Entry q) (t : Nat) (i : Fin q) (l r : Stack) :
    run (prependState m p) t i.succ l r = run m t i l r := by
  induction t generalizing i l r with
  | zero => rfl
  | succ t ih =>
    rw [run, run]
    have hs : (prependState m p).step i.succ l.head? r.head? =
        liftAct (m.step i l.head? r.head?) := by simp [prependState]
    rw [hs]
    cases m.step i l.head? r.head? with
    | halt b => rfl
    | move j a b => exact ih j _ _

def sweepStep (dest : Fin q) : Entry q
  | _, some (.bit b) => .move 0 (.push (.bit b)) .pop
  | _, some .sep => .move dest.succ (.push .sep) .pop
  | _, _ => .halt false

def scan (m : Machine q) := prependState m (sweepStep m.start)

theorem sweep (m : Machine q) (t : Nat) (xs : List Bool) (l r : Stack) :
    run (scan m) ((word xs).length + t) (scan m).start l (word xs ++ r) =
    run m t m.start ((word xs).reverse ++ l) r := by
  induction xs generalizing l with
  | nil =>
    rw [show (word []).length = 1 from rfl, Nat.add_comm 1 t]
    rw [run]
    exact embed m (sweepStep m.start) t m.start (.sep :: l) r
  | cons b xs ih =>
    rw [show word (b :: xs) = .bit b :: word xs from rfl, List.length_cons,
        Nat.succ_add, List.reverse_cons, List.append_assoc, List.cons_append, run]
    exact ih (.bit b :: l)

theorem scanField (m : Machine q) (t x : Nat) (l r : Stack) :
    run (scan m) ((field x).length + t) (scan m).start l (field x ++ r) =
      run m t m.start ((field x).reverse ++ l) r := by
  rw [field_eq]
  exact sweep m t _ _ _

theorem header (m : Machine q) (t n k : Nat) (db : Database n) :
    run (scan (scan m)) ((field n ++ field k).length + t)
      (scan (scan m)).start [] (encode db k) =
    run m t m.start (field n ++ field k).reverse (db.flatMap encodeFact) := by
  rw [encode, List.append_assoc, List.length_append, Nat.add_assoc (field n).length (field k).length t, scanField,
    scanField, List.append_nil, List.reverse_append]

def phase (q : Nat) (ok : Bool) : Fin (q+2) :=
  if ok then 0 else (0 : Fin (q+1)).succ

def pairStep (yes no : Fin q) (ok : Bool) : Entry (q+1)
  | some (.sep), some (.sep) => .move (if ok then yes else no).succ.succ .pop .pop
  | some (.bit a), some (.bit b) =>
      .move (phase q (ok && (a == b))) .pop .pop
  | some (.bit _), some .sep => .move (phase q false) .pop .stay
  | some .sep, some (.bit _) => .move (phase q false) .stay .pop
  | _, _ => .halt false

def lose (no : Fin q) : Entry q
  | some .sep, some .sep => .move no.succ .pop .pop
  | some (.bit _), some (.bit _) => .move 0 .pop .pop
  | some (.bit _), some .sep => .move 0 .pop .stay
  | some .sep, some (.bit _) => .move 0 .stay .pop
  | _, _ => .halt false

def compareM (m : Machine q) (yes no : Fin q) : Machine (q+2) :=
  prependState (prependState m (lose no)) (pairStep yes no true)

variable (m : Machine q) (yes no : Fin q)

theorem phase_step (ok : Bool) (u v : Symbol) :
    (compareM m yes no).step (phase q ok) (some u) (some v) =
    pairStep yes no ok (some u) (some v) := by
  cases ok <;> cases u <;> cases v <;>
    rfl

theorem back (t : Nat) (i : Fin q) (l r : Stack) :
    run (compareM m yes no) t i.succ.succ l r = run m t i l r := by
  unfold compareM
  rw [embed, embed]

theorem pairRun (t : Nat) (l r : Stack) (xs ys : List Bool) (ok : Bool) :
    run (compareM m yes no) ((max xs.length ys.length + 1) + t)
      (phase q ok) (word xs ++ l) (word ys ++ r) =
    run m t (if ok && decide (xs = ys) then yes else no) l r := by
  induction xs generalizing ys ok with
  | nil =>
    induction ys generalizing ok with
    | nil =>
      rw [show max ([] : List Bool).length ([] : List Bool).length + 1 + t =
        t+1 by simp [Nat.add_comm 1 t]]
      simp only [word, List.map_nil, List.nil_append, List.cons_append]
      rw [run]
      simp only [
        List.head?_cons, phase_step, pairStep, editStack, List.tail_cons,
        decide_true, Bool.and_true]
      exact back m yes no t _ l r
    | cons b ys ih =>
      simp only [List.length_nil, List.length_cons, Nat.zero_max, Nat.succ_add,
        word, List.map_nil, List.map_cons, List.nil_append, List.cons_append]
      rw [run]
      simp only [
        List.head?_cons, phase_step, pairStep, editStack, List.tail_cons]
      simpa [word, Nat.succ_add] using ih false
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [List.length_nil, List.length_cons, Nat.max_zero, Nat.succ_add,
        word, List.map_nil, List.map_cons, List.nil_append, List.cons_append]
      rw [run]
      simp only [
        List.head?_cons, phase_step, pairStep, editStack, List.tail_cons]
      simpa [word, Nat.succ_add] using ih [] false
    | cons b ys =>
      simp only [List.length_cons, Nat.succ_max_succ, Nat.succ_add,
        word, List.map_cons, List.cons_append]
      rw [run]
      simp only [List.head?_cons,
        phase_step, pairStep, editStack, List.tail_cons]
      simpa [word, Bool.and_assoc, Nat.succ_add] using ih ys (ok && (a == b))

theorem compareFields (t x y : Nat) (l r : Stack) :
    run (compareM m yes no) (max (field x).length (field y).length + t)
      (compareM m yes no).start (field x ++ l) (field y ++ r) =
    run m t (if x = y then yes else no) l r := by
  have h := pairRun m yes no t l r (bits x) (bits y) true
  rw [field_eq, field_eq]
  simpa [word, Nat.succ_max_succ, inject, phase, compareM, prependState] using h

end DBFields


namespace DBFields
open Boundless.Curated.CS_E_DB_0052

theorem moreFuel {q : Nat} (m : Machine q) {t u : Nat} {i : Fin q} {l r : Stack}
    {b : Bool} (h : run m t i l r = some b) (le : t ≤ u) :
    run m u i l r = some b := by
  induction t generalizing u i l r with
  | zero => simp [run] at h
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      rw [run] at h ⊢
      cases he : m.step i l.head? r.head? with
      | halt a =>
        rw [he] at h
        exact h
      | move j el er =>
        rw [he] at h
        exact ih (i := j) (l := editStack l el) (r := editStack r er)
          (u := u) h (Nat.le_of_succ_le_succ le)

theorem budget (H L c d : Nat) (le : H ≤ L) :
    H + c * (L+1)^d ≤ (c+1) * (L+1)^(d+1) := by
  have h : L+1 ≤ (L+1)^(d+1) := by
    simpa using Nat.pow_le_pow_right (n := L+1) (i := 1) (j := d+1)
      (by omega) (by omega)
  have h' := Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (n := L+1) (i := d) (j := d+1) (by omega) (by omega))
  rw [Nat.succ_mul]
  omega

def Body {q : Nat} (m : Machine q) (c d : Nat) : Prop :=
  ∀ (n : Nat) (db : Database n) (k : Nat),
    run m (c * ((encode db k).length + 1)^d) m.start
      (field n ++ field k).reverse (db.flatMap encodeFact) = some (DBFlow.answer db k)

theorem withHeader {q : Nat} (m : Machine q) (c d : Nat) (h : Body m c d) :
    OpenProblem := by
  refine ⟨q+2, scan (scan m), c+1, d+1, ?_⟩
  intro n db k
  refine ⟨DBFlow.answer db k, ?_, DBFlow.answer_ok db k⟩
  have hh : (field n ++ field k).length ≤ (encode db k).length := by
    rw [encode, List.length_append (as := field n ++ field k)]
    exact Nat.le_add_right _ _
  apply moreFuel _ _ (budget _ _ c d hh)
  rw [header]
  exact h n db k

end DBFields

namespace DBCopy
open Boundless.Curated.CS_E_DB_0052 DBFields
inductive Phase where
  | mark | out | take | cap | put | close | home | ret | lid | save | flag
  deriving DecidableEq
inductive C where
  | beginCopy | read (h : Bool) | unpack | give
  | hold (p : Phase) (h : Bool) (s : Symbol)
  deriving DecidableEq

def phases : List Phase :=
  [.mark,.out,.take,.cap,.put,.close,.home,.ret,.lid,.save,.flag]
def chars : List Symbol :=
  [.sep,.bit false,.bit true,.tag .a,.tag .b,.tag .c,.tag .d]
def table : List C :=
  [.beginCopy,.read false,.read true,.unpack,.give] ++
  phases.flatMap fun p => [false,true].flatMap fun h => chars.map (C.hold p h)
theorem complete (x : C) : x ∈ table := by
  cases x with
  | beginCopy | unpack | give => simp [table]
  | read h => cases h <;> simp [table]
  | hold p h s =>
    refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p, ?_,
      List.mem_flatMap.mpr ⟨h,?_,List.mem_map.mpr ⟨s,?_,rfl⟩⟩⟩))
    · cases p <;> decide
    · cases h <;> decide
    · cases s with
      | sep => decide
      | bit b => cases b <;> decide
      | tag lab => cases lab <;> decide

def advance (h : Bool) : Symbol → C
  | .sep => if h then .unpack else .read true
  | _ => .read h

abbrev Op := Option C × Edit × Edit
def step : C → Option Symbol → Option Symbol → Op
  | .beginCopy, _, _ => (some (.read false),.push .sep,.stay)
  | .read h, _, some s => (some (.hold .mark h s),.stay,.pop)
  | .hold .mark h s, _, _ => (some (.hold .out h s),.stay,.push .sep)
  | .hold .out h s, some (.bit _), _ => (some (.hold .take h s),.pop,.stay)
  | .hold .take h s, some u, _ => (some (.hold .cap h s),.pop,.push u)
  | .hold .cap h s, _, _ => (some (.hold .out h s),.stay,.push (.bit true))
  | .hold .out h s, some .sep, _ => (some (.hold .put h s),.pop,.stay)
  | .hold .put h s, _, _ => (some (.hold .close h s),.push s,.stay)
  | .hold .close h s, _, _ => (some (.hold .home h s),.push .sep,.stay)
  | .hold .home h s, _, some (.bit _) => (some (.hold .ret h s),.stay,.pop)
  | .hold .ret h s, _, some u => (some (.hold .lid h s),.push u,.pop)
  | .hold .lid h s, _, _ => (some (.hold .home h s),.push (.bit true),.stay)
  | .hold .home h s, _, some .sep => (some (.hold .save h s),.stay,.pop)
  | .hold .save h s, _, _ => (some (.hold .flag h s),.push s,.stay)
  | .hold .flag h s, _, _ => (some (advance h s),.push (.bit true),.stay)
  | .unpack, some (.bit _), _ => (some .give,.pop,.stay)
  | .give, some u, _ => (some .unpack,.pop,.push u)
  | .unpack, some .sep, _ => (none,.pop,.stay)
  | _, _, _ => (none,.stay,.stay)

abbrev count := table.length
def index (x : C) : Fin count :=
  ⟨table.idxOf x, List.idxOf_lt_length_iff.mpr (complete x)⟩

variable {q : Nat} (m : Machine q)
def target : Option C → Fin (count + q)
  | none => Fin.natAdd count m.start
  | some x => Fin.castAdd q (index x)

def shift : Action q → Action (count + q)
  | .halt b => .halt b
  | .move i a b => .move (Fin.natAdd count i) a b

def machine : Machine (count + q) where
  start := target m (some .beginCopy)
  step i := Fin.addCases (motive := fun _ => Option Symbol → Option Symbol → Action (count + q))
    (fun j l r => let w := step (table.get j) l r
                  .move (target m w.1) w.2.1 w.2.2)
    (fun j l r => shift (m.step j l r)) i

theorem embedded (t : Nat) (i : Fin q) (l r : Stack) :
    run (machine m) t (Fin.natAdd count i) l r = run m t i l r := by
  induction t generalizing i l r with
  | zero => rfl
  | succ t ih =>
    rw [run,run]
    have h : (machine m).step (Fin.natAdd count i) l.head? r.head? =
        shift (m.step i l.head? r.head?) := by simp only [machine,Fin.addCases_right]
    rw [h]
    cases m.step i l.head? r.head? with
    | halt b => rfl
    | move j a b => exact ih j _ _

def go (t : Nat) (x : C) (l r : Stack) :=
  run (machine m) t (target m (some x)) l r

theorem atStep (x : C) (l r : Stack) :
    (machine m).step (target m (some x)) l.head? r.head? =
      let w := step x l.head? r.head?
      Action.move (target m w.1) w.2.1 w.2.2 := by
  simp only [target, machine, Fin.addCases_left,index,List.get_eq_getElem,List.getElem_idxOf]

theorem tick (t : Nat) (x : C) (l r : Stack) :
    go m (t+1) x l r =
      let w := step x l.head? r.head?
      run (machine m) t (target m w.1) (editStack l w.2.1) (editStack r w.2.2) := by
  unfold go
  rw [run,atStep]

theorem hop (t : Nat) (x y : C) (l r : Stack) (a b : Edit)
    (he : step x l.head? r.head? = (some y,a,b)) :
    go m (t+1) x l r = go m t y (editStack l a) (editStack r b) := by
  rw [tick,he]
  rfl

def pack : Stack → Stack
  | [] => []
  | u :: us => .bit true :: u :: pack us

theorem packCat (p z : Stack) : pack (p ++ z) = pack p ++ pack z := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append,pack,ih]

theorem send (h : Bool) (s : Symbol) (p l r : Stack) (t : Nat) :
    go m (3*p.length+t) (.hold .out h s) (pack p ++ l) r =
    go m t (.hold .out h s) l (pack p.reverse ++ r) := by
  induction p generalizing r with
  | nil => simp [pack]
  | cons u p ih =>
    rw [List.length_cons,show 3*(p.length+1)+t = 3*p.length+t+1+1+1 by omega,
      List.reverse_cons,packCat,List.append_assoc]
    simp only [pack,List.cons_append,List.nil_append]
    rw [hop _ _ _ (.hold .take h s) _ _ .pop .stay rfl,
        hop _ _ _ (.hold .cap h s) _ _ .pop (.push u) rfl,
        hop _ _ _ (.hold .out h s) _ _ .stay (.push (.bit true)) rfl]
    exact ih (.bit true :: u :: r)

theorem receive (h : Bool) (s : Symbol) (p l r : Stack) (t : Nat) :
    go m (3*p.length+t) (.hold .home h s) l (pack p ++ r) =
    go m t (.hold .home h s) (pack p.reverse ++ l) r := by
  induction p generalizing l with
  | nil => simp [pack]
  | cons u p ih =>
    rw [List.length_cons,show 3*(p.length+1)+t = 3*p.length+t+1+1+1 by omega,
      List.reverse_cons,packCat,List.append_assoc]
    simp only [pack,List.cons_append,List.nil_append]
    rw [hop _ _ _ (.hold .ret h s) _ _ .stay .pop rfl,
        hop _ _ _ (.hold .lid h s) _ _ (.push u) .pop rfl,
        hop _ _ _ (.hold .home h s) _ _ (.push (.bit true)) .stay rfl]
    exact ih (.bit true :: u :: l)

def data (p l : Stack) : Stack := pack p ++ .sep :: (p ++ l)

theorem one (h : Bool) (s : Symbol) (p l r : Stack) (t : Nat) :
    go m (6*p.length+8+t) (.read h) (data p l) (s :: r) =
    go m t (advance h s) (data (s :: p) l) r := by
  rw [show 6*p.length+8+t =
    3*p.length+(3*p.length+(t+1+1+1)+1+1+1)+1+1 by omega,
    hop _ _ _ (.hold .mark h s) _ _ .stay .pop rfl,
    hop _ _ _ (.hold .out h s) _ _ .stay (.push .sep) rfl]
  simp only [editStack,List.tail_cons,data]
  rw [send,
    hop _ _ _ (.hold .put h s) _ _ .pop .stay rfl,
    hop _ _ _ (.hold .close h s) _ _ (.push s) .stay rfl,
    hop _ _ _ (.hold .home h s) _ _ (.push .sep) .stay rfl,
    show 3*p.length+(t+1+1+1) = 3*p.reverse.length+(t+1+1+1) by rw [List.length_reverse]]
  simp only [editStack,List.tail_cons]
  rw [receive,List.reverse_reverse,
    hop _ _ _ (.hold .save h s) _ _ .stay .pop rfl,
    hop _ _ _ (.hold .flag h s) _ _ (.push s) .stay rfl,
    hop _ _ _ (advance h s) _ _ (.push (.bit true)) .stay rfl]
  rfl

theorem release (p l r : Stack) (t : Nat) :
    go m (2*p.length+(t+1)) .unpack (pack p ++ .sep :: l) r =
    run m t m.start l (p.reverse ++ r) := by
  induction p generalizing r with
  | nil =>
    simp only [pack,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add,List.reverse_nil]
    rw [tick]
    exact embedded m t m.start l r
  | cons u p ih =>
    rw [List.length_cons,show 2*(p.length+1)+(t+1) = 2*p.length+(t+1)+1+1 by omega,
      List.reverse_cons,List.append_assoc,List.cons_append,
      hop _ _ _ .give _ _ .pop .stay rfl, hop _ _ _ .unpack _ _ .pop (.push u) rfl]
    exact ih (u :: r)

def price (i : Nat) := 3*i*i + 5*i
theorem priceNext (i : Nat) : price (i+1) = price i + (6*i+8) := by
  simp only [price,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem priceInc (i j : Nat) : price i ≤ price (i+j) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j hj =>
    rw [Nat.add_succ,priceNext]
    omega

theorem walk (h : Bool) (z : Stack) (hz : Symbol.sep ∉ z)
    (p l r : Stack) (t : Nat) :
    go m (price (p.length+z.length) - price p.length + t) (.read h)
      (data p l) (z ++ r) =
    go m t (.read h) (data (z.reverse ++ p) l) r := by
  induction z generalizing p with
  | nil => simp
  | cons u z ih =>
    have hu : u ≠ .sep := fun e => hz (List.mem_cons.mpr (.inl e.symm))
    have ha : advance h u = .read h := by
      cases u with
      | sep => contradiction
      | bit | tag => rfl
    have tm : price (p.length + (u :: z).length) - price p.length + t =
        6*p.length+8+(price ((u :: p).length+z.length) - price (u :: p).length + t) := by
      have hv := priceInc (p.length+1) z.length
      rw [List.length_cons,List.length_cons,
        show p.length+(z.length+1)=p.length+1+z.length by omega,priceNext p.length]
      rw [priceNext] at hv
      omega
    rw [tm,List.cons_append,one,ha,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ih (fun a => hz (List.mem_cons.mpr (.inr a))) (u :: p)

theorem fieldRun (h : Bool) (x : Nat) (p l r : Stack) (t : Nat) :
    go m (price (p.length+(field x).length) - price p.length + t) (.read h)
      (data p l) (field x ++ r) =
    go m t (advance h .sep) (data ((field x).reverse ++ p) l) r := by
  let z := (bits x).map Symbol.bit
  have hf : field x = z ++ [.sep] := field_eq x
  have hz : Symbol.sep ∉ z := by simp [z]
  have tm : price (p.length+(field x).length) - price p.length + t =
      price (p.length+z.length) - price p.length + (6*(z.reverse ++ p).length+8+t) := by
    rw [hf,List.length_append,List.length_append,List.length_reverse,
      show p.length+(z.length+[Symbol.sep].length) = p.length+z.length+1 by simp [Nat.add_assoc],
      priceNext]
    have := priceInc p.length z.length
    omega
  rw [tm,hf,List.append_assoc,List.cons_append,List.nil_append,walk _ _ _ hz,
      one,List.reverse_append,List.append_assoc]
  rfl

theorem recordRun {n : Nat} (e : Fact n) (l r : Stack) (t : Nat) :
    go m (price (encodeFact e).length + t) (.read false)
       (data [] l) (encodeFact e ++ r) =
    go m t .unpack (data (encodeFact e).reverse l) r := by
  let a := field e.src.val
  let b := field e.dst.val
  let prev := Symbol.tag e.label :: a.reverse
  have hp : price 0 = 0 := rfl
  have tm : price (encodeFact e).length + t =
      price (([] : Stack).length + a.length) - price ([] : Stack).length +
      (6*a.reverse.length + 8 + (price (prev.length+b.length) - price prev.length + t)) := by
    have hh : (encodeFact e).length = prev.length+b.length := by
      simp only [encodeFact,prev,a,b,List.length_append,List.length_cons,List.length_nil,
        List.length_reverse]
    have hv := priceInc prev.length b.length
    rw [hh,List.length_nil,Nat.zero_add,hp,List.length_reverse]
    have hx : price prev.length = price a.length + (6*a.length+8) := by
      rw [show prev.length = a.length+1 by simp [prev],priceNext]
    omega
  rw [tm]
  unfold prev a b encodeFact
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.reverse_append,
    List.reverse_cons]
  rw [fieldRun,List.append_nil]
  rw [show advance false .sep = .read true from rfl,one,
      show advance true (.tag e.label) = .read true from rfl,fieldRun]
  rfl

def cost (n : Nat) := 3*n*n + 7*n + 2
theorem copyRun {n : Nat} (e : Fact n) (l r : Stack) (t : Nat) :
    run (machine m) (cost (encodeFact e).length + t) (machine m).start l (encodeFact e ++ r) =
    run m t m.start ((encodeFact e).reverse ++ l) (encodeFact e ++ r) := by
  have tm : cost (encodeFact e).length + t =
      price (encodeFact e).length + (2*(encodeFact e).reverse.length + (t+1)) + 1 := by
    rw [List.length_reverse]
    unfold cost price
    omega
  rw [tm]
  change go m _ .beginCopy _ _ = _
  rw [hop _ _ _ (.read false) _ _ (.push .sep) .stay rfl]
  refine (recordRun m e l r (2*(encodeFact e).reverse.length + (t+1))).trans ?_
  unfold data
  rw [release,List.reverse_reverse]

end DBCopy

namespace DBVM
open Boundless.Curated.CS_E_DB_0052
open DBCopy (pack packCat chars)

inductive Command (q : Nat) where
  | halt (b : Bool)
  | go (i : Fin q) (e : Edit)

structure Program (q m : Nat) where
  start : Fin q
  focus : Fin q → Fin (m+1)
  act : Fin q → Option Symbol → Command q

variable {q m : Nat} (p : Program q m)

inductive Runs : Nat → Fin q → List Stack → Bool → Prop where
  | stop (i : Fin q) (a : List Stack) (s : Stack) (z : List Stack) (b : Bool)
      (sel : a.length = (p.focus i).val) (h : p.act i s.head? = .halt b) :
      Runs 1 i (a ++ s :: z) b
  | step (i j : Fin q) (a : List Stack) (s : Stack) (z : List Stack) (b : Bool)
      (e : Edit) (t : Nat) (sel : a.length = (p.focus i).val)
      (h : p.act i s.head? = .go j e)
      (rest : Runs t j (a ++ editStack s e :: z) b) :
      Runs (t+1) i (a ++ s :: z) b

def tape : List Stack → Stack
  | [] => []
  | s :: z => pack s ++ .sep :: tape z

theorem cat (a z : List Stack) : tape (a ++ z) = tape a ++ tape z := by
  induction a with
  | nil => rfl
  | cons s a ih => simp only [List.cons_append,tape,ih,List.append_assoc]

inductive PC (q m : Nat) where
  | boot | mark | pad (k : Fin (m+1)) | turn | feed | flag
  | seek (i : Fin q) (k : Fin (m+1))
  | carry (i : Fin q) (k : Fin (m+1))
  | read (i : Fin q) | wrap (i : Fin q)
  | put (i : Fin q) (s : Symbol)
  | back (i : Fin q)
  deriving DecidableEq

def group (i : Fin q) (m : Nat) : List (PC q m) :=
  [.read i,.wrap i,.back i] ++ chars.map (PC.put i) ++
    (List.finRange (m+1)).flatMap fun k => [.seek i k,.carry i k]

def table (q m : Nat) : List (PC q m) :=
  [.boot,.mark,.turn,.feed,.flag] ++ (List.finRange (m+1)).map PC.pad ++
    (List.finRange q).flatMap (fun i => group i m)

theorem cover (x : PC q m) : x ∈ table q m := by
  have hg (i : Fin q) (y : PC q m) (hy : y ∈ group i m) : y ∈ table q m :=
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hy⟩))
  cases x with
  | boot | mark | turn | feed | flag => simp [table]
  | pad k => simp [table]
  | read i | wrap i | back i => apply hg i; simp [group]
  | put i s =>
    apply hg i
    refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨s,?_,rfl⟩))))
    cases s with
    | sep => decide
    | bit b => cases b <;> decide
    | tag lab => cases lab <;> decide
  | seek i k | carry i k =>
    apply hg i
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨k,List.mem_finRange k,by simp⟩))

abbrev states (q m : Nat) := (table q m).length
def idx (x : PC q m) : Fin (states q m) :=
  ⟨(table q m).idxOf x, List.idxOf_lt_length_iff.mpr (cover x)⟩

inductive Op (q m : Nat) where
  | halt (b : Bool)
  | go (x : PC q m) (l r : Edit)

def down (k : Fin (m+1)) : Fin (m+1) := ⟨k.val-1,by omega⟩

def emptyOp : Command q → Op q m
  | .halt b => .halt b
  | .go j (.push u) => .go (.wrap j) .stay (.push u)
  | .go j _ => .go (.back j) .stay .stay

def fullOp : Command q → Op q m
  | .halt b => .halt b
  | .go j .pop => .go (.back j) .stay .pop
  | .go j .stay => .go (.back j) .stay (.push (.bit true))
  | .go j (.push u) => .go (.put j u) .stay (.push (.bit true))

def micro : PC q m → Option Symbol → Option Symbol → Op q m
  | .boot, _, some s => .go .mark (.push s) .pop
  | .mark, _, _ => .go .boot (.push (.bit true)) .stay
  | .boot, _, none => .go (.pad (Fin.last m)) .stay (.push .sep)
  | .pad k, _, _ => if k.val = 0 then .go .turn .stay .stay
      else .go (.pad (down k)) .stay (.push .sep)
  | .turn, none, _ => .go (.seek p.start (p.focus p.start)) .stay .stay
  | .turn, some _, _ => .go .feed .pop .stay
  | .feed, some u, _ => .go .flag .pop (.push u)
  | .flag, _, _ => .go .turn .stay (.push (.bit true))
  | .seek i k, _, some .sep => if k.val = 0 then emptyOp (p.act i none)
      else .go (.seek i (down k)) (.push .sep) .pop
  | .seek i k, _, some (.bit _) => if k.val = 0 then .go (.read i) .stay .pop
      else .go (.carry i k) (.push (.bit true)) .pop
  | .carry i k, _, some u => .go (.seek i k) (.push u) .pop
  | .read i, _, some u => fullOp (p.act i (some u))
  | .put i u, _, _ => .go (.wrap i) .stay (.push u)
  | .wrap i, _, _ => .go (.back i) .stay (.push (.bit true))
  | .back i, none, _ => .go (.seek i (p.focus i)) .stay .stay
  | .back i, some u, _ => .go (.back i) .pop (.push u)
  | _, _, _ => .halt false

def emit : Op q m → Action (states q m)
  | .halt b => .halt b
  | .go x a b => .move (idx x) a b

def compile : Machine (states q m) where
  start := idx (.boot : PC q m)
  step i l r := emit (micro p ((table q m).get i) l r)

def exec (t : Nat) (x : PC q m) (l r : Stack) :=
  run (compile p) t (idx x) l r

theorem tick (t : Nat) (x : PC q m) (l r : Stack) :
    exec p (t+1) x l r =
      match micro p x l.head? r.head? with
      | .halt b => some b
      | .go y a b => exec p t y (editStack l a) (editStack r b) := by
  unfold exec
  rw [run]
  have h : (compile p).step (idx x) l.head? r.head? = emit (micro p x l.head? r.head?) := by
    simp only [compile,idx,List.get_eq_getElem,List.getElem_idxOf]
  rw [h]
  cases micro p x l.head? r.head? <;> rfl

theorem hop (t : Nat) (x y : PC q m) (l r : Stack) (a b : Edit)
    (he : micro p x l.head? r.head? = .go y a b) :
    exec p (t+1) x l r = exec p t y (editStack l a) (editStack r b) := by
  rw [tick,he]

theorem jump (i : Fin q) (k : Fin (m+1)) (hk : k.val ≠ 0)
    (s l r : Stack) (t : Nat) :
    exec p ((pack s).length+1+t) (.seek i k) l (pack s ++ .sep :: r) =
    exec p t (.seek i (down k)) ((pack s ++ [Symbol.sep]).reverse ++ l) r := by
  induction s generalizing l with
  | nil =>
    simp only [pack,List.nil_append,List.length_nil,Nat.zero_add,Nat.one_add]
    rw [tick]
    simp [micro,hk,editStack]
  | cons u s ih =>
    simp only [pack,List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc,
      List.nil_append]
    rw [show (pack s).length+1+1+1+t = (pack s).length+1+t+1+1 by omega,
      hop _ _ _ (.carry i k) _ _ (.push (.bit true)) .pop (by simp [micro,hk]),
      hop _ _ _ (.seek i k) _ _ (.push u) .pop rfl]
    exact ih (u :: .bit true :: l)

theorem travel (i : Fin q) (k : Fin (m+1)) (a : List Stack) (hk : a.length = k.val)
    (l r : Stack) (t : Nat) :
    exec p ((tape a).length+t) (.seek i k) l (tape a ++ r) =
    exec p t (.seek i 0) ((tape a).reverse ++ l) r := by
  induction a generalizing k l with
  | nil =>
    have h : k = 0 := Fin.ext hk.symm
    simp [tape,h]
  | cons s a ih =>
    rw [List.length_cons] at hk
    have h : k.val ≠ 0 := by omega
    have hh : a.length = (down k).val := by simp [down,← hk]
    have e : tape (s :: a) = (pack s ++ [Symbol.sep]) ++ tape a := by simp [tape]
    rw [e,List.length_append,List.length_append,List.length_cons,List.length_nil,
        List.reverse_append,List.append_assoc,List.append_assoc,
        Nat.add_assoc ((pack s).length+1) (tape a).length t]
    rw [List.append_assoc,List.cons_append,List.nil_append,jump _ _ _ h,ih _ hh]

theorem returnRun (i : Fin q) (l r : Stack) (t : Nat) :
    exec p (l.length+(t+1)) (.back i) l r =
    exec p t (.seek i (p.focus i)) [] (l.reverse ++ r) := by
  induction l generalizing r with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,List.reverse_nil,List.nil_append]
    rw [tick]
    rfl
  | cons u l ih =>
    rw [List.length_cons,Nat.succ_add l.length (t+1),List.reverse_cons,List.append_assoc,
      List.cons_append,hop _ _ _ (.back i) _ _ .pop (.push u) rfl]
    exact ih (u :: r)

def localTime : Stack → Edit → Nat
  | [], .push _ => 2
  | [], _ => 1
  | _ :: _, .push _ => 4
  | _ :: _, _ => 2

theorem localBound (s : Stack) (e : Edit) : localTime s e ≤ 4 := by
  cases s <;> cases e <;> simp [localTime]

theorem perform (i j : Fin q) (e : Edit) (s l r : Stack) (t : Nat)
    (h : p.act i s.head? = .go j e) :
    exec p (localTime s e + t) (.seek i 0) l (pack s ++ .sep :: r) =
      exec p t (.back j) l (pack (editStack s e) ++ .sep :: r) := by
  cases s with
  | nil =>
    change p.act i none = _ at h
    cases e with
    | stay | pop =>
      rw [Nat.add_comm (localTime _ _) t]
      simp only [localTime,tick,List.head?_cons,pack,List.nil_append,micro,Fin.val_zero,
        ↓reduceIte,h,emptyOp,editStack,List.tail_nil]
    | push u =>
      rw [Nat.add_comm (localTime _ _) t]
      simp only [localTime,show t+2 = t+1+1 from rfl,tick,List.head?_cons,pack,
        List.nil_append,micro,Fin.val_zero,↓reduceIte,h,emptyOp,editStack,List.cons_append]
  | cons u s =>
    change p.act i (some u) = _ at h
    rw [Nat.add_comm (localTime _ _) t]
    cases e <;>
      simp only [localTime,show t+2 = t+1+1 from rfl,show t+4 = t+1+1+1+1 from rfl,
        tick,List.head?_cons,pack,micro,Fin.val_zero,↓reduceIte,h,
        fullOp,editStack,List.cons_append,List.tail_cons]

theorem stopHere (i : Fin q) (s l r : Stack) (b : Bool)
    (h : p.act i s.head? = .halt b) :
    exec p 2 (.seek i 0) l (pack s ++ .sep :: r) = some b := by
  cases s with
  | nil =>
    change p.act i none = _ at h
    rw [show 2 = 1+1 from rfl,tick]
    simp [micro,pack,h,emptyOp]
  | cons u s =>
    change p.act i (some u) = _ at h
    rw [show 2 = 0+1+1 from rfl,tick]
    simp [micro,pack,tick,h,editStack,fullOp]

def enter (i : Fin q) := PC.seek i (p.focus i)

theorem stepRun (i j : Fin q) (a : List Stack) (s : Stack) (z : List Stack)
    (e : Edit) (t : Nat) (sel : a.length = (p.focus i).val)
    (h : p.act i s.head? = .go j e) :
    exec p ((tape a).length + (localTime s e + ((tape a).length+(t+1))))
        (enter p i) [] (tape (a ++ s :: z)) =
      exec p t (enter p j) [] (tape (a ++ editStack s e :: z)) := by
  unfold enter
  rw [cat,cat,travel _ _ _ _ sel,List.append_nil,tape,perform _ _ _ _ _ _ _ _ h]
  rw [show (tape a).length = (tape a).reverse.length from List.length_reverse.symm,
    returnRun,List.reverse_reverse,tape]

theorem sizeEdit (s : Stack) (e : Edit) :
    (pack (editStack s e)).length ≤ (pack s).length + 2 := by
  cases s <;> cases e <;> simp [editStack,pack] <;> omega

theorem before (a z : List Stack) : (tape a).length ≤ (tape (a ++ z)).length := by
  rw [cat,List.length_append]
  omega

theorem sizeStep (a : List Stack) (s : Stack) (z : List Stack) (e : Edit) :
    (tape (a ++ editStack s e :: z)).length ≤ (tape (a ++ s :: z)).length + 2 := by
  have h := sizeEdit s e
  simp only [cat,tape,List.length_append,List.length_cons]
  omega

theorem simulate {t : Nat} {i : Fin q} {ss : List Stack} {b : Bool}
    (h : Runs p t i ss b) (D : Nat) (cap : (tape ss).length + 2*t ≤ D) :
    ∃ u ≤ t * (2*D+6), exec p u (enter p i) [] (tape ss) = some b := by
  induction h with
  | stop i a s z b sel h =>
    refine ⟨(tape a).length + 2, ?_, ?_⟩
    · have hp := before a (s :: z)
      rw [Nat.one_mul]
      omega
    · unfold enter
      rw [cat,travel _ _ _ _ sel,tape,stopHere _ _ _ _ _ _ h]
  | step i j a s z b e t sel h rest ih =>
    have hs := sizeStep a s z e
    have hp := before a (s :: z)
    obtain ⟨u,hu,he⟩ := ih (by omega)
    refine ⟨(tape a).length + (localTime s e + ((tape a).length+(u+1))), ?_, ?_⟩
    · have ht := localBound s e
      rw [Nat.succ_mul]
      omega
    · rw [stepRun _ _ _ _ _ _ _ _ sel h,he]

end DBVM

namespace DBVM
open Boundless.Curated.CS_E_DB_0052
open DBCopy (pack packCat)
variable {q m : Nat} (p : Program q m)

theorem bootRun (s l : Stack) (t : Nat) :
    exec p (2*s.length+t) .boot l s =
    exec p t .boot (pack s.reverse ++ l) [] := by
  induction s generalizing l with
  | nil => simp [pack]
  | cons u s ih =>
    rw [List.length_cons,show 2*(s.length+1)+t = 2*s.length+t+1+1 by omega,
        hop _ _ _ .mark _ _ (.push u) .pop rfl,
        hop _ _ _ .boot _ _ (.push (.bit true)) .stay rfl,
        List.reverse_cons,packCat,List.append_assoc]
    exact ih (.bit true :: u :: l)

theorem padding (k : Fin (m+1)) (d t : Nat) (l : Stack) (hd : k.val = d) :
    exec p (d+(t+1)) (.pad k) l [.sep] =
    exec p t .turn l (List.replicate (d+1) .sep) := by
  have aux (w : Nat) (j : Fin (m+1)) (hj : j.val = w) (r : Stack) :
      exec p (w+(t+1)) (.pad j) l r =
      exec p t .turn l (List.replicate w .sep ++ r) := by
    induction w generalizing j r with
    | zero =>
      rw [Nat.zero_add,tick]
      simp [micro,hj,editStack]
    | succ w ih =>
      have hh : (down j).val = w := by simp [down,hj]
      rw [Nat.succ_add w (t+1),
        hop _ _ _ (.pad (down j)) _ _ .stay (.push .sep) (by simp [micro,hj]),
        List.replicate_succ']
      rw [List.append_assoc]
      exact ih _ hh (.sep :: r)
  rw [aux _ _ hd,List.replicate_succ']

theorem turnRun (s r : Stack) (t : Nat) :
    exec p (3*s.length+(t+1)) .turn (pack s) r =
    exec p t (enter p p.start) [] (pack s.reverse ++ r) := by
  induction s generalizing r with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.reverse_nil,pack,List.nil_append]
    rw [tick]
    rfl
  | cons u s ih =>
    rw [List.length_cons,show 3*(s.length+1)+(t+1) = 3*s.length+(t+1)+1+1+1 by omega,
      hop _ _ _ .feed _ _ .pop .stay rfl,
      hop _ _ _ .flag _ _ .pop (.push u) rfl,
      hop _ _ _ .turn _ _ .stay (.push (.bit true)) rfl,
      List.reverse_cons,packCat,List.append_assoc]
    exact ih (.bit true :: u :: r)

def initial (m : Nat) (s : Stack) := s :: List.replicate m ([] : Stack)

theorem emptyTape (m : Nat) :
    tape (List.replicate m []) = List.replicate m .sep := by
  induction m with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,tape,ih,List.replicate_succ]; rfl

theorem initTape (s : Stack) (m : Nat) :
    tape (initial m s) = pack s ++ List.replicate (m+1) .sep := by
  rw [initial,tape,emptyTape,List.replicate_succ]

theorem initSize (s : Stack) (m : Nat) : (tape (initial m s)).length = 2*s.length+m+1 := by
  have h : (pack s).length = 2*s.length := by
    induction s with
    | nil => rfl
    | cons u s ih => rw [pack,List.length_cons,List.length_cons,List.length_cons,ih]; omega
  rw [initTape,List.length_append,List.length_replicate,h]
  omega

theorem initRun (s : Stack) (t : Nat) :
    run (compile p) (5*s.length+m+3+t) (compile p).start [] s =
    exec p t (enter p p.start) [] (tape (initial m s)) := by
  have h : 5*s.length+m+3+t =
      2*s.length + ((m+((3*s.reverse.length+(t+1))+1))+1) := by
    rw [List.length_reverse]
    omega
  change exec p _ .boot [] s = _
  rw [h,bootRun,List.append_nil,
    hop _ _ _ (.pad (Fin.last m)) _ _ .stay (.push .sep) rfl]
  simp only [editStack]
  rw [padding p (Fin.last m) m _ _ rfl,turnRun,List.reverse_reverse,initTape]

def coeff (m c : Nat) := m+8+c*(12+2*m+4*c)
def exponent (d : Nat) := (d+1)*2

theorem priced (L T m c d : Nat) (ht : T ≤ c*(L+1)^d) :
    5*L+m+3+T*(2*(2*L+m+1+2*T)+6) ≤ coeff m c * (L+1)^exponent d := by
  let X := (L+1)^(d+1)
  have hl : L+1 ≤ X := by
    simpa [X] using Nat.pow_le_pow_right (n := L+1) (i := 1) (j := d+1)
      (by omega) (by omega)
  have ht' : T ≤ c*X := Nat.le_trans ht (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (n := L+1) (i := d) (j := d+1) (by omega) (by omega)))
  have h1 : 1 ≤ X := by omega
  have hm : m ≤ m*X := by simpa using Nat.mul_le_mul_left m h1
  have h2 : X ≤ X*X := by simpa using Nat.mul_le_mul_left X h1
  have hi : 5*L+m+3 ≤ (m+8)*(X*X) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left (m+8) h2)
    rw [Nat.add_mul]
    omega
  have hs : 2*(2*L+m+1+2*T)+6 ≤ (12+2*m+4*c)*X := by
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  rw [exponent,Nat.pow_mul,Nat.pow_two]
  change _ ≤ coeff m c * (X*X)
  rw [coeff,Nat.add_mul]
  apply Nat.add_le_add hi
  have he := Nat.mul_le_mul ht' hs
  rw [Nat.mul_mul_mul_comm] at he
  exact he

theorem compileRun (s : Stack) (b : Bool) (T c d : Nat)
    (ht : T ≤ c*(s.length+1)^d) (h : Runs p T p.start (initial m s) b) :
    run (compile p) (coeff m c*(s.length+1)^exponent d) (compile p).start [] s = some b := by
  obtain ⟨u,hu,hx⟩ := simulate p h (2*s.length+m+1+2*T) (by rw [initSize]; exact Nat.le_refl _)
  apply DBFields.moreFuel (t := 5*s.length+m+3+u) _ _
    (Nat.le_trans (Nat.add_le_add_left hu _) (priced s.length T m c d ht))
  rw [initRun,hx]

def Decides (c d : Nat) : Prop :=
  ∀ (n : Nat) (db : Database n) (k : Nat),
    ∃ (t : Nat) (b : Bool), t ≤ c*((encode db k).length+1)^d ∧
      Runs p t p.start (initial m (encode db k)) b ∧ (b = true ↔ withinBudget db k)

theorem toTarget (c d : Nat) (h : Decides p c d) : OpenProblem := by
  refine ⟨states q m,compile p,coeff m c,exponent d,?_⟩
  intro n db k
  obtain ⟨t,b,ht,hr,hb⟩ := h n db k
  exact ⟨b,compileRun p _ _ _ _ _ ht hr,hb⟩

end DBVM

namespace DBVM.Code
open Boundless.Curated.CS_E_DB_0052
abbrev Top := Option Symbol
abbrev Slot (m : Nat) := Fin (m+1)
abbrev Mem := List Stack
inductive Cmd (m : Nat) where
  | op (j : Slot m) (f : Top → Edit)
  | thenDo (u v : Cmd m)
  | branch (j : Slot m) (f : Top → Bool) (u v : Cmd m)
  | loop (j : Slot m) (f : Top → Bool) (u : Cmd m)

variable {m : Nat}

def Change (j : Slot m) (f : Top → Edit) (s s' : Mem) : Prop :=
  ∃ a x z, a.length = j.val ∧ s = a ++ x :: z ∧ s' = a ++ editStack x (f x.head?) :: z

def Test (j : Slot m) (f : Top → Bool) (s : Mem) (b : Bool) : Prop :=
  ∃ a x z, a.length = j.val ∧ s = a ++ x :: z ∧ f x.head? = b

inductive Exec : Cmd m → Mem → Mem → Nat → Prop where
  | op {j f s r} (h : Change j f s r) : Exec (.op j f) s r 1
  | seq {u v s r w t d} (h : Exec u s r t) (g : Exec v r w d) :
      Exec (.thenDo u v) s w (t+d)
  | yes {j f u v s r t} (h : Test j f s true) (g : Exec u s r t) :
      Exec (.branch j f u v) s r (t+1)
  | no {j f u v s r t} (h : Test j f s false) (g : Exec v s r t) :
      Exec (.branch j f u v) s r (t+1)
  | exit {j f u s} (h : Test j f s false) : Exec (.loop j f u) s s 1
  | iter {j f u s r w t d} (h : Test j f s true) (g : Exec u s r t)
      (rest : Exec (.loop j f u) r w d) : Exec (.loop j f u) s w (t+d+1)

structure Line (m : Nat) where
  slot : Slot m
  act : Top → Nat × Edit

def testLine (j : Slot m) (f : Top → Bool) (a b : Nat) : Line m :=
  ⟨j,fun v => (if f v then a else b,.stay)⟩

def size : Cmd m → Nat
  | .op _ _ => 1
  | .thenDo u v => size u + size v
  | .branch _ _ u v => (size u + size v)+1
  | .loop _ _ u => size u + 1

def code : Cmd m → Nat → Nat → List (Line m)
  | .op j f, _, k => [⟨j,fun v => (k,f v)⟩]
  | .thenDo u v, b, k => code u b (b+size u) ++ code v (b+size u) k
  | .branch j f u v, b, k => testLine j f (b+1) (b+1+size u) ::
      (code u (b+1) k ++ code v (b+1+size u) k)
  | .loop j f u, b, k => testLine j f (b+1) k :: code u (b+1) b

theorem lengthCode (u : Cmd m) (b k : Nat) : (code u b k).length = size u := by
  induction u generalizing b k <;> simp_all [code,size]

abbrev Lines (m : Nat) := List (Line m)
def At (w : Lines m) (b : Nat) (s : Lines m) :=
  ∃ l r : Lines m, l.length = b ∧ w = l ++ (s ++ r)

variable {w : Lines m} {b k : Nat}

theorem At.bound {s : Lines m} (h : At w b s) : b+s.length ≤ w.length := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  simp

theorem At.split {s z : Lines m} (h : At w b (s ++ z)) :
    At w b s ∧ At w (b+s.length) z := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨⟨l,z ++ r,rfl,by simp⟩,⟨l ++ s,r,List.length_append,by simp⟩⟩

theorem At.cons {v : Line m} {z : Lines m} (h : At w b (v :: z)) :
    w[b]? = some v ∧ At w (b+1) z := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨by simp,⟨l ++ [v],r,by simp,by simp⟩⟩

def addr (w : Lines m) (n : Nat) : Fin (w.length+1) :=
  if h : n ≤ w.length then ⟨n,by omega⟩ else 0

theorem value (h : b ≤ w.length) : (addr w b).val = b := by simp [addr,h]

structure Output (m : Nat) where
  slot : Slot m
  check : Top → Bool

def assemble (w : Lines m) (o : Output m) : Program (w.length+1) m where
  start := addr w 0
  focus i := match w[i.val]? with
    | none => o.slot
    | some v => v.slot
  act i x := match w[i.val]? with
    | none => .halt (o.check x)
    | some v => .go (addr w (v.act x).1) (v.act x).2

variable {o : Output m} {s r : Mem} {t : Nat} {ans : Bool}
def From (w : Lines m) (o : Output m) (b : Nat) (s : Mem) (t : Nat) (ans : Bool) :=
  Runs (assemble w o) t (addr w b) s ans

theorem line {v : Line m} {f : Top → Edit}
    (atb : w[b]? = some v) (hc : Change v.slot f s r)
    (he : ∀ x, v.act x = (k,f x)) (hr : From w o k r t ans) :
    From w o b s (t+1) ans := by
  obtain ⟨a,x,z,hj,rfl,rfl⟩ := hc
  have h : b < w.length := by
    by_cases hh : w.length ≤ b
    case neg => omega
    rw [List.getElem?_eq_none hh] at atb
    contradiction
  refine Runs.step _ _ a x z _ (f x.head?) t ?_ ?_ hr
  · simp only [assemble,value (Nat.le_of_lt h),atb,hj]
  · simp only [assemble,value (Nat.le_of_lt h),atb,he]

theorem choose {j : Slot m} {f : Top → Bool} {a d : Nat} {g : Bool}
    (atb : w[b]? = some (testLine j f a d)) (ht : Test j f s g)
    (hr : From w o (if g then a else d) s t ans) :
    From w o b s (t+1) ans := by
  obtain ⟨l,x,z,hj,rfl,hx⟩ := ht
  have h : b < w.length := by
    by_cases hh : w.length ≤ b
    case neg => omega
    rw [List.getElem?_eq_none hh] at atb
    contradiction
  refine Runs.step _ _ l x z _ .stay t ?_ ?_ hr
  · simp only [assemble,value (Nat.le_of_lt h),atb,testLine,hj]
  · simp only [assemble,value (Nat.le_of_lt h),atb,testLine,hx]

theorem sequence {u : Cmd m} {fuel : Nat} (e : Exec u s r t)
    (here : At w b (code u b k)) (hk : k ≤ w.length)
    (cont : From w o k r fuel ans) : From w o b s (t+fuel) ans := by
  induction e generalizing b k fuel with
  | op hc =>
    rw [code] at here
    rw [Nat.add_comm 1 fuel]
    exact line here.cons.1 hc (fun _ => rfl) cont
  | seq h g ih ig =>
    rw [code] at here
    obtain ⟨left,right⟩ := here.split
    have mid := left.bound
    rw [lengthCode] at right mid
    rw [Nat.add_assoc]
    exact ih left mid (ig right hk cont)
  | yes h g ig =>
    rw [code] at here
    obtain ⟨atb,body⟩ := here.cons
    rw [Nat.succ_add]
    exact choose atb h (ig body.split.1 hk cont)
  | no h g ig =>
    rw [code] at here
    obtain ⟨atb,body⟩ := here.cons
    have right := body.split.2
    rw [lengthCode] at right
    rw [Nat.succ_add]
    exact choose atb h (ig right hk cont)
  | exit h =>
    rw [code] at here
    rw [Nat.add_comm 1 fuel]
    exact choose here.cons.1 h cont
  | iter h g rest ig ir =>
    have hx := ir here hk cont
    have hb := here.bound
    rw [code] at here
    rw [Nat.succ_add,Nat.add_assoc]
    exact choose here.cons.1 h (ig here.cons.2 (by omega) hx)

theorem out (w : Lines m) (h : Test o.slot o.check s ans) :
    From w o w.length s 1 ans := by
  obtain ⟨a,x,z,hj,rfl,rfl⟩ := h
  refine Runs.stop _ a x z _ ?_ ?_
  · simp [assemble,value (Nat.le_refl w.length),hj]
  · simp [assemble,value (Nat.le_refl w.length)]

def program (u : Cmd m) (o : Output m) := assemble (code u 0 (size u)) o

theorem build {u : Cmd m} (e : Exec u s r t) (h : Test o.slot o.check r ans) :
    Runs (program u o) (t+1) (program u o).start s ans := by
  let w := code u 0 (size u)
  have hw : w.length = size u := lengthCode _ _ _
  have here : At w 0 (code u 0 (size u)) := ⟨[],[],rfl,by simp [w]⟩
  have hc := out w (o := o) h
  rw [hw] at hc
  exact sequence e here (Nat.le_of_eq hw.symm) hc

def Solves (u : Cmd m) (o : Output m) (c d : Nat) : Prop :=
  ∀ (n : Nat) (db : Database n) (k : Nat), ∃ (t : Nat) (r : Mem) (b : Bool),
    t+1 ≤ c*((encode db k).length+1)^d ∧ Exec u (initial m (encode db k)) r t ∧
      Test o.slot o.check r b ∧ (b = true ↔ withinBudget db k)

theorem sound (u : Cmd m) (o : Output m) (c d : Nat)
    (h : Solves u o c d) : OpenProblem := by
  apply toTarget (program u o) c d
  intro n db k
  obtain ⟨t,r,b,hb,he,ht,hok⟩ := h n db k
  exact ⟨t+1,b,hb,build he ht,hok⟩

end DBVM.Code

namespace DBVM.Header
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBFields
variable {m : Nat}

def input (m : Nat) : Slot (m+1) := ⟨0, by omega⟩
def budgetSlot (m : Nat) : Slot (m+1) := ⟨1, by omega⟩

def isBit : Top → Bool
  | some (.bit _) => true
  | _ => false

def high : Top → Bool
  | some (.bit b) => b
  | _ => false

def pop (m : Nat) : Cmd (m+1) := .op (input m) (fun _ => .pop)
def put (m : Nat) (b : Bool) : Cmd (m+1) := .op (budgetSlot m) (fun _ => .push (.bit b))
def copyTop (m : Nat) := Cmd.branch (input m) high (put m true) (put m false)
def stripBits (m : Nat) := Cmd.loop (input m) isBit (pop m)
def takeBits (m : Nat) := Cmd.loop (input m) isBit (.thenDo (copyTop m) (pop m))
def headerCode (m : Nat) :=
  Cmd.thenDo (.thenDo (stripBits m) (pop m)) (.thenDo (takeBits m) (pop m))

theorem popOk (u : Symbol) (r : Stack) (z : Mem) :
    Exec (pop m) ((u :: r) :: z) (r :: z) 1 :=
  .op ⟨[],u :: r,z,rfl,rfl,rfl⟩

theorem pushOk (b : Bool) (r a : Stack) (z : Mem) :
    Exec (put m b) (r :: a :: z) (r :: (.bit b :: a) :: z) 1 :=
  .op ⟨[r],a,z,rfl,rfl,rfl⟩

theorem copyOk (b : Bool) (r a : Stack) (z : Mem) :
    Exec (copyTop m) ((.bit b :: r) :: a :: z) ((.bit b :: r) :: (.bit b :: a) :: z) 2 := by
  cases b with
  | false => exact .no ⟨[],.bit false :: r,a :: z,rfl,rfl,rfl⟩ (pushOk _ _ _ _)
  | true => exact .yes ⟨[],.bit true :: r,a :: z,rfl,rfl,rfl⟩ (pushOk _ _ _ _)

theorem stripOk (xs : List Bool) (r : Stack) (z : Mem) :
    Exec (stripBits m) ((word xs ++ r) :: z) ((.sep :: r) :: z) (2*xs.length+1) := by
  induction xs with
  | nil => exact .exit ⟨[],.sep :: r,z,rfl,rfl,rfl⟩
  | cons b xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1 = 1+(2*xs.length+1)+1 by omega]
    exact .iter ⟨[],.bit b :: (word xs ++ r),z,rfl,rfl,rfl⟩
      (popOk _ (word xs ++ r) z) ih

theorem takeOk (xs : List Bool) (r a : Stack) (z : Mem) :
    Exec (takeBits m) ((word xs ++ r) :: a :: z)
      ((.sep :: r) :: ((xs.map Symbol.bit).reverse ++ a) :: z) (4*xs.length+1) := by
  induction xs generalizing a with
  | nil => exact .exit ⟨[],.sep :: r,a :: z,rfl,rfl,rfl⟩
  | cons b xs ih =>
    rw [List.length_cons,show 4*(xs.length+1)+1 = (2+1)+(4*xs.length+1)+1 by omega,
      List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact .iter ⟨[],.bit b :: (word xs ++ r),a :: z,rfl,rfl,rfl⟩
      (.seq (copyOk b (word xs ++ r) a z) (popOk _ _ _)) (ih (.bit b :: a))

def little (k : Nat) := ((bits k).map Symbol.bit).reverse

def readDigit : Symbol → Bool
  | .bit b => b
  | _ => false

theorem recover (k : Nat) : ((little k).reverse.map readDigit).foldl acc 0 = k := by
  rw [little,List.reverse_reverse,List.map_map]
  change ((bits k).map id).foldl acc 0 = k
  rw [List.map_id,decode]

def elapsed (n k : Nat) := (2*(bits n).length+1+1)+(4*(bits k).length+1+1)

theorem headerOk (n k : Nat) (r a : Stack) (z : Mem) :
    Exec (headerCode m) (((field n ++ field k) ++ r) :: a :: z)
      (r :: (little k ++ a) :: z) (elapsed n k) := by
  rw [List.append_assoc,field_eq,field_eq]
  exact .seq (.seq (stripOk (bits n) (word (bits k) ++ r) (a :: z)) (popOk _ _ _))
    (.seq (takeOk (bits k) r a z) (popOk _ _ _))

def layout (m : Nat) {n : Nat} (db : Database n) (k : Nat) : Mem :=
  db.flatMap encodeFact :: little k :: List.replicate m []

theorem fromStart {n : Nat} (db : Database n) (k : Nat) :
    Exec (headerCode m) (initial (m+1) (encode db k)) (layout m db k) (elapsed n k) := by
  rw [initial,List.replicate_succ]
  simpa only [List.append_nil,encode,layout] using
    (headerOk (m := m) n k (db.flatMap encodeFact) [] (List.replicate m []))

theorem small {n : Nat} (db : Database n) (k : Nat) : elapsed n k ≤ 4*(encode db k).length := by
  simp only [encode,field_eq,word,List.length_append,List.length_map,
    List.length_cons,List.length_nil,elapsed]
  omega

def Tail (u : Cmd (m+1)) (o : Output (m+1)) (c d : Nat) : Prop :=
  ∀ (n : Nat) (db : Database n) (k : Nat), ∃ (t : Nat) (r : Mem) (b : Bool),
    t+1 ≤ c*((encode db k).length+1)^d ∧ Exec u (layout m db k) r t ∧
      Test o.slot o.check r b ∧ (b = true ↔ withinBudget db k)

theorem charge (L c d a t : Nat) (ha : a ≤ 4*L) (ht : t+1 ≤ c*(L+1)^d) :
    a+t+1 ≤ (c+4)*(L+1)^(d+1) := by
  have h : L+1 ≤ (L+1)^(d+1) := by
    simpa using Nat.pow_le_pow_right (n := L+1) (i := 1) (j := d+1)
      (by omega) (by omega)
  have hu := Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (n := L+1) (i := d) (j := d+1) (by omega) (by omega))
  rw [Nat.add_mul]
  omega

theorem glue (u : Cmd (m+1)) (o : Output (m+1)) (c d : Nat) (h : Tail u o c d) :
    Solves (.thenDo (headerCode m) u) o (c+4) (d+1) := by
  intro n db k
  obtain ⟨t,r,b,ht,he,hx,hb⟩ := h n db k
  exact ⟨elapsed n k+t,r,b,charge _ _ _ _ _ (small db k) ht,
    .seq (fromStart db k) he,hx,hb⟩

theorem sufficient (u : Cmd (m+1)) (o : Output (m+1)) (c d : Nat)
    (h : Tail u o c d) : OpenProblem :=
  sound _ _ _ _ (glue u o c d h)

end DBVM.Header

namespace DBVM.Bound
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBFields
variable {m : Nat}
def key (m : Nat) : Slot (m+3) := ⟨1,by omega⟩
def num (m : Nat) : Slot (m+3) := ⟨2,by omega⟩
def tmp (m : Nat) : Slot (m+3) := ⟨3,by omega⟩
def unary (n : Nat) : Stack := List.replicate n .sep
def cfg (a : Stack) (z : Mem) (k : List Bool) (n u : Nat) :=
  a :: k.map Symbol.bit :: unary n :: unary u :: z
def sub (m : Nat) := Cmd.op (num m) (fun _ => .pop)
def addTmp (m : Nat) := Cmd.op (tmp m) (fun _ => .push .sep)
def pair (m : Nat) := Cmd.thenDo (sub m) (.thenDo (sub m) (addTmp m))
def halve (m : Nat) := Cmd.loop (num m) Option.isSome (pair m)
def transfer (m : Nat) := Cmd.thenDo (.op (tmp m) (fun _ => .pop))
  (.op (num m) (fun _ => .push .sep))
def refill (m : Nat) := Cmd.loop (tmp m) Option.isSome (transfer m)
def adjust (m : Nat) := Cmd.branch (key m) Header.high (sub m) (.op (num m) (fun _ => .stay))
def roundOp (m : Nat) := Cmd.thenDo (adjust m) (.thenDo (.op (key m) (fun _ => .pop))
    (.thenDo (halve m) (refill m)))
def check (m : Nat) := Cmd.loop (key m) Option.isSome (roundOp m)
def verdict (m : Nat) : Output (m+3) := ⟨num m,Option.isNone⟩

variable (a : Stack) (z : Mem) (k : List Bool)
theorem subOk (n u : Nat) :
    Exec (sub m) (cfg a z k n u) (cfg a z k (n-1) u) 1 := by
  refine .op ⟨[a,k.map Symbol.bit],unary n,unary u :: z,rfl,rfl,?_⟩
  simp [cfg,editStack,unary]

theorem addOk (n u : Nat) :
    Exec (addTmp m) (cfg a z k n u) (cfg a z k n (u+1)) 1 :=
  .op ⟨[a,k.map Symbol.bit,unary n],unary u,z,rfl,rfl,rfl⟩

theorem pairOk (n u : Nat) :
    Exec (pair m) (cfg a z k n u) (cfg a z k (n-2) (u+1)) 3 := by
  have hh := Exec.seq (subOk (m := m) a z k n u)
    (.seq (subOk a z k (n-1) u) (addOk a z k (n-1-1) u))
  rw [show n-1-1=n-2 by omega] at hh
  exact hh

def half (n : Nat) := (n+1)/2

theorem halveOk (n u : Nat) : Exec (halve m) (cfg a z k n u)
    (cfg a z k 0 (u+half n)) (4*half n+1) := by
  cases n with
  | zero =>
    exact .exit ⟨[a,k.map Symbol.bit],[],unary u :: z,rfl,rfl,rfl⟩
  | succ n =>
    have he := halveOk (n+1-2) (u+1)
    have hd : half (n+1) = half (n+1-2)+1 := by unfold half; omega
    rw [show u+half (n+1) = u+1+half (n+1-2) by omega,
        show 4*half (n+1)+1 = 3+(4*half (n+1-2)+1)+1 by omega]
    exact .iter ⟨[a,k.map Symbol.bit],unary (n+1),unary u :: z,rfl,rfl,rfl⟩
      (pairOk a z k _ _) he
termination_by n

theorem transferOk (n u : Nat) : Exec (transfer m) (cfg a z k n (u+1))
    (cfg a z k (n+1) u) 2 := by
  refine .seq (r := cfg a z k n u) (t := 1) (d := 1) (.op ?_) (.op ?_)
  · exact ⟨[a,k.map Symbol.bit,unary n],unary (u+1),z,rfl,rfl,rfl⟩
  · exact ⟨[a,k.map Symbol.bit],unary n,unary u :: z,rfl,rfl,rfl⟩

theorem refillOk (n u : Nat) : Exec (refill m) (cfg a z k n u)
    (cfg a z k (n+u) 0) (3*u+1) := by
  induction u generalizing n with
  | zero => exact .exit ⟨[a,k.map Symbol.bit,unary n],[],z,rfl,rfl,rfl⟩
  | succ u ih =>
    rw [show n+(u+1)=n+1+u by omega,show 3*(u+1)+1=2+(3*u+1)+1 by omega]
    exact .iter ⟨[a,k.map Symbol.bit,unary n],unary (u+1),z,rfl,rfl,rfl⟩
      (transferOk a z k n u) (ih _)

def next (n : Nat) (b : Bool) := half (n-b.toNat)
theorem adjustOk (n : Nat) (b : Bool) :
    Exec (adjust m) (cfg a z (b::k) n 0) (cfg a z (b::k) (n-b.toNat) 0) 2 := by
  cases b with
  | true =>
    exact .yes ⟨[a],.bit true :: k.map Symbol.bit,unary n :: unary 0 :: z,rfl,rfl,rfl⟩
      (subOk a z _ _ _)
  | false =>
    exact .no ⟨[a],.bit false :: k.map Symbol.bit,unary n :: unary 0 :: z,rfl,rfl,rfl⟩
      (.op ⟨[a,.bit false :: k.map Symbol.bit],unary n,unary 0 :: z,rfl,rfl,rfl⟩)

theorem roundOk (n : Nat) (b : Bool) : Exec (roundOp m) (cfg a z (b::k) n 0)
    (cfg a z k (next n b) 0) (7*next n b+5) := by
  have hh := halveOk (m := m) a z k (n-b.toNat) 0
  have hr := refillOk (m := m) a z k 0 (next n b)
  rw [Nat.zero_add] at hh hr
  rw [show 7*next n b+5 = 2+(1+(4*next n b+1+(3*next n b+1))) by omega]
  exact .seq (adjustOk a z k n b)
    (.seq (.op ⟨[a],.bit b :: k.map Symbol.bit,unary (n-b.toNat) :: unary 0 :: z,
      rfl,rfl,rfl⟩) (.seq hh hr))

def val (k : List Bool) := k.reverse.foldl acc 0
theorem lower (b : Bool) (n : Nat) : next n b ≤ n := by
  unfold next half
  omega

theorem carry (b : Bool) (n : Nat) : next n b ≤ val k ↔ n ≤ val (b::k) := by
  unfold next half val
  rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
  unfold acc
  omega

theorem checkOk (n : Nat) :
    ∃ u t, t ≤ k.length*(7*n+6)+1 ∧ Exec (check m) (cfg a z k n 0) (cfg a z [] u 0) t ∧
      (u = 0 ↔ n ≤ val k) := by
  induction k generalizing n with
  | nil =>
    refine ⟨n,1,by simp,.exit ⟨[a],[],unary n :: unary 0 :: z,rfl,rfl,rfl⟩,?_⟩
    simp [val]
  | cons b k ih =>
    obtain ⟨u,t,ht,he,hb⟩ := ih (next n b)
    refine ⟨u,7*next n b+5+t+1,?_,.iter ⟨[a],.bit b :: k.map Symbol.bit,
      unary n :: unary 0 :: z,rfl,rfl,rfl⟩ (roundOk a z k n b) he,hb.trans (carry k b n)⟩
    have h := lower b n
    have hx := Nat.mul_le_mul_left k.length (show 7*next n b+6 ≤ 7*n+6 by omega)
    rw [List.length_cons,Nat.succ_mul k.length (7*n+6)]
    omega

theorem finished (n u : Nat) (h : u = 0 ↔ n ≤ val k) :
    Test (verdict m).slot (verdict m).check (cfg a z [] u 0) (decide (n ≤ val k)) := by
  refine ⟨[a,[]],unary u,unary 0 :: z,rfl,rfl,?_⟩
  simp only [← h]
  cases u <;> simp [unary,verdict,List.replicate_succ]

theorem compareOk (n budget : Nat) :
    ∃ t r, t+1 ≤ (bits budget).length*(7*n+6)+2 ∧
      Exec (check m) (a :: Header.little budget :: unary n :: [] :: z) r t ∧
      Test (verdict m).slot (verdict m).check r (decide (n ≤ budget)) := by
  obtain ⟨u,t,ht,he,hb⟩ := checkOk (m := m) a z (bits budget).reverse n
  have hv : val (bits budget).reverse = budget := by rw [val,List.reverse_reverse,decode]
  have hs := finished (m := m) a z (bits budget).reverse n u hb
  rw [hv] at hs
  rw [List.length_reverse] at ht
  refine ⟨t,_,by omega,?_,hs⟩
  simpa only [cfg,Header.little,List.map_reverse,unary,List.replicate_zero] using he

end DBVM.Bound

namespace DBVM.Link
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBFields DBVM.Bound
open Reserve.W22DB.RPQResilience (normalize)
open DBInputAudit DBSizeAudit DBFlow
open Even104DB (arcs)
variable {m n : Nat}

def count (db : Database n) := DBFlow.value ((normalize (db.map G)).flatMap arcs)

theorem limit (db : Database n) (k : Nat) :
    count db ≤ (encode db k).length ∧ (bits k).length ≤ (encode db k).length := by
  let a := (normalize (db.map G)).flatMap arcs
  have hv : DBFlow.value a ≤ a.length :=
    (value_iff _ _).mpr ⟨shore [],List.length_filter_le _ _⟩
  have hs := sizes db k
  have ha : a.length ≤ 2*db.length := hs.2.1
  constructor
  · exact Nat.le_trans hv (by have h := hs.1; omega)
  · simp only [encode,field_eq,word,List.length_append,List.length_map]
    omega

theorem bound (L t u c d B N : Nat) (hb : B ≤ L) (hn : N ≤ L)
    (ht : t ≤ c*(L+1)^d) (hu : u+1 ≤ B*(7*N+6)+2) :
    t+u+1 ≤ (c+9)*(L+1)^(d+2) := by
  have h := Nat.mul_le_mul (show B ≤ L+1 by omega) (show 7*N+6 ≤ 7*(L+1) by omega)
  rw [Nat.mul_left_comm (L+1) 7,← Nat.pow_two] at h
  have h1 := Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (n := L+1) (i := d) (j := d+2) (by omega) (by omega))
  have h2 := Nat.pow_le_pow_right (n := L+1) (i := 2) (j := d+2) (by omega) (by omega)
  have hp : 0 < (L+1)^2 := Nat.pow_pos (by omega)
  rw [Nat.add_mul]
  omega

def Computes (p : Cmd (m+3)) (c d : Nat) : Prop :=
  ∀ (n : Nat) (db : Database n) (k : Nat), ∃ (t : Nat) (a : Stack) (z : Mem),
    t ≤ c*((encode db k).length+1)^d ∧
      Exec p (Header.layout (m+2) db k) (a :: Header.little k :: unary (count db) :: [] :: z) t

theorem attach (p : Cmd (m+3)) (c d : Nat) (h : Computes p c d) :
    Header.Tail (.thenDo p (check m)) (verdict m) (c+9) (d+2) := by
  intro n db k
  obtain ⟨t,a,z,ht,hp⟩ := h n db k
  obtain ⟨u,r,hu,he,hx⟩ := compareOk (m := m) a z (count db) k
  obtain ⟨hn,hb⟩ := limit db k
  exact ⟨t+u,r,decide (count db ≤ k),bound _ _ _ _ _ _ _ hb hn ht hu,
    .seq hp he,hx,answer_ok db k⟩

theorem sufficient (p : Cmd (m+3)) (c d : Nat) (h : Computes p c d) : OpenProblem :=
  Header.sufficient _ _ _ _ (attach p c d h)

end DBVM.Link

namespace DBVM.Rec
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBFields
variable {m n : Nat}

def Frame (i : Slot m) (F : Stack → Mem) : Prop :=
  ∃ a z : Mem, a.length = i.val ∧ ∀ x, F x = a ++ x :: z

structure Pair (i j : Slot m) (P : Stack → Stack → Mem) : Prop where
  fst : ∀ y, Frame i (fun x => P x y)
  snd : ∀ x, Frame j (P x)

variable {i j : Slot m} {P : Stack → Stack → Mem} {F : Stack → Mem}

theorem Pair.swap (h : Pair i j P) : Pair j i (fun y x => P x y) :=
  ⟨h.snd,h.fst⟩

theorem Frame.test (h : Frame i F) (x : Stack) (f : Top → Bool) {b : Bool}
    (he : f x.head? = b) : Test i f (F x) b := by
  obtain ⟨a,z,l,e⟩ := h
  exact ⟨a,x,z,l,e x,he⟩

def put (j : Slot m) (s : Symbol) := Cmd.op j (fun _ => .push s)
def pop (i : Slot m) := Cmd.op i (fun _ => .pop)

theorem Frame.push (h : Frame i F) (s : Symbol) (x : Stack) :
    Exec (put i s) (F x) (F (s :: x)) 1 := by
  obtain ⟨a,z,l,e⟩ := h
  exact .op ⟨a,x,z,l,e x,e _⟩

theorem Frame.drop (h : Frame i F) (s : Symbol) (x : Stack) :
    Exec (pop i) (F (s :: x)) (F x) 1 := by
  obtain ⟨a,z,l,e⟩ := h
  exact .op ⟨a,s :: x,z,l,e _,e _⟩

def bitStep (i j : Slot m) := Cmd.thenDo
  (.branch i Header.high (put j (.bit true)) (put j (.bit false))) (pop i)
def digits (i j : Slot m) := Cmd.loop i Header.isBit (bitStep i j)
def move (i j : Slot m) := Cmd.thenDo (put j .sep) (.thenDo (digits i j) (pop i))

variable (h : Pair i j P)
include h

theorem bitOk (b : Bool) (x y : Stack) :
    Exec (bitStep i j) (P (.bit b :: x) y) (P x (.bit b :: y)) 3 := by
  refine Exec.seq (t := 2) (r := P (.bit b :: x) (.bit b :: y)) ?_
    ((h.fst _).drop _ _)
  cases b
  · exact .no ((h.fst _).test _ _ rfl) ((h.snd _).push _ _)
  · exact .yes ((h.fst _).test _ _ rfl) ((h.snd _).push _ _)

theorem digitsOk (u : List Bool) (x y : Stack) :
    Exec (digits i j) (P (word u ++ x) y)
      (P (.sep :: x) (u.reverse.map Symbol.bit ++ y)) (4*u.length+1) := by
  induction u generalizing y with
  | nil => exact .exit ((h.fst _).test _ _ rfl)
  | cons b u ih =>
    rw [List.length_cons,show 4*(u.length+1)+1 = 3+(4*u.length+1)+1 by omega,
      List.reverse_cons,List.map_append,List.append_assoc]
    exact .iter ((h.fst _).test _ _ rfl) (bitOk h b (word u ++ x) y) (ih (.bit b :: y))

theorem moveOk (u : List Bool) (x y : Stack) :
    Exec (move i j) (P (word u ++ x) y) (P x (word u.reverse ++ y)) (4*u.length+3) := by
  rw [show 4*u.length+3 = 1+((4*u.length+1)+1) by omega]
  have ht := digitsOk h u x (.sep :: y)
  simp only [word,List.append_assoc,List.cons_append,List.nil_append] at ht ⊢
  exact .seq ((h.snd _).push _ _) (.seq ht ((h.fst _).drop _ _))

def first : Top → Bool
  | some (.tag .a) | some (.tag .b) => true
  | _ => false
def oddTag : Top → Bool
  | some (.tag .a) | some (.tag .c) => true
  | _ => false
def tags (i j : Slot m) := Cmd.thenDo (.branch i first
  (.branch i oddTag (put j (.tag .a)) (put j (.tag .b)))
  (.branch i oddTag (put j (.tag .c)) (put j (.tag .d)))) (pop i)

theorem tagsOk (l : Label) (x y : Stack) :
    Exec (tags i j) (P (.tag l :: x) y) (P x (.tag l :: y)) 4 := by
  refine Exec.seq (t := 3) (r := P (.tag l :: x) (.tag l :: y)) ?_ ((h.fst _).drop _ _)
  cases l
  · exact .yes ((h.fst _).test _ _ rfl) (.yes ((h.fst _).test _ _ rfl) ((h.snd _).push _ _))
  · exact .yes ((h.fst _).test _ _ rfl) (.no ((h.fst _).test _ _ rfl) ((h.snd _).push _ _))
  · exact .no ((h.fst _).test _ _ rfl) (.yes ((h.fst _).test _ _ rfl) ((h.snd _).push _ _))
  · exact .no ((h.fst _).test _ _ rfl) (.no ((h.fst _).test _ _ rfl) ((h.snd _).push _ _))

omit h
structure Row where
  u : List Bool
  l : Label
  v : List Bool
  deriving DecidableEq

def row (e : Fact n) : Row := ⟨bits e.src.val,e.label,bits e.dst.val⟩
def flip (r : Row) : Row := ⟨r.v.reverse,r.l,r.u.reverse⟩
def fmt (r : Row) : Stack := word r.u ++ (.tag r.l :: word r.v)
def cost (r : Row) := 4*r.u.length+3+(4+(4*r.v.length+3))
def one (i j : Slot m) := Cmd.thenDo (move i j) (.thenDo (tags i j) (move i j))
def allRows (i j : Slot m) := Cmd.loop i Option.isSome (one i j)

theorem encoding (e : Fact n) : encodeFact e = fmt (row e) := by
  simp [encodeFact,fmt,row,field_eq]

theorem twice (r : Row) : flip (flip r) = r := by simp [flip]
theorem chars (r : Row) : (fmt r).length = r.u.length+r.v.length+3 := by
  simp [fmt,word]
  omega

theorem oneOk (hp : Pair i j P) (r : Row) (x y : Stack) :
    Exec (one i j) (P (fmt r ++ x) y) (P x (fmt (flip r) ++ y)) (cost r) := by
  simp only [fmt,flip,List.append_assoc,List.cons_append]
  exact .seq (moveOk hp r.u _ _) (.seq (tagsOk hp r.l _ _) (moveOk hp r.v _ _))

def block (rs : List Row) := rs.flatMap fmt
def turn (rs : List Row) := rs.reverse.map flip
def time : List Row → Nat
  | [] => 1
  | r :: rs => cost r + time rs + 1

theorem turnBack (rs : List Row) : turn (turn rs) = rs := by
  simp [turn,List.map_reverse,List.map_map,Function.comp_def,twice]

theorem fromDB (db : Database n) : db.flatMap encodeFact = block (db.map row) := by
  induction db with
  | nil => rfl
  | cons e es ih => rw [List.flatMap_cons,encoding,ih]; rfl

theorem scanOk (hp : Pair i j P) (rs : List Row) (y : Stack) :
    Exec (allRows i j) (P (block rs) y) (P [] (block (turn rs) ++ y)) (time rs) := by
  induction rs generalizing y with
  | nil => exact .exit ((hp.fst _).test _ _ rfl)
  | cons r rs ih =>
    have ht : Option.isSome (fmt r ++ block rs).head? = true := by
      have hs := chars r
      cases he : fmt r with
      | nil => simp [he] at hs
      | cons => rfl
    have hd : block (turn (r :: rs)) = block (turn rs) ++ fmt (flip r) := by
      simp [block,turn,List.flatMap_append]
    rw [hd,List.append_assoc]
    exact .iter ((hp.fst _).test _ _ ht) (oneOk hp r (block rs) y) (ih (fmt (flip r) ++ y))

theorem scanCost (rs : List Row) :
    time rs + rs.length = 4*(block rs).length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [time,cost,List.length_cons,show block (r :: rs) = fmt r ++ block rs by rfl,
      List.length_append,chars]
    omega

theorem sameSize (rs : List Row) : (block (turn rs)).length = (block rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hd : block (turn (r :: rs)) = block (turn rs) ++ fmt (flip r) := by
      simp [block,turn,List.flatMap_append]
    rw [hd,show block (r :: rs) = fmt r ++ block rs by rfl,List.length_append,
      List.length_append,ih,chars,chars]
    simp only [flip,List.length_reverse]
    omega

theorem roundTrip (hp : Pair i j P) (db : Database n) :
    ∃ t, t ≤ 8*(db.flatMap encodeFact).length+2 ∧
      Exec (.thenDo (allRows i j) (allRows j i)) (P (db.flatMap encodeFact) [])
        (P (db.flatMap encodeFact) []) t := by
  rw [fromDB]
  let rs := db.map row
  have f := scanOk hp rs []
  have g := scanOk hp.swap (turn rs) []
  rw [List.append_nil] at f
  simp only [turnBack,List.append_nil] at g
  refine ⟨_,?_,.seq f g⟩
  have h1 := scanCost rs
  have h2 := scanCost (turn rs)
  rw [sameSize] at h2
  change time rs + time (turn rs) ≤ 8*(block rs).length+2
  omega

end DBVM.Rec

namespace DBVM.EqTest
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec
variable {m n : Nat}

def low : Top → Bool
  | some (.bit true) | some (.tag .b) | some (.tag .d) | none => true
  | _ => false
def mid : Top → Bool
  | some .sep | some (.tag .c) | some (.tag .d) | none => true
  | _ => false
def hi : Top → Bool
  | some (.tag _) => true
  | _ => false

def select (i : Slot m) (f : Top → Cmd m) : Cmd m :=
  .branch i hi
    (.branch i mid (.branch i low (f (some (.tag .d))) (f (some (.tag .c))))
      (.branch i low (f (some (.tag .b))) (f (some (.tag .a)))))
    (.branch i mid (.branch i low (f none) (f (some .sep)))
      (.branch i low (f (some (.bit true))) (f (some (.bit false)))))

theorem selectOk {i : Slot m} {F : Stack → Mem} (h : Frame i F) (x : Stack)
    (f : Top → Cmd m) {r : Mem} {t : Nat} (e : Exec (f x.head?) (F x) r t) :
    Exec (select i f) (F x) r (t+3) := by
  unfold select
  cases hx : x.head? with
  | none =>
    rw [hx] at e
    exact .no (h.test x _ (by rw [hx];rfl)) (.yes (h.test x _ (by rw [hx];rfl))
      (.yes (h.test x _ (by rw [hx];rfl)) e))
  | some s =>
    rw [hx] at e
    cases s with
    | sep => exact .no (h.test x _ (by rw [hx];rfl)) (.yes (h.test x _ (by rw [hx];rfl))
        (.no (h.test x _ (by rw [hx];rfl)) e))
    | bit b =>
      cases b
      · exact .no (h.test x _ (by rw [hx];rfl)) (.no (h.test x _ (by rw [hx];rfl))
          (.no (h.test x _ (by rw [hx];rfl)) e))
      · exact .no (h.test x _ (by rw [hx];rfl)) (.no (h.test x _ (by rw [hx];rfl))
          (.yes (h.test x _ (by rw [hx];rfl)) e))
    | tag l =>
      cases l
      · exact .yes (h.test x _ (by rw [hx];rfl)) (.no (h.test x _ (by rw [hx];rfl))
          (.no (h.test x _ (by rw [hx];rfl)) e))
      · exact .yes (h.test x _ (by rw [hx];rfl)) (.no (h.test x _ (by rw [hx];rfl))
          (.yes (h.test x _ (by rw [hx];rfl)) e))
      · exact .yes (h.test x _ (by rw [hx];rfl)) (.yes (h.test x _ (by rw [hx];rfl))
          (.no (h.test x _ (by rw [hx];rfl)) e))
      · exact .yes (h.test x _ (by rw [hx];rfl)) (.yes (h.test x _ (by rw [hx];rfl))
          (.yes (h.test x _ (by rw [hx];rfl)) e))

def idle (i : Slot m) := Cmd.op i (fun _ => .stay)
def step (i j : Slot m) := select i fun s =>
  .thenDo (match s with | none => idle j | some a => put j a) (pop i)
def drain (i j : Slot m) := Cmd.loop i Option.isSome (step i j)

theorem idleOk {i : Slot m} {F : Stack → Mem} (h : Frame i F) (x : Stack) :
    Exec (idle i) (F x) (F x) 1 := by
  obtain ⟨a,z,l,e⟩ := h
  exact .op ⟨a,x,z,l,e _,e _⟩

theorem popOk {i : Slot m} {F : Stack → Mem} (h : Frame i F) (x : Stack) :
    Exec (pop i) (F x) (F x.tail) 1 := by
  obtain ⟨a,z,l,e⟩ := h
  exact .op ⟨a,x,z,l,e _,e _⟩

variable {i j : Slot m} {P : Stack → Stack → Mem}
theorem stepOk (h : Pair i j P) (s : Symbol) (x y : Stack) :
    Exec (step i j) (P (s :: x) y) (P x (s :: y)) 5 := by
  unfold step
  apply selectOk (h.fst y) (s :: x)
  exact .seq ((h.snd _).push _ _) ((h.fst _).drop _ _)

theorem emptyOk (h : Pair i j P) (y : Stack) :
    Exec (step i j) (P [] y) (P [] y) 5 := by
  unfold step
  apply selectOk (h.fst y) []
  exact .seq (idleOk (h.snd []) y) (popOk (h.fst y) [])

theorem drainOk (h : Pair i j P) (x y : Stack) :
    Exec (drain i j) (P x y) (P [] (x.reverse ++ y)) (6*x.length+1) := by
  induction x generalizing y with
  | nil => exact .exit ((h.fst _).test _ _ rfl)
  | cons s x ih =>
    rw [List.length_cons, List.reverse_cons,List.append_assoc,
      show 6*(x.length+1)+1 = 5+(6*x.length+1)+1 by omega]
    exact .iter ((h.fst _).test _ _ rfl) (stepOk h _ _ _) (ih (s :: y))


abbrev Layout := Stack → Stack → Stack → Stack → Stack → Mem
structure Five (i j f u v : Slot m) (C : Layout) : Prop where
  left : ∀ y b w, Pair i u (fun x z => C x y b z w)
  right : ∀ x b z, Pair j v (fun y w => C x y b z w)
  flag : ∀ x y z w, Frame f (fun b => C x y b z w)

variable {f u v : Slot m} {C : Layout}
def mark (b : Bool) : Stack := if b then [.sep] else []
def testMatch (j f : Slot m) (s : Top) :=
  Cmd.branch j (fun r => decide (s = r)) (idle f) (pop f)
def body (i j f u v : Slot m) :=
  Cmd.thenDo (select i (testMatch j f)) (.thenDo (step i u) (step j v))
def sweep (i j f u v : Slot m) :=
  Cmd.thenDo (.loop i Option.isSome (body i j f u v))
    (.thenDo (testMatch j f none) (drain j v))
def equal (i j f u v : Slot m) :=
  Cmd.thenDo (put f .sep) (.thenDo (sweep i j f u v) (.thenDo (drain u i) (drain v j)))

variable (h : Five i j f u v C)
include h
theorem testOk (x y z w : Stack) (b : Bool) (s : Top) :
    Exec (testMatch j f s) (C x y (mark b) z w)
      (C x y (mark (b && decide (s = y.head?))) z w) 2 := by
  by_cases he : s = y.head?
  · simp only [he,decide_true,Bool.and_true]
    exact .yes (((h.right _ _ _).fst _).test _ _ (by simp)) (idleOk (h.flag _ _ _ _) _)
  · simp only [he,decide_false,Bool.and_false]
    have hp := popOk (h.flag x y z w) (mark b)
    rw [show (mark b).tail = mark false by cases b <;> rfl] at hp
    exact .no (((h.right _ _ _).fst _).test _ _ (by simp [he])) hp

theorem bodyOk (x y z w : Stack) (b : Bool) (s : Symbol) :
    Exec (body i j f u v) (C (s :: x) y (mark b) z w)
      (C x y.tail (mark (b && decide (some s = y.head?))) (s :: z) (y.take 1 ++ w)) 15 := by
  have ht := selectOk ((h.left y (mark b) w).fst z) (s :: x) (testMatch j f)
    (testOk h (s :: x) y z w b (some s))
  refine Exec.seq ht (Exec.seq (d := 5) (stepOk (h.left _ _ _) s x z) ?_)
  cases y with
  | nil => exact emptyOk (h.right _ _ _) w
  | cons a y => exact stepOk (h.right _ _ _) a y w

omit h in
theorem unroll {i : Slot m} {g : Top → Bool} {p q : Cmd m} {a b d : Mem}
    {t r : Nat} (hs : Test i g a true) (hp : Exec p a b t)
    (he : Exec (.thenDo (.loop i g p) q) b d r) :
    Exec (.thenDo (.loop i g p) q) a d (t+r+1) := by
  cases he with
  | @seq _ _ _ _ _ l k hl hk =>
    rw [show t+(l+k)+1 = t+l+1+k by omega]
    exact .seq (.iter hs hp hl) hk

theorem sweepOk (x y z w : Stack) (b : Bool) :
    ∃ t, t ≤ 16*x.length+6*y.length+4 ∧
      Exec (sweep i j f u v) (C x y (mark b) z w)
        (C [] [] (mark (b && decide (x = y))) (x.reverse ++ z) (y.reverse ++ w)) t := by
  induction x generalizing y z w b with
  | nil =>
    have hg : (none : Top) = y.head? ↔ ([] : Stack) = y := by cases y <;> simp
    have ht := testOk h [] y z w b none
    simp only [hg] at ht
    refine ⟨1+(2+(6*y.length+1)),by simp; omega,?_⟩
    exact .seq (.exit (((h.left _ _ _).fst _).test [] _ rfl))
      (.seq ht (drainOk (h.right _ _ _) y w))
  | cons s x ih =>
    obtain ⟨t,ht,he⟩ := ih y.tail (s :: z) (y.take 1 ++ w) (b && decide (some s = y.head?))
    have hb : ((b && decide (some s = y.head?)) && decide (x = y.tail)) =
        (b && decide (s :: x = y)) := by
      cases y <;> simp [Bool.and_assoc] <;> rfl
    have hw : y.tail.reverse ++ (y.take 1 ++ w) = y.reverse ++ w := by
      cases y <;> simp
    rw [hb,hw] at he
    refine ⟨15+t+1,by rw [List.length_cons]; rw [List.length_tail] at ht; omega,?_⟩
    rw [List.reverse_cons,List.append_assoc]
    exact unroll (((h.left _ _ _).fst _).test _ _ rfl) (bodyOk h x y z w b s) he

theorem equalOk (x y : Stack) :
    ∃ t, t ≤ 22*x.length+12*y.length+7 ∧
      Exec (equal i j f u v) (C x y [] [] []) (C x y (mark (decide (x = y))) [] []) t := by
  obtain ⟨t,ht,he⟩ := sweepOk h x y [] [] true
  simp only [List.append_nil,Bool.true_and] at he
  have hx := drainOk (h.left [] (mark (decide (x = y))) y.reverse).swap x.reverse []
  have hy := drainOk (h.right x (mark (decide (x = y))) []).swap y.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at hx hy
  refine ⟨1+(t+((6*x.length+1)+(6*y.length+1))),by omega,?_⟩
  exact .seq ((h.flag _ _ _ _).push _ _) (.seq he (.seq hx hy))
end DBVM.EqTest

namespace DBVM.Rec
open Boundless.Curated.CS_E_DB_0052 DBFields

theorem wordInj (a b : List Bool) (x y : Stack) (h : word a ++ x = word b ++ y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | nil => cases b <;> simp [word] at h ⊢; exact h
  | cons c a ih =>
    cases b with
    | nil => simp [word] at h
    | cons d b =>
      change Symbol.bit c :: (word a ++ x) = Symbol.bit d :: (word b ++ y) at h
      obtain ⟨hc,ht⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := ih _ ht
      cases hc
      exact ⟨rfl,rfl⟩

theorem fmtInj (r t : Row) : fmt r = fmt t ↔ r = t := by
  refine ⟨fun he => ?_,congrArg _⟩
  obtain ⟨a,lab,c⟩ := r
  obtain ⟨d,e,f⟩ := t
  obtain ⟨rfl,hs⟩ := wordInj a d (.tag lab :: word c) (.tag e :: word f) he
  obtain ⟨hl,hv⟩ := List.cons.inj hs
  cases hl
  obtain ⟨rfl,_⟩ := wordInj c f [] [] (by rw [hv])
  rfl

theorem rowInj {n : Nat} (a b : Fact n) : row a = row b ↔ a = b := by
  obtain ⟨u,l,v⟩ := a
  obtain ⟨x,g,y⟩ := b
  simp [row,DBFields.inject,Fin.val_inj]

end DBVM.Rec

namespace DBVM.Unique
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest
variable {m : Nat}
def src (m : Nat) : Slot (m+9) := ⟨0, by omega⟩
def key (m : Nat) : Slot (m+9) := ⟨1, by omega⟩
def seen (m : Nat) : Slot (m+9) := ⟨2, by omega⟩
def tmp (m : Nat) : Slot (m+9) := ⟨3, by omega⟩
def cur (m : Nat) : Slot (m+9) := ⟨4, by omega⟩
def alt (m : Nat) : Slot (m+9) := ⟨5, by omega⟩
def same (m : Nat) : Slot (m+9) := ⟨6, by omega⟩
def revA (m : Nat) : Slot (m+9) := ⟨7, by omega⟩
def revB (m : Nat) : Slot (m+9) := ⟨8, by omega⟩
def fresh (m : Nat) : Slot (m+9) := ⟨9, by omega⟩

def cfg (a k s t x y b u v g : Stack) (z : Mem) : Mem :=
  a :: k :: s :: t :: x :: y :: b :: u :: v :: g :: z

theorem frame0 (k s t x y b u v g : Stack) (z : Mem) :
    Frame (src m) (fun a => cfg a k s t x y b u v g z) :=
  ⟨[],k :: s :: t :: x :: y :: b :: u :: v :: g :: z,rfl,fun _ => rfl⟩
theorem frame2 (a k t x y b u v g : Stack) (z : Mem) :
    Frame (seen m) (fun s => cfg a k s t x y b u v g z) :=
  ⟨[a,k],t :: x :: y :: b :: u :: v :: g :: z,rfl,fun _ => rfl⟩
theorem frame3 (a k s x y b u v g : Stack) (z : Mem) :
    Frame (tmp m) (fun t => cfg a k s t x y b u v g z) :=
  ⟨[a,k,s],x :: y :: b :: u :: v :: g :: z,rfl,fun _ => rfl⟩
theorem frame4 (a k s t y b u v g : Stack) (z : Mem) :
    Frame (cur m) (fun x => cfg a k s t x y b u v g z) :=
  ⟨[a,k,s,t],y :: b :: u :: v :: g :: z,rfl,fun _ => rfl⟩
theorem frame5 (a k s t x b u v g : Stack) (z : Mem) :
    Frame (alt m) (fun y => cfg a k s t x y b u v g z) :=
  ⟨[a,k,s,t,x],b :: u :: v :: g :: z,rfl,fun _ => rfl⟩
theorem frame6 (a k s t x y u v g : Stack) (z : Mem) :
    Frame (same m) (fun b => cfg a k s t x y b u v g z) :=
  ⟨[a,k,s,t,x,y],u :: v :: g :: z,rfl,fun _ => rfl⟩
theorem frame7 (a k s t x y b v g : Stack) (z : Mem) :
    Frame (revA m) (fun u => cfg a k s t x y b u v g z) :=
  ⟨[a,k,s,t,x,y,b],v :: g :: z,rfl,fun _ => rfl⟩
theorem frame8 (a k s t x y b u g : Stack) (z : Mem) :
    Frame (revB m) (fun v => cfg a k s t x y b u v g z) :=
  ⟨[a,k,s,t,x,y,b,u],g :: z,rfl,fun _ => rfl⟩
theorem frame9 (a k s t x y b u v : Stack) (z : Mem) :
    Frame (fresh m) (fun g => cfg a k s t x y b u v g z) :=
  ⟨[a,k,s,t,x,y,b,u,v],z,rfl,fun _ => rfl⟩
theorem pair04 (k s t y b u v g : Stack) (z : Mem) :
    Pair (src m) (cur m) (fun a x => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame0 _ _ _ _ _ _ _ _ _ _,fun _ => frame4 _ _ _ _ _ _ _ _ _ _⟩
theorem pair25 (a k t x b u v g : Stack) (z : Mem) :
    Pair (seen m) (alt m) (fun s y => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame2 _ _ _ _ _ _ _ _ _ _,fun _ => frame5 _ _ _ _ _ _ _ _ _ _⟩
theorem pair53 (a k s x b u v g : Stack) (z : Mem) :
    Pair (alt m) (tmp m) (fun y t => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame5 _ _ _ _ _ _ _ _ _ _,fun _ => frame3 _ _ _ _ _ _ _ _ _ _⟩
theorem pair35 (a k s x b u v g : Stack) (z : Mem) :
    Pair (tmp m) (alt m) (fun t y => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame3 _ _ _ _ _ _ _ _ _ _,fun _ => frame5 _ _ _ _ _ _ _ _ _ _⟩
theorem pair52 (a k t x b u v g : Stack) (z : Mem) :
    Pair (alt m) (seen m) (fun y s => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame5 _ _ _ _ _ _ _ _ _ _,fun _ => frame2 _ _ _ _ _ _ _ _ _ _⟩
theorem pair42 (a k t y b u v g : Stack) (z : Mem) :
    Pair (cur m) (seen m) (fun x s => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame4 _ _ _ _ _ _ _ _ _ _,fun _ => frame2 _ _ _ _ _ _ _ _ _ _⟩
theorem pair24 (a k t y b u v g : Stack) (z : Mem) :
    Pair (seen m) (cur m) (fun s x => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame2 _ _ _ _ _ _ _ _ _ _,fun _ => frame4 _ _ _ _ _ _ _ _ _ _⟩
theorem pair40 (k s t y b u v g : Stack) (z : Mem) :
    Pair (cur m) (src m) (fun x a => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame4 _ _ _ _ _ _ _ _ _ _,fun _ => frame0 _ _ _ _ _ _ _ _ _ _⟩
theorem pair47 (a k s t y b v g : Stack) (z : Mem) :
    Pair (cur m) (revA m) (fun x u => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame4 _ _ _ _ _ _ _ _ _ _,fun _ => frame7 _ _ _ _ _ _ _ _ _ _⟩
theorem pair58 (a k s t x b u g : Stack) (z : Mem) :
    Pair (alt m) (revB m) (fun y v => cfg a k s t x y b u v g z) :=
  ⟨fun _ => frame5 _ _ _ _ _ _ _ _ _ _,fun _ => frame8 _ _ _ _ _ _ _ _ _ _⟩

theorem five (a k s t g : Stack) (z : Mem) :
    Five (cur m) (alt m) (same m) (revA m) (revB m)
      (fun x y b u v => cfg a k s t x y b u v g z) :=
  ⟨fun _ _ _ => pair47 _ _ _ _ _ _ _ _ _,fun _ _ _ => pair58 _ _ _ _ _ _ _ _ _,
   fun _ _ _ _ => frame6 _ _ _ _ _ _ _ _ _ _⟩

def flag (m : Nat) := Cmd.thenDo
  (.branch (same m) Option.isSome (pop (fresh m)) (idle (fresh m))) (pop (same m))
def inspectOne (m : Nat) := Cmd.thenDo (one (seen m) (alt m))
  (.thenDo (equal (cur m) (alt m) (same m) (revA m) (revB m))
    (.thenDo (flag m) (one (alt m) (tmp m))))
def inspectAll (m : Nat) := Cmd.loop (seen m) Option.isSome (inspectOne m)
def st (a k : Stack) (z : Mem) (r : Row) (l w : List Row) (g : Bool) :=
  cfg a k (block l) (block w) (fmt (flip r)) [] [] [] [] (mark g) z

variable (a k : Stack) (z : Mem)

theorem flagOk (s t x y : Stack) (b g : Bool) :
    Exec (flag m) (cfg a k s t x y (mark b) [] [] (mark g) z)
      (cfg a k s t x y [] [] [] (mark (g && !b)) z) 3 := by
  unfold flag
  cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false]
  · exact .seq (.no ((frame6 _ _ _ _ _ _ _ _ _ _).test _ Option.isSome rfl)
      (idleOk (frame9 _ _ _ _ _ _ _ _ _ _) _)) (popOk (frame6 _ _ _ _ _ _ _ _ _ _) [])
  · have h := popOk (m := m+9) (frame9 a k s t x y (mark true) [] [] z) (mark g)
    rw [show (mark g).tail = mark false by cases g <;> rfl] at h
    exact .seq (.yes ((frame6 _ _ _ _ _ _ _ _ _ _).test _ Option.isSome rfl) h)
      (popOk (frame6 _ _ _ _ _ _ _ _ _ _) (mark true))

def len (r : Row) := (fmt r).length

theorem flipLen (r : Row) : (fmt (flip r)).length = len r := by
  rw [len,chars,chars]
  simp only [Rec.flip,List.length_reverse]
  omega
theorem price (r : Row) : cost r + 2 = 4*len r := by
  rw [cost,len,chars]; omega
theorem flipEq (r s : Row) : flip r = flip s ↔ r = s :=
  ⟨fun h => by simpa only [twice] using congrArg Rec.flip h,congrArg _⟩

theorem inspectOk (r s : Row) (l w : List Row) (g : Bool) :
    ∃ t, t+1 ≤ 22*len r+20*len s+11 ∧
      Exec (inspectOne m) (st a k z r (s :: l) w g)
        (st a k z r l (s :: w) (g && !decide (r = s))) t := by
  obtain ⟨t,ht,he⟩ := equalOk (five (m := m) a k (block l) (block w) (mark g) z)
    (fmt (flip r)) (fmt (flip s))
  simp only [fmtInj,flipEq] at he
  rw [flipLen,flipLen] at ht
  have hs := price s
  have hs' := price (flip s)
  rw [show len (flip s) = len s from flipLen s] at hs'
  have h1 := oneOk (pair25 (m := m) a k (block w) (fmt (flip r)) [] [] [] (mark g) z)
    s (block l) []
  have h2 := oneOk (pair53 (m := m) a k (block l) (fmt (flip r)) [] [] []
    (mark (g && !decide (r = s))) z) (flip s) [] (block w)
  simp only [List.append_nil,twice] at h1 h2
  refine ⟨cost s+(t+(3+cost (flip s))),by omega,?_⟩
  exact .seq h1 (.seq he (.seq (flagOk a k z _ _ _ _ _ _) h2))


def total (l : List Row) := (block l).length
theorem totalCons (s : Row) (l : List Row) : total (s :: l) = len s + total l :=
  List.length_append
theorem positive (s : Row) : 3 ≤ len s := by rw [len,chars]; omega
theorem notEmpty (s : Row) (l : List Row) :
    (block (s :: l)).head?.isSome = true := by
  have h := totalCons s l
  have p := positive s
  unfold total at h
  cases hb : block (s :: l) with
  | nil => rw [hb,List.length_nil] at h; omega
  | cons => rfl

theorem inspectAllOk (r : Row) (l w : List Row) (g : Bool) :
    ∃ t, t ≤ (22*len r+31)*total l+1 ∧
      Exec (inspectAll m) (st a k z r l w g)
        (st a k z r [] (l.reverse ++ w) (g && decide (r ∉ l))) t := by
  induction l generalizing w g with
  | nil =>
    rw [show (g && decide (r ∉ ([] : List Row))) = g by simp]
    exact ⟨1,by simp [total,block],.exit ((frame2 _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl)⟩
  | cons s l ih =>
    obtain ⟨p,hp,he⟩ := inspectOk (m := m) a k z r s l w g
    obtain ⟨q,hq,hh⟩ := ih (s :: w) (g && !decide (r = s))
    have hb : (g && decide (r ∉ s :: l)) =
        (g && !decide (r = s) && decide (r ∉ l)) := by
      by_cases h : r = s <;> simp [h]
    rw [hb,List.reverse_cons,List.append_assoc]
    refine ⟨p+q+1,?_,.iter ((frame2 _ _ _ _ _ _ _ _ _ _).test _ _ (notEmpty s l)) he hh⟩
    have hs := positive s
    have hm := Nat.mul_le_mul_left (22*len r) (show 1 ≤ len s by omega)
    rw [totalCons,Nat.mul_add,Nat.add_mul]
    omega

def restore (i j k : Slot m) := Cmd.loop i Option.isSome (.thenDo (one i j) (one j k))

theorem restoreOk {i j d : Slot m} {C : Stack → Stack → Stack → Mem}
    (h1 : ∀ y, Pair i j (fun x p => C x p y)) (h2 : ∀ x, Pair j d (C x))
    (l : List Row) (y : Stack) :
    ∃ t, t ≤ 9*total l+1 ∧ Exec (restore i j d) (C (block l) [] y)
      (C [] [] (block l.reverse ++ y)) t := by
  induction l generalizing y with
  | nil => exact ⟨1,by simp [total,block],.exit (((h1 y).fst []).test [] Option.isSome rfl)⟩
  | cons r l ih =>
    obtain ⟨t,ht,he⟩ := ih (fmt r ++ y)
    have ha := oneOk (h1 y) r (block l) []
    have hb := oneOk (h2 (block l)) (flip r) [] y
    simp only [List.append_nil,twice] at ha hb
    rw [show block (r :: l).reverse = block l.reverse ++ fmt r by simp [block],List.append_assoc]
    refine ⟨cost r+cost (flip r)+t+1,?_,
      .iter (((h1 y).fst []).test _ _ (notEmpty _ _)) (.seq ha hb) he⟩
    have p := price r
    have q := price (flip r)
    rw [show len (flip r) = len r from flipLen r] at q
    rw [totalCons]
    omega

theorem fullScan (r : Row) (l : List Row) :
    ∃ t, t ≤ (22*len r+40)*total l+2 ∧
      Exec (.thenDo (inspectAll m) (restore (tmp m) (alt m) (seen m)))
        (st a k z r l [] true) (st a k z r l [] (decide (r ∉ l))) t := by
  obtain ⟨p,hp,he⟩ := inspectAllOk (m := m) a k z r l [] true
  simp only [List.append_nil,Bool.true_and] at he
  let C := fun t y s => cfg a k s t (fmt (flip r)) y [] [] [] (mark (decide (r ∉ l))) z
  obtain ⟨q,hq,hh⟩ := restoreOk (i := tmp m) (j := alt m) (d := seen m) (C := C)
    (fun _ => pair35 _ _ _ _ _ _ _ _ _) (fun _ => pair52 _ _ _ _ _ _ _ _ _) l.reverse []
  rw [List.reverse_reverse,List.append_nil] at hh
  have hz : total l.reverse = total l := by
    unfold total block
    simp [List.length_flatMap]
  rw [hz] at hq
  refine ⟨p+q,?_,.seq he hh⟩
  rw [Nat.add_mul] at hp ⊢
  omega
end DBVM.Unique

namespace DBVM.Unique
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest
variable {m n : Nat}

def clear (i : Slot m) := Cmd.loop i Option.isSome (pop i)
theorem clearOk {i : Slot m} {F : Stack → Mem} (h : Frame i F) (x : Stack) :
    Exec (clear i) (F x) (F []) (2*x.length+1) := by
  induction x with
  | nil => exact .exit (h.test [] _ rfl)
  | cons s x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 1+(2*x.length+1)+1 by omega]
    exact .iter (h.test _ _ rfl) (h.drop s x) ih

def finish (m : Nat) := Cmd.branch (fresh m) Option.isSome
  (.thenDo (one (cur m) (seen m)) (pop (fresh m))) (clear (cur m))
def cycleRow (m : Nat) := Cmd.thenDo (one (src m) (cur m))
  (.thenDo (put (fresh m) .sep) (.thenDo
    (.thenDo (inspectAll m) (restore (tmp m) (alt m) (seen m))) (finish m)))
def uniqueRows (m : Nat) := Cmd.thenDo (.loop (src m) Option.isSome (cycleRow m))
  (restore (seen m) (cur m) (src m))

def add (r : Row) (l : List Row) := if r ∈ l then l else r :: l
def fold : List Row → List Row → List Row
  | [], l => l.reverse
  | r :: rs, l => fold rs (add r l)

def ready (k : Stack) (z : Mem) (rs l : List Row) :=
  cfg (block rs) k (block l) [] [] [] [] [] [] [] z

variable (k : Stack) (z : Mem)

theorem finishOk (rs : List Row) (r : Row) (l : List Row) :
    ∃ t, t ≤ 4*len r ∧ Exec (finish m) (st (block rs) k z r l [] (decide (r ∉ l)))
      (ready k z rs (add r l)) t := by
  have h := positive r
  by_cases he : r ∈ l
  · rw [add,ite_eq_left he,show decide (r ∉ l) = false by simp [he]]
    refine ⟨2*(fmt (flip r)).length+1+1,by rw [flipLen]; omega,?_⟩
    have hc := clearOk (frame4 (m := m) (block rs) k (block l) [] [] [] [] [] [] z) (fmt (flip r))
    exact .no ((frame9 _ _ _ _ _ _ _ _ _ _).test [] _ rfl) hc
  · rw [add,ite_eq_right he,show decide (r ∉ l) = true by simp [he]]
    have hi := oneOk (pair42 (m := m) (block rs) k [] [] [] [] [] (mark true) z)
      (flip r) [] (block l)
    simp only [twice,List.append_nil] at hi
    have ht := price (flip r)
    rw [show len (flip r) = len r from flipLen r] at ht
    refine ⟨cost (flip r)+1+1,by omega,?_⟩
    exact .yes ((frame9 _ _ _ _ _ _ _ _ _ _).test (mark true) Option.isSome rfl)
      (.seq hi (popOk (frame9 _ _ _ _ _ _ _ _ _ _) (mark true)))

def charge (L : Nat) := (22*L+40)*L+8*L+7

theorem cycleOk (rs : List Row) (r : Row) (l : List Row) (L : Nat)
    (hr : len r ≤ L) (hl : total l ≤ L) :
    ∃ t, t+1 ≤ charge L ∧ Exec (cycleRow m) (ready k z (r :: rs) l)
      (ready k z rs (add r l)) t := by
  have h := oneOk (pair04 (m := m) k (block l) [] [] [] [] [] [] z) r (block rs) []
  rw [List.append_nil] at h
  obtain ⟨p,hp,he⟩ := fullScan (m := m) (block rs) k z r l
  obtain ⟨q,hq,hf⟩ := finishOk (m := m) k z rs r l
  refine ⟨cost r+(1+(p+q)),?_,.seq h (.seq ((frame9 _ _ _ _ _ _ _ _ _ _).push .sep [])
    (.seq he hf))⟩
  have hm := Nat.mul_le_mul (show 22*len r+40 ≤ 22*L+40 by omega) hl
  have hn := price r
  unfold charge
  omega

theorem foldOk (rs l : List Row) (L : Nat) (h : total rs + total l ≤ L) :
    ∃ t, t ≤ charge L * rs.length + 9*L+2 ∧
      Exec (uniqueRows m) (ready k z rs l) (ready k z (fold rs l) []) t := by
  induction rs generalizing l with
  | nil =>
    let C := fun s x a => cfg a k s [] x [] [] [] [] [] z
    obtain ⟨t,ht,he⟩ := restoreOk (i := seen m) (j := cur m) (d := src m) (C := C)
      (fun _ => pair24 _ _ _ _ _ _ _ _ _) (fun _ => pair40 _ _ _ _ _ _ _ _ _) l []
    rw [List.append_nil] at he
    refine ⟨1+t,by simp only [List.length_nil,Nat.mul_zero];omega,?_⟩
    exact .seq (.exit ((frame0 _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl)) he
  | cons r rs ih =>
    rw [totalCons] at h
    have hd : total rs+total (add r l) ≤ L := by
      unfold add
      split
      · omega
      · rw [totalCons];omega
    obtain ⟨p,hp,hc⟩ := cycleOk (m := m) k z rs r l L (by omega) (by omega)
    obtain ⟨t,ht,he⟩ := ih _ hd
    rw [List.length_cons,Nat.mul_succ]
    refine ⟨p+t+1,by omega,?_⟩
    exact unroll ((frame0 _ _ _ _ _ _ _ _ _ _).test _ _ (notEmpty r rs)) hc he

theorem rowsBound (rs : List Row) : rs.length ≤ total rs := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [totalCons,List.length_cons]
    have h := positive r
    omega

theorem poly (L : Nat) : charge L * L + 9*L+2 ≤ 100*(L+1)^3 := by
  have hc : charge L ≤ 80*(L+1)^2 := by
    rw [charge,Nat.add_mul,Nat.mul_assoc,Nat.pow_two,Nat.add_mul,Nat.mul_add L L 1,
      Nat.mul_one,Nat.one_mul]
    omega
  have hm := Nat.mul_le_mul hc (Nat.le_succ L)
  rw [Nat.mul_assoc,← Nat.pow_succ] at hm
  change charge L * L ≤ 80*(L+1)^3 at hm
  have hl : L+1 ≤ (L+1)^3 := by
    simpa using Nat.pow_le_pow_right (n := L+1) (i := 1) (j := 3) (by omega) (by omega)
  omega

theorem uniqueOk (rs : List Row) :
    ∃ t, t ≤ 100*(total rs+1)^3 ∧
      Exec (uniqueRows m) (ready k z rs []) (ready k z (fold rs []) []) t := by
  obtain ⟨t,ht,he⟩ := foldOk (m := m) k z rs [] (total rs) (Nat.le_refl _)
  have hm := Nat.mul_le_mul_left (charge (total rs)) (rowsBound rs)
  exact ⟨t,Nat.le_trans (by omega) (poly (total rs)),he⟩

open DBInputAudit
theorem beq (e f : Fact n) : (G e == G f) = true ↔ e = f := by
  obtain ⟨i,l,j⟩ := e
  obtain ⟨x,h,y⟩ := f
  have he : (G ⟨i,l,j⟩ == G ⟨x,h,y⟩) =
      ((i == x) && ((revLabel l == revLabel h) && (j == y))) := by rfl
  rw [he]
  have hl : (revLabel l == revLabel h) = true ↔ l = h := by
    cases l <;> cases h <;> decide
  simp [Bool.and_eq_true,hl]

theorem anyRow (e : Fact n) (d : Database n) :
    (d.map G).any (fun f => G e == f) = true ↔ row e ∈ d.map row := by
  simp [List.any_eq_true,List.mem_map,beq,rowInj]

theorem normalized (d l : Database n) :
    ∃ out : Database n, fold (d.map row) (l.map row) = out.map row ∧
      List.eraseDupsBy.loop (fun x y => x == y) (d.map G) (l.map G) = out.map G := by
  induction d generalizing l with
  | nil => exact ⟨l.reverse,by simp [fold],by simp [List.eraseDupsBy.loop.eq_1]⟩
  | cons e d ih =>
    rw [List.map_cons,List.map_cons,fold,add,List.eraseDupsBy.loop.eq_2]
    cases h : (l.map G).any (fun f => G e == f) with
    | false =>
      rw [ite_eq_right (show row e ∉ l.map row from fun hm => by
        have h' := (anyRow e l).mpr hm;rw [h] at h';contradiction)]
      exact ih (e :: l)
    | true =>
      rw [ite_eq_left ((anyRow e l).mp h)]
      exact ih l

theorem dbOk (d : Database n) :
    ∃ (out : Database n) (t : Nat), out.map G = Reserve.W22DB.RPQResilience.normalize (d.map G) ∧
      t ≤ 100*((d.flatMap encodeFact).length+1)^3 ∧
      Exec (uniqueRows m) (ready k z (d.map row) []) (ready k z (out.map row) []) t := by
  obtain ⟨out,he,ho⟩ := normalized d []
  obtain ⟨t,ht,hx⟩ := uniqueOk (m := m) k z (d.map row)
  rw [List.map_nil] at he
  rw [he] at hx
  rw [fromDB]
  exact ⟨out,t,ho.symm,ht,hx⟩
end DBVM.Unique

namespace DBVM.Emit
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Unique DBFields
variable {m n : Nat}
def twiceStep (i j d : Slot m) := select i fun s =>
  match s with
  | none => idle i
  | some a => .thenDo (put j a) (.thenDo (put d a) (pop i))
def dup (i j d : Slot m) := Cmd.loop i Option.isSome (twiceStep i j d)
def emit (j i d : Slot m) (l : Label) :=
  Cmd.thenDo (drain j i) (.thenDo (dup i j d) (put d (.tag l)))

variable {i j d : Slot m} {C : Stack → Stack → Stack → Mem}
variable (h1 : ∀ y, Pair i j (fun t x => C t x y)) (h2 : ∀ t x, Frame d (C t x))
include h1 h2

theorem twiceOk (a : Symbol) (t x y : Stack) :
    Exec (twiceStep i j d) (C (a :: t) x y) (C t (a :: x) (a :: y)) 6 := by
  unfold twiceStep
  apply selectOk ((h1 y).fst x) (a :: t)
  exact .seq (((h1 y).snd _).push a x)
    (.seq ((h2 _ _).push a y) (((h1 _).fst _).drop a t))

theorem dupOk (t x y : Stack) :
    Exec (dup i j d) (C t x y) (C [] (t.reverse ++ x) (t.reverse ++ y)) (7*t.length+1) := by
  induction t generalizing x y with
  | nil => exact .exit (((h1 _).fst _).test [] _ rfl)
  | cons a t ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      show 7*(t.length+1)+1 = 6+(7*t.length+1)+1 by omega]
    exact .iter (((h1 _).fst _).test _ _ rfl) (twiceOk h1 h2 _ _ _ _) (ih _ _)

theorem emitOk (x y : Stack) (l : Label) :
    Exec (emit j i d l) (C [] x y) (C [] x (.tag l :: (x ++ y))) (13*x.length+3) := by
  have ha := drainOk (h1 y).swap x []
  have hb := dupOk h1 h2 x.reverse [] y
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at ha hb
  rw [show 13*x.length+3 = 6*x.length+1+(7*x.length+1+1) by omega]
  exact .seq ha (.seq hb ((h2 _ _).push _ _))

omit h1 h2
def tip (d : Slot m) (b : Bool) := Cmd.thenDo (put d .sep) (put d (.bit b))

theorem tipOk {F : Stack → Mem} (h : Frame d F) (b : Bool) (y : Stack) :
    Exec (tip d b) (F y) (F (.bit b :: .sep :: y)) 2 :=
  .seq (h.push _ _) (h.push _ _)

inductive Part where
  | ext (b : Bool)
  | fromX (l : Label)
  | fromY (l : Label)

def bytes (x y : Stack) : Part → Stack
  | .ext b => [.bit b,.sep]
  | .fromX l => .tag l :: x
  | .fromY l => .tag l :: y
def make (m : Nat) : Part → Cmd (m+9)
  | .ext b => tip (src m) b
  | .fromX l => emit (cur m) (alt m) (src m) l
  | .fromY l => emit (tmp m) (alt m) (src m) l
def delay (x y : Stack) : Part → Nat
  | .ext _ => 2
  | .fromX _ => 13*x.length+3
  | .fromY _ => 13*y.length+3
def env (k : Stack) (z : Mem) (s x y a : Stack) :=
  cfg a k s y x [] [] [] [] [] z

variable (k : Stack) (z : Mem)
theorem makeOk (s x y a : Stack) (r : Part) :
    Exec (make m r) (env k z s x y a) (env k z s x y (bytes x y r ++ a)) (delay x y r) := by
  cases r with
  | ext b => exact tipOk (frame0 _ _ _ _ _ _ _ _ _ _) b a
  | fromX l =>
    let D := fun t w o => cfg o k s y w t [] [] [] [] z
    have hp (o) : Pair (alt m) (cur m) (fun t w => D t w o) :=
      ⟨fun _ => frame5 _ _ _ _ _ _ _ _ _ _,fun _ => frame4 _ _ _ _ _ _ _ _ _ _⟩
    exact emitOk (C := D) hp (fun _ _ => frame0 _ _ _ _ _ _ _ _ _ _) x a l
  | fromY l =>
    let D := fun t w o => cfg o k s w x t [] [] [] [] z
    exact emitOk (C := D) (fun _ => pair53 _ _ _ _ _ _ _ _ _)
      (fun _ _ => frame0 _ _ _ _ _ _ _ _ _ _) y a l

def assembleParts (m : Nat) : List Part → Cmd (m+9)
  | [] => idle (src m)
  | p :: ps => .thenDo (assembleParts m ps) (make m p)
def duration (x y : Stack) : List Part → Nat
  | [] => 1
  | p :: ps => duration x y ps + delay x y p

theorem partsOk (s x y a : Stack) (ps : List Part) :
    Exec (assembleParts m ps) (env k z s x y a)
      (env k z s x y (ps.flatMap (bytes x y) ++ a)) (duration x y ps) := by
  induction ps with
  | nil => exact idleOk (frame0 _ _ _ _ _ _ _ _ _ _) a
  | cons p ps ih =>
    rw [List.flatMap_cons,List.append_assoc]
    exact .seq ih (makeOk k z _ _ _ _ p)

def parts : Label → List Part
  | .a => [.fromY .a,.ext true]
  | .b => [.ext false,.fromY .c,.fromY .b,.fromX .a]
  | .c => [.fromX .c,.fromX .b,.fromX .b,.fromY .d]
  | .d => [.fromX .d,.ext true]

def arcRow (r : Row) := (parts r.l).flatMap (bytes (word r.u) (word r.v))
def finishRow (m : Nat) (l : Label) :=
  Cmd.thenDo (pop (seen m)) (.thenDo (move (seen m) (cur m))
    (.thenDo (assembleParts m (parts l)) (.thenDo (clear (cur m)) (clear (tmp m)))))
def lab : Top → Label
  | some (.tag l) => l
  | _ => .a
def emitRow (m : Nat) := Cmd.thenDo (move (seen m) (tmp m))
  (select (seen m) (fun e => finishRow m (lab e)))

def rest (k : Stack) (z : Mem) (s y a : Stack) := env k z s [] y a
def work (k : Stack) (z : Mem) (s a : Stack) := rest k z s [] a
def ticks (r : Row) := 1+(4*r.u.length+3+(duration (word r.u) (word r.v) (parts r.l)+
    (2*(word r.u).length+1+(2*(word r.v).length+1))))
def spent (r : Row) := 4*r.v.length+3+(ticks r+3)

theorem restOk (r : Row) (s a : Stack) :
    Exec (finishRow m r.l) (rest k z (.tag r.l :: (word r.u.reverse ++ s)) (word r.v) a)
      (work k z s (arcRow r ++ a)) (ticks r) := by
  have hx := moveOk (pair24 (m := m) a k (word r.v) [] [] [] [] [] z) r.u.reverse s []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at hx
  have he := partsOk (m := m) k z s (word r.u) (word r.v) a (parts r.l)
  exact .seq ((frame2 _ _ _ _ _ _ _ _ _ _).drop _ _)
    (.seq hx (.seq he (.seq (clearOk (frame4 _ _ _ _ _ _ _ _ _ _) (word r.u))
      (clearOk (frame3 _ _ _ _ _ _ _ _ _ _) (word r.v)))))

theorem rowOk (r : Row) (s a : Stack) :
    Exec (emitRow m) (work k z (fmt (flip r) ++ s) a) (work k z s (arcRow r ++ a)) (spent r) := by
  let D := fun w y => rest k z w y a
  have hp : Pair (seen m) (tmp m) D :=
    ⟨fun _ => frame2 _ _ _ _ _ _ _ _ _ _,fun _ => frame3 _ _ _ _ _ _ _ _ _ _⟩
  have hy := moveOk hp r.v.reverse (.tag r.l :: (word r.u.reverse ++ s)) []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at hy
  simp only [fmt,Rec.flip,List.append_assoc,List.cons_append]
  exact .seq hy (selectOk (hp.fst (word r.v)) _ (fun e => finishRow m (lab e)) (restOk k z r s a))

theorem emitCost (r : Row) : spent r+1 ≤ 100*len r := by
  obtain ⟨u,l,v⟩ := r
  cases l <;> simp only [spent,ticks,parts,delay,duration,len,chars,word,List.length_append,
    List.length_map,List.length_cons,List.length_nil] <;> omega

theorem arcCost (r : Row) : (arcRow r).length ≤ 4*len r := by
  obtain ⟨u,l,v⟩ := r
  cases l <;> simp [arcRow,parts,bytes,len,chars,word] <;> omega
end DBVM.Emit

namespace DBVM.Network
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.Unique DBVM.Emit DBFields
open Even104DB (Node Arc arcs)
open DBInputAudit (G)
variable {n m : Nat}

def node : Node n → Stack
  | .source => [.bit false,.sep]
  | .sink => [.bit true,.sep]
  | .left x => .tag .a :: word (bits x.val)
  | .middle x => .tag .b :: word (bits x.val)
  | .aux x => .tag .c :: word (bits x.val)
  | .right x => .tag .d :: word (bits x.val)
def arc (e : Arc n) := node e.1 ++ node e.2
def graph (a : List (Arc n)) := a.flatMap arc
def net (db : Database n) := (Reserve.W22DB.RPQResilience.normalize (db.map G)).flatMap arcs

theorem nodeInj (x y : Node n) : node x = node y ↔ x = y := by
  have hw (i j : Fin n) : word (bits i.val) = word (bits j.val) ↔ i = j := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    have hb := (wordInj _ _ [] [] (congrArg (fun s : Stack => s ++ []) h)).1
    exact Fin.ext ((DBFields.inject _ _).mp hb)
  cases x <;> cases y <;> simp [node,hw]

theorem arcsOk (e : Fact n) : arcRow (row e) = graph (arcs (G e)) := by
  obtain ⟨x,l,y⟩ := e
  cases l <;> simp [arcRow,parts,bytes,row,graph,arc,arcs,G,DBInputAudit.revLabel,node]

theorem graphOk (db : Database n) :
    (db.map row).flatMap arcRow = graph ((db.map G).flatMap arcs) := by
  induction db with
  | nil => rfl
  | cons e db ih =>
    rw [List.map_cons,List.map_cons,List.flatMap_cons,List.flatMap_cons,arcsOk,ih]
    exact (List.flatMap_append).symm

theorem flipTotal (l : List Row) : total l.reverse = total l := by
  simp [total,block,List.length_flatMap]

theorem foldTotal (rs l : List Row) : total (fold rs l) ≤ total rs + total l := by
  induction rs generalizing l with
  | nil => rw [fold,flipTotal];omega
  | cons r rs ih =>
    rw [fold,totalCons]
    apply Nat.le_trans (ih _)
    unfold add
    split
    · omega
    · rw [totalCons];omega

theorem linear (rs : List Row) : (rs.flatMap arcRow).length ≤ 4*total rs := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,totalCons]
    have p := arcCost r
    omega

def process (m : Nat) := Cmd.loop (seen m) Option.isSome (emitRow m)
def convert (m : Nat) := Cmd.thenDo (allRows (src m) (seen m)) (process m)
def prepare (m : Nat) := Cmd.thenDo (uniqueRows m) (convert m)

variable (k : Stack) (z : Mem)
theorem processOk (rs : List Row) (a : Stack) :
    ∃ t, t ≤ 100*total rs+1 ∧
      Exec (process m) (work k z (block (rs.map Rec.flip)) a)
        (work k z [] (rs.reverse.flatMap arcRow ++ a)) t := by
  induction rs generalizing a with
  | nil => exact ⟨1,by simp [total,block],.exit ((frame2 _ _ _ _ _ _ _ _ _ _).test [] _ rfl)⟩
  | cons r rs ih =>
    obtain ⟨t,ht,he⟩ := ih (arcRow r ++ a)
    rw [totalCons,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,List.map_cons]
    have hr := emitCost r
    exact ⟨spent r+t+1,by omega,.iter
      ((frame2 _ _ _ _ _ _ _ _ _ _).test _ _ (notEmpty (flip r) (rs.map Rec.flip)))
      (rowOk k z r (block (rs.map Rec.flip)) a) he⟩

theorem convertOk (rs : List Row) :
    ∃ t, t ≤ 104*total rs+2 ∧ Exec (convert m)
      (ready k z rs []) (work k z [] (rs.flatMap arcRow)) t := by
  let D := fun a s => work k z s a
  have hp : Pair (src m) (seen m) D :=
    ⟨fun _ => frame0 _ _ _ _ _ _ _ _ _ _,fun _ => frame2 _ _ _ _ _ _ _ _ _ _⟩
  have ha := scanOk hp rs []
  rw [List.append_nil] at ha
  obtain ⟨t,ht,he⟩ := processOk (m := m) k z rs.reverse []
  rw [List.reverse_reverse,List.append_nil] at he
  rw [flipTotal] at ht
  have hb : time rs + rs.length = 4*total rs+1 := scanCost rs
  exact ⟨time rs+t,by omega,.seq ha he⟩

theorem raw (db : Database n) :
    (graph (net db)).length ≤ 4*(db.flatMap encodeFact).length ∧
      ∃ t, t ≤ 100*((db.flatMap encodeFact).length+1)^3+104*(db.flatMap encodeFact).length+2 ∧
        Exec (prepare m) (ready k z (db.map row) []) (work k z [] (graph (net db))) t := by
  obtain ⟨out,hf,hn⟩ := normalized db []
  rw [List.map_nil] at hf
  have hg : graph (net db) = (fold (db.map row) []).flatMap arcRow := by
    rw [hf,graphOk]
    exact congrArg (fun d => graph (d.flatMap arcs)) hn
  have hsz : total (fold (db.map row) []) ≤ total (db.map row) := foldTotal _ []
  rw [hg,fromDB]
  obtain ⟨t,ht,he⟩ := uniqueOk (m := m) k z (db.map row)
  obtain ⟨p,hp,hc⟩ := convertOk (m := m) k z (fold (db.map row) [])
  refine ⟨Nat.le_trans (linear _) (Nat.mul_le_mul_left 4 hsz), t+p, ?_,.seq he hc⟩
  unfold total at ht hsz hp
  omega

def loaded (m : Nat) (a : List (Arc n)) (budget : Nat) :=
  graph a :: Header.little budget :: List.replicate (m+8) []

theorem prepareOk (db : Database n) (budget : Nat) :
    (graph (net db)).length ≤ 4*(encode db budget).length ∧
      ∃ t, t ≤ 206*((encode db budget).length+1)^3 ∧
        Exec (prepare m) (Header.layout (m+8) db budget) (loaded m (net db) budget) t := by
  obtain ⟨hs,t,ht,he⟩ := raw (m := m) (Header.little budget) (List.replicate m []) db
  have hl : (db.flatMap encodeFact).length ≤ (encode db budget).length := by
    rw [encode,List.length_append]; omega
  have hx : (encode db budget).length+1 ≤ ((encode db budget).length+1)^3 := by
    simpa using Nat.pow_le_pow_right (n := (encode db budget).length+1)
      (i := 1) (j := 3) (by omega) (by omega)
  have hh := Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) 3
  refine ⟨by omega,t,by omega,?_⟩
  rw [Header.layout,fromDB]
  exact he

def FlowCode (p : Cmd (m+9)) (c d : Nat) : Prop :=
  ∀ (n : Nat) (a : List (Arc n)) (budget : Nat), ∃ (t : Nat) (x : Stack) (z : Mem),
    t ≤ c*((graph a).length+1)^d ∧
      Exec p (loaded m a budget) (x :: Header.little budget ::
        Bound.unary (DBFlow.value a) :: [] :: z) t

theorem chargeBoth (L M c d t p : Nat) (h : M ≤ 4*L)
    (ht : t ≤ 206*(L+1)^3) (hp : p ≤ c*(M+1)^d) :
    t+p ≤ (206+c*4^d)*(L+1)^(d+3) := by
  have ha := Nat.pow_le_pow_left (show M+1 ≤ 4*(L+1) by omega) d
  rw [Nat.mul_pow] at ha
  have hb := Nat.pow_le_pow_right (n := L+1) (i := d) (j := d+3) (by omega) (by omega)
  have hd := Nat.pow_le_pow_right (n := L+1) (i := 3) (j := d+3) (by omega) (by omega)
  rw [Nat.add_mul,Nat.mul_assoc c]
  exact Nat.add_le_add (Nat.le_trans ht (Nat.mul_le_mul_left _ hd))
    (Nat.le_trans hp (Nat.mul_le_mul_left c (Nat.le_trans ha (Nat.mul_le_mul_left _ hb))))

theorem link (p : Cmd (m+9)) (c d : Nat) (h : FlowCode p c d) :
    Link.Computes (m := m+6) (.thenDo (prepare m) p) (206+c*4^d) (d+3) := by
  intro n db budget
  obtain ⟨hm,t,ht,he⟩ := prepareOk (m := m) db budget
  obtain ⟨r,x,z',hr,hx⟩ := h n (net db) budget
  exact ⟨t+r,x,z',chargeBoth _ _ _ _ _ _ hm ht hr,.seq he hx⟩

theorem sufficient (p : Cmd (m+9)) (c d : Nat) (h : FlowCode p c d) : OpenProblem :=
  Link.sufficient _ _ _ (link p c d h)
end DBVM.Network

namespace DBVM.Outer
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Network DBVM.Unique DBVM.Rec
open DBFlow (grow grow_ok value_iff)
open Even104DB (Arc Node Cut)
variable {n m : Nat}

theorem perm {a b : List (Arc n)} (h : a.Perm b) :
    (graph a).length = (graph b).length := by
  unfold graph
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons,List.length_append,ih]
  | swap => simp only [List.flatMap_cons,List.length_append]; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem mass (fuel : Nat) (w : List (Node n)) (a : List (Arc n)) (x : Node n)
    (b : List (Arc n)) (h : grow fuel w a = some (x,b)) :
    (graph b).length = (graph a).length := by
  induction fuel generalizing w a x b with
  | zero => simp [grow] at h
  | succ f ih =>
    rw [grow] at h
    split at h
    · cases h; rfl
    · cases he : a.find? (DBFlow.front w) with
      | none => rw [he] at h; contradiction
      | some e =>
        obtain ⟨u,v⟩ := e
        rw [he] at h
        dsimp only at h
        cases hr : grow f (v :: w) (a.erase (u,v)) with
        | none => rw [hr] at h; contradiction
        | some p =>
          obtain ⟨y,t⟩ := p
          rw [hr] at h
          have ht := ih _ _ _ _ hr
          have hp := perm (List.perm_cons_erase (List.mem_of_find?_eq_some he))
          rw [hp]
          dsimp only at h
          split at h <;> cases h <;>
            simp only [graph,List.flatMap_cons,List.length_append,arc] at ht ⊢ <;> omega

def seek (a : List (Arc n)) := grow (a.length+1) [.source] a

theorem fail (a : List (Arc n)) (h : seek a = none) : DBFlow.value a = 0 := by
  have hg := grow_ok (a.length+1) [.source] a (by simp) (by omega)
  unfold seek at h
  rw [h] at hg
  obtain ⟨s,hz,_⟩ := hg
  exact Nat.eq_zero_of_le_zero ((value_iff a 0).mpr ⟨s,Nat.le_of_eq hz⟩)

theorem decrease (a b : List (Arc n)) (x : Node n) (h : seek a = some (x,b)) :
    DBFlow.value a = DBFlow.value b + 1 := by
  have hg := grow_ok (a.length+1) [.source] a (by simp) (by omega)
  unfold seek at h
  rw [h] at hg
  obtain ⟨hx,_,hs⟩ := hg
  simp only [List.mem_singleton] at hx
  subst x
  have hc (s : Cut n) : DBFlow.cost s a = DBFlow.cost s b + 1 := hs s
  obtain ⟨s,hsa⟩ := (value_iff a _).mp (Nat.le_refl _)
  obtain ⟨t,htb⟩ := (value_iff b _).mp (Nat.le_refl _)
  have ha := (value_iff a _).mpr (show ∃ u, DBFlow.cost u a ≤ DBFlow.cost t a from ⟨_,Nat.le_refl _⟩)
  have hb := (value_iff b _).mpr (show ∃ u, DBFlow.cost u b ≤ DBFlow.cost s b from ⟨_,Nat.le_refl _⟩)
  rw [hc] at hsa ha
  omega

theorem small (a : List (Arc n)) : DBFlow.value a ≤ (graph a).length := by
  apply (value_iff _ _).mpr
  refine ⟨DBSizeAudit.shore [],Nat.le_trans (List.length_filter_le _ _) ?_⟩
  induction a with
  | nil => exact Nat.zero_le _
  | cons e a ih =>
    have h : 1 ≤ (node e.1).length := by cases e.1 <;> simp [node]
    unfold graph at ih ⊢
    rw [List.flatMap_cons,List.length_append,arc,List.length_append,List.length_cons]
    omega

def readyA (m : Nat) (a : List (Arc n)) (k r : Nat) : Mem :=
  graph a :: Header.little k :: Bound.unary r :: [.sep] :: List.replicate (m+6) []
def doneA (k r : Nat) (s : Stack) (z : Mem) : Mem :=
  s :: Header.little k :: Bound.unary r :: [] :: z

def Once (p : Cmd (m+9)) (c d : Nat) : Prop :=
  ∀ (n : Nat) (a : List (Arc n)) (k r : Nat), ∃ t,
    t ≤ c*((graph a).length+1)^d ∧
    match seek a with
    | none => ∃ (s : Stack) (z : Mem), Exec p (readyA m a k r) (doneA k r s z) t
    | some (_,b) => Exec p (readyA m a k r) (readyA m b k (r+1)) t

def runLoop (p : Cmd (m+9)) := Cmd.loop (tmp m) Option.isSome p
def countFlow (p : Cmd (m+9)) := Cmd.thenDo (put (tmp m) .sep) (runLoop p)

theorem loopOk {p : Cmd (m+9)} {c d : Nat} (ok : Once p c d) (k : Nat)
    (a : List (Arc n)) (r : Nat) :
    ∃ (t : Nat) (s : Stack) (z : Mem),
      t ≤ (DBFlow.value a+1)*(c*((graph a).length+1)^d+1)+1 ∧
      Exec (runLoop p) (readyA m a k r) (doneA k (r+DBFlow.value a) s z) t := by
  generalize h : DBFlow.value a = l
  induction l using Nat.strongRecOn generalizing a r with
  | ind l ih =>
    obtain ⟨t,ht,he⟩ := ok n a k r
    have hg : Test (tmp m) Option.isSome (readyA m a k r) true :=
      ⟨[graph a,Header.little k,Bound.unary r],[.sep],List.replicate (m+6) [],rfl,rfl,rfl⟩
    cases hs : seek a with
    | none =>
      rw [hs] at he
      obtain ⟨s,z,hp⟩ := he
      rw [← h,fail _ hs,Nat.zero_add,Nat.one_mul,Nat.add_zero]
      exact ⟨t+1+1,s,z,by omega,.iter hg hp
        (.exit ⟨[s,Header.little k,Bound.unary r],[],z,rfl,rfl,rfl⟩)⟩
    | some pair =>
      obtain ⟨x,b⟩ := pair
      rw [hs] at he
      have hd := decrease a b x hs
      obtain ⟨u,s,z,hu,hb⟩ := ih (DBFlow.value b) (by omega) b (r+1) rfl
      rw [mass _ _ _ _ _ (show grow (a.length+1) [.source] a = some (x,b) from hs)] at hu
      rw [show r+1+DBFlow.value b = r+l by omega] at hb
      refine ⟨t+u+1,s,z,?_,.iter hg he hb⟩
      rw [← h,hd,Nat.succ_mul (DBFlow.value b+1)]
      omega

theorem upper (L v t c d : Nat) (hl : v ≤ L)
    (ht : t ≤ (v+1)*(c*(L+1)^d+1)+1) : 1+t ≤ (c+3)*(L+1)^(d+1) := by
  have hm := Nat.mul_le_mul_right (c*(L+1)^d+1) (Nat.succ_le_succ hl)
  change (v+1)*(c*(L+1)^d+1) ≤ (L+1)*(c*(L+1)^d+1) at hm
  rw [Nat.mul_add (L+1),Nat.mul_one,Nat.mul_left_comm (L+1) c,
    Nat.mul_comm (L+1) ((L+1)^d),← Nat.pow_succ] at hm
  change (v+1)*(c*(L+1)^d+1) ≤ c*(L+1)^(d+1)+(L+1) at hm
  have h : L+1 ≤ (L+1)^(d+1) := by
    simpa using Nat.pow_le_pow_right (n := L+1) (i := 1) (j := d+1) (by omega) (by omega)
  rw [Nat.add_mul]
  omega

theorem machine {p : Cmd (m+9)} {c d : Nat} (ok : Once p c d) :
    FlowCode (countFlow p) (c+3) (d+1) := by
  intro n a k
  obtain ⟨t,s,z,ht,he⟩ := loopOk ok k a 0
  rw [Nat.zero_add] at he
  exact ⟨1+t,s,z,upper _ _ _ _ _ (small a) ht,.seq
    (.op ⟨[graph a,Header.little k,[]],[],List.replicate (m+6) [],rfl,rfl,rfl⟩) he⟩

theorem sufficient {p : Cmd (m+9)} {c d : Nat} (ok : Once p c d) : OpenProblem :=
  Network.sufficient _ _ _ (machine ok)
end DBVM.Outer

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}

abbrev OpCode := Cmd 19
abbrev Reg := Slot 19

def E (p : OpCode) (s r : Mem) (b : Nat) := ∃ t, t ≤ b ∧ Exec p s r t
variable {p q : OpCode} {s r w : Mem} {b c : Nat} {i j d : Reg} {g : Top → Bool}

theorem unitE (h : Exec p s r b) : E p s r b := ⟨b,Nat.le_refl _,h⟩
theorem E.weaken (h : E p s r b) (le : b ≤ c) : E p s r c := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t,Nat.le_trans ht le,e⟩
theorem E.seq (h : E p s r b) (k : E q r w c) : E (.thenDo p q) s w (b+c) := by
  obtain ⟨t,ht,e⟩ := h
  obtain ⟨u,hu,f⟩ := k
  exact ⟨t+u,Nat.add_le_add ht hu,.seq e f⟩
theorem E.yes (h : Test i g s true) (e : E p s r b) : E (.branch i g p q) s r (b+1) := by
  obtain ⟨t,ht,a⟩ := e
  exact ⟨t+1,by omega,.yes h a⟩
theorem E.no (h : Test i g s false) (e : E q s r b) : E (.branch i g p q) s r (b+1) := by
  obtain ⟨t,ht,a⟩ := e
  exact ⟨t+1,by omega,.no h a⟩
theorem E.iter (h : Test i g s true) (e : E p s r b) (f : E (.loop i g p) r w c) :
    E (.loop i g p) s w (b+c+1) := by
  obtain ⟨t,ht,a⟩ := e
  obtain ⟨u,hu,d'⟩ := f
  exact ⟨t+u+1,by omega,.iter h a d'⟩
theorem E.exit (h : Test i g s false) : E (.loop i g p) s s 1 := unitE (.exit h)

def moveN (i j d : Reg) := select i fun v =>
  .thenDo (pop i) (.thenDo (move i d) (.thenDo (move d j) (put j (v.getD .sep))))
def drainN (i j d : Reg) := Cmd.loop i Option.isSome (moveN i j d)
def cloneN (i j d : Reg) := Cmd.thenDo (drain i d) (Emit.dup d i j)
def ns (xs : List (Node n)) := xs.flatMap node
def sizeN (x : Node n) := (node x).length
def wt (xs : List (Node n)) := (ns xs).length
theorem nsCons (x : Node n) (xs : List (Node n)) : ns (x :: xs) = node x ++ ns xs := rfl
theorem wtCons (x : Node n) (xs : List (Node n)) : wt (x :: xs) = sizeN x + wt xs :=
  List.length_append
theorem wtRev (xs : List (Node n)) : wt xs.reverse = wt xs := by
  simp [wt,ns,List.length_flatMap]
theorem form (x : Node n) : ∃ a bs, node x = a :: word bs := by
  cases x
  · exact ⟨.bit false,[],rfl⟩
  · exact ⟨.bit true,[],rfl⟩
  all_goals exact ⟨_,_,rfl⟩
theorem pos (x : Node n) : 2 ≤ sizeN x := by
  obtain ⟨a,bs,he⟩ := form x
  simp [sizeN,he,word]
theorem nonempty (x : Node n) (a : Stack) : (node x ++ a).head?.isSome = true := by
  obtain ⟨_,_,h⟩ := form x
  rw [h]; rfl

structure Three (i j d : Reg) (C : Stack → Stack → Stack → Mem) : Prop where
  left : ∀ y, Pair i d (fun x t => C x y t)
  right : ∀ x, Pair j d (C x)
variable {C : Stack → Stack → Stack → Mem} (h : Three i j d C)
include h
theorem moveNok (v : Node n) (a y : Stack) :
    E (moveN i j d) (C (node v ++ a) y []) (C a (node v ++ y) []) (8*sizeN v) := by
  obtain ⟨s,bs,hs⟩ := form v
  have hl := moveOk (h.left y) bs a []
  have hr := moveOk (h.right a).swap bs.reverse [] y
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at hl hr
  rw [sizeN,hs,List.cons_append,List.cons_append]
  refine ⟨1+(4*bs.length+3+(4*bs.length+3+1))+3,by simp [word];omega,?_⟩
  unfold moveN
  apply selectOk ((h.left y).fst []) _
  exact .seq (((h.left y).fst []).drop _ _) (.seq hl (.seq hr (((h.right a).fst []).push s _)))

theorem cloneOk (x y : Stack) :
    E (cloneN i j d) (C x y []) (C x (x ++ y) []) (13*x.length+2) := by
  have ha := drainOk (h.left y) x []
  have hb := Emit.dupOk (C := fun t a b => C a b t) (fun _ => (h.left _).swap)
    (fun _ _ => (h.right _).fst _) x.reverse [] y
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at ha hb
  exact ⟨_,by show 6*x.length+1+(7*x.length+1) ≤ _;omega,.seq ha hb⟩

theorem drainNok (l : List (Node n)) (y : Stack) :
    E (drainN i j d) (C (ns l) y []) (C [] (ns l.reverse ++ y) []) (9*wt l+1) := by
  induction l generalizing y with
  | nil => exact E.exit (((h.left _).fst []).test [] _ rfl)
  | cons x l ih =>
    rw [nsCons,wtCons,show ns (x :: l).reverse = ns l.reverse ++ node x by simp [ns],
      List.append_assoc]
    have e := E.iter (p := moveN i j d) (((h.left y).fst []).test _ _ (nonempty x (ns l)))
      (moveNok h x _ _) (ih (node x ++ y))
    exact e.weaken (by have := pos x;omega)
end DBVM.Path

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}

def mem (rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Mem := [rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO]
theorem frA (rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 0 (fun rA => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[],[rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frR (rA rK rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 2 (fun rR => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK],[rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frF (rA rK rR rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 3 (fun rF => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR],[rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frW (rA rK rR rF rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 4 (fun rW => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF],[rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frH (rA rK rR rF rW rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 5 (fun rH => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW],[rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frU (rA rK rR rF rW rH rV rX rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 6 (fun rU => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH],[rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frV (rA rK rR rF rW rH rU rX rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 7 (fun rV => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU],[rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frX (rA rK rR rF rW rH rU rV rB rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 8 (fun rX => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV],[rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frB (rA rK rR rF rW rH rU rV rX rY rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 9 (fun rB => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX],[rY,rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frY (rA rK rR rF rW rH rU rV rX rB rL rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 10 (fun rY => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB],[rL,rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frL (rA rK rR rF rW rH rU rV rX rB rY rE rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 11 (fun rL => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY],[rE,rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frE (rA rK rR rF rW rH rU rV rX rB rY rL rT rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 12 (fun rE => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL],[rT,rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frS (rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rQ rG rO : Stack) : Frame (m := 19) 16 (fun rS => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ],[rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frQ (rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rG rO : Stack) : Frame (m := 19) 17 (fun rQ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS],[rG,rO],rfl,fun _ => rfl⟩
theorem frG (rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rO : Stack) : Frame (m := 19) 18 (fun rG => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ],[rO],rfl,fun _ => rfl⟩
theorem frO (rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG : Stack) : Frame (m := 19) 19 (fun rO => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ,rJ,rS,rQ,rG],[],rfl,fun _ => rfl⟩
theorem frJ (rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Frame (m := 19) 15 (fun rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT,rZ],[rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frT (rA rK rR rF rW rH rU rV rX rB rY rL rE rZ rJ rS rQ rG rO : Stack) : Frame (m := 19) 13 (fun rT => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE],[rZ,rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem frZ (rA rK rR rF rW rH rU rV rX rB rY rL rE rT rJ rS rQ rG rO : Stack) : Frame (m := 19) 14 (fun rZ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨[rA,rK,rR,rF,rW,rH,rU,rV,rX,rB,rY,rL,rE,rT],[rJ,rS,rQ,rG,rO],rfl,fun _ => rfl⟩
theorem trWY (rA rK rR rF rH rU rV rX rB rL rE rT rZ rS rQ rG rO : Stack) : Three 4 10 15
    (fun rW rY rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trYB (rA rK rR rF rW rH rU rV rX rL rE rT rZ rS rQ rG rO : Stack) : Three 10 9 15
    (fun rY rB rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trBW (rA rK rR rF rH rU rV rX rY rL rE rT rZ rS rQ rG rO : Stack) : Three 9 4 15
    (fun rB rW rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trAU (rK rR rF rW rH rV rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 0 6 15
    (fun rA rU rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trAV (rK rR rF rW rH rU rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 0 7 15
    (fun rA rV rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trUS (rA rK rR rF rW rH rV rX rB rY rL rE rT rZ rQ rG rO : Stack) : Three 6 16 15
    (fun rU rS rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trVS (rA rK rR rF rW rH rU rX rB rY rL rE rT rZ rQ rG rO : Stack) : Three 7 16 15
    (fun rV rS rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trSA (rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rQ rG rO : Stack) : Three 16 0 15
    (fun rS rA rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trVH (rA rK rR rF rW rU rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 7 5 15
    (fun rV rH rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trUH (rA rK rR rF rW rV rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 6 5 15
    (fun rU rH rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trVW (rA rK rR rF rH rU rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 7 4 15
    (fun rV rW rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trHV (rA rK rR rF rW rU rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 5 7 15
    (fun rH rV rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trHU (rA rK rR rF rW rV rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 5 6 15
    (fun rH rU rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trVA (rK rR rF rW rH rU rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 7 0 15
    (fun rV rA rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trUA (rK rR rF rW rH rV rX rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 6 0 15
    (fun rU rA rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trUX (rA rK rR rF rW rH rV rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 6 8 15
    (fun rU rX rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trXA (rK rR rF rW rH rU rV rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 8 0 15
    (fun rX rA rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem trXV (rA rK rR rF rW rH rU rB rY rL rE rT rZ rS rQ rG rO : Stack) : Three 8 7 15
    (fun rX rV rJ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ => ⟨fun _ => frX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
   fun _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩⟩
theorem eqUY (rA rK rR rF rW rH rV rX rB rL rJ rS rQ rG rO : Stack) : Five (m := 19) 6 10 12 13 14
    (fun rU rY rE rT rZ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ _ _ => ⟨fun _ => frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
    fun _ _ _ => ⟨fun _ => frY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
    fun _ _ _ _ => frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
theorem eqVY (rA rK rR rF rW rH rU rX rB rL rJ rS rQ rG rO : Stack) : Five (m := 19) 7 10 12 13 14
    (fun rV rY rE rT rZ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ _ _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
    fun _ _ _ => ⟨fun _ => frY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
    fun _ _ _ _ => frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
theorem eqXV (rA rK rR rF rW rH rU rB rY rL rJ rS rQ rG rO : Stack) : Five (m := 19) 8 7 12 13 14
    (fun rX rV rE rT rZ => mem rA rK rR rF rW rH rU rV rX rB rY rL rE rT rZ rJ rS rQ rG rO) :=
  ⟨fun _ _ _ => ⟨fun _ => frX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
    fun _ _ _ => ⟨fun _ => frV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun _ => frZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩,
    fun _ _ _ _ => frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
end DBVM.Path

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}

def note (l : Reg) : OpCode := .thenDo (.branch 12 Option.isSome (pop l) (idle l)) (pop 12)
def probe (i l : Reg) : OpCode :=
  .thenDo (moveN 4 10 15) (.thenDo (equal i 10 12 13 14) (.thenDo (note l) (moveN 10 9 15)))
def miss (i l : Reg) : OpCode :=
  .thenDo (put l .sep) (.thenDo (.loop 4 Option.isSome (probe i l)) (drainN 9 4 15))

theorem probeBound (x y a b : Nat) (hy : 2 ≤ y) (hb : b ≤ (22*x+40)*a+1) :
    (8*y+(22*x+12*y+7+(3+8*y))) + b+1 ≤ (22*x+40)*(y+a)+1 := by
  have hp := Nat.mul_le_mul_left (22*x) (show 1 ≤ y by omega)
  rw [Nat.mul_add,Nat.add_mul]
  omega

section
variable (rA rK rR rF rH rV rX rS rQ rG rO : Stack)
def ttU (rA rK rR rF rH rV rX rS rQ rG rO : Stack) (x : Node n) (w b : List (Node n)) (g : Bool) :=
  mem rA rK rR rF (ns w) rH (node x) rV rX (ns b) [] (mark g) [] [] [] [] rS rQ rG rO

theorem noteU (x y : Node n) (w b : List (Node n)) (g a : Bool) :
    E (note 11) (mem rA rK rR rF (ns w) rH (node x) rV rX (ns b) (node y) (mark g) (mark a) [] [] [] rS rQ rG rO)
       (mem rA rK rR rF (ns w) rH (node x) rV rX (ns b) (node y) (mark (g && !a)) [] [] [] [] rS rQ rG rO) 3 := by
  apply unitE
  unfold note
  cases a <;> simp only [Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false]
  · exact .seq (.no ((frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl) (idleOk (frL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _))
      (popOk (frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) [])
  · have h := popOk (frL rA rK rR rF (ns w) rH (node x) rV rX (ns b) (node y) (mark true) [] [] [] rS rQ rG rO) (mark g)
    rw [show (mark g).tail = mark false by cases g <;> rfl] at h
    exact .seq (.yes ((frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test (mark true) Option.isSome rfl) h)
      (popOk (frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (mark true))

theorem probeU (x y : Node n) (w b : List (Node n)) (g : Bool) :
    E (probe 6 11) (ttU rA rK rR rF rH rV rX rS rQ rG rO x (y :: w) b g) (ttU rA rK rR rF rH rV rX rS rQ rG rO x w (y :: b) (g && !decide (x = y)))
      (8*sizeN y+(22*sizeN x+12*sizeN y+7+(3+8*sizeN y))) := by
  have ha := moveNok (trWY rA rK rR rF rH (node x) rV rX (ns b) (mark g) [] [] [] rS rQ rG rO) y (ns w) []
  have hb := equalOk (eqUY rA rK rR rF (ns w) rH rV rX (ns b) (mark g) [] rS rQ rG rO) (node x) (node y)
  have hc := moveNok (trYB rA rK rR rF (ns w) rH (node x) rV rX (mark (g && !decide (x = y))) [] [] [] rS rQ rG rO) y [] (ns b)
  simp only [List.append_nil] at ha hc
  simp only [nodeInj] at hb
  exact .seq ha (.seq hb (.seq (noteU rA rK rR rF rH rV rX rS rQ rG rO x y w b g _) hc))

theorem loopU (x : Node n) (w b : List (Node n)) (g : Bool) :
    E (.loop 4 Option.isSome (probe 6 11)) (ttU rA rK rR rF rH rV rX rS rQ rG rO x w b g)
      (ttU rA rK rR rF rH rV rX rS rQ rG rO x [] (w.reverse ++ b) (g && decide (x ∉ w))) ((22*sizeN x+40)*wt w+1) := by
  induction w generalizing b g with
  | nil =>
    rw [show (g && decide (x ∉ ([] : List (Node n)))) = g by simp]
    exact E.exit ((frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl)
  | cons y w ih =>
    have hm : (g && decide (x ∉ y :: w)) = (g && !decide (x = y) && decide (x ∉ w)) := by
      by_cases h : x = y <;> simp [h]
    rw [hm,List.reverse_cons,List.append_assoc,wtCons]
    have hp := probeU rA rK rR rF rH rV rX rS rQ rG rO x y w b g
    exact (E.iter ((frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test _ Option.isSome (nonempty y (ns w))) hp (ih _ _)).weaken
      (probeBound _ _ _ _ (pos y) (Nat.le_refl _))

theorem missU (x : Node n) (w : List (Node n)) :
    E (miss 6 11) (ttU rA rK rR rF rH rV rX rS rQ rG rO x w [] false) (ttU rA rK rR rF rH rV rX rS rQ rG rO x w [] (decide (x ∉ w)))
      ((22*sizeN x+49)*wt w+3) := by
  have hh := loopU rA rK rR rF rH rV rX rS rQ rG rO x w [] true
  simp only [List.append_nil,Bool.true_and] at hh
  have hd := drainNok (trBW rA rK rR rF rH (node x) rV rX [] (mark (decide (x ∉ w))) [] [] [] rS rQ rG rO) w.reverse []
  rw [List.reverse_reverse,List.append_nil,wtRev] at hd
  have hs := (frL rA rK rR rF (ns w) rH (node x) rV rX [] [] [] [] [] [] rS rQ rG rO).push .sep []
  exact (E.seq (unitE hs) (hh.seq hd)).weaken (by rw [Nat.add_mul,Nat.add_mul _ 49];omega)
end

section
variable (rA rK rR rF rH rU rX rL rS rQ rG : Stack)
def ttV (rA rK rR rF rH rU rX rL rS rQ rG : Stack) (x : Node n) (w b : List (Node n)) (g : Bool) :=
  mem rA rK rR rF (ns w) rH rU (node x) rX (ns b) [] rL [] [] [] [] rS rQ rG (mark g)

theorem noteV (x y : Node n) (w b : List (Node n)) (g a : Bool) :
    E (note 19) (mem rA rK rR rF (ns w) rH rU (node x) rX (ns b) (node y) rL (mark a) [] [] [] rS rQ rG (mark g))
       (mem rA rK rR rF (ns w) rH rU (node x) rX (ns b) (node y) rL [] [] [] [] rS rQ rG (mark (g && !a))) 3 := by
  apply unitE
  unfold note
  cases a <;> simp only [Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false]
  · exact .seq (.no ((frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl) (idleOk (frO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _))
      (popOk (frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) [])
  · have h := popOk (frO rA rK rR rF (ns w) rH rU (node x) rX (ns b) (node y) rL (mark true) [] [] [] rS rQ rG) (mark g)
    rw [show (mark g).tail = mark false by cases g <;> rfl] at h
    exact .seq (.yes ((frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test (mark true) Option.isSome rfl) h)
      (popOk (frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (mark true))

theorem probeV (x y : Node n) (w b : List (Node n)) (g : Bool) :
    E (probe 7 19) (ttV rA rK rR rF rH rU rX rL rS rQ rG x (y :: w) b g) (ttV rA rK rR rF rH rU rX rL rS rQ rG x w (y :: b) (g && !decide (x = y)))
      (8*sizeN y+(22*sizeN x+12*sizeN y+7+(3+8*sizeN y))) := by
  have ha := moveNok (trWY rA rK rR rF rH rU (node x) rX (ns b) rL [] [] [] rS rQ rG (mark g)) y (ns w) []
  have hb := equalOk (eqVY rA rK rR rF (ns w) rH rU rX (ns b) rL [] rS rQ rG (mark g)) (node x) (node y)
  have hc := moveNok (trYB rA rK rR rF (ns w) rH rU (node x) rX rL [] [] [] rS rQ rG (mark (g && !decide (x = y)))) y [] (ns b)
  simp only [List.append_nil] at ha hc
  simp only [nodeInj] at hb
  exact .seq ha (.seq hb (.seq (noteV rA rK rR rF rH rU rX rL rS rQ rG x y w b g _) hc))

theorem loopV (x : Node n) (w b : List (Node n)) (g : Bool) :
    E (.loop 4 Option.isSome (probe 7 19)) (ttV rA rK rR rF rH rU rX rL rS rQ rG x w b g)
      (ttV rA rK rR rF rH rU rX rL rS rQ rG x [] (w.reverse ++ b) (g && decide (x ∉ w))) ((22*sizeN x+40)*wt w+1) := by
  induction w generalizing b g with
  | nil =>
    rw [show (g && decide (x ∉ ([] : List (Node n)))) = g by simp]
    exact E.exit ((frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl)
  | cons y w ih =>
    have hm : (g && decide (x ∉ y :: w)) = (g && !decide (x = y) && decide (x ∉ w)) := by
      by_cases h : x = y <;> simp [h]
    rw [hm,List.reverse_cons,List.append_assoc,wtCons]
    have hp := probeV rA rK rR rF rH rU rX rL rS rQ rG x y w b g
    exact (E.iter ((frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test _ Option.isSome (nonempty y (ns w))) hp (ih _ _)).weaken
      (probeBound _ _ _ _ (pos y) (Nat.le_refl _))

theorem missV (x : Node n) (w : List (Node n)) :
    E (miss 7 19) (ttV rA rK rR rF rH rU rX rL rS rQ rG x w [] false) (ttV rA rK rR rF rH rU rX rL rS rQ rG x w [] (decide (x ∉ w)))
      ((22*sizeN x+49)*wt w+3) := by
  have hh := loopV rA rK rR rF rH rU rX rL rS rQ rG x w [] true
  simp only [List.append_nil,Bool.true_and] at hh
  have hd := drainNok (trBW rA rK rR rF rH rU (node x) rX [] rL [] [] [] rS rQ rG (mark (decide (x ∉ w)))) w.reverse []
  rw [List.reverse_reverse,List.append_nil,wtRev] at hd
  have hs := (frO rA rK rR rF (ns w) rH rU (node x) rX [] [] rL [] [] [] [] rS rQ rG).push .sep []
  exact (E.seq (unitE hs) (hh.seq hd)).weaken (by rw [Nat.add_mul,Nat.add_mul _ 49];omega)
end
end DBVM.Path

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}

open DBFlow (front)
def sc (k r h a w u v s l o g : Stack) :=
  mem a k r [.sep] w h u v [] [] [] l [] [] [] [] s [.sep] g o

def getBoth : OpCode := .thenDo (moveN 0 6 15) (moveN 0 7 15)
def getFlags : OpCode := .thenDo (miss 6 11) (miss 7 19)
def wipe : OpCode := .thenDo (pop 11) (pop 19)
def passArc : OpCode := .thenDo wipe (.thenDo (moveN 6 16 15) (moveN 7 16 15))
def takeArc : OpCode := .thenDo wipe (pop 18)
def chooseArc : OpCode := .branch 11 Option.isSome passArc (.branch 19 Option.isSome takeArc passArc)
def attempt : OpCode := .branch 0 Option.isSome (.thenDo getBoth (.thenDo getFlags chooseArc)) (pop 18)

variable (k r h a : Stack)
def spanN (u v : Node n) := sizeN u + sizeN v
def price (R S : Nat) := (22*R+98)*S + 16*R+15

theorem readOk (w s : Stack) (u v : Node n) :
    E getBoth (sc k r h (node u ++ (node v ++ a)) w [] [] s [] [] [.sep])
      (sc k r h a w (node u) (node v) s [] [] [.sep]) (8*sizeN u+8*sizeN v) := by
  have hu := moveNok (trAU k r [.sep] w h [] [] [] [] [] [] [] [] s [.sep] [.sep] []) u (node v ++ a) []
  have hv := moveNok (trAV k r [.sep] w h (node u) [] [] [] [] [] [] [] s [.sep] [.sep] []) v a []
  simp only [List.append_nil] at hu hv
  exact .seq hu hv

theorem flagsOk (w : List (Node n)) (s : Stack) (u v : Node n) :
    E getFlags (sc k r h a (ns w) (node u) (node v) s [] [] [.sep])
      (sc k r h a (ns w) (node u) (node v) s (mark (decide (u ∉ w))) (mark (decide (v ∉ w))) [.sep])
      (((22*sizeN u+49)*wt w+3)+((22*sizeN v+49)*wt w+3)) :=
  .seq (missU a k r [.sep] h (node v) [] s [.sep] [.sep] [] u w)
       (missV a k r [.sep] h (node u) [] (mark (decide (u ∉ w))) s [.sep] [.sep] v w)

theorem wipeOk (w u v s : Stack) (l o : Bool) :
    E wipe (sc k r h a w u v s (mark l) (mark o) [.sep])
      (sc k r h a w u v s [] [] [.sep]) 2 := by
  have hl := popOk (frL a k r [.sep] w h u v [] [] [] [] [] [] [] s [.sep] [.sep] (mark o)) (mark l)
  have ho := popOk (frO a k r [.sep] w h u v [] [] [] [] [] [] [] [] s [.sep] [.sep]) (mark o)
  rw [show (mark l).tail = [] by cases l <;> rfl] at hl
  rw [show (mark o).tail = [] by cases o <;> rfl] at ho
  exact unitE (.seq hl ho)

theorem passOk (w s : Stack) (u v : Node n) (l o : Bool) :
    E passArc (sc k r h a w (node u) (node v) s (mark l) (mark o) [.sep])
      (sc k r h a w [] [] (node v ++ (node u ++ s)) [] [] [.sep])
      (2+(8*sizeN u+8*sizeN v)) := by
  have hu := moveNok (trUS a k r [.sep] w h (node v) [] [] [] [] [] [] [] [.sep] [.sep] []) u [] s
  have hv := moveNok (trVS a k r [.sep] w h [] [] [] [] [] [] [] [] [.sep] [.sep] []) v [] (node u ++ s)
  simp only [List.append_nil] at hu hv
  exact .seq (wipeOk _ _ _ _ _ _ _ _ _ _) (.seq hu hv)

theorem chooseOk (w s : Stack) (u v : Node n) (l o : Bool) :
    E chooseArc (sc k r h a w (node u) (node v) s (mark l) (mark o) [.sep])
      (if (!l && o) then sc k r h a w (node u) (node v) s [] [] []
       else sc k r h a w [] [] (node v ++ (node u ++ s)) [] [] [.sep])
      (8*sizeN u+8*sizeN v+5) := by
  have hp := passOk k r h a w s u v l o
  have hl := (frL a k r [.sep] w h (node u) (node v) [] [] [] [] [] [] [] s [.sep] [.sep] (mark o)).test (mark l) Option.isSome
    (show (mark l).head?.isSome = l by cases l <;> rfl)
  have ho := (frO a k r [.sep] w h (node u) (node v) [] [] [] (mark l) [] [] [] [] s [.sep] [.sep]).test (mark o) Option.isSome
    (show (mark o).head?.isSome = o by cases o <;> rfl)
  have ht : E takeArc (sc k r h a w (node u) (node v) s (mark l) (mark o) [.sep])
      (sc k r h a w (node u) (node v) s [] [] []) 3 :=
    .seq (wipeOk _ _ _ _ _ _ _ _ _ _) (unitE ((frG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).drop .sep []))
  unfold chooseArc
  cases l with
  | true => exact (E.yes hl hp).weaken (by omega)
  | false =>
    cases o with
    | true => exact (E.no hl (E.yes ho ht)).weaken (by omega)
    | false => exact (E.no hl (E.no ho hp)).weaken (by omega)

theorem attemptOk (w : List (Node n)) (s : Stack) (u v : Node n) :
    E attempt (sc k r h (node u ++ (node v ++ a)) (ns w) [] [] s [] [] [.sep])
      (if front w (u,v) then sc k r h a (ns w) (node u) (node v) s [] [] []
       else sc k r h a (ns w) [] [] (node v ++ (node u ++ s)) [] [] [.sep])
      (price (spanN u v) (wt w)) := by
  have ha := readOk k r h a (ns w) s u v
  have hb := flagsOk k r h a w s u v
  have hc := chooseOk k r h a (ns w) s u v (decide (u ∉ w)) (decide (v ∉ w))
  rw [show (!decide (u ∉ w) && decide (v ∉ w)) = front w (u,v) by simp [front]] at hc
  have hg := (frA k r [.sep] (ns w) h [] [] [] [] [] [] [] [] [] [] s [.sep] [.sep] []).test _ Option.isSome (nonempty u (node v ++ a))
  refine (E.yes hg (ha.seq (hb.seq hc))).weaken ?_
  simp only [price,spanN,Nat.mul_add,Nat.add_mul]
  omega
end DBVM.Path

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}

open DBFlow (front)
def mass (a : List (Arc n)) := (graph a).length
theorem massCons (u v : Node n) (a : List (Arc n)) :
    mass ((u,v)::a) = spanN u v + mass a := by
  simp only [mass,graph,List.flatMap_cons,List.length_append,arc,spanN,sizeN]
theorem countLe (a : List (Arc n)) : a.length ≤ mass a := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons e a ih =>
    obtain ⟨u,v⟩ := e
    rw [List.length_cons,massCons,spanN]; have := pos u; omega

def search : OpCode := .thenDo (.loop 18 Option.isSome attempt) (drainN 16 0 15)
def pick : OpCode := .thenDo (put 18 .sep) search

theorem E.unroll {p q : OpCode} {s r w : Mem} {b c : Nat} {i : Reg} {g : Top → Bool}
    (h : Test i g s true) (e : E p s r b) (f : E (.thenDo (.loop i g p) q) r w c) :
    E (.thenDo (.loop i g p) q) s w (b+c+1) := by
  obtain ⟨t,ht,he⟩ := e
  obtain ⟨u,hu,hf⟩ := f
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add ht hu),EqTest.unroll h he hf⟩

def restArcs (a : List (Arc n)) : Option (Arc n) → List (Arc n)
  | none => a
  | some e => a.erase e
def leftEnd (e : Option (Arc n)) := match e with | none => [] | some p => node p.1
def rightEnd (e : Option (Arc n)) := match e with | none => [] | some p => node p.2

theorem skipped (w : List (Node n)) (e : Arc n) (a : List (Arc n)) (h : front w e = false) :
    restArcs (e::a) (a.find? (front w)) = e :: restArcs a (a.find? (front w)) := by
  cases he : a.find? (front w) with
  | none => rfl
  | some p =>
    have hp := List.find?_some he
    have hn : e ≠ p := by intro eq;rw [eq,hp] at h;contradiction
    simp [restArcs,hn]

variable (k r h : Stack) (w : List (Node n))

theorem stopOk (a u v : Stack) (s : List (Node n)) :
    E search (sc k r h a (ns w) u v (ns s) [] [] [])
      (sc k r h (ns s.reverse ++ a) (ns w) u v [] [] [] []) (9*wt s+2) := by
  have hd := drainNok (trSA k r [.sep] (ns w) h u v [] [] [] [] [] [] [] [.sep] [] []) s a
  rw [show 9*wt s+2 = 1+(9*wt s+1) by omega]
  exact .seq (.exit ((frG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl)) hd

def fee (N S : Nat) := (22*N+98)*S+25*N+20
theorem pay (R N S : Nat) (hr : R ≤ N) : price R S+9*R+1 ≤ fee N S := by
  have hm := Nat.mul_le_mul_right S (show 22*R+98 ≤ 22*N+98 by omega)
  unfold price fee;omega

theorem searchOk (a : List (Arc n)) (s : List (Node n)) (N : Nat) (hl : mass a ≤ N) :
    let e := a.find? (front w)
    E search (sc k r h (graph a) (ns w) [] [] (ns s) [] [] [.sep])
      (sc k r h (ns s.reverse ++ graph (restArcs a e)) (ns w) (leftEnd e) (rightEnd e) [] [] [] [])
      (fee N (wt w)*a.length+9*wt s+5) := by
  induction a generalizing s with
  | nil =>
    have hp : E attempt (sc k r h [] (ns w) [] [] (ns s) [] [] [.sep])
        (sc k r h [] (ns w) [] [] (ns s) [] [] []) 2 :=
      .no ((frA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl) (unitE ((frG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).drop .sep []))
    exact (E.unroll ((frG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [.sep] Option.isSome rfl) hp
      (stopOk k r h w [] [] [] s)).weaken (by simp;omega)
  | cons e a ih =>
    obtain ⟨u,v⟩ := e
    rw [massCons] at hl
    have hg := (frG (graph ((u,v)::a)) k r [.sep] (ns w) h [] [] [] [] [] [] [] [] [] [] (ns s) [.sep] []).test [.sep] Option.isSome rfl
    rw [show graph ((u,v)::a) = node u ++ (node v ++ graph a) by simp [graph,arc]] at hg ⊢
    have hx := attemptOk k r h (graph a) w (ns s) u v
    have hb := pay (spanN u v) N (wt w) (by omega)
    dsimp only
    rw [List.length_cons,Nat.mul_succ]
    cases hc : front w (u,v) with
    | true =>
      rw [ite_eq_left hc] at hx
      rw [show ((u,v)::a).find? (front w) = some (u,v) by simp [List.find?,hc],
        show restArcs ((u,v)::a) (some (u,v)) = a by simp [restArcs]]
      refine (E.unroll hg hx (stopOk k r h w (graph a) (node u) (node v) s)).weaken ?_
      omega
    | false =>
      rw [ite_eq_right (by simp [hc])] at hx
      rw [show ((u,v)::a).find? (front w) = a.find? (front w) by simp [List.find?,hc],
        skipped w _ _ hc]
      have hi := ih (v::u::s) (by omega)
      dsimp only at hi
      have hn (l : List (Arc n)) : ns (v::u::s).reverse ++ graph l =
          ns s.reverse ++ graph ((u,v)::l) := by simp [graph,arc,ns]
      rw [hn,wtCons,wtCons] at hi
      have ht := E.unroll hg hx hi
      unfold spanN at hb
      refine ht.weaken ?_
      unfold spanN;omega

theorem pickOk (a : List (Arc n)) (N : Nat) (hl : mass a ≤ N) :
    let e := a.find? (front w)
    E pick (sc k r h (graph a) (ns w) [] [] [] [] [] [])
      (sc k r h (graph (restArcs a e)) (ns w) (leftEnd e) (rightEnd e) [] [] [] [])
      (fee N (wt w)*a.length+6) := by
  have hs := searchOk k r h w a [] N hl
  have hp := (frG (graph a) k r [.sep] (ns w) h [] [] [] [] [] [] [] [] [] [] [] [.sep] []).push .sep []
  exact (E.seq (unitE hp) hs).weaken (by simp [wt,ns];omega)
end DBVM.Path

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}


def down (k r h : Stack) (w : List (Node n)) (a : List (Arc n)) :=
  sc k r h (graph a) (ns w) [] [] [] [] [] []
def halt (k r w h : Stack) (a : List (Arc n)) (f : Stack) :=
  mem (graph a) k r f w h [] [] [] [] [] [] [] [] [] [] [] [] [] []
def extend : OpCode := .thenDo (cloneN 7 4 15) (.thenDo (moveN 6 5 15) (moveN 7 5 15))
def dead : OpCode := .thenDo (pop 17) (pop 3)
def next : OpCode := .branch 6 Option.isSome extend dead
def step : OpCode := .branch 4 Header.high (pop 17) (.thenDo pick next)
def descend : OpCode := .loop 17 Option.isSome step
def frame (v u : Node n) (h : Stack) := node v ++ (node u ++ h)
def rate (N : Nat) := fee N N * N + 100*N+100
def topOk (w : List (Node n)) := Header.high (ns w).head? = decide (Node.sink ∈ w)
theorem newTop (w : List (Node n)) (v : Node n) (hs : Node.sink ∉ w) : topOk (v::w) := by
  cases v <;> simp [topOk,nsCons,node,Header.high,hs]

variable (k r h : Stack) (w : List (Node n)) (a : List (Arc n))
theorem extOk (u v : Node n) :
    E next (sc k r h (graph a) (ns w) (node u) (node v) [] [] [] [])
      (down k r (frame v u h) (v::w) a) (13*sizeN v+2+(8*sizeN u+8*sizeN v)+1) := by
  have hc := cloneOk (trVW (graph a) k r [.sep] h (node u) [] [] [] [] [] [] [] [] [.sep] [] []) (node v) (ns w)
  have hu := moveNok (trUH (graph a) k r [.sep] (node v ++ ns w) (node v) [] [] [] [] [] [] [] [] [.sep] [] []) u [] h
  have hv := moveNok (trVH (graph a) k r [.sep] (node v ++ ns w) [] [] [] [] [] [] [] [] [] [.sep] [] []) v [] (node u ++ h)
  simp only [List.append_nil] at hu hv
  have hn := nonempty u []
  simp only [List.append_nil] at hn
  exact .yes ((frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test _ Option.isSome hn) (.seq hc (.seq hu hv))

theorem deadOk : E next (down k r h w a) (halt k r (ns w) h a []) 3 :=
  .no ((frU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl)
    (.seq (unitE ((frQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).drop .sep [])) (unitE ((frF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).drop .sep [])))

theorem testOn : Test (17 : Reg) Option.isSome (down k r h w a) true :=
  (frQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [.sep] Option.isSome rfl

theorem testOff (f : Stack) : E descend (halt k r (ns w) h a f) (halt k r (ns w) h a f) 1 :=
  .exit ((frQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl)

theorem feeLe (N : Nat) (hl : mass a + wt w ≤ N) :
    fee N (wt w)*a.length ≤ fee N N*N := by
  have := countLe a
  apply Nat.mul_le_mul _ (by omega)
  have hm := Nat.mul_le_mul_left (22*N+98) (show wt w ≤ N by omega)
  unfold fee; omega

theorem pickStep (N : Nat) (ht : topOk w) (hs : Node.sink ∉ w) (hl : mass a + wt w ≤ N) :
    let e := a.find? (DBFlow.front w)
    E step (down k r h w a)
      (match e with
      | none => halt k r (ns w) h a []
      | some (u,v) => down k r (frame v u h) (v::w) (a.erase (u,v))) (rate N-3) := by
  have hp := pickOk k r h w a N (by omega)
  have hb := feeLe w a N hl
  have hg := (frW (graph a) k r [.sep] h [] [] [] [] [] [] [] [] [] [] [] [.sep] [] []).test (ns w) Header.high (show Header.high (ns w).head? = false by simp [show Header.high (ns w).head? = _ from ht,hs])
  dsimp only at hp ⊢
  unfold step rate
  cases he : a.find? (DBFlow.front w) with
  | none =>
    rw [he] at hp
    exact (E.no hg (hp.seq (deadOk k r h w a))).weaken (by omega)
  | some e =>
    obtain ⟨u,v⟩ := e
    have hm : mass a = mass ((u,v)::a.erase (u,v)) := Outer.perm (List.perm_cons_erase (List.mem_of_find?_eq_some he))
    rw [massCons,spanN] at hm
    rw [he] at hp
    exact (E.no hg (hp.seq (extOk k r h w (a.erase (u,v)) u v))).weaken (by omega)
end DBVM.Path

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}

open DBVM.Unique (clear clearOk)

def up (k r w h : Stack) (x : Node n) (a : List (Arc n)) :=
  mem (graph a) k r [.sep] w h [] [] (node x) [] [] [] [] [] [] [] [] [] [] []
def mid (k r w h : Stack) (x u v : Node n) (a : List (Arc n)) (b : Bool) :=
  mem (graph a) k r [.sep] w h (node u) (node v) (node x) [] [] [] (mark b) [] [] [] [] [] [] []
def unload : OpCode := .thenDo (moveN 5 7 15) (.thenDo (moveN 5 6 15) (equal 8 7 12 13 14))
def turn : OpCode := .thenDo (pop 12) (.thenDo (clear 8) (.thenDo (cloneN 6 8 15)
    (.thenDo (moveN 6 0 15) (moveN 7 0 15))))
def keep : OpCode := .thenDo (moveN 7 0 15) (moveN 6 0 15)
def restore : OpCode := .branch 12 Option.isSome turn keep
def back : OpCode := .thenDo unload restore
def ascend : OpCode := .loop 5 Option.isSome back

variable (k r w h : Stack) (x u v : Node n) (a : List (Arc n))
theorem gCons : graph ((u,v)::a) = node u ++ (node v ++ graph a) := by simp [graph,arc]

theorem unloadOk : E unload (up k r w (frame v u h) x a)
    (mid k r w h x u v a (decide (x=v))) (8*sizeN v+(8*sizeN u+(22*sizeN x+12*sizeN v+7))) := by
  have hv := moveNok (trHV (graph a) k r [.sep] w [] (node x) [] [] [] [] [] [] [] [] [] []) v (node u ++ h) []
  have hu := moveNok (trHU (graph a) k r [.sep] w (node v) (node x) [] [] [] [] [] [] [] [] [] []) u h []
  have he := equalOk (eqXV (graph a) k r [.sep] w h (node u) [] [] [] [] [] [] [] []) (node x) (node v)
  simp only [nodeInj] at he
  simp only [List.append_nil] at hv hu
  exact .seq hv (.seq hu he)

theorem keepOk : E restore (mid k r w h x u v a false) (up k r w h x ((u,v)::a))
    (8*sizeN v+8*sizeN u+1) := by
  have hv := moveNok (trVA k r [.sep] w h (node u) (node x) [] [] [] [] [] [] [] [] [] []) v [] (graph a)
  have hu := moveNok (trUA k r [.sep] w h [] (node x) [] [] [] [] [] [] [] [] [] []) u [] (node v ++ graph a)
  simp only [List.append_nil] at hv hu
  unfold up; rw [gCons]
  exact .no ((frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl) (.seq hv hu)

theorem turnOk : E restore (mid k r w h v u v a true) (up k r w h u ((v,u)::a))
    (1+(2*sizeN v+1+(13*sizeN u+2+(8*sizeN u+8*sizeN v)))+1) := by
  have hw := clearOk (frX (graph a) k r [.sep] w h (node u) (node v) [] [] [] [] [] [] [] [] [] [] []) (node v)
  have hc := cloneOk (trUX (graph a) k r [.sep] w h (node v) [] [] [] [] [] [] [] [] [] []) (node u) []
  have hu := moveNok (trUA k r [.sep] w h (node v) (node u) [] [] [] [] [] [] [] [] [] []) u [] (graph a)
  have hv := moveNok (trVA k r [.sep] w h [] (node u) [] [] [] [] [] [] [] [] [] []) v [] (node u ++ graph a)
  simp only [List.append_nil] at hc hu hv
  unfold up; rw [gCons]
  exact .yes ((frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [.sep] Option.isSome rfl)
    (.seq (unitE ((frE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).drop .sep [])) (.seq (unitE hw) (.seq hc (.seq hu hv))))

theorem backOk (N : Nat) (hx : sizeN x ≤ N) (hu : sizeN u ≤ N) (hv : sizeN v ≤ N) :
    E back (up k r w (frame v u h) x a)
      (if x=v then up k r w h u ((v,u)::a) else up k r w h x ((u,v)::a)) (150*(N+1)) := by
  have he := unloadOk k r w h x u v a
  by_cases e : x=v
  · subst x; simp only [decide_true,ite_true] at he ⊢
    exact (he.seq (turnOk k r w h u v a)).weaken (by omega)
  · simp only [decide_eq_false e,ite_eq_right e] at he ⊢
    exact (he.seq (keepOk k r w h x u v a)).weaken (by omega)

theorem backOn : Test (5 : Reg) Option.isSome (up k r w (frame v u h) x a) true :=
  (frH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test _ Option.isSome (nonempty v (node u ++ h))

def Pre (s r : Mem) (b : Nat) :=
  ∀ (out : Mem) (t : Nat), E ascend r out t → E ascend s out (b+t)
theorem Pre.add {s r q : Mem} {b c : Nat} (p : Pre s r b) (hg : Test (5 : Reg) Option.isSome r true)
    (he : E back r q c) : Pre s q (b+(c+1)) := by
  intro out t ht
  rw [Nat.add_assoc b,show c+1+t=c+t+1 by omega]
  exact p _ _ (.iter hg he ht)
end DBVM.Path

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}

open DBFlow (grow grow_ok front)

theorem sizeWt (w : List (Node n)) (x : Node n) (h : x ∈ w) : sizeN x ≤ wt w := by
  induction w with
  | nil => contradiction
  | cons u w ih =>
    rw [wtCons]
    rcases List.mem_cons.mp h with rfl | hx
    · omega
    · have := ih hx; omega

def Result (k r h : Stack) (w : List (Node n)) (a : List (Arc n)) (N f : Nat) :
    Option (Node n × List (Arc n)) → Prop
  | none => ∃ (y z : Stack) (d : List (Arc n)),
      E descend (down k r h w a) (halt k r y z d []) (rate N*f)
  | some (x,b) => ∃ (y z : Stack) (d : List (Arc n)), y.length ≤ N ∧
      E descend (down k r h w a) (halt k r y z d [.sep]) (rate N*f) ∧
      Pre (up k r y z .sink d) (up k r y h x b) ((150*(N+1)+1)*f)

variable (k r : Stack) (N : Nat)
theorem seekOk (f : Nat) (h : Stack) (w : List (Node n)) (a : List (Arc n))
    (hg : a.length < f) (hs : .source ∈ w) (ht : topOk w) (hl : mass a + wt w ≤ N) :
    Result k r h w a N f (grow f w a) := by
  induction f generalizing h w a with
  | zero => omega
  | succ f ih =>
    have hon := testOn k r h w a
    have hrate : 100 ≤ rate N := by unfold rate;omega
    rw [grow]
    split
    next yes =>
      have stop : E step (down k r h w a) (halt k r (ns w) h a [.sep]) 2 :=
        .yes ((frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test (ns w) Header.high (ht.trans (decide_eq_true yes)))
          (unitE ((frQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).drop .sep []))
      refine ⟨ns w,h,a,show wt w ≤ N by omega,?_,?_⟩
      · exact (E.iter hon stop (testOff k r h w a [.sep])).weaken (by rw [Nat.mul_succ];omega)
      · intro out t he;exact he.weaken (by omega)
    next no =>
      have p := pickStep k r h w a N ht no hl
      dsimp only at p
      cases he : a.find? (front w) with
      | none =>
        rw [he] at p
        refine ⟨ns w,h,a,?_⟩
        exact (E.iter hon p (testOff k r h w a [])).weaken (by rw [Nat.mul_succ];omega)
      | some e =>
        obtain ⟨u,v⟩ := e
        rw [he] at p
        dsimp only at p ⊢
        have hp := List.perm_cons_erase (List.mem_of_find?_eq_some he)
        have hm : mass a = mass ((u,v)::a.erase (u,v)) := Outer.perm hp
        rw [massCons,spanN] at hm
        have hn := hp.length_eq
        rw [List.length_cons] at hn
        have hd : (a.erase (u,v)).length < f := by omega
        have hw : Node.source ∈ v::w := .tail _ hs
        have hz : mass (a.erase (u,v)) + wt (v::w) ≤ N := by rw [wtCons];omega
        have sub := ih (frame v u h) (v::w) (a.erase (u,v)) hd hw (newTop _ _ no) hz
        have good := grow_ok f (v::w) (a.erase (u,v)) hw hd
        cases hr : grow f (v::w) (a.erase (u,v)) with
        | none =>
          rw [hr] at sub
          obtain ⟨y,z,d,ed⟩ := sub
          exact ⟨y,z,d,(E.iter hon p ed).weaken (by rw [Nat.mul_succ];omega)⟩
        | some pair =>
          obtain ⟨x,b⟩ := pair
          rw [hr] at sub good
          obtain ⟨y,z,d,hy,ed,ep⟩ := sub
          have hx := sizeWt (v::w) x good.1
          have eb := backOk k r y h x u v b N (by omega) (by omega) (by omega)
          have result := ep.add (backOn k r y h x u v b) eb
          rw [← Nat.mul_succ] at result
          dsimp only
          split
          next eq =>
            rw [ite_eq_left eq] at result
            exact ⟨y,z,d,hy,(E.iter hon p ed).weaken (by rw [Nat.mul_succ];omega),result⟩
          next ne =>
            rw [ite_eq_right ne] at result
            exact ⟨y,z,d,hy,(E.iter hon p ed).weaken (by rw [Nat.mul_succ];omega),result⟩
end DBVM.Path

namespace DBVM.Path
open Boundless.Curated.CS_E_DB_0052 DBVM.Code DBVM.Rec DBVM.EqTest DBVM.Network DBFields
open Even104DB (Node Arc)
variable {n : Nat}

open DBVM.Unique (clear clearOk)
open DBVM.Outer (readyA doneA seek Once)

def init : OpCode := .thenDo (Emit.tip 4 false) (put 17 .sep)
def clean : OpCode := .thenDo (clear 4) (.thenDo (clear 8) (put 2 .sep))
def check : OpCode := .branch 3 Option.isSome
  (.thenDo (Emit.tip 8 true) (.thenDo ascend clean)) (idle 3)
def once : OpCode := .thenDo init (.thenDo descend check)
variable (k r : Nat) (a b : List (Arc n))

theorem start : E init (readyA 10 a k r) (down (Header.little k) (Bound.unary r) [] [.source] a) 3 :=
  .seq (unitE (Emit.tipOk (frW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) false [])) (unitE ((frQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).push .sep []))

theorem finish (w : Stack) :
    E clean (up (Header.little k) (Bound.unary r) w [] .source b)
      (readyA 10 b k (r+1)) (2*w.length+1+(5+1)) := by
  have hw := clearOk (frW (graph b) (Header.little k) (Bound.unary r) [.sep] [] [] [] (node (Node.source (n:=n))) [] [] [] [] [] [] [] [] [] [] []) w
  have hx := clearOk (frX (graph b) (Header.little k) (Bound.unary r) [.sep] [] [] [] [] [] [] [] [] [] [] [] [] [] [] []) (node (Node.source (n:=n)))
  have hr := (frR (graph b) (Header.little k) [.sep] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] []).push .sep (Bound.unary r)
  exact .seq (unitE hw) (.seq (unitE hx) (unitE hr))

theorem goodEnd (w h : Stack) (t : Nat)
    (p : Pre (up (Header.little k) (Bound.unary r) w h .sink a)
             (up (Header.little k) (Bound.unary r) w [] .source b) t) :
    E check (halt (Header.little k) (Bound.unary r) w h a [.sep]) (readyA 10 b k (r+1))
      (2+(t+1+(2*w.length+1+(5+1)))+1) :=
  .yes ((frF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [.sep] Option.isSome rfl)
    (.seq (unitE (Emit.tipOk (frX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) true []))
      (.seq (p _ 1 (.exit ((frH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl))) (finish k r b w)))

theorem badEnd (w h : Stack) :
    E check (halt (Header.little k) (Bound.unary r) w h a []) (halt (Header.little k) (Bound.unary r) w h a []) 2 :=
  .no ((frF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).test [] Option.isSome rfl) (unitE (idleOk (frF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) []))

def cost (N f : Nat) := 3+(rate N*f+(2+((150*(N+1)+1)*f+1+(2*N+1+(5+1)))+1))
theorem upper (m f : Nat) (hf : f ≤ m+1) :
    cost (m+2) f ≤ 10000*(m+1)^4 := by
  have ha := Nat.mul_le_mul_left (rate (m+2)) hf
  have hb := Nat.mul_le_mul_left (150*(m+2+1)+1) hf
  unfold cost
  have hz : cost (m+2) f ≤ cost (m+2) (m+1) := by unfold cost;omega
  refine Nat.le_trans hz ?_
  simp only [cost,rate,fee,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,
    Nat.mul_one,Nat.mul_assoc,show ∀ z, m*(2*z) = 2*(m*z) from fun z => Nat.mul_left_comm _ _ z,
    show m*2 = 2*m from Nat.mul_comm _ _]
  omega

theorem onceOk : Once (m:=10) once 10000 4 := by
  intro n a k r
  have ha := start k r a
  have hd := seekOk (Header.little k) (Bound.unary r) (mass a+2) (a.length+1) [] [.source] a
    (by omega) (by simp) (by rfl) (by exact Nat.le_refl _)
  have hb := upper (mass a) (a.length+1) (Nat.succ_le_succ (countLe a))
  unfold seek
  cases hs : DBFlow.grow (a.length+1) [.source] a with
  | none =>
    rw [hs] at hd
    obtain ⟨y,z,d,h⟩ := hd
    have he := ha.seq (h.seq (badEnd k r d y z))
    obtain ⟨t,ht,ex⟩ := he
    refine ⟨t,Nat.le_trans ht (Nat.le_trans ?_ hb),graph d,[y,z,[],[],[],[],[],[],[],[],[],[],[],[],[],[]],ex⟩
    unfold cost;omega
  | some pair =>
    obtain ⟨x,b⟩ := pair
    have hg := DBFlow.grow_ok (a.length+1) [.source] a (by simp) (by omega)
    rw [hs] at hd hg
    have hx : x = .source := List.mem_singleton.mp hg.1
    subst x
    obtain ⟨y,z,d,hy,h,p⟩ := hd
    have he := ha.seq (h.seq (goodEnd k r d b y z _ p))
    obtain ⟨t,ht,ex⟩ := he
    refine ⟨t,Nat.le_trans ht (Nat.le_trans ?_ hb),ex⟩
    unfold cost;omega
end DBVM.Path

theorem BR.solution : Boundless.Curated.CS_E_DB_0052.OpenProblem :=
  DBVM.Outer.sufficient (m:=10) DBVM.Path.onceOk

