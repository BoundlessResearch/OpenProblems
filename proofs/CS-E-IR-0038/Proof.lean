import Boundless.Problems.Reserve.MachineModel
-- Bin Huang (@benny108), OpenAI Codex assistance. CS-E-IR-0038.
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K] [OrderedAdd K]
namespace Slots
inductive Level where
  | first | second | third
open Level
def gain : Level → K
  | first => 4
  | second => 2
  | third => 1
def price (u v : K) : Level → K
  | first => 2*u+v
  | second => v
  | third => 0
structure Slot (K : Type) where
  weight : K
  ideal : Level
  actual : Level
def Zone (u v : K) (s : Slot K) : Prop :=
  match s.ideal with
  | first => u < s.weight
  | second => v < s.weight ∧ s.weight < u
  | third => s.weight < v

def value (f : Slot K → Level) (s : Slot K) := s.weight * gain (f s)
def net (u v : K) (f : Slot K → Level) (s : Slot K) :=
  value f s - price u v (f s)

theorem localGap (u v : K) (h : v<u) (s : Slot K) (z : Zone u v s) :
    net u v Slot.actual s ≤ net u v Slot.ideal s ∧
    (net u v Slot.actual s = net u v Slot.ideal s → s.actual=s.ideal) := by
  obtain ⟨w,i,a⟩ := s
  cases i <;> cases a <;> simp [Zone,net,value,gain,price] at * <;> grind

theorem totalGap (u v : K) (h : v<u) (xs : List (Slot K))
    (z : ∀ s ∈ xs, Zone u v s) :
    (xs.map (net u v Slot.actual)).sum ≤ (xs.map (net u v Slot.ideal)).sum ∧
    ((xs.map (net u v Slot.actual)).sum = (xs.map (net u v Slot.ideal)).sum →
      ∀ s ∈ xs, s.actual=s.ideal) := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have ha := localGap u v h a (z a (by simp))
    have hl := ih (fun s hs => z s (by simp [hs]))
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem split (u v : K) (f : Slot K → Level) (xs : List (Slot K)) :
    (xs.map (net u v f)).sum = (xs.map (value f)).sum -
      ((xs.map f).map (price u v)).sum := by
  induction xs with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,net]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem permSum {l k : List K} (p : l.Perm k) : l.sum=k.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ i j => exact i.trans j

theorem optimal (u v : K) (h : v<u) (xs : List (Slot K))
    (z : ∀ s ∈ xs, Zone u v s)
    (p : (xs.map Slot.actual).Perm (xs.map Slot.ideal)) :
    (xs.map (value Slot.actual)).sum ≤ (xs.map (value Slot.ideal)).sum ∧
    ((xs.map (value Slot.actual)).sum = (xs.map (value Slot.ideal)).sum ↔
      ∀ s ∈ xs, s.actual=s.ideal) := by
  have e := permSum (p.map (price u v))
  have t := totalGap u v h xs z
  rw [split,split,e] at t
  refine ⟨by grind,fun he => t.2 (by rw [he]),fun he => ?_⟩
  have m : xs.map (value Slot.actual) = xs.map (value Slot.ideal) := by
    apply List.map_congr_left
    intro s hs
    unfold value
    rw [he s hs]
  rw [m]
end Slots
#print axioms Slots.optimal

namespace Slots.Graph
open Level
-- A vertex is represented by the ranked positions of its incident edges.
structure Vertex where
  x : Nat
  y : Nat
  z : Nat
def edges (r : Vertex) := [r.x,r.y,r.z]
def block (n j : Nat) : Level :=
  if j<n then first else if j<2*n then second else third
def proper (n : Nat) (r : Vertex) :=
  block n r.x ≠ block n r.y ∧ block n r.x ≠ block n r.z ∧ block n r.y ≠ block n r.z
def row (n : Nat) (w : Nat → K) (r : Vertex) : List (Slot K) :=
  [⟨w r.x,block n r.x,first⟩,⟨w r.y,block n r.y,second⟩,⟨w r.z,block n r.z,third⟩]
def columns (n : Nat) := List.range n ++ List.range n
def positions (n i : Nat) := [i,n+i,2*n+i]
def cubic (n : Nat) (rs : List Vertex) :=
  rs.length=2*n ∧ (∀ r ∈ rs, r.x<r.y ∧ r.y<r.z) ∧
  (rs.flatMap edges).Perm ((columns n).flatMap (positions n))

omit [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem labels (n : Nat) (w : Nat → K) (rs : List Vertex) (g : cubic n rs) :
    ((rs.flatMap (row n w)).map Slot.actual).Perm
      ((rs.flatMap (row n w)).map Slot.ideal) := by
  have e := g.2.2.map (block n)
  have a : (rs.flatMap (row n w)).map Slot.ideal =
      (rs.flatMap edges).map (block n) := by
    clear e g
    induction rs with
    | nil => rfl
    | cons r l ih =>
      simp only [List.flatMap_cons,List.map_append]
      rw [ih]
      rfl
  rw [a]
  apply List.Perm.trans _ e.symm
  have aux (l : List Vertex) (is : List Nat) (len : l.length=is.length)
      (ok : ∀ i ∈ is, i<n) :
      (l.flatMap (row n w)).map Slot.actual =
      (is.flatMap (positions n)).map (block n) := by
    induction l generalizing is with
    | nil => cases is <;> simp_all
    | cons r l ih =>
      cases is with
      | nil => simp at len
      | cons i is =>
        have hi := ok i (by simp)
        simp only [List.flatMap_cons,List.map_append]
        rw [ih is (by simpa using len) (by grind)]
        simp [row,positions,block,hi,show ¬n+i<n by omega,show n+i<2*n by omega,
          show ¬2*n+i<n by omega,show ¬2*n+i<2*n by omega]
  rw [aux rs (columns n) (by simp [columns,g.1]; omega) (by simp [columns])]

def ceiling (n : Nat) (w : Nat → K) :=
  (((columns n).flatMap (positions n)).map (fun j => w j * gain (block n j))).sum

def Margin (u v d w : K) : Level → Prop
  | first => u+d ≤ w
  | second => v+d ≤ w ∧ w+d ≤ u
  | third => w+d ≤ v

theorem strictLoss (u v d w : K) (h : v < u) (p : 0 < d) (i a : Level)
    (m : Margin u v d w i) :
    let s : Slot K := ⟨w,i,a⟩
    net u v Slot.actual s ≤ net u v Slot.ideal s ∧
    (i ≠ a → net u v Slot.actual s + d ≤ net u v Slot.ideal s) := by
  cases i <;> cases a <;> simp [Margin,net,value,gain,price] at * <;> grind

noncomputable def charge (n : Nat) (d : K) (r : Vertex) : K := by
  classical exact if proper n r then 0 else d

theorem stability (n : Nat) (w : Nat → K) (u v d : K) (h : v < u) (p : 0 < d)
    (sep : ∀ j, Margin u v d (w j) (block n j))
    (rs : List Vertex) (g : cubic n rs) :
    ((rs.flatMap (row n w)).map (value Slot.actual)).sum +
      (rs.map (charge n d)).sum ≤ ceiling n w := by
  have aux (l : List Vertex) :
      ((l.flatMap (row n w)).map (net u v Slot.actual)).sum +
        (l.map (charge n d)).sum ≤ ((l.flatMap (row n w)).map (net u v Slot.ideal)).sum := by
    induction l with
    | nil => simp; grind
    | cons r l ih =>
      have a := strictLoss u v d _ h p _ first (sep r.x)
      have b := strictLoss u v d _ h p _ second (sep r.y)
      have c := strictLoss u v d _ h p _ third (sep r.z)
      simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_cons]
      simp only [row,List.cons_append,List.map_cons,List.map_nil,List.sum_cons,List.nil_append] at ih ⊢
      rw [charge]
      split
      · grind
      · rename_i bad
        have mis : block n r.x ≠ first ∨ block n r.y ≠ second ∨ block n r.z ≠ third := by
          unfold proper at bad; grind
        rcases mis with f|f|f
        · have := a.2 f; grind
        · have := b.2 f; grind
        · have := c.2 f; grind
  have eq : ((rs.flatMap (row n w)).map (value Slot.ideal)).sum = ceiling n w := by
    have a (l : List Vertex) : (l.flatMap (row n w)).map (value Slot.ideal) =
        (l.flatMap edges).map (fun j => w j * gain (block n j)) := by
      induction l with
      | nil => rfl
      | cons r l ih =>
        simp only [List.flatMap_cons,List.map_append]
        rw [ih]
        rfl
    rw [a]
    exact permSum (g.2.2.map _)
  have e := permSum ((labels n w rs g).map (price u v))
  have t := aux rs
  rw [Slots.split, Slots.split, e, eq] at t
  grind

theorem noSingleton (n : Nat) (w : Nat → K) (d : K) (p : 0 < d)
    (rs : List Vertex) (g : cubic n rs) (small : (rs.map (charge n d)).sum < d+d) :
    ∀ r ∈ rs, proper n r := by
  let A := fun l : List Vertex => ((l.flatMap (row n w)).map Slot.actual)
  let I := fun l : List Vertex => ((l.flatMap (row n w)).map Slot.ideal)
  have good (l : List Vertex) (ord : ∀ r ∈ l, r.x < r.y ∧ r.y < r.z)
      (ok : ∀ r ∈ l, proper n r) : A l = I l := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      simp only [List.forall_mem_cons] at ord ok
      have e := ih ord.2 ok.2
      have f := ord.1
      have q := ok.1
      unfold A I at *
      simp only [List.flatMap_cons,List.map_append,e]
      simp [row]
      unfold proper block at q
      unfold block
      grind
  have low (l : List Vertex) : 0 ≤ (l.map (charge n d)).sum ∧
      ((l.map (charge n d)).sum < d → ∀ r ∈ l, proper n r) := by
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons,List.forall_mem_cons]
      rw [charge]
      split <;> grind
  have perm : (A rs).Perm (I rs) := labels n w rs g
  have ord := g.2.1
  clear g
  induction rs with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons,List.sum_cons] at small
    simp only [List.forall_mem_cons] at ord ⊢
    rw [charge] at small
    unfold A I at perm
    simp only [List.flatMap_cons,List.map_append] at perm
    split at small
    · rename_i ok
      have e := good [r] (by simp [ord.1]) (by simp [ok])
      simp only [A,I,List.flatMap_cons,List.flatMap_nil,List.append_nil] at e
      rw [e] at perm
      exact ⟨ok,ih (by grind) ((List.perm_append_left_iff _).mp perm) ord.2⟩
    · have ok := (low l).2 (by grind)
      have e := good l ord.2 ok
      unfold A I at e
      rw [e] at perm
      have eq := (List.perm_append_left_iff _).mp (List.perm_append_comm.trans (perm.trans List.perm_append_comm))
      have nd := eq.nodup_iff.mp (by simp [row])
      simp [row] at nd
      exact ⟨by unfold proper; grind,ok⟩

theorem nearCeiling (n : Nat) (w : Nat → K) (u v d : K) (h : v < u) (p : 0 < d)
    (sep : ∀ j, Margin u v d (w j) (block n j))
    (rs : List Vertex) (g : cubic n rs)
    (near : ceiling n w < ((rs.flatMap (row n w)).map (value Slot.actual)).sum + (d+d)) :
    ∀ r ∈ rs, proper n r := by
  have := stability n w u v d h p sep rs g
  exact noSingleton n w d p rs g (by grind)

theorem certificate (n : Nat) (w : Nat → K) (u v : K) (h : v<u)
    (sep : ∀ j : Nat, Zone u v ⟨w j, block n j, first⟩)
    (rs : List Vertex) (g : cubic n rs) :
    let score := ((rs.flatMap (row n w)).map (value Slot.actual)).sum
    score ≤ ceiling n w ∧ (score = ceiling n w ↔ ∀ r ∈ rs, proper n r) := by
  have z : ∀ s ∈ rs.flatMap (row n w), Zone u v s := by
    intro s hs
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hs
    simp [row] at hr
    rcases hr with e|e|e
    · rw [e]; exact sep r.x
    · rw [e]; exact sep r.y
    · rw [e]; exact sep r.z
  have eq : ((rs.flatMap (row n w)).map (value Slot.ideal)).sum = ceiling n w := by
    have a (l : List Vertex) : (l.flatMap (row n w)).map (value Slot.ideal) =
        (l.flatMap edges).map (fun j => w j * gain (block n j)) := by
      induction l with
      | nil => rfl
      | cons r l ih =>
        simp only [List.flatMap_cons,List.map_append]
        rw [ih]
        rfl
    rw [a]
    exact permSum (g.2.2.map _)
  have t := optimal u v h _ z (labels n w rs g)
  rw [eq] at t
  refine ⟨t.1,t.2.trans ?_⟩
  simp only [List.mem_flatMap,forall_exists_index,and_imp]
  have ord := g.2.1
  constructor
  · intro ok r hr
    have x := ok (⟨w r.x,block n r.x,first⟩) r hr (by simp [row])
    have y := ok (⟨w r.y,block n r.y,second⟩) r hr (by simp [row])
    have zz := ok (⟨w r.z,block n r.z,third⟩) r hr (by simp [row])
    unfold proper
    grind
  · intro ok s r hr hs
    have o := ord r hr
    have d := ok r hr
    simp [row] at hs
    unfold proper block at d
    unfold block at hs
    grind
end Slots.Graph
#print axioms Slots.Graph.certificate

namespace Slots.Graph
-- Rows name incident edge IDs by colour, before ranking.
def coloured (n : Nat) (rs : List Vertex) (a b c : List Nat) : Prop :=
  rs.length = 2*n ∧ (a ++ b ++ c).Nodup ∧
  (rs.map Vertex.x).Perm (a ++ a) ∧
  (rs.map Vertex.y).Perm (b ++ b) ∧
  (rs.map Vertex.z).Perm (c ++ c)

def rank (order : List Nat) (r : Vertex) : Vertex :=
  ⟨order.idxOf r.x, order.idxOf r.y, order.idxOf r.z⟩

theorem transposeRows {α : Type} (rs : List α) (f g h : α → Nat) :
    (rs.flatMap fun r => [f r,g r,h r]).Perm (rs.map f ++ rs.map g ++ rs.map h) := by
  apply List.perm_iff_count.mpr
  intro j
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.count_append] at ih
    simp only [List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,List.count_nil]
    omega

theorem enumerate (xs : List Nat) (d : xs.Nodup) :
    xs.map (fun i => xs.idxOf i) = List.range xs.length := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,d.idxOf_getElem]

theorem projection (rs : List Vertex) (f : Vertex → Nat) (xs : List Nat)
    (p : (rs.map f).Perm (xs++xs)) (len : rs.length=2*n)
    (order : List Nat) (d : xs.Nodup) (k : Nat)
    (offset : ∀ i ∈ xs, order.idxOf i=k+xs.idxOf i) :
    (rs.map (fun r => order.idxOf (f r))).Perm ((columns n).map (fun i => k+i)) ∧
    ∀ r ∈ rs, k ≤ order.idxOf (f r) ∧ order.idxOf (f r) < k+n := by
  have e := p.length_eq
  simp at e
  have z : xs.length=n := by omega
  constructor
  · have eq : xs.map (fun i => order.idxOf i) = (List.range n).map (fun i => k+i) := by
      rw [← z,← enumerate xs d,List.map_map]
      exact List.map_congr_left offset
    have t := p.map (fun i => order.idxOf i)
    rw [List.map_append,eq,List.map_map] at t
    unfold columns
    rw [List.map_append]
    exact t
  · intro r hr
    have a := p.mem_iff.mp (List.mem_map.mpr ⟨r,hr,rfl⟩ : f r ∈ rs.map f)
    have b : f r ∈ xs := by simpa using a
    rw [offset _ b]
    have := List.idxOf_lt_length_of_mem b
    omega

theorem construct (n : Nat) (rs : List Vertex) (a b c : List Nat)
    (h : coloured n rs a b c) :
    let order := a++b++c
    let ranked := rs.map (rank order)
    order.length=3*n ∧ cubic n ranked ∧ ∀ r ∈ ranked, proper n r := by
  obtain ⟨len,nd,px,py,pz⟩ := h
  obtain ⟨dab,dc,sep⟩ := List.nodup_append.mp nd
  obtain ⟨da,db,ab⟩ := List.nodup_append.mp dab
  have la := px.length_eq
  have lb := py.length_eq
  have lc := pz.length_eq
  simp at la lb lc
  let order := a++b++c
  obtain ⟨mx,hx⟩ := projection rs _ a px len order da 0 (by
    intro i hi
    simp [order,List.idxOf_append,hi])
  obtain ⟨my,hy⟩ := projection rs _ b py len order db n (by
    intro i hi
    have ne : i ∉ a := fun ha => ab i ha i hi rfl
    simp [order,List.idxOf_append,hi,ne]
    omega)
  obtain ⟨mz,hz⟩ := projection rs _ c pz len order dc (2*n) (by
    intro i hi
    have ne : i ∉ a++b := fun ha => sep i ha i hi rfl
    unfold order
    rw [List.idxOf_append,ite_eq_right ne,List.length_append]
    omega)
  have ranges (r : Vertex) (hr : r ∈ rs) :
      (rank order r).x < n ∧ n ≤ (rank order r).y ∧ (rank order r).y < 2*n ∧
      2*n ≤ (rank order r).z ∧ (rank order r).z < 3*n := by
    have := hx r hr
    have := hy r hr
    have := hz r hr
    unfold rank
    simp only
    omega
  refine ⟨by simp only [List.length_append]; omega,⟨by simp [len],?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have := ranges s hs
    change (rank order s).x < (rank order s).y ∧ (rank order s).y < (rank order s).z
    omega
  · rw [List.flatMap_map]
    have z := (mx.append my).append mz
    simp only [Nat.zero_add] at z
    exact (transposeRows rs (fun r => order.idxOf r.x) (fun r => order.idxOf r.y)
      (fun r => order.idxOf r.z)).trans (z.trans
      (transposeRows (columns n) id (fun i => n+i) (fun i => 2*n+i)).symm)
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have := ranges s hs
    change proper n (rank order s)
    unfold proper block
    grind

theorem attain (n : Nat) (w : Nat → K) (u v : K) (h : v<u)
    (sep : ∀ j : Nat, Zone u v ⟨w j, block n j, Level.first⟩)
    (rs : List Vertex) (a b c : List Nat) (g : coloured n rs a b c) :
    ∃ order : List Nat, order.Nodup ∧ order.length=3*n ∧
      cubic n (rs.map (rank order)) ∧
      (((rs.map (rank order)).flatMap (row n w)).map (value Slot.actual)).sum = ceiling n w := by
  obtain ⟨len,ok,p⟩ := construct n rs a b c g
  exact ⟨a++b++c,g.2.1,len,ok,(certificate n w u v h sep _ ok).2.mpr p⟩
end Slots.Graph
#print axioms Slots.Graph.attain

namespace Slots.Graph
def byColour (colour : Nat → Nat) (j : Nat) (es : List Nat) :=
  es.filter (fun e => colour e == j)

theorem byClass (rs : List Vertex) (es : List Nat) (colour : Nat → Nat)
    (inc : (rs.flatMap edges).Perm (es++es)) (j : Nat) (f : Vertex → Nat)
    (one : ∀ r ∈ rs, byColour colour j (edges r) = [f r]) :
    (rs.map f).Perm (byColour colour j es ++ byColour colour j es) := by
  have eq : byColour colour j (rs.flatMap edges) = rs.map f := by
    clear inc
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have u := one r (by simp)
      have v := ih (by intro s hs; exact one s (by simp [hs]))
      unfold byColour at *
      rw [List.flatMap_cons,List.filter_append,u,v]
      rfl
  rw [← eq]
  unfold byColour
  rw [← List.filter_append]
  exact inc.filter _

theorem fromInput (n : Nat) (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (colour : Nat → Nat)
    (ok : ∀ r ∈ rs, (edges r |>.map colour).Perm [0,1,2]) :
    ∃ sort : Vertex → Vertex, (∀ r ∈ rs, (edges (sort r)).Perm (edges r)) ∧
    ∃ a b c : List Nat, (a++b++c).Perm es ∧ coloured n (rs.map sort) a b c := by
  let pick := fun (j : Nat) (r : Vertex) => (byColour colour j (edges r)).headD 0
  have localOrder (r : Vertex) (hr : r ∈ rs) :
      byColour colour 0 (edges r)=[pick 0 r] ∧
      byColour colour 1 (edges r)=[pick 1 r] ∧
      byColour colour 2 (edges r)=[pick 2 r] ∧
      [pick 0 r,pick 1 r,pick 2 r].Perm (edges r) := by
    have p := ok r hr
    have e (j : Nat) (hj : j ∈ [0,1,2]) := p.mem_iff.mpr hj
    have e0 := e 0 (by simp)
    have e1 := e 1 (by simp)
    have e2 := e 2 (by simp)
    simp [edges] at e0 e1 e2
    unfold pick byColour edges
    simp only [List.filter_cons,List.filter_nil]
    grind
  let sort := fun r => Vertex.mk (pick 0 r) (pick 1 r) (pick 2 r)
  have orig : ((rs.map sort).flatMap edges).Perm (rs.flatMap edges) := by
    rw [List.flatMap_map]
    suffices ∀ xs : List Vertex, (∀ r ∈ xs, r ∈ rs) →
        (xs.flatMap (edges ∘ sort)).Perm (xs.flatMap edges) from this rs (by simp)
    intro xs
    induction xs with
    | nil => simp
    | cons r xs ih =>
      intro sub
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (localOrder r (sub r (by simp))).2.2.2.append (ih (by intro s hs; exact sub s (by simp [hs])))
  have x := byClass rs es colour inc 0 (pick 0) (fun r hr => (localOrder r hr).1)
  have y := byClass rs es colour inc 1 (pick 1) (fun r hr => (localOrder r hr).2.1)
  have z := byClass rs es colour inc 2 (pick 2) (fun r hr => (localOrder r hr).2.2.1)
  have m := (transposeRows rs (pick 0) (pick 1) (pick 2)).trans ((x.append y).append z)
  rw [List.flatMap_map] at orig
  have q := m.symm.trans (orig.trans inc)
  have perm : (byColour colour 0 es ++ byColour colour 1 es ++ byColour colour 2 es).Perm es := by
    apply List.perm_iff_count.mpr
    intro e
    have := List.perm_iff_count.mp q e
    simp only [List.count_append] at *
    omega
  refine ⟨sort,fun r hr => (localOrder r hr).2.2.2,_,_,_,perm,by simp [len],
    perm.nodup_iff.mpr nd,?_,?_,?_⟩
  · rw [List.map_map]; exact x
  · rw [List.map_map]; exact y
  · rw [List.map_map]; exact z
end Slots.Graph
#print axioms Slots.Graph.fromInput

namespace Slots.Graph
theorem colouredRanking (n : Nat) (w : Nat → K) (u v : K) (h : v<u)
    (sep : ∀ j : Nat, Zone u v ⟨w j, block n j, Level.first⟩)
    (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (colour : Nat → Nat) (ok : ∀ r ∈ rs, (edges r |>.map colour).Perm [0,1,2]) :
    ∃ (order : List Nat) (sort : Vertex → Vertex), order.Perm es ∧
      (∀ r ∈ rs, (edges (sort r)).Perm (edges r)) ∧
      cubic n ((rs.map sort).map (rank order)) ∧
      ((((rs.map sort).map (rank order)).flatMap (row n w)).map
         (value Slot.actual)).sum = ceiling n w := by
  obtain ⟨sort,hs,a,b,c,perm,g⟩ := fromInput n rs es len nd inc colour ok
  obtain ⟨_,cub,p⟩ := construct n (rs.map sort) a b c g
  exact ⟨a++b++c,sort,perm,hs,cub,(certificate n w u v h sep _ cub).2.mpr p⟩
end Slots.Graph
#print axioms Slots.Graph.colouredRanking

namespace Slots.Graph
def arrange (r : Vertex) : Vertex :=
  if r.x ≤ r.y then
    if r.y ≤ r.z then r else if r.x ≤ r.z then ⟨r.x,r.z,r.y⟩ else ⟨r.z,r.x,r.y⟩
  else if r.x ≤ r.z then ⟨r.y,r.x,r.z⟩ else if r.y ≤ r.z then ⟨r.y,r.z,r.x⟩ else ⟨r.z,r.y,r.x⟩

theorem rearranged (r : Vertex) : (edges (arrange r)).Perm (edges r) := by
  apply List.perm_iff_count.mpr
  intro i
  unfold arrange
  split <;> repeat' first | rfl | split | (simp only [edges,List.count_cons]; omega)

theorem strict (r : Vertex) (h : (edges r).Nodup) :
    (arrange r).x < (arrange r).y ∧ (arrange r).y < (arrange r).z := by
  simp [edges] at h
  unfold arrange
  grind

theorem blocks (n : Nat) :
    ((columns n).flatMap (positions n)).Perm (List.range (3*n) ++ List.range (3*n)) := by
  refine (transposeRows (columns n) id (fun i => n+i) (fun i => 2*n+i)).trans ?_
  have q : List.range (3*n) = List.range n ++ (List.range n).map (fun i => n+i) ++
      (List.range n).map (fun i => 2*n+i) := by
    rw [show 3*n=2*n+n by omega,List.range_add]
    rw [show List.range (2*n)=List.range n ++ (List.range n).map (fun i => n+i) by
      rw [show 2*n=n+n by omega,List.range_add]]
  apply List.perm_iff_count.mpr
  intro i
  simp only [columns,q,List.map_id,List.map_append,List.count_append]
  omega

def ranked (order : List Nat) (r : Vertex) := arrange (rank order r)

theorem injectIndex (order : List Nat) (a b : Nat) (ha : a ∈ order) (hb : b ∈ order)
    (e : order.idxOf a = order.idxOf b) : a=b := by
  have x := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have y := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  grind

theorem allRanks (n : Nat) (rs : List Vertex) (es order : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (distinct : ∀ r ∈ rs, (edges r).Nodup) (perm : order.Perm es) :
    cubic n (rs.map (ranked order)) := by
  have sz : (rs.flatMap edges).length=3*rs.length := by
    clear len inc distinct
    induction rs with
    | nil => simp
    | cons r rs ih => rw [List.flatMap_cons,List.length_append,ih]; simp [edges]; omega
  have size : order.length=3*n := by
    have e := inc.length_eq
    rw [List.length_append] at e
    rw [perm.length_eq]
    omega
  refine ⟨by simp [len],?_,?_⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    apply strict
    have mem (i : Nat) (hi : i ∈ edges r) : i ∈ order := by
      have := inc.mem_iff.mp (List.mem_flatMap.mpr ⟨r,hr,hi⟩)
      exact perm.mem_iff.mpr (by simpa using this)
    have x := mem r.x (by simp [edges])
    have y := mem r.y (by simp [edges])
    have z := mem r.z (by simp [edges])
    have d := distinct r hr
    simp [edges,rank] at d ⊢
    grind [injectIndex]
  · have p : ((rs.map (ranked order)).flatMap edges).Perm
        ((rs.flatMap edges).map (fun i => order.idxOf i)) := by
      clear inc distinct sz len
      induction rs with
      | nil => simp
      | cons r rs ih =>
        rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append]
        exact (rearranged (rank order r)).append ih
    have q := (inc.trans (perm.symm.append perm.symm)).map (fun i => order.idxOf i)
    rw [List.map_append,enumerate order (perm.nodup_iff.mpr nd),size] at q
    exact (p.trans q).trans (blocks n).symm

def paint (n : Nat) (j : Nat) := if j<n then 0 else if j<2*n then 1 else 2

theorem extract (n : Nat) (order : List Nat) (r : Vertex)
    (h : proper n (ranked order r)) :
    ((edges r).map (fun i => paint n (order.idxOf i))).Perm [0,1,2] := by
  have p := (rearranged (rank order r)).symm.map (paint n)
  refine p.trans ?_
  change ((edges (ranked order r)).map (paint n)).Perm _
  generalize ranked order r = s at *
  unfold proper block at h
  simp only [edges,List.map_cons,List.map_nil,paint]
  grind

theorem canonical (order : List Nat) (r s : Vertex) (p : (edges s).Perm (edges r))
    (h : (rank order s).x < (rank order s).y ∧ (rank order s).y < (rank order s).z) :
    ranked order r = rank order s := by
  have q : (edges (rank order s)).Perm (edges (rank order r)) :=
    p.map (fun i => order.idxOf i)
  have d : (edges (rank order s)).Pairwise (· < ·) := by simp [edges]; omega
  have e := strict (rank order r) (q.nodup_iff.mp (by simp [edges]; omega))
  have v : (edges (ranked order r)).Pairwise (· < ·) := by
    unfold ranked edges
    simp
    omega
  have eq := ((rearranged (rank order r)).trans q.symm).eq_of_pairwise
    (by intro a b _ _ x y; omega) v d
  change edges (ranked order r) = edges (rank order s) at eq
  generalize ranked order r = x at eq ⊢
  generalize rank order s = y at eq ⊢
  cases x
  cases y
  simp [edges] at eq
  grind

def score (n : Nat) (w : Nat → K) (rs : List Vertex) (order : List Nat) :=
  (((rs.map (ranked order)).flatMap (row n w)).map (value Slot.actual)).sum

theorem equivalence (n : Nat) (w : Nat → K) (u v : K) (h : v<u)
    (sep : ∀ j : Nat, Zone u v ⟨w j, block n j, Level.first⟩)
    (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (distinct : ∀ r ∈ rs, (edges r).Nodup) :
    (∀ order : List Nat, order.Perm es → score n w rs order ≤ ceiling n w) ∧
    ((∃ order : List Nat, order.Perm es ∧ score n w rs order = ceiling n w) ↔
      ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  have cert (order : List Nat) (p : order.Perm es) :=
    certificate n w u v h sep _ (allRanks n rs es order len nd inc distinct p)
  refine ⟨fun order p => (cert order p).1,?_,?_⟩
  · rintro ⟨order,p,eq⟩
    refine ⟨fun i => paint n (order.idxOf i),?_⟩
    intro r hr
    exact extract n order r ((cert order p).2.mp eq _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · rintro ⟨colour,ok⟩
    obtain ⟨order,sort,p,hs,cub,eq⟩ := colouredRanking n w u v h sep rs es len nd inc colour ok
    have same : rs.map (ranked order) = (rs.map sort).map (rank order) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      apply canonical order r (sort r) (hs r hr)
      exact cub.2.1 _ (List.mem_map.mpr ⟨sort r,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩)
    refine ⟨order,p,?_⟩
    unfold score
    rw [same]
    exact eq
end Slots.Graph
#print axioms Slots.Graph.equivalence

namespace Slots.Graph
theorem optimizerTest (n : Nat) (hn : 0<n) (w : Nat → K)
    (dec : ∀ i j, i < j → w j < w i)
    (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (best : List Nat) (p : best.Perm es)
    (optimalOrder : ∀ order : List Nat, order.Perm es → score n w rs order ≤ score n w rs best) :
    (∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
    ∀ r ∈ rs, ((edges r).map (fun i => paint n (best.idxOf i))).Perm [0,1,2] := by
  let u := (w (n-1)+w n)/2
  let v := (w (2*n-1)+w (2*n))/2
  have first := dec (n-1) n (by omega)
  have last := dec (2*n-1) (2*n) (by omega)
  have weak (i j : Nat) (le : i≤j) : w j ≤ w i := by
    by_cases q : i=j
    · grind
    · have := dec i j (by omega); grind
  have mid := weak n (2*n-1) (by omega)
  have gap (x y : K) (lt : y<x) : y<(x+y)/2 ∧ (x+y)/2<x := by
    have := Field.mul_inv_cancel (show (2:K)≠0 by grind)
    grind
  have f : w n < u ∧ u < w (n-1) := gap _ _ first
  have l : w (2*n) < v ∧ v < w (2*n-1) := gap _ _ last
  have h : v<u := by grind
  have sep : ∀ j : Nat, Zone u v ⟨w j,block n j,Level.first⟩ := by
    intro j
    unfold block
    split
    · change u < w j
      have := weak j (n-1) (by omega)
      grind
    · split
      · change v < w j ∧ w j < u
        have := weak n j (by omega)
        have := weak j (2*n-1) (by omega)
        grind
      · change w j < v
        have := weak (2*n) j (by omega)
        grind
  constructor
  · intro yes
    have eq := equivalence n w u v h sep rs es len nd inc distinct
    obtain ⟨order,po,hit⟩ := eq.2.mpr yes
    have lo := optimalOrder order po
    have hi := eq.1 best p
    have top : score n w rs best=ceiling n w := by grind
    have ok := (certificate n w u v h sep _ (allRanks n rs es best len nd inc distinct p)).2.mp top
    intro r hr
    exact extract n best r (ok _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · exact fun ok => ⟨_,ok⟩
end Slots.Graph
#print axioms Slots.Graph.optimizerTest

namespace Slots.Graph
theorem ratioDecrease (c a b : K) (hc : 0<c) (ha : 0<a) (hab : a<b) : c/b<c/a := by
  have hb : 0<b := by grind
  have x := Field.mul_inv_cancel (show a≠0 by grind)
  have y := Field.mul_inv_cancel (show b≠0 by grind)
  have diff : 0<c*(b-a) := OrderedRing.mul_pos hc (by grind)
  have eq : (c/a-c/b)*(a*b)=c*(b-a) := by grind
  have ab := OrderedRing.mul_pos ha hb
  by_cases q : c/b<c/a
  · exact q
  · have r := OrderedRing.mul_nonneg (show 0≤c/b-c/a by grind) (show 0≤a*b by grind)
    grind

def prior (r : Vertex) (j : Nat) := ((edges r).filter fun i => i<j).length
def term (w : Nat → K) (r : Vertex) (j : Nat) :=
  if j ∈ edges r then w j * ((1:K)/2)^prior r j else 0

omit [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem counts (r : Vertex) (h : r.x<r.y ∧ r.y<r.z) :
    prior r r.x=0 ∧ prior r r.y=1 ∧ prior r r.z=2 := by
  simp [prior,edges,h.1,h.2,show r.x<r.z by omega,show ¬r.y<r.x by omega,
    show ¬r.z<r.x by omega,show ¬r.z<r.y by omega]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem sparse (xs : List Nat) (r : Vertex) (w : Nat → K) (d : xs.Nodup)
    (dr : (edges r).Nodup) (sub : ∀ i ∈ edges r, i ∈ xs) :
    (xs.map (term w r)).sum = ((edges r).map (term w r)).sum := by
  let p := fun i => decide (i ∈ edges r)
  have e : (xs.map (term w r)).sum = ((xs.filter p).map (term w r)).sum := by
    clear d sub
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases h : i ∈ edges r
      · simp [p,h] at ih ⊢
        rw [ih]
      · simp [p,h,term] at ih ⊢
        grind
  rw [e]
  apply permSum
  apply List.Perm.map
  have nd : (xs.filter p).Nodup := List.Pairwise.filter p d
  apply (List.perm_ext_iff_of_nodup nd dr).mpr
  intro i
  simp [p]
  exact sub i

omit [OrderedAdd K] in
theorem rowScore (n : Nat) (r : Vertex) (w : Nat → K)
    (ord : r.x<r.y ∧ r.y<r.z) (sub : ∀ i ∈ edges r, i < 3*n) :
    ((row n w r).map (value Slot.actual)).sum =
    4 * ((List.range (3*n)).map (term w r)).sum := by
  rw [sparse _ _ _ List.nodup_range (by simp [edges]; omega)
    (fun i hi => List.mem_range.mpr (sub i hi))]
  obtain ⟨x,y,z⟩ := counts r ord
  have := Field.mul_inv_cancel (show (2:K)≠0 by grind)
  simp [row,term,edges,x,y,z,value,gain]
  grind

def dcg (n : Nat) (w : Nat → K) (rows : List Vertex) :=
  ((List.range (3*n)).map fun j => w j *
    (rows.map fun r => if j ∈ edges r then ((1:K)/2)^prior r j else 0).sum).sum

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem addRow (n : Nat) (w : Nat → K) (r : Vertex) (rs : List Vertex) :
    dcg n w (r::rs) = ((List.range (3*n)).map (term w r)).sum + dcg n w rs := by
  unfold dcg
  induction List.range (3*n) with
  | nil => simp; grind
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,term] at *
    split <;> grind

omit [OrderedAdd K] in
theorem scoreIdentity (n : Nat) (w : Nat → K) (rs : List Vertex) (g : cubic n rs) :
    ((rs.flatMap (row n w)).map (value Slot.actual)).sum = 4 * dcg n w rs := by
  have sub (r : Vertex) (hr : r ∈ rs) (i : Nat) (hi : i ∈ edges r) : i < 3*n := by
    have := (g.2.2.trans (blocks n)).mem_iff.mp (List.mem_flatMap.mpr ⟨r,hr,hi⟩)
    simpa using this
  have ord := g.2.1
  clear g
  induction rs with
  | nil =>
    unfold dcg
    simp only [List.flatMap_nil,List.map_nil,List.sum_nil]
    induction List.range (3*n) with
    | nil => simp; grind
    | cons i l ih => simp only [List.map_cons,List.sum_cons]; grind
  | cons r rs ih =>
    have a := rowScore n r w (ord r (by simp)) (sub r (by simp))
    have b := ih (fun s hs => sub s (by simp [hs])) (fun s hs => ord s (by simp [hs]))
    rw [List.flatMap_cons,List.map_append,addRow]
    simp only [row,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.sum_cons,List.sum_nil] at a b ⊢
    grind

-- L j represents the denominator at zero-based position j, including its offset.
theorem ratioTest (n : Nat) (hn : 0<n) (L : Nat → K)
    (positive : 0<L 0) (increasing : ∀ i j, i<j → L i<L j)
    (rs : List Vertex) (es : List Nat)
    (len : rs.length=2*n) (nd : es.Nodup) (inc : (rs.flatMap edges).Perm (es++es))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (best : List Nat) (p : best.Perm es)
    (opt : ∀ order : List Nat, order.Perm es →
      dcg n (fun j => L 0/L j) (rs.map (ranked order)) ≤
      dcg n (fun j => L 0/L j) (rs.map (ranked best))) :
    (∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
    ∀ r ∈ rs, ((edges r).map (fun i => paint n (best.idxOf i))).Perm [0,1,2] := by
  let w := fun j => L 0/L j
  have dec : ∀ i j, i<j → w j<w i := by
    intro i j ij
    apply ratioDecrease _ _ _ positive _ (increasing i j ij)
    by_cases e : i=0
    · exact e.symm ▸ positive
    · have := increasing 0 i (by omega)
      grind
  apply optimizerTest n hn w dec rs es len nd inc distinct best p
  intro order po
  unfold score
  rw [scoreIdentity n w _ (allRanks n rs es order len nd inc distinct po),
      scoreIdentity n w _ (allRanks n rs es best len nd inc distinct p)]
  have h : dcg n w (rs.map (ranked order)) ≤ dcg n w (rs.map (ranked best)) := opt order po
  grind
end Slots.Graph
#print axioms Slots.Graph.scoreIdentity
#print axioms Slots.Graph.ratioTest

namespace Slots.Graph
variable {m : Nat}
def bij (π : Fin m → Fin m) : Prop :=
  (∀ i j, π i = π j → i=j) ∧ ∀ d, ∃ i, π i = d
def ids (π : Fin m → Fin m) := (List.finRange m).map fun i => (π i).val

theorem rangeVal (m : Nat) :
    (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem readRows (rs : List Vertex) :
    (List.finRange rs.length).map rs.get = rs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem encodeOrder (π : Fin m → Fin m) (b : bij π) : (ids π).Perm (List.range m) := by
  have d : (ids π).Nodup := List.Pairwise.map _ (by
    intro i j ne e
    exact ne (b.1 i j (Fin.ext e))) (List.nodup_finRange m)
  apply (List.perm_ext_iff_of_nodup d List.nodup_range).mpr
  intro i
  simp [ids]
  constructor
  · rintro ⟨j,rfl⟩
    exact (π j).isLt
  · intro hi
    obtain ⟨j,e⟩ := b.2 ⟨i,hi⟩
    exact ⟨j,by rw [e]⟩

theorem decodeOrder (o : List Nat) (p : o.Perm (List.range m)) :
    ∃ π : Fin m → Fin m, bij π ∧ ids π=o := by
  have len : o.length=m := by simpa using p.length_eq
  have d := p.nodup_iff.mpr List.nodup_range
  let π : Fin m → Fin m := fun i => ⟨o[i.val]'(by omega),
    List.mem_range.mp (p.mem_iff.mp (List.getElem_mem _))⟩
  refine ⟨π,⟨?_,?_⟩,?_⟩
  · intro i j e
    have z := congrArg (fun k => o.idxOf k.val) e
    simp only [π,d.idxOf_getElem] at z
    exact Fin.ext z
  · intro i
    have h := List.idxOf_lt_length_of_mem (p.mem_iff.mpr (List.mem_range.mpr i.isLt))
    exact ⟨⟨o.idxOf i.val,by omega⟩,Fin.ext (List.getElem_idxOf h)⟩
  · unfold ids
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    simp [π]

def rel (rs : List Vertex) (d : Fin m) (t : Fin rs.length) : Bool :=
  decide (d.val ∈ edges (rs.get t))

theorem support (rs : List Vertex)
    (inc : (rs.flatMap edges).Perm (List.range m ++ List.range m))
    (distinct : ∀ r ∈ rs, (edges r).Nodup) (d : Fin m) :
    ((List.finRange rs.length).filter (rel rs d)).length=2 := by
  have count (xs : List Vertex) (ok : ∀ r ∈ xs, (edges r).Nodup) :
      (xs.flatMap edges).count d.val =
      (xs.filter fun r => decide (d.val ∈ edges r)).length := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      rw [List.flatMap_cons,List.count_append,(ok r (by simp)).count,
        ih (by intro s hs; exact ok s (by simp [hs])),List.filter_cons]
      by_cases h : d.val ∈ edges r <;> simp [h,Nat.add_comm]
  have e := List.perm_iff_count.mp inc d.val
  rw [count rs distinct,List.count_append,List.nodup_range.count] at e
  simp [d.isLt] at e
  have q := congrArg (fun xs => (xs.filter fun r => decide (d.val ∈ edges r)).length)
    (readRows rs)
  simp only [List.filter_map,List.length_map] at q
  exact q.trans e
#print axioms support

def hits (π : Fin m → Fin m) (r : Vertex) (j : Fin m) :=
  ((List.finRange m).filter fun i => decide (i.val < j.val ∧ (π i).val ∈ edges r)).length

theorem position (π : Fin m → Fin m) (b : bij π) (i : Fin m) :
    (ids π).idxOf (π i).val=i.val := by
  have d := (encodeOrder π b).nodup_iff.mpr List.nodup_range
  have h := d.idxOf_getElem i.val (by simp [ids])
  simpa [ids] using h

theorem relevant (π : Fin m → Fin m) (b : bij π) (r : Vertex) (i : Fin m) :
    i.val ∈ edges (ranked (ids π) r) ↔ (π i).val ∈ edges r := by
  unfold ranked
  rw [(rearranged (rank (ids π) r)).mem_iff]
  change i.val ∈ (edges r).map (fun e => (ids π).idxOf e) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨e,he,eq⟩
    have len : (ids π).length=m := by simp [ids]
    have q := List.getElem_idxOf (xs:=ids π) (x:=e) (by omega)
    have lookup (k : Nat) (hk : k<(ids π).length) :
        (ids π)[k] = (π ⟨k,by omega⟩).val := by simp [ids]
    rw [lookup] at q
    have same : (⟨(ids π).idxOf e,by omega⟩ : Fin m) = i := Fin.ext eq
    rw [same] at q
    rw [q]
    exact he
  · exact fun h => ⟨_,h,position π b i⟩

theorem earlier (π : Fin m → Fin m) (b : bij π) (r : Vertex) (j : Fin m)
    (sub : ∀ i ∈ edges (ranked (ids π) r), i<m)
    (d : (edges (ranked (ids π) r)).Nodup) :
    hits π r j = prior (ranked (ids π) r) j.val := by
  let xs := edges (ranked (ids π) r)
  let p := fun i : Fin m => decide (i.val<j.val ∧ (π i).val ∈ edges r)
  have nd : ((List.finRange m).filter p |>.map Fin.val).Nodup :=
    List.Pairwise.map _ (fun _ _ ne e => ne (Fin.ext e))
      (List.Pairwise.filter p (List.nodup_finRange m))
  have perm : ((List.finRange m).filter p |>.map Fin.val).Perm
      (xs.filter fun i => i<j.val) := by
    apply (List.perm_ext_iff_of_nodup nd (List.Pairwise.filter _ d)).mpr
    intro i
    simp only [List.mem_map,List.mem_filter, p,decide_eq_true_eq]
    constructor
    · rintro ⟨k,⟨_,lt,h⟩,rfl⟩
      exact ⟨(relevant π b r k).mpr h,lt⟩
    · rintro ⟨h,lt⟩
      let k : Fin m := ⟨i,sub i h⟩
      exact ⟨k,⟨by simp,lt,(relevant π b r k).mp h⟩,rfl⟩
  have e := perm.length_eq
  rw [List.length_map] at e
  exact e

def matrixScore (w : Nat → K) (rs : List Vertex) (π : Fin m → Fin m) :=
  ((List.finRange m).map fun j => w j.val *
    ((List.finRange rs.length).map fun t => if rel rs (π j) t then
      ((1:K)/2)^hits π (rs.get t) j else 0).sum).sum

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [OrderedAdd K] in
theorem sameScore (n : Nat) (w : Nat → K) (rs : List Vertex)
    (len : rs.length=2*n) (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (π : Fin (3*n) → Fin (3*n)) (b : bij π) :
    matrixScore w rs π = dcg n w (rs.map (ranked (ids π))) := by
  have g := allRanks n rs _ _ len List.nodup_range inc distinct (encodeOrder π b)
  unfold matrixScore dcg
  rw [← rangeVal,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  apply congrArg (fun a => w j.val*a)
  apply congrArg List.sum
  rw [List.map_map]
  conv => rhs; arg 2; rw [← readRows rs]
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  let r := rs.get t
  have hr : ranked (ids π) r ∈ rs.map (ranked (ids π)) :=
    List.mem_map.mpr ⟨r,List.get_mem _ _,rfl⟩
  have ord := g.2.1 _ hr
  have h := earlier π b r j (by
    intro i hi
    have := (g.2.2.trans (blocks n)).mem_iff.mp (List.mem_flatMap.mpr ⟨_,hr,hi⟩)
    simpa using this) (by simp [edges]; omega)
  simp only [Function.comp_apply,rel,decide_eq_true_eq,relevant π b,h,r] at *

theorem matrixTest (n : Nat) (hn : 0<n) (L : Nat → K)
    (positive : 0<L 0) (increasing : ∀ i j, i<j → L i<L j)
    (rs : List Vertex) (len : rs.length=2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (π : Fin (3*n) → Fin (3*n)) (b : bij π)
    (opt : ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
      matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) :
    (∀ d : Fin (3*n), ((List.finRange rs.length).filter (rel rs d)).length = 2) ∧
    ((∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) ↔
      ∀ r ∈ rs, ((edges r).map (fun i => paint n ((ids π).idxOf i))).Perm [0,1,2]) := by
  refine ⟨support rs inc distinct,?_⟩
  apply ratioTest n hn L positive increasing rs _ len List.nodup_range inc distinct
    (ids π) (encodeOrder π b)
  intro order perm
  obtain ⟨σ,bs,rfl⟩ := decodeOrder order perm
  rw [← sameScore n _ rs len inc distinct σ bs,← sameScore n _ rs len inc distinct π b]
  exact opt σ bs
end Slots.Graph
#print axioms Slots.Graph.sameScore
#print axioms Slots.Graph.matrixTest

-- Encoding definitions from Boundless.Problems.Reserve.MachineModel and
-- Boundless.Problems.Curated.IdealAlphaDcgRowSupportTwo.
namespace Slots.Graph.Wire
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega
def encodeList : List (List Bool) → List Bool
  | [] => [false]
  | x :: xs => true :: pair x (encodeList xs)
def encodeRanking {m : Nat} (π : Fin m → Fin m) : List Bool :=
  (List.finRange m).flatMap fun j => encodeNat (π j).val

def input (m : Nat) (rs : List Vertex) :=
  pair (pair (encodeNat m) (encodeNat rs.length))
    (encodeList ((List.finRange m).map fun d => (List.finRange rs.length).map (rel rs d)))

def readUnary : List Bool → Nat → List Nat
  | [],_ => []
  | true::xs,k => readUnary xs (k+1)
  | false::xs,k => k::readUnary xs 0

theorem readOne (n k : Nat) (xs : List Bool) :
    readUnary (encodeNat n ++ xs) k = (k+n)::readUnary xs 0 := by
  induction n generalizing k with
  | zero => simp [encodeNat,readUnary]
  | succ n ih =>
    unfold encodeNat at *
    rw [List.replicate_succ,List.cons_append,List.cons_append,readUnary,ih]
    congr 1
    omega

theorem readAll (o : List Nat) :
    readUnary (o.flatMap encodeNat) 0 = o := by
  induction o with
  | nil => rfl
  | cons i o ih => rw [List.flatMap_cons,readOne,ih,Nat.zero_add]

theorem wire {m : Nat} (π : Fin m → Fin m) :
    encodeRanking π = (ids π).flatMap encodeNat := by
  rw [ids,List.flatMap_map]
  rfl

theorem outSize {m : Nat} (π : Fin m → Fin m) (b : bij π) :
    2*(encodeRanking π).length=m*(m+1) := by
  rw [wire,((encodeOrder π b).flatMap_right encodeNat).length_eq]
  clear π b
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append]
    simp [encodeNat] at *
    grind

theorem inSize (m : Nat) (rs : List Vertex) :
    (input m rs).length = 4*m+2*rs.length+10+m*(2*rs.length+2) := by
  have rows (ds : List (Fin m)) :
      (encodeList (ds.map fun d => (List.finRange rs.length).map (rel rs d))).length =
        1+ds.length*(2*rs.length+2) := by
    induction ds with
    | nil => simp [encodeList]
    | cons d ds ih =>
      rw [List.map_cons,encodeList]
      simp only [pair,List.length_cons,List.length_append,List.length_replicate,
        List.length_map,List.length_finRange,ih,List.length_nil]
      grind
  unfold input
  simp only [pair,List.length_append,List.length_replicate,rows,List.length_finRange,
    encodeNat,List.length_cons,List.length_nil]
  omega

theorem prefixCode (a b : Nat) (xs ys : List Bool)
    (e : encodeNat a ++ xs = encodeNat b ++ ys) : a=b ∧ xs=ys := by
  unfold encodeNat at e
  induction a generalizing b with
  | zero => cases b <;> simp [List.replicate_succ] at e ⊢; exact e
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at e
    | succ b =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := ih b e.2
      simp

theorem uniquePair (a b c d : List Bool) (e : pair a b=pair c d) : a=c ∧ b=d := by
  have q := prefixCode a.length c.length (a++b) (c++d) (by
    unfold pair at e
    simpa only [encodeNat,List.append_assoc] using e)
  have z := congrArg (List.take a.length) q.2
  rw [List.take_left,q.1,List.take_left] at z
  subst c
  exact ⟨rfl,List.append_cancel_left q.2⟩

def valBits : List Bool → Nat
  | [] => 0
  | i::is => (if i then 1 else 0)+2*valBits is

theorem readBits (n : Nat) : valBits (binary n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [binary,valBits]
    | succ n =>
      rw [binary,valBits,ih _ (by omega)]
      simp only [beq_iff_eq]
      split <;> omega

def bitLang (f : List Bool → List Bool) (z : List Bool) : Prop :=
  ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

theorem query (f : List Bool → List Bool) (oracle : List Bool → Bool)
    (spec : ∀ z, oracle z=true ↔ bitLang f z) (x : List Bool) (i : Nat) :
    oracle (pair x (binary i)) = (f x).getD i false := by
  apply Bool.eq_iff_iff.mpr
  rw [spec]
  constructor
  · rintro ⟨y,j,e,h⟩
    obtain ⟨rfl,p⟩ := uniquePair _ _ _ _ e
    have eq := congrArg valBits p
    rw [readBits,readBits] at eq
    exact eq.symm ▸ h
  · exact fun h => ⟨x,i,rfl,h⟩

def recover (oracle : List Bool → Bool) (x : List Bool) (m : Nat) :=
  (List.range (m*(m+1)/2)).map fun i => oracle (pair x (binary i))

theorem recoverEq (f : List Bool → List Bool) (oracle : List Bool → Bool)
    (spec : ∀ z, oracle z=true ↔ bitLang f z) (x : List Bool)
    {m : Nat} (π : Fin m → Fin m) (b : bij π) (h : f x=encodeRanking π) :
    recover oracle x m = encodeRanking π := by
  have len := outSize π b
  apply List.ext_getElem (by simp [recover]; omega)
  intro i hi hj
  unfold recover at *
  rw [List.getElem_map,List.getElem_range,query f oracle spec,h]
  simp [List.getD,hj]

def checkOutput (n : Nat) (rs : List Vertex) (bs : List Bool) : Bool :=
  let order := readUnary bs 0
  rs.all fun r => ((edges r).map fun e => paint n (order.idxOf e)).isPerm [0,1,2]

def test (n : Nat) (rs : List Vertex) (oracle : List Bool → Bool) : Bool :=
  checkOutput n rs (recover oracle (input (3*n) rs) (3*n))

theorem binaryBound (i : Nat) : (binary i).length ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simp [binary]
    | succ i =>
      rw [binary,List.length_cons]
      have := ih ((i+1)/2) (by omega)
      omega

theorem queryBounds (n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let m := 3*n
    let x := input m rs
    m*(m+1)/2 ≤ x.length ∧
      ∀ i < m*(m+1)/2, (pair x (binary i)).length ≤ 3*x.length := by
  have h : 3*n*(3*n+1) ≤ 2*(input (3*n) rs).length := by
    rw [inSize,len]
    have : 0 ≤ n*n := Nat.zero_le _
    grind
  dsimp only
  constructor
  · omega
  · intro i hi
    have := binaryBound i
    simp only [pair,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega

theorem oracleTest (n : Nat) (hn : 0<n) (L : Nat → K)
    (positive : 0<L 0) (increasing : ∀ i j, i<j → L i<L j)
    (rs : List Vertex) (len : rs.length=2*n)
    (inc : (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)))
    (distinct : ∀ r ∈ rs, (edges r).Nodup)
    (f : List Bool → List Bool) (oracle : List Bool → Bool)
    (spec : ∀ z, oracle z=true ↔ bitLang f z)
    (sol : ∃ π : Fin (3*n) → Fin (3*n), bij π ∧
      f (input (3*n) rs) = encodeRanking π ∧
      ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
        matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) :
    test n rs oracle = true ↔
      ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2] := by
  obtain ⟨π,b,out,opt⟩ := sol
  rw [test,recoverEq f oracle spec _ π b out,wire,checkOutput]
  simp only [readAll,List.all_eq_true,List.isPerm_iff]
  exact (matrixTest n hn L positive increasing rs len inc distinct π b opt).2.symm
end Slots.Graph.Wire
#print axioms Slots.Graph.Wire.queryBounds
#print axioms Slots.Graph.Wire.oracleTest

namespace Slots.Graph.Wire
-- K4 with pairs of opposite edges (0,1), (2,3), (4,5).
private def tetra : List Vertex := [⟨0,2,4⟩,⟨0,3,5⟩,⟨1,2,5⟩,⟨1,3,4⟩]
example : checkOutput 2 tetra ([0,1,2,3,4,5].flatMap encodeNat) = true := by decide +kernel
example : checkOutput 2 tetra ([0,2,1,3,4,5].flatMap encodeNat) = false := by decide +kernel
example : (input 6 tetra).length = 102 := by decide +kernel
end Slots.Graph.Wire

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel

-- Retain the machine's own fuel on every bit query, including negative answers.
def answer {q : Nat} (t : Table q) (c k : Nat) (z : List Bool) :=
  run t (fun _ => false) (polyBound c k z.length) 0 (initTape z)

theorem encEq (i : Nat) : Wire.binary i = binary i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => rw [Wire.binary,binary]
    | succ n => rw [Wire.binary,binary,ih _ (by omega)]

theorem bits (f : List Bool → List Bool) (h : FP f) :
    ∃ (c k q : Nat) (t : Table q), ∀ z, answer t c k z=true ↔ Wire.bitLang f z := by
  obtain ⟨c,k,q,t,spec⟩ := h.2.2
  refine ⟨c,k,q,t,?_⟩
  intro z
  have e : Wire.bitLang f z ↔ bitLang f z := by
    simp only [Wire.bitLang,bitLang,encEq,Wire.pair,pair]
  rw [e,spec]
  simp [answer]

def queries (x : List Bool) (m : Nat) :=
  (List.range (m*(m+1)/2)).map fun i => pair x (binary i)

theorem prepare (oracle : List Bool → Bool) (x : List Bool) (m : Nat) :
    (queries x m).map oracle = Wire.recover oracle x m := by
  simp only [queries,Wire.recover,Wire.pair,pair,encEq,List.map_map,Function.comp_def]

theorem fuelSum (zs : List (List Bool)) (c k N : Nat)
    (h : ∀ z ∈ zs, z.length ≤ 3*N) :
    (zs.map fun z => polyBound c k z.length).sum ≤ zs.length * polyBound c k (3*N) := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have hz := h z (by simp)
    have hr := ih (fun a ha => h a (by simp [ha]))
    have sub : polyBound c k z.length ≤ polyBound c k (3*N) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def batchFuel (zs : List (List Bool)) (c k : Nat) :=
  (zs.map fun z => polyBound c k z.length).sum

theorem polynomial (n : Nat) (rs : List Vertex) (len : rs.length=2*n) (c k : Nat) :
    let x := Wire.input (3*n) rs
    batchFuel (queries x (3*n)) c k ≤ polyBound (c*3^k) (k+1) x.length := by
  let x := Wire.input (3*n) rs
  let N := x.length
  let zs := queries x (3*n)
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    rw [show zs = queries x (3*n) by rfl,queries,List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  have p : polyBound c k (3*N) ≤ c*(3*(N+1))^k :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  have a := Nat.mul_le_mul (show zs.length≤N+1 by omega) p
  have e : (N+1)*(c*(3*(N+1))^k) = polyBound (c*3^k) (k+1) N := by
    rw [Nat.mul_pow,polyBound,Nat.pow_succ]
    grind
  rw [e] at a
  exact Nat.le_trans (fuelSum zs c k N h) a

def batchTest {q : Nat} (t : Table q) (c k n : Nat) (rs : List Vertex) :=
  Wire.checkOutput n rs ((queries (Wire.input (3*n) rs) (3*n)).map (answer t c k))

theorem fpBatch (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let x := Wire.input (3*n) rs
      batchFuel (queries x (3*n)) c k ≤ polyBound (c*3^k) (k+1) x.length ∧
      (batchTest t c k n rs = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,spec⟩ := bits f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  refine ⟨polynomial n rs len c k,?_⟩
  rw [batchTest,prepare]
  exact Wire.oracleTest n hn L pos incL rs len inc dist f _ spec sol
end Slots.Graph.Machine
#print axioms Slots.Graph.Machine.fpBatch

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def counted (t : Table q) : Nat → Fin (q+1) → Tape → Bool × Nat
  | 0,_,_ => (false,0)
  | fuel+1,s,tape =>
    match t s tape.right.head?.join false with
    | .accept => (true,1)
    | .reject => (false,1)
    | .step next write dir =>
      let a := counted t fuel next (move tape write dir)
      (a.1,a.2+1)

theorem countedSpec (t : Table q) (fuel : Nat) (s : Fin (q+1)) (tape : Tape) :
    (counted t fuel s tape).1 = run t (fun _ => false) fuel s tape ∧
    (counted t fuel s tape).2 ≤ fuel := by
  induction fuel generalizing s tape with
  | zero => simp [counted,run]
  | succ n ih =>
    rw [counted,run]
    cases t s tape.right.head?.join false with
    | accept => simp
    | reject => simp
    | step next write dir =>
      obtain ⟨a,b⟩ := ih next (move tape write dir)
      exact ⟨a,Nat.succ_le_succ b⟩

def execute (t : Table q) (c k : Nat) : List (List Bool) → List Bool × Nat
  | [] => ([],0)
  | z::zs =>
    let a := counted t (polyBound c k z.length) 0 (initTape z)
    let r := execute t c k zs
    (a.1::r.1,a.2+r.2)

theorem execution (t : Table q) (c k : Nat) (zs : List (List Bool)) :
    (execute t c k zs).1 = zs.map (answer t c k) ∧
    (execute t c k zs).2 ≤ batchFuel zs c k := by
  induction zs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons z zs ih =>
    obtain ⟨a,b⟩ := countedSpec t (polyBound c k z.length) 0 (initTape z)
    simp only [execute,List.map_cons,answer,a,ih.1,batchFuel,List.sum_cons]
    exact ⟨True.intro,Nat.add_le_add b ih.2⟩

theorem steps (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let x := Wire.input (3*n) rs
    let result := execute t c k (queries x (3*n))
    Wire.checkOutput n rs result.1 = batchTest t c k n rs ∧
    result.2 ≤ polyBound (c*3^k) (k+1) x.length := by
  have r := execution t c k (queries (Wire.input (3*n) rs) (3*n))
  exact ⟨congrArg (Wire.checkOutput n rs) r.1,Nat.le_trans r.2 (polynomial n rs len c k)⟩
end Slots.Graph.Machine
#print axioms Slots.Graph.Machine.steps

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
variable {q : Nat}

def span (t : Tape) := t.left.length + t.right.length

theorem moveSpan (t : Tape) (w : Cell) (dir : Bool) :
    span (move t w dir) ≤ span t + 2 := by
  cases dir <;> simp [move,span] <;> omega

def finishTape (t : Table q) : Nat → Fin (q+1) → Tape → Tape
  | 0,_,tape => tape
  | fuel+1,s,tape =>
    match t s tape.right.head?.join false with
    | .accept | .reject => tape
    | .step next write dir => finishTape t fuel next (move tape write dir)

theorem finishBound (t : Table q) (fuel : Nat) (s : Fin (q+1)) (tape : Tape) :
    span (finishTape t fuel s tape) ≤ span tape + 2*(counted t fuel s tape).2 := by
  induction fuel generalizing s tape with
  | zero => simp [finishTape,counted]
  | succ n ih =>
    rw [finishTape,counted]
    cases t s tape.right.head?.join false with
    | accept => simp
    | reject => simp
    | step next w dir =>
      have := ih next (move tape w dir)
      have := moveSpan tape w dir
      simp only
      omega

-- Count emitted query bits, tape initialization cells, transition lookups,
-- and a full traversal of both stored halves at the end of each run.
def visits (t : Table q) (c k : Nat) : List (List Bool) → Nat
  | [] => 0
  | z::zs =>
    let fuel := polyBound c k z.length
    2*z.length + (counted t fuel 0 (initTape z)).2 +
      span (finishTape t fuel 0 (initTape z)) + visits t c k zs

theorem visitsBound (t : Table q) (c k N : Nat) (zs : List (List Bool))
    (h : ∀ z ∈ zs, z.length ≤ 3*N) :
    visits t c k zs ≤ 9*N*zs.length + 3*(execute t c k zs).2 := by
  induction zs with
  | nil => simp [visits,execute]
  | cons z zs ih =>
    have a := h z (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    have d := finishBound t (polyBound c k z.length) 0 (initTape z)
    rw [show span (initTape z) = z.length by simp [span,initTape]] at d
    simp only [visits,execute,List.length_cons,Nat.mul_succ]
    omega

-- Seek the first matching unary document ID directly in the bit string.
def seek (e : Nat) : List Bool → Nat → Nat × Nat
  | [],_ => (0,0)
  | true::xs,k =>
    let r := seek e xs (k+1)
    (r.1,r.2+1)
  | false::xs,k =>
    if k=e then (0,1) else
      let r := seek e xs 0
      (r.1+1,r.2+1)

theorem seekSpec (e : Nat) (bs : List Bool) (k : Nat) :
    (seek e bs k).1 = (Wire.readUnary bs k).idxOf e ∧ (seek e bs k).2 ≤ bs.length := by
  induction bs generalizing k with
  | nil => simp [seek,Wire.readUnary]
  | cons a bs ih =>
    cases a with
    | true =>
      obtain ⟨x,y⟩ := ih (k+1)
      exact ⟨x,Nat.succ_le_succ y⟩
    | false =>
      obtain ⟨x,y⟩ := ih 0
      by_cases h : k=e
      · simp [seek,Wire.readUnary,h]
      · simp [seek,Wire.readUnary,h,List.idxOf_cons,x,y]

def scan (n : Nat) (bs : List Bool) : List Vertex → Bool × Nat
  | [] => (true,0)
  | r::rs =>
    let a := seek r.x bs 0
    let b := seek r.y bs 0
    let c := seek r.z bs 0
    let tail := scan n bs rs
    (([paint n a.1,paint n b.1,paint n c.1].isPerm [0,1,2]) && tail.1,
      a.2+b.2+c.2+tail.2)

theorem scanSpec (n : Nat) (bs : List Bool) (rs : List Vertex) :
    (scan n bs rs).1 = Wire.checkOutput n rs bs ∧
    (scan n bs rs).2 ≤ 3*bs.length*rs.length := by
  induction rs with
  | nil => simp [scan,Wire.checkOutput]
  | cons r rs ih =>
    obtain ⟨a,ha⟩ := seekSpec r.x bs 0
    obtain ⟨b,hb⟩ := seekSpec r.y bs 0
    obtain ⟨c,hc⟩ := seekSpec r.z bs 0
    constructor
    · simp only [scan,a,b,c,ih.1,Wire.checkOutput,List.all_cons,edges,List.map_cons,List.map_nil]
    · simp only [scan,List.length_cons,Nat.mul_succ]
      omega

def audited (t : Table q) (c k n : Nat) (rs : List Vertex) : Bool × Nat :=
  let zs := queries (Wire.input (3*n) rs) (3*n)
  let out := scan n (execute t c k zs).1 rs
  (out.1,visits t c k zs + out.2)

theorem auditedBound (t : Table q) (c k n : Nat) (rs : List Vertex) (len : rs.length=2*n) :
    let N := (Wire.input (3*n) rs).length
    (audited t c k n rs).1 = batchTest t c k n rs ∧
    (audited t c k n rs).2 ≤ 12*N*N + 3*polyBound (c*3^k) (k+1) N := by
  let x := Wire.input (3*n) rs
  let N := x.length
  let zs := queries x (3*n)
  let bs := (execute t c k zs).1
  obtain ⟨count,size⟩ := Wire.queryBounds n rs len
  have num : zs.length ≤ N := by
    unfold zs queries
    rw [List.length_map,List.length_range]
    exact count
  have h : ∀ z ∈ zs, z.length ≤ 3*N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have s := size i (List.mem_range.mp hi)
    rw [encEq] at s
    exact s
  have r : rs.length ≤ N := by
    unfold N x
    rw [Wire.inSize]
    omega
  have l : bs.length ≤ N := by
    unfold bs
    rw [(execution t c k zs).1,List.length_map]
    exact num
  have a := scanSpec n bs rs
  have b := steps t c k n rs len
  refine ⟨a.1.trans b.1,?_⟩
  have d := visitsBound t c k N zs h
  have u := Nat.mul_le_mul_left (9*N) num
  have v := Nat.mul_le_mul (Nat.mul_le_mul_left 3 l) r
  have eq : 12*N*N = 9*N*N+3*N*N := by grind
  change visits t c k zs + (scan n bs rs).2 ≤ 12*N*N+3*polyBound (c*3^k) (k+1) N
  have step : (execute t c k zs).2 ≤ polyBound (c*3^k) (k+1) N := b.2
  omega
end Slots.Graph.Machine
#print axioms Slots.Graph.Machine.auditedBound

namespace Slots.Graph.Machine
open Boundless.Problems.Reserve.MachineModel
theorem combine (N c k : Nat) :
    12*N*N+3*polyBound (c*3^k) (k+1) N ≤ polyBound (12+3*(c*3^k)) (k+2) N := by
  have p : 1≤(N+1)^k := Nat.one_le_pow k (N+1) (by omega)
  have a : N*N ≤ (N+1)^(k+2) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_le_mul (by have := Nat.mul_le_mul_right (N+1) p; omega) (by omega)
  have b : (N+1)^(k+1) ≤ (N+1)^(k+2) := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have u := Nat.mul_le_mul_left 12 a
  have v := Nat.mul_le_mul_left (3*(c*3^k)) b
  unfold polyBound
  grind

theorem fpScans (f : List Bool → List Bool) (hf : FP f) :
    ∃ (c k q : Nat) (t : Table q),
    ∀ (n : Nat), 0<n → ∀ (L : Nat → K), 0<L 0 → (∀ i j, i<j → L i<L j) →
    ∀ rs : List Vertex, rs.length=2*n →
      (rs.flatMap edges).Perm (List.range (3*n) ++ List.range (3*n)) →
      (∀ r ∈ rs, (edges r).Nodup) →
      (∃ π : Fin (3*n) → Fin (3*n), bij π ∧
        f (Wire.input (3*n) rs) = Wire.encodeRanking π ∧
        ∀ σ : Fin (3*n) → Fin (3*n), bij σ →
          matrixScore (fun j => L 0/L j) rs σ ≤ matrixScore (fun j => L 0/L j) rs π) →
      let N := (Wire.input (3*n) rs).length
      (audited t c k n rs).2 ≤ polyBound (12+3*(c*3^k)) (k+2) N ∧
      ((audited t c k n rs).1 = true ↔
        ∃ colour : Nat → Nat, ∀ r ∈ rs, ((edges r).map colour).Perm [0,1,2]) := by
  obtain ⟨c,k,q,t,h⟩ := fpBatch (K:=K) f hf
  refine ⟨c,k,q,t,?_⟩
  intro n hn L pos incL rs len inc dist sol
  have a := auditedBound t c k n rs len
  have b := h n hn L pos incL rs len inc dist sol
  refine ⟨Nat.le_trans a.2 (combine _ c k),?_⟩
  rw [a.1]
  exact b.2
end Slots.Graph.Machine
#print axioms Slots.Graph.Machine.fpScans

#print axioms Slots.Graph.nearCeiling
