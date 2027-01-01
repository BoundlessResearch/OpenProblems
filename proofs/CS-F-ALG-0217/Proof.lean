import Boundless.Problems.Curated.ConstantFactorLocalApproximationForBipartite
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

-- === Query.lean ===
namespace DriveCurated.Batch255.TC1277
inductive Q (α : Type) : Type
  | ret (x : α)
  | left (u i : ℕ) (f : Option ℕ → Q α)
  | right (u i : ℕ) (f : Option ℕ → Q α)

def Q.bind {α β} : Q α → (α → Q β) → Q β
  | .ret x, f => f x
  | .left u i g, f => .left u i (fun o => (g o).bind f)
  | .right u i g, f => .right u i (fun o => (g o).bind f)

def Q.run {α} (G : BipGraph) : Q α → α
  | .ret x => x
  | .left u i f => (f (listGet? (G.nbrL u) i)).run G
  | .right u i f => (f (listGet? (G.nbrR u) i)).run G

def Q.depth {α} : Q α → ℕ → Prop
  | .ret _, _ => True
  | .left _ _ f, d => ∃ e, e+1≤d ∧ ∀ o, (f o).depth e
  | .right _ _ f, d => ∃ e, e+1≤d ∧ ∀ o, (f o).depth e

theorem Q.run_bind {α β} (G : BipGraph) (q : Q α) (f : α→Q β) :
    (q.bind f).run G = (f (q.run G)).run G := by
  induction q with
  | ret x => rfl
  | left u i g ih => exact ih _
  | right u i g ih => exact ih _

theorem Q.depth_mono {α} (q : Q α) {d e} (hd : q.depth d) (h : d≤e) : q.depth e := by
  cases q with
  | ret x => trivial
  | left u i f => obtain ⟨n,hn,hf⟩ := hd; exact ⟨n,by omega,hf⟩
  | right u i f => obtain ⟨n,hn,hf⟩ := hd; exact ⟨n,by omega,hf⟩

theorem Q.depth_bind {α β} (q : Q α) (f : α→Q β) {d e : ℕ}
    (hq : q.depth d) (hf : ∀ x, (f x).depth e) : (q.bind f).depth (d+e) := by
  induction q generalizing d with
  | ret x => exact (f x).depth_mono (hf x) (by omega)
  | left u i g ih =>
    obtain ⟨j,hj,hg⟩ := hq
    exact ⟨j+e,by omega,fun o => ih o (hg o)⟩
  | right u i g ih =>
    obtain ⟨j,hj,hg⟩ := hq
    exact ⟨j+e,by omega,fun o => ih o (hg o)⟩

def compile : Q (List ℕ × List ℕ) → LocalBipTree
  | .ret x => .done x.1 x.2
  | .left u i f => .queryLeftNbr u i (fun o => compile (f o))
  | .right u i f => .queryRightNbr u i (fun o => compile (f o))

theorem compile_run (G : BipGraph) (q : Q (List ℕ×List ℕ)) :
    runLocalBipTree G (compile q) = q.run G := by
  induction q with
  | ret x => rfl
  | left u i f ih => exact ih _
  | right u i f ih => exact ih _

theorem depth_mono {t : LocalBipTree} {d e : ℕ} (h : LocalDepthLE d t) (he:d≤e) :
    LocalDepthLE e t := by
  induction h generalizing e with
  | done d X Y => exact .done e X Y
  | qLN d u i f h ih =>
    obtain ⟨e,rfl⟩ : ∃ e',e=e'+1 := ⟨e-1,by omega⟩
    exact .qLN _ _ _ _ (fun o => ih o (by omega))
  | qRN d u i f h ih =>
    obtain ⟨e,rfl⟩ : ∃ e',e=e'+1 := ⟨e-1,by omega⟩
    exact .qRN _ _ _ _ (fun o => ih o (by omega))
  | qLD d u f h ih =>
    obtain ⟨e,rfl⟩ : ∃ e',e=e'+1 := ⟨e-1,by omega⟩
    exact .qLD _ _ _ (fun o => ih o (by omega))
  | qRD d u f h ih =>
    obtain ⟨e,rfl⟩ : ∃ e',e=e'+1 := ⟨e-1,by omega⟩
    exact .qRD _ _ _ (fun o => ih o (by omega))

theorem compile_depth (q : Q (List ℕ×List ℕ)) (d : ℕ) (h:q.depth d) :
    LocalDepthLE d (compile q) := by
  induction q generalizing d with
  | ret x => exact .done d x.1 x.2
  | left u i f ih =>
    obtain ⟨j,hj,hf⟩ := h
    exact depth_mono (.qLN j u i _ (fun o=>ih o j (hf o))) hj
  | right u i f ih =>
    obtain ⟨j,hj,hf⟩ := h
    exact depth_mono (.qRN j u i _ (fun o=>ih o j (hf o))) hj

def qmap {α β} (f : α→Q β) : List α → Q (List β)
  | [] => .ret []
  | x::xs => (f x).bind (fun y => (qmap f xs).bind (fun ys => .ret (y::ys)))

theorem run_qmap {α β} (G : BipGraph) (f : α→Q β) (L : List α) :
    (qmap f L).run G = L.map (fun x=>(f x).run G) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [qmap,Q.run_bind,ih,Q.run]

theorem depth_qmap {α β} (f : α→Q β) (L : List α) (d : ℕ)
    (h : ∀ x ∈ L, (f x).depth d) : (qmap f L).depth (L.length*d) := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy=>h y (by simp [hy]))
    have hh : (qmap f (x::xs)).depth (d+(xs.length*d+0)) :=
      Q.depth_bind _ _ hx (fun _=>Q.depth_bind _ _ hxs (fun _=>trivial))
    simpa [Nat.add_mul, Nat.add_comm] using hh

abbrev V := Bool × ℕ
abbrev Row := V × List ℕ
def nbr (G : BipGraph) (v : V) : List ℕ := if v.1 then G.nbrR v.2 else G.nbrL v.2

def other (v : V) (w : ℕ) : V := (!v.1,w)
def probe (v : V) (i : ℕ) : Q (Option ℕ) :=
  if v.1 then .right v.2 i .ret else .left v.2 i .ret

theorem probe_run (G : BipGraph) (v : V) (i : ℕ) :
    (probe v i).run G = listGet? (nbr G v) i := by
  cases v with | mk s j => cases s <;> rfl

theorem probe_depth (v : V) (i : ℕ) : (probe v i).depth 1 := by
  rcases v with ⟨s,j⟩
  cases s <;> exact ⟨0,by omega,fun _=>trivial⟩

def walk (v : V) : List ℕ → Q (Option V)
  | [] => .ret (some v)
  | i::is => (probe v i).bind (fun o => match o with
      | none => .ret none
      | some w => walk (other v w) is)

def endpoint (G : BipGraph) (v : V) : List ℕ → Option V
  | [] => some v
  | i::is => (listGet? (nbr G v) i).bind (fun w=>endpoint G (other v w) is)

theorem walk_run (G : BipGraph) (v : V) (w : List ℕ) :
    (walk v w).run G = endpoint G v w := by
  induction w generalizing v with
  | nil => rfl
  | cons i is ih =>
    rw [walk,Q.run_bind,probe_run,endpoint]
    cases h : listGet? (nbr G v) i <;> simp [Q.run,ih]

theorem walk_depth (v : V) (w : List ℕ) : (walk v w).depth w.length := by
  induction w generalizing v with
  | nil => trivial
  | cons i is ih =>
    have h : (walk v (i::is)).depth (1+is.length) := Q.depth_bind _ _
      (probe_depth v i) (fun o=>by cases o <;> simp [Q.depth,ih])
    simpa [Nat.add_comm] using h

def words (B : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r+1 => [] :: (List.range B).flatMap (fun i=>(words B r).map (i::·))

theorem words_mem {B r : ℕ} {w : List ℕ} :
    w ∈ words B r ↔ w.length≤r ∧ ∀ i∈w,i<B := by
  induction r generalizing w with
  | zero => cases w <;> simp [words]
  | succ r ih =>
    cases w with
    | nil => simp [words]
    | cons i is =>
      simp [words, List.mem_flatMap,List.mem_map,ih]
      constructor
      · rintro ⟨hi,hl,hrest⟩
        exact ⟨by omega,hi,hrest⟩
      · rintro ⟨hl,hi,hrest⟩
        exact ⟨hi,by omega,hrest⟩

def scan (B : ℕ) (v : V) : Q Row :=
  (qmap (probe v) (List.range B)).bind (fun os=>.ret (v,os.filterMap id))

theorem listGet_eq {α} (l : List α) (i : ℕ) : listGet? l i=l[i]? := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih => cases i <;> simp [listGet?,ih]

theorem scan_range {α : Type} (l : List α) (B : ℕ) :
    ((List.range B).filterMap (fun i=>listGet? l i)) = l.take B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [List.range_succ,List.filterMap_append,ih,List.take_succ]
    simp [listGet_eq]
    cases h : l[B]? <;> simp [h]

theorem scan_run (G : BipGraph) (B : ℕ) (v : V) :
    (scan B v).run G = (v,(nbr G v).take B) := by
  simp only [scan,Q.run_bind,run_qmap,Q.run,probe_run]
  congr 1
  rw [List.filterMap_map]
  exact scan_range _ _

theorem scan_depth (B : ℕ) (v : V) : (scan B v).depth B := by
  have h := depth_qmap (probe v) (List.range B) 1 (fun i _=>probe_depth v i)
  simpa [scan] using (Q.depth_bind _ _ h (fun _=>show (Q.ret _).depth 0 from trivial))

def scanAt (B : ℕ) (v : V) (w : List ℕ) : Q (Option Row) :=
  (walk v w).bind (fun o=>match o with
    | none => .ret none
    | some u => (scan B u).bind (fun row=>.ret (some row)))

theorem scanAt_run (G : BipGraph) (B : ℕ) (v : V) (w : List ℕ) :
    (scanAt B v w).run G = (endpoint G v w).map (fun u=>(u,(nbr G u).take B)) := by
  rw [scanAt,Q.run_bind,walk_run]
  cases endpoint G v w <;> simp [Q.run_bind,scan_run,Q.run]

theorem scanAt_depth (B : ℕ) (v : V) (w : List ℕ) : (scanAt B v w).depth (w.length+B) := by
  refine Q.depth_bind _ _ (walk_depth v w) ?_
  intro o
  cases o with
  | none => trivial
  | some u =>
    have h := Q.depth_bind (scan B u) (fun row=>Q.ret (some row)) (scan_depth B u) (e:=0) (fun _=>trivial)
    simpa using h

def explore (B R : ℕ) (v : V) : Q (List Row) :=
  (qmap (scanAt B v) (words B R)).bind (fun os=>.ret (os.filterMap id))

theorem explore_depth (B R : ℕ) (v : V) :
    (explore B R v).depth ((words B R).length*(R+B)) := by
  have h := depth_qmap (scanAt B v) (words B R) (R+B) (fun w hw=>
    Q.depth_mono _ (scanAt_depth B v w) (by have := (words_mem.mp hw).1; omega))
  simpa [explore] using Q.depth_bind _ _ h (fun _=>show (Q.ret _).depth 0 from trivial)

theorem explore_run (G : BipGraph) (B R : ℕ) (v : V) :
    (explore B R v).run G =
      (words B R).filterMap (fun w=>(endpoint G v w).map (fun u=>(u,(nbr G u).take B))) := by
  simp [explore,Q.run_bind,run_qmap,Q.run,scanAt_run,List.filterMap_map]

theorem row_mem_iff (G : BipGraph) (B R : ℕ) (v : V) (row : Row) :
    row ∈ (explore B R v).run G ↔
      ∃ w∈words B R, endpoint G v w=some row.1 ∧ row.2=(nbr G row.1).take B := by
  rw [explore_run]
  constructor
  · intro h
    obtain ⟨w,hw,hr⟩ := List.mem_filterMap.mp h
    cases he : endpoint G v w with
    | none => simp [he] at hr
    | some u =>
      simp [he] at hr
      subst row
      exact ⟨w,hw,he,rfl⟩
  · rintro ⟨w,hw,he,hr⟩
    apply List.mem_filterMap.mpr
    exact ⟨w,hw,by simp [he,←hr]⟩

theorem endpoint_append (G : BipGraph) (v : V) (w t : List ℕ) :
    endpoint G v (w++t) = (endpoint G v w).bind (fun u=>endpoint G u t) := by
  induction w generalizing v with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append,endpoint]
    cases listGet? (nbr G v) i <;> simp [ih]

end DriveCurated.Batch255.TC1277


-- === Graph.lean ===
open scoped BigOperators
namespace DriveCurated.Batch255.TC1277

theorem memNat_iff (x : ℕ) (S : List ℕ) : memNat x S=true ↔ x∈S := by
  induction S with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp only [memNat,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem noDup_iff (S : List ℕ) : noDupNat S=true ↔ S.Nodup := by
  induction S with
  | nil => simp [noDupNat]
  | cons y ys ih =>
    simp [noDupNat,ih,List.nodup_cons,← memNat_iff]

theorem validSet_iff (n : ℕ) (S : List ℕ) :
    ValidSet n S=true ↔ S.Nodup ∧ ∀ v∈S,v<n := by
  simp [ValidSet,noDup_iff,List.all_eq_true]

def validV (G : BipGraph) (v : V) : Prop := if v.1 then v.2<G.nR else v.2<G.nL

theorem nbr_valid {G : BipGraph} (hG : ValidBipGraph G) {v : V} (hv : validV G v) :
    (nbr G v).Nodup ∧ ∀ w∈nbr G v, validV G (other v w) := by
  rcases v with ⟨s,x⟩
  cases s with
  | false =>
    exact (validSet_iff _ _).mp (hG.1 x hv)
  | true =>
    exact (validSet_iff _ _).mp (hG.2.2.1 x hv)

theorem endpoint_valid {G : BipGraph} (hG : ValidBipGraph G) {v : V} (hv : validV G v)
    (w : List ℕ) {u : V} (he : endpoint G v w=some u) : validV G u := by
  induction w generalizing v u with
  | nil => simp [endpoint] at he; subst u; exact hv
  | cons i is ih =>
    simp only [endpoint,listGet_eq] at he
    cases hh : (nbr G v)[i]? with
    | none => simp [hh] at he
    | some a =>
      have hm : a∈nbr G v := List.mem_of_getElem? hh
      apply ih ((nbr_valid hG hv).2 a hm)
      simpa [hh] using he

theorem count_fold (xs T : List ℕ) (acc : ℕ) :
    xs.foldl (fun acc x=>if memNat x T then acc+1 else acc) acc =
      acc+(xs.filter (fun x=>memNat x T)).length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.filter_cons]
    cases memNat x T <;> simp <;> omega

theorem count_eq_card (xs T : List ℕ) (h : xs.Nodup) :
    countInList xs T = (T.toFinset.filter (fun x=>x∈xs.toFinset)).card := by
  unfold countInList
  rw [count_fold,Nat.zero_add]
  rw [← List.toFinset_card_of_nodup (h.filter _)]
  congr 1
  ext x
  simp [List.mem_filter,memNat_iff,and_comm]

def edgeFin (G : BipGraph) (X Y : Finset ℕ) : ℕ :=
    ∑ u∈X, (Y.filter (fun w=>memNat w (G.nbrL u)=true)).card

def edgeFinR (G : BipGraph) (X Y : Finset ℕ) : ℕ :=
    ∑ w∈Y, (X.filter (fun u=>memNat u (G.nbrR w)=true)).card

theorem edge_fold (G : BipGraph) (X Y : List ℕ) (acc : ℕ) :
    X.foldl (fun a u=>a+degTo G.nbrL u Y) acc =
      acc+(X.map (fun u=>degTo G.nbrL u Y)).sum := by
  induction X generalizing acc with
  | nil => simp
  | cons u X ih => simp [ih,Nat.add_assoc]

theorem list_sum_finset (X : List ℕ) (hX : X.Nodup) (f : ℕ→ℕ) :
    (X.map f).sum = ∑ u∈X.toFinset,f u := by
  induction X with
  | nil => simp
  | cons u X ih =>
    have h := List.nodup_cons.mp hX
    rw [List.map_cons,List.sum_cons,ih h.2,List.toFinset_cons,Finset.sum_insert]
    simpa using h.1

theorem edge_eq (G : BipGraph) (hG : ValidBipGraph G) (X Y : List ℕ)
    (hX : ValidSet G.nL X=true) :
    edgeCount G X Y = edgeFin G X.toFinset Y.toFinset := by
  unfold edgeCount edgeFin
  rw [edge_fold,Nat.zero_add,list_sum_finset X ((validSet_iff _ _).mp hX).1]
  apply Finset.sum_congr rfl
  intro u hu
  have huv := ((validSet_iff _ _).mp hX).2 u (by simpa using hu)
  unfold degTo
  rw [count_eq_card _ _ ((validSet_iff _ _).mp (hG.1 u huv)).1]
  congr 1
  ext w
  simp [memNat_iff]

theorem edge_symm (G : BipGraph) (hG : ValidBipGraph G) (X Y : Finset ℕ)
    (hX : ∀ u∈X,u<G.nL) (hY : ∀ w∈Y,w<G.nR) :
    edgeFin G X Y = edgeFinR G X Y := by
  unfold edgeFin edgeFinR
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro u hu
  have hh := hG.2.2.2.2 u w (hX u hu) (hY w hw)
  by_cases h : memNat w (G.nbrL u)=true
  · simp [h,hh.mp h]
  · simp [h,show ¬ (memNat u (G.nbrR w)=true) from fun x=>h (hh.mpr x)]

theorem edgeFin_le (G : BipGraph) (X Y : Finset ℕ) :
    edgeFin G X Y≤X.card*Y.card := by
  unfold edgeFin
  calc
    _ ≤ ∑ _u∈X,Y.card := Finset.sum_le_sum (fun u _=>Finset.card_filter_le _ _)
    _ = _ := by simp

theorem edge_bound (G : BipGraph) (hG : ValidBipGraph G) (X Y : List ℕ)
    (hX : ValidSet G.nL X=true) (hY : ValidSet G.nR Y=true) :
    edgeCount G X Y ≤ X.length*Y.length := by
  rw [edge_eq G hG X Y hX]
  simpa [List.toFinset_card_of_nodup ((validSet_iff _ _).mp hX).1,
    List.toFinset_card_of_nodup ((validSet_iff _ _).mp hY).1] using edgeFin_le G X.toFinset Y.toFinset

theorem degTo_eq (G : BipGraph) (hG : ValidBipGraph G) (u : ℕ) (hu:u<G.nL) (T : List ℕ) :
    degTo G.nbrL u T=(T.toFinset.filter (fun w=>memNat w (G.nbrL u)=true)).card := by
  unfold degTo
  rw [count_eq_card _ _ ((validSet_iff _ _).mp (hG.1 u hu)).1]
  congr 1
  ext w
  simp [memNat_iff]

theorem degTo_eqR (G : BipGraph) (hG : ValidBipGraph G) (w : ℕ) (hw:w<G.nR) (S : List ℕ) :
    degTo G.nbrR w S=(S.toFinset.filter (fun u=>memNat u (G.nbrR w)=true)).card := by
  unfold degTo
  rw [count_eq_card _ _ ((validSet_iff _ _).mp (hG.2.2.1 w hw)).1]
  congr 1
  ext u
  simp [memNat_iff]

end DriveCurated.Batch255.TC1277


-- === Reach.lean ===
open scoped BigOperators
namespace DriveCurated.Batch255.TC1277
noncomputable section
open Classical

def target (S T : List ℕ) : Finset V :=
  (S.toFinset.image (fun u=>(false,u))) ∪ (T.toFinset.image (fun w=>(true,w)))

theorem mem_targetL {S T : List ℕ} {u : ℕ} : (false,u)∈target S T ↔ u∈S := by
  simp [target]
theorem mem_targetR {S T : List ℕ} {w : ℕ} : (true,w)∈target S T ↔ w∈T := by
  simp [target]

theorem target_card_le (S T : List ℕ) : (target S T).card ≤ S.length+T.length := by
  unfold target
  calc
    _ ≤ (S.toFinset.image (fun u=>(false,u))).card+(T.toFinset.image (fun w=>(true,w))).card :=
      Finset.card_union_le _ _
    _ ≤ S.toFinset.card+T.toFinset.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ _ := Nat.add_le_add (List.toFinset_card_le S) (List.toFinset_card_le T)

def nextReach (G : BipGraph) (A C : Finset V) : Finset V :=
  C ∪ A.filter (fun v=>∃ u∈C, v.1= !u.1 ∧ v.2∈nbr G u)

def reach (G : BipGraph) (A : Finset V) (v : V) : ℕ→Finset V
  | 0 => {v}
  | n+1 => nextReach G A (reach G A v n)

theorem reach_step (G : BipGraph) (A : Finset V) (v : V) (r : ℕ) :
    reach G A v r ⊆ reach G A v (r+1) := Finset.subset_union_left

theorem reach_subset (G : BipGraph) (A : Finset V) (v : V) (hv:v∈A) (r : ℕ) :
    reach G A v r ⊆ A := by
  induction r with
  | zero => simpa [reach] using hv
  | succ r ih =>
    exact Finset.union_subset ih (Finset.filter_subset _ _)

theorem root_mem_reach (G : BipGraph) (A : Finset V) (v : V) (r : ℕ) :
    v∈reach G A v r := by
  induction r with
  | zero => simp [reach]
  | succ r ih => exact reach_step G A v r ih

theorem plateau (G : BipGraph) (A : Finset V) (v : V) (hv : v∈A) (R : ℕ)
    (hR : A.card≤R) : ∃ r<R, reach G A v r=reach G A v (r+1) := by
  by_contra! hf
  have h : ∀ n≤R, n+1≤(reach G A v n).card := by
    intro n hn
    induction n with
    | zero => simp [reach]
    | succ n ih =>
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨reach_step G A v n,hf n (by omega)⟩)
      have hh := ih (by omega)
      omega
  have h1 := h R (by omega)
  have h2 := Finset.card_le_card (reach_subset G A v hv R)
  omega

theorem stable_closed (G : BipGraph) (A C : Finset V) (hC : C=nextReach G A C)
    {u : V} (hu:u∈C) {w : ℕ} (hw:w∈nbr G u) (hA:other u w∈A) : other u w∈C := by
  rw [hC]
  apply Finset.mem_union_right
  exact Finset.mem_filter.mpr ⟨hA,⟨u,hu,rfl,hw⟩⟩

def rowsOf (G : BipGraph) (B R : ℕ) (v : V) : List Row := (explore B R v).run G

theorem row_property {G : BipGraph} {B R : ℕ} {v : V} {row : Row}
    (hr : row∈rowsOf G B R v) :
    row.2=(nbr G row.1).take B := (row_mem_iff .. |>.mp hr).choose_spec.2.2

theorem valid_row {G : BipGraph} (hG : ValidBipGraph G) {B R : ℕ} {v : V}
    (hv:validV G v) {row:Row} (hr:row∈rowsOf G B R v) : validV G row.1 := by
  obtain ⟨w,_,he,_⟩ := (row_mem_iff G B R v row).mp hr
  exact endpoint_valid hG hv w he

theorem unsat_full {G : BipGraph} {B R : ℕ} {v : V}
    (hn : ∀ row∈rowsOf G B R v, row.2.length≠B) {row:Row} (hr:row∈rowsOf G B R v) :
    row.2=nbr G row.1 ∧ (nbr G row.1).length<B := by
  have h := hn row hr
  have hp := row_property hr
  rw [hp,List.length_take] at h
  have hlt : (nbr G row.1).length<B := by omega
  exact ⟨hp.trans (List.take_of_length_le hlt.le),hlt⟩

theorem reach_endpoint {G : BipGraph} {B R : ℕ} {v : V}
    (hn : ∀ row∈rowsOf G B R v, row.2.length≠B) (A : Finset V) (r : ℕ) (hr:r≤R)
    (u : V) (hu:u∈reach G A v r) :
    ∃ word : List ℕ, word.length≤r ∧ (∀ i∈word,i<B) ∧ endpoint G v word=some u := by
  induction r generalizing u with
  | zero =>
    have he : u=v := by simpa [reach] using hu
    subst u
    exact ⟨[],by simp,by simp,rfl⟩
  | succ r ih =>
    change u∈nextReach G A (reach G A v r) at hu
    rw [nextReach,Finset.mem_union,Finset.mem_filter] at hu
    rcases hu with hu | ⟨_,p,hp,hu1,hu2⟩
    · obtain ⟨w,hl,hi,he⟩ := ih (by omega) u hu
      exact ⟨w,by omega,hi,he⟩
    · obtain ⟨w,hl,hi,he⟩ := ih (by omega) p hp
      have wr : w∈words B R := words_mem.mpr ⟨by omega,hi⟩
      have hrow : (p,(nbr G p).take B)∈rowsOf G B R v :=
        (row_mem_iff G B R v _).mpr ⟨w,wr,he,rfl⟩
      have hlen := (unsat_full hn hrow).2
      change (nbr G p).length<B at hlen
      obtain ⟨i,hidx,helem⟩ := List.mem_iff_getElem.mp hu2
      refine ⟨w++[i],by simp; omega,?_,?_⟩
      · intro j hj
        simp at hj
        rcases hj with hj | rfl
        · exact hi j hj
        · omega
      · rw [endpoint_append,he]
        simp [endpoint,listGet_eq,List.getElem?_eq_getElem hidx,helem]
        exact Prod.ext hu1.symm rfl

theorem reach_row {G : BipGraph} {B R : ℕ} {v : V}
    (hn : ∀ row∈rowsOf G B R v, row.2.length≠B)
    (A : Finset V) (r : ℕ) (hr:r≤R) (u : V) (hu:u∈reach G A v r) :
    (u,(nbr G u).take B)∈rowsOf G B R v := by
  obtain ⟨w,hl,hi,he⟩ := reach_endpoint hn A r hr u hu
  exact (row_mem_iff G B R v _).mpr ⟨w,words_mem.mpr ⟨by omega,hi⟩,he,rfl⟩

def leftPart (S : List ℕ) (C : Finset V) : Finset ℕ :=
  S.toFinset.filter (fun u=>(false,u)∈C)
def rightPart (T : List ℕ) (C : Finset V) : Finset ℕ :=
  T.toFinset.filter (fun w=>(true,w)∈C)

theorem leftPart_mem {S : List ℕ} {C : Finset V} {u : ℕ} :
    u∈leftPart S C ↔ u∈S ∧ (false,u)∈C := by simp [leftPart]
theorem rightPart_mem {T : List ℕ} {C : Finset V} {w : ℕ} :
    w∈rightPart T C ↔ w∈T ∧ (true,w)∈C := by simp [rightPart]

theorem degree_preservedL {G : BipGraph} {S T : List ℕ} {C : Finset V}
    (hC : C=nextReach G (target S T) C) {u : ℕ} (hu:u∈leftPart S C) :
    ((rightPart T C).filter (fun w=>memNat w (G.nbrL u)=true)) =
      T.toFinset.filter (fun w=>memNat w (G.nbrL u)=true) := by
  ext w
  simp only [Finset.mem_filter,rightPart_mem,List.mem_toFinset]
  constructor
  · rintro ⟨⟨hw,_⟩,ha⟩; exact ⟨hw,ha⟩
  · rintro ⟨hw,ha⟩
    have h1 := (leftPart_mem.mp hu).2
    have h2 := (memNat_iff _ _).mp ha
    have h3 : (true,w)∈target S T := mem_targetR.mpr hw
    have hh := stable_closed G (target S T) C hC h1 h2 h3
    exact ⟨⟨hw,hh⟩,ha⟩

theorem degree_preservedR {G : BipGraph} {S T : List ℕ} {C : Finset V}
    (hC : C=nextReach G (target S T) C) {w : ℕ} (hw:w∈rightPart T C) :
    ((leftPart S C).filter (fun u=>memNat u (G.nbrR w)=true)) =
      S.toFinset.filter (fun u=>memNat u (G.nbrR w)=true) := by
  ext u
  simp only [Finset.mem_filter,leftPart_mem,List.mem_toFinset]
  constructor
  · rintro ⟨⟨hu,_⟩,ha⟩; exact ⟨hu,ha⟩
  · rintro ⟨hu,ha⟩
    have h1 := (rightPart_mem.mp hw).2
    have h2 := (memNat_iff _ _).mp ha
    have h3 : (false,u)∈target S T := mem_targetL.mpr hu
    have hh := stable_closed G (target S T) C hC h1 h2 h3
    exact ⟨⟨hu,hh⟩,ha⟩

theorem component_density {G : BipGraph} (hG : ValidBipGraph G) {S T : List ℕ}
    (hST : Cohesive G S T) {C : Finset V}
    (hC : C=nextReach G (target S T) C) :
    let X:=leftPart S C
    let Y:=rightPart T C
    4*(edgeFin G X Y)^2*S.length*T.length ≥ (edgeCount G S T)^2*X.card*Y.card := by
  dsimp only
  let X := leftPart S C
  let Y := rightPart T C
  let E := edgeFin G X Y
  let E0 := edgeCount G S T
  have hX : ∀ u∈X,u<G.nL := fun u hu=>((validSet_iff _ _).mp hST.1).2 u (leftPart_mem.mp hu).1
  have hY : ∀ w∈Y,w<G.nR := fun w hw=>((validSet_iff _ _).mp hST.2.1).2 w (rightPart_mem.mp hw).1
  have ha : X.card*E0 ≤ 2*S.length*E := by
    unfold E edgeFin
    rw [Finset.mul_sum]
    calc
      X.card*E0 = ∑ _u∈X,E0 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro u hu
        rw [degree_preservedL hC hu,← degTo_eq G hG u (hX u hu) T]
        exact hST.2.2.2.2.1 u ((memNat_iff _ _).mpr (leftPart_mem.mp hu).1)
  have hb : Y.card*E0 ≤ 2*T.length*E := by
    unfold E
    rw [edge_symm G hG X Y hX hY,edgeFinR,Finset.mul_sum]
    calc
      Y.card*E0 = ∑ _w∈Y,E0 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w hw
        rw [degree_preservedR hC hw,← degTo_eqR G hG w (hY w hw) S]
        exact hST.2.2.2.2.2 w ((memNat_iff _ _).mpr (rightPart_mem.mp hw).1)
  calc
    E0^2*X.card*Y.card = (X.card*E0)*(Y.card*E0) := by ring
    _ ≤ (2*S.length*E)*(2*T.length*E) := Nat.mul_le_mul ha hb
    _ = 4*E^2*S.length*T.length := by ring

theorem component_nonemptyR {G : BipGraph} (hG:ValidBipGraph G) {S T:List ℕ}
    (hST:Cohesive G S T) {C:Finset V} (hC:C=nextReach G (target S T) C)
    (hE:0<edgeCount G S T) {seed:ℕ} (hs:seed∈leftPart S C) :
    (rightPart T C).Nonempty := by
  have h1 := hST.2.2.2.2.1 seed ((memNat_iff _ _).mpr (leftPart_mem.mp hs).1)
  have hpos:0<degTo G.nbrL seed T := by
    by_contra! hh
    have hh' : degTo G.nbrL seed T=0 := by omega
    rw [hh',Nat.mul_zero] at h1
    omega
  have hv := ((validSet_iff _ _).mp hST.1).2 seed (leftPart_mem.mp hs).1
  rw [degTo_eq G hG seed hv T,← degree_preservedL hC hs,Finset.card_pos] at hpos
  obtain ⟨w,hw⟩ := hpos
  exact ⟨w,(Finset.mem_filter.mp hw).1⟩

end
end DriveCurated.Batch255.TC1277


-- === Select.lean ===
open scoped BigOperators
namespace DriveCurated.Batch255.TC1277
noncomputable section
open Classical

def knownL (rows : List Row) : Finset ℕ :=
  (rows.toFinset.filter (fun r=>r.1.1=false)).image (fun r=>r.1.2)

def knownR (rows : List Row) : Finset ℕ :=
  insert 0 ((rows.toFinset.filter (fun r=>r.1.1=true)).image (fun r=>r.1.2))

theorem knownL_iff {rows:List Row} {u:ℕ} : u∈knownL rows ↔ ∃ L, ((false,u),L)∈rows := by
  simp only [knownL,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨⟨⟨s,x⟩,L⟩,⟨hm,hs⟩,hx⟩
    cases hs
    change x=u at hx; subst x
    exact ⟨L,hm⟩
  · rintro ⟨L,hL⟩
    exact ⟨((false,u),L),⟨hL,rfl⟩,rfl⟩

theorem knownR_iff {rows:List Row} {w:ℕ} : w∈knownR rows ↔ w=0 ∨ ∃ L, ((true,w),L)∈rows := by
  simp only [knownR,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro (rfl|⟨⟨⟨s,x⟩,L⟩,⟨hm,hs⟩,hx⟩)
    · exact Or.inl rfl
    · cases hs
      change x=w at hx; subst x
      exact Or.inr ⟨L,hm⟩
  · rintro (rfl|⟨L,hL⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨((true,w),L),⟨hL,rfl⟩,rfl⟩

def proxyNbr (rows:List Row) (u:ℕ) : List ℕ :=
  if h:∃ L, ((false,u),L)∈rows then h.choose else []

def proxy (rows:List Row) : BipGraph :=
  ⟨0,0,proxyNbr rows,fun _=>[]⟩

theorem proxy_exact {G : BipGraph} {B R : ℕ} {v : V}
    (hn : ∀ row∈rowsOf G B R v, row.2.length≠B) {u : ℕ}
    (hu:u∈knownL (rowsOf G B R v)) :
    (proxy (rowsOf G B R v)).nbrL u=G.nbrL u := by
  have h := knownL_iff.mp hu
  change proxyNbr (rowsOf G B R v) u=G.nbrL u
  unfold proxyNbr
  rw [dif_pos h]
  exact (unsat_full hn h.choose_spec).1

theorem proxy_edge_exact {G : BipGraph} {B R : ℕ} {v : V}
    (hn : ∀ row∈rowsOf G B R v, row.2.length≠B) {X Y:Finset ℕ}
    (hX:X⊆knownL (rowsOf G B R v)) :
    edgeFin (proxy (rowsOf G B R v)) X Y = edgeFin G X Y := by
  unfold edgeFin
  apply Finset.sum_congr rfl
  intro u hu
  rw [proxy_exact hn (hX hu)]

abbrev Pair := Finset ℕ × Finset ℕ

def candidates (B : ℕ) (rows : List Row) : Finset Pair :=
  ((knownL rows).powerset.product (knownR rows).powerset).filter
    (fun P=>P.1.Nonempty ∧ P.2.Nonempty ∧ P.1.card+P.2.card≤2*(B+1))

theorem candidate_iff {B:ℕ} {rows:List Row} {P:Pair} :
    P∈candidates B rows ↔
      P.1⊆knownL rows ∧ P.2⊆knownR rows ∧
      P.1.Nonempty ∧ P.2.Nonempty ∧ P.1.card+P.2.card≤2*(B+1) := by
  simp [candidates,and_assoc]

def score (G : BipGraph) (P : Pair) : ℚ :=
  (edgeFin G P.1 P.2 : ℚ)^2 / ((P.1.card:ℚ)*P.2.card)

def best (B:ℕ) (rows:List Row) (h:(candidates B rows).Nonempty) : Pair :=
  (Finset.exists_max_image (candidates B rows) (score (proxy rows)) h).choose

theorem best_mem (B:ℕ) (rows:List Row) (h:(candidates B rows).Nonempty) :
    best B rows h∈candidates B rows :=
  (Finset.exists_max_image (candidates B rows) (score (proxy rows)) h).choose_spec.1

theorem best_max (B:ℕ) (rows:List Row) (h:(candidates B rows).Nonempty)
    (P:Pair) (hP:P∈candidates B rows) :
    score (proxy rows) P ≤ score (proxy rows) (best B rows h) :=
  (Finset.exists_max_image (candidates B rows) (score (proxy rows)) h).choose_spec.2 P hP

theorem best_actual_max {G : BipGraph} {B R : ℕ} {v:V}
    (hn : ∀ row∈rowsOf G B R v, row.2.length≠B)
    (h:(candidates B (rowsOf G B R v)).Nonempty)
    (P:Pair) (hP:P∈candidates B (rowsOf G B R v)) :
    score G P ≤ score G (best B (rowsOf G B R v) h) := by
  have H := best_max B (rowsOf G B R v) h P hP
  unfold score at *
  rw [proxy_edge_exact hn (candidate_iff.mp hP).1,
    proxy_edge_exact hn (candidate_iff.mp (best_mem B _ h)).1] at H
  exact H

theorem candidates_nonempty (G : BipGraph) (B R seed:ℕ) :
    (candidates B (rowsOf G B R (false,seed))).Nonempty := by
  refine ⟨({seed},{0}),candidate_iff.mpr ⟨?_,?_,by simp,by simp,by simp⟩⟩
  · apply Finset.singleton_subset_iff.mpr
    apply knownL_iff.mpr
    refine ⟨(G.nbrL seed).take B,?_⟩
    exact (row_mem_iff G B R (false,seed) _).mpr ⟨[],words_mem.mpr (by simp),rfl,rfl⟩
  · exact Finset.singleton_subset_iff.mpr (knownR_iff.mpr (Or.inl rfl))

theorem candidate_valid {G:BipGraph} (hG:ValidBipGraph G) {B R seed:ℕ}
    (hs:seed<G.nL) (hR:0<G.nR)
    {P:Pair} (hP:P∈candidates B (rowsOf G B R (false,seed))) :
    ValidSet G.nL P.1.toList=true ∧ ValidSet G.nR P.2.toList=true := by
  have h := candidate_iff.mp hP
  constructor
  · apply (validSet_iff _ _).mpr
    refine ⟨Finset.nodup_toList _,?_⟩
    intro u hu
    obtain ⟨L,hL⟩ := knownL_iff.mp (h.1 (by simpa using hu))
    exact valid_row hG (v:=(false,seed)) hs hL
  · apply (validSet_iff _ _).mpr
    refine ⟨Finset.nodup_toList _,?_⟩
    intro w hw
    rcases knownR_iff.mp (h.2.1 (by simpa using hw)) with rfl | ⟨L,hL⟩
    · exact hR
    · exact valid_row hG (v:=(false,seed)) hs hL

theorem selection_density {G:BipGraph} {S T:List ℕ} {P Z:Pair}
    (hp:P.1.Nonempty) (hq:P.2.Nonempty) (hz:Z.1.Nonempty) (hw:Z.2.Nonempty)
    (hscore:score G P≤score G Z)
    (hdens: (edgeCount G S T)^2 * P.1.card * P.2.card ≤
      4*(edgeFin G P.1 P.2)^2 * S.length*T.length) :
    (edgeCount G S T)^2 * Z.1.card * Z.2.card ≤
      4*(edgeFin G Z.1 Z.2)^2 * S.length*T.length := by
  have hp0:0<P.1.card := Finset.card_pos.mpr hp
  have hq0:0<P.2.card := Finset.card_pos.mpr hq
  have hz0:0<Z.1.card := Finset.card_pos.mpr hz
  have hw0:0<Z.2.card := Finset.card_pos.mpr hw
  unfold score at hscore
  have hs := (div_le_div_iff₀ (show 0<(P.1.card:ℚ)*P.2.card by positivity)
    (show 0<(Z.1.card:ℚ)*Z.2.card by positivity)).mp hscore
  have hsN : (edgeFin G P.1 P.2)^2*(Z.1.card*Z.2.card) ≤
      (edgeFin G Z.1 Z.2)^2*(P.1.card*P.2.card) := by exact_mod_cast hs
  have hh := Nat.mul_le_mul_right (Z.1.card*Z.2.card) hdens
  have hh' := Nat.mul_le_mul_left (4*S.length*T.length) hsN
  have step :
    ((edgeCount G S T)^2*Z.1.card*Z.2.card)*(P.1.card*P.2.card) ≤
    (4*(edgeFin G Z.1 Z.2)^2*S.length*T.length)*(P.1.card*P.2.card) := by
    calc
      _ = ((edgeCount G S T)^2*P.1.card*P.2.card)*(Z.1.card*Z.2.card) := by ring
      _ ≤ _ := hh
      _ = (4*S.length*T.length)*((edgeFin G P.1 P.2)^2*(Z.1.card*Z.2.card)) := by ring
      _ ≤ _ := hh'
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right step (Nat.mul_pos hp0 hq0)

theorem component_candidate {G : BipGraph} (hG:ValidBipGraph G) {S T:List ℕ}
    (hST:Cohesive G S T) {k seed:ℕ}
    (hk:1≤k) (hS:S.length≤k) (hT:T.length≤k) (hseed:seed∈S)
    (hn:∀ row∈rowsOf G (k*k) (2*k) (false,seed),row.2.length≠k*k)
    (hE:0<edgeCount G S T) :
    ∃ P∈candidates (k*k) (rowsOf G (k*k) (2*k) (false,seed)),
      (edgeCount G S T)^2*P.1.card*P.2.card ≤
        4*(edgeFin G P.1 P.2)^2*S.length*T.length := by
  let A := target S T
  have hs : (false,seed)∈A := mem_targetL.mpr hseed
  have hcard : A.card≤2*k := by
    have := target_card_le S T; dsimp [A]; omega
  obtain ⟨r,hr,heq⟩ := plateau G A (false,seed) hs (2*k) hcard
  let C := reach G A (false,seed) r
  have hC : C=nextReach G (target S T) C := heq
  let X := leftPart S C
  let Y := rightPart T C
  have hseedX : seed∈X := leftPart_mem.mpr ⟨hseed,root_mem_reach G A (false,seed) r⟩
  have hneY := component_nonemptyR hG hST hC hE hseedX
  refine ⟨(X,Y), candidate_iff.mpr ⟨?_,?_,⟨seed,hseedX⟩,hneY,?_⟩,?_⟩
  · intro u hu
    apply knownL_iff.mpr
    exact ⟨(G.nbrL u).take (k*k),reach_row hn A r hr.le (false,u) (leftPart_mem.mp hu).2⟩
  · intro w hw
    apply knownR_iff.mpr
    exact Or.inr ⟨(G.nbrR w).take (k*k),reach_row hn A r hr.le (true,w) (rightPart_mem.mp hw).2⟩
  · have h1 : X.card≤S.length :=
      le_trans (Finset.card_filter_le _ _) (List.toFinset_card_le _)
    have h2 : Y.card≤T.length :=
      le_trans (Finset.card_filter_le _ _) (List.toFinset_card_le _)
    have h3 : k≤k*k := by nlinarith
    change X.card+Y.card≤2*(k*k+1)
    omega
  · exact component_density hG hST hC

end
end DriveCurated.Batch255.TC1277


-- === Star.lean ===
open scoped BigOperators
namespace DriveCurated.Batch255.TC1277
noncomputable section
open Classical

def star (row:Row) : List ℕ×List ℕ :=
  if row.1.1 then (row.2,[row.1.2]) else ([row.1.2],row.2)

theorem star_len (row:Row) : (star row).1.length+(star row).2.length=row.2.length+1 := by
  unfold star
  split <;> simp [Nat.add_comm]

theorem star_valid {G:BipGraph} (hG:ValidBipGraph G) {row:Row} (hv:validV G row.1)
    (hsub:row.2.Sublist (nbr G row.1)) :
    ValidSet G.nL (star row).1 = true ∧ ValidSet G.nR (star row).2 = true := by
  have h := nbr_valid hG hv
  have hnd := h.1.sublist hsub
  have hval : ∀ w∈row.2,validV G (other row.1 w) := fun w hw=>h.2 w (hsub.subset hw)
  rcases row with ⟨⟨s,u⟩,L⟩
  cases s <;> simp only [star,Bool.false_eq_true,↓reduceIte,validV,other,validSet_iff] at *
  · exact ⟨⟨by simp,by simpa using hv⟩,hnd,hval⟩
  · exact ⟨⟨hnd,hval⟩,by simp [hv]⟩

theorem star_edges {G:BipGraph} (hG:ValidBipGraph G) {row:Row} (hv:validV G row.1)
    (hsub:row.2.Sublist (nbr G row.1)) :
    edgeCount G (star row).1 (star row).2 = row.2.length := by
  have hV := star_valid hG hv hsub
  rw [edge_eq G hG _ _ hV.1]
  have h := nbr_valid hG hv
  have hn := h.1.sublist hsub
  rcases row with ⟨⟨s,u⟩,L⟩
  cases s with
  | false =>
    change edgeFin G [u].toFinset L.toFinset=L.length
    rw [edgeFin]
    rw [show ([u]:List ℕ).toFinset=({u}:Finset ℕ) by simp,Finset.sum_singleton]
    have heq : L.toFinset.filter (fun w=>memNat w (G.nbrL u)=true)=L.toFinset := by
      apply Finset.filter_true_of_mem
      intro w hw
      exact (memNat_iff _ _).mpr (hsub.subset (by simpa using hw))
    rw [heq,List.toFinset_card_of_nodup hn]
  | true =>
    change edgeFin G L.toFinset [u].toFinset=L.length
    have hx : ∀ w∈L.toFinset,w<G.nL := fun w hw=>h.2 w (hsub.subset (by simpa using hw))
    have hy : ∀ w∈[u].toFinset,w<G.nR := by
      intro w hw
      have he : w=u := by simpa using hw
      subst w
      exact hv
    rw [edge_symm G hG _ _ hx hy,edgeFinR]
    rw [show ([u]:List ℕ).toFinset=({u}:Finset ℕ) by simp,Finset.sum_singleton]
    have heq : L.toFinset.filter (fun w=>memNat w (G.nbrR u)=true)=L.toFinset := by
      apply Finset.filter_true_of_mem
      intro w hw
      exact (memNat_iff _ _).mpr (hsub.subset (by simpa using hw))
    rw [heq,List.toFinset_card_of_nodup hn]

theorem star_sufficient {G:BipGraph} (hG:ValidBipGraph G) {S T:List ℕ}
    (hST:Cohesive G S T) {k:ℕ} (hk:1≤k) (hS:S.length≤k) (hT:T.length≤k)
    {row:Row} (hv:validV G row.1) (hsub:row.2.Sublist (nbr G row.1))
    (hB:row.2.length=k*k) :
    (star row).1.length+(star row).2.length≤2*(k*k+1) ∧
      BipDensityApprox 2 G S T (star row).1 (star row).2 := by
  have hlen := star_len row
  have hV := star_valid hG hv hsub
  have hE := star_edges hG hv hsub
  have hP : (star row).1.length*(star row).2.length=k*k := by
    cases hs:row.1.1 <;> simp [star,hs,hB]
  have he0 := edge_bound G hG S T hST.1 hST.2.1
  have he1 : S.length*T.length≤k*k := Nat.mul_le_mul hS hT
  have he2 : edgeCount G S T * edgeCount G S T ≤ k*k*(S.length*T.length) :=
    Nat.mul_le_mul (le_trans he0 he1) he0
  have hkB : 0<k*k := by positivity
  have hp : (star row).1≠[] := by intro h; rw [h,List.length_nil,Nat.zero_mul] at hP; omega
  have hq : (star row).2≠[] := by intro h; rw [h,List.length_nil,Nat.mul_zero] at hP; omega
  refine ⟨by omega,hV.1,hV.2,hp,hq,?_⟩
  rw [hE,hB]
  calc
    edgeCount G S T * edgeCount G S T * (star row).1.length * (star row).2.length =
        (edgeCount G S T * edgeCount G S T) * (k*k) := by
          rw [Nat.mul_assoc, hP]
    _ ≤ (k*k*(S.length*T.length))*(k*k) := Nat.mul_le_mul_right _ he2
    _ = (k*k)*(k*k)*S.length*T.length := by ring
    _ ≤ 2*2*(k*k)*(k*k)*S.length*T.length := by
      nlinarith

end
end DriveCurated.Batch255.TC1277


-- === Solution.lean ===
namespace DriveCurated.Batch255.TC1277
noncomputable section
open Classical

def output (B:ℕ) (rows:List Row) : List ℕ×List ℕ :=
  if h:∃ row∈rows,row.2.length=B then star h.choose
  else if h':(candidates B rows).Nonempty then
    let P := best B rows h'
    (P.1.toList,P.2.toList)
  else ([],[])

def algQ (k seed:ℕ) : Q (List ℕ×List ℕ) :=
  (explore (k*k) (2*k) (false,seed)).bind (fun rows=>.ret (output (k*k) rows))

def qBound (k:ℕ) : ℕ := (words (k*k) (2*k)).length*(2*k+k*k)

theorem algQ_depth (k seed:ℕ) : (algQ k seed).depth (qBound k) := by
  unfold algQ qBound
  simpa using Q.depth_bind (explore (k*k) (2*k) (false,seed))
    (fun rows=>Q.ret (output (k*k) rows)) (explore_depth _ _ _) (e:=0) (fun _=>trivial)

theorem output_correct (G:BipGraph) (hG:ValidBipGraph G) (S T:List ℕ)
    (hST:Cohesive G S T) (k seed:ℕ) (hk:1≤k) (hS:S.length≤k) (hT:T.length≤k)
    (hseed:seed∈S) :
    let res:=output (k*k) (rowsOf G (k*k) (2*k) (false,seed))
    res.1.length+res.2.length≤2*(k*k+1) ∧ BipDensityApprox 2 G S T res.1 res.2 := by
  dsimp only
  let rows := rowsOf G (k*k) (2*k) (false,seed)
  have hs : seed<G.nL := ((validSet_iff _ _).mp hST.1).2 seed hseed
  have ht : 0<G.nR := by
    cases T with
    | nil => exact False.elim (hST.2.2.2.1 rfl)
    | cons w T => exact Nat.zero_lt_of_lt (((validSet_iff _ _).mp hST.2.1).2 w (by simp))
  change (output (k*k) rows).1.length+(output (k*k) rows).2.length≤2*(k*k+1) ∧
    BipDensityApprox 2 G S T (output (k*k) rows).1 (output (k*k) rows).2
  unfold output
  split
  · rename_i h
    obtain ⟨hrow,hlen⟩ := h.choose_spec
    have hv := valid_row hG (v:=(false,seed)) hs hrow
    have hh := row_property hrow
    have hsub : h.choose.2.Sublist (nbr G h.choose.1) := hh ▸ List.take_sublist _ _
    exact star_sufficient hG hST hk hS hT hv hsub hlen
  · rename_i hn
    have hn' : ∀ row∈rows, row.2.length≠k*k := fun row hr he=>hn ⟨row,hr,he⟩
    have h := candidates_nonempty G (k*k) (2*k) seed
    change (candidates (k*k) rows).Nonempty at h
    rw [dif_pos h]
    let Z := best (k*k) rows h
    have hmZ := best_mem (k*k) rows h
    have hm := candidate_iff.mp hmZ
    have hv := candidate_valid hG hs ht hmZ
    have hlenZ : Z.1.toList.length+Z.2.toList.length≤2*(k*k+1) := by
      simpa [Finset.length_toList] using hm.2.2.2.2
    have hp : Z.1.toList≠[] := by
      intro he
      have hl := Finset.length_toList Z.1
      rw [he,List.length_nil] at hl
      have hpos : 0<Z.1.card := Finset.card_pos.mpr hm.2.2.1
      omega
    have hq : Z.2.toList≠[] := by
      intro he
      have hl := Finset.length_toList Z.2
      rw [he,List.length_nil] at hl
      have hpos : 0<Z.2.card := Finset.card_pos.mpr hm.2.2.2.1
      omega
    change Z.1.toList.length+Z.2.toList.length≤2*(k*k+1) ∧
      BipDensityApprox 2 G S T Z.1.toList Z.2.toList
    refine ⟨hlenZ,hv.1,hv.2,hp,hq,?_⟩
    rw [edge_eq G hG _ _ hv.1,Finset.toList_toFinset,Finset.toList_toFinset,
      Finset.length_toList,Finset.length_toList]
    by_cases he : edgeCount G S T=0
    · simp [he]
    · obtain ⟨P,hP,hPD⟩ := component_candidate hG hST hk hS hT hseed hn' (by omega)
      have hpC := candidate_iff.mp hP
      have hmax := best_actual_max (G:=G) (B:=k*k) (R:=2*k) (v:=(false,seed)) hn' h P hP
      have hZ := selection_density hpC.2.2.1 hpC.2.2.2.1 hm.2.2.1 hm.2.2.2.1 hmax hPD
      change (edgeCount G S T)^2*Z.1.card*Z.2.card≤4*(edgeFin G Z.1 Z.2)^2*S.length*T.length at hZ
      simpa [pow_two,Nat.mul_assoc] using hZ

theorem solution : TC1277_ConstantFactorQuadraticLocalBipDensest := by
  refine ⟨fun k seed=>compile (algQ k seed),qBound,2,2,by omega,by omega,?_⟩
  intro k G S T seed hk hG hST hS hT hseed
  refine ⟨compile_depth _ _ (algQ_depth k seed),?_⟩
  rw [compile_run]
  change let res := (algQ k seed).run G
         res.1.length+res.2.length≤2*(k*k+1) ∧ BipDensityApprox 2 G S T res.1 res.2
  unfold algQ
  rw [Q.run_bind]
  exact output_correct G hG S T hST k seed hk hS hT ((memNat_iff _ _).mp hseed)

end
end DriveCurated.Batch255.TC1277


-- === Final.lean ===
namespace DriveCurated.Batch255.TC1277

theorem words_length (B R:ℕ) : (words B R).length≤(B+1)^R := by
  induction R with
  | zero => simp [words]
  | succ r ih =>
    have he : (words B (r+1)).length=1+B*(words B r).length := by
      simp [words,List.length_flatMap,Nat.add_comm]
    rw [he,pow_succ]
    have hp : 1≤(B+1)^r := Nat.one_le_pow _ _ (by omega)
    have hh := Nat.mul_le_mul_left B ih
    calc
      1+B*(words B r).length ≤ (B+1)^r+B*(B+1)^r := Nat.add_le_add hp hh
      _ = (B+1)^r*(B+1) := by ring

theorem query_bound_explicit (k:ℕ) : qBound k≤(k*k+1)^(2*k)*(2*k+k*k) := by
  unfold qBound
  exact Nat.mul_le_mul_right _ (words_length _ _)
end DriveCurated.Batch255.TC1277

theorem BR.solution : DriveCurated.Batch255.TC1277.TC1277_ConstantFactorQuadraticLocalBipDensest :=
  DriveCurated.Batch255.TC1277.solution
