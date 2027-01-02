import Boundless.Problems.CR40.LearningExtensions
import Std
import Mathlib.Tactic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

-- === OriginalOracle.lean ===
/-
Statement file from the CertifiedRobustness40 problem collection (LearningExtensions.lean; Lean 4.34.1 /
Mathlib d13f23b7 upstream), unmodified below this comment except that `attribute [local instance] Classical.propDecidable` became
the equivalent `open scoped Classical` (this project's statement rules forbid `attribute`); imports point here.
The problems citing it are problems/CS-H-CR-*/ with this module in formal.module; the research
notes are in the collection's LearningExtensions.md. Each named Prop is an open question: prove or refute it.
-/

/-!
L6--L10: additional finite forms of open robust-learning questions.
Only Std is imported. The five final declarations are closed propositions.
Oracle access, probability and feedback restrictions are defined explicitly.
-/
namespace CertifiedRobustness.LearningExtensions

noncomputable section
open scoped Classical

abbrev Point (n : Nat) := Fin n
abbrev Predictor (n : Nat) := Point n → Bool
abbrev Class (n : Nat) := Predictor n → Prop
abbrev Example (n : Nat) := Point n × Bool
abbrev Perturbation (n : Nat) := Point n → Point n → Prop

def nsum {α : Type} (s : List α) (f : α → Nat) : Nat :=
  s.foldl (fun a x => a + f x) 0

def words {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => (words alphabet m).flatMap
      (fun s => alphabet.map (fun x => x :: s))

def wordWeight {α : Type} (p : α → Nat) (s : List α) : Nat :=
  s.foldl (fun a x => a * p x) 1

def examples (n : Nat) : List (Example n) :=
  (List.finRange n).flatMap (fun x => [(x, false), (x, true)])

def mass {n : Nat} (p : Example n → Nat) : Nat :=
  nsum (examples n) p

def Reflexive {n : Nat} (U : Perturbation n) : Prop :=
  ∀ x, U x x

/-- A sound local certificate: every admissible perturbation has label y. -/
def Certified {n : Nat} (U : Perturbation n) (h : Predictor n)
    (x : Point n) (y : Bool) : Prop :=
  ∀ z, U x z → h z = y

def errorMass {n : Nat} (U : Perturbation n) (p : Example n → Nat)
    (h : Predictor n) : Nat :=
  nsum (examples n) (fun e => if Certified U h e.1 e.2 then 0 else p e)

def RealizableLaw {n : Nat} (H : Class n) (U : Perturbation n)
    (p : Example n → Nat) : Prop :=
  ∃ h, H h ∧ errorMass U p h = 0

def VCAtMost {n : Nat} (H : Class n) (d : Nat) : Prop :=
  ∀ xs : List (Point n), xs.Nodup →
    (∀ y : Predictor n, ∃ h, H h ∧ ∀ x ∈ xs, h x = y x) →
    xs.length ≤ d

/-- Complete binary trees, with the class restricted along each edge. -/
def treeShatters {α : Type} : Nat → ((α → Bool) → Prop) → Prop
  | 0, H => ∃ h, H h
  | k + 1, H => ∃ x : α,
      treeShatters k (fun h => H h ∧ h x = false) ∧
      treeShatters k (fun h => H h ∧ h x = true)

def LitAtMost {α : Type} (H : (α → Bool) → Prop) (d : Nat) : Prop :=
  ¬ treeShatters (d + 1) H

def LitExact {α : Type} (H : (α → Bool) → Prop) (d : Nat) : Prop :=
  treeShatters d H ∧ LitAtMost H d

/- Perfect certificate-or-witness access, with an actual query budget. -/

structure Query (n : Nat) where
  predictor : Predictor n
  labeled : Example n

abbrev Oracle (n : Nat) := Query n → Option (Point n)

/-- none is a correct certificate; some z is a genuine counterexample.
    This oracle is deterministic and stationary, as in MHS 2021. -/
def Perfect {n : Nat} (U : Perturbation n) (O : Oracle n) : Prop :=
  ∀ q, match O q with
    | none => Certified U q.predictor q.labeled.1 q.labeled.2
    | some z => U q.labeled.1 z ∧ q.predictor z ≠ q.labeled.2

inductive Decision (n : Nat) where
  | output (h : Predictor n)
  | query (q : Query n)

abbrev Transcript (n : Nat) := List (Query n × Option (Point n))
abbrev Plan (n : Nat) := Transcript n → Decision n

/-- q units of fuel permit at most q oracle calls, followed by an output.
    Failure to output within the budget is represented by none. -/
def execute {n : Nat} (A : Plan n) (O : Oracle n) :
    Nat → Transcript n → Option (Predictor n)
  | 0, history => match A history with
      | .output h => some h
      | .query _ => none
  | fuel + 1, history => match A history with
      | .output h => some h
      | .query q => execute A O fuel (history ++ [(q, O q)])

def Failed {n : Nat} (U : Perturbation n) (p : Example n → Nat)
    (E : Nat) (out : Option (Predictor n)) : Prop :=
  match out with
  | none => True
  | some h => mass p < E * errorMass U p h

def seedFailures {n : Nat} (U : Perturbation n) (p : Example n → Nat)
    (E q r : Nat) (A : Nat → Plan n) (O : Oracle n) : Nat :=
  nsum (List.range r) (fun seed =>
    if Failed U p E (execute (A seed) O q []) then 1 else 0)

def sampleFailureMass {n : Nat} (U : Perturbation n)
    (p : Example n → Nat) (E m q r : Nat)
    (A : List (Example n) → Nat → Plan n) (O : Oracle n) : Nat :=
  nsum (words (examples n) m) (fun S =>
    wordWeight p S * seedFailures U p E q r (A S) O)

/-- L6. Remove the dual VC dimension from the perfect-oracle upper bound.
    Both sample and query exponents are universal; sample size is independent
    of Littlestone dimension, while the query budget is linear in it. -/
def PrimalOnlyPerfectOracleLearning : Prop :=
  ∃ C k : Nat, 0 < C ∧
    ∀ (n d l E : Nat) (H : Class n),
      VCAtMost H d → LitAtMost H l → 2 ≤ E →
      ∃ (m q r : Nat) (A : List (Example n) → Nat → Plan n),
        0 < r ∧
        m ≤ C * (d + 1) ^ k * E ^ k ∧
        q ≤ C * (d + 1) ^ k * (l + 1) * E ^ k ∧
        ∀ (U : Perturbation n) (O : Oracle n) (p : Example n → Nat),
          Reflexive U → Perfect U O → 0 < mass p → RealizableLaw H U p →
          4 * sampleFailureMass U p E m q r A O ≤ mass p ^ m * r

/-- L7. A known source law does not eliminate a linear Littlestone query cost.
    The distribution is fixed before the learner; its plan can therefore use
    exact knowledge of that law. Accuracy is 1/8 and failure probability 1/4. -/
def UniversalLinearPerfectOracleLowerBound : Prop :=
  ∃ c : Nat, 0 < c ∧
    ∀ (n l : Nat) (H : Class n), 0 < l → LitExact H l →
      ∃ p : Example n → Nat, 0 < mass p ∧
        ∀ (q r : Nat) (A : Nat → Plan n),
          0 < r → c * (q + 1) ≤ l →
          ∃ (U : Perturbation n) (O : Oracle n),
            Reflexive U ∧ Perfect U O ∧ RealizableLaw H U p ∧
            r ≤ 4 * seedFailures U p 8 q r A O

/- Iid clean inputs, with the learner seeing only perturbed inputs and labels. -/

abbrev HiddenLearner (n : Nat) := List (Example n) → Predictor n
/-- A stationary strategy sees the current predictor and the fresh clean
    example, rather than the entire interaction history. -/
abbrev Perturber (n : Nat) := Predictor n → Example n → Point n

def LegalPerturber {n : Nat} (U : Perturbation n) (p : Example n → Nat)
    (B : Perturber n) : Prop :=
  ∀ h e, 0 < p e → U e.1 (B h e)

def hiddenMistakes {n : Nat} (A : HiddenLearner n) (B : Perturber n) :
    List (Example n) → List (Example n) → Nat
  | _, [] => 0
  | history, e :: S =>
      let z := B (A history) e
      (if A history z = e.2 then 0 else 1) +
        hiddenMistakes A B (history ++ [(z, e.2)]) S

def iidMistakeMass {n : Nat} (p : Example n → Nat) (T : Nat)
    (A : HiddenLearner n) (B : Perturber n) : Nat :=
  nsum (words (examples n) T) (fun S =>
    wordWeight p S * hiddenMistakes A B [] S)

/-- L8. Deterministic, finite-horizon specialization of the open universal
    successful-perturbation lower bound, above a universal lower cutoff.
    The learner may know the source law; the perturber is stationary. -/
def UniversalLinearIidMistakeLowerBound : Prop :=
  ∃ c l₀ : Nat, 0 < c ∧ 0 < l₀ ∧
    ∀ (n l : Nat) (H : Class n), l₀ ≤ l → LitExact H l →
      ∃ p : Example n → Nat, 0 < mass p ∧
        ∀ A : HiddenLearner n,
          ∃ (U : Perturbation n) (B : Perturber n) (T : Nat),
            Reflexive U ∧ RealizableLaw H U p ∧ LegalPerturber U p B ∧
            l * mass p ^ T ≤ c * iidMistakeMass p T A B

/- Robust online learning with full feedback after each prediction. -/

structure Observation (n : Nat) where
  perturbed : Point n
  clean : Point n
  label : Bool

abbrev OnlineLearner (n : Nat) := List (Observation n) → Predictor n

def LegalSequence {n : Nat} (U : Perturbation n)
    (S : List (Observation n)) : Prop :=
  ∀ o ∈ S, U o.clean o.perturbed

def SequenceRealizable {n : Nat} (H : Class n) (U : Perturbation n)
    (S : List (Observation n)) : Prop :=
  ∃ h, H h ∧ ∀ o ∈ S, Certified U h o.clean o.label

def onlineMistakes {n : Nat} (A : OnlineLearner n) :
    List (Observation n) → List (Observation n) → Nat
  | _, [] => 0
  | history, o :: S =>
      (if A history o.perturbed = o.label then 0 else 1) +
        onlineMistakes A (history ++ [o]) S

def robustCost {n : Nat} (U : Perturbation n) (h : Predictor n)
    (S : List (Observation n)) : Nat :=
  nsum S (fun o => if Certified U h o.clean o.label then 0 else 1)

/-- Ashkezari's adversarial Littlestone tree: the two clean centers at a
    node share a possible perturbed observation, but have opposite labels. -/
def robustTreeShatters {n : Nat} (U : Perturbation n) :
    Nat → Class n → Prop
  | 0, H => ∃ h, H h
  | k + 1, H => ∃ x0 x1 z,
      U x0 z ∧ U x1 z ∧
      robustTreeShatters U k (fun h => H h ∧ Certified U h x0 false) ∧
      robustTreeShatters U k (fun h => H h ∧ Certified U h x1 true)

def RobustLitAtMost {n : Nat} (H : Class n) (U : Perturbation n)
    (d : Nat) : Prop :=
  ¬ robustTreeShatters U (d + 1) H

def randomMistakes {n : Nat} (r : Nat) (A : Nat → OnlineLearner n)
    (S : List (Observation n)) : Nat :=
  nsum (List.range r) (fun seed => onlineMistakes (A seed) [] S)

/-- L9. Eliminate sqrt(log T) from the agnostic robust-online regret bound.
    Squaring the nonnegative excess avoids real numbers and square roots.
    The finite rational randomization is chosen before the legal sequence. -/
def OptimalRobustOnlineRegret : Prop :=
  ∃ C : Nat, 0 < C ∧
    ∀ (n d T : Nat) (H : Class n) (U : Perturbation n),
      Reflexive U → RobustLitAtMost H U d →
      ∃ (r : Nat) (A : Nat → OnlineLearner n), 0 < r ∧
        ∀ S : List (Observation n), S.length = T → LegalSequence U S →
          ∀ h, H h →
            (randomMistakes r A S - r * robustCost U h S) ^ 2 ≤
              C * r ^ 2 * (d + 1) * T

/- Structured uncertainty about the perturbation relation. -/

abbrev GraphClass (n : Nat) := ((Point n × Point n) → Bool) → Prop

def relationOf {n : Nat} (g : (Point n × Point n) → Bool) :
    Perturbation n := fun x z => g (x, z) = true

/-- L10. Proposed finite form of the structured infinite-family question.
    The learner knows G but not its true member. The graph Littlestone
    dimension of G replaces log |G|; every candidate has robust dimension d. -/
def StructuredPerturbationOnlineBound : Prop :=
  ∃ C k : Nat, 0 < C ∧
    ∀ (n d l : Nat) (H : Class n) (G : GraphClass n),
      LitAtMost G l →
      (∀ g, G g → Reflexive (relationOf g) ∧
        RobustLitAtMost H (relationOf g) d) →
      ∃ A : OnlineLearner n,
        ∀ g, G g →
          ∀ S : List (Observation n), LegalSequence (relationOf g) S →
            SequenceRealizable H (relationOf g) S →
            onlineMistakes A [] S ≤ C * (d + l + 1) ^ k

end
end CertifiedRobustness.LearningExtensions


-- === OraclePaths.lean ===
open scoped Classical BigOperators
open Finset
namespace CertifiedRobustness.LearningExtensions
noncomputable section
set_option maxHeartbeats 1500000

abbrev Bits (l:ℕ):=Fin l→Bool
abbrev Node (l:ℕ):=Bits l × Fin (l+1)
def nodes (l:ℕ):ℕ:=Fintype.card (Node l)
def decodeNode (l:ℕ):Fin (nodes l) ≃ Node l := (Fintype.equivFin (Node l)).symm
def depth {l:ℕ} (x:Point (nodes l)):ℕ := ((decodeNode l x).2:ℕ)
def bits {l:ℕ} (x:Point (nodes l)):Bits l := (decodeNode l x).1
def point (l:ℕ) (b:Bits l) (k:Fin (l+1)):Point (nodes l):=(decodeNode l).symm (b,k)
theorem depth_point {l:ℕ} (b:Bits l) (k:Fin (l+1)):depth (point l b k)=k.val:=by simp [depth,point]
theorem bits_point {l:ℕ} (b:Bits l) (k:Fin (l+1)):bits (point l b k)=b:=by simp [bits,point]
theorem depth_le {l:ℕ} (x:Point (nodes l)):depth x≤l := Nat.le_of_lt_succ (decodeNode l x).2.isLt

def agrees {l:ℕ} (k:ℕ) (b c:Bits l):Prop:=∀ j:Fin l,j.val<k→b j=c j
def path {l:ℕ} (b:Bits l):Predictor (nodes l):=fun x=>decide (agrees (depth x) b (bits x))
def PathClass (l:ℕ):Class (nodes l):=fun h=>∃ b:Bits l,h=path b
def FixedClass (l k:ℕ) (b:Bits l):Class (nodes l):=fun h=>∃ c:Bits l,agrees k c b∧h=path c

theorem path_true {l:ℕ} (b:Bits l) (x:Point (nodes l)):path b x=true↔agrees (depth x) b (bits x):=by simp [path]
theorem path_false {l:ℕ} (b:Bits l) (x:Point (nodes l)):path b x=false↔¬agrees (depth x) b (bits x):=decide_eq_false_iff_not
theorem path_root {l:ℕ} (b:Bits l) (x:Point (nodes l)) (hx:depth x=0):path b x=true:=by
  apply (path_true b x).mpr
  intro j hj; omega

theorem tree_mono {α:Type} {H G:(α→Bool)→Prop} (m:ℕ)
    (h:∀ f,H f→G f) : treeShatters m H→treeShatters m G := by
  induction m generalizing H G with
  | zero => rintro ⟨f,hf⟩; exact ⟨f,h f hf⟩
  | succ m ih =>
    rintro ⟨x,h0,h1⟩
    exact ⟨x,ih (fun f hf=>⟨h f hf.1,hf.2⟩) h0,ih (fun f hf=>⟨h f hf.1,hf.2⟩) h1⟩

theorem fixed_shatters (l m:ℕ) : ∀ (k:ℕ) (b:Bits l), k+m≤l→
    treeShatters m (FixedClass l k b) := by
  induction m with
  | zero => intro k b hk; exact ⟨path b,b,fun _ _=>rfl,rfl⟩
  | succ m ih =>
    intro k b hk
    have hk':k<l:=by omega
    let i:Fin l:=⟨k,hk'⟩
    let b0:=Function.update b i false
    let b1:=Function.update b i true
    let x:=point l b1 ⟨k+1,by omega⟩
    have hx:depth x=k+1:=depth_point _ _
    have hxb:bits x=b1:=bits_point _ _
    have hb (v:Bool) (c:Bits l) (hc:agrees (k+1) c (Function.update b i v)):
        agrees k c b := by
      intro j hj
      have hj':j≠i:=by intro e; subst j; exact Nat.lt_irrefl _ hj
      simpa [Function.update_of_ne hj'] using hc j (by omega)
    refine ⟨x,tree_mono m ?_ (ih (k+1) b0 (by omega)),tree_mono m ?_ (ih (k+1) b1 (by omega))⟩
    · intro f hf
      obtain ⟨c,hc,rfl⟩:=hf
      refine ⟨⟨c,hb false c hc,rfl⟩,(path_false c x).mpr ?_⟩
      rw [hx,hxb]
      intro H
      have h0:=hc i (by change k<k+1; omega)
      have h1:=H i (by change k<k+1; omega)
      simp [b0,b1] at h0 h1
      simp_all
    · intro f hf
      obtain ⟨c,hc,rfl⟩:=hf
      refine ⟨⟨c,hb true c hc,rfl⟩,(path_true c x).mpr ?_⟩
      rwa [hx,hxb]

def classFin {n:ℕ} (H:Class n):Finset (Predictor n):=Finset.univ.filter H
theorem tree_card {n:ℕ} (m:ℕ) (H:Class n) (h:treeShatters m H):2^m≤(classFin H).card:=by
  induction m generalizing H with
  | zero =>
    obtain ⟨f,hf⟩:=h
    simp only [pow_zero]
    exact card_pos.mpr ⟨f,by simp [classFin,hf]⟩
  | succ m ih =>
    obtain ⟨x,h0,h1⟩:=h
    let H0:Class n:=fun f=>H f∧f x=false
    let H1:Class n:=fun f=>H f∧f x=true
    have hd:Disjoint (classFin H0) (classFin H1):=by
      rw [Finset.disjoint_left]
      intro f h0 h1
      simp [classFin,H0,H1] at h0 h1
      simp_all
    have he:classFin H0∪classFin H1=classFin H:=by
      ext f
      simp [classFin,H0,H1]
      cases hf:f x <;> simp [hf]
    have h0':=ih H0 h0
    have h1':=ih H1 h1
    rw [←he,Finset.card_union_of_disjoint hd,pow_succ]
    omega

theorem pathClass_card_le (l:ℕ):(classFin (PathClass l)).card≤2^l := by
  have he:classFin (PathClass l)=(Finset.univ:Finset (Bits l)).image path := by
    ext f
    simp [classFin,PathClass,eq_comm]
  rw [he]
  exact (Finset.card_image_le).trans (by simp)

theorem pathClass_lit (l:ℕ):LitExact (PathClass l) l:=by
  constructor
  · exact tree_mono l (fun f hf=>by obtain ⟨b,_,hb⟩:=hf; exact ⟨b,hb⟩)
      (fixed_shatters l l 0 (fun _=>false) (by omega))
  · intro h
    have H:2^(l+1)≤2^l:=(tree_card _ _ h).trans (pathClass_card_le l)
    rw [pow_succ] at H
    have hp:0<2^l:=by positivity
    omega

def root (l:ℕ):Point (nodes l):=point l (fun _=>false) ⟨0,by omega⟩
theorem root_depth (l:ℕ):depth (root l)=0:=depth_point _ _
/-- Predict precisely the prefix leading to a given node, including all its ancestors. -/
def prefixPredictor {l:ℕ} (v:Point (nodes l)):Predictor (nodes l):=
  fun z=>decide (depth z≤depth v ∧ agrees (depth z) (bits v) (bits z))

theorem prefix_eq {l:ℕ} {b:Bits l} {v z:Point (nodes l)} (hv:path b v=true) :
    prefixPredictor v z=true↔depth z≤depth v∧path b z=true := by
  rw [prefixPredictor,decide_eq_true_eq,path_true]
  have H:agrees (depth v) b (bits v):=(path_true b v).mp hv
  constructor
  · rintro ⟨hd,h⟩; refine ⟨hd,?_⟩
    intro j hj; rw [H j (hj.trans_le hd),h j hj]
  · rintro ⟨hd,h⟩; refine ⟨hd,?_⟩
    intro j hj; rw [←H j (hj.trans_le hd),h j hj]

end
end CertifiedRobustness.LearningExtensions


-- === OracleScript.lean ===
open scoped Classical BigOperators
open Finset
namespace CertifiedRobustness.LearningExtensions
noncomputable section
set_option maxHeartbeats 1500000

def trace {n:ℕ} (O:Oracle n) (Q:List (Query n)):Transcript n:=Q.map (fun q=>(q,O q))
@[simp] theorem trace_len {n:ℕ}(O:Oracle n)(Q:List (Query n)):(trace O Q).length=Q.length:=by simp [trace]
@[simp] theorem trace_append {n:ℕ}(O:Oracle n)(P Q:List (Query n)):trace O (P++Q)=trace O P++trace O Q:=by simp [trace]

theorem execute_list {n:ℕ} (A:Plan n) (O:Oracle n) (Q:List (Query n)) (history:Transcript n) (fuel:ℕ)
    (h:∀ pre q post,Q=pre++q::post→A (history++trace O pre)=.query q):
    execute A O (Q.length+fuel) history=execute A O fuel (history++trace O Q) := by
  induction Q generalizing history with
  | nil => simp [trace]
  | cons q Q ih =>
    have hq:A history=.query q:=by simpa [trace] using h [] q Q rfl
    have hnext:∀ pre q' post,Q=pre++q'::post→
        A ((history++[(q,O q)])++trace O pre)=.query q' := by
      intro pre q' post he
      have H:=h (q::pre) q' post (by simp [he])
      simpa [trace,List.append_assoc] using H
    rw [show (q::Q).length+fuel=(Q.length+fuel)+1 by simp; omega,execute,hq]
    change execute A O (Q.length+fuel) (history++[(q,O q)]) = _
    rw [ih _ hnext]
    simp [trace,List.append_assoc]

def scriptedPlan {n:ℕ} (Q:List (Query n)) (F:Transcript n→List (Query n))
    (out:Transcript n→Predictor n):Plan n:=fun h=>
  if hq:h.length<Q.length then .query Q[h.length]
  else let R:=F (h.take Q.length)
       let k:=h.length-Q.length
       if hk:k<R.length then .query R[k] else .output (out h)

theorem scripted_execute {n:ℕ} (Q:List (Query n)) (F:Transcript n→List (Query n))
    (out:Transcript n→Predictor n) (O:Oracle n) (budget:ℕ)
    (hb:Q.length+(F (trace O Q)).length≤budget):
    execute (scriptedPlan Q F out) O budget []=some (out (trace O Q++trace O (F (trace O Q)))) := by
  let A:=scriptedPlan Q F out
  let R:=F (trace O Q)
  let extra:=budget-(Q.length+R.length)
  have h1:∀ pre q post,Q=pre++q::post→A ([]++trace O pre)=.query q := by
    intro pre q post he
    have hh:pre.length<Q.length:=by rw [he]; simp
    simp only [A,scriptedPlan,List.nil_append,trace_len,dif_pos hh]
    congr 1
    subst Q
    simp
  have h2:∀ pre q post,R=pre++q::post→A (trace O Q++trace O pre)=.query q := by
    intro pre q post he
    have hh:¬(trace O Q++trace O pre).length<Q.length:=by simp
    have ht:(trace O Q++trace O pre).take Q.length=trace O Q:=by
      rw [←trace_len O Q,List.take_left]
    have hk:(trace O Q++trace O pre).length-Q.length=pre.length:=by simp
    have hlt:pre.length<R.length:=by rw [he]; simp
    simp only [A,scriptedPlan,dif_neg hh,ht,hk]
    change (if h:pre.length<R.length then Decision.query R[pre.length] else Decision.output (out (trace O Q++trace O pre))) = Decision.query q
    rw [dif_pos hlt]
    congr 1
    simp [he]
  have h3:A (trace O Q++trace O R)=.output (out (trace O Q++trace O R)) := by
    have hh:¬(trace O Q++trace O R).length<Q.length:=by simp
    have ht:(trace O Q++trace O R).take Q.length=trace O Q:=by
      rw [←trace_len O Q,List.take_left]
    have hk:(trace O Q++trace O R).length-Q.length=R.length:=by simp
    simp only [A,scriptedPlan,dif_neg hh,ht,hk]
    exact dif_neg (Nat.lt_irrefl _)
  have he:budget=Q.length+(R.length+extra):=by dsimp [extra,R]; omega
  change execute A O budget []=some (out (trace O Q++trace O R))
  rw [he,execute_list _ _ Q [] (R.length+extra) h1]
  simp only [List.nil_append]
  rw [execute_list _ _ R (trace O Q) extra h2]
  cases extra <;> simp [execute,h3]

def thresholdQuery {l:ℕ} (x:Point (nodes l)) (k:ℕ):Query (nodes l):=
  ⟨fun z=>decide (depth z≤k),(x,true)⟩

def positives {n:ℕ}(S:List (Example n)):List (Example n):=S.filter (fun e=>e.2)
def coarseQueries {l:ℕ}(B:ℕ)(S:List (Example (nodes l))):List (Query (nodes l)):=
  (positives S).flatMap (fun e=>(List.range (B+1)).map (fun j=>thresholdQuery e.1 (j*B)))

def witnesses {n:ℕ}(T:Transcript n):List (Point n):=T.filterMap Prod.snd

def deeper {l:ℕ}(v z:Point (nodes l)):Point (nodes l):=if depth v≤depth z then z else v
def deepFrom {l:ℕ}(v:Point (nodes l))(L:List (Point (nodes l))):Point (nodes l):=L.foldl deeper v
def best {l:ℕ}(T:Transcript (nodes l)):Point (nodes l):=deepFrom (root l) (witnesses T)

theorem deeper_depth {l:ℕ}(v z:Point (nodes l)):depth (deeper v z)=max (depth v) (depth z) := by
  unfold deeper; split <;> simp_all [max_eq_right,max_eq_left,le_of_not_ge]
theorem deeper_mem {l:ℕ}(v z:Point (nodes l)):deeper v z=v∨deeper v z=z:=by unfold deeper; split <;> simp
theorem deepFrom_spec {l:ℕ}(v:Point (nodes l))(L:List (Point (nodes l))):
    (deepFrom v L=v∨deepFrom v L∈L) ∧ depth v≤depth (deepFrom v L) ∧
      (∀ z∈L,depth z≤depth (deepFrom v L)) := by
  induction L generalizing v with
  | nil => simp [deepFrom]
  | cons z L ih =>
    have H:=ih (deeper v z)
    change (deepFrom (deeper v z) L=v∨deepFrom (deeper v z) L∈z::L)∧
      depth v≤depth (deepFrom (deeper v z) L)∧
      ∀ w∈z::L, depth w≤depth (deepFrom (deeper v z) L)
    refine ⟨?_,?_,?_⟩
    · rcases H.1 with h|h
      · rcases deeper_mem v z with h'|h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans h')))
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · exact (by rw [deeper_depth]; exact le_max_left _ _ : depth v≤depth (deeper v z)).trans H.2.1
    · intro w hw
      rcases List.mem_cons.mp hw with he|hw
      · rw [he]
        exact (by rw [deeper_depth]; exact le_max_right _ _ : depth z≤depth (deeper v z)).trans H.2.1
      · exact H.2.2 _ hw

theorem best_mem {l:ℕ}(T:Transcript (nodes l)):best T=root l∨best T∈witnesses T:=(deepFrom_spec _ _).1
theorem best_ge {l:ℕ}(T:Transcript (nodes l))(z:Point (nodes l))(hz:z∈witnesses T):
    depth z≤depth (best T):=(deepFrom_spec _ _).2.2 z hz

def fineQueries {l:ℕ}(B:ℕ)(S:List (Example (nodes l)))(T:Transcript (nodes l)):List (Query (nodes l)):=
  (positives S).flatMap (fun e=>(List.range (B+1)).map (fun j=>thresholdQuery e.1 (depth (best T)+j)))
def pathPlan {l:ℕ}(B:ℕ)(S:List (Example (nodes l))):Plan (nodes l):=
  scriptedPlan (coarseQueries B S) (fineQueries B S) (fun T=>prefixPredictor (best T))

theorem query_lengths {l:ℕ}(B:ℕ)(S:List (Example (nodes l)))(T:Transcript (nodes l)):
    (coarseQueries B S).length+(fineQueries B S T).length≤2*S.length*(B+1):=by
  have hp:(positives S).length≤S.length:=List.length_filter_le _ _
  have c:(coarseQueries B S).length=(positives S).length*(B+1):=by
    unfold coarseQueries
    induction positives S with
    | nil => simp
    | cons e L ih => simp [ih,Nat.succ_mul]; omega
  have f:(fineQueries B S T).length=(positives S).length*(B+1):=by
    unfold fineQueries
    induction positives S with
    | nil => simp
    | cons e L ih => simp [ih,Nat.succ_mul]; omega
  rw [c,f,←two_mul,mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hp)

theorem witness_trace_iff {n:ℕ}(O:Oracle n)(Q:List (Query n))(z:Point n):
    z∈witnesses (trace O Q)↔∃ q∈Q,O q=some z:=by
  simp [witnesses,trace,List.mem_filterMap]

theorem coarse_mem {l:ℕ}(B:ℕ)(S:List (Example (nodes l)))(q:Query (nodes l)):
    q∈coarseQueries B S↔∃ e∈S,e.2=true∧∃ j≤B,q=thresholdQuery e.1 (j*B):=by
  simp only [coarseQueries,positives,List.mem_flatMap,List.mem_filter,List.mem_map,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨e,⟨he,hy⟩,j,hj,hq⟩
    exact ⟨e,he,hy,j,hj,hq.symm⟩
  · rintro ⟨e,he,hy,j,hj,hq⟩
    exact ⟨e,⟨he,hy⟩,j,hj,hq.symm⟩
theorem fine_mem {l:ℕ}(B:ℕ)(S:List (Example (nodes l)))(T:Transcript (nodes l))(q:Query (nodes l)):
    q∈fineQueries B S T↔∃ e∈S,e.2=true∧∃ j≤B,q=thresholdQuery e.1 (depth (best T)+j):=by
  simp only [fineQueries,positives,List.mem_flatMap,List.mem_filter,List.mem_map,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨e,⟨he,hy⟩,j,hj,hq⟩
    exact ⟨e,he,hy,j,hj,hq.symm⟩
  · rintro ⟨e,he,hy,j,hj,hq⟩
    exact ⟨e,⟨he,hy⟩,j,hj,hq.symm⟩

theorem oracle_witness {l:ℕ} {U:Perturbation (nodes l)} {O:Oracle (nodes l)}(hO:Perfect U O)
    (x:Point (nodes l))(k:ℕ)(z:Point (nodes l))(h:O (thresholdQuery x k)=some z):
    U x z∧k<depth z:=by
  have H:=hO (thresholdQuery x k)
  rw [h] at H
  simpa [thresholdQuery,not_le] using H

theorem must_witness {l:ℕ} {U:Perturbation (nodes l)} {O:Oracle (nodes l)}(hO:Perfect U O)
    (x z:Point (nodes l))(k:ℕ)(hz:U x z)(hdepth:k<depth z):
    ∃ v,O (thresholdQuery x k)=some v ∧ U x v ∧ k<depth v:=by
  cases h:O (thresholdQuery x k) with
  | none =>
    have H:=hO (thresholdQuery x k)
    rw [h] at H
    have F:=H z hz
    simp [thresholdQuery,not_le_of_gt hdepth] at F
  | some v => exact ⟨v,rfl,oracle_witness hO x k v h⟩

theorem all_witness_path {l:ℕ} {U:Perturbation (nodes l)} {O:Oracle (nodes l)} (hO:Perfect U O)
    (b:Bits l)(S:List (Example (nodes l)))
    (hS:∀ e∈S,e.2=true→Certified U (path b) e.1 true)
    (B:ℕ):
    let T:=trace O (coarseQueries B S)
    let V:=trace O (fineQueries B S T)
    ∀ z∈witnesses (T++V),path b z=true := by
  dsimp
  rw [←trace_append]
  intro z hz
  obtain ⟨q,hq,he⟩:=(witness_trace_iff O _ _).mp hz
  rcases List.mem_append.mp hq with hq|hq
  · obtain ⟨e,heS,hy,j,hj,rfl⟩:=(coarse_mem B S q).mp hq
    exact hS e heS hy z (oracle_witness hO e.1 _ z he).1
  · obtain ⟨e,heS,hy,j,hj,rfl⟩:=(fine_mem B S _ q).mp hq
    exact hS e heS hy z (oracle_witness hO e.1 _ z he).1

/-- Every allowed perturbation of every sampled positive is at most as deep
as the final witness. The two stages use O(sqrt l) queries per sample. -/
theorem twoStage_covers {l:ℕ} {U:Perturbation (nodes l)} {O:Oracle (nodes l)} (hO:Perfect U O)
    (B:ℕ)(hB:0<B)(hl:l≤B*B)(S:List (Example (nodes l))) :
    let T:=trace O (coarseQueries B S)
    let V:=trace O (fineQueries B S T)
    ∀ e∈S,e.2=true→∀ z,U e.1 z→depth z≤depth (best (T++V)) := by
  dsimp
  intro e he hy z hz
  let T:=trace O (coarseQueries B S)
  let V:=trace O (fineQueries B S T)
  let d:=depth z
  let a:=depth (best T)
  have hall: ∀ u∈witnesses T,u∈witnesses (T++V):=by
    intro u hu; rw [witnesses,List.filterMap_append,List.mem_append]; exact Or.inl hu
  have hbest:a≤depth (best (T++V)):=by
    rcases best_mem T with h|h
    · dsimp [a]; rw [h,root_depth]; exact Nat.zero_le _
    · exact best_ge _ _ (hall _ h)
  change d≤depth (best (T++V))
  by_cases h:a≥d
  · exact h.trans hbest
  have hd:0<d:=by omega
  let j:ℕ:=(d-1)/B
  have hj:j≤B:=by
    have H: j*B≤d-1:=Nat.div_mul_le_self _ _
    have H':d≤B*B:=(depth_le z).trans hl
    by_contra! hc
    have H2:(B+1)*B≤j*B:=Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at H2
    omega
  have hjlt:j*B<d:=(Nat.div_mul_le_self (d-1) B).trans_lt (by omega)
  obtain ⟨u,hu,_,huD⟩:=must_witness hO e.1 z (j*B) hz hjlt
  have hqu:thresholdQuery e.1 (j*B)∈coarseQueries B S:=(coarse_mem B S _).mpr ⟨e,he,hy,j,hj,rfl⟩
  have huT:u∈witnesses T:=(witness_trace_iff O _ _).mpr ⟨_,hqu,hu⟩
  have ha:j*B<a:=huD.trans_le (best_ge T u huT)
  have hrem:(d-1)%B<B:=Nat.mod_lt _ hB
  have heq:(d-1)%B+B*((d-1)/B)=d-1:=Nat.mod_add_div _ _
  change (d-1)%B+B*j=d-1 at heq
  have hgap:d-1-a≤B:=by rw [Nat.mul_comm B j] at heq; omega
  let k:=d-1-a
  have hk:k≤B:=hgap
  have hthreshold:a+k=d-1:=by dsimp [k]; omega
  obtain ⟨w,hw,_,hwD⟩:=must_witness hO e.1 z (a+k) hz (by rw [hthreshold]; omega)
  have hqw:thresholdQuery e.1 (a+k)∈fineQueries B S T:=(fine_mem B S T _).mpr ⟨e,he,hy,k,hk,rfl⟩
  have hwV:w∈witnesses V:=(witness_trace_iff O _ _).mpr ⟨_,hqw,hw⟩
  have hwAll:w∈witnesses (T++V):=by rw [witnesses,List.filterMap_append,List.mem_append]; exact Or.inr hwV
  have H:=best_ge _ _ hwAll
  rw [hthreshold] at hwD
  omega

end
end CertifiedRobustness.LearningExtensions


-- === OracleMass.lean ===
open scoped Classical BigOperators
open Finset
namespace CertifiedRobustness.LearningExtensions
noncomputable section
set_option maxHeartbeats 2000000

theorem nsum_list {α:Type}(L:List α)(f:α→ℕ):nsum L f=(L.map f).sum:=by
  have H:∀ a:ℕ,L.foldl (fun a x=>a+f x) a=a+(L.map f).sum:=by
    induction L with
    | nil => intro a; simp
    | cons z L ih => intro a; simp [ih,Nat.add_assoc]
  simpa [nsum] using H 0

theorem examples_nodup (n:ℕ):(examples n).Nodup:=by
  change (List.product (List.finRange n) [false,true]).Nodup
  exact (List.nodup_finRange n).product (by decide)

theorem examples_all (n:ℕ):(examples n).toFinset=Finset.univ:=by
  ext e
  simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
  rcases e with ⟨x,y⟩
  refine List.mem_flatMap.mpr ⟨x,List.mem_finRange x,?_⟩
  cases y <;> simp

theorem nsum_examples {n:ℕ}(f:Example n→ℕ):nsum (examples n) f=∑ e,f e:=by
  rw [nsum_list,←List.sum_toFinset _ (examples_nodup n),examples_all]

abbrev Ticket {n:ℕ}(p:Example n→ℕ):=Σ e:Example n,Fin (p e)

theorem ticket_count {n:ℕ}(p:Example n→ℕ):Fintype.card (Ticket p)=mass p:=by
  rw [Fintype.card_sigma,mass,nsum_examples]
  simp

theorem ticket_filter {n:ℕ}(p:Example n→ℕ)(P:Example n→Prop):
    Fintype.card {t:Ticket p // P t.1}=nsum (examples n) (fun e=>if P e then p e else 0):=by
  rw [Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma,nsum_examples]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h:P e <;> simp [h]

theorem errorMass_zero_certified {n:ℕ} {U:Perturbation n} {p:Example n→ℕ} {h:Predictor n}
    (hz:errorMass U p h=0)(e:Example n)(he:0<p e):Certified U h e.1 e.2 := by
  rw [errorMass,nsum_examples] at hz
  have H: (if Certified U h e.1 e.2 then 0 else p e)≤
      ∑ e',if Certified U h e'.1 e'.2 then 0 else p e' :=
    Finset.single_le_sum (f:=fun e'=>if Certified U h e'.1 e'.2 then 0 else p e') (fun _ _=>Nat.zero_le _) (Finset.mem_univ e)
  by_contra! hn
  rw [if_neg hn,hz] at H
  omega

def maxDepth {l:ℕ}(U:Perturbation (nodes l))(x:Point (nodes l)):ℕ:=
  (Finset.univ.filter (U x)).sup depth
theorem maxDepth_le {l:ℕ}(U:Perturbation (nodes l))(x:Point (nodes l)):maxDepth U x≤l:=
  Finset.sup_le (fun z _=>depth_le z)
theorem maxDepth_ge {l:ℕ}(U:Perturbation (nodes l))(x z:Point (nodes l))(hz:U x z):depth z≤maxDepth U x:=
  Finset.le_sup (by simp [hz] : z∈Finset.univ.filter (U x))
theorem maxDepth_witness {l:ℕ}(U:Perturbation (nodes l))(hU:Reflexive U)(x:Point (nodes l)):
    ∃ z,U x z∧maxDepth U x=depth z:=by
  obtain ⟨z,hz,he⟩:=Finset.exists_mem_eq_sup (Finset.univ.filter (U x))
    (show (Finset.univ.filter (U x)).Nonempty from ⟨x,by simp [hU x]⟩) depth
  exact ⟨z,(Finset.mem_filter.mp hz).2,he⟩

def TailPred {l:ℕ}(U:Perturbation (nodes l))(k:ℕ)(e:Example (nodes l)):Prop:=
  e.2=true∧k<maxDepth U e.1
abbrev bigTicket {l:ℕ}(U:Perturbation (nodes l))(p:Example (nodes l)→ℕ)(k:ℕ)(t:Ticket p):Prop:=
  TailPred U k t.1
def tailMass {l:ℕ}(U:Perturbation (nodes l))(p:Example (nodes l)→ℕ)(k:ℕ):ℕ:=
  nsum (examples (nodes l)) (fun e=>if TailPred U k e then p e else 0)
theorem tailMass_count {l:ℕ}(U:Perturbation (nodes l))(p:Example (nodes l)→ℕ)(k:ℕ):
    tailMass U p k=Fintype.card {t:Ticket p // bigTicket U p k t}:=
  (ticket_filter p (TailPred U k)).symm
theorem tailMass_zero {l:ℕ}(U:Perturbation (nodes l))(p:Example (nodes l)→ℕ):tailMass U p l=0:=by
  rw [tailMass,nsum_examples]
  apply Finset.sum_eq_zero
  intro e he
  have h:¬TailPred U l e:=fun h=>not_lt_of_ge (maxDepth_le U e.1) h.2
  simp [h]

theorem prefix_error_bound {l:ℕ} (U:Perturbation (nodes l))(p:Example (nodes l)→ℕ)
    (b:Bits l)(hreal:errorMass U p (path b)=0)(v:Point (nodes l))(hv:path b v=true)
    (k:ℕ)(hk:k≤depth v):
    errorMass U p (prefixPredictor v)≤tailMass U p k:=by
  rw [errorMass,tailMass]
  unfold TailPred
  rw [nsum_examples,nsum_examples]
  apply Finset.sum_le_sum
  intro e he
  by_cases hp:0<p e
  · have H:=errorMass_zero_certified hreal e hp
    by_cases hh:e.2=true
    · by_cases hd:k<maxDepth U e.1
      · simp [hh,hd]; split <;> simp
      · have hc:Certified U (prefixPredictor v) e.1 e.2:=by
          intro z hz
          rw [hh]
          exact (prefix_eq hv).mpr ⟨(maxDepth_ge U _ _ hz).trans ((le_of_not_gt hd).trans hk),by simpa [hh] using H z hz⟩
        simp [hc]
    · have hf:e.2=false:=by cases he:e.2 <;> simp_all
      have hc:Certified U (prefixPredictor v) e.1 e.2:=by
        intro z hz
        have H0:=H z hz
        rw [hf] at H0 ⊢
        cases h':prefixPredictor v z
        · rfl
        · have hc:=(prefix_eq hv).mp h'
          simp_all
      simp [hc]
  · have hp0:p e=0:=by omega
    simp [hp0]

def resultNode {l:ℕ}(B:ℕ)(S:List (Example (nodes l)))(O:Oracle (nodes l)):Point (nodes l):=
  let T:=trace O (coarseQueries B S)
  best (T++trace O (fineQueries B S T))

theorem resultNode_path {l:ℕ}(B:ℕ)(S:List (Example (nodes l)))(O:Oracle (nodes l))
    (U:Perturbation (nodes l))(hO:Perfect U O)(b:Bits l)
    (p:Example (nodes l)→ℕ)(hreal:errorMass U p (path b)=0)(hS:∀ e∈S,0<p e):
    path b (resultNode B S O)=true:=by
  unfold resultNode
  rcases best_mem (trace O (coarseQueries B S)++trace O (fineQueries B S (trace O (coarseQueries B S)))) with he|he
  · rw [he]; exact path_root _ _ (root_depth l)
  · exact all_witness_path hO b S (fun e he hy=>by
      have H:=errorMass_zero_certified hreal e (hS e he)
      simpa [hy] using H) B _ he

theorem resultNode_covers {l:ℕ}(B:ℕ)(hB:0<B)(hl:l≤B*B)(S:List (Example (nodes l)))
    (O:Oracle (nodes l))(U:Perturbation (nodes l))(hO:Perfect U O)
    (e:Example (nodes l))(he:e∈S)(hy:e.2=true):
    maxDepth U e.1≤depth (resultNode B S O):=by
  unfold maxDepth
  apply Finset.sup_le
  intro z hz
  exact twoStage_covers hO B hB hl S e he hy z (Finset.mem_filter.mp hz).2

theorem pathPlan_execute {l:ℕ}(B:ℕ)(S:List (Example (nodes l)))(O:Oracle (nodes l))(q:ℕ)
    (hq:2*S.length*(B+1)≤q):
    execute (pathPlan B S) O q []=some (prefixPredictor (resultNode B S O)):=by
  exact scripted_execute _ _ _ _ _ ((query_lengths B S _).trans hq)


end
end CertifiedRobustness.LearningExtensions


-- === OracleSeed.lean ===
open scoped Classical BigOperators
open Finset
namespace CertifiedRobustness.LearningExtensions
noncomputable section
set_option maxHeartbeats 500000
abbrev Samples {n:ℕ}(p:Example n→ℕ):=Fin 16→Ticket p
def seedCount {n:ℕ}(p:Example n→ℕ):ℕ:=mass p^16
def seedEquiv {n:ℕ}(p:Example n→ℕ):Samples p ≃ Fin (seedCount p):=
  (Fintype.equivFin (Samples p)).trans (finCongr (by
    rw [Fintype.card_pi_const,ticket_count,seedCount]))
def seedSample {n:ℕ}(p:Example n→ℕ)(s:ℕ):List (Example n):=
  if hs:s<seedCount p then
    List.ofFn (fun i:Fin 16=>((seedEquiv p).symm ⟨s,hs⟩ i).1)
  else []
def seededPlan {l:ℕ}(B:ℕ)(p:Example (nodes l)→ℕ)(s:ℕ):Plan (nodes l):=pathPlan B (seedSample p s)

theorem seedCount_eq {n:ℕ}(p:Example n→ℕ):seedCount p=mass p^16:=by
  rfl

theorem seedSum {n:ℕ}(p:Example n→ℕ)(P:Samples p→Prop):
    nsum (List.range (seedCount p))
        (fun s=>if hs:s<seedCount p then if P ((seedEquiv p).symm ⟨s,hs⟩) then 1 else 0 else 0)
      =Fintype.card {s:Samples p // P s}:=by
  rw [nsum_list,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rw [←Finset.sum_fin_eq_sum_range (fun i:Fin (seedCount p)=>if P ((seedEquiv p).symm i) then 1 else 0)]
  simp only [Fintype.card_subtype,Finset.card_filter]
  exact Equiv.sum_comp (seedEquiv p).symm (fun s=>if P s then 1 else 0)


theorem nsum_mono {α:Type}(L:List α)(f g:α→ℕ)(h:∀ x∈L,f x≤g x):nsum L f≤nsum L g:=by
  rw [nsum_list,nsum_list]
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun z hz=>h z (List.mem_cons_of_mem _ hz)))

theorem seedFailures_le_card {n:ℕ}(p:Example n→ℕ)(U:Perturbation n)(O:Oracle n)
    (E q:ℕ)(A:ℕ→Plan n)(P:Samples p→Prop)
    (h:∀ s (hs:s<seedCount p),Failed U p E (execute (A s) O q [])→
      P ((seedEquiv p).symm ⟨s,hs⟩)):
    seedFailures U p E q (seedCount p) A O≤Fintype.card {s:Samples p // P s}:=by
  have HS:=seedSum p P
  calc
    _ ≤ nsum (List.range (seedCount p))
        (fun s=>if hs:s<seedCount p then if P ((seedEquiv p).symm ⟨s,hs⟩) then 1 else 0 else 0):=by
      unfold seedFailures
      apply nsum_mono
      intro s hs
      have hs':s<seedCount p:=List.mem_range.mp hs
      rw [dif_pos hs']
      split
      · rename_i hf
        rw [if_pos (h s hs' hf)]
      · exact Nat.zero_le _
    _ = _ := HS

end
end CertifiedRobustness.LearningExtensions


-- === OracleBehavior.lean ===
open scoped Classical BigOperators
open Finset
namespace CertifiedRobustness.LearningExtensions
noncomputable section
set_option maxHeartbeats 500000
theorem seedBehavior {l:ℕ} (B:ℕ)(hB:0<B)(hl:l≤B*B)(p:Example (nodes l)→ℕ)
    (U:Perturbation (nodes l))(O:Oracle (nodes l))(hO:Perfect U O)
    (b:Bits l)(hb:errorMass U p (path b)=0)(s:ℕ)(hs:s<seedCount p):
      let S:=seedSample p s
      let v:=resultNode B S O
      execute (seededPlan B p s) O (32*(B+1)) []=some (prefixPredictor v)∧
      path b v=true∧(∀ e∈S,e.2=true→maxDepth U e.1≤depth v) := by
  have hlen:(seedSample p s).length=16:=by simp only [seedSample,dif_pos hs,List.length_ofFn]
  have hpos:∀ e∈seedSample p s,0<p e:=by
    intro e he
    simp only [seedSample,dif_pos hs,List.mem_ofFn] at he
    obtain ⟨i,rfl⟩:=he
    exact Nat.zero_lt_of_lt (((seedEquiv p).symm ⟨s,hs⟩ i).2.isLt)
  dsimp only
  refine ⟨pathPlan_execute B _ _ _ (by rw [hlen]),
    resultNode_path B _ O U hO b p hb hpos,?_⟩
  intro e he hy
  exact resultNode_covers B hB hl _ O U hO e he hy

end
end CertifiedRobustness.LearningExtensions


-- === OracleCard.lean ===
open scoped Classical BigOperators
open Finset
namespace CertifiedRobustness.LearningExtensions
noncomputable section
set_option maxHeartbeats 500000

theorem pow_sample_bound (M A:ℕ)(hm:0<M)(h:8*A<7*M):4*A^16<M^16 := by
  have hpw:(8*A)^16≤(7*M)^16:=Nat.pow_le_pow_left h.le 16
  rw [Nat.mul_pow,Nat.mul_pow] at hpw
  have hpow:0<M^16:=by positivity
  norm_num at hpw
  omega

def AvoidPred {n:ℕ}(p:Example n→ℕ)(P:Ticket p→Prop)(s:Samples p):Prop:=∀ i,¬P (s i)

theorem avoid_card {n:ℕ}(p:Example n→ℕ)(P:Ticket p→Prop):
    Fintype.card {s:Samples p // AvoidPred p P s}=(Fintype.card {t:Ticket p // ¬P t})^16:=by
  let E:{s:Samples p // AvoidPred p P s} ≃ (Fin 16→{t:Ticket p // ¬P t}):={
    toFun:=fun s i=>⟨s.val i,s.property i⟩
    invFun:=fun t=>⟨fun i=>(t i).val,fun i=>(t i).property⟩
    left_inv:=by intro s; rfl
    right_inv:=by intro t; rfl}
  rw [Fintype.card_congr E,Fintype.card_pi_const]


end
end CertifiedRobustness.LearningExtensions


-- === OracleCounting.lean ===
open scoped Classical BigOperators
open Finset
namespace CertifiedRobustness.LearningExtensions
noncomputable section
set_option maxHeartbeats 500000
theorem seedFailures_avoid_bound {n:ℕ}(p:Example n→ℕ)(hm:0<mass p)
    (U:Perturbation n)(O:Oracle n)(q:ℕ)(A:ℕ→Plan n)
    (P:Ticket p→Prop)(hsmall:8*Fintype.card {t:Ticket p // ¬P t}<7*mass p)
    (h:∀ s (hs:s<seedCount p),Failed U p 8 (execute (A s) O q [])→
      AvoidPred p P ((seedEquiv p).symm ⟨s,hs⟩)):
    4*seedFailures U p 8 q (seedCount p) A O<seedCount p:=by
  have H:seedFailures U p 8 q (seedCount p) A O≤Fintype.card {s:Samples p // AvoidPred p P s}:=seedFailures_le_card p U O 8 q A (AvoidPred p P) h
  have Hc:=avoid_card p P
  rw [Hc] at H
  have Hb:=pow_sample_bound (mass p) (Fintype.card {t:Ticket p // ¬P t}) hm hsmall
  calc
    _ ≤ 4*(Fintype.card {t:Ticket p // ¬P t})^16 := Nat.mul_le_mul_left 4 H
    _ < mass p^16 := Hb
    _ = seedCount p := (seedCount_eq p).symm

end
end CertifiedRobustness.LearningExtensions


-- === OracleFinal.lean ===
open scoped Classical BigOperators
open Finset
namespace CertifiedRobustness.LearningExtensions
noncomputable section
set_option maxHeartbeats 500000
theorem seedFailures_bound {l:ℕ} (B:ℕ)(hB:0<B)(hl:l≤B*B)(p:Example (nodes l)→ℕ)
    (hm:0<mass p)(U:Perturbation (nodes l))(O:Oracle (nodes l))(hO:Perfect U O)
    (hreal:RealizableLaw (PathClass l) U p):
    4*seedFailures U p 8 (32*(B+1)) (seedCount p) (seededPlan B p) O<seedCount p := by
  obtain ⟨h,⟨b,rfl⟩,hb⟩:=hreal
  let q:=32*(B+1)
  let M:=mass p
  let Crit:Finset ℕ:=(Finset.range (l+1)).filter (fun d=>8*tailMass U p d≤M)
  have hc:Crit.Nonempty:=⟨l,by simp [Crit,tailMass_zero,M]⟩
  let k:=Crit.min' hc
  have hk:k∈Crit:=Finset.min'_mem _ _
  have hkle:8*tailMass U p k≤M:=(Finset.mem_filter.mp hk).2
  have H(s:ℕ)(hs:s<seedCount p):=
    seedBehavior B hB hl p U O hO b hb s hs
  have hf(s:ℕ)(hs:s<seedCount p)(hd:k≤depth (resultNode B (seedSample p s) O)):
      ¬Failed U p 8 (execute (seededPlan B p s) O q []) := by
    rw [(H s hs).1]
    change ¬mass p<8*errorMass U p (prefixPredictor (resultNode B (seedSample p s) O))
    have hle:=prefix_error_bound U p b hb _ (H s hs).2.1 k hd
    have H':8*errorMass U p (prefixPredictor (resultNode B (seedSample p s) O))≤M:=
      (Nat.mul_le_mul_left 8 hle).trans hkle
    omega
  by_cases hk0:k=0
  · have he:seedFailures U p 8 q (seedCount p) (seededPlan B p) O=0:=by
      unfold seedFailures
      rw [nsum_list]
      apply List.sum_eq_zero_iff.mpr
      intro x hx
      obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hx
      simp [hf s (List.mem_range.mp hs) (by rw [hk0]; exact Nat.zero_le _)]
    change 4*seedFailures U p 8 q (seedCount p) (seededPlan B p) O<seedCount p
    rw [he,seedCount_eq]
    positivity
  let P:Ticket p→Prop:=bigTicket U p (k-1)
  let A:=Fintype.card {t:Ticket p // ¬P t}
  have htail:M<8*tailMass U p (k-1):=by
    by_contra! hn
    have Hm:k-1∈Crit:=by
      have hkl:k<l+1:=Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      simp [Crit,hn,show k-1<l+1 by omega]
    have hh:=Finset.min'_le Crit _ Hm
    change k≤k-1 at hh
    omega
  have hA:A=M-tailMass U p (k-1):=by dsimp [A]; rw [Fintype.card_subtype_compl,ticket_count,tailMass_count]
  have htaille:tailMass U p (k-1)≤M:=by
    change _≤mass p
    rw [tailMass_count,←ticket_count p]
    exact Fintype.card_subtype_le _
  have hA7:8*A<7*M:=by rw [hA]; omega
  have hfailure(s:ℕ)(hs:s<seedCount p)(hF:Failed U p 8 (execute (seededPlan B p s) O q [])):
      AvoidPred p P ((seedEquiv p).symm ⟨s,hs⟩) := by
    unfold AvoidPred
    intro i hp
    let t:=((seedEquiv p).symm ⟨s,hs⟩ i)
    have he:t.1∈seedSample p s:=by
      simp only [seedSample,dif_pos hs,List.mem_ofFn]
      exact ⟨i,rfl⟩
    have hh:=hp.1
    have hd:=hp.2
    change k-1<maxDepth U t.1.1 at hd
    have H':= (H s hs).2.2 t.1 he hh
    have hk':k≤depth (resultNode B (seedSample p s) O):=by omega
    exact hf s hs hk' hF
  exact seedFailures_avoid_bound p hm U O q (seededPlan B p) P hA7 hfailure

theorem universalLinear_refute : ¬UniversalLinearPerfectOracleLowerBound := by
  intro hu
  obtain ⟨c,hc,H⟩:=hu
  let B:=100*(c+1)
  let l:=B*B
  let q:=32*(B+1)
  have hB:0<B:=by dsimp [B]; positivity
  have hl:0<l:=Nat.mul_pos hB hB
  have hq:c*(q+1)≤l:=by dsimp [q,l,B]; nlinarith
  obtain ⟨p,hm,hp⟩:=H (nodes l) l (PathClass l) hl (pathClass_lit l)
  have hr:0<seedCount p:=by rw [seedCount_eq]; positivity
  obtain ⟨U,O,_,hO,hreal,hf⟩:=hp q (seedCount p) (seededPlan B p) hr hq
  have he:=seedFailures_bound B hB (le_refl l) p hm U O hO hreal
  exact (not_lt_of_ge hf) he

end
end CertifiedRobustness.LearningExtensions

theorem BR.solution : ¬CertifiedRobustness.LearningExtensions.UniversalLinearPerfectOracleLowerBound :=
  CertifiedRobustness.LearningExtensions.universalLinear_refute
