import Boundless.Problems.Curated.ExistenceOfAMaximumSimulationInCollaborative
import Mathlib.Tactic



namespace DriveCurated.Batch263.DB1080
namespace Counterexample

def H : GroundFact := ⟨.extRel 0, 0, []⟩
def S : GroundFact := ⟨.extRel 1, 0, []⟩
def E : GroundFact := ⟨.extRel 2, 0, []⟩
def B : GroundFact := ⟨.intRel 0, 0, []⟩
def A : GroundFact := ⟨.intRel 1, 1, []⟩
def grant : GroundFact := ⟨.aclRel, 0, [.extRel 2, .peer 1]⟩

def schema : DSchema := {
  peers := [0,1]
  peers_nonempty := by decide
  rels := [(0,.extRel 0,0),(0,.extRel 1,0),(0,.extRel 2,0),
    (0,.intRel 0,0),(1,.intRel 1,0)]
}

def mkRule (rel : DVal) (p : Nat) (body : List DVal) : DRule :=
  ⟨.const rel, .const (.peer p), [], 0, body.map (fun r => ⟨r, []⟩)⟩

def rBH : DRule := mkRule (.intRel 0) 0 [.extRel 0]
def rBS : DRule := mkRule (.intRel 0) 0 [.extRel 1]
def rAE : DRule := mkRule (.intRel 1) 1 [.extRel 2]
def rAHE : DRule := mkRule (.intRel 1) 1 [.extRel 0,.extRel 2]
def rGrant : DRule :=
  ⟨.const .aclRel, .const (.peer 0), [.const (.extRel 2), .const (.peer 1)], 0,
    [⟨.intRel 0, []⟩]⟩
def policy : List DRule := [rGrant]
def goal : List DRule := [rBH,rBS,rAHE]
def simH : List DRule := [rBH,rAE]
def simS : List DRule := [rBS]

def v : Nat → DVal := fun _ => .pure 0

theorem schema_ok : ValidSchema schema := by
  constructor
  · intro e he
    simp [schema] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [schema, isExtVal, isIntNonAclVal]
  · intro p r a b ha hb
    simp [schema] at ha hb
    rcases ha with ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb <;> simp_all

theorem self_ext : SchemaExtends schema schema :=
  ⟨schema_ok,schema_ok,rfl,fun _ h => h,fun _ _ _ h hn => False.elim (hn h)⟩

theorem rule_ok : ∀ r ∈ [rBH,rBS,rAE,rAHE,rGrant], ValidRule schema r := by
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp [ValidRule, schema, rBH,rBS,rAE,rAHE,rGrant,mkRule,termHasVar,termsHaveVar,
      bodyHasVar] 
theorem policy_ok : IsPolicyProgram schema policy := by
  intro r hr
  have he : r = rGrant := by simpa [policy] using hr
  subst r
  exact ⟨rule_ok rGrant (by simp),rfl,rfl,rfl⟩
theorem goal_ok : IsGoalProgram schema goal := by
  intro r hr
  simp [goal] at hr
  rcases hr with rfl | rfl | rfl <;>
    exact ⟨rule_ok _ (by simp), by decide⟩
theorem simH_ok : IsAppProgram schema simH := by
  intro r hr
  simp [simH] at hr
  rcases hr with rfl | rfl <;>
    exact ⟨rule_ok _ (by simp), by decide⟩
theorem simS_ok : IsAppProgram schema simS := by
  intro r hr
  have he : r = rBS := by simpa [simS] using hr
  subst r
  exact ⟨rule_ok _ (by simp), by decide⟩

theorem extH : ValidExtFact schema H := by simp [ValidExtFact,schema,H,isExtVal]
theorem extS : ValidExtFact schema S := by simp [ValidExtFact,schema,S,isExtVal]
theorem extE : ValidExtFact schema E := by simp [ValidExtFact,schema,E,isExtVal]
theorem intA : ValidIntNonAclFact schema A := by simp [ValidIntNonAclFact,schema,A,isIntNonAclVal]
theorem intB : ValidIntNonAclFact schema B := by simp [ValidIntNonAclFact,schema,B,isIntNonAclVal]

theorem ext_cases {f : GroundFact} (hf : ValidExtFact schema f) :
    f = H ∨ f = S ∨ f = E := by
  rcases f with ⟨rel,p,args⟩
  simp [ValidExtFact, schema, H,S,E] at hf ⊢
  rcases hf with ⟨he, h⟩
  rcases h with h|h|h|h|h <;> simp_all [isExtVal]
theorem int_cases {f : GroundFact} (hf : ValidIntNonAclFact schema f) :
    f = B ∨ f = A := by
  rcases f with ⟨rel,p,args⟩
  simp [ValidIntNonAclFact, schema, A,B] at hf ⊢
  rcases hf with ⟨he,h⟩
  rcases h with h|h|h|h|h <;> simp_all [isIntNonAclVal]

-- In any application and extended schema, the policy derives no other ACL fact.
theorem acl_only {σ' : DSchema} {app : List DRule} {I : GroundFact → Prop}
    {f : GroundFact} (hf : DerivesACFact σ' policy app I f) (hr : f.rel = .aclRel) :
    f = grant := by
  cases hf with
  | baseExt hv _ => simp [ValidExtFact, hr, isExtVal] at hv
  | localVis hv _ => simp [ValidIntNonAclFact, hr, isIntNonAclVal] at hv
  | aclRule ν hm _ _ =>
    simp [policy] at hm
    subst hm
    rfl

-- Any visible extensional fact must really be in the input.
theorem ext_int_disjoint (r : DVal) (he : isExtVal r) (hi : isIntNonAclVal r) : False := by
  cases r <;> simp_all [isExtVal,isIntNonAclVal]

theorem ext_visible {σ' : DSchema} {app : List DRule} {I : GroundFact → Prop}
    {f : GroundFact} {q : Nat} (hf : HasVis σ' policy app I f q)
    (he : isExtVal f.rel) : I f := by
  cases hf with
  | ownExt _ hi => exact hi
  | aclExt _ _ hi _ _ => exact hi
  | appRule _ _ _ _ _ _ _ _ hvalid =>
    exact False.elim (ext_int_disjoint _ he hvalid.1)

theorem H_of_B_simH_aux {I : GroundFact → Prop} {f : GroundFact} {q : Nat}
    (hf : HasVis schema policy simH I f q) (he : f = B) : I H := by
  cases hf with
  | ownExt hv _ => simp [he,ValidExtFact,B,isExtVal] at hv
  | aclExt _ hv _ _ _ => simp [he,ValidExtFact,B,isExtVal] at hv
  | appRule ν pid q hm hq hp hbody _ hv =>
    simp [simH] at hm
    rcases hm with rfl | rfl
    · simp [rBH,mkRule,B,evalTerm] at he
      subst pid
      have hh : HasVis schema policy simH I H 0 := hbody ⟨.extRel 0,[]⟩ (by simp [rBH,mkRule])
      exact ext_visible hh trivial
    · simp [rAE,mkRule,B,evalTerm] at he

theorem H_of_B_simH {I : GroundFact → Prop}
    (hf : HasVis schema policy simH I B 0) : I H := H_of_B_simH_aux hf rfl

theorem S_of_B_simS_aux {I : GroundFact → Prop} {f : GroundFact} {q : Nat}
    (hf : HasVis schema policy simS I f q) (he : f = B) : I S := by
  cases hf with
  | ownExt hv _ => simp [he,ValidExtFact,B,isExtVal] at hv
  | aclExt _ hv _ _ _ => simp [he,ValidExtFact,B,isExtVal] at hv
  | appRule ν pid q hm _ hp hbody _ _ =>
    simp [simS] at hm
    subst hm
    simp [rBS,mkRule,B,evalTerm] at he
    subst pid
    have hh : HasVis schema policy simS I S 0 := hbody ⟨.extRel 1,[]⟩ (by simp [rBS,mkRule])
    exact ext_visible hh trivial

theorem S_of_B_simS {I : GroundFact → Prop}
    (hf : HasVis schema policy simS I B 0) : I S := S_of_B_simS_aux hf rfl

theorem no_A_simS_aux {I : GroundFact → Prop} {f : GroundFact} {q : Nat}
    (hf : HasVis schema policy simS I f q) (he : f = A) : False := by
  cases hf with
  | ownExt hv _ => simp [he,ValidExtFact,A,isExtVal] at hv
  | aclExt _ hv _ _ _ => simp [he,ValidExtFact,A,isExtVal] at hv
  | appRule ν pid q hm _ hp _ _ _ =>
    simp [simS] at hm
    subst hm
    simp [rBS,mkRule,A,evalTerm] at he

theorem no_A_simS {I : GroundFact → Prop}
    (hf : HasVis schema policy simS I A 1) : False := no_A_simS_aux hf rfl

theorem H_of_acl_simH_aux {I : GroundFact → Prop} {f : GroundFact}
    (hf : DerivesACFact schema policy simH I f) (he : f.rel = .aclRel) : I H := by
  cases hf with
  | baseExt hv _ => simp [he,ValidExtFact,isExtVal] at hv
  | localVis hv _ => simp [he,ValidIntNonAclFact,isIntNonAclVal] at hv
  | aclRule ν hm hb _ =>
    simp [policy] at hm
    subst hm
    have hB : HasVis schema policy simH I B 0 := hb ⟨.intRel 0,[]⟩ (by simp [rGrant])
    exact H_of_B_simH hB

theorem H_of_E_simH_aux {I : GroundFact → Prop} {f : GroundFact} {q : Nat}
    (hf : HasVis schema policy simH I f q) (he : f = E) (hq : q = 1) : I H := by
  cases hf with
  | ownExt hv _ => simp [he,E] at hq
  | appRule _ _ _ _ _ _ _ _ hv =>
    rw [he] at hv
    simp [ValidIntNonAclFact,E,isIntNonAclVal] at hv
  | aclExt _ _ _ _ hg => exact H_of_acl_simH_aux hg rfl

theorem HE_of_A_simH_aux {I : GroundFact → Prop} {f : GroundFact} {q : Nat}
    (hf : HasVis schema policy simH I f q) (he : f = A) (hq : q = 1) : I H ∧ I E := by
  cases hf with
  | ownExt hv _ => simp [he,ValidExtFact,A,isExtVal] at hv
  | aclExt _ hv _ _ _ => simp [he,ValidExtFact,A,isExtVal] at hv
  | appRule ν pid q hm _ hp _ hbody _ =>
    simp [simH] at hm
    rcases hm with rfl | rfl
    · simp [rBH,mkRule,A,evalTerm] at he
    · subst q
      have hE : HasVis schema policy simH I E 1 := hbody ⟨.extRel 2,[]⟩ (by simp [rAE,mkRule])
      exact ⟨H_of_E_simH_aux hE rfl rfl, ext_visible hE trivial⟩

theorem HE_of_A_simH {I : GroundFact → Prop}
    (hf : HasVis schema policy simH I A 1) : I H ∧ I E := HE_of_A_simH_aux hf rfl rfl

theorem goal_B_H {I : GroundFact → Prop} (hi : I H) : GoalSem schema goal I B := by
  refine ⟨intB, ?_⟩
  refine Derives.step (r := rBH) v 0 (by simp [goal]) rfl ?_ intB
  intro b hb
  have he : b = ⟨.extRel 0,[]⟩ := by simpa [rBH,mkRule] using hb
  subst b
  exact Derives.base extH hi

theorem goal_B_S {I : GroundFact → Prop} (hi : I S) : GoalSem schema goal I B := by
  refine ⟨intB, ?_⟩
  refine Derives.step (r := rBS) v 0 (by simp [goal]) rfl ?_ intB
  intro b hb
  have he : b = ⟨.extRel 1,[]⟩ := by simpa [rBS,mkRule] using hb
  subst b
  exact Derives.base extS hi

theorem goal_A {I : GroundFact → Prop} (hh : I H) (he : I E) :
    GoalSem schema goal I A := by
  refine ⟨intA, ?_⟩
  refine Derives.step (r := rAHE) v 1 (by simp [goal]) rfl ?_ intA
  intro b hb
  simp [rAHE,mkRule] at hb
  rcases hb with rfl | rfl
  · exact Derives.base extH hh
  · exact Derives.base extE he

theorem safeH : UnderApproxGoal schema schema policy simH goal := by
  intro I _ f ⟨hv,hd⟩
  rcases int_cases hv with rfl | rfl
  · cases hd with
    | baseExt h _ => simp [ValidExtFact,B,isExtVal] at h
    | localVis _ hb => exact goal_B_H (H_of_B_simH hb)
  · cases hd with
    | baseExt h _ => simp [ValidExtFact,A,isExtVal] at h
    | localVis _ ha =>
      obtain ⟨hh,he⟩ := HE_of_A_simH ha
      exact goal_A hh he

theorem safeS : UnderApproxGoal schema schema policy simS goal := by
  intro I _ f ⟨hv,hd⟩
  rcases int_cases hv with rfl | rfl
  · cases hd with
    | baseExt h _ => simp [ValidExtFact,B,isExtVal] at h
    | localVis _ hb => exact goal_B_S (S_of_B_simS hb)
  · cases hd with
    | baseExt h _ => simp [ValidExtFact,A,isExtVal] at h
    | localVis _ ha => exact False.elim (no_A_simS ha)

-- Two inputs having the same publicly granted data, but different hidden flags.
def I : GroundFact → Prop := fun f => f = H ∨ f = E
def J : GroundFact → Prop := fun f => f = S ∨ f = E

theorem I_ok : ExtInstance schema I := by
  intro f hf
  rcases hf with rfl | rfl
  · exact extH
  · exact extE
theorem J_ok : ExtInstance schema J := by
  intro f hf
  rcases hf with rfl | rfl
  · exact extS
  · exact extE

theorem B_H_visible : HasVis schema policy simH I B 0 := by
  refine HasVis.appRule (r := rBH) v 0 0 (by simp [simH])
    (by simp [schema]) rfl ?_ ?_ intB
  all_goals
    intro b hb
    have he : b = ⟨.extRel 0,[]⟩ := by simpa [rBH,mkRule] using hb
    subst b
    exact HasVis.ownExt extH (Or.inl rfl)

theorem B_S_visible : HasVis schema policy simS J B 0 := by
  refine HasVis.appRule (r := rBS) v 0 0 (by simp [simS])
    (by simp [schema]) rfl ?_ ?_ intB
  all_goals
    intro b hb
    have he : b = ⟨.extRel 1,[]⟩ := by simpa [rBS,mkRule] using hb
    subst b
    exact HasVis.ownExt extS (Or.inl rfl)

theorem peer_in {σ' : DSchema} (hs : SchemaExtends schema σ') :
    ∀ q : Nat, q ∈ σ'.peers ↔ q = 0 ∨ q = 1 := by
  intro q
  rw [hs.2.2.1]
  simp [schema]

theorem ext_lift {σ' : DSchema} (hs : SchemaExtends schema σ') {f : GroundFact}
    (hf : ValidExtFact schema f) : ValidExtFact σ' f :=
  ⟨hf.1, hs.2.2.2.1 _ hf.2⟩

theorem int_lift {σ' : DSchema} (hs : SchemaExtends schema σ') {f : GroundFact}
    (hf : ValidIntNonAclFact schema f) : ValidIntNonAclFact σ' f :=
  ⟨hf.1, hs.2.2.2.1 _ hf.2⟩

theorem grant_of_B {σ' : DSchema} {app : List DRule} {K : GroundFact → Prop}
    (hs : SchemaExtends schema σ') (hb : HasVis σ' policy app K B 0) :
    DerivesACFact σ' policy app K grant := by
  refine DerivesACFact.aclRule (r := rGrant) v (by simp [policy]) ?_ ?_
  · intro b h
    have he : b = ⟨.intRel 0,[]⟩ := by simpa [rGrant] using h
    subst b
    exact hb
  · exact ⟨rfl,(peer_in hs 0).mpr (Or.inl rfl),rfl⟩

theorem A_H_visible : HasVis schema policy simH I A 1 := by
  have hE : HasVis schema policy simH I E 1 :=
    HasVis.aclExt 1 extE (Or.inr rfl) (by simp [schema])
      (grant_of_B self_ext B_H_visible)
  refine HasVis.appRule (r := rAE) v 1 1 (by simp [simH])
    (by simp [schema]) rfl ?_ ?_ intA
  all_goals
    intro b hb
    have he : b = ⟨.extRel 2,[]⟩ := by simpa [rAE,mkRule] using hb
    subst b
    exact hE

theorem A_H_sem : ACSem schema schema policy simH I A :=
  ⟨intA,DerivesACFact.localVis intA A_H_visible⟩
theorem B_S_sem : ACSem schema schema policy simS J B :=
  ⟨intB,DerivesACFact.localVis intB B_S_visible⟩

theorem vis_of_int_sem_aux {σ' : DSchema} {app : List DRule} {K : GroundFact → Prop}
    {f : GroundFact} (h : DerivesACFact σ' policy app K f) (hi : isIntNonAclVal f.rel) :
    HasVis σ' policy app K f f.peer := by
  cases h with
  | baseExt hv _ => exact False.elim (ext_int_disjoint _ hv.1 hi)
  | aclRule _ _ _ _ => simp [isIntNonAclVal] at hi
  | localVis _ hv => exact hv

theorem vis_of_int_sem {σ' : DSchema} {app : List DRule} {K : GroundFact → Prop}
    {f : GroundFact} (h : ACSem schema σ' policy app K f) :
    HasVis σ' policy app K f f.peer :=
  vis_of_int_sem_aux h.2 h.1.1

-- The other possible reader has no direct access to either hidden flag,
-- regardless of how many auxiliary intensional relations the program introduces.
theorem visible_input_is_E {σ' : DSchema} {app : List DRule} {f : GroundFact}
    (hv : HasVis σ' policy app I f 1) (he : isExtVal f.rel) : f = E := by
  have hi : I f := ext_visible hv he
  generalize hq : (1 : Nat) = q at hv
  cases hv with
  | ownExt _ _ =>
    rcases hi with rfl | rfl <;> simp [H,E] at hq
  | aclExt q _ _ _ hg =>
    have hg' := acl_only hg rfl
    have hrel := congrArg (fun f => f.args) hg'
    rcases hi with rfl | rfl
    · simp [H,grant] at hrel
    · rfl
  | appRule _ _ _ _ _ _ _ _ hv =>
    exact False.elim (ext_int_disjoint _ he hv.1)

-- Generic replay of a visibility proof for a fixed reader.
-- Only the branches witnessing that reader's visibility are replayed;
-- at the new instance every leaf is visible to every schema peer.
theorem replay_reader {σ' : DSchema} {app : List DRule}
    {K L : GroundFact → Prop} (reader : Nat) (hvSchema : ValidSchema σ')
    (hleaf : ∀ f, ValidExtFact σ' f → K f →
      HasVis σ' policy app K f reader →
      ∀ q ∈ σ'.peers, HasVis σ' policy app L f q)
    {f : GroundFact} (hf : HasVis σ' policy app K f reader) :
    ∀ q ∈ σ'.peers, HasVis σ' policy app L f q := by
  apply HasVis.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun f p _ => p = reader →
      ∀ q ∈ σ'.peers, HasVis σ' policy app L f q) (t := hf)
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro f hx hi he q hq
    apply hleaf f hx hi _ q hq
    rw [← he]
    exact HasVis.ownExt hx hi
  · intro f p hx hi hp hgrant _ he q hq
    apply hleaf f hx hi _ q hq
    rw [← he]
    exact HasVis.aclExt p hx hi hp hgrant
  · intro r ν pid p hm _ hpid _ _ hvalid _ ih he q hq
    have hp : pid ∈ σ'.peers := (hvSchema.1 _ hvalid.2).1
    refine HasVis.appRule ν pid q hm hq hpid ?_ ?_ hvalid
    · intro b hb
      exact ih b hb he pid hp
    · intro b hb
      exact ih b hb he q hq
  · rfl

theorem E_visible_all {σ' : DSchema} {app : List DRule}
    (hs : SchemaExtends schema σ') (hb : HasVis σ' policy app J B 0) :
    ∀ q ∈ σ'.peers, HasVis σ' policy app J E q := by
  intro q hq
  rcases (peer_in hs q).mp hq with rfl | rfl
  · exact HasVis.ownExt (ext_lift hs extE) (Or.inr rfl)
  · exact HasVis.aclExt 1 (ext_lift hs extE) (Or.inr rfl) hq (grant_of_B hs hb)

theorem replay_A {σ' : DSchema} {app : List DRule}
    (hs : SchemaExtends schema σ') (hb : HasVis σ' policy app J B 0)
    (ha : HasVis σ' policy app I A 1) : HasVis σ' policy app J A 1 := by
  apply replay_reader 1 hs.2.1 ?_ ha 1 ((peer_in hs 1).mpr (Or.inr rfl))
  intro f hv _ hf q hq
  have he := visible_input_is_E hf hv.1
  subst f
  exact E_visible_all hs hb q hq

theorem ext_of_derives {σ' : DSchema} {app : List DRule} {K : GroundFact → Prop}
    {f : GroundFact} (hf : Derives σ' app K f) (he : isExtVal f.rel) : K f := by
  cases hf with
  | base _ hi => exact hi
  | step _ _ _ _ _ hv => exact False.elim (ext_int_disjoint _ he hv.1)

theorem H_of_goal_A_aux {K : GroundFact → Prop} {f : GroundFact}
    (hf : Derives schema goal K f) (he : f = A) : K H := by
  cases hf with
  | base hv _ => simp [he,ValidExtFact,A,isExtVal] at hv
  | step ν pid hm _ hb _ =>
    simp [goal] at hm
    rcases hm with rfl | rfl | rfl
    · simp [rBH,mkRule,A,evalTerm] at he
    · simp [rBS,mkRule,A,evalTerm] at he
    · have hh : Derives schema goal K H :=
        hb ⟨.extRel 0,[]⟩ (by simp [rAHE,mkRule])
      exact ext_of_derives hh trivial

theorem J_not_H : ¬ J H := by simp [J,H,S,E]
theorem J_not_A : ¬ GoalSem schema goal J A := by
  intro h
  exact J_not_H (H_of_goal_A_aux h.2 rfl)

-- Strong result: no under-approximation can dominate both safe simulations.
theorem no_common_upper_bound
    (σ' : DSchema) (app : List DRule)
    (hs : SchemaExtends schema σ')
    (hsafe : UnderApproxGoal schema σ' policy app goal)
    (hA : ACSem schema σ' policy app I A)
    (hB : ACSem schema σ' policy app J B) : False := by
  have hAv : HasVis σ' policy app I A 1 := vis_of_int_sem hA
  have hBv : HasVis σ' policy app J B 0 := vis_of_int_sem hB
  have hA' := replay_A hs hBv hAv
  have hsem : ACSem schema σ' policy app J A :=
    ⟨intA,DerivesACFact.localVis (int_lift hs intA) hA'⟩
  exact J_not_A (hsafe J J_ok A hsem)

theorem no_maximum : ¬ DB1080_MaxSimulationExists := by
  intro h
  obtain ⟨σ',app,hs,_,hsafe,hmax⟩ := h schema policy goal schema_ok policy_ok goal_ok
  exact no_common_upper_bound σ' app hs hsafe
    (hmax schema simH self_ext simH_ok safeH I I_ok A A_H_sem)
    (hmax schema simS self_ext simS_ok safeS J J_ok B B_S_sem)

end Counterexample
end DriveCurated.Batch263.DB1080

theorem BR.solution : ¬ DriveCurated.Batch263.DB1080.DB1080_MaxSimulationExists :=
  DriveCurated.Batch263.DB1080.Counterexample.no_maximum
