import Boundless.Problems.Curated.StrictFactorBoundM2zRelatingLyndonRunsAnd
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic

-- === Certify.lean ===
namespace BR.Lyndon
open DriveCurated.Batch270.DB1102

/-- A finite Boolean check of the exact catalogue's unrestricted suffix
quantifier, using only the indices that are proper nonempty suffixes. -/
def wordCheck (w:List Nat):Bool:=
  decide (1≤w.length) &&
    (List.range w.length).all (fun i=> (i==0) || lexLt w (w.drop i))

theorem wordCheck_sound (w:List Nat) (h:wordCheck w=true):IsLyndonWord w:=by
  obtain ⟨h0,h1⟩:=Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true h0,?_⟩
  intro i hi hlt
  have H:((i==0)||lexLt w (w.drop i))=true:=
    (List.all_eq_true.mp h1) i (List.mem_range.mpr hlt)
  have hne:i≠0:=by omega
  simpa [hne] using H

def runsCheck (R:List (List Nat×Nat)):Bool:=
  R.all (fun r=>wordCheck r.1 && decide (1≤r.2))

theorem runsCheck_sound (R:List (List Nat×Nat)) (h:runsCheck R=true):
    ∀ r∈R,IsLyndonWord r.1∧1≤r.2:=by
  intro r hr
  obtain ⟨hw,he⟩:=Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) r hr)
  exact ⟨wordCheck_sound _ hw,of_decide_eq_true he⟩

/-- Exact finite check for an earlier, possibly overlapping occurrence. -/
def earlierB (s:List Nat) (pos len:Nat):Bool:=
  (List.range pos).any (fun p=>(s.drop p).take len == (s.drop pos).take len)

theorem earlierB_iff (s:List Nat) (pos len:Nat):
    earlierB s pos len=true ↔ HasEarlierOcc s pos len:=by
  unfold earlierB HasEarlierOcc
  rw [List.any_eq_true]
  simp only [List.mem_range,beq_iff_eq]

theorem earlier_mono {s:List Nat} {pos l L:Nat} (h:l≤L)
    (H:HasEarlierOcc s pos L):HasEarlierOcc s pos l:=by
  obtain ⟨p,hp,e⟩:=H
  refine ⟨p,hp,?_⟩
  have e' := congrArg (List.take l) e
  simpa [List.take_take,Nat.min_eq_left h] using e'

/-- It suffices to exclude any earlier copy of length one larger than
the selected phrase. All longer-copy alternatives imply this one by
prefix truncation. -/
def phraseCheck (s:List Nat) (pos:Nat) (f:List Nat):Bool:=
  decide (1≤f.length) && ((s.drop pos).take f.length == f) &&
    (((!(earlierB s pos 1)) && (f.length==1)) ||
    ((earlierB s pos f.length) &&
      ((pos+f.length==s.length) || !(earlierB s pos (f.length+1)))))

theorem phraseCheck_sound (s:List Nat) (pos:Nat) (f:List Nat) (H:phraseCheck s pos f=true):
    f.length≥1 ∧ (s.drop pos).take f.length=f ∧
      ((¬HasEarlierOcc s pos 1 ∧ f.length=1) ∨
      (HasEarlierOcc s pos f.length ∧
       ∀ len:Nat,f.length<len→pos+len≤s.length→¬HasEarlierOcc s pos len)):=by
  unfold phraseCheck at H
  obtain ⟨h01,h⟩:=Bool.and_eq_true_iff.mp H
  obtain ⟨hpos,hword⟩:=Bool.and_eq_true_iff.mp h01
  refine ⟨of_decide_eq_true hpos,beq_iff_eq.mp hword,?_⟩
  rcases Bool.or_eq_true_iff.mp h with h|h
  · obtain ⟨hn,hl⟩:=Bool.and_eq_true_iff.mp h
    refine Or.inl ⟨?_,beq_iff_eq.mp hl⟩
    intro e
    have ht:earlierB s pos 1=true:=(earlierB_iff _ _ _).2 e
    simp [ht] at hn
  · obtain ⟨hc,hm⟩:=Bool.and_eq_true_iff.mp h
    refine Or.inr ⟨(earlierB_iff _ _ _).1 hc,?_⟩
    intro len hlen hfit e
    rcases Bool.or_eq_true_iff.mp hm with hend|hn
    · have he:=beq_iff_eq.mp hend
      omega
    · have hsm:HasEarlierOcc s pos (f.length+1):=earlier_mono (by omega) e
      have ht:earlierB s pos (f.length+1)=true:=(earlierB_iff _ _ _).2 hsm
      simp [ht] at hn

def suffixCheck (s:List Nat) (pos:Nat):List (List Nat)→Bool
  | []=>pos==s.length
  | f::rest=>phraseCheck s pos f && suffixCheck s (pos+f.length) rest

theorem suffixCheck_sound (s:List Nat) (pos:Nat) (z:List (List Nat))
    (h:suffixCheck s pos z=true):IsLZ77Suffix s pos z:=by
  induction z generalizing pos with
  | nil =>exact beq_iff_eq.mp h
  | cons f z ih=>
    obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨h0,hf,hcopy⟩:=phraseCheck_sound s pos f h1
    exact ⟨h0,hf,hcopy,ih _ h2⟩
end BR.Lyndon

-- === Witness.lean ===
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace BR.Lyndon
open DriveCurated.Batch270.DB1102
def W:List Nat:=[1,0,1,0,1,0,0,1,0,1,0,0,1,0,0,0,1,0,1,0,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0]
def R:List (List Nat×Nat):=[([1],1),
  ([0,1],2),
  ([0,0,1,0,1],1),
  ([0,0,1],1),
  ([0,0,0,1,0,1,0,0,1],1),
  ([0,0,0,1,0,1],1),
  ([0,0,0,1,0,0,0,1,0,1],1),
  ([0,0,0,1],1),
  ([0,0,0,0,1,0,1,0,0,0,1],1),
  ([0,0,0,0,1,0,1],1),
  ([0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1],1),
  ([0,0,0,0,1,0,0,0,1],1),
  ([0,0,0,0,1],1),
  ([0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1],1),
  ([0,0,0,0,0,1,0,1],1),
  ([0,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1],1),
  ([0,0,0,0,0,1,0,0,0,0,1,0,0,0,1],1),
  ([0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,1],1),
  ([0,0,0,0,0,1,0,0,0,0,0,1,0,1],1),
  ([0,0,0,0,0,1],1),
  ([0,0,0,0,0,0,1,0,1,0,0,0,0,0,1],1),
  ([0,0,0,0,0,0,1,0,1],1),
  ([0,0,0,0,0,0,0,0,0,1,0,1],1),
  ([0,0,0,0,0,0,0,0,0,1],1),
  ([0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1],1),
  ([0,0,0,0,0,0,0,0,0,0,1,0,1],1),
  ([0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1],1),
  ([0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1],1),
  ([0,0,0,0,0,0,0,0,0,0,1],1),
  ([0],1)]
def Z:List (List Nat):=[[1],
  [0],
  [1,0,1,0],
  [0,1,0,1,0,0,1,0],
  [0,0,1,0,1,0,0,1,0,0,0,1,0,1,0,0],
  [0,1,0,0,0,1,0,1,0,0,0,1,0,0,0],
  [0,1,0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,0],
  [0,1,0,0,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0],
  [0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0],
  [0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0],
  [0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0],
  [0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0,0],
  [0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0],
  [0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0]]

theorem runs_exact : IsLyndonRunFactorization W R:=by
  refine ⟨by decide,?_ ,by decide⟩
  exact runsCheck_sound R (by decide)

theorem lz_exact : IsOverlappingLZ77 W Z:=by
  refine ⟨by decide,?_⟩
  exact suffixCheck_sound W 0 Z (by decide)

theorem counts : W.length=387 ∧ R.length=30 ∧ Z.length=15:=by decide

theorem solution : ¬ DB1102_LyndonRunsLtTwiceOverlappingLZ77:=by
  intro h
  obtain ⟨hw,hr,hz⟩:=counts
  have he:=h W R Z (by omega) runs_exact lz_exact
  omega

end BR.Lyndon

theorem BR.solution : ¬ DriveCurated.Batch270.DB1102.DB1102_LyndonRunsLtTwiceOverlappingLZ77 :=
  BR.Lyndon.solution
