import Boundless.Problems.Curated.HypercubeInscribedSquare
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace Boundless.Problems.Curated.HypercubeInscribedSquare
namespace Counterexample
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def order : Nat := 261403049739188114038891062878787143740414988314826034241640865072491791197424022163125068906398948273227768911289651691393305051657499616032791447137642951868749088419680593731978670600406429154072482248160993458936875387606986295068969082968333337819554948724379838671329468173144779159417103083893749569709695155743507041302317479842190783967742467506634730196020132839661706168406931936614663467004157859862992242535087813297160513998656403251478642040435676502149148695288678380089486811459729465103762109003223801946850800384962011895183339522950382866919360236742807162299104378442188965721173482045136503040
def inverse : Nat := 9885694149831107691450670256313685755811675464180503284828777850771751849465245810526238193939445687349680398397900291987927080597272369557237180834446558368677499158982640746815072552285933782101152007814154472483795646317315717393946482729811727262329542459327021986748555386089502606482443856395977516289516993606384900365138631880772875179740692317215043805811375139842324898946011140930991870437853641996823855903205245968945371719490687559548390752701984783969748657568390373028535261404746534118243421114402686436757389262755414315363496348588401795555228384392928297033824601350128148349324914533712862839040
def masks : Nat := 381216385904343878493267249429951868315763586526932745354039668595362356171253129960611470002588058484716618714898507994370802479866976550417914883504166406878258757278737506511749325278324381990601772246664975238389249861874290908582408773982010861140921346779977178448890155744779838869485578385593395532127371334326662095350648155500010682545646025316871669275773459442660042697190960477234151516800021358081781757231296778139678698718289840631879961911923498900090738143438192690839568611333763443846796351966894881867318799173369401960918770037811295619634360878595791117777804199195000549012272784066468776195

def dirs : Nat := 128216572261624315635541036842086697660589557869644270288321777890146224559206683826450021495585387145791889069816672132979079086429116408949347193267417507018732930778709315643327020686837984149548746055221928165581494271833401213225243424276381439724439180210913047935683896587640240994074713227844752319710997157373385196229593492042090380855091982692107747327406220506154772623143455381469013521257766147327723684941931487386673994445714180115160614702305461052132949343893105840293576274649517338477951977138132004625011504047516456399525859512143988975833207626723899455096728983544373059019749548067203121920

def lookup (table i : Nat) : Nat := (table >>> (8*i)) % 256

def direction (k : ZMod (2^8)) : Fin 8 := ⟨lookup dirs (show Fin 256 from k).val % 8, by omega⟩

def code (k : ZMod (2^8)) : Fin 256 := ⟨lookup order (show Fin 256 from k).val % 256, by omega⟩
def inv (v : Fin 256) : Fin 256 := ⟨lookup inverse v.val % 256, by omega⟩
def enc (v : Fin 256) : Fin 8 → ZMod 2 := fun i => if v.val.testBit i.val then 1 else 0
def cycle (k : ZMod (2^8)) : Fin 8 → ZMod 2 := enc (code k)
def back (v : Fin 8 → ZMod 2) : Nat :=
    (List.finRange 8).foldl (fun x i => x + (v i).val * 2^i.val) 0
def used (v : Fin 256) (i : Fin 8) : Bool := (lookup masks v.val).testBit i.val
def toggle (v : Fin 256) (i : Fin 8) : Fin 256 :=
  ⟨(v.val ^^^ (2^i.val)) % 256, by omega⟩

#time theorem decodeBack : ∀ x : Fin 256, back (enc x) = x.val := by decide +kernel
#time theorem inverseCheck : ∀ k : Fin 256, inv (code k) = k := by decide +kernel
theorem enc_inj : Function.Injective enc := by
  intro x y h
  apply Fin.ext
  simpa only [decodeBack] using congrArg back h

theorem enc_surj : Function.Surjective enc := by
  exact ((Fintype.bijective_iff_injective_and_card enc).2 ⟨enc_inj, by simp⟩).2

theorem cycle_inj : Function.Injective cycle := by
  intro k l h
  have h' := congrArg inv (enc_inj h)
  exact (inverseCheck (show Fin 256 from k)).symm.trans (h'.trans (inverseCheck (show Fin 256 from l)))

#time theorem adjCheck : ∀ k : ZMod (2^8), Adjacent (cycle k) (cycle (k+1)) := by
  change ∀ k : Fin 256, (Finset.univ.filter fun i => cycle k i ≠ cycle (k+(1 : Fin 256)) i).card = 1
  decide +kernel

theorem ham : IsHamCycle cycle := by
  refine ⟨⟨cycle_inj, ?_⟩, adjCheck⟩
  exact ((Fintype.bijective_iff_injective_and_card cycle).2 ⟨cycle_inj, by simp⟩).2

theorem toggleCheck (x : Fin 256) (j : Fin 8) :
    enc (toggle x j) = enc x + unit 8 j := by
  funext i
  simp only [enc, toggle, Pi.add_apply]
  change (if ((x.val ^^^ (2^j.val)) % (2^8)).testBit i.val then (1 : ZMod 2) else 0) =
    (if x.val.testBit i.val then 1 else 0) + unit 8 j i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  have hi : i.val < 8 := i.isLt
  simp only [hi, decide_true, Bool.true_and]
  by_cases e : j = i
  · subst j
    simp only [unit, Pi.single_eq_same, decide_true]
    cases x.val.testBit i.val <;> decide
  · have hn : j.val ≠ i.val := fun h => e (Fin.ext h)
    simp [hn, unit, Pi.single_eq_of_ne (Ne.symm e)]

def nextZ (k : Fin 256) : ZMod (2^8) :=
  (show ZMod (2^8) from k) + (1 : ZMod (2^8))

#time theorem stepForward : ∀ k : Fin 256,
    code (nextZ k) = toggle (code k) (direction k) := by
  decide +kernel
theorem toggleTwice (x : Fin 256) (i : Fin 8) : toggle (toggle x i) i = x := by
  apply enc_inj
  rw [toggleCheck, toggleCheck, add_assoc]
  have hz : unit 8 i + unit 8 i = 0 := by
    funext j
    change unit 8 i j + unit 8 i j = 0
    by_cases hij : i = j
    · subst j
      simp only [unit, Pi.single_eq_same]
      decide
    · simp [unit, Pi.single_eq_of_ne (Ne.symm hij)]
  rw [hz, add_zero]

theorem stepBackward (k : Fin 256) :
    code k = toggle (code (nextZ k)) (direction k) := by
  calc
    _ = toggle (toggle (code k) (direction k)) (direction k) := (toggleTwice _ _).symm
    _ = _ := congrArg (fun v => toggle v (direction k)) (stepForward k).symm
#time theorem stepMaskA : ∀ k : Fin 256, used (code k) (direction k) = true := by
  decide +kernel
#time theorem stepMaskB : ∀ k : Fin 256, used (code (nextZ k)) (direction k) = true := by
  decide +kernel

theorem unit_inj : Function.Injective (unit 8) := by
  intro i j h
  by_contra hij
  have e := congrFun h i
  simp [unit, Pi.single_eq_of_ne hij] at e

theorem directionCheck (k : ZMod (2^8)) (i : Fin 8) :
    (cycle (k+1) = cycle k + unit 8 i → used (code k) i = true) ∧
    (cycle k = cycle (k+1) + unit 8 i → used (code (k+1)) i = true) := by
  have hF : code (k+1) = toggle (code k) (direction k) := stepForward (show Fin 256 from k)
  have hB : code k = toggle (code (k+1)) (direction k) := stepBackward (show Fin 256 from k)
  constructor
  · intro e
    have e' : cycle (k+1) = cycle k + unit 8 (direction k) := by
      change enc (code (k+1)) = enc (code k) + unit 8 (direction k)
      calc
        _ = enc (toggle (code k) (direction k)) := congrArg enc hF
        _ = _ := toggleCheck _ _
    have hi : direction k = i := unit_inj (add_left_cancel (e'.symm.trans e))
    rw [← hi]
    exact stepMaskA (show Fin 256 from k)
  · intro e
    have e' : cycle k = cycle (k+1) + unit 8 (direction k) := by
      change enc (code k) = enc (code (k+1)) + unit 8 (direction k)
      calc
        _ = enc (toggle (code (k+1)) (direction k)) := congrArg enc hB
        _ = _ := toggleCheck _ _
    have hi : direction k = i := unit_inj (add_left_cancel (e'.symm.trans e))
    rw [← hi]
    exact stepMaskB (show Fin 256 from k)

#time theorem noOppFast : ∀ x : Fin 256, ∀ j : Fin 8,
    ((lookup masks x.val &&& lookup masks (toggle x j).val) &&& ((2^8-1) ^^^ (2^j.val))) = 0 := by
  decide +kernel

theorem noOpp (x : Fin 256) (i j : Fin 8) (hij : i ≠ j) :
    ¬ (used x i = true ∧ used (toggle x j) i = true) := by
  intro ⟨h1,h2⟩
  have H := congrArg (fun z : Nat => z.testBit i.val) (noOppFast x j)
  have hi : i.val < 8 := i.isLt
  have hn : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
  unfold used at h1 h2
  simp [Nat.testBit_and, Nat.testBit_xor, hn, h1, h2] at H
  have htrue : (255 : Nat).testBit i.val = true := by
    change (2^8-1).testBit i.val = true
    rw [Nat.testBit_two_pow_sub_one]
    simp [hi]
  exact Bool.noConfusion (htrue.symm.trans H)

theorem edge_used (x : Fin 256) (i : Fin 8)
    (h : IsEdgeOf cycle (enc x) (enc x + unit 8 i)) : used x i = true := by
  obtain ⟨k, h | h⟩ := h
  · have hx : code k = x := enc_inj h.1
    have hit := (directionCheck k i).1 (by rw [h.1, h.2])
    simpa only [hx] using hit
  · have hx : code (k+1) = x := enc_inj h.2
    have hit := (directionCheck k i).2 (by rw [h.1, h.2])
    simpa only [hx] using hit

theorem refutes_original : ¬ Goal := by
  intro H
  obtain ⟨a,i,j,hij,e1,e2⟩ := H 8 (by decide) cycle ham
  obtain ⟨x,rfl⟩ := enc_surj a
  have e2' : IsEdgeOf cycle (enc (toggle x j)) (enc (toggle x j) + unit 8 i) := by
    rw [toggleCheck x j, add_right_comm]
    exact e2
  exact noOpp x i j hij ⟨edge_used x i e1, edge_used (toggle x j) i e2'⟩

end Counterexample
end Boundless.Problems.Curated.HypercubeInscribedSquare

theorem BR.solution : ¬ Boundless.Problems.Curated.HypercubeInscribedSquare.Goal :=
  Boundless.Problems.Curated.HypercubeInscribedSquare.Counterexample.refutes_original
