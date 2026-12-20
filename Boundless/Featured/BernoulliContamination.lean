import Std

namespace BernoulliContamination

def Bias (p : Rat) : Prop := 0 ≤ p ∧ p ≤ 1

def Compatible (e q p : Rat) : Prop :=
  Bias p ∧ ∃ c, Bias c ∧ q = (1 - e) * p + e * c

def DiameterUpper (e d : Rat) : Prop :=
  ∀ q p p', Compatible e q p → Compatible e q p' → p' - p ≤ d

def DiameterWitness (e d : Rat) : Prop :=
  ∃ q p p', Compatible e q p ∧ Compatible e q p' ∧ p' - p = d

def SharpDiameter : Prop :=
  ∀ e : Rat, 0 ≤ e → 2 * e < 1 →
    let d := e / (1 - e)
    DiameterUpper e d ∧ DiameterWitness e d

end BernoulliContamination
