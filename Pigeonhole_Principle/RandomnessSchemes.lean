module

public import Pigeonhole_Principle.SourceTreeTests

@[expose] public section

namespace Pigeonhole_Principle.Randomness

/-- For each set Z in the model, the model contains a set that is 2-random relative to Z. -/
def ModelsRAN (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ Z ∈ 𝒮, ∃ Y ∈ 𝒮, SourceRandom Y Z

def ModelsCertificateRAN (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ Z ∈ 𝒮, ∃ Y ∈ 𝒮, Rand Y Z

end Pigeonhole_Principle.Randomness
