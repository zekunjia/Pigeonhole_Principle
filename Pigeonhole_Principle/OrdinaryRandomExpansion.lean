module

public import Pigeonhole_Principle.OrdinarySecondOrderTranslation
public import Pigeonhole_Principle.OracleMultitapeExpansion

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryArithmetic

open FFL FirstOrder Arithmetic
open scoped FFL.FirstOrder.Arithmetic

universe u

variable {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

attribute [local instance] expansion

theorem exists_ordinary_randomness_expansion_of_amenable_random {R : Set M} (hR : BinaryString.Amenable R)
    (hr : OracleMultitape.SourceRandom R ∅) :
    ∃ S : Set (Set M),
      SecondOrderProof.ModelsTheory OrdinaryRelative.OrdinaryRCA0RANTheory.{u} M S := by
  have hI : ModelsFirstOrderISigma 1 M := expansion_modelsISigma (by omega)
  obtain ⟨S, hS, hRan⟩ := OracleMultitape.exists_randomness_expansion_of_amenable_random hI hR hr
  exact ⟨S, (OrdinaryRelative.modelsOrdinaryRCA0RANTheory_iff hI S).mpr ⟨hS, hRan⟩⟩

theorem exists_countable_ordinary_randomness_expansion_of_amenable_random [Countable M] {R : Set M}
    (hR : BinaryString.Amenable R) (hr : OracleMultitape.SourceRandom R ∅) :
    ∃ S : Set (Set M), S.Countable ∧
      SecondOrderProof.ModelsTheory OrdinaryRelative.OrdinaryRCA0RANTheory.{u} M S := by
  have hI : ModelsFirstOrderISigma 1 M := expansion_modelsISigma (by omega)
  obtain ⟨S, hSc, hS, hRan⟩ := OracleMultitape.exists_countable_randomness_expansion_of_amenable_random hI hR hr
  exact ⟨S, hSc, (OrdinaryRelative.modelsOrdinaryRCA0RANTheory_iff hI S).mpr ⟨hS, hRan⟩⟩

end Pigeonhole_Principle.OrdinaryArithmetic
