module

public import Pigeonhole_Principle.OrdinaryFirstOrderTheoryTransfer
public import Pigeonhole_Principle.FoundationSeparatorAxiomatization

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryHenkinBridge

open FFL FFL.FirstOrder OrdinaryRelative

private theorem ordinaryBase_isOrdinary {φ : SecondOrderProof.Formula 0 0}
    (hφ : φ ∈ OrdinaryBaseTheory) : SecondOrderIsOrdinary φ := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  exact ordinaryArithmeticTheory_isOrdinary hψ

theorem ordinaryBase_proves_translatedISigma :
    CalculusProvesTheory OrdinaryBaseTheory
      (ordinaryFirstOrderTheory.{0} (FirstOrderProof.ISigmaTheory 1)) := by
  apply calculusProvesTheory_of_semantic (fun _ h ↦ h)
    (fun _ h ↦ ordinaryBase_isOrdinary h)
    (fun _ h ↦ ordinaryFirstOrderTheory_isOrdinary h)
  intro M _ 𝒮 hI _
  exact (models_ordinaryFirstOrderTheory_iff hI _ 𝒮).mpr
    ((FirstOrderProof.modelsISigmaTheory_iff 1 M).mpr hI)

theorem translatedISigma_proves_ordinaryBase :
    CalculusProvesTheory (ordinaryFirstOrderTheory.{0} (FirstOrderProof.ISigmaTheory 1))
      OrdinaryBaseTheory := by
  apply calculusProvesTheory_of_semantic (ordinaryBaseTheory_subset_firstOrder _)
    (fun _ h ↦ ordinaryFirstOrderTheory_isOrdinary h)
    (fun _ h ↦ ordinaryBase_isOrdinary h)
  intro M _ 𝒮 _ hM φ hφ
  exact hM φ (Or.inl hφ)

theorem ordinary_isigma_base_conservative :
    (translatedTheory OrdinaryBaseTheory).theory =
      (translatedTheory (ordinaryFirstOrderTheory.{0} (FirstOrderProof.ISigmaTheory 1))).theory :=
  deductiveClosure_eq_of_mutual ordinaryBase_proves_translatedISigma translatedISigma_proves_ordinaryBase

noncomputable def GammaBaseTheory : SecondOrderProof.Theory :=
  ordinaryFirstOrderTheory.{0} FirstOrderProof.MultitapeGammaBaseTheory.{0}

noncomputable def GPHPBaseTheory : SecondOrderProof.Theory :=
  ordinaryFirstOrderTheory.{0} FirstOrderProof.GPHPBaseTheory.{0}

noncomputable def SeparatorBaseTheory : SecondOrderProof.Theory :=
  ordinaryFirstOrderTheory.{0} FirstOrderProof.SeparatorBaseTheory

noncomputable def FiniteSeparatorBaseTheory : SecondOrderProof.Theory :=
  ordinaryFirstOrderTheory.{0} FirstOrderProof.FiniteSeparatorBaseTheory.{0}

theorem gammaTheory_proves_gphpTheory : CalculusProvesTheory GammaBaseTheory GPHPBaseTheory :=
  transfer_calculusProvesTheory FoundationBridge.multitapeGamma_proves_gphpTheory

theorem gphpTheory_proves_gammaTheory : CalculusProvesTheory GPHPBaseTheory GammaBaseTheory :=
  transfer_calculusProvesTheory FoundationBridge.gphpTheory_proves_multitapeGamma

theorem gamma_theory_closure_eq_generalizedPigeonhole :
    (translatedTheory GammaBaseTheory).theory = (translatedTheory GPHPBaseTheory).theory :=
  deductiveClosure_eq_of_mutual gammaTheory_proves_gphpTheory gphpTheory_proves_gammaTheory

theorem gamma_provable_iff_generalizedPigeonhole_provable (φ : SecondOrderProof.Formula 0 0) :
    CalculusProvable GammaBaseTheory φ ↔ CalculusProvable GPHPBaseTheory φ :=
  Set.ext_iff.mp gamma_theory_closure_eq_generalizedPigeonhole (translateSentence φ)

theorem finiteSeparator_proves_separatorScheme :
    CalculusProvesTheory FiniteSeparatorBaseTheory SeparatorBaseTheory :=
  transfer_calculusProvesTheory FoundationBridge.finiteSeparator_proves_separatorScheme

theorem separatorScheme_proves_finiteSeparator :
    CalculusProvesTheory SeparatorBaseTheory FiniteSeparatorBaseTheory :=
  transfer_calculusProvesTheory FoundationBridge.separatorScheme_proves_finiteSeparator

/-- Over IΣ₁, the scheme excluding Σ₂ families of partial injections [0, 2^(2j+1)) → [0, 2^j)
that are total for cofinally many j is equivalent to a single instance. -/
theorem universal_separator_theory_closure_eq_separator_theory :
    (translatedTheory FiniteSeparatorBaseTheory).theory =
      (translatedTheory SeparatorBaseTheory).theory :=
  deductiveClosure_eq_of_mutual finiteSeparator_proves_separatorScheme
    separatorScheme_proves_finiteSeparator

theorem universal_separator_provable_iff_separator_theory_provable (φ : SecondOrderProof.Formula 0 0) :
    CalculusProvable FiniteSeparatorBaseTheory φ ↔ CalculusProvable SeparatorBaseTheory φ :=
  Set.ext_iff.mp universal_separator_theory_closure_eq_separator_theory (translateSentence φ)

/-- The scheme excluding cofinally total Σ₂ families of partial injections implies the Σ₂
cardinality principle over IΣ₁. -/
theorem separator_theory_proves_cardinality :
    CalculusProvesTheory SeparatorBaseTheory
      (ordinaryFirstOrderTheory.{0} (FirstOrderProof.CARDTheory.{0} 2)) :=
  transfer_calculusProvesTheory FoundationBridge.separator_theory_proves_cardinality

theorem finiteSeparator_proves_cardinality :
    CalculusProvesTheory FiniteSeparatorBaseTheory
      (ordinaryFirstOrderTheory.{0} (FirstOrderProof.CARDTheory.{0} 2)) :=
  transfer_calculusProvesTheory FoundationBridge.finiteSeparator_proves_cardinality

end Pigeonhole_Principle.OrdinaryHenkinBridge
