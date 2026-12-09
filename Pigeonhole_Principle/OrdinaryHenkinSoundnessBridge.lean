module

public import Pigeonhole_Principle.OrdinaryHenkinCompletenessBridge
public import Pigeonhole_Principle.OrdinaryHenkinCanonicalModels

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryHenkinBridge

open FFL FFL.FirstOrder OrdinaryRelative

universe u

attribute [local instance] canonicalInterpretation

theorem canonical_models_translatedTheory {M : Type u} [ExpArith M]
    (T : SecondOrderProof.Theory) (hordinary : ∀ φ ∈ T, SecondOrderIsOrdinary φ)
    (𝒮 : Set (Set M)) :
    (CanonicalCarrier M 𝒮)↓[language] ⊧* translatedTheory T ↔
      SecondOrderProof.ModelsTheory T M 𝒮 := by
  constructor
  · intro h φ hφ
    exact (canonical_models_translateSentence 𝒮 φ (hordinary φ hφ)).mp
      (h.models_set (Or.inl (Or.inl ⟨φ, hφ, rfl⟩)))
  · intro h
    constructor
    rintro ψ ((⟨φ, hφ, rfl⟩ | hsort) | heq)
    · exact (canonical_models_translateSentence 𝒮 φ (hordinary φ hφ)).mpr (h φ hφ)
    · exact (canonical_models_sortTheory 𝒮).models_set hsort
    · have hEq : (CanonicalCarrier M 𝒮)↓[language] ⊧*
          FFL.FirstOrder.Theory.Eq language := inferInstance
      exact hEq.models_set heq

theorem calculusProvable_sound {T : SecondOrderProof.Theory}
    {φ : SecondOrderProof.Formula 0 0} (h : CalculusProvable T φ)
    (hordinary : ∀ ψ ∈ T, SecondOrderIsOrdinary ψ) (hφ : SecondOrderIsOrdinary φ)
    {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hM : SecondOrderProof.ModelsTheory T M 𝒮) :
    φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 := by
  apply (canonical_models_translateSentence 𝒮 φ hφ).mp
  exact FFL.FirstOrder.Theory.Proof.sound_proposition h
    ((canonical_models_translatedTheory T hordinary 𝒮).mpr hM)

theorem calculusProvable_iff_semantic {T : SecondOrderProof.Theory}
    {φ : SecondOrderProof.Formula 0 0} (hbase : OrdinaryBaseTheory ⊆ T)
    (hordinary : ∀ ψ ∈ T, SecondOrderIsOrdinary ψ) (hφ : SecondOrderIsOrdinary φ) :
    CalculusProvable T φ ↔
      ∀ (M : Type) [ExpArith M] (𝒮 : Set (Set M)), ModelsFirstOrderISigma 1 M →
        SecondOrderProof.ModelsTheory T M 𝒮 →
          φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 :=
  ⟨fun h _ _ _ _ hM ↦ calculusProvable_sound h hordinary hφ hM,
    calculusProvable_of_semantic hbase hordinary hφ⟩

theorem not_calculusProvable_of_countermodel {T : SecondOrderProof.Theory}
    {φ : SecondOrderProof.Formula 0 0}
    (hordinary : ∀ ψ ∈ T, SecondOrderIsOrdinary ψ) (hφ : SecondOrderIsOrdinary φ)
    {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hM : SecondOrderProof.ModelsTheory T M 𝒮)
    (hnot : ¬φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮) : ¬CalculusProvable T φ :=
  fun h ↦ hnot (calculusProvable_sound h hordinary hφ hM)

end Pigeonhole_Principle.OrdinaryHenkinBridge
