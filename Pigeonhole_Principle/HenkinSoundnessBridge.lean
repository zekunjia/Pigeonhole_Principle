module

public import Pigeonhole_Principle.HenkinCompletenessBridge
public import Pigeonhole_Principle.HenkinCanonicalModels

@[expose] public section

namespace Pigeonhole_Principle.HenkinBridge

open FFL FFL.FirstOrder

universe u

attribute [local instance] canonicalInterpretation

theorem canonical_models_translatedTheory {M : Type u} [ExpArith M]
    (T : SecondOrderProof.Theory) (𝒮 : Set (Set M)) :
    (CanonicalCarrier M 𝒮)↓[language] ⊧* translatedTheory T ↔
      SecondOrderProof.ModelsTheory T M 𝒮 := by
  constructor
  · intro h φ hφ
    exact (canonical_models_translateSentence 𝒮 φ).mp
      (h.models_set (Or.inl (Or.inl ⟨φ, hφ, rfl⟩)))
  · intro h
    constructor
    rintro ψ ((⟨φ, hφ, rfl⟩ | hsort) | heq)
    · exact (canonical_models_translateSentence 𝒮 φ).mpr (h φ hφ)
    · exact (canonical_models_sortTheory 𝒮).models_set hsort
    · have hEq : (CanonicalCarrier M 𝒮)↓[language] ⊧*
          FFL.FirstOrder.Theory.Eq language := inferInstance
      exact hEq.models_set heq

theorem calculusProvable_sound {T : SecondOrderProof.Theory}
    {φ : SecondOrderProof.Formula 0 0} (h : CalculusProvable T φ)
    {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hM : SecondOrderProof.ModelsTheory T M 𝒮) :
    φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 := by
  apply (canonical_models_translateSentence 𝒮 φ).mp
  exact FFL.FirstOrder.Theory.Proof.sound_proposition h
    ((canonical_models_translatedTheory T 𝒮).mpr hM)

theorem calculusProvable_iff_semantic {T : SecondOrderProof.Theory}
    {φ : SecondOrderProof.Formula 0 0} (hbase : SecondOrderProof.ArithmeticTheory ⊆ T) :
    CalculusProvable T φ ↔
      ∀ (M : Type) [ExpArith M] (𝒮 : Set (Set M)),
        SecondOrderProof.ModelsTheory T M 𝒮 →
          φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 :=
  ⟨fun h _ _ _ hM ↦ calculusProvable_sound h hM, calculusProvable_of_semantic hbase⟩

theorem not_calculusProvable_of_countermodel {T : SecondOrderProof.Theory}
    {φ : SecondOrderProof.Formula 0 0} {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hM : SecondOrderProof.ModelsTheory T M 𝒮)
    (hφ : ¬φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮) : ¬CalculusProvable T φ :=
  fun h ↦ hφ (calculusProvable_sound h hM)

theorem not_calculusProvesTheory_of_countermodel {T V : SecondOrderProof.Theory}
    {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    (hM : SecondOrderProof.ModelsTheory T M 𝒮)
    (hV : ¬SecondOrderProof.ModelsTheory V M 𝒮) : ¬CalculusProvesTheory T V := by
  intro h
  apply hV
  intro φ hφ
  exact calculusProvable_sound (h φ hφ) hM

end Pigeonhole_Principle.HenkinBridge
