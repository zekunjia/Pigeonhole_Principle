module

public import Pigeonhole_Principle.CountableElementaryHullLogic
public import Pigeonhole_Principle.UniversalGraphSentence
public import Pigeonhole_Principle.SeparatorDefinitions

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace IsFirstOrderElementary

variable {M N : Type u} [ExpArith M] [ExpArith N]
variable {e : N → M} (he : IsFirstOrderElementary e)

include he

theorem sentence_iff (φ : FOFormula 0) :
    FOHolds φ (Fin.elim0 : Fin 0 → N) ↔ FOHolds φ (Fin.elim0 : Fin 0 → M) := by
  have hval : e ∘ (Fin.elim0 : Fin 0 → N) = (Fin.elim0 : Fin 0 → M) := by
    funext i
    exact i.elim0
  simpa only [hval] using he φ (Fin.elim0 : Fin 0 → N)

theorem modelsFirstOrderISigma_down {n : ℕ} (hM : ModelsFirstOrderISigma n M) :
    ModelsFirstOrderISigma n N := by
  intro m φ hφ v hzero hsucc x
  have hm : FOHolds (inductionInstance φ) (e ∘ v) :=
    (holds_inductionInstance_iff φ _).mpr (hM φ hφ _)
  have hn := (he (inductionInstance φ) v).mpr hm
  exact (holds_inductionInstance_iff φ v).mp hn hzero hsucc x

theorem gphp_two_iff (hN : ModelsFirstOrderISigma 1 N)
    (hM : ModelsFirstOrderISigma 1 M) : ModelsGPHP 2 N ↔ ModelsGPHP 2 M :=
  (Randomness.gammaSentence_iff_gphp hN).symm.trans
    ((he.sentence_iff Randomness.gammaSentence.{u}).trans
      (Randomness.gammaSentence_iff_gphp hM))

theorem modelsGPHP_two_down (hM : ModelsFirstOrderISigma 1 M)
    (hG : ModelsGPHP 2 M) : ModelsGPHP 2 N :=
  (he.gphp_two_iff (he.modelsFirstOrderISigma_down hM) hM).mpr hG

theorem sep_iff (φ : FOFormula 4) : Randomness.Sep φ N ↔ Randomness.Sep φ M :=
  (Randomness.SeparatorSyntax.sentence_iff φ).symm.trans
    ((he.sentence_iff (Randomness.SeparatorSyntax.sentence φ)).trans
      (Randomness.SeparatorSyntax.sentence_iff φ))

theorem modelsSeparators_iff :
    Randomness.ModelsSeparators N ↔ Randomness.ModelsSeparators M := by
  constructor
  · intro h φ hφ
    exact (he.sep_iff φ).mp (h φ hφ)
  · intro h φ hφ
    exact (he.sep_iff φ).mpr (h φ hφ)

theorem safe_iff (φ : FOFormula 4) (b : N) :
    Randomness.Safe φ b ↔ Randomness.Safe φ (e b) := by
  have hval : e ∘ ![b] = ![e b] := by
    funext i
    fin_cases i
    rfl
  have h := he (Randomness.SeparatorSyntax.safeFormula φ) ![b]
  rw [hval] at h
  exact (Randomness.SeparatorSyntax.safeFormula_iff φ b).symm.trans
    (h.trans
      (Randomness.SeparatorSyntax.safeFormula_iff φ (e b)))

theorem cofTot_iff (φ : FOFormula 4) (b : N) :
    Randomness.CofTot φ b ↔ Randomness.CofTot φ (e b) := by
  have hval : e ∘ ![b] = ![e b] := by
    funext i
    fin_cases i
    rfl
  have h := he (Randomness.SeparatorSyntax.cofinalTotalFormula φ) ![b]
  rw [hval] at h
  exact (Randomness.SeparatorSyntax.cofinalTotalFormula_iff φ b).symm.trans
    (h.trans
      (Randomness.SeparatorSyntax.cofinalTotalFormula_iff φ (e b)))

end IsFirstOrderElementary

namespace CountableElementaryHull

variable {M : Type u} [ExpArith M] (a : M)

theorem modelsGPHP_two (hI : ModelsFirstOrderISigma 1 M) (hG : ModelsGPHP 2 M) :
    ModelsGPHP 2 (Carrier a) :=
  IsFirstOrderElementary.modelsGPHP_two_down (val_elementary a) hI hG

theorem not_sep (φ : FOFormula 4) (h : ¬ Randomness.Sep φ M) :
    ¬ Randomness.Sep φ (Carrier a) :=
  fun hN ↦ h ((IsFirstOrderElementary.sep_iff (val_elementary a) φ).mp hN)

theorem safe_and_cofTot (φ : FOFormula 4)
    (h : Randomness.Safe φ a ∧ Randomness.CofTot φ a) :
    Randomness.Safe φ (parameter a) ∧ Randomness.CofTot φ (parameter a) :=
  ⟨(IsFirstOrderElementary.safe_iff (val_elementary a) φ (parameter a)).mpr h.1,
    (IsFirstOrderElementary.cofTot_iff (val_elementary a) φ (parameter a)).mpr h.2⟩

end CountableElementaryHull

theorem countable_separator_countermodel_of_model
    {M : Type u} [ExpArith M] (φ : FOFormula 4)
    (hI : ModelsFirstOrderISigma 1 M) (hG : ModelsGPHP 2 M)
    (hS : ¬ Randomness.Sep φ M) :
    ∃ (N : Type u) (arith : ExpArith N),
      let _ := arith
      Countable N ∧ ModelsFirstOrderISigma 1 N ∧
        ModelsGPHP 2 N ∧ ¬ Randomness.Sep φ N := by
  let N := CountableElementaryHull.Carrier (0 : M)
  exact ⟨N, inferInstance, inferInstance,
    CountableElementaryHull.modelsFirstOrderISigma 0 hI,
    CountableElementaryHull.modelsGPHP_two 0 hI hG,
    CountableElementaryHull.not_sep 0 φ hS⟩

end Pigeonhole_Principle
