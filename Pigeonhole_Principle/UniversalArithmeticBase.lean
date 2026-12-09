module

public import Pigeonhole_Principle.SigmaOneRealizers
public import Pigeonhole_Principle.RecursiveGraphFormulas
public import Pigeonhole_Principle.UniversalArithmeticFormulas

@[expose] public section

namespace Pigeonhole_Principle

noncomputable def universalSigmaOneFormula : UniversalSigmaFormula 1 where
  formula := universalCodeGraphFormula.substVars ![.var 0, .var 1, .zero]
  isSigma := universalCodeGraphFormula_isSigma.substVars _
  universal φ hφ := by
    obtain ⟨c, hc⟩ := exists_sigmaOne_code φ hφ
    refine ⟨Encodable.encode c, fun x ↦ ?_⟩
    change (universalCodeGraphFormula.substVars _).Holds _ (emptySetAssignment ℕ) ↔ _
    rw [L2Formula.holds_substVars]
    have hv : (fun j : Fin 3 ↦
        (![L2Term.var 0, L2Term.var 1, L2Term.zero] j).eval
          ![Encodable.encode c, x]) = ![Encodable.encode c, x, 0] := by
      ext j
      fin_cases j <;> rfl
    rw [hv]
    exact (universalCodeGraphFormula_code_iff c x 0).trans (hc x)

theorem exists_universalPiFormula (n : ℕ) (hn : 0 < n) :
    Nonempty (UniversalPiFormula n) :=
  exists_universalPiFormula_of_base universalSigmaOneFormula n hn

theorem exists_universalSigmaFormula (n : ℕ) (hn : 0 < n) :
    Nonempty (UniversalSigmaFormula n) :=
  exists_universalSigmaFormula_of_base universalSigmaOneFormula n hn

end Pigeonhole_Principle
