module

public import Pigeonhole_Principle.GroundTripleProcessing
public import Pigeonhole_Principle.UniformBoundedDivision
public import Pigeonhole_Principle.UniformBoundedRecursion
public import Pigeonhole_Principle.SkolemRequestCandidates

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

noncomputable def processEncoded (p v χ : M) : ProcessingResult M :=
  processRequest p (rowAt v 0) (rowAt v 1) (rowAt v 2)
    (rowAt v 3) (rowAt v 4) (rowAt v 5) χ

noncomputable def scanIndex (p j : M) : M := modM j (parameterE0 p)
noncomputable def scanTime (p j : M) : M := divM j (parameterE0 p)

noncomputable def stepColor (p Q j χ : M) : M := by
  classical
  exact if RequestTrigger Q (scanIndex p j) (scanTime p j) then
    (processEncoded p (mUnpair1 (scanTime p j)) χ).color3 else χ

namespace Syntax

noncomputable def requestTrigger : UniformBoundedPredicate.{u} 3 :=
  (UniformBoundedPredicate.eq (.bit (.var 0) ((UniformBoundedFunction.var 1).pair (.var 2))) (.const 1)).and
    (((UniformBoundedPredicate.eq (.bit (.var 0) ((UniformBoundedFunction.var 1).pair (.var 3)))
      (.const 1)).not).allBound (.var 2))

theorem eval_requestTrigger (v : Fin 3 → M) :
    requestTrigger.{u}.eval v ↔ RequestTrigger (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [requestTrigger, RequestTrigger]

noncomputable def encodedProcessor : UniformBoundedFunction.{u} 3 :=
  processRequest.comp ![.var 0, .rowAt (.var 1) (.const 0),
    .rowAt (.var 1) (.const 1), .rowAt (.var 1) (.const 2),
    .rowAt (.var 1) (.const 3), .rowAt (.var 1) (.const 4),
    .rowAt (.var 1) (.const 5), .var 2]

theorem eval_encodedProcessor (v : Fin 3 → M) :
    encodedProcessor.{u}.eval v =
      mPair (processEncoded (v 0) (v 1) (v 2)).color3
        (mPair (processEncoded (v 0) (v 1) (v 2)).image1
          (mPair (processEncoded (v 0) (v 1) (v 2)).image2
            (processEncoded (v 0) (v 1) (v 2)).image3)) := by
  simp [encodedProcessor, processEncoded, processRequestCode]

noncomputable def runStep : UniformBoundedFunction.{u} 5 :=
  let e : UniformBoundedFunction.{u} 5 := (UniformBoundedFunction.var 0).unpairLeft.unpairRight
  let j : UniformBoundedFunction.{u} 5 := .var 3
  let t := j.divM e
  let trigger := requestTrigger.comp ![.var 2, j.modM e, t]
  .ite trigger (encodedProcessor.comp ![.var 0, t.unpairLeft, .var 4]).unpairLeft (.var 4)

theorem eval_runStep (hI0 : ModelsISigma 0 M ∅) (v : Fin 5 → M) :
    runStep.{u}.eval v = stepColor (v 0) (v 2) (v 3) (v 4) := by
  classical
  simp [runStep, eval_requestTrigger, eval_encodedProcessor,
    UniformBoundedFunction.eval_modM hI0, mUnpair1_mPair hI0,
    stepColor, scanIndex, scanTime, parameterE0, parameterA]
  rfl

end Syntax

theorem processEncoded_bound (hI0 : ModelsISigma 0 M ∅) (p v χ : M) :
    (processEncoded p v χ).color3 < exp2 (2 * tripleIndexBound (parameterE p)) :=
  phaseColor_bound hI0 _ _ _ _ _ _ _ _ _

theorem stepColor_bound (hI0 : ModelsISigma 0 M ∅) (p Q j χ : M)
    (hχ : χ < exp2 (2 * tripleIndexBound (parameterE p))) :
    stepColor p Q j χ < exp2 (2 * tripleIndexBound (parameterE p)) := by
  classical
  unfold stepColor
  split_ifs
  · exact processEncoded_bound hI0 _ _ _
  · exact hχ

theorem stepColor_extends (hI0 : ModelsISigma 0 M ∅) (p Q j χ : M) :
    Extends (parameterE p) χ (stepColor p Q j χ) := by
  classical
  unfold stepColor
  split_ifs
  · exact processRequest_extends hI0 _ _ _ _ _ _ _ _
  · exact Extends.refl _ _

theorem stepColor_isColoring (hI0 : ModelsISigma 0 M ∅) {p Q j χ : M}
    (hχ : IsColoring (parameterE p) χ) : IsColoring (parameterE p) (stepColor p Q j χ) := by
  classical
  unfold stepColor
  split_ifs
  · exact (processRequest_isColoring hI0 hχ).2.2
  · exact hχ

end Pigeonhole_Principle.GroundTriples
