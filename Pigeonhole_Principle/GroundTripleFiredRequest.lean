module

public import Pigeonhole_Principle.GroundTripleProcessingAnswers

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

def EncodesRequest (v h L A d₁ d₂ d₃ : M) : Prop :=
  rowAt v 0 = h ∧ rowAt v 1 = L ∧ rowAt v 2 = A ∧
    rowAt v 3 = d₁ ∧ rowAt v 4 = d₂ ∧ rowAt v 5 = d₃

theorem processEncoded_eq {v h L A d₁ d₂ d₃ : M}
    (hv : EncodesRequest v h L A d₁ d₂ d₃) (p χ : M) :
    processEncoded p v χ = processRequest p h L A d₁ d₂ d₃ χ := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5⟩
  simp only [processEncoded, h0, h1, h2, h3, h4, h5]

theorem RunTrace.firing (hI0 : ModelsISigma 0 M ∅) {p T Q c e t : M}
    (hc : RunTrace p T Q c) (he : e < parameterE0 p) (ht : t ≤ T)
    (htr : RequestTrigger Q e t) :
    seqAt (runWidth p) c (parameterE0 p * t + e + 1) =
      (processEncoded p (mUnpair1 t) (seqAt (runWidth p) c (parameterE0 p * t + e))).color3 := by
  rw [hc.2.2 _ (scanPosition_lt he ht)]
  classical
  have hs := scan_at hI0 he (t := t)
  simp only [stepColor, hs.1, hs.2, ite_eq_left htr]

theorem RunTrace.firing_extends (hI0 : ModelsISigma 0 M ∅) {p T Q c e t : M}
    (hc : RunTrace p T Q c) (he : e < parameterE0 p) (ht : t ≤ T)
    (htr : RequestTrigger Q e t) :
    Extends (parameterE p)
      (processEncoded p (mUnpair1 t) (seqAt (runWidth p) c (parameterE0 p * t + e))).color3
      (seqAt (runWidth p) c (runLength p T)) := by
  rw [← hc.firing hI0 he ht htr]
  exact hc.extends hI0 (add_one_le_iff.mpr (scanPosition_lt he ht)) le_rfl

theorem fired_request_answers (hI1 : ModelsFirstOrderISigma 1 M)
    (h : ℕ) (p T Q L l A d₁ d₂ d₃ v e t : M)
    (he₀ : ∀ m : ℕ, (m : M) < parameterE0 p)
    (hRamsey : ramseyBound 3 (parameterE0 p + 1) (3 * parameterE0 p) ≤ parameterC p)
    (hwidth : RobustWidths hI1 (4 * parameterE0 p) (h : M) L l)
    (hd₁ : ∀ j < (h : M), rowAt d₁ j = towerM hI1 (3 * parameterE0 p) (rowAt l j))
    (hd₂ : ∀ j < (h : M), rowAt d₂ j = towerM hI1 (2 * parameterE0 p) (rowAt l j))
    (hd₃ : ∀ j < (h : M), rowAt d₃ j = towerM hI1 (parameterE0 p) (rowAt l j))
    (hv : EncodesRequest v (h : M) L A d₁ d₂ d₃)
    (he : e < parameterE0 p) (ht : t ≤ T) (htr : RequestTrigger Q e t)
    (htv : mUnpair1 t = v) :
    ∃ W, Selection (h : M) L W l ∧
      ∀ π, SelectedPairProduct (h : M) L W π → AnswersQuery p (runColor p T Q) (rowAt A π) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  let c := traceCode p T Q
  let j := parameterE0 p * t + e
  let χ := seqAt (runWidth p) c j
  let R := processRequest p (h : M) L A d₁ d₂ d₃ χ
  have hc : RunTrace p T Q c := traceCode_spec hI0 _ _ _
  have hχ : IsColoring (parameterE p) χ := hc.isColoring hI0 _ (scanPosition_lt he ht).le
  have hthin := processRequest_thin_success hI1 h p L l A d₁ d₂ d₃ χ he₀
    (he₀ (12 * h)).le (he₀ (3 * 6 ^ h)).le hwidth hd₁ hd₂ hd₃
  obtain ⟨hs₁, hs₂, hs₃, _hW₁, _hW₂, hW₃, _h32, _h21, _h10⟩ := hthin
  have hf : Extends (parameterE p) R.color3 (runColor p T Q) := by
    have hh := hc.firing_extends hI0 he ht htr
    rw [htv, processEncoded_eq hv] at hh
    exact hh
  have hmid := processRequest_extends_intermediate hI0 p (h : M) L A d₁ d₂ d₃ χ
  have havoid := runColor_avoidsCompleteSequences hI0 p T Q (he₀ 2).le hRamsey
  have ha₁ : AvoidsCompleteSequences p R.color1 := havoid.of_extends hI0 (hmid.1.trans hf)
  have ha₂ : AvoidsCompleteSequences p R.color2 := havoid.of_extends hI0 (hmid.2.trans hf)
  have hans := processRequest_answers hI0 p (h : M) L A d₁ d₂ d₃ χ hχ hs₁ hs₂ hs₃ ha₁ ha₂
  obtain ⟨W, hW, hWR⟩ := hW₃.exists_shrink hI0 (l' := l) (by
    intro q hq
    rw [hd₃ q hq]
    exact le_towerM hI1 _ _)
  refine ⟨W, hW, fun π hπ ↦ ?_⟩
  exact (hans π (SelectedPairProduct.mono hWR hπ)).of_extends hI0 hf

end Pigeonhole_Principle.GroundTriples
