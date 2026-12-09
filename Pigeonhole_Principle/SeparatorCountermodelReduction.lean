module

public import Pigeonhole_Principle.SeparatorSequenceExtension
public import Pigeonhole_Principle.SeparatorFrameLimit
public import Pigeonhole_Principle.FoundationGammaAxiomatization
public import Pigeonhole_Principle.FoundationSoundnessBridge
public import Pigeonhole_Principle.HenkinRandomnessSeparator
public import Pigeonhole_Principle.OrdinaryHenkinRandomnessSeparator

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

open Randomness

theorem countermodel_of_universal_sequence (occ : FOFormula 1) (hocc : occ.IsSigma 2)
    (universal : UniversalSequenceProperty.{0} occ) :
    ∃ (N : Type) (arith : ExpArith N), let _ := arith
      Countable N ∧ ModelsFirstOrderISigma 1 N ∧ ModelsGPHP 2 N ∧ ¬ Sep (formula.{0} occ hocc) N := by
  obtain ⟨s,enum,_⟩ := universal ℕ modelsFirstOrderPA_nat
  obtain ⟨z,hz⟩ := exists_fresh_tag modelsFirstOrderPA_nat.isSigma0 s
  let F : Frame 0 := ⟨ℕ,modelsFirstOrderPA_nat,⟨id,fun a ↦ ⟨a+1,Nat.lt_succ_self _⟩⟩,z,Fin.elim0⟩
  let T := FrameTower.build F (exists_frame_step universal)
  apply T.countable_countermodel hocc
  intro j x a h
  exact hz _ _ _ ((enum _).mp h)

theorem separator_proof_and_nonproof_of_universal_sequence (occ : FOFormula 1)
    (hocc : occ.IsSigma 2) (universal : UniversalSequenceProperty.{0} occ) :
    let φ := formula.{0} occ hocc
    HenkinBridge.CalculusProvable SecondOrderProof.RCA0RANTheory.{0}
      (.arith (SeparatorSyntax.sentence φ)) ∧
      ¬FoundationBridge.CalculusProvable FirstOrderProof.GPHPBaseTheory.{0}
        (SeparatorSyntax.sentence φ) := by
  refine ⟨HenkinBridge.randomness_proves_separator_sentence _ (formula_sigma ..),fun h ↦ ?_⟩
  obtain ⟨N,arith,hN⟩ := countermodel_of_universal_sequence occ hocc universal
  let _ : ExpArith N := arith
  obtain ⟨_,hI,hG,hSep⟩ := hN
  exact hSep ((SeparatorSyntax.sentence_iff _).mp (FoundationBridge.calculusProvable_sound h
    (FirstOrderProof.modelsGPHPBaseTheory_iff.mpr ⟨hI,hG⟩)))

end Pigeonhole_Principle.SeparatorDiagonal
