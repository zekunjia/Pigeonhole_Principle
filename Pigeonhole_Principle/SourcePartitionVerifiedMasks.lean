module

public import Pigeonhole_Principle.SourcePartitionSystems
public import Pigeonhole_Principle.GraphSystemStage
public import Pigeonhole_Principle.WitnessStages

@[expose] public section

namespace Pigeonhole_Principle.SourcePartition

open ExpArith

variable {M : Type*} [ExpArith M]

theorem pi_decodedGraph {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (d : M) :
    PiDefinable n (fun v : Fin 2 → M ↦ DecodedGraph γ d (v 0) (v 1)) := by
  have hmatrix : PiDefinable n (fun v : Fin 2 → M ↦
      FOHolds γ ![d, v 0, mUnpair1 (mUnpair2 (v 1)), mUnpair2 (mUnpair2 (v 1))]) := by
    exact ((PiDefinable.of_formula γ hγ).comp
      ![fun _ : Fin 2 → M ↦ d, fun v ↦ v 0,
        fun v ↦ mUnpair1 (mUnpair2 (v 1)), fun v ↦ mUnpair2 (mUnpair2 (v 1))]
      (by intro i; fin_cases i
          · exact .const d
          · exact .var 0
          · exact .unpairLeft hI0 (.unpairRight hI0 (.var 1))
          · exact .unpairRight hI0 (.unpairRight hI0 (.var 1)))).congr
      (fun v ↦ γ.holds_congr (by intro i; fin_cases i <;> rfl) (fun _ ↦ rfl))
  have hguard : Delta0Definable (fun v : Fin 2 → M ↦
      mUnpair1 (v 1) = v 0 ∧ mUnpair1 (mUnpair2 (v 1)) < d) :=
    ((Delta0Function.unpairLeft hI0 (.var 1)).eq (.var 0)).and
      ((Delta0Function.unpairLeft hI0 (.unpairRight hI0 (.var 1))).lt (.const d))
  exact (hmatrix.and_delta0 hguard).congr (fun _ ↦ by unfold DecodedGraph; tauto)

theorem exists_verifiedMask {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI : ModelsFirstOrderISigma n M) (s d B : M)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d) :
    ∃ J < exp2 (exp2 s),
      (∀ j < exp2 s, bitM J j = 1 ↔ Verified γ s d B j) ∧
      cardMask (exp2 s) J ≤ d := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨A, hA, _hcardA, hfull⟩ := exists_full_mask hI0 (exp2 s)
  obtain ⟨S, hSB, hSA, hSR⟩ := WitnessSystem.exists_of_pi
    (pi_decodedGraph γ hγ hI0 d) (exp2 s) A hA
  obtain ⟨J, hJ⟩ := S.stage_exists hI B
  have hcard : cardMask S.bound J ≤ d :=
    stage_card_le_of_witness_injection hI S (fun z ↦ mUnpair1 (mUnpair2 z))
      (.unpairLeft hI0 (.unpairRight hI0 (.var 0))) d
      (fun j _ z hz ↦ ((hSR j z).mp hz).2.1)
      (by
        intro j _ j' _ z z' hz hz' heq
        have h := (hSR j z).mp hz
        have h' := (hSR j' z').mp hz'
        apply hG.2.2.2 j j' (mUnpair1 (mUnpair2 z))
        · exact ⟨mUnpair2 (mUnpair2 z), h.2.2⟩
        · rw [heq]
          exact ⟨mUnpair2 (mUnpair2 z'), h'.2.2⟩) hJ
  refine ⟨J, by simpa only [hSB] using hJ.1, ?_, by simpa only [hSB] using hcard⟩
  intro j hj
  have hs : bitM J j = 1 ↔ bitM A j = 1 ∧ ∃ z < B, DecodedGraph γ d j z := by
    simpa only [hSA, hSR] using hJ.2 j (by simpa only [hSB] using hj)
  rw [hs]
  exact ⟨fun h ↦ ⟨hj, h.2⟩, fun h ↦ ⟨hfull j hj, h.2⟩⟩

end Pigeonhole_Principle.SourcePartition
