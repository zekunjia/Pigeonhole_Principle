module

public import Pigeonhole_Principle.OracleCounterSearchLoops

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {M : Type*} [ExpArith M] {r : ℕ} {Z : Set M}

section Search

variable (hI : ModelsOracleISigma 1 M Z) (flag : Fin r) (B : Routine r)
  {I : (Fin 2 → M) → Prop} (hId : OracleDelta0Definable Z I)
  {A : M → Prop} (hAd : OracleDelta0Definable Z (fun v : Fin 1 → M ↦ A (v 0)))
  (v : Fin r → M)
  (hstart : I ![0, encode (⟨whileMap B B.entry, v⟩ : Configuration r (1 + B.size) M)])
  (hshape : ∀ j b, I ![j, b] → ∃ w : Fin r → M,
    b = encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M))
  {Q : M → (Fin r → M) → Prop}
  (hbody : ∀ j, ∀ w : Fin r → M,
    I ![j, encode (⟨whileMap B B.entry, w⟩ : Configuration r (1 + B.size) M)] →
    ∃ w' : Fin r → M, Runs Z B w w' ∧ (w' flag = 0 ↔ ¬ A j) ∧
      (¬ A j → I ![j + 1, encode (⟨whileMap B B.entry, w'⟩ : Configuration r (1 + B.size) M)]) ∧
      (A j → Q j (Function.update w' flag (subM (w' flag) 1))))

include hI hId hAd hstart hshape hbody

theorem repeatUntil_complete (hex : ∃ j, A j) :
    ∃ j w, A j ∧ (∀ k < j, ¬ A k) ∧ Runs Z (repeatUntil flag B) v w ∧ Q j w := by
  obtain ⟨j, hj, hmin⟩ := hAd.exists_least hI.zero hex
  obtain ⟨w, hrun, hQ⟩ := runs_repeatUntil_of_first_success hI flag B hId j v hstart
    (fun k _ b hb ↦ hshape k b hb) (by
      intro k hk u hu
      obtain ⟨u', hr, hf, hnext, _⟩ := hbody k u hu
      exact ⟨u', hr, hf.mpr (hmin k hk), hnext (hmin k hk)⟩) (by
      intro u hu
      obtain ⟨u', hr, hf, _, hQ⟩ := hbody j u hu
      exact ⟨u', hr, fun hz ↦ hf.mp hz hj, hQ hj⟩)
  exact ⟨j, w, hj, hmin, hrun, hQ⟩

theorem repeatUntil_halting_iff :
    (∃ w : Fin r → M, Reaches Z (repeatUntil flag B).program
      ⟨whileMap B B.entry, v⟩ ⟨0, w⟩) ↔ ∃ j, A j := by
  constructor
  · rintro ⟨w, hw⟩
    by_contra hn
    have hnone : ∀ j, ¬ A j := fun j hj ↦ hn ⟨j, hj⟩
    apply not_reaches_repeatUntil_of_rejects hI flag B hId v hstart hshape (by
      intro j u hu
      obtain ⟨u', hr, hf, hnext, _⟩ := hbody j u hu
      exact ⟨u', hr, hf.mpr (hnone j), hnext (hnone j)⟩) w hw
  · intro hex
    obtain ⟨j, w, _, _, hrun, _⟩ := repeatUntil_complete hI flag B hId hAd v hstart hshape hbody hex
    exact ⟨w, hrun.reaches⟩

theorem repeatUntil_sound {w : Fin r → M}
    (h : Reaches Z (repeatUntil flag B).program ⟨whileMap B B.entry, v⟩ ⟨0, w⟩) :
    ∃ j, A j ∧ (∀ k < j, ¬ A k) ∧ Q j w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hex := (repeatUntil_halting_iff hI flag B hId hAd v hstart hshape hbody).mp ⟨w, h⟩
  obtain ⟨j, w', hj, hmin, hrun, hQ⟩ :=
    repeatUntil_complete hI flag B hId hAd v hstart hshape hbody hex
  have he := h.halted_unique hI0 hrun.reaches rfl rfl
  have hw : w = w' := congrArg Configuration.registers he
  exact ⟨j, hj, hmin, hw.symm ▸ hQ⟩

end Search

end Pigeonhole_Principle.OracleCounter.Routine
