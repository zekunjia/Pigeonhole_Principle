module

public import Pigeonhole_Principle.OracleCounterActivity

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

variable {M : Type*} [ExpArith M] {r n : ℕ} {Z : Set M} {P : Program r n}

theorem countdown_iterations (hI : ModelsOracleISigma 1 M Z)
    (header : Fin n) (body exit : Fin (n + 1)) (counter : Fin r)
    (hheader : P header = .dec counter body exit)
    {I : (Fin 2 → M) → Prop} (hId : OracleDelta0Definable Z I)
    (N : M) (v : Fin r → M)
    (hstart : I ![0, encode (⟨header.succ, v⟩ : Configuration r n M)])
    (hshape : ∀ j ≤ N, ∀ b, I ![j, b] →
      ∃ w : Fin r → M, b = encode (⟨header.succ, w⟩ : Configuration r n M) ∧
        w counter = subM N j)
    (hbody : ∀ j < N, ∀ w : Fin r → M,
      I ![j, encode (⟨header.succ, w⟩ : Configuration r n M)] →
      ∃ w' : Fin r → M,
        Reaches Z P ⟨body, Function.update w counter (subM (w counter) 1)⟩
          ⟨header.succ, w'⟩ ∧
        I ![j + 1, encode (⟨header.succ, w'⟩ : Configuration r n M)]) :
    ∃ w : Fin r → M,
      Reaches Z P ⟨header.succ, v⟩ ⟨header.succ, w⟩ ∧
        w counter = 0 ∧ I ![N, encode (⟨header.succ, w⟩ : Configuration r n M)] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨b, t, ht, hb⟩ := iterate_rawSegments hI hId
    (encode (⟨header.succ, v⟩ : Configuration r n M)) N hstart (by
      intro j hj b hb
      obtain ⟨w, rfl, hw⟩ := hshape j hj.le b hb
      have hw0 : w counter ≠ 0 := by
        rw [hw, ← subM_add_one_add_one hj]
        exact ne_of_gt (lt_of_le_of_lt zero_le (ExpArith.lt_add_one _))
      have hfirst : Step Z P ⟨header.succ, w⟩
          ⟨body, Function.update w counter (subM (w counter) 1)⟩ := by
        simp only [Step, next_succ, hheader, execute_dec, hw0, ite_false]
      obtain ⟨w', hrun, hw'⟩ := hbody j hj w hb
      obtain ⟨u, hu⟩ := (Reaches.single hI0 hfirst).trans hI0 hrun
      exact ⟨encode (⟨header.succ, w'⟩ : Configuration r n M), u, hu, hw'⟩)
  obtain ⟨w, hwe, hw⟩ := hshape N le_rfl b hb
  have hw0 : w counter = 0 := by simpa only [subM_self] using hw
  have hprior : Reaches Z P ⟨header.succ, v⟩ ⟨header.succ, w⟩ :=
    ⟨t, by simpa only [Segment, hwe] using ht⟩
  exact ⟨w, hprior, hw0, by simpa only [hwe] using hb⟩

theorem countdown_correct (hI : ModelsOracleISigma 1 M Z)
    (header : Fin n) (body exit : Fin (n + 1)) (counter : Fin r)
    (hheader : P header = .dec counter body exit)
    {I : (Fin 2 → M) → Prop} (hId : OracleDelta0Definable Z I)
    (N : M) (v : Fin r → M)
    (hstart : I ![0, encode (⟨header.succ, v⟩ : Configuration r n M)])
    (hshape : ∀ j ≤ N, ∀ b, I ![j, b] →
      ∃ w : Fin r → M, b = encode (⟨header.succ, w⟩ : Configuration r n M) ∧
        w counter = subM N j)
    (hbody : ∀ j < N, ∀ w : Fin r → M,
      I ![j, encode (⟨header.succ, w⟩ : Configuration r n M)] →
      ∃ w' : Fin r → M,
        Reaches Z P ⟨body, Function.update w counter (subM (w counter) 1)⟩
          ⟨header.succ, w'⟩ ∧
        I ![j + 1, encode (⟨header.succ, w'⟩ : Configuration r n M)]) :
    ∃ w : Fin r → M,
      Reaches Z P ⟨header.succ, v⟩ ⟨exit, w⟩ ∧
        w counter = 0 ∧ I ![N, encode (⟨header.succ, w⟩ : Configuration r n M)] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨w, hprior, hw0, hlastInv⟩ := countdown_iterations hI header body exit counter
    hheader hId N v hstart hshape hbody
  have hlast : Step Z P ⟨header.succ, w⟩ ⟨exit, w⟩ := by
    simp only [Step, next_succ, hheader, execute_dec, hw0, ite_true]
  exact ⟨w, hprior.trans hI0 (Reaches.single hI0 hlast), hw0, hlastInv⟩

end Pigeonhole_Principle.OracleCounter
