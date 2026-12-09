module

public import Pigeonhole_Principle.OracleCounterAssembler
public import Pigeonhole_Principle.OracleCounterCountdown

@[expose] public section

set_option maxHeartbeats 1000000

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

variable {M : Type*} [ExpArith M] {r n : ℕ} {Z : Set M}

theorem Reaches.active_of_final_nonzero (hI0 : ModelsISigma 0 M ∅)
    {P : Program r n} {a b : Configuration r n M}
    (h : Reaches Z P a b) (hb : b.pc ≠ 0) : ActiveReaches Z P a b := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht, fun j hj ↦ ht.active_of_final_nonzero hI0 hb j hj.le⟩

namespace Routine

theorem runs_while_invariant (hI : ModelsOracleISigma 1 M Z)
    (counter : Fin r) (B : Routine r) {I : (Fin 2 → M) → Prop}
    (hId : OracleDelta0Definable Z I) (N : M) (v : Fin r → M)
    (hstart : I ![0, encode (⟨1, v⟩ : Configuration r (1 + B.size) M)])
    (hshape : ∀ j ≤ N, ∀ b, I ![j, b] →
      ∃ w : Fin r → M, b = encode (⟨1, w⟩ : Configuration r (1 + B.size) M) ∧
        w counter = subM N j)
    (hbody : ∀ j < N, ∀ w : Fin r → M,
      I ![j, encode (⟨1, w⟩ : Configuration r (1 + B.size) M)] →
      ∃ w' : Fin r → M,
        Runs Z B (Function.update w counter (subM (w counter) 1)) w' ∧
        I ![j + 1, encode (⟨1, w'⟩ : Configuration r (1 + B.size) M)]) :
    ∃ w : Fin r → M, Runs Z («while» counter B) v w ∧
      w counter = 0 ∧ I ![N, encode (⟨1, w⟩ : Configuration r (1 + B.size) M)] := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let header : Fin (1 + B.size) := ⟨0, by omega⟩
  have hh : header.succ = (1 : Fin (1 + B.size + 1)) := (while_one_eq B).symm
  have hn : (1 : Fin (1 + B.size + 1)) ≠ 0 := by
    rw [while_one_eq B]
    exact Fin.succ_ne_zero _
  obtain ⟨w, hprior, hw0, hInv⟩ := countdown_iterations hI
    (P := («while» counter B).program) header (whileMap B B.entry) 0 counter
    (while_header counter B) hId N v
    (by simpa only [hh] using hstart)
    (by simpa only [hh] using hshape) (by
      intro j hj w hw
      obtain ⟨w', hrun, hw'⟩ := hbody j hj w (by simpa only [hh] using hw)
      refine ⟨w', ?_, ?_⟩
      · simpa only [hh] using (runs_while_body hI counter hrun).reaches
      · simpa only [hh] using hw')
  simp only [hh] at hprior hInv
  have hactive := hprior.active_of_final_nonzero hI0 hn
  have hlast := ActiveReaches.single (Z := Z) hI0 hn (while_zero_step counter B w hw0)
  exact ⟨w, hactive.trans hI0 hlast, hw0, hInv⟩

theorem runs_while_path (hI : ModelsOracleISigma 1 M Z)
    (counter : Fin r) (B : Routine r) {F : M → Fin r → M}
    (hF : Delta0Function (fun v : Fin 1 → M ↦
      encode (⟨1, F (v 0)⟩ : Configuration r (1 + B.size) M)))
    (N : M) (hlast : F N counter = 0)
    (hpositive : ∀ j < N, F j counter ≠ 0)
    (hbody : ∀ j < N,
      Runs Z B (Function.update (F j) counter (subM (F j counter) 1)) (F (j + 1))) :
    Runs Z («while» counter B) (F 0) (F N) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hprior : Reaches Z («while» counter B).program ⟨1, F 0⟩ ⟨1, F N⟩ :=
    iterate_segments (F := fun j ↦ (⟨1, F j⟩ : Configuration r (1 + B.size) M)) hI hF N (by
      intro j hj
      exact (Reaches.single hI0 (while_nonzero_step counter B (F j) (hpositive j hj))).trans
        hI0 (runs_while_body hI counter (hbody j hj)).reaches)
  have hactive := hprior.active_of_final_nonzero hI0 (by
    change (1 : Fin (1 + B.size + 1)) ≠ 0
    rw [while_one_eq B]
    exact Fin.succ_ne_zero _)
  exact hactive.trans hI0 (ActiveReaches.single hI0 (by
    change (1 : Fin (1 + B.size + 1)) ≠ 0
    rw [while_one_eq B]
    exact Fin.succ_ne_zero _) (while_zero_step counter B (F N) hlast))

theorem runs_while_of_trajectory (hI : ModelsOracleISigma 1 M Z)
    (counter : Fin r) (B : Routine r) (F : M → Fin r → M)
    (hF : ∀ i, Delta0Function (fun v : Fin 1 → M ↦ F (v 0) i))
    (N : M) (hcounter : ∀ j ≤ N, F j counter = subM N j)
    (hbody : ∀ j < N,
      Runs Z B (Function.update (F j) counter (subM (F j counter) 1)) (F (j + 1))) :
    Runs Z («while» counter B) (F 0) (F N) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  apply runs_while_path hI counter B
    (encode_configuration_delta0 hI0 (1 : Fin (1 + B.size + 1)) (fun i v ↦ F (v 0) i) hF) N
  · simpa only [subM_self] using hcounter N le_rfl
  · intro j hj
    rw [hcounter j hj.le, ← subM_add_one_add_one hj]
    exact ne_of_gt (lt_of_le_of_lt zero_le (ExpArith.lt_add_one _))
  · exact hbody

end Routine

end Pigeonhole_Principle.OracleCounter
