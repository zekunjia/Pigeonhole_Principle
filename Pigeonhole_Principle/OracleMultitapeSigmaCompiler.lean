module

public import Pigeonhole_Principle.OracleMultitapeRoutineDivergence
public import Pigeonhole_Principle.OracleCounterSigmaCompiler

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

theorem exists_sigma_graph_compiler (P : UniformOraclePredicate.{u} 4) :
    ∃ (r : ℕ) (C : UniformBoundedFunction.{u} 1),
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (e : M),
        (∀ x y y' t t' : M, P.eval Z ![e, x, y, t] →
          P.eval Z ![e, x, y', t'] → y = y') →
        ∀ x y : M, Computes r Z (C.eval ![e]) x y ↔ ∃ t : M, P.eval Z ![e, x, y, t] := by
  obtain ⟨r, hr, R, hR⟩ := OracleCounter.Routine.exists_sigma_choiceRoutine_succ P
  let a := OracleCounter.sixRegisters hr
  refine ⟨r, loadedRoutineIndex R (a 1), ?_⟩
  intro M _ Z hI e hfun x y
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  let v : Fin (r + 1) → M :=
    Function.update (inputRegisters r x) (a 1) ((inputRegisters r x) (a 1) + e)
  have ha0 : a 0 = 0 := by apply Fin.ext; rfl
  have h01 : a 0 ≠ a 1 := a.injective.ne (by decide)
  have h21 : a 2 ≠ a 1 := a.injective.ne (by decide)
  have hi1 : (inputRegisters r x) (a 1) = 0 := by
    simp [inputRegisters, Fin.cons, a, OracleCounter.sixRegisters]
  have hi2 : (inputRegisters r x) (a 2) = 0 := by
    simp [inputRegisters, Fin.cons, a, OracleCounter.sixRegisters]
  have hv0 : v (a 0) = x := by
    change Function.update (inputRegisters r x) (a 1) _ (a 0) = x
    rw [Function.update_of_ne h01, ha0]
    rfl
  have hv1 : v (a 1) = e := by simp only [v, Function.update_self, hi1, zero_add]
  have hv2 : v (a 2) = 0 := by simp only [v, Function.update_of_ne h21, hi2]
  obtain ⟨hsound, hcomplete, hdiv⟩ := hR Z hI v hv2
  have hsound' (w : Fin (r + 1) → M)
      (h : OracleCounter.Reaches Z R.program ⟨R.entry, v⟩ ⟨0, w⟩) :
      ∃ t : M, P.eval Z ![e, x, w 0, t] := by
    have hh := hsound w h
    change ∃ t : M, P.eval Z ![v (a 1), v (a 0), w (a 0), t] at hh
    rw [hv0, hv1, ha0] at hh
    exact hh
  have hcomplete' (h : ∃ y t : M, P.eval Z ![e, x, y, t]) :
      ∃ w : Fin (r + 1) → M, R.Runs Z v w := by
    apply hcomplete
    change ∃ y t : M, P.eval Z ![v (a 1), v (a 0), y, t]
    simpa only [hv0, hv1] using h
  constructor
  · intro hcomp
    have hex : ∃ y t : M, P.eval Z ![e, x, y, t] := by
      by_contra hn
      have hnone : ∀ y t : M, ¬P.eval Z ![e, x, y, t] := by
        intro y t ht
        exact hn ⟨y, t, ht⟩
      have hprefix := hdiv (by
        change ∀ y t : M, ¬P.eval Z ![v (a 1), v (a 0), y, t]
        simpa only [hv0, hv1] using hnone)
      exact loadedRoutineIndex_not_computes hI R (a 1) e x hprefix y hcomp
    obtain ⟨w, hw⟩ := hcomplete' hex
    have htape := loadedRoutineIndex_computes hI R (a 1) e x w hw
    have heq : y = w 0 := hcomp.deterministic hI0 htape
    simpa only [heq] using hsound' w hw.reaches
  · rintro ⟨t, ht⟩
    obtain ⟨w, hw⟩ := hcomplete' ⟨y, t, ht⟩
    obtain ⟨t', ht'⟩ := hsound' w hw.reaches
    have heq : w 0 = y := hfun x (w 0) y t' t ht' ht
    simpa only [heq] using loadedRoutineIndex_computes hI R (a 1) e x w hw

end Pigeonhole_Principle.OracleMultitape
