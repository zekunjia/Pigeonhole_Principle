module

public import Pigeonhole_Principle.OracleDeltaOne
public import Pigeonhole_Principle.SyntaxCountability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

namespace OracleSigmaDefinable

theorem changeOracle {A : Set M} {q : ℕ} {P : (Fin q → M) → Prop}
    (hP : OracleSigmaDefinable 1 A P) (hI : ModelsOracleISigma 1 M Z)
    (hA : OracleDeltaOneSet Z A) : OracleSigmaDefinable 1 Z P := by
  obtain ⟨p, a, φ, hφ, heq⟩ := hP
  have ht := oracleDeltaOne_sigma_formula hI hφ ![A]
    (by intro j; fin_cases j; exact hA)
  exact (ht.specialize_params a).congr heq

end OracleSigmaDefinable

namespace OraclePiDefinable

theorem changeOracle {A : Set M} {q : ℕ} {P : (Fin q → M) → Prop}
    (hP : OraclePiDefinable 1 A P) (hI : ModelsOracleISigma 1 M Z)
    (hA : OracleDeltaOneSet Z A) : OraclePiDefinable 1 Z P :=
  (OracleSigmaDefinable.changeOracle hP.not hI hA).not.congr (fun _ ↦ not_not)

end OraclePiDefinable

namespace OracleDeltaOneSet

theorem trans {A B : Set M} (hZA : OracleDeltaOneSet Z A)
    (hAB : OracleDeltaOneSet A B) (hI : ModelsOracleISigma 1 M Z) :
    OracleDeltaOneSet Z B :=
  ⟨OracleSigmaDefinable.changeOracle hAB.1 hI hZA,
    OraclePiDefinable.changeOracle hAB.2 hI hZA⟩

end OracleDeltaOneSet

namespace OracleDeltaOneIdeal

theorem modelsISigma (hI : ModelsOracleISigma 1 M Z) :
    ModelsISigma 1 M (OracleDeltaOneIdeal Z) := by
  intro m k φ hφ v S hS h0 hstep
  have ht := (oracleDeltaOne_sigma_formula hI hφ S hS).specialize_params v
  have hP : OracleSigmaDefinable 1 Z
      (fun w : Fin 1 → M ↦ φ.Holds (Fin.snoc v (w 0)) S) := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using ht
  exact hP.induction hI h0 hstep

theorem modelsDelta1CA (hI : ModelsOracleISigma 1 M Z) :
    ModelsDelta1CA M (OracleDeltaOneIdeal Z) := by
  intro m k φ ψ hφ hψ v S hS heq
  have ht := (oracleDeltaOne_sigma_formula hI hφ S hS).specialize_params v
  have hu := (oracleDeltaOne_pi_formula hI hψ S hS).specialize_params v
  have ht' : OracleSigmaDefinable 1 Z
      (fun w : Fin 1 → M ↦ φ.Holds (Fin.snoc v (w 0)) S) := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using ht
  have hu' : OraclePiDefinable 1 Z
      (fun w : Fin 1 → M ↦ ψ.Holds (Fin.snoc v (w 0)) S) := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using hu
  exact ⟨ht', hu'.congr (fun w ↦ (heq (w 0)).symm)⟩

theorem modelsRCA0 (hI : ModelsOracleISigma 1 M Z) :
    ModelsRCA0 M (OracleDeltaOneIdeal Z) :=
  ⟨⟨modelsISigma_zero_of (modelsISigma hI), modelsDelta1CA hI⟩, modelsISigma hI⟩

theorem oracleInduction (hI : ModelsOracleISigma 1 M Z)
    {A : Set M} (hA : OracleDeltaOneSet Z A) : ModelsOracleISigma 1 M A :=
  oracleISigma_of_rca0 (modelsRCA0 hI) hA

theorem mono (hI : ModelsOracleISigma 1 M Z) {A : Set M}
    (hA : OracleDeltaOneSet Z A) : OracleDeltaOneIdeal A ⊆ OracleDeltaOneIdeal Z :=
  fun _ hB ↦ hA.trans hB hI

theorem countable [Countable M] (Z : Set M) : (OracleDeltaOneIdeal Z).Countable := by
  let f : (Σ p : ℕ, (Fin p → M) × OracleFormula (p + 1)) → Set M :=
    fun d ↦ {x | OracleHolds d.2.2 (Fin.append d.2.1 ![x]) Z}
  refine (Set.countable_range f).mono ?_
  intro A hA
  obtain ⟨p, a, φ, _, heq⟩ := hA.1
  refine ⟨⟨p, a, φ⟩, ?_⟩
  ext x
  exact heq ![x]

end OracleDeltaOneIdeal

theorem oracleSetJoin_mem_iff (hI0 : ModelsISigma 0 M ∅)
    (A B : Set M) (x : M) :
    x ∈ OracleSetJoin A B ↔ ∃ n < x + 1,
      (x = 2 * n ∧ n ∈ A) ∨ (x = 2 * n + 1 ∧ n ∈ B) := by
  constructor
  · intro hx
    refine ⟨divM x 2, lt_add_one_iff.mpr (divM_le hI0 ExpArith.two_pos), ?_⟩
    have hd := mul_divM_add_modM hI0 (a := x) ExpArith.two_pos
    rcases hx with ⟨hm, hA⟩ | ⟨hm, hB⟩
    · exact Or.inl ⟨by simpa only [hm, add_zero] using hd.symm, hA⟩
    · exact Or.inr ⟨by simpa only [hm] using hd.symm, hB⟩
  · rintro ⟨n, _, ⟨rfl, hA⟩ | ⟨rfl, hB⟩⟩
    · exact (oracleSetJoin_even A B n).mpr hA
    · exact (oracleSetJoin_odd A B n).mpr hB

namespace OracleDeltaOneSet

theorem join (hI : ModelsOracleISigma 1 M Z) {A B : Set M}
    (hA : OracleDeltaOneSet Z A) (hB : OracleDeltaOneSet Z B) :
    OracleDeltaOneSet Z (OracleSetJoin A B) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hAm : OracleDeltaOneDefinable Z (fun v : Fin 2 → M ↦ v 1 ∈ A) :=
    (hA.comp ![fun v : Fin 2 → M ↦ v 1]
      (by intro j; fin_cases j; exact Delta0Function.var 1)).congr (fun _ ↦ Iff.rfl)
  have hBm : OracleDeltaOneDefinable Z (fun v : Fin 2 → M ↦ v 1 ∈ B) :=
    (hB.comp ![fun v : Fin 2 → M ↦ v 1]
      (by intro j; fin_cases j; exact Delta0Function.var 1)).congr (fun _ ↦ Iff.rfl)
  have he : OracleDeltaOneDefinable Z (fun v : Fin 2 → M ↦ v 0 = 2 * v 1) :=
    .of_delta0 (.of_delta0 ((Delta0Function.var 0).eq
      ((Delta0Function.const 2).mul (.var 1))))
  have ho : OracleDeltaOneDefinable Z (fun v : Fin 2 → M ↦ v 0 = 2 * v 1 + 1) :=
    .of_delta0 (.of_delta0 ((Delta0Function.var 0).eq
      (((Delta0Function.const 2).mul (.var 1)).add (.const 1))))
  have ht := ((he.and hAm).or (ho.and hBm)).bounded_ex hI
    ((TermDefinable.var 0).add (.const 1))
  refine ht.congr fun (v : Fin 1 → M) ↦ ?_
  have h0 (x : M) : (Fin.snoc v x : Fin 2 → M) 0 = v 0 := by
    simp only [Fin.snoc_apply_zero]
  have h1 (x : M) : (Fin.snoc v x : Fin 2 → M) 1 = x := by
    change (Fin.snoc v x : Fin 2 → M) (Fin.last 1) = x
    simp only [Fin.snoc_last]
  simpa only [h0, h1] using
    (oracleSetJoin_mem_iff hI0 A B (v 0)).symm

theorem left_join (A B : Set M) : OracleDeltaOneSet (OracleSetJoin A B) A := by
  simpa only [oracleEven_join] using (self (OracleSetJoin A B)).even

theorem right_join (A B : Set M) : OracleDeltaOneSet (OracleSetJoin A B) B := by
  simpa only [oracleOdd_join] using (self (OracleSetJoin A B)).odd

end OracleDeltaOneSet

end Pigeonhole_Principle
