module

public import Pigeonhole_Principle.SeparatorDefinitions
public import Pigeonhole_Principle.OraclePiCertificateCompiler
public import Pigeonhole_Principle.OracleEmptyInterpretation

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

noncomputable def separatorScale (w : M) : M := mUnpair1 w
noncomputable def separatorLabel (w : M) : M := mUnpair1 (mUnpair2 w)
noncomputable def separatorWitness (w : M) : M := mUnpair2 (mUnpair2 w)

def SeparatorRequest (ρ : FOFormula 5) (z i σ w : M) : Prop :=
  i ≤ separatorScale w ∧ length σ = 2 * separatorScale w + 1 ∧
    separatorLabel w < separatorRange (separatorScale w) ∧
      FOHolds ρ ![value σ, separatorLabel w, separatorScale w, z, separatorWitness w]

theorem separatorRequest_pi1 (hI0 : ModelsISigma 0 M ∅)
    (ρ : FOFormula 5) (hρ : ρ.IsPi 1) (z : M) :
    PiDefinable 1 (fun v : Fin 3 → M ↦ SeparatorRequest ρ z (v 0) (v 1) (v 2)) := by
  have hρcomp : PiDefinable 1 (fun v : Fin 3 → M ↦
      FOHolds ρ ![value (v 1), separatorLabel (v 2), separatorScale (v 2), z,
        separatorWitness (v 2)]) := by
    refine ((PiDefinable.of_formula ρ hρ).comp
      ![fun v : Fin 3 → M ↦ value (v 1), fun v ↦ separatorLabel (v 2),
        fun v ↦ separatorScale (v 2), fun _ ↦ z, fun v ↦ separatorWitness (v 2)]
      (by intro j; fin_cases j
          · exact .unpairRight hI0 (.var 1)
          · exact .unpairLeft hI0 (.unpairRight hI0 (.var 2))
          · exact .unpairLeft hI0 (.var 2)
          · exact .const z
          · exact .unpairRight hI0 (.unpairRight hI0 (.var 2)))).congr (fun v ↦ ?_)
    exact ρ.holds_congr (by intro j; fin_cases j <;> rfl) (fun _ ↦ rfl)
  have hj : Delta0Function (fun v : Fin 3 → M ↦ separatorScale (v 2)) :=
    .unpairLeft hI0 (.var 2)
  have ha : Delta0Function (fun v : Fin 3 → M ↦ separatorLabel (v 2)) :=
    .unpairLeft hI0 (.unpairRight hI0 (.var 2))
  have hb : Delta0Definable (fun v : Fin 3 → M ↦
      v 0 ≤ separatorScale (v 2) ∧ length (v 1) = 2 * separatorScale (v 2) + 1 ∧
        separatorLabel (v 2) < separatorRange (separatorScale (v 2))) :=
    ((Delta0Function.var 0).le hj).and
      (((Delta0Function.unpairLeft hI0 (.var 1)).eq
        (((Delta0Function.const 2).mul hj).add (.const 1))).and (ha.lt hj.exp2))
  exact (hρcomp.and_delta0 hb).congr (fun _ ↦ by unfold SeparatorRequest; tauto)

theorem exists_separatorProgram (hI : ModelsFirstOrderISigma 1 M)
    (ρ : FOFormula 5) (hρ : ρ.IsPi 1) (z : M) :
    ∃ e : M, ∀ i σ w : M, Cert e ∅ i σ w ↔ SeparatorRequest ρ z i σ w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  exact OraclePiDefinable.exists_certificateProgram (oracleISigma_empty_of_firstOrder hI)
    (OracleArithDefinable.of_arith (separatorRequest_pi1 hI0 ρ hρ z))

theorem separatorProgram_captures (hI0 : ModelsISigma 0 M ∅)
    {φ : FOFormula 4} {ρ : FOFormula 5} {z e : M}
    (hρiff : ∀ u a j : M, FOHolds φ ![u, a, j, z] ↔
      ∃ q : M, FOHolds ρ ![u, a, j, z, q])
    (he : ∀ i σ w : M, Cert e ∅ i σ w ↔ SeparatorRequest ρ z i σ w)
    (ht : CofTot φ z) {Y : Set M} (hY : Amenable Y) :
    ∀ i : M, Component e ∅ i Y := by
  intro i
  obtain ⟨j, hij, htotal⟩ := ht i
  obtain ⟨σ, hlen, hprefix⟩ := hY (2 * j + 1)
  have hval : value σ < separatorDomain j := by
    simpa only [separatorDomain, Valid, hlen] using hprefix.1
  obtain ⟨a, ha, hφ⟩ := htotal (value σ) hval
  obtain ⟨q, hq⟩ := (hρiff (value σ) a j).mp hφ
  refine ⟨σ, mPair j (mPair a q), hprefix, (he i σ _).mpr ?_⟩
  simpa only [SeparatorRequest, separatorScale, separatorLabel, separatorWitness,
    mUnpair1_mPair hI0, mUnpair2_mPair hI0] using ⟨hij, hlen, ha, hq⟩

end Pigeonhole_Principle.Randomness
