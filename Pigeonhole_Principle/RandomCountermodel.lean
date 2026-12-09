module

public import Pigeonhole_Principle.RandomnessGroundModel
public import Pigeonhole_Principle.UltrapowerPrefixes
public import Pigeonhole_Principle.ForestUltrafilterSafety
public import Pigeonhole_Principle.RandomForestInjections
public import Pigeonhole_Principle.RandomCountermodelLimit
public import Pigeonhole_Principle.OrdinaryHenkinTheoryEquivalence

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith RandomBlock RandomBlock.PackedShape CodedUltrapower SecondOrderProof OrdinaryRelative

/-- In a countable model of RCA₀ with relative 2-randomness, one Σ₂ formula with varying
parameters injects every initial segment into a single bounded interval. -/
theorem exists_randomness_model_without_generalizedPigeonhole :
    ∃ (K : Type) (arith : ExpArith K), let _ := arith
      Countable K ∧ ModelsFirstOrderISigma 1 K ∧ ∃ (c : K) (S : Set (Set K)),
        S.Countable ∧ ModelsRCA0 K S ∧ ModelsRAN K S ∧ OracleMultitape.ModelsRAN K S ∧
        (∀ y : K, ∃ p, FormulaInjection universalGraphFormula.{0} ![p] y c) ∧
        ¬FOHolds gammaSentence.{0} (Fin.elim0 : Fin 0 → K) ∧ ¬ModelsGPHP 2 K := by
  obtain ⟨M,arith,h⟩ := exists_randomness_ground_data
  let _ : ExpArith M := arith
  obtain ⟨countable,hI,p,c,K,L,hc,hg,mono,_,hK,_,cof,cofL,_,hw⟩ := h
  let _ : Countable M := countable
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have high j (n : ℕ) : (n : M) < exp2 (K j) :=
    ((hc n).trans_le ((le_self_add : c ≤ c+1).trans (hK j))).trans (lt_exp2 _)
  obtain ⟨U,compat,avoid,requests⟩ := exists_safe_forest_ultrafilters hI hI0 c hc K L mono.monotone high
  let T := forestTower hI0 (c+1) K L U compat
  let C := T.chain hI0 hI
  have hst (t : ℕ) : ModelsFirstOrderISigma 1 (C.Model t) :=
    CodedUltrapower.modelsFirstOrderISigma _ _ hI0 hI
  have hL : ModelsFirstOrderISigma 1 C.Limit := T.limit_induction hI0 hI
  obtain ⟨σ,valid,step,lengths,safe⟩ := forest_stage_prefixes hI hI0 c K L cofL U compat avoid
  obtain ⟨R,hR,random⟩ := C.amenable_random_of_stage_prefixes hst
    (embed (T.bound 0) (U 0) hI0 c) σ valid step lengths safe
  obtain ⟨S,hSc,hRCA,hRan⟩ := exists_countable_randomness_expansion_of_amenable_random hL hR random
  have cof' (b : M) : ∃ j, b ≤ exp2 (K j) := by
    obtain ⟨j,hb⟩ := cof b
    exact ⟨j,(hb.trans (lt_exp2 _)).le⟩
  obtain ⟨inj,neg⟩ := injections_of_forest_requests hI hI0 p c K L hw
    (fun x y a _ hx hy ↦ hg.2.2.2 x y a hx hy) cof' U compat requests
  refine ⟨C.Limit,inferInstance,inferInstance,hL,T.original hI0 hI c,S,hSc,hRCA,hRan,
    (OracleMultitape.modelsRAN_iff_arithmetic hRCA).mpr hRan,inj,neg,?_⟩
  exact fun php ↦ neg ((gammaSentence_iff_gphp hL).mpr php)

theorem randomness_does_not_prove_gamma :
    ¬ HenkinBridge.CalculusProvable SecondOrderProof.RCA0RANTheory.{0}
      (.arith gammaSentence.{0}) := by
  obtain ⟨M,arith,h⟩ := exists_randomness_model_without_generalizedPigeonhole
  let _ : ExpArith M := arith
  obtain ⟨_,_,_,S,_,rca,ran,_,_,hneg,_⟩ := h
  exact HenkinBridge.not_calculusProvable_of_countermodel
    ((SecondOrderProof.modelsRCA0RANTheory_iff S).mpr ⟨rca,ran⟩) hneg

/-- RCA₀ with relative 2-randomness fails to prove a fixed instance of generalized pigeonhole
for Σ₂ formulas in the ordinary language of arithmetic. -/
theorem ordinary_randomness_does_not_prove_gamma :
    ¬ OrdinaryHenkinBridge.CalculusProvable OrdinaryRCA0RANTheory.{0}
      (ordinarySecondOrder.{0} (.arith gammaSentence.{0})) :=
  fun h ↦ randomness_does_not_prove_gamma ((OrdinaryHenkinBridge.calculusProvable_rca0RAN_iff _).mp h)

end Pigeonhole_Principle.Randomness
