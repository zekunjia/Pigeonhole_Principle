module

public import Pigeonhole_Principle.RandomBlockPackageRows
public import Pigeonhole_Principle.UniformBoundedTransfer

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith CodedUltrapower

universe u

variable {M : Type u} [ExpArith M]

theorem exists_compiled_output_of_matching_set
    (hI : ModelsFirstOrderISigma 1 M) (hI0 : ModelsISigma 0 M ∅)
    (I : M) (U : Ultrafilter {i : M // i < I})
    (p c S y K W Kg G Kf F r a w : M)
    (hr : r < S) (ha : a < c) (hw : GraphWitness p r a w)
    (hf : ∀ i < I, bitM W i = 1 → seqAt Kf F i < y)
    (hmatch : ∀ i < I, bitM W i = 1 →
      seqAt K (seqAt Kg G i) r = seqAt Kf F i)
    (hW : ∀ᶠ i in (U : Filter {i : M // i < I}), bitM W i.1 = 1) :
    ∃ b : Carrier I U hI0, b < embed I U hI0 c ∧
      Randomness.UniversalGraph (ofRow I U hI0 Kf F) b
        (leastPackageCompiler.{u}.eval
          ![embed I U hI0 p, embed I U hI0 c, embed I U hI0 S,
            embed I U hI0 y, embed I U hI0 K, ofRow I U hI0 Kg G]) := by
  obtain ⟨B, A, T, Q, _hA, _hT, hrows⟩ :=
    exists_leastPackage_witness_rows hI p c S y K I W Kg G Kf F r a w
      hr ha hw hf hmatch
  let f : Fin 10 → (Fin 1 → M) → M :=
    ![fun _ ↦ p, fun _ ↦ c, fun _ ↦ S, fun _ ↦ y, fun _ ↦ K,
      fun z ↦ seqAt Kg G (z 0), fun z ↦ seqAt Kf F (z 0),
      fun z ↦ seqAt B A (z 0), fun z ↦ seqAt B T (z 0), fun _ ↦ Q]
  have hfs : ∀ j, Delta0Function (f j) := by
    intro j
    fin_cases j
    · exact .const p
    · exact .const c
    · exact .const S
    · exact .const y
    · exact .const K
    · exact .seqEntry hI0 (.const Kg) (.const G) (.var 0)
    · exact .seqEntry hI0 (.const Kf) (.const F) (.var 0)
    · exact .seqEntry hI0 (.const B) (.const A) (.var 0)
    · exact .seqEntry hI0 (.const B) (.const T) (.var 0)
    · exact .const Q
  have hphi : leastPackageMatrixFormula.{u}.all.IsPi 1 :=
    (L2Formula.IsPi.of_isSigma0 leastPackageMatrixFormula_delta0).all
  have hsource : ∀ᶠ i in (U : Filter {i : M // i < I}),
      FOHolds leastPackageMatrixFormula.{u}.all (fun j ↦ f j ![i.1]) := by
    refine hW.mono fun i hi ↦ ?_
    change ∀ v, FOHolds leastPackageMatrixFormula (Fin.snoc (fun j ↦ f j ![i.1]) v)
    intro v
    exact (leastPackageMatrixFormula_iff hI0 _).mpr ((hrows i.1 i.2 hi).2 v)
  have htarget := (hasLos_pi I U hI0 hI hphi f hfs).mpr hsource
  have hUI : ModelsFirstOrderISigma 1 (Carrier I U hI0) :=
    modelsFirstOrderISigma I U hI0 hI
  have hU0 : ModelsISigma 0 (Carrier I U hI0) ∅ := modelsISigma_zero I U hI0
  have hcheck : ∀ v : Carrier I U hI0,
      LeastPackageCheck (embed I U hI0 p) (embed I U hI0 c) (embed I U hI0 S)
        (embed I U hI0 y) (embed I U hI0 K) (ofRow I U hI0 Kg G)
        (ofRow I U hI0 Kf F) (ofRow I U hI0 B A) (ofRow I U hI0 B T)
        (embed I U hI0 Q) v := by
    intro v
    change ∀ v, FOHolds leastPackageMatrixFormula
      (Fin.snoc (fun j ↦ ofDefinable I U hI0 (hfs j)) v) at htarget
    exact (leastPackageMatrixFormula_iff hU0 _).mp (htarget v)
  refine ⟨ofRow I U hI0 B A, ?_, ?_⟩
  · exact (ofDefinable_lt_iff I U hI0
      (.seqEntry hI0 (.const B) (.const A) (.var 0)) (.const c)).mpr
        (hW.mono fun i hi ↦ (hrows i.1 i.2 hi).1)
  · apply (leastPackageCompiler_spec hUI _ _ _ _ _ _ _ _).mp
    exact (leastPackage_iff_check hUI _ _ _ _ _ _ _ _).mpr
      ⟨ofRow I U hI0 B T, embed I U hI0 Q, hcheck⟩

end Pigeonhole_Principle.RandomBlock
