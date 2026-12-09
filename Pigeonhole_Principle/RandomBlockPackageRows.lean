module

public import Pigeonhole_Principle.RandomBlockPackageCompiler

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

theorem exists_leastPackage_witness_rows
    (hI : ModelsFirstOrderISigma 1 M)
    (p c S y K I W Kg G Kf F r a w : M)
    (hr : r < S) (ha : a < c) (hw : GraphWitness p r a w)
    (hf : ∀ i < I, bitM W i = 1 → seqAt Kf F i < y)
    (hmatch : ∀ i < I, bitM W i = 1 →
      seqAt K (seqAt Kg G i) r = seqAt Kf F i) :
    ∃ B A T Q : M, A < exp2 (B * I) ∧ T < exp2 (B * I) ∧
      ∀ i < I, bitM W i = 1 →
        seqAt B A i < c ∧ ∀ v,
          LeastPackageCheck p c S y K (seqAt Kg G i) (seqAt Kf F i)
            (seqAt B A i) (seqAt B T i) Q v := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let B : M := mPair a (mPair r w) + 1
  have hD : Delta0Definable (fun z : Fin 3 → M ↦
      PackageCheck p c S y K (seqAt Kg G (z 0)) (seqAt Kf F (z 0)) (z 1) (z 2)) :=
    (packageCheck_delta0 hI0).comp
      ![fun _ ↦ p, fun _ ↦ c, fun _ ↦ S, fun _ ↦ y, fun _ ↦ K,
        fun z : Fin 3 → M ↦ seqAt Kg G (z 0), fun z ↦ seqAt Kf F (z 0),
        fun z ↦ z 1, fun z ↦ z 2]
      (by intro j; fin_cases j
          · exact .const p
          · exact .const c
          · exact .const S
          · exact .const y
          · exact .const K
          · exact .seqEntry hI0 (.const Kg) (.const G) (.var 0)
          · exact .seqEntry hI0 (.const Kf) (.const F) (.var 0)
          · exact .var 1
          · exact .var 2)
  obtain ⟨T, Q, hT, hTrow⟩ := exists_coded_least_pi1_witnesses hI hD I W B (by
    intro i hi hWi
    refine ⟨mPair a (mPair r w), ExpArith.lt_add_one _, ?_⟩
    exact (package_pair hI0 p c S y K (seqAt Kg G i) (seqAt Kf F i) a r w).mpr
      ⟨hf i hi hWi, hr, ha, hmatch i hi hWi, hw⟩)
  have hOut : Delta0Function (fun z : Fin 1 → M ↦ mUnpair1 (seqAt B T (z 0))) :=
    .unpairLeft hI0 (.seqEntry hI0 (.const B) (.const T) (.var 0))
  obtain ⟨A, hA, hArow⟩ := hOut.exists_seq_code hI0 B I (fun i _hi ↦
    lt_of_le_of_lt (mUnpair1_le hI0 _) (seqAt_lt hI0 B T i))
  refine ⟨B, A, T, Q, hA, hT, fun i hi hWi ↦ ?_⟩
  obtain ⟨_hq, hpack, href⟩ := hTrow i hi hWi
  have houtput : seqAt B A i = mUnpair1 (seqAt B T i) := hArow i hi
  have hbound := (package_iff p c S y K (seqAt Kg G i)
    (seqAt Kf F i) (seqAt B T i)).mp hpack
  refine ⟨by rw [houtput]; exact hbound.2.2.1, fun v ↦ ?_⟩
  exact ⟨houtput.symm, hpack v, href⟩

theorem exists_leastPackage_output_row
    (hI : ModelsFirstOrderISigma 1 M)
    (p c S y K I W Kg G Kf F r a w : M)
    (hr : r < S) (ha : a < c) (hw : GraphWitness p r a w)
    (hf : ∀ i < I, bitM W i = 1 → seqAt Kf F i < y)
    (hmatch : ∀ i < I, bitM W i = 1 →
      seqAt K (seqAt Kg G i) r = seqAt Kf F i) :
    ∃ B A : M, A < exp2 (B * I) ∧
      ∀ i < I, bitM W i = 1 →
        seqAt B A i < c ∧ Randomness.UniversalGraph (seqAt Kf F i) (seqAt B A i)
          (leastPackageCompiler.{u}.eval ![p, c, S, y, K, seqAt Kg G i]) := by
  obtain ⟨B, A, T, Q, hA, _hT, hrow⟩ :=
    exists_leastPackage_witness_rows hI p c S y K I W Kg G Kf F r a w hr ha hw hf hmatch
  refine ⟨B, A, hA, fun i hi hWi ↦ ?_⟩
  obtain ⟨ha, hcheck⟩ := hrow i hi hWi
  refine ⟨ha, (leastPackageCompiler_spec hI p c S y K _ _ _).mp ?_⟩
  exact (leastPackage_iff_check hI p c S y K _ _ _).mpr ⟨seqAt B T i, Q, hcheck⟩

end Pigeonhole_Principle.RandomBlock
