module

public import Pigeonhole_Principle.TreeCertificateRequests
public import Pigeonhole_Principle.TreeCertificateKraft
public import Pigeonhole_Principle.RandomnessSchemes

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

namespace Randomness

theorem treeCertificateProgram_isTest {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {p e : M} (ht : TreeTest p Z)
    (hprogram : ∀ i σ w : M, Cert e Z i σ w ↔ TreeRequest Z p i σ w) : Test e Z := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  intro i K c W d k hlist _hWitnessBound hcert
  let owner : M → M := fun h ↦ mUnpair1 (seqAt W d h)
  have howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)) :=
    .unpairLeft hI0 (.seq hI0 (.const W) (.const d) (.var 0))
  have hE (h : M) (_hh : h < k) : owner h < exp2 W :=
    lt_of_le_of_lt (mUnpair1_le hI0 _) (seqAt_lt hI0 W d h)
  have hT : OracleSigmaDefinable 1 Z (fun v : Fin 2 → M ↦ TreeUnion p Z (i + 1) (v 0) (v 1)) :=
    (OracleSigmaDefinable.comp (treeUnion_sigma1 hI0 Z)
      ![fun _ : Fin 2 → M ↦ p, fun _ ↦ i + 1, fun v ↦ v 0, fun v ↦ v 1]
      (by intro j; fin_cases j
          · exact .const p
          · exact .const (i + 1)
          · exact .var 0
          · exact .var 1)).congr (fun _ ↦ Iff.rfl)
  have hrequests (h : M) (hh : h < k) :=
    (treeRequest_iff hI ht.1 i (seqAt K c h) (seqAt W d h)).mp
      ((hprogram i _ _).mp (hcert h hh))
  apply BinaryTree.tree_certificate_kraft hI hT i K c k (exp2 W) owner howner hlist hE
  · exact ht.union_isTree (i + 1)
  · intro d₀ d₁ hdd σ hσ
    exact TreeUnion.mono hdd hσ
  · intro d₀
    obtain ⟨L, A, hA, hbound⟩ := ht.2.2 (i + 1) d₀
    exact ⟨L, A, hA, hbound⟩
  · intro h hh
    exact (hrequests h hh).2.1
  · intro h hh
    exact (hrequests h hh).2.2

theorem TreeTest.exists_certificateTest {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {p : M} (ht : TreeTest p Z) :
    ∃ e : M, Test e Z ∧ ∀ (Y : Set M) (i j : M),
      BinaryTree.IsPath (ProgramTree p Z (i + 1) j) Y → Component e Z i Y := by
  obtain ⟨e, he⟩ := exists_treeCertificateProgram hI p
  refine ⟨e, treeCertificateProgram_isTest hI ht he, fun Y i j hpath ↦ ?_⟩
  obtain ⟨σ, w, hσY, hreq⟩ := treeRequest_covers_path hI ht.1 hpath
  exact ⟨σ, w, hσY, (he i σ w).mpr hreq⟩

theorem Rand.sourceRandom {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (hr : Rand Y Z) : SourceRandom Y Z := by
  intro p hp
  obtain ⟨e, he, hcover⟩ := hp.exists_certificateTest hI
  obtain ⟨i, hi⟩ := hr e he
  exact ⟨i + 1, fun j hj ↦ hi (hcover Y i j hj)⟩

theorem rand_iff_sourceRandom {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (hY : Amenable Y) : Rand Y Z ↔ SourceRandom Y Z :=
  ⟨fun hr ↦ hr.sourceRandom hI, fun hr ↦ hr.rand hI hY⟩

theorem modelsRAN_iff_certificateRAN {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮) :
    ModelsRAN M 𝒮 ↔ ModelsCertificateRAN M 𝒮 := by
  constructor
  · intro h Z hZ
    obtain ⟨Y, hY, hr⟩ := h Z hZ
    exact ⟨Y, hY, hr.rand (oracleISigma_of_rca0 hR hZ) (amenable_of_rca0 hR hY)⟩
  · intro h Z hZ
    obtain ⟨Y, hY, hr⟩ := h Z hZ
    exact ⟨Y, hY, hr.sourceRandom (oracleISigma_of_rca0 hR hZ)⟩

end Randomness

/-- Over RCA₀, a set is 2-random relative to an oracle exactly when it passes every relative
randomness test presented by certificates for finite binary strings. -/
theorem certificate_random_iff_tree_random {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮)
    {Y Z : Set M} (hY : Y ∈ 𝒮) (hZ : Z ∈ 𝒮) :
    Randomness.Rand Y Z ↔ Randomness.SourceRandom Y Z :=
  Randomness.rand_iff_sourceRandom (oracleISigma_of_rca0 hR hZ) (amenable_of_rca0 hR hY)

end Pigeonhole_Principle
