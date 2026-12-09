module

public import Pigeonhole_Principle.PartitionWidthTransferTables
public import Pigeonhole_Principle.PartitionDomainTransfer

@[expose] public section

namespace Pigeonhole_Principle.PartitionSystem

open ExpArith ComparisonFormula PartitionWidthTransfer

universe u

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N] {e : M → N}

theorem map_cutoff_trans (P : PartitionSystem (n + 1) M)
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hcof : IsCofinalMap e)
    (B : N) {x y z : N} (hx : x < e P.size) (hy : y < e P.size)
    (hz : z < e P.size) (hxy : (P.system.map he).Cutoff B x y)
    (hyz : (P.system.map he).Cutoff B y z) : (P.system.map he).Cutoff B x z := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  obtain ⟨B', hB⟩ := hcof B
  obtain ⟨T, hTM, hTN⟩ := exists_simultaneous_pairWitnessTable hM hN he
    P.system.formula P.system.isPi P.system.values P.size B'
  have hsource : ∀ C ≤ B', ∀ u < P.size, ∀ v < P.size, ∀ w < P.size,
      TableCutoff T C u v → TableCutoff T C v w → TableCutoff T C u w := by
    intro C hC u hu v hv w hw huv hvw
    exact (hTM.cutoff_iff hC hu hw).mpr
      (P.cutoff_trans C hu hv hw ((hTM.cutoff_iff hC hu hv).mp huv)
        ((hTM.cutoff_iff hC hv hw).mp hvw))
  have htarget := table_transitive_transfer he hM0 hN0 P.size T B' hsource
  exact (hTN.cutoff_iff hB hx hz).mp (htarget B hB x hx y hy z hz
    ((hTN.cutoff_iff hB hx hy).mpr hxy) ((hTN.cutoff_iff hB hy hz).mpr hyz))

def mapCofinal (P : PartitionSystem (n + 1) M)
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hcof : IsCofinalMap e) :
    PartitionSystem (n + 1) N where
  system := P.system.map he
  size := e P.size
  two_le_size := by
    have h := (he.le_iff 2 P.size).mp P.two_le_size
    have htwo : e (2 : M) = (2 : N) := he.map_natCast 2
    rwa [htwo] at h
  domain_iff := P.map_domain_iff he
    ((modelsFirstOrderISigma_iff 0 M).mp hM.zero)
    ((modelsFirstOrderISigma_iff 0 N).mp hN.zero)
  cutoff_trans := P.map_cutoff_trans hM hN he hcof

@[simp] theorem mapCofinal_system (P : PartitionSystem (n + 1) M)
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hcof : IsCofinalMap e) :
    (P.mapCofinal hM hN he hcof).system = P.system.map he := rfl

@[simp] theorem mapCofinal_size (P : PartitionSystem (n + 1) M)
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hcof : IsCofinalMap e) :
    (P.mapCofinal hM hN he hcof).size = e P.size := rfl

theorem mapCofinal_width (P : PartitionSystem (n + 1) M)
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hcof : IsCofinalMap e)
    {b : M} (hwidth : P.WidthAtMost b) :
    (P.mapCofinal hM hN he hcof).WidthAtMost (e b) := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  intro B
  obtain ⟨B', hB⟩ := hcof B
  obtain ⟨T, hTM, hTN⟩ := exists_simultaneous_pairWitnessTable hM hN he
    P.system.formula P.system.isPi P.system.values P.size B'
  have hsource : ∀ C ≤ B', ∃ A : M,
      IsClassRepresentatives P.size (TableCutoff T C) A ∧ cardMask P.size A ≤ b := by
    intro C hC
    obtain ⟨A, hA, hcard⟩ := hwidth C
    exact ⟨A, hA.congr_on (fun x hx y hy ↦ (hTM.cutoff_iff hC hx hy).symm), hcard⟩
  obtain ⟨A, hA, hcard⟩ := (table_width_transfer he hM0 hN0 P.size T B' b hsource) B hB
  exact ⟨A, hA.congr_on (fun x hx y hy ↦ hTN.cutoff_iff hB hx hy), hcard⟩

theorem exists_partition_of_bounded_width_in_cofinal_extension (P : PartitionSystem (n + 1) M)
    (hM : ModelsFirstOrderISigma (n + 1) M)
    (hN : ModelsFirstOrderISigma (n + 1) N)
    (he : IsSigmaElementary (n + 2) e) (hcof : IsCofinalMap e)
    {b : M} (hwidth : P.WidthAtMost b) :
    ∃ Q : PartitionSystem (n + 1) N,
      Q.system = P.system.map he ∧ Q.size = e P.size ∧ Q.WidthAtMost (e b) :=
  ⟨P.mapCofinal hM hN he hcof, rfl, rfl, P.mapCofinal_width hM hN he hcof hwidth⟩

end Pigeonhole_Principle.PartitionSystem
