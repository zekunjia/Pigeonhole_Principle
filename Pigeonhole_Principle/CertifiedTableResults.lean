module

public import Pigeonhole_Principle.CertifiedTableExistence
public import Pigeonhole_Principle.CertifiedTableFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem certified_table_has_pi_formula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (hρ : ρ.IsPi (n + 1)) (hα : α.IsPi n) :
    ∃ ψ : FOFormula (p + 5), ψ.IsPi (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A W T C : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) W) T) C) ↔
          CertifiedTable ρ α v a A W T C :=
  exists_certifiedTable_formula ρ α hρ hα

theorem certified_table_bits_eq_witness_pairs {M : Type*} [ExpArith M] {p : ℕ}
    (hI0 : ModelsISigma 0 M ∅) {ρ : FOFormula (p + 2)}
    {α : FOFormula (p + 3)} {v : Fin p → M} {a A W T C : M}
    (hneg : ∀ x z : M, (¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t))
    (hT : CertifiedTable ρ α v a A W T C) :
    {q : M | bitM T q = 1} =
      {q : M | ∃ x < a, ∃ z < W, bitM A x = 1 ∧
        FOHolds ρ (Fin.snoc (Fin.snoc v x) z) ∧ mPair x z = q} ∧
    {x : M | ∃ z : M, bitM T (mPair x z) = 1} =
      {x : M | (x < a ∧ bitM A x = 1) ∧
        ∃ z < W, FOHolds ρ (Fin.snoc (Fin.snoc v x) z)} := by
  have hexact := hT.exact hneg
  exact ⟨hexact.set_eq, hexact.domain_set_eq hI0⟩

theorem exists_certified_table_on_coded_domain {M : Type*} [ExpArith M] {n p : ℕ}
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1))
    (α : FOFormula (p + 3)) (hα : α.IsPi n) (v : Fin p → M)
    (hneg : ∀ x z : M, (¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t))
    (a A W : M) : ∃ T C : M, CertifiedTable ρ α v a A W T C :=
  exists_certifiedTable hI ρ hρ α hα v hneg a A W

theorem exists_uniform_certified_table_formula {n p : ℕ} (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    ∃ (α : FOFormula (p + 3)) (ψ : FOFormula (p + 5)),
      α.IsPi n ∧ ψ.IsPi (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A W : M),
        (∀ x z : M, (¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
          ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t)) ∧
        (∀ T C : M,
          FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) W) T) C) ↔
            CertifiedTable ρ α v a A W T C) ∧
        (∀ T C : M, CertifiedTable ρ α v a A W T C → ExactWitnessTable ρ v a A W T) ∧
        (∃ T C : M, CertifiedTable ρ α v a A W T C) := by
  obtain ⟨α, hα, hneg⟩ := exists_uniform_negative_matrix.{u} ρ hρ
  obtain ⟨ψ, hψ, hψiff⟩ := exists_certifiedTable_formula.{u} ρ α hρ hα
  refine ⟨α, ψ, hα, hψ, fun M _ hI v a A W ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hn : ∀ x z : M, (¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t) :=
    fun x z ↦ hneg M hI0 (Fin.snoc (Fin.snoc v x) z)
  exact ⟨hn, hψiff M hI v a A W, fun _ _ ht ↦ ht.exact hn,
    exists_certifiedTable hI ρ hρ α hα v hn a A W⟩

end Pigeonhole_Principle
