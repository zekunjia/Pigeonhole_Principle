module

public import Pigeonhole_Principle.OracleIdealModels

@[expose] public section

namespace Pigeonhole_Principle

variable {M : Type*} [ExpArith M]

def SecondOrderUnion (S : ℕ → Set (Set M)) : Set (Set M) := {A | ∃ n, A ∈ S n}

omit [ExpArith M] in
theorem secondOrderUnion_finite_parameters {S : ℕ → Set (Set M)}
    (hS : Monotone S) {k : ℕ} (A : Fin k → Set M)
    (hA : ∀ j, A j ∈ SecondOrderUnion S) :
    ∃ n : ℕ, ∀ j, A j ∈ S n := by
  classical
  choose stage hstage using hA
  refine ⟨Finset.univ.sup stage, fun j ↦ ?_⟩
  exact hS (Finset.le_sup (Finset.mem_univ j)) (hstage j)

theorem modelsISigma_secondOrderUnion {S : ℕ → Set (Set M)} {r : ℕ}
    (hS : Monotone S) (hI : ∀ n, ModelsISigma r M (S n)) :
    ModelsISigma r M (SecondOrderUnion S) := by
  intro m k φ hφ v A hA
  obtain ⟨n, hn⟩ := secondOrderUnion_finite_parameters hS A hA
  exact hI n φ hφ v A hn

theorem modelsDelta1CA_secondOrderUnion {S : ℕ → Set (Set M)}
    (hS : Monotone S) (hCA : ∀ n, ModelsDelta1CA M (S n)) :
    ModelsDelta1CA M (SecondOrderUnion S) := by
  intro m k φ ψ hφ hψ v A hA heq
  obtain ⟨n, hn⟩ := secondOrderUnion_finite_parameters hS A hA
  exact ⟨n, hCA n φ ψ hφ hψ v A hn heq⟩

theorem modelsRCA0_secondOrderUnion {S : ℕ → Set (Set M)}
    (hS : Monotone S) (hR : ∀ n, ModelsRCA0 M (S n)) :
    ModelsRCA0 M (SecondOrderUnion S) :=
  ⟨⟨modelsISigma_secondOrderUnion hS (fun n ↦ (hR n).1.1),
      modelsDelta1CA_secondOrderUnion hS (fun n ↦ (hR n).1.2)⟩,
    modelsISigma_secondOrderUnion hS (fun n ↦ (hR n).2)⟩

omit [ExpArith M] in
theorem secondOrderUnion_countable {S : ℕ → Set (Set M)}
    (hS : ∀ n, (S n).Countable) : (SecondOrderUnion S).Countable := by
  have heq : SecondOrderUnion S = ⋃ n : ℕ, S n := by
    ext A
    simp only [SecondOrderUnion, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [heq]
  exact Set.countable_iUnion hS

end Pigeonhole_Principle
