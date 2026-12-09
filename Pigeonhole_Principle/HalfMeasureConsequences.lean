module

public import Pigeonhole_Principle.HalfMeasureTreeTheory

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees.HalfSyntax

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree SecondOrderProof Randomness
universe u

noncomputable def scheme : SecondOrderProof.Theory :=
  {θ | ∃ (p q : ℕ) (φ : OracleFormula (p+1)) (ψ : OracleFormula (q+1)),
    φ.IsSigma 2 ∧ ψ.IsPi 2 ∧ θ = instanceSentence.{u} φ ψ}

noncomputable def theory : SecondOrderProof.Theory := RCA0Theory ∪ scheme.{u}

variable {M : Type u} [ExpArith M]

omit [ExpArith M] in
private theorem append_one {p : ℕ} (a : Fin p → M) (x : Fin 1 → M) :
    Fin.append a x = Fin.snoc a (x 0) := by
  ext i
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact Fin.append_right a x 0
  | cast j => rw [Fin.snoc_castSucc]; exact Fin.append_left a x j

theorem models_theory (S : Set (Set M)) :
    SecondOrderProof.ModelsTheory theory.{u} M S ↔ ModelsRCA0 M S ∧ ModelsHalfWWKL M S := by
  constructor
  · intro h
    have rca := (modelsRCA0Theory_iff S).mp (fun φ hφ ↦ h φ (Or.inl hφ))
    refine ⟨rca,?_⟩
    rintro Z hz T ⟨p,a,φ,hφ,ep⟩ ⟨q,b,ψ,hψ,eq⟩ ht hp
    have ep' (x : M) : x ∈ sectionSet φ a Z ↔ T x := by
      change OracleHolds φ (Fin.snoc a x) Z ↔ T x
      simpa only [append_one,Matrix.cons_val_zero] using ep ![x]
    have eq' (x : M) : x ∈ sectionSet ψ b Z ↔ T x := by
      change OracleHolds ψ (Fin.snoc b x) Z ↔ T x
      simpa only [append_one,Matrix.cons_val_zero] using eq ![x]
    have same : (fun x ↦ x ∈ sectionSet φ a Z) = T := funext fun x ↦ propext (ep' x)
    have spec := (holds_instance φ ψ rca).mp (h _ (Or.inr ⟨p,q,φ,ψ,hφ,hψ,rfl⟩)) Z hz a b
      (fun x ↦ (ep' x).trans (eq' x).symm)
    rw [same] at spec
    exact spec ht hp
  · rintro ⟨rca,ww⟩ θ (h|⟨p,q,φ,ψ,hφ,hψ,rfl⟩)
    · exact (modelsRCA0Theory_iff S).mpr rca _ h
    · apply (holds_instance φ ψ rca).mpr
      intro Z hz a b eq ht hp
      apply ww Z hz _ _ _ ht hp
      · exact ⟨p,a,φ,hφ,fun x ↦ by rw [append_one]; rfl⟩
      · exact ⟨q,b,ψ,hψ,fun x ↦ by rw [append_one]; exact (eq _).symm⟩

end Pigeonhole_Principle.HalfMeasureTrees.HalfSyntax

namespace Pigeonhole_Principle.FirstOrderComparison

open Randomness

noncomputable def halfWWKLConsequences : Set (FOFormula 0) := Th₁ HalfMeasureTrees.HalfSyntax.theory.{0}

theorem h_subset_halfWWKL : H ⊆ halfWWKLConsequences := by
  intro φ h
  apply HenkinBridge.calculusProvable_of_semantic (fun _ hx ↦ Or.inl (SecondOrderProof.arithmeticTheory_subset_rca0 hx))
  intro M _ S hm
  obtain ⟨rca,half⟩ := (HalfMeasureTrees.HalfSyntax.models_theory S).mp hm
  exact HenkinBridge.calculusProvable_sound h ((SecondOrderProof.modelsRCA0RANTheory_iff S).mpr
    ⟨rca,HalfMeasureTrees.halfWWKL_implies_RAN rca half⟩)

theorem w_subset_halfWWKL : W ⊆ halfWWKLConsequences := by
  intro φ h
  apply HenkinBridge.calculusProvable_of_semantic (fun _ hx ↦ Or.inl (SecondOrderProof.arithmeticTheory_subset_rca0 hx))
  intro M _ S hm
  obtain ⟨rca,half⟩ := (HalfMeasureTrees.HalfSyntax.models_theory S).mp hm
  have hi : ModelsFirstOrderISigma 1 M := ModelsOracleISigma.firstOrder
    (oracleISigma_of_rca0 rca (ModelsDelta1CA.empty_mem rca.1.2))
  exact FoundationBridge.calculusProvable_sound h (models_W_iff.mpr ⟨hi,HalfMeasureTrees.halfWWKL_implies_WPHP rca half⟩)

theorem h_strictly_below_halfWWKL : H ⊂ halfWWKLConsequences := by
  apply Set.ssubset_iff_subset_ne.mpr ⟨h_subset_halfWWKL,?_⟩
  intro eq
  have sub : W ⊆ H := eq.symm ▸ w_subset_halfWWKL
  exact g_not_subset_h (g_subset_w.trans sub)

end Pigeonhole_Principle.FirstOrderComparison
