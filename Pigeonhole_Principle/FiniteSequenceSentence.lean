module

public import Pigeonhole_Principle.IndexedLists
public import Pigeonhole_Principle.FoundationCompletenessBridge
public import Pigeonhole_Principle.FullArithmeticDefinability

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered
open ExpArith SeparatorDiagonal FirstOrderProof
universe u
variable {M : Type u} [ExpArith M]

noncomputable def packedAt : UniformBoundedPredicate.{u} 3 :=
  ((UniformBoundedPredicate.lt (.var 1) (UniformBoundedFunction.var 0).unpairLeft)).and
    (UniformBoundedPredicate.eq (UniformBoundedFunction.seq (UniformBoundedFunction.var 0).unpairRight.unpairLeft
        (UniformBoundedFunction.var 0).unpairRight.unpairRight (.var 1)) (.var 2))

noncomputable def finiteSequenceSentence (F : FOFormula 2) : FOFormula 0 :=
  ((F.renameVars ![1,2]).iff packedAt.{u}.formula).all.all.ex

theorem holds_finiteSequenceSentence (h0 : ModelsISigma 0 M ∅) (F : FOFormula 2) :
    FOHolds (finiteSequenceSentence.{u} F) (Fin.elim0 : Fin 0 → M) ↔
      ∃ s : CodedList M, ∀ i x : M, FOHolds F ![i,x] ↔ At s i x := by
  let v (c i x : M) : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) c) i) x
  have one (c i x : M) : FOHolds ((F.renameVars ![1,2]).iff packedAt.{u}.formula) (v c i x) ↔
      (FOHolds F ![i,x] ↔ At (unpack c) i x) := by
    rw [FOHolds,L2Formula.holds_iff,L2Formula.holds_renameVars]
    have hvec : v c i x ∘ (![1,2] : Fin 2 → Fin 3) = ![i,x] := by ext j; fin_cases j <;> rfl
    rw [hvec]
    have hv : v c i x = ![c,i,x] := by ext j; fin_cases j <;> rfl
    rw [hv]
    apply iff_congr Iff.rfl ((packedAt.holds_iff h0 ![c,i,x]).trans ?_)
    simp only [packedAt,UniformBoundedPredicate.eval_and,UniformBoundedPredicate.eval_lt,UniformBoundedPredicate.eval_eq]
    rfl
  rw [finiteSequenceSentence,FOHolds,L2Formula.holds_ex]
  constructor
  · rintro ⟨c,all⟩
    exact ⟨unpack c,fun i x ↦ (one c i x).mp (all i x)⟩
  · rintro ⟨s,all⟩
    exact ⟨pack s,fun i x ↦ (one (pack s) i x).mpr (by rw [unpack_pack h0]; exact all i x)⟩

def paTheory : FirstOrderProof.Theory :=
  ExpArithmeticTheory ∪ {σ | ∃ (m : ℕ) (φ : FOFormula (m+1)), σ = allVariables (inductionInstance φ)}

theorem models_paTheory : ModelsTheory paTheory M ↔ ModelsFirstOrderPA M := by
  constructor
  · intro h m φ v
    exact (holds_inductionInstance_iff φ v).mp ((holds_allVariables _).mp (h _ (Or.inr ⟨m,φ,rfl⟩)) v)
  · intro h σ hs
    rcases hs with base|⟨m,φ,rfl⟩
    · exact modelsExpArithmeticTheory M σ base
    · exact (holds_allVariables _).mpr (fun v ↦ (holds_inductionInstance_iff φ v).mpr (h φ v))

theorem proves_finiteSequence (F : FOFormula 2)
    (h : ∀ (M : Type) [ExpArith M], ModelsFirstOrderPA M →
      ∃ s : CodedList M, ∀ i x, FOHolds F ![i,x] ↔ At s i x) :
    FoundationBridge.CalculusProvable paTheory (finiteSequenceSentence.{0} F) := by
  apply FoundationBridge.calculusProvable_of_semantic (fun _ hψ ↦ Or.inl hψ)
  intro M _ hm
  have pa : ModelsFirstOrderPA M := models_paTheory.mp hm
  exact (holds_finiteSequenceSentence pa.isSigma0 F).mpr (h M pa)

end Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered
