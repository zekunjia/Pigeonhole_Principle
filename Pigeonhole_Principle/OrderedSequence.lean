module

public import Pigeonhole_Principle.IndexedLists
public import Pigeonhole_Principle.IndexedOutcomes

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered

open ExpArith SeparatorDiagonal

universe u

def OrderedSequenceProperty (φ : FOFormula 1) : Prop :=
  ∀ (M : Type u) [ExpArith M] (_hPA : ModelsFirstOrderPA M),
    ∃ s : CodedList M, (∀ i x : M, FOHolds φ ![mPair i x] ↔ At s i x) ∧
      ∀ t : CodedList M, s.Prefix t →
        ∃ (N : Type u) (alg : ExpArith N), let _ := alg
          ∃ (_ : ModelsFirstOrderPA N) (f : M → N), IsSigmaElementary 1 f ∧ InitialImage f ∧
            ∀ i x : N, FOHolds φ ![mPair i x] ↔ At (t.map f) i x

theorem exists_ordered_sequence : ∃ φ : FOFormula 1, φ.IsSigma 2 ∧ OrderedSequenceProperty.{u} φ := by
  obtain ⟨φ,hφ,raw⟩ := exists_indexed_outcome.{u}
  refine ⟨φ,hφ,?_⟩
  intro M _ hM
  obtain ⟨s,ok,truth,extend⟩ := raw M hM
  have index : Indexed s := by
    have h := (indexTest_iff _).mp ok
    rwa [unpack_pack hM.isSigma0] at h
  refine ⟨decode_list hM.isSigma0 s,fun i x ↦ (truth _).trans (occurs_pair_decode hM.isSigma0 index i x),?_⟩
  intro t hp
  have ok' : indexTest.eval ![pack (encode_list hM.isSigma0 t)] := by
    rw [indexTest_iff,unpack_pack hM.isSigma0]
    exact encode_indexed hM.isSigma0 t
  obtain ⟨N,alg,hN⟩ := extend _ (decode_prefix hM.isSigma0 index hp) ok'
  let _ : ExpArith N := alg
  obtain ⟨pa,f,elem,endf,truth'⟩ := hN
  exact ⟨N,alg,pa,f,elem,endf,fun i x ↦ (truth' _).trans (occurs_mapped_encode hM.isSigma0 pa.isSigma0 elem t i x)⟩

end Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered
