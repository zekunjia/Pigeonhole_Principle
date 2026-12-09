module

public import Pigeonhole_Principle.OracleTraceCollection
public import Pigeonhole_Principle.OracleProgramEvaluation

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem Computes.all (hI : ModelsOracleISigma 1 M Z)
    {a p x b : M} {P : M → Prop} (ha : Computes Z a x b)
    (hbody : ∀ j < b, Computes Z p (mPair j x) (truthValue (P j))) :
    Computes Z (binary 12 a p) x (truthValue (∀ j < b, P j)) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  by_cases hP : ∀ j < b, P j
  · have hout : truthValue (M := M) (∀ j < b, P j) = 1 := (truthValue_eq_one _).mpr hP
    rw [hout]
    obtain ⟨B, T, hT, hvalues⟩ := exists_commonTrace hI
      (Delta0Function.pair hI0 (.var 0) (.const x)) b p 1 (by
        intro j hj
        simpa only [Matrix.cons_val_zero, (truthValue_eq_one (M := M) (P j)).mpr (hP j hj)] using hbody j hj)
    obtain ⟨C, U, hU, hbound⟩ := ha
    obtain ⟨D, W, hW, hUV, hTV⟩ := hU.union hI0 hT
    have hvb := hUV _ _ _ hbound
    have hvp (j : M) (hj : j < b) : Value D W p (mPair j x) 1 := hTV _ _ _ (hvalues j hj)
    apply hW.adjoin hI0
    refine ⟨node_pos 12 _, 12, tag_node hI0 _ _, ?_⟩
    change ∃ b' < D, Value D W (left (binary 12 a p)) x b' ∧
      ((1 = (1 : M) ∧ ∀ j < b', ∃ v < D, Value D W (right (binary 12 a p)) (mPair j x) v ∧ v ≠ 0) ∨
        (1 = (0 : M) ∧ ∃ j < b', Value D W (right (binary 12 a p)) (mPair j x) 0))
    rw [left_binary hI0, right_binary hI0]
    exact ⟨b, hvb.output_lt hI0, hvb, Or.inl ⟨rfl, fun j hj ↦
      ⟨1, (hvp j hj).output_lt hI0, hvp j hj, one_ne_zero⟩⟩⟩
  · have hout : truthValue (M := M) (∀ j < b, P j) = 0 := (truthValue_eq_zero _).mpr hP
    rw [hout]
    push Not at hP
    obtain ⟨j, hj, hPj⟩ := hP
    have hp : Computes Z p (mPair j x) 0 := by
      simpa only [(truthValue_eq_zero (M := M) (P j)).mpr hPj] using hbody j hj
    obtain ⟨B, T, hT, hbound⟩ := ha
    obtain ⟨C, U, hU, hzero⟩ := hp
    obtain ⟨D, W, hW, hTV, hUV⟩ := hT.union hI0 hU
    have hvb := hTV _ _ _ hbound
    have hvz := hUV _ _ _ hzero
    apply hW.adjoin hI0
    refine ⟨node_pos 12 _, 12, tag_node hI0 _ _, ?_⟩
    change ∃ b' < D, Value D W (left (binary 12 a p)) x b' ∧
      ((0 = (1 : M) ∧ ∀ j < b', ∃ v < D, Value D W (right (binary 12 a p)) (mPair j x) v ∧ v ≠ 0) ∨
        (0 = (0 : M) ∧ ∃ j < b', Value D W (right (binary 12 a p)) (mPair j x) 0))
    rw [left_binary hI0, right_binary hI0]
    exact ⟨b, hvb.output_lt hI0, hvb, Or.inr ⟨rfl, j, hj, hvz⟩⟩

theorem Computes.ex (hI : ModelsOracleISigma 1 M Z)
    {a p x b : M} {P : M → Prop} (ha : Computes Z a x b)
    (hbody : ∀ j < b, Computes Z p (mPair j x) (truthValue (P j))) :
    Computes Z (binary 13 a p) x (truthValue (∃ j < b, P j)) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  by_cases hP : ∃ j < b, P j
  · have hout : truthValue (M := M) (∃ j < b, P j) = 1 := (truthValue_eq_one _).mpr hP
    rw [hout]
    obtain ⟨j, hj, hPj⟩ := hP
    have hp : Computes Z p (mPair j x) 1 := by
      simpa only [(truthValue_eq_one (M := M) (P j)).mpr hPj] using hbody j hj
    obtain ⟨B, T, hT, hbound⟩ := ha
    obtain ⟨C, U, hU, hone⟩ := hp
    obtain ⟨D, W, hW, hTV, hUV⟩ := hT.union hI0 hU
    have hvb := hTV _ _ _ hbound
    have hvo := hUV _ _ _ hone
    apply hW.adjoin hI0
    refine ⟨node_pos 13 _, 13, tag_node hI0 _ _, ?_⟩
    change ∃ b' < D, Value D W (left (binary 13 a p)) x b' ∧
      ((1 = (1 : M) ∧ ∃ j < b', ∃ v < D, Value D W (right (binary 13 a p)) (mPair j x) v ∧ v ≠ 0) ∨
        (1 = (0 : M) ∧ ∀ j < b', Value D W (right (binary 13 a p)) (mPair j x) 0))
    rw [left_binary hI0, right_binary hI0]
    exact ⟨b, hvb.output_lt hI0, hvb, Or.inl ⟨rfl, j, hj, 1, hvo.output_lt hI0, hvo, one_ne_zero⟩⟩
  · have hout : truthValue (M := M) (∃ j < b, P j) = 0 := (truthValue_eq_zero _).mpr hP
    rw [hout]
    have hn (j : M) (hj : j < b) : ¬ P j := fun hp ↦ hP ⟨j, hj, hp⟩
    obtain ⟨B, T, hT, hvalues⟩ := exists_commonTrace hI
      (Delta0Function.pair hI0 (.var 0) (.const x)) b p 0 (by
        intro j hj
        simpa only [Matrix.cons_val_zero, (truthValue_eq_zero (M := M) (P j)).mpr (hn j hj)] using hbody j hj)
    obtain ⟨C, U, hU, hbound⟩ := ha
    obtain ⟨D, W, hW, hUV, hTV⟩ := hU.union hI0 hT
    have hvb := hUV _ _ _ hbound
    have hvp (j : M) (hj : j < b) : Value D W p (mPair j x) 0 := hTV _ _ _ (hvalues j hj)
    apply hW.adjoin hI0
    refine ⟨node_pos 13 _, 13, tag_node hI0 _ _, ?_⟩
    change ∃ b' < D, Value D W (left (binary 13 a p)) x b' ∧
      ((0 = (1 : M) ∧ ∃ j < b', ∃ v < D, Value D W (right (binary 13 a p)) (mPair j x) v ∧ v ≠ 0) ∨
        (0 = (0 : M) ∧ ∀ j < b', Value D W (right (binary 13 a p)) (mPair j x) 0))
    rw [left_binary hI0, right_binary hI0]
    exact ⟨b, hvb.output_lt hI0, hvb, Or.inr ⟨rfl, hvp⟩⟩

end Pigeonhole_Principle.OracleProgram
