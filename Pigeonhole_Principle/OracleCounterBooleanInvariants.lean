module

public import Pigeonhole_Principle.OracleCounterRoutineLoops
public import Pigeonhole_Principle.OracleProgramEvaluation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

namespace OracleDelta0Definable

theorem truthValue_graph {r : ℕ} {P : (Fin r → M) → Prop}
    (hP : OracleDelta0Definable Z P) :
    OracleDelta0Definable Z (fun v : Fin (r + 1) → M ↦
      OracleProgram.truthValue (P (fun i ↦ v i.castSucc)) = v (Fin.last r)) := by
  have hp := hP.reindex Fin.castSucc
  have h1 : OracleDelta0Definable Z (fun v : Fin (r + 1) → M ↦
      (1 : M) = v (Fin.last r)) := .of_delta0 ((Delta0Function.const 1).eq (.var (Fin.last r)))
  have h0 : OracleDelta0Definable Z (fun v : Fin (r + 1) → M ↦
      (0 : M) = v (Fin.last r)) := .of_delta0 ((Delta0Function.const 0).eq (.var (Fin.last r)))
  refine ((hp.and h1).or (hp.not.and h0)).congr fun v ↦ ?_
  by_cases h : P (fun i ↦ v i.castSucc) <;>
    simp [Function.comp_def, h, OracleProgram.truthValue]

end OracleDelta0Definable

namespace OracleCounter

theorem forall_lt_successor {P : M → Prop} (j : M) :
    (∀ x < j + 1, P x) ↔ (∀ x < j, P x) ∧ P j := by
  constructor
  · intro h
    exact ⟨fun x hx ↦ h x (hx.trans_le le_self_add), h j (ExpArith.lt_add_one j)⟩
  · rintro ⟨h, hj⟩ x hx
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hx) with hlt | rfl
    · exact h x hlt
    · exact hj

theorem exists_lt_successor {P : M → Prop} (j : M) :
    (∃ x < j + 1, P x) ↔ (∃ x < j, P x) ∨ P j := by
  constructor
  · rintro ⟨x, hx, hPx⟩
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hx) with hlt | rfl
    · exact Or.inl ⟨x, hlt, hPx⟩
    · exact Or.inr hPx
  · rintro (⟨x, hx, hPx⟩ | hPj)
    · exact ⟨x, hx.trans_le le_self_add, hPx⟩
    · exact ⟨j, ExpArith.lt_add_one j, hPj⟩

theorem forall_lt_zero {P : M → Prop} : (∀ x < (0 : M), P x) :=
  fun x hx ↦ (not_lt_of_ge (zero_le : (0 : M) ≤ x) hx).elim

theorem not_exists_lt_zero {P : M → Prop} : ¬ (∃ x < (0 : M), P x) := by
  rintro ⟨x, hx, _⟩
  exact not_lt_of_ge (zero_le : (0 : M) ≤ x) hx

end OracleCounter

end Pigeonhole_Principle
