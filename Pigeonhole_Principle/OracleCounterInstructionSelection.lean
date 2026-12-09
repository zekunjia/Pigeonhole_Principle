module

public import Pigeonhole_Principle.OracleCounterProgramTables
public import Pigeonhole_Principle.UniformFiniteSelection

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

universe u

namespace UniformInstruction

abbrev UF := UniformBoundedFunction.{u}

noncomputable def select {r p : ℕ} (E H : UF p) (I D Q : Fin r → UF p) : UF p :=
  UniformBoundedFunction.selectIndex E.unpairRight.unpairLeft
    (fun i ↦ .ite (.eq E.unpairLeft (.const 1)) (I i)
      (.ite (.eq E.unpairLeft (.const 2)) (D i)
        (.ite (.eq E.unpairLeft (.const 3)) (Q i) H))) H

noncomputable def lookup {p : ℕ} (r : ℕ) (L K C PC : UF p) : UF p :=
  .ite ((UniformBoundedPredicate.lt (.const 0) PC).and (.le PC L))
    (.seq K C (PC.subM (.const 1))) (encodeInstructionFunction (r := r) .halt)

variable {M : Type u} [ExpArith M] {r p : ℕ}

theorem eval_select (E H : UF p) (I D Q : Fin r → UF p) (v : Fin p → M) :
    (select E H I D Q).eval v =
      match decodeInstruction (r := r) (E.eval v) with
      | .halt => H.eval v
      | .inc i _ => (I i).eval v
      | .dec i _ _ => (D i).eval v
      | .query i _ _ => (Q i).eval v := by
  classical
  by_cases hr : ∃ i : Fin r, (i.val : M) = ExpArith.mUnpair1 (ExpArith.mUnpair2 (E.eval v))
  · unfold select
    rw [UniformBoundedFunction.eval_selectIndex_eq _ _ _ v hr.choose (by
      simpa only [UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_unpairRight]
        using hr.choose_spec.symm)]
    simp only [UniformBoundedFunction.eval_ite, UniformBoundedPredicate.eval_eq,
      UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_const,
      Nat.cast_one, Nat.cast_ofNat, decodeInstruction, dite_eq_left hr]
    split_ifs <;> rfl
  · unfold select
    rw [UniformBoundedFunction.eval_selectIndex_none _ _ _ v (by
      intro i hi
      exact hr ⟨i, (by simpa only [UniformBoundedFunction.eval_unpairLeft,
        UniformBoundedFunction.eval_unpairRight] using hi.symm)⟩)]
    simp only [decodeInstruction, dite_eq_right hr]

theorem decode_eval_lookup (hI0 : ModelsISigma 0 M ∅) (L K C PC : UF p) (v : Fin p → M) :
    decodeInstruction (r := r) ((lookup r L K C PC).eval v) =
      (⟨L.eval v, K.eval v, C.eval v⟩ : CodedProgram r M).lookup (PC.eval v) := by
  classical
  simp only [lookup, UniformBoundedFunction.eval_ite, UniformBoundedPredicate.eval_and,
    UniformBoundedPredicate.eval_lt, UniformBoundedPredicate.eval_le,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_seq,
    UniformBoundedFunction.eval_subM, eval_encodeInstructionFunction,
    Instruction.mapControls, Nat.cast_zero, Nat.cast_one, CodedProgram.lookup]
  split_ifs <;> simp only [decode_encodeInstruction hI0]

end UniformInstruction

end Pigeonhole_Principle.OracleCounter
