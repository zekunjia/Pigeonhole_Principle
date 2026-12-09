module

public import Pigeonhole_Principle.OracleCounterProgramTables
public import Pigeonhole_Principle.UniformBoundedConditional

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

variable {r p : ℕ} {M : Type u} [ExpArith M]

noncomputable def shiftControl (a q : M) : M := if q = 0 then 0 else a + q

@[simp] theorem shiftControl_zero (a : M) : shiftControl a 0 = 0 := by simp [shiftControl]

@[simp] theorem shiftControl_zero_left (q : M) : shiftControl 0 q = q := by
  by_cases h : q = 0 <;> simp [shiftControl, h]

theorem shiftControl_of_ne_zero (a q : M) (h : q ≠ 0) : shiftControl a q = a + q := by
  simp [shiftControl, h]

@[simp] theorem shiftControl_eq_zero (a q : M) : shiftControl a q = 0 ↔ q = 0 := by
  by_cases h : q = 0
  · simp [h]
  · have hp : 0 < a + q := lt_of_lt_of_le (lt_of_le_of_ne zero_le (Ne.symm h)) le_add_self
    simp [shiftControl, h, ne_of_gt hp]

noncomputable def shiftConfiguration (a : M) (c : NumericConfiguration r M) :
    NumericConfiguration r M := ⟨shiftControl a c.pc, c.registers⟩

noncomputable def shiftInstructionCode (a e : M) : M :=
  mPair (mUnpair1 e) (mPair (mUnpair1 (mUnpair2 e))
    (mPair (shiftControl a (mUnpair1 (mUnpair2 (mUnpair2 e))))
      (shiftControl a (mUnpair2 (mUnpair2 (mUnpair2 e))))))

theorem decode_shiftInstructionCode (hI0 : ModelsISigma 0 M ∅) (a e : M) :
    decodeInstruction (r := r) (shiftInstructionCode a e) =
      (decodeInstruction e).mapControls (shiftControl a) := by
  classical
  simp only [shiftInstructionCode, decodeInstruction, mUnpair1_mPair hI0,
    mUnpair2_mPair hI0]
  split_ifs <;> rfl

theorem executeNumeric_shift (Z : Set M) (a : M) (cmd : Instruction M r)
    (c : NumericConfiguration r M) :
    executeNumeric Z (cmd.mapControls (shiftControl a)) (shiftConfiguration a c) =
      shiftConfiguration a (executeNumeric Z cmd c) := by
  classical
  cases cmd with
  | halt => simp [executeNumeric, Instruction.mapControls, shiftConfiguration]
  | inc i q => rfl
  | dec i q q0 =>
      by_cases h : c.registers i = 0 <;>
        simp [executeNumeric, Instruction.mapControls, shiftConfiguration, h]
  | query i q q0 =>
      by_cases h : c.registers i ∈ Z <;>
        simp [executeNumeric, Instruction.mapControls, shiftConfiguration, h]

noncomputable def shiftControlFunction (A Q : UniformBoundedFunction.{u} p) :
    UniformBoundedFunction.{u} p :=
  .ite (.eq Q (.const 0)) (.const 0) (A.add Q)

@[simp] theorem eval_shiftControlFunction (A Q : UniformBoundedFunction.{u} p)
    (v : Fin p → M) :
    (shiftControlFunction A Q).eval v = shiftControl (A.eval v) (Q.eval v) := by
  classical
  simp [shiftControlFunction, shiftControl]

noncomputable def shiftInstructionFunction (A E : UniformBoundedFunction.{u} p) :
    UniformBoundedFunction.{u} p :=
  E.unpairLeft.pair (E.unpairRight.unpairLeft.pair
    ((shiftControlFunction A E.unpairRight.unpairRight.unpairLeft).pair
      (shiftControlFunction A E.unpairRight.unpairRight.unpairRight)))

@[simp] theorem eval_shiftInstructionFunction (A E : UniformBoundedFunction.{u} p)
    (v : Fin p → M) :
    (shiftInstructionFunction A E).eval v = shiftInstructionCode (A.eval v) (E.eval v) := by
  simp [shiftInstructionFunction, shiftInstructionCode]

noncomputable def loaderRowFunction (i : Fin r) : UniformBoundedFunction.{u} 6 :=
  .ite (.lt (.var 5) (.var 0))
    (encodeInstructionFunction (.inc i
      (.ite (.lt ((UniformBoundedFunction.var 5).add (.const 1)) (.var 0))
        ((UniformBoundedFunction.var 5).add (.const 2))
        (shiftControlFunction (.var 0) (.var 4)))))
    (shiftInstructionFunction (.var 0)
      (.seq (.var 2) (.var 3) ((UniformBoundedFunction.var 5).subM (.var 0))))

noncomputable def loaderProgramFunction (i : Fin r) : UniformCodedProgram.{u} r 5 :=
  .ofTable r (loaderRowFunction i) ((UniformBoundedFunction.var 0).add (.var 1))

noncomputable def prependLoader (i : Fin r) (a : M) (P : CodedProgram r M)
    (entry : M) : CodedProgram r M :=
  (loaderProgramFunction i).eval ![a, P.length, P.width, P.code, entry]

noncomputable def loaderEntry (a entry : M) : M := if a = 0 then entry else 1

@[simp] theorem prependLoader_length (i : Fin r) (a : M) (P : CodedProgram r M) (entry : M) :
    (prependLoader i a P entry).length = a + P.length := rfl

@[simp] theorem eval_loaderRowFunction (i : Fin r) (a : M) (P : CodedProgram r M)
    (entry x : M) :
    (loaderRowFunction i).eval (Fin.snoc ![a, P.length, P.width, P.code, entry] x) =
      if x < a then encodeInstruction (.inc i (if x + 1 < a then x + 2 else shiftControl a entry))
      else shiftInstructionCode a (seqAt P.width P.code (subM x a)) := by
  classical
  simp [loaderRowFunction, Instruction.mapControls]

theorem prependLoader_lookup_prefix (hI0 : ModelsISigma 0 M ∅) (i : Fin r)
    (a : M) (P : CodedProgram r M) (entry pc : M) (hp : 0 < pc) (hpa : pc ≤ a) :
    (prependLoader i a P entry).lookup pc =
      .inc i (if pc < a then pc + 1 else shiftControl a entry) := by
  have h1 : (1 : M) ≤ pc := by simpa only [zero_add] using add_one_le_iff.mpr hp
  have he : subM pc 1 + 1 = pc := subM_add_cancel h1
  have hpred : subM pc 1 < a := (he ▸ ExpArith.lt_add_one (subM pc 1)).trans_le hpa
  have hs := UniformCodedProgram.ofTable_lookup (r := r) (loaderRowFunction i)
    ((UniformBoundedFunction.var 0).add (.var 1)) hI0
    ![a, P.length, P.width, P.code, entry] pc hp (hpa.trans le_self_add)
  change (prependLoader i a P entry).lookup pc = _ at hs
  rw [eval_loaderRowFunction, ite_eq_left hpred] at hs
  rw [decode_encodeInstruction hI0] at hs
  have he2 : subM pc 1 + 2 = pc + 1 := by
    rw [show (2 : M) = 1 + 1 by norm_num, ← add_assoc, he]
  simpa only [he, he2] using hs

theorem prependLoader_lookup_body (hI0 : ModelsISigma 0 M ∅) (i : Fin r)
    (a : M) (P : CodedProgram r M) (entry q : M) (hq : 0 < q) :
    (prependLoader i a P entry).lookup (a + q) =
      (P.lookup q).mapControls (shiftControl a) := by
  have hp : 0 < a + q := lt_of_lt_of_le hq le_add_self
  by_cases hqP : q ≤ P.length
  · have h1 : (1 : M) ≤ q := by simpa only [zero_add] using add_one_le_iff.mpr hq
    have hpred : subM (a + q) 1 = a + subM q 1 := by
      apply (subM_eq_iff (h1.trans le_add_self)).mpr
      calc
        1 + (a + subM q 1) = a + (subM q 1 + 1) := by ac_rfl
        _ = a + q := by rw [subM_add_cancel h1]
    have hrow : ¬a + subM q 1 < a := not_lt_of_ge le_self_add
    have hs := UniformCodedProgram.ofTable_lookup (r := r) (loaderRowFunction i)
      ((UniformBoundedFunction.var 0).add (.var 1)) hI0
      ![a, P.length, P.width, P.code, entry] (a + q) hp ((add_le_add_iff_left a).mpr hqP)
    change (prependLoader i a P entry).lookup (a + q) = _ at hs
    rw [eval_loaderRowFunction, hpred, ite_eq_right hrow, add_subM_cancel_left,
      decode_shiftInstructionCode hI0] at hs
    rw [hs]
    simp only [CodedProgram.lookup, hq, hqP, and_self, ite_true]
  · have hn : ¬a + q ≤ (prependLoader i a P entry).length := by
      rw [prependLoader_length]
      exact fun h ↦ hqP ((add_le_add_iff_left a).mp h)
    simp only [CodedProgram.lookup, hn, and_false, ite_false, hqP, Instruction.mapControls]

theorem nextNumeric_prependLoader_shift (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (i : Fin r) (a : M) (P : CodedProgram r M) (entry : M) (c : NumericConfiguration r M) :
    nextNumeric Z (prependLoader i a P entry) (shiftConfiguration a c) =
      shiftConfiguration a (nextNumeric Z P c) := by
  by_cases hc : c.pc = 0
  · simp [nextNumeric, shiftConfiguration, hc]
  · have hshift : (shiftConfiguration a c).pc ≠ 0 :=
      (shiftControl_eq_zero a c.pc).not.mpr hc
    rw [nextNumeric_of_ne_zero _ _ _ hshift, nextNumeric_of_ne_zero _ _ _ hc]
    have hq : 0 < c.pc := lt_of_le_of_ne zero_le (Ne.symm hc)
    rw [show (shiftConfiguration a c).pc = a + c.pc from shiftControl_of_ne_zero a c.pc hc,
      prependLoader_lookup_body hI0 i a P entry c.pc hq]
    exact executeNumeric_shift Z a (P.lookup c.pc) c

noncomputable def loaderConfiguration (i : Fin r) (a entry : M) (v : Fin r → M)
    (t : M) : NumericConfiguration r M :=
  ⟨if t < a then t + 1 else shiftControl a entry, Function.update v i (v i + t)⟩

@[simp] theorem loaderConfiguration_start (i : Fin r) (a entry : M) (v : Fin r → M) :
    loaderConfiguration i a entry v 0 = ⟨loaderEntry a entry, v⟩ := by
  by_cases ha : a = 0
  · simp [loaderConfiguration, loaderEntry, ha]
  · have hp : 0 < a := lt_of_le_of_ne zero_le (Ne.symm ha)
    simp [loaderConfiguration, loaderEntry, ha, hp]

@[simp] theorem loaderConfiguration_end (i : Fin r) (a entry : M) (v : Fin r → M) :
    loaderConfiguration i a entry v a =
      shiftConfiguration a ⟨entry, Function.update v i (v i + a)⟩ := by
  simp [loaderConfiguration, shiftConfiguration]

theorem loaderConfiguration_step (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (i : Fin r) (a : M) (P : CodedProgram r M) (entry : M) (v : Fin r → M)
    (t : M) (ht : t < a) :
    nextNumeric Z (prependLoader i a P entry) (loaderConfiguration i a entry v t) =
      loaderConfiguration i a entry v (t + 1) := by
  have htpos : 0 < t + 1 := lt_of_lt_of_le zero_lt_one le_add_self
  have htne : (loaderConfiguration i a entry v t).pc ≠ 0 := by
    simpa only [loaderConfiguration, ite_eq_left ht] using ne_of_gt htpos
  rw [nextNumeric_of_ne_zero _ _ _ htne]
  have hpc : (loaderConfiguration i a entry v t).pc = t + 1 := by simp [loaderConfiguration, ht]
  rw [hpc, prependLoader_lookup_prefix hI0 i a P entry (t + 1) htpos (add_one_le_iff.mpr ht)]
  apply NumericConfiguration.ext
  · simp only [executeNumeric, loaderConfiguration]
  · funext j
    by_cases hj : j = i <;>
      simp [executeNumeric, loaderConfiguration, Function.update, hj, add_assoc]

end Pigeonhole_Principle.OracleCounter
