module

public import Pigeonhole_Principle.OracleMultitapeControlCoding
public import Pigeonhole_Principle.OracleCounterInstructionSelection
public import Pigeonhole_Principle.UniformBoundedDivision
public import Pigeonhole_Principle.RankSupport

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

namespace CompilerSyntax

abbrev UF := UniformBoundedFunction.{u}

noncomputable def mainRow {p : ℕ} (r : ℕ) (E PC : UF p) : UF p :=
  OracleCounter.UniformInstruction.select (r := r) E
    (encodeInstructionFunction (Instruction.go (r := r) (Syntax.finishState (.const 0))))
    (fun i ↦ encodeInstructionFunction (.write i 3 .right (Syntax.finishState E.unpairRight.unpairRight.unpairLeft)))
    (fun i ↦ encodeInstructionFunction (.write i 0 .left (Syntax.decrementState PC)))
    (fun i ↦ encodeInstructionFunction (.query i (Syntax.finishState E.unpairRight.unpairRight.unpairLeft)
      (Syntax.finishState E.unpairRight.unpairRight.unpairRight)))

noncomputable def decrementRow {p : ℕ} (r : ℕ) (E S : UF p) : UF p :=
  let fallback := encodeInstructionFunction (Instruction.go (r := r) (Syntax.mainState (.const 0)))
  OracleCounter.UniformInstruction.select (r := r) E fallback (fun _ ↦ fallback)
    (fun i ↦ .ite (.eq (.seq (.const 2) S (.const i.val)) (.const 1))
      (encodeInstructionFunction (.write i 1 .right (Syntax.mainState E.unpairRight.unpairRight.unpairRight)))
      (encodeInstructionFunction (.write i 0 .stay (Syntax.mainState E.unpairRight.unpairRight.unpairLeft))))
    (fun _ ↦ fallback)

noncomputable def row {p : ℕ} (r : ℕ) (L K C Q S : UF p) : UF p :=
  let PC := Q.unpairRight
  let E := OracleCounter.UniformInstruction.lookup r L K C PC
  .ite (.eq Q.unpairLeft (.const 0))
    (.ite (.eq PC (.const 0)) (encodeInstructionFunction (Instruction.halt (r := r))) (mainRow r E PC))
    (.ite (.eq Q.unpairLeft (.const 1))
      (encodeInstructionFunction (Instruction.go (r := r) (Syntax.mainState PC))) (decrementRow r E S))

variable {M : Type u} [ExpArith M] {p : ℕ}

theorem eval_mainRow (r : ℕ) (E PC : UF p) (v : Fin p → M) :
    (mainRow r E PC).eval v = encodeInstruction
      (match OracleCounter.decodeInstruction (r := r) (E.eval v) with
      | .halt => .go (encodeState (.finish 0))
      | .inc i q => .write i 3 .right (encodeState (.finish q))
      | .dec i _ _ => .write i 0 .left (encodeState (.decrement (PC.eval v)))
      | .query i yes no => .query i (encodeState (.finish yes)) (encodeState (.finish no))) := by
  classical
  rw [mainRow, OracleCounter.UniformInstruction.eval_select]
  simp only [eval_encodeInstructionFunction, Instruction.mapControls,
    Syntax.eval_finishState, Syntax.eval_decrementState,
    UniformBoundedFunction.eval_const, UniformBoundedFunction.eval_unpairLeft,
    UniformBoundedFunction.eval_unpairRight, Nat.cast_zero]
  simp only [OracleCounter.decodeInstruction]
  split_ifs <;> rfl

theorem eval_decrementRow (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (E S : UF p)
    (v : Fin p → M) (symbols : Fin r → Symbol) (hs : S.eval v = symbolCode symbols) :
    (decrementRow r E S).eval v = encodeInstruction
      (match OracleCounter.decodeInstruction (r := r) (E.eval v) with
      | .dec i nonzero zero =>
          if symbols i = 1 then .write i 1 .right (encodeState (.main zero))
          else .write i 0 .stay (encodeState (.main nonzero))
      | _ => .go (encodeState (.main 0))) := by
  classical
  have hsym (i : Fin r) : seqAt (2 : M) (S.eval v) (i.val : M) = ((symbols i).val : M) := by
    rw [hs]
    apply seqAt_tupleCode hI0
    intro j
    rw [show exp2 (2 : M) = 4 by
      rw [show (2 : M) = 1 + 1 by ring, exp2_add, exp2_one]; norm_num]
    exact natCast_strictMono (symbols j).isLt
  have heq (i : Fin r) : ((symbols i).val : M) = 1 ↔ symbols i = 1 := by
    generalize symbols i = b
    fin_cases b <;> norm_num
  rw [decrementRow, OracleCounter.UniformInstruction.eval_select]
  simp only [UniformBoundedFunction.eval_ite, UniformBoundedPredicate.eval_eq,
    UniformBoundedFunction.eval_seq, UniformBoundedFunction.eval_const,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, hsym, heq,
    eval_encodeInstructionFunction, Instruction.mapControls, Syntax.eval_mainState,
    UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_unpairRight]
  simp only [OracleCounter.decodeInstruction]
  split_ifs <;> simp only []
  split_ifs <;> rfl

theorem eval_row (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (L K C Q S : UF p)
    (v : Fin p → M) (symbols : Fin r → Symbol) (hs : S.eval v = symbolCode symbols) :
    (row r L K C Q S).eval v =
      encodeInstruction (numericCompile (⟨L.eval v, K.eval v, C.eval v⟩ : OracleCounter.CodedProgram r M)
        (Q.eval v) symbols) := by
  classical
  simp only [row, UniformBoundedFunction.eval_ite, UniformBoundedPredicate.eval_eq,
    UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_unpairRight,
    UniformBoundedFunction.eval_const, Nat.cast_zero, Nat.cast_one,
    eval_encodeInstructionFunction, Instruction.mapControls, Syntax.eval_mainState,
    eval_mainRow, eval_decrementRow hI0 r _ S v symbols hs,
    OracleCounter.UniformInstruction.decode_eval_lookup hI0]
  by_cases h0 : mUnpair1 (Q.eval v) = 0
  · by_cases hp : mUnpair2 (Q.eval v) = 0
    · simp [numericCompile, decodeState, compile, h0, hp, Instruction.mapControls]
    · simp only [numericCompile, decodeState, h0, ite_true, compile, hp, ite_false]
      generalize (⟨L.eval v, K.eval v, C.eval v⟩ : OracleCounter.CodedProgram r M).lookup
        (mUnpair2 (Q.eval v)) = cmd
      cases cmd <;> rfl
  · by_cases h1 : mUnpair1 (Q.eval v) = 1
    · simp [numericCompile, decodeState, compile, h1, Instruction.mapControls]
    · simp only [numericCompile, decodeState, h0, h1, ite_false, compile]
      generalize (⟨L.eval v, K.eval v, C.eval v⟩ : OracleCounter.CodedProgram r M).lookup
        (mUnpair2 (Q.eval v)) = cmd
      cases cmd with
      | halt => rfl
      | inc i q => rfl
      | query i q q0 => rfl
      | dec i q q0 =>
          by_cases hsym : symbols i = 1 <;> simp [hsym, Instruction.mapControls]

noncomputable def sourceControlBound : UF 3 :=
  ((UniformBoundedFunction.var 0).add (UniformBoundedFunction.var 1).exp2).add (.const 1)

noncomputable def controlBound : UF 3 :=
  ((UniformBoundedFunction.const 2).pair sourceControlBound).add (.const 1)

noncomputable def flatRow (r : ℕ) : UF 4 :=
  let base := UniformCodedProgram.symbolsBound r 4
  row r (.var 0) (.var 1) (.var 2)
    ((UniformBoundedFunction.var 3).divM base) ((UniformBoundedFunction.var 3).modM base)

theorem eval_flatRow (hI0 : ModelsISigma 0 M ∅) (r : ℕ)
    (P : OracleCounter.CodedProgram r M) (q : M) (symbols : Fin r → Symbol) :
    (flatRow r).eval (Fin.snoc ![P.length, P.width, P.code] (CodedProgram.rowIndex q symbols)) =
      encodeInstruction (numericCompile P q symbols) := by
  have hd := divM_eq_and_modM_eq (M := M) (a := CodedProgram.rowIndex q symbols)
    (b := exp2 (2 * (r : M))) (q := q) (r := symbolCode symbols)
    (by unfold CodedProgram.rowIndex; ring) (symbolCode_lt hI0 symbols)
  let v : Fin 4 → M := Fin.snoc ![P.length, P.width, P.code] (CodedProgram.rowIndex q symbols)
  have hq : ((UniformBoundedFunction.var 3).divM (UniformCodedProgram.symbolsBound r 4)).eval v = q := by
    simpa [v] using hd.1
  have hs : ((UniformBoundedFunction.var 3).modM (UniformCodedProgram.symbolsBound r 4)).eval v = symbolCode symbols := by
    simpa [v, UniformBoundedFunction.eval_modM hI0] using hd.2
  change (row r (.var 0) (.var 1) (.var 2)
    ((UniformBoundedFunction.var 3).divM (UniformCodedProgram.symbolsBound r 4))
    ((UniformBoundedFunction.var 3).modM (UniformCodedProgram.symbolsBound r 4))).eval v = _
  rw [eval_row hI0 r _ _ _ _ _ v symbols hs, hq]
  simp [v]

end CompilerSyntax

noncomputable def compileProgramFunction (r : ℕ) : UniformCodedProgram.{u} r 3 :=
  .ofTable r (CompilerSyntax.flatRow r) CompilerSyntax.controlBound

noncomputable def compileTable {r : ℕ} {M : Type u} [ExpArith M]
    (P : OracleCounter.CodedProgram r M) : CodedProgram r M :=
  (compileProgramFunction r).eval ![P.length, P.width, P.code]

noncomputable def sourceControlBound {r : ℕ} {M : Type u} [ExpArith M]
    (P : OracleCounter.CodedProgram r M) : M := P.length + exp2 P.width + 1

@[simp] theorem compileTable_length {r : ℕ} {M : Type u} [ExpArith M]
    (P : OracleCounter.CodedProgram r M) :
    (compileTable P).length = mPair 2 (sourceControlBound P) + 1 := by
  simp [compileTable, compileProgramFunction, UniformCodedProgram.eval,
    UniformCodedProgram.ofTable, CompilerSyntax.controlBound,
    CompilerSyntax.sourceControlBound, sourceControlBound]

theorem compileTable_lookup {r : ℕ} {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (P : OracleCounter.CodedProgram r M)
    (q : M) (hq : q < (compileTable P).length) (symbols : Fin r → Symbol) :
    (compileTable P).lookup q symbols = numericCompile P q symbols := by
  have hs := UniformCodedProgram.ofTable_lookup (r := r) (CompilerSyntax.flatRow r)
    CompilerSyntax.controlBound hI0 ![P.length, P.width, P.code] q hq symbols
  change (compileTable P).lookup q symbols = _ at hs
  rw [CompilerSyntax.eval_flatRow hI0 r P q symbols, decode_encodeInstruction hI0] at hs
  exact hs

theorem encodeState_lt_compileTable {r : ℕ} {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (P : OracleCounter.CodedProgram r M)
    (q : M) (hq : q ≤ sourceControlBound P) :
    encodeState (.main q) < (compileTable P).length ∧
    encodeState (.finish q) < (compileTable P).length ∧
    encodeState (.decrement q) < (compileTable P).length := by
  rw [compileTable_length]
  have hb : mPair (2 : M) q ≤ mPair 2 (sourceControlBound P) := mPair_mono_right hI0 hq
  have h2 : mPair (2 : M) q < mPair 2 (sourceControlBound P) + 1 :=
    hb.trans_lt (ExpArith.lt_add_one _)
  refine ⟨?_, ?_, h2⟩
  · exact (mPair_mono_left hI0 (by norm_num : (0 : M) ≤ 2)).trans_lt h2
  · exact (mPair_mono_left hI0 (by norm_num : (1 : M) ≤ 2)).trans_lt h2

end Pigeonhole_Principle.OracleMultitape
