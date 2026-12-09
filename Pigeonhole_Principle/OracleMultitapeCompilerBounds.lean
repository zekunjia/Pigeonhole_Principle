module

public import Pigeonhole_Principle.OracleMultitapeCompilerTables
public import Pigeonhole_Principle.OracleCounterNumericSyntax

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace OracleCounter

variable {r : ℕ} {M : Type*} [ExpArith M]

def Instruction.ControlsLe (B : M) : Instruction M r → Prop
  | .halt => True
  | .inc _ q => q ≤ B
  | .dec _ q q0 => q ≤ B ∧ q0 ≤ B
  | .query _ q q0 => q ≤ B ∧ q0 ≤ B

theorem Instruction.ControlsLe.mono {B B' : M} {cmd : Instruction M r}
    (h : cmd.ControlsLe B) (hB : B ≤ B') : cmd.ControlsLe B' := by
  cases cmd with
  | halt => trivial
  | inc i q => exact h.trans hB
  | dec i q q0 => exact ⟨h.1.trans hB, h.2.trans hB⟩
  | query i q q0 => exact ⟨h.1.trans hB, h.2.trans hB⟩

theorem decodeInstruction_controls_le (hI0 : ModelsISigma 0 M ∅) (e : M) :
    (decodeInstruction (r := r) e).ControlsLe e := by
  classical
  have hr : mUnpair2 (mUnpair2 e) ≤ e :=
    (mUnpair2_le hI0 _).trans (mUnpair2_le hI0 _)
  have hq : mUnpair1 (mUnpair2 (mUnpair2 e)) ≤ e := (mUnpair1_le hI0 _).trans hr
  have hq0 : mUnpair2 (mUnpair2 (mUnpair2 e)) ≤ e := (mUnpair2_le hI0 _).trans hr
  simp only [decodeInstruction]
  split_ifs <;> simp only [Instruction.ControlsLe] <;> tauto

theorem CodedProgram.lookup_controls_le (hI0 : ModelsISigma 0 M ∅) (P : CodedProgram r M) (pc : M) :
    (P.lookup pc).ControlsLe (exp2 P.width) := by
  unfold CodedProgram.lookup
  split_ifs
  · exact (decodeInstruction_controls_le hI0 _).mono (seqAt_lt hI0 _ _ _).le
  · trivial

theorem nextNumeric_pc_le_exp2 (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : CodedProgram r M) (c : NumericConfiguration r M) :
    (nextNumeric Z P c).pc ≤ exp2 P.width := by
  classical
  by_cases hp : c.pc = 0
  · simp only [nextNumeric, hp, ite_true]
    simpa only [hp] using (zero_le : (0 : M) ≤ exp2 P.width)
  · rw [nextNumeric_of_ne_zero _ _ _ hp]
    have hc := P.lookup_controls_le hI0 c.pc
    generalize P.lookup c.pc = cmd at *
    cases cmd with
    | halt => exact zero_le
    | inc i q => exact hc
    | dec i q q0 =>
        simp only [executeNumeric]
        split_ifs <;> simp_all only [Instruction.ControlsLe]
    | query i q q0 =>
        simp only [executeNumeric]
        split_ifs <;> simp_all only [Instruction.ControlsLe]

end OracleCounter

namespace OracleMultitape

universe u

variable {r : ℕ} {M : Type u} [ExpArith M]

def CounterState.control : CounterState M → M
  | .main q => q
  | .finish q => q
  | .decrement q => q

theorem exp2_le_sourceControlBound (P : OracleCounter.CodedProgram r M) :
    exp2 P.width ≤ sourceControlBound P :=
  le_add_self.trans le_self_add

theorem lookup_controls_le_sourceControlBound (hI0 : ModelsISigma 0 M ∅)
    (P : OracleCounter.CodedProgram r M) (pc : M) :
    (P.lookup pc).ControlsLe (sourceControlBound P) :=
  (P.lookup_controls_le hI0 pc).mono (exp2_le_sourceControlBound P)

theorem next_compile_control_le (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (c : Configuration (CounterState M) r M)
    (hc : c.state.control ≤ sourceControlBound P) :
    (next Z (compile P) c).state.control ≤ sourceControlBound P := by
  classical
  rcases c with ⟨state, tapes⟩
  cases state with
  | main pc =>
      by_cases hp : pc = 0
      · simp [next, compile, hp, CounterState.control]
      · have hb := lookup_controls_le_sourceControlBound hI0 P pc
        simp only [next, compile, hp, ite_false]
        generalize P.lookup pc = cmd at *
        cases cmd with
        | halt => exact zero_le
        | inc i q => exact hb
        | dec i q q0 => exact hc
        | query i q q0 =>
            simp only [execute_query]
            split_ifs <;> simp_all only [CounterState.control, OracleCounter.Instruction.ControlsLe]
  | finish pc => exact hc
  | decrement pc =>
      have hb := lookup_controls_le_sourceControlBound hI0 P pc
      simp only [next, compile]
      generalize P.lookup pc = cmd at *
      cases cmd with
      | halt => exact zero_le
      | inc i q => exact zero_le
      | query i q q0 => exact zero_le
      | dec i q q0 =>
          dsimp only
          split_ifs <;> simp_all only [execute_write, CounterState.control,
            OracleCounter.Instruction.ControlsLe]

theorem encodeState_control_lt_compileTable (hI0 : ModelsISigma 0 M ∅)
    (P : OracleCounter.CodedProgram r M) (state : CounterState M)
    (hstate : state.control ≤ sourceControlBound P) :
    encodeState state < (compileTable P).length := by
  cases state with
  | main q => exact (encodeState_lt_compileTable hI0 P q hstate).1
  | finish q => exact (encodeState_lt_compileTable hI0 P q hstate).2.1
  | decrement q => exact (encodeState_lt_compileTable hI0 P q hstate).2.2

theorem next_compileTable (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (c : Configuration (CounterState M) r M)
    (hc : c.state.control ≤ sourceControlBound P) :
    next Z (compileTable P).lookup (c.mapControl encodeState) =
      (next Z (compile P) c).mapControl encodeState := by
  have hb := encodeState_control_lt_compileTable hI0 P c.state hc
  change execute Z ((compileTable P).lookup (encodeState c.state) _) _ = _
  rw [compileTable_lookup hI0 P _ hb]
  exact next_numericCompile hI0 Z P c

theorem next_next_compileTable (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (c : OracleCounter.NumericConfiguration r M)
    (hc : c.pc ≤ sourceControlBound P) :
    next Z (compileTable P).lookup (next Z (compileTable P).lookup (numericRepresent c)) =
      numericRepresent (OracleCounter.nextNumeric Z P c) := by
  rw [numericRepresent, next_compileTable hI0 Z P (represent c) hc,
    next_compileTable hI0 Z P _ (next_compile_control_le hI0 Z P (represent c) hc),
    next_next_represent]
  rfl

theorem sourcePath_controls (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (K C N a b : M)
    (h : CodedOraclePath.IsPath (OracleCounter.EncodedNumericStep Z P) K C N a b)
    (ha : mUnpair1 a ≤ sourceControlBound P) :
    ∀ j ≤ N, mUnpair1 (seqAt K C j) ≤ sourceControlBound P := by
  intro j hj
  by_cases hz : j = 0
  · simpa only [hz, h.2.1] using ha
  · have hp : 0 < j := lt_of_le_of_ne zero_le (Ne.symm hz)
    have h1 : (1 : M) ≤ j := by simpa only [zero_add] using add_one_le_iff.mpr hp
    have he : subM j 1 + 1 = j := subM_add_cancel h1
    have hpred : subM j 1 < N := (he ▸ ExpArith.lt_add_one (subM j 1)).trans_le hj
    have hs := h.2.2.2 (subM j 1) hpred
    rw [he] at hs
    rcases hs with ⟨c, _, hd⟩
    rw [← hd]
    change mUnpair1 (mPair _ _) ≤ _
    rw [mUnpair1_mPair hI0]
    exact (OracleCounter.nextNumeric_pc_le_exp2 hI0 Z P c).trans (exp2_le_sourceControlBound P)

noncomputable def intermediateCode (Z : Set M) (P : OracleCounter.CodedProgram r M) (a : M) : M :=
  encode (next Z (compileTable P).lookup (decode (representCode (r := r) a)))

theorem encodedStep_represent_intermediate (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (a : M) :
    EncodedStep Z (compileTable P) (representCode (r := r) a) (intermediateCode Z P a) := by
  constructor
  · unfold representCode
    rw [decode_encode hI0]
  · rfl

theorem encodedStep_intermediate_represent (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (a b : M)
    (h : OracleCounter.EncodedNumericStep Z P a b)
    (ha : mUnpair1 a ≤ sourceControlBound P) :
    EncodedStep Z (compileTable P) (intermediateCode Z P a) (representCode (r := r) b) := by
  rcases h with ⟨c, rfl, rfl⟩
  have hc : c.pc ≤ sourceControlBound P := by
    simpa only [OracleCounter.encodeNumeric, mUnpair1_mPair hI0] using ha
  simp only [intermediateCode, representCode_encodeNumeric hI0, decode_encode hI0]
  rw [encodedStep_encode hI0]
  exact (next_next_compileTable hI0 Z P c hc).symm

end OracleMultitape

end Pigeonhole_Principle
