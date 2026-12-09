module

public import Pigeonhole_Principle.OracleMultitapeProgramTables

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith

universe u

variable {r : ℕ} {M : Type u} [ExpArith M]

noncomputable def encodeState : CounterState M → M
  | .main q => mPair 0 q
  | .finish q => mPair 1 q
  | .decrement q => mPair 2 q

noncomputable def decodeState (a : M) : CounterState M := by
  classical
  exact if mUnpair1 a = 0 then .main (mUnpair2 a) else
    if mUnpair1 a = 1 then .finish (mUnpair2 a) else .decrement (mUnpair2 a)

@[simp] theorem decode_encodeState (hI0 : ModelsISigma 0 M ∅) (q : CounterState M) :
    decodeState (encodeState q) = q := by
  cases q <;> simp [encodeState, decodeState, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem encodeState_injective (hI0 : ModelsISigma 0 M ∅) :
    Function.Injective (encodeState : CounterState M → M) := by
  intro q q' h
  have he := congrArg decodeState h
  simpa only [decode_encodeState hI0] using he

noncomputable def numericCompile (P : OracleCounter.CodedProgram r M) : Program M r :=
  fun q symbols ↦ (compile P (decodeState q) symbols).mapControls encodeState

noncomputable def numericRepresent (c : OracleCounter.NumericConfiguration r M) :
    Configuration M r M := (represent c).mapControl encodeState

theorem next_numericCompile (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (c : Configuration (CounterState M) r M) :
    next Z (numericCompile P) (c.mapControl encodeState) =
      (next Z (compile P) c).mapControl encodeState := by
  simp only [next, numericCompile, Configuration.mapControl, decode_encodeState hI0]
  exact execute_mapControls encodeState Z _ c

theorem next_next_numericRepresent (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    (P : OracleCounter.CodedProgram r M) (c : OracleCounter.NumericConfiguration r M) :
    next Z (numericCompile P) (next Z (numericCompile P) (numericRepresent c)) =
      numericRepresent (OracleCounter.nextNumeric Z P c) := by
  rw [numericRepresent, next_numericCompile hI0, next_numericCompile hI0,
    next_next_represent]
  rfl

theorem numericRepresent_injective (hI0 : ModelsISigma 0 M ∅) :
    Function.Injective (numericRepresent : OracleCounter.NumericConfiguration r M → Configuration M r M) := by
  intro c d h
  apply represent_injective
  apply Configuration.ext
  · exact encodeState_injective hI0 (congrArg Configuration.state h)
  · exact congrArg (fun z : Configuration M r M ↦ z.tapes) h

noncomputable def representCode (a : M) : M :=
  encode (numericRepresent (⟨mUnpair1 a, OracleCounter.registers a⟩ : OracleCounter.NumericConfiguration r M))

theorem representCode_encodeNumeric (hI0 : ModelsISigma 0 M ∅)
    (c : OracleCounter.NumericConfiguration r M) :
    representCode (r := r) (OracleCounter.encodeNumeric c) = encode (numericRepresent c) := by
  have hregs : OracleCounter.registers (OracleCounter.encodeNumeric c) = c.registers := by
    funext i
    simp [OracleCounter.registers, OracleCounter.encodeNumeric, mUnpair2_mPair hI0,
      OracleCounter.registerAt_encodeRegisters hI0]
  simp only [representCode, OracleCounter.encodeNumeric, mUnpair1_mPair hI0] at *
  rw [hregs]

namespace Syntax

abbrev BF := UniformBoundedFunction.{u}

noncomputable def mainState {p : ℕ} (Q : BF p) : BF p := (UniformBoundedFunction.const 0).pair Q
noncomputable def finishState {p : ℕ} (Q : BF p) : BF p := (UniformBoundedFunction.const 1).pair Q
noncomputable def decrementState {p : ℕ} (Q : BF p) : BF p := (UniformBoundedFunction.const 2).pair Q

noncomputable def representation {p : ℕ} (r : ℕ) (A : BF p) : BF p :=
  (mainState A.unpairLeft).pair
    (OracleCounter.Syntax.encodeRegisters (fun i : Fin r ↦
      (marked (OracleCounter.Syntax.registerAt i A.unpairRight)).pair (.const 0)))

@[simp] theorem eval_mainState {p : ℕ} (Q : BF p) (v : Fin p → M) :
    (mainState Q).eval v = encodeState (.main (Q.eval v)) := by
  simp [mainState, encodeState]

@[simp] theorem eval_finishState {p : ℕ} (Q : BF p) (v : Fin p → M) :
    (finishState Q).eval v = encodeState (.finish (Q.eval v)) := by
  simp [finishState, encodeState]

@[simp] theorem eval_decrementState {p : ℕ} (Q : BF p) (v : Fin p → M) :
    (decrementState Q).eval v = encodeState (.decrement (Q.eval v)) := by
  simp [decrementState, encodeState]

@[simp] theorem eval_representation {p : ℕ} (r : ℕ) (A : BF p) (v : Fin p → M) :
    (representation r A).eval v = representCode (r := r) (A.eval v) := by
  simp [representation, representCode, numericRepresent, represent, Configuration.mapControl,
    encode, encodeTapes, registerTapes, unary, OracleCounter.registers]

end Syntax

theorem representCode_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Function (fun v : Fin 1 → M ↦ representCode (r := r) (v 0)) :=
  ((Syntax.representation r (.var 0)).delta0 hI0).congr (fun v ↦ by simp)

end Pigeonhole_Principle.OracleMultitape
