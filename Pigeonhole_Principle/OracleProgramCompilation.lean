module

public import Pigeonhole_Principle.OracleProgramEvaluation
public import Pigeonhole_Principle.UniformBoundedChoice

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

universe u

noncomputable def nodeCode {r : ℕ} (kind : Kind) (A : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r :=
  (UniformBoundedFunction.pair (.const kind.val) A).add (.const 1)

noncomputable def literalCode {r : ℕ} (A : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := nodeCode 0 A

noncomputable def inputProgram {r : ℕ} : UniformBoundedFunction.{u} r := nodeCode 1 (.const 0)

noncomputable def binaryCode {r : ℕ} (kind : Kind)
    (A B : UniformBoundedFunction.{u} r) : UniformBoundedFunction.{u} r := nodeCode kind (A.pair B)

noncomputable def headProgram {r : ℕ} : UniformBoundedFunction.{u} r := nodeCode 5 inputProgram
noncomputable def tailProgram {r : ℕ} : UniformBoundedFunction.{u} r := nodeCode 6 inputProgram

noncomputable def shiftProgram {r : ℕ} (A : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := binaryCode 14 A tailProgram

noncomputable def liftVariables {m r : ℕ} (V : Fin m → UniformBoundedFunction.{u} r) :
    Fin (m + 1) → UniformBoundedFunction.{u} r := Fin.snoc (fun i ↦ shiftProgram (V i)) headProgram

noncomputable def termProgram {m r : ℕ} (V : Fin m → UniformBoundedFunction.{u} r) :
    L2Term m → UniformBoundedFunction.{u} r
  | .var i => V i
  | .zero => literalCode (.const 0)
  | .one => literalCode (.const 1)
  | .add s t => binaryCode 2 (termProgram V s) (termProgram V t)
  | .mul s t => binaryCode 3 (termProgram V s) (termProgram V t)
  | .exp2 t => nodeCode 4 (termProgram V t)

section Correctness

variable {M : Type u} [ExpArith M] {r : ℕ}

@[simp] theorem eval_nodeCode (kind : Kind) (A : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (nodeCode kind A).eval v = node kind (A.eval v) := by simp [nodeCode, node]

@[simp] theorem eval_literalCode (A : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (literalCode A).eval v = literal (A.eval v) := eval_nodeCode _ _ _

@[simp] theorem eval_inputProgram (v : Fin r → M) : inputProgram.eval v = (inputCode : M) := by
  simp only [inputProgram, eval_nodeCode, UniformBoundedFunction.eval_const, Nat.cast_zero, inputCode]

@[simp] theorem eval_binaryCode (kind : Kind) (A B : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (binaryCode kind A B).eval v = binary kind (A.eval v) (B.eval v) := by
  simp only [binaryCode, eval_nodeCode, UniformBoundedFunction.eval_pair, binary]

@[simp] theorem eval_headProgram (v : Fin r → M) : headProgram.eval v = node 5 (inputCode : M) := by
  simp only [headProgram, eval_nodeCode, eval_inputProgram]

@[simp] theorem eval_tailProgram (v : Fin r → M) : tailProgram.eval v = node 6 (inputCode : M) := by
  simp only [tailProgram, eval_nodeCode, eval_inputProgram]

@[simp] theorem eval_shiftProgram (A : UniformBoundedFunction.{u} r) (v : Fin r → M) :
    (shiftProgram A).eval v = binary 14 (A.eval v) (node 6 inputCode) := by
  simp only [shiftProgram, eval_binaryCode, eval_tailProgram]

theorem computes_headProgram (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (v : Fin r → M) (j x : M) :
    Computes Z (headProgram.eval v) (mPair j x) j := by
  simpa only [eval_headProgram, mUnpair1_mPair hI0] using
    (computes_input hI0 Z (mPair j x)).unpairLeft hI0

theorem computes_shiftProgram (hI0 : ModelsISigma 0 M ∅) {Z : Set M}
    (A : UniformBoundedFunction.{u} r) (v : Fin r → M) {x y : M}
    (h : Computes Z (A.eval v) x y) (j : M) :
    Computes Z ((shiftProgram A).eval v) (mPair j x) y := by
  have ht : Computes Z (node 6 inputCode) (mPair j x) x := by
    simpa only [mUnpair2_mPair hI0] using (computes_input hI0 Z (mPair j x)).unpairRight hI0
  simpa only [eval_shiftProgram] using ht.compose hI0 h

theorem liftVariables_correct (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {m : ℕ}
    (V : Fin m → UniformBoundedFunction.{u} r) (params : Fin r → M) (x : M) (v : Fin m → M)
    (hV : ∀ i, Computes Z ((V i).eval params) x (v i)) (j : M) :
    ∀ i : Fin (m + 1), Computes Z (((liftVariables V) i).eval params) (mPair j x)
      ((Fin.snoc v j : Fin (m + 1) → M) i) := by
  intro i
  cases i using Fin.lastCases
  · simpa only [liftVariables, Fin.snoc_last] using computes_headProgram hI0 Z params j x
  · simpa only [liftVariables, Fin.snoc_castSucc] using computes_shiftProgram hI0 _ params (hV _) j

theorem termProgram_correct (hI0 : ModelsISigma 0 M ∅) {Z : Set M} {m : ℕ}
    (V : Fin m → UniformBoundedFunction.{u} r) (t : L2Term m) (params : Fin r → M)
    (x : M) (v : Fin m → M) (hV : ∀ i, Computes Z ((V i).eval params) x (v i)) :
    Computes Z ((termProgram V t).eval params) x (t.eval v) := by
  induction t with
  | var i => exact hV i
  | zero => simpa [termProgram] using computes_literal hI0 Z 0 x
  | one => simpa [termProgram] using computes_literal hI0 Z 1 x
  | add s t hs ht => simpa [termProgram] using hs.add hI0 ht
  | mul s t hs ht => simpa [termProgram] using hs.mul hI0 ht
  | exp2 t ht => simpa [termProgram] using ht.exp2 hI0

end Correctness

end Pigeonhole_Principle.OracleProgram
