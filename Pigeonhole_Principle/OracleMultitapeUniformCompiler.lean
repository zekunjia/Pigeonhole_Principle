module

public import Pigeonhole_Principle.OracleMultitapeCompilerBounds
public import Pigeonhole_Principle.OracleCounterUniformLinking

@[expose] public section

namespace Pigeonhole_Principle.OracleMultitape

universe u

variable {r p q : ℕ} {M : Type u} [ExpArith M]

namespace UniformCodedProgram

noncomputable def comp (P : UniformCodedProgram.{u} r p)
    (F : Fin p → UniformBoundedFunction.{u} q) : UniformCodedProgram.{u} r q :=
  ⟨P.length.comp F, P.width.comp F, P.code.comp F⟩

@[simp] theorem eval_comp (P : UniformCodedProgram.{u} r p)
    (F : Fin p → UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (P.comp F).eval v = P.eval (fun i ↦ (F i).eval v) := rfl

end UniformCodedProgram

noncomputable def compileUniform (P : OracleCounter.UniformCodedProgram.{u} r p) :
    UniformCodedProgram.{u} r p :=
  (compileProgramFunction r).comp ![P.length, P.width, P.code]

@[simp] theorem eval_compileUniform (P : OracleCounter.UniformCodedProgram.{u} r p) (v : Fin p → M) :
    (compileUniform P).eval v = compileTable (P.eval v) := by
  rw [compileUniform, UniformCodedProgram.eval_comp]
  congr 1
  ext i
  fin_cases i <;> rfl

noncomputable def compileExecutableCode (P : OracleCounter.UniformExecutable.{u} r p) :
    UniformBoundedFunction.{u} p :=
  (Syntax.mainState P.entry).pair (compileUniform P.program).encoded

@[simp] theorem eval_compileExecutableCode (P : OracleCounter.UniformExecutable.{u} r p)
    (v : Fin p → M) :
    (compileExecutableCode P).eval v =
      ExpArith.mPair (encodeState (.main (P.entry.eval v))) (compileTable (P.program.eval v)).encode := by
  simp [compileExecutableCode]

end Pigeonhole_Principle.OracleMultitape
