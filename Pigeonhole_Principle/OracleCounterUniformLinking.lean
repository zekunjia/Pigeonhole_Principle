module

public import Pigeonhole_Principle.OracleCounterNumericPaths
public import Pigeonhole_Principle.OracleCounterFiniteTables

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter

universe u

variable {r p q : ℕ} {M : Type u} [ExpArith M]

namespace UniformCodedProgram

noncomputable def comp (P : UniformCodedProgram.{u} r p)
    (F : Fin p → UniformBoundedFunction.{u} q) : UniformCodedProgram.{u} r q :=
  ⟨P.length.comp F, P.width.comp F, P.code.comp F⟩

@[simp] theorem eval_comp (P : UniformCodedProgram.{u} r p)
    (F : Fin p → UniformBoundedFunction.{u} q) (v : Fin q → M) :
    (P.comp F).eval v = P.eval (fun i ↦ (F i).eval v) := rfl

noncomputable def prependLoader (i : Fin r) (A : UniformBoundedFunction.{u} p)
    (P : UniformCodedProgram.{u} r p) (E : UniformBoundedFunction.{u} p) :
    UniformCodedProgram.{u} r p :=
  (loaderProgramFunction i).comp ![A, P.length, P.width, P.code, E]

@[simp] theorem eval_prependLoader (i : Fin r) (A : UniformBoundedFunction.{u} p)
    (P : UniformCodedProgram.{u} r p) (E : UniformBoundedFunction.{u} p) (v : Fin p → M) :
    (P.prependLoader i A E).eval v = OracleCounter.prependLoader i (A.eval v) (P.eval v) (E.eval v) := by
  rw [prependLoader, eval_comp]
  congr 1
  ext j
  fin_cases j <;> rfl

end UniformCodedProgram

noncomputable def loaderEntryFunction (A E : UniformBoundedFunction.{u} p) :
    UniformBoundedFunction.{u} p := .ite (.eq A (.const 0)) E (.const 1)

@[simp] theorem eval_loaderEntryFunction (A E : UniformBoundedFunction.{u} p) (v : Fin p → M) :
    (loaderEntryFunction A E).eval v = loaderEntry (A.eval v) (E.eval v) := by
  classical
  simp [loaderEntryFunction, loaderEntry]

structure UniformExecutable (r p : ℕ) where
  program : UniformCodedProgram.{u} r p
  entry : UniformBoundedFunction.{u} p

namespace UniformExecutable

noncomputable def load (P : UniformExecutable.{u} r p) (i : Fin r)
    (A : UniformBoundedFunction.{u} p) : UniformExecutable.{u} r p :=
  ⟨P.program.prependLoader i A P.entry, loaderEntryFunction A P.entry⟩

noncomputable def loadList (P : UniformExecutable.{u} r p) :
    List (Fin r × UniformBoundedFunction.{u} p) → UniformExecutable.{u} r p
  | [] => P
  | (i, A) :: xs => (P.loadList xs).load i A

noncomputable def encoded (P : UniformExecutable.{u} r p) : UniformBoundedFunction.{u} p :=
  P.entry.pair P.program.encoded

end UniformExecutable

end Pigeonhole_Principle.OracleCounter
