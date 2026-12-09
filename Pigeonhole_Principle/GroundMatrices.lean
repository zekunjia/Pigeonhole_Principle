module

public import Pigeonhole_Principle.GroundFormulaCodes
public import Pigeonhole_Principle.GroundWitnessSyntax
public import Pigeonhole_Principle.GroundTermModel
public import Pigeonhole_Principle.UniformBinaryStrings

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundMatrix

open ExpArith Ground

universe u
abbrev F (p : ℕ) := UniformBoundedFunction.{u} p
abbrev P (p : ℕ) := UniformBoundedPredicate.{u} p

variable {M : Type u} [ExpArith M] {p : ℕ}

noncomputable def litF (a : F p) : F p := ((UniformBoundedFunction.const 0).pair a).add (.const 1)
noncomputable def appF (f x y : F p) : F p := ((f.add (.const 1)).pair (x.pair y)).add (.const 1)
noncomputable def atomF (f x y : F p) : F p := f.pair (x.pair y)

@[simp] theorem litF_eval (a : F p) (v : Fin p → M) : (litF a).eval v = lit (a.eval v) := by simp [litF,lit]
@[simp] theorem appF_eval (f x y : F p) (v : Fin p → M) :
    (appF f x y).eval v = app (f.eval v) (x.eval v) (y.eval v) := by simp [appF,app]
@[simp] theorem atomF_eval (f x y : F p) (v : Fin p → M) :
    (atomF f x y).eval v = atom (f.eval v) (x.eval v) (y.eval v) := by simp [atomF,atom]

noncomputable def args : {m : ℕ} → (Fin m → F p) → F p
  | 0,_ => litF (.const 0)
  | _+1,v => appF (.const 3) (v 0) (args (Fin.tail v))

theorem args_eval {m : ℕ} (v : Fin m → F p) (x : Fin p → M) :
    (args v).eval x = packedArgs (fun i => (v i).eval x) := by
  induction m with
  | zero => simp [args,packedArgs]
  | succ m ih => simp [args,packedArgs,ih]; rfl

noncomputable def witness {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → F p) : F p :=
  appF (.const (4+2*GroundCode.formulaKey ψ)) (args v) (litF (.const 0))

theorem witness_eval {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → F p) (x : Fin p → M) :
    (witness ψ v).eval x = canonicalCounter GroundCode.formulaKey ψ (fun i => (v i).eval x) := by
  simp only [witness,canonicalCounter,appF_eval,litF_eval,UniformBoundedFunction.eval_const,args_eval,Nat.cast_zero]

noncomputable def term {m : ℕ} (v : Fin m → F p) : L2Term m → F p
  | .var j => v j
  | .zero => litF (.const 0)
  | .one => litF (.const 1)
  | .add s t => appF (.const 0) (term v s) (term v t)
  | .mul s t => appF (.const 1) (term v s) (term v t)
  | .exp2 s => appF (.const 2) (term v s) (litF (.const 0))

theorem term_eval {m : ℕ} (v : Fin m → F p) (t : L2Term m) (x : Fin p → M) :
    (term v t).eval x = groundTerm (fun i => (v i).eval x) t := by
  induction t <;> simp [term,groundTerm, *]

structure Test (p : ℕ) where
  use : F.{u} p
  check : P.{u} p

noncomputable def Test.atom (mask index : F p) : Test p :=
  ⟨index.add (.const 1), .eq (BinaryString.Uniform.bit mask index) (.const 1)⟩

noncomputable def Test.imp (l r : Test p) : Test p :=
  ⟨l.use.add r.use,l.check.imp r.check⟩

noncomputable def compile (mask : F p) : {m : ℕ} → FOFormula m → (Fin m → F p) → Test p
  | _,.falsum,_ => ⟨.const 0,.lt (.const 0) (.const 0)⟩
  | _,.eq s t,v => .atom mask (atomF (.const 0) (term v s) (term v t))
  | _,.le s t,v => .atom mask (atomF (.const 1) (term v s) (term v t))
  | _,.mem i _,_ => i.elim0
  | _,.imp φ ψ,v => (compile mask φ v).imp (compile mask ψ v)
  | _,.all φ,v => compile mask φ (Fin.snoc v (witness φ v))

def Agree (X : Set M) (mask bound : M) : Prop := ∀ i < bound, BinaryString.bit mask i = 1 ↔ i ∈ X

theorem Agree.mono {X : Set M} {mask a b : M} (h : Agree X mask b) (hab : a ≤ b) :
    Agree X mask a := fun _ hi => h _ (hi.trans_le hab)

theorem compile_iff (mask : F p) (X : Set M) {m : ℕ} (φ : FOFormula m)
    (v : Fin m → F p) (x : Fin p → M)
    (h : Agree X (mask.eval x) ((compile mask φ v).use.eval x)) :
    (compile mask φ v).check.eval x ↔ sat X (canonicalCounter GroundCode.formulaKey) φ (fun i => (v i).eval x) := by
  cases φ with
  | falsum => simp [compile,sat]
  | eq s t =>
    simp [compile,Test.atom,sat,term_eval] at h ⊢
    exact h _ (ExpArith.lt_add_one _)
  | le s t =>
    simp [compile,Test.atom,sat,term_eval] at h ⊢
    exact h _ (ExpArith.lt_add_one _)
  | mem i _ => exact i.elim0
  | imp φ ψ =>
    simp only [compile, Test.imp, UniformBoundedFunction.eval_add, UniformBoundedPredicate.eval_imp, sat] at h ⊢
    exact imp_congr (compile_iff mask X φ v x (h.mono le_self_add))
      (compile_iff mask X ψ v x (h.mono le_add_self))
  | all ψ =>
    simp only [compile,sat] at h ⊢
    apply Iff.trans (compile_iff mask X ψ _ x h)
    apply iff_of_eq
    apply congrArg (sat X _ ψ)
    ext j
    cases j using Fin.lastCases <;> simp [witness_eval]
termination_by sizeOf φ

end Pigeonhole_Principle.UniversalSequence.GroundMatrix
