module

public import Pigeonhole_Principle.GroundTripleRun

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

namespace Syntax

noncomputable def isColoring : UniformBoundedPredicate.{u} 2 :=
  let E : UniformBoundedFunction.{u} 3 := .var 0
  let χ : UniformBoundedFunction.{u} 3 := .var 1
  let τ : UniformBoundedFunction.{u} 3 := .var 2
  let val := UniformBoundedFunction.seq (.const 2) χ τ
  let body := ((UniformBoundedPredicate.eq val (.const 0)).not).imp
    ((PairProductSyntax.tripleBelow.comp ![E, τ]).and
      (UniformBoundedPredicate.lt val (.const 3)))
  (UniformBoundedPredicate.lt (.var 1)
    (((UniformBoundedFunction.const 2).mul (.tripleBound (.var 0))).exp2)).and
      (body.allBound (.tripleBound (.var 0)))

noncomputable def colorExtends : UniformBoundedPredicate.{u} 3 :=
  let χ : UniformBoundedFunction.{u} 4 := .var 1
  let ψ : UniformBoundedFunction.{u} 4 := .var 2
  let τ : UniformBoundedFunction.{u} 4 := .var 3
  let old := UniformBoundedFunction.seq (.const 2) χ τ
  let new := UniformBoundedFunction.seq (.const 2) ψ τ
  (((UniformBoundedPredicate.eq old (.const 0)).not).imp
    (UniformBoundedPredicate.eq new old)).allBound (.tripleBound (.var 0))

theorem eval_isColoring (_hI0 : ModelsISigma 0 M ∅) (v : Fin 2 → M) :
    isColoring.{u}.eval v ↔ IsColoring (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [isColoring, IsColoring, colorValue, PairProductSyntax.tripleBelow,
    TripleBelow, tripleFirst, tripleSecond, tripleThird]

theorem eval_extends (v : Fin 3 → M) :
    colorExtends.{u}.eval v ↔ Extends (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [colorExtends, Extends, colorValue]

end Syntax

theorem delta0_isColoring (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 2 → M ↦ IsColoring (v 0) (v 1)) :=
  (Syntax.isColoring.definable hI0).congr (Syntax.eval_isColoring hI0)

theorem delta0_extends (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 3 → M ↦ Extends (v 0) (v 1) (v 2)) :=
  (Syntax.colorExtends.definable hI0).congr Syntax.eval_extends

theorem isColoring_zero (E : M) : IsColoring E 0 :=
  ⟨exp2_pos _, fun τ _hτ hn ↦ (hn (seqAt_zero 2 τ)).elim⟩

theorem RunTrace.isColoring (hI0 : ModelsISigma 0 M ∅) {p T Q c : M}
    (hc : RunTrace p T Q c) :
    ∀ j ≤ runLength p T, IsColoring (parameterE p) (seqAt (runWidth p) c j) := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦
      IsColoring (parameterE p) (seqAt (runWidth p) c (v 0))) :=
    (delta0_isColoring hI0).comp ![fun _ ↦ parameterE p, fun v ↦ seqAt (runWidth p) c (v 0)]
      (by intro i; fin_cases i
          · exact .const _
          · exact .seq hI0 (.const _) (.const _) (.var 0))
  have hp := ((Delta0Function.var 0).le (.const (runLength p T))).imp hd
  apply hp.induction hI0
  · intro _
    change IsColoring (parameterE p) (seqAt (runWidth p) c 0)
    rw [hc.2.1]
    exact isColoring_zero _
  · intro j ih hj
    have hj' := add_one_le_iff.mp hj
    change j ≤ runLength p T → IsColoring (parameterE p) (seqAt (runWidth p) c j) at ih
    change IsColoring (parameterE p) (seqAt (runWidth p) c (j + 1))
    rw [hc.2.2 j hj']
    exact stepColor_isColoring hI0 (ih hj'.le)

theorem RunTrace.extends (hI0 : ModelsISigma 0 M ∅) {p T Q c : M}
    (hc : RunTrace p T Q c) {i j : M} (hij : i ≤ j) (hj : j ≤ runLength p T) :
    Extends (parameterE p) (seqAt (runWidth p) c i) (seqAt (runWidth p) c j) := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦
      Extends (parameterE p) (seqAt (runWidth p) c i)
        (seqAt (runWidth p) c (i + v 0))) :=
    (delta0_extends hI0).comp
      ![fun _ ↦ parameterE p, fun _ ↦ seqAt (runWidth p) c i,
        fun v ↦ seqAt (runWidth p) c (i + v 0)]
      (by intro q; fin_cases q
          · exact .const _
          · exact .const _
          · exact .seq hI0 (.const _) (.const _) ((Delta0Function.const i).add (.var 0)))
  have hp := (((Delta0Function.const i).add (.var 0)).le (.const (runLength p T))).imp hd
  have hh : ∀ s, i + s ≤ runLength p T → Extends (parameterE p)
      (seqAt (runWidth p) c i) (seqAt (runWidth p) c (i + s)) := by
    apply hp.induction hI0
    · intro _
      simpa using Extends.refl (parameterE p) (seqAt (runWidth p) c i)
    · intro s ih hs
      change i + (s + 1) ≤ runLength p T at hs
      change i + s ≤ runLength p T → Extends (parameterE p)
        (seqAt (runWidth p) c i) (seqAt (runWidth p) c (i + s)) at ih
      have hs' : i + s < runLength p T :=
        add_one_le_iff.mp (by simpa only [add_assoc] using hs)
      have hi := ih hs'.le
      change Extends (parameterE p) (seqAt (runWidth p) c i)
        (seqAt (runWidth p) c (i + (s + 1)))
      rw [← add_assoc, hc.2.2 (i + s) hs']
      exact hi.trans (stepColor_extends hI0 _ _ _ _)
  have he := add_subM_cancel hij
  have hh' := hh (subM j i) (by simpa only [he] using hj)
  simpa only [he] using hh'

theorem runColor_isColoring (hI0 : ModelsISigma 0 M ∅) (p T Q : M) :
    IsColoring (parameterE p) (runColor p T Q) :=
  (traceCode_spec hI0 p T Q).isColoring hI0 _ le_rfl

end Pigeonhole_Principle.GroundTriples
