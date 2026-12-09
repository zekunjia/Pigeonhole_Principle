module

public import Pigeonhole_Principle.GroundTripleRunStep

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

noncomputable def runWidth (p : M) : M := 2 * tripleIndexBound (parameterE p)
noncomputable def runLength (p T : M) : M := parameterE0 p * (T + 1)

def RunTrace (p T Q c : M) : Prop :=
  c < exp2 (runWidth p * (runLength p T + 1)) ∧
    seqAt (runWidth p) c 0 = 0 ∧
      ∀ j < runLength p T,
        seqAt (runWidth p) c (j + 1) = stepColor p Q j (seqAt (runWidth p) c j)

namespace Syntax

noncomputable def runWidth : UniformBoundedFunction.{u} 1 :=
  (UniformBoundedFunction.const 2).mul
    (UniformBoundedFunction.tripleBound (UniformBoundedFunction.var 0).unpairRight)

noncomputable def runLength : UniformBoundedFunction.{u} 2 :=
  (UniformBoundedFunction.var 0).unpairLeft.unpairRight.mul
    ((UniformBoundedFunction.var 1).add (.const 1))

@[simp] theorem eval_runWidth (v : Fin 1 → M) :
    runWidth.{u}.eval v = GroundTriples.runWidth (v 0) := by
  simp [runWidth, GroundTriples.runWidth, parameterE]

@[simp] theorem eval_runLength (v : Fin 2 → M) :
    runLength.{u}.eval v = GroundTriples.runLength (v 0) (v 1) := by
  simp [runLength, GroundTriples.runLength, parameterE0, parameterA]

theorem exists_uniformRun : ∃ F : UniformBoundedFunction.{u} 3,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin 3 → M),
      RunTrace (v 0) (v 1) (v 2) (F.eval v) := by
  let K : UniformBoundedFunction.{u} 3 := runWidth.comp ![UniformBoundedFunction.var 0]
  let N : UniformBoundedFunction.{u} 3 := runLength.comp ![UniformBoundedFunction.var 0, .var 1]
  have hK {M : Type u} [ExpArith M] (v : Fin 3 → M) :
      K.eval v = GroundTriples.runWidth (v 0) := by simp [K]
  have hN {M : Type u} [ExpArith M] (v : Fin 3 → M) :
      N.eval v = GroundTriples.runLength (v 0) (v 1) := by simp [N]
  obtain ⟨F, hF⟩ := UniformBoundedFunction.exists_boundedRecursion runStep K (.const 0) N
    (by intro M _ hI0 v; exact exp2_pos _)
    (by
      intro M _ hI0 v j _hj χ hχ
      rw [eval_runStep hI0, hK]
      rw [hK] at hχ
      exact stepColor_bound hI0 _ _ _ _ hχ)
  refine ⟨F, fun {M} _ hI0 v ↦ ?_⟩
  have hh := hF hI0 v
  simp only [hK, hN, UniformBoundedFunction.eval_const, Nat.cast_zero] at hh
  refine ⟨hh.1, hh.2.1, fun j hj ↦ ?_⟩
  have ht := hh.2.2 j hj
  have hv : Fin.snoc (Fin.snoc v j) (seqAt (GroundTriples.runWidth (v 0)) (F.eval v) j) =
      ![v 0, v 1, v 2, j, seqAt (GroundTriples.runWidth (v 0)) (F.eval v) j] := by
    ext i; fin_cases i <;> rfl
  rw [hv, eval_runStep hI0] at ht
  exact ht

noncomputable def runTraceFunction : UniformBoundedFunction.{u} 3 :=
  exists_uniformRun.choose

theorem runTraceFunction_spec (hI0 : ModelsISigma 0 M ∅) (v : Fin 3 → M) :
    RunTrace (v 0) (v 1) (v 2) (runTraceFunction.{u}.eval v) :=
  exists_uniformRun.choose_spec hI0 v

noncomputable def runColorFunction : UniformBoundedFunction.{u} 3 :=
  .seq (runWidth.comp ![.var 0]) runTraceFunction (runLength.comp ![.var 0, .var 1])

end Syntax

noncomputable def traceCode (p T Q : M) : M := Syntax.runTraceFunction.{u}.eval ![p, T, Q]
noncomputable def runColor (p T Q : M) : M :=
  seqAt (runWidth p) (traceCode p T Q) (runLength p T)

theorem traceCode_spec (hI0 : ModelsISigma 0 M ∅) (p T Q : M) :
    RunTrace p T Q (traceCode p T Q) := Syntax.runTraceFunction_spec hI0 _

theorem Syntax.eval_runColorFunction (v : Fin 3 → M) :
    runColorFunction.{u}.eval v = runColor (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp [runColorFunction, runColor, traceCode]

theorem scanIndex_lt (hI0 : ModelsISigma 0 M ∅) {p : M}
    (he : 0 < parameterE0 p) (j : M) : scanIndex p j < parameterE0 p := modM_lt hI0 he

theorem scanTime_le (hI0 : ModelsISigma 0 M ∅) {p T j : M}
    (he : 0 < parameterE0 p) (hj : j < runLength p T) : scanTime p j ≤ T := by
  apply lt_add_one_iff.mp
  by_contra hn
  have hd := mul_divM_add_modM hI0 (a := j) he
  have hle : runLength p T ≤ parameterE0 p * divM j (parameterE0 p) :=
    mul_le_mul_of_nonneg_left (le_of_not_gt hn) zero_le
  exact not_le_of_gt hj (hle.trans (le_self_add.trans hd.le))

theorem scan_at (_hI0 : ModelsISigma 0 M ∅) {p e t : M} (he : e < parameterE0 p) :
    scanIndex p (parameterE0 p * t + e) = e ∧
      scanTime p (parameterE0 p * t + e) = t := by
  have hh := divM_eq_and_modM_eq (a := parameterE0 p * t + e) (q := t) (r := e) rfl he
  exact ⟨hh.2, hh.1⟩

theorem scanPosition_lt {p e t T : M} (he : e < parameterE0 p) (ht : t ≤ T) :
    parameterE0 p * t + e < runLength p T := by
  calc
    parameterE0 p * t + e < parameterE0 p * t + parameterE0 p :=
      add_lt_add_of_le_of_lt le_rfl he
    _ = parameterE0 p * (t + 1) := by rw [mul_add, mul_one]
    _ ≤ parameterE0 p * (T + 1) := mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) zero_le

end Pigeonhole_Principle.GroundTriples
