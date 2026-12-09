module

public import Pigeonhole_Principle.OracleTuringPrograms
public import Pigeonhole_Principle.OracleTuringSegments
public import Pigeonhole_Principle.RankSupport
public import Pigeonhole_Principle.OracleProgramEvaluation
public import Pigeonhole_Principle.OracleTraceDeterminism

@[expose] public section

namespace Pigeonhole_Principle.OracleTuring

open ExpArith

universe u

noncomputable def erasePathFunction : UniformBoundedFunction.{u} 2 :=
  let X : UniformBoundedFunction.{u} 2 := .var 0
  let J : UniformBoundedFunction.{u} 2 := .var 1
  .ite (.le J X) (Syntax.config (.const 1) (.const 0) (Syntax.inputTape (X.subM J)))
    (Syntax.config (.const 0) (.const 0) (.const 0))

variable {M : Type u} [ExpArith M]

noncomputable def erasePath (x j : M) : M := erasePathFunction.eval ![x, j]

theorem erasePath_eq (x j : M) : erasePath x j =
    if j ≤ x then configuration 1 0 (inputTape (subM x j)) else configuration 0 0 0 := by
  classical
  simp [erasePath, erasePathFunction]

theorem erasePath_zero (x : M) : erasePath x 0 = initial x := by
  simp [erasePath_eq, initial]

theorem erasePath_last (x : M) : erasePath x (x + 1) = configuration 0 0 0 := by
  simp [erasePath_eq, not_le_of_gt (ExpArith.lt_add_one x)]

theorem erasePath_step (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (x j : M) (hj : j < x + 1) :
    Step Z eraseProgram (erasePath x j) (erasePath x (j + 1)) := by
  have hjx : j ≤ x := lt_add_one_iff.mp hj
  change erasePath x (j + 1) = next Z eraseProgram (erasePath x j)
  rcases lt_or_eq_of_le hjx with hlt | rfl
  · have hj1 : j + 1 ≤ x := add_one_le_iff.mpr hlt
    simp only [erasePath_eq, ite_eq_left hjx, ite_eq_left hj1]
    rw [← subM_add_one_add_one hlt, next_erase_succ hI0 Z]
  · rw [erasePath_last, erasePath_eq, ite_eq_left le_rfl, subM_self, inputTape_zero,
      next_erase_zero hI0 Z]

theorem erasePath_bound (hI0 : ModelsISigma 0 M ∅) (x j : M) :
    erasePath x j < exp2 (configuration 1 0 (exp2 x)) := by
  apply lt_of_le_of_lt _ (lt_exp2 _)
  rw [erasePath_eq]
  split_ifs
  · exact mPair_mono_right hI0 (mPair_mono_right hI0
      ((subM_le _ _).trans (exp2_mono (subM_le x j))))
  · exact (mPair_mono_left hI0 zero_le).trans
      (mPair_mono_right hI0 (mPair_mono_right hI0 zero_le))

theorem erasePath_definable (hI0 : ModelsISigma 0 M ∅) (x : M) :
    Delta0Function (fun v : Fin 1 → M ↦ erasePath x (v 0)) := by
  have hf := (erasePathFunction.delta0 hI0).comp
    ![fun _ : Fin 1 → M ↦ x, fun v ↦ v 0]
    (by intro i; fin_cases i; exact Delta0Function.const x; exact Delta0Function.var 0)
  exact hf.congr (fun v ↦ by congr 1; funext i; fin_cases i <;> rfl)

theorem exists_erase_trace (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (x : M) :
    ∃ t : M, traceLength t = x + 1 ∧ Halts Z eraseProgram x 0 t := by
  obtain ⟨t, hlen, ht⟩ := exists_segment_of_path hI0 (erasePath_definable hI0 x)
    (configuration 1 0 (exp2 x)) (x + 1) (fun j _ ↦ erasePath_bound hI0 x j)
    (erasePath_zero x) (erasePath_last x) (erasePath_step hI0 Z x)
  refine ⟨t, hlen, ?_⟩
  simpa only [rightTape_configuration hI0] using ht.halts (state_configuration hI0 0 0 0)

theorem computes_erase (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (x : M) :
    Computes Z eraseProgram x 0 := by
  obtain ⟨t, _, ht⟩ := exists_erase_trace hI0 Z x
  exact ⟨t, ht⟩

theorem computes_erase_iff (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (x y : M) :
    Computes Z eraseProgram x y ↔ y = 0 :=
  ⟨fun h ↦ h.deterministic hI0 (computes_erase hI0 Z x), by rintro rfl; exact computes_erase hI0 Z x⟩

theorem erase_compiles_literal_zero (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (x y : M) :
    Computes Z eraseProgram x y ↔ OracleProgram.Computes Z (OracleProgram.literal 0) x y := by
  rw [computes_erase_iff hI0 Z]
  constructor
  · rintro rfl
    exact OracleProgram.computes_literal hI0 Z 0 x
  · intro h
    exact h.deterministic hI0 (OracleProgram.computes_literal hI0 Z 0 x)

theorem total_erase (hI0 : ModelsISigma 0 M ∅) (Z : Set M) : Total Z (eraseProgram : M) :=
  fun x ↦ ⟨0, computes_erase hI0 Z x⟩

end Pigeonhole_Principle.OracleTuring
