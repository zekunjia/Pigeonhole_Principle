module

public import Pigeonhole_Principle.GroundTripleRunCompatibility

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith

universe u

set_option warning.simp.otherHead false in
attribute [local simp] UniformBoundedFunction.eval_vecCons UniformBoundedFunction.eval_vecEmpty
  UniformBoundedFunction.eval_snoc

variable {M : Type u} [ExpArith M]

namespace Syntax

noncomputable def candidateBit : UniformBoundedPredicate.{u} 4 :=
  .eq (.bit (.var 0) ((UniformBoundedFunction.var 2).pair (.var 3))) (.const 1)

theorem exists_firstTrigger : ∃ F : UniformBoundedFunction.{u} 3,
    ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (v : Fin 3 → M),
      F.eval v ≤ v 1 + 1 ∧
        (F.eval v ≤ v 1 → RequestTrigger (v 0) (v 2) (F.eval v)) ∧
        ∀ s < F.eval v, bitM (v 0) (mPair (v 2) s) ≠ 1 := by
  obtain ⟨F, hF⟩ := UniformBoundedFunction.exists_minimum candidateBit
    ((UniformBoundedFunction.var 1).add (.const 1))
  refine ⟨F, fun {M} _ hI0 v ↦ ?_⟩
  have hh := hF hI0 v
  simp only [UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_const, Nat.cast_one] at hh
  have hv (x : M) : Fin.snoc v x = ![v 0, v 1, v 2, x] := by
    ext i; fin_cases i <;> rfl
  have hmin : ∀ s < F.eval v, bitM (v 0) (mPair (v 2) s) ≠ 1 := by
    intro s hs
    have h := hh.2.2 s hs
    rw [hv] at h
    simpa [candidateBit] using h
  refine ⟨hh.1, ?_, hmin⟩
  intro hle
  have hlt : F.eval v < v 1 + 1 := lt_add_one_iff.mpr hle
  have hpos := hh.2.1 hlt
  rw [hv] at hpos
  exact ⟨by simpa [candidateBit] using hpos, hmin⟩

noncomputable def firstTriggerFunction : UniformBoundedFunction.{u} 3 := exists_firstTrigger.choose

end Syntax

noncomputable def firstTrigger (Q T e : M) : M := Syntax.firstTriggerFunction.{u}.eval ![Q, T, e]

theorem firstTrigger_spec (hI0 : ModelsISigma 0 M ∅) (Q T e : M) :
    firstTrigger Q T e ≤ T + 1 ∧
      (firstTrigger Q T e ≤ T → RequestTrigger Q e (firstTrigger Q T e)) :=
  ⟨(Syntax.exists_firstTrigger.choose_spec hI0 _).1,
    (Syntax.exists_firstTrigger.choose_spec hI0 _).2.1⟩

theorem firstTrigger_eq (hI0 : ModelsISigma 0 M ∅) {Q T e t : M}
    (ht : RequestTrigger Q e t) (hT : t ≤ T) : firstTrigger Q T e = t := by
  have hmin := (Syntax.exists_firstTrigger.choose_spec hI0 ![Q, T, e]).2.2
  change ∀ s < firstTrigger Q T e, bitM Q (mPair e s) ≠ 1 at hmin
  have hle : firstTrigger Q T e ≤ T := by
    by_contra hn
    have hQ := (firstTrigger_spec hI0 Q T e).1
    have hEq : firstTrigger Q T e = T + 1 :=
      le_antisymm hQ (add_one_le_iff.mpr (lt_of_not_ge hn))
    exact hmin t (by rw [hEq]; exact lt_add_one_iff.mpr hT) ht.1
  exact requestTrigger_unique ((firstTrigger_spec hI0 Q T e).2 hle) ht

noncomputable def resultImage (R : ProcessingResult M) (a : M) : M := by
  classical
  exact if a = 0 then R.image1 else if a = 1 then R.image2 else R.image3

noncomputable def logDigit (p T Q c k : M) : M := by
  classical
  let e := divM k 3
  let t := firstTrigger Q T e
  let χ := seqAt (runWidth p) c (parameterE0 p * t + e)
  exact if t ≤ T then resultImage (processEncoded p (mUnpair1 t) χ) (modM k 3) else 0

namespace Syntax

theorem eval_firstTriggerFunction (v : Fin 3 → M) :
    firstTriggerFunction.{u}.eval v = firstTrigger (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rfl

noncomputable def logDigit : UniformBoundedFunction.{u} 5 :=
  let p : UniformBoundedFunction.{u} 5 := .var 0
  let e := (UniformBoundedFunction.var 4).divM (.const 3)
  let a := (UniformBoundedFunction.var 4).modM (.const 3)
  let t := firstTriggerFunction.comp ![.var 2, .var 1, e]
  let χ := UniformBoundedFunction.seq (runWidth.comp ![p]) (.var 3)
    ((p.unpairLeft.unpairRight.mul t).add e)
  let R := (encodedProcessor.comp ![p, t.unpairLeft, χ]).unpairRight
  let img := UniformBoundedFunction.ite (.eq a (.const 0)) R.unpairLeft
    (.ite (.eq a (.const 1)) R.unpairRight.unpairLeft R.unpairRight.unpairRight)
  .ite (.le t (.var 1)) img (.const 0)

theorem eval_logDigit (hI0 : ModelsISigma 0 M ∅) (v : Fin 5 → M) :
    logDigit.{u}.eval v = GroundTriples.logDigit (v 0) (v 1) (v 2) (v 3) (v 4) := by
  classical
  simp [logDigit, eval_firstTriggerFunction, eval_encodedProcessor,
    UniformBoundedFunction.eval_modM hI0, mUnpair1_mPair hI0, mUnpair2_mPair hI0,
    GroundTriples.logDigit, resultImage, parameterE0, parameterA]

end Syntax

theorem resultImage_bound (hI0 : ModelsISigma 0 M ∅) (p v χ a : M) :
    resultImage (processEncoded p v χ) a < exp2 (tripleIndexBound (parameterE p)) := by
  classical
  unfold resultImage
  split_ifs <;> exact phaseImage_bound hI0 _ _ _ _ _ _ _

theorem resultImage_cliqueBound (hI0 : ModelsISigma 0 M ∅) (p v χ a : M)
    (he : 2 ≤ parameterE0 p) : CliqueBound (parameterE p) (resultImage (processEncoded p v χ) a)
      (parameterE0 p) := by
  classical
  unfold resultImage
  split_ifs <;> exact phaseImage_cliqueBound hI0 _ _ _ _ _ _ _ he

theorem logDigit_bound (hI0 : ModelsISigma 0 M ∅) (p T Q c k : M) :
    logDigit p T Q c k < exp2 (tripleIndexBound (parameterE p)) := by
  classical
  dsimp only [logDigit]
  split_ifs
  · exact resultImage_bound hI0 _ _ _ _
  · exact exp2_pos _

def RunLog (p T Q c R : M) : Prop :=
  ∀ k < 3 * parameterE0 p, rowAt R k = logDigit p T Q c k

theorem exists_runLog (hI0 : ModelsISigma 0 M ∅) (p T Q c : M) : ∃ R, RunLog p T Q c R := by
  have hf : Delta0Function (fun v : Fin 1 → M ↦ logDigit p T Q c (v 0)) :=
    ((Syntax.logDigit.delta0 hI0).comp
      ![fun _ ↦ p, fun _ ↦ T, fun _ ↦ Q, fun _ ↦ c, fun v ↦ v 0]
      (by intro i; fin_cases i <;> first | exact .const _ | exact .var 0)).congr
      (fun v ↦ by rw [Syntax.eval_logDigit hI0]; rfl)
  exact exists_row_code hI0 hf (3 * parameterE0 p) (tripleIndexBound (parameterE p))
    (fun k _ ↦ logDigit_bound hI0 p T Q c k)

theorem RunLog.cliqueBound (hI0 : ModelsISigma 0 M ∅) {p T Q c R : M}
    (hR : RunLog p T Q c R) (he : 2 ≤ parameterE0 p) {k : M} (hk : k < 3 * parameterE0 p) :
    CliqueBound (parameterE p) (rowAt R k) (parameterE0 p) := by
  rw [hR k hk]
  classical
  dsimp only [logDigit]
  split_ifs
  · exact resultImage_cliqueBound hI0 _ _ _ _ he
  · exact cliqueBound_zero hI0 _ _ he

theorem logSlot_lt {p e a : M} (he : e < parameterE0 p) (ha : a < 3) :
    3 * e + a < 3 * parameterE0 p := by
  calc
    3 * e + a < 3 * e + 3 := add_lt_add_of_le_of_lt le_rfl ha
    _ = 3 * (e + 1) := by rw [mul_add, mul_one]
    _ ≤ 3 * parameterE0 p := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr he) zero_le

theorem RunLog.slot (hI0 : ModelsISigma 0 M ∅) {p T Q c R e t a : M}
    (hR : RunLog p T Q c R) (he : e < parameterE0 p) (ha : a < 3)
    (ht : RequestTrigger Q e t) (hT : t ≤ T) :
    rowAt R (3 * e + a) = resultImage
      (processEncoded p (mUnpair1 t) (seqAt (runWidth p) c (parameterE0 p * t + e))) a := by
  rw [hR _ (logSlot_lt he ha)]
  classical
  have hdm := divM_eq_and_modM_eq (a := 3 * e + a) (q := e) (r := a) rfl ha
  simp only [logDigit, hdm.1, hdm.2, firstTrigger_eq hI0 ht hT, ite_eq_left hT]

end Pigeonhole_Principle.GroundTriples
