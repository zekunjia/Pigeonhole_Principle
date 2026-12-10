module

public import Pigeonhole_Principle.MeasureConventions
public import Pigeonhole_Principle.OracleDefinablePrograms

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees.ADR

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness

universe u
variable {M : Type u} [ExpArith M]

/-- The string named by a pair of terminating presentation computations. -/
noncomputable def witnessString (w : M) : M := mUnpair1 (mUnpair2 w)

/-- A boundedly checkable witness that a presentation enumerates a string. -/
def OpenWitness (p q : M) (Z : Set M) (i d w : M) : Prop :=
  OracleProgram.Run Z p (OracleProgram.packInputs ![i, d, mUnpair1 w]) 1
    (mUnpair1 (mUnpair2 (mUnpair2 w))) ∧
  OracleProgram.Run Z q (OracleProgram.packInputs ![i, d, mUnpair1 w]) (witnessString w)
    (mUnpair2 (mUnpair2 (mUnpair2 w)))

noncomputable def openWitnessPredicate : UniformOraclePredicate.{u} 5 :=
  let input : UniformBoundedFunction.{u} 5 :=
    (UniformBoundedFunction.var 2).pair
      ((UniformBoundedFunction.var 3).pair (UniformBoundedFunction.var 4).unpairLeft)
  let rest : UniformBoundedFunction.{u} 5 := (UniformBoundedFunction.var 4).unpairRight
  (OracleProgram.runPredicate.comp
    ![.var 0, input, .const 1, rest.unpairRight.unpairLeft]).and
    (OracleProgram.runPredicate.comp
      ![.var 1, input, rest.unpairLeft, rest.unpairRight.unpairRight])

theorem eval_openWitnessPredicate (Z : Set M) (v : Fin 5 → M) :
    openWitnessPredicate.eval Z v ↔ OpenWitness (v 0) (v 1) Z (v 2) (v 3) (v 4) := by
  simp [openWitnessPredicate, OpenWitness, witnessString, OracleProgram.packInputs]

theorem openWitness_definable (h0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      OpenWitness (v 0) (v 1) Z (v 2) (v 3) (v 4)) :=
  (openWitnessPredicate.definable h0 Z).congr (eval_openWitnessPredicate Z)

/-- At length `L`, only enumeration witnesses below `L` are checked.  The
component shift leaves room for the strict approximation in ADR measure. -/
def ApproxTree (p q : M) (Z : Set M) (i d τ : M) : Prop :=
  Valid τ ∧ ∀ w < length τ,
    ¬ (OpenWitness p q Z (i + 1) d w ∧ Prefix (witnessString w) τ)

noncomputable def approxTreePredicate : UniformOraclePredicate.{u} 5 :=
  (UniformOraclePredicate.arithmetic (Uniform.valid (.var 4))).and
    (((openWitnessPredicate.comp
      ![.var 0, .var 1, (UniformBoundedFunction.var 2).add (.const 1), .var 3, .var 5]).and
        (.arithmetic (Uniform.prefixAt (UniformBoundedFunction.var 5).unpairRight.unpairLeft
          (.var 4)))).not.allBound (Uniform.length (.var 4)))

theorem eval_approxTreePredicate (Z : Set M) (v : Fin 5 → M) :
    approxTreePredicate.eval Z v ↔ ApproxTree (v 0) (v 1) Z (v 2) (v 3) (v 4) := by
  simp [approxTreePredicate, ApproxTree, eval_openWitnessPredicate, witnessString, Fin.snoc]
  intro _
  rfl

theorem approxTree_definable (h0 : ModelsISigma 0 M ∅) (p q : M) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 3 → M ↦ ApproxTree p q Z (v 0) (v 1) (v 2)) :=
  (((approxTreePredicate.definable h0 Z).congr (eval_approxTreePredicate Z)).comp
    ![fun _ : Fin 3 → M ↦ p, fun _ ↦ q, fun v ↦ v 0, fun v ↦ v 1, fun v ↦ v 2]
    (by intro j; fin_cases j
        · exact .const p
        · exact .const q
        · exact .var 0
        · exact .var 1
        · exact .var 2)).congr (fun _ ↦ Iff.rfl)

theorem approxTree_isTree (p q : M) (Z : Set M) (i d : M) :
    IsTree (ApproxTree p q Z i d) := by
  intro τ hτ
  refine ⟨hτ.1, fun σ hσ ↦ ⟨hσ.1, ?_⟩⟩
  rintro w hw ⟨run, pre⟩
  exact hτ.2 w (lt_of_lt_of_le hw hσ.2.2.1) ⟨run, pre.trans hσ⟩

theorem openWitness_sound {Z : Set M} (h0 : ModelsISigma 0 M ∅)
    (P : Presentation Z) {p q : M}
    (hp : ∀ i d j, OracleProgram.Computes Z p (OracleProgram.packInputs ![i,d,j])
      (OracleProgram.truthValue (P.enabled i d j)))
    (hq : ∀ i d j, OracleProgram.Computes Z q (OracleProgram.packInputs ![i,d,j])
      (P.label i d j))
    {i d w : M} (hw : OpenWitness p q Z i d w) :
    P.enabled i d (mUnpair1 w) ∧ P.label i d (mUnpair1 w) = witnessString w := by
  have flag : OracleProgram.Computes Z p (OracleProgram.packInputs ![i,d,mUnpair1 w]) 1 :=
    (OracleProgram.computes_iff_exists_run h0 Z _ _ _).mpr ⟨_,hw.1⟩
  have label : OracleProgram.Computes Z q (OracleProgram.packInputs ![i,d,mUnpair1 w])
      (witnessString w) :=
    (OracleProgram.computes_iff_exists_run h0 Z _ _ _).mpr ⟨_,hw.2⟩
  exact ⟨(OracleProgram.truthValue_eq_one _).mp ((hp ..).deterministic h0 flag),
    (hq ..).deterministic h0 label⟩

theorem openWitness_complete {Z : Set M} (h0 : ModelsISigma 0 M ∅)
    (P : Presentation Z) {p q : M}
    (hp : ∀ i d j, OracleProgram.Computes Z p (OracleProgram.packInputs ![i,d,j])
      (OracleProgram.truthValue (P.enabled i d j)))
    (hq : ∀ i d j, OracleProgram.Computes Z q (OracleProgram.packInputs ![i,d,j])
      (P.label i d j))
    {i d j : M} (hj : P.enabled i d j) :
    ∃ w, OpenWitness p q Z i d w ∧ witnessString w = P.label i d j := by
  have flag : OracleProgram.Computes Z p (OracleProgram.packInputs ![i,d,j]) 1 := by
    simpa only [(OracleProgram.truthValue_eq_one (M := M) _).mpr hj] using hp i d j
  obtain ⟨tf, hf⟩ := (OracleProgram.computes_iff_exists_run h0 Z _ _ _).mp flag
  obtain ⟨tl, hl⟩ := (OracleProgram.computes_iff_exists_run h0 Z _ _ _).mp (hq i d j)
  refine ⟨mPair j (mPair (P.label i d j) (mPair tf tl)), ?_, ?_⟩
  · simpa only [OpenWitness, witnessString, mUnpair1_mPair h0, mUnpair2_mPair h0]
      using And.intro hf hl
  · simp only [witnessString, mUnpair1_mPair h0, mUnpair2_mPair h0]

theorem approxTree_components {Z Y : Set M} (h0 : ModelsISigma 0 M ∅)
    (P : Presentation Z) {p q : M}
    (hp : ∀ i d j, OracleProgram.Computes Z p (OracleProgram.packInputs ![i,d,j])
      (OracleProgram.truthValue (P.enabled i d j)))
    (hq : ∀ i d j, OracleProgram.Computes Z q (OracleProgram.packInputs ![i,d,j])
      (P.label i d j))
    (hY : Amenable Y) (i : M) :
    (∃ d, IsPath (ApproxTree p q Z i d) Y) ↔ P.Component (i + 1) Y := by
  classical
  constructor
  · rintro ⟨d, path⟩ allRows
    obtain ⟨j, hj, pre⟩ := allRows d
    obtain ⟨w, run, eqs⟩ := openWitness_complete h0 P hp hq hj
    obtain ⟨τ, hlen, hτ⟩ := hY (w + length (P.label (i+1) d j) + 1)
    have longer : length (P.label (i+1) d j) < length τ := by
      rw [hlen]
      exact lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
    have extend : Prefix (P.label (i+1) d j) τ :=
      (pre.comparable h0 hτ).resolve_right (fun back ↦ longer.not_ge back.2.2.1)
    apply (path.2 τ hτ).2 w
    · rw [hlen]
      exact lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)
    · exact ⟨run, eqs.symm ▸ extend⟩
  · intro captured
    obtain ⟨d, hd⟩ := not_forall.mp captured
    refine ⟨d, hY, fun τ hτ ↦ ⟨hτ.1, ?_⟩⟩
    rintro w _hw ⟨run, pre⟩
    obtain ⟨enabled, eqs⟩ := openWitness_sound h0 P hp hq run
    exact hd ⟨mUnpair1 w, enabled, eqs.symm ▸ hτ.of_prefix pre⟩

/-- Collection is used only for the bounded family of rows and cover strings. -/
theorem finite_refutation_bound {Z : Set M} (hi : ModelsOracleISigma 1 M Z)
    (P : Presentation Z) {p q : M}
    (hp : ∀ i d j, OracleProgram.Computes Z p (OracleProgram.packInputs ![i,d,j])
      (OracleProgram.truthValue (P.enabled i d j)))
    (hq : ∀ i d j, OracleProgram.Computes Z q (OracleProgram.packInputs ![i,d,j])
      (P.label i d j))
    (strict : P.Strict) (i d l D : M)
    (cover : ∀ x < exp2 l, bitM D x = 1 →
      ∃ j, P.enabled (i+1) d j ∧ Prefix (P.label (i+1) d j) (mk l x)) :
    ∃ Q, ∀ h < d+1, ∀ x < exp2 l, bitM D x = 1 →
      ∃ w < Q, OpenWitness p q Z (i+1) h w ∧ Prefix (witnessString w) (mk l x) := by
  classical
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  have guard : OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      mUnpair1 (v 0) < d+1 ∧ mUnpair2 (v 0) < exp2 l ∧ bitM D (mUnpair2 (v 0)) = 1) :=
    .of_delta0 (((Delta0Function.unpairLeft h0 (.var 0)).lt (.const (d+1))).and
      (((Delta0Function.unpairRight h0 (.var 0)).lt (.const (exp2 l))).and
        ((Delta0Function.bit h0 (.const D) (.unpairRight h0 (.var 0))).eq (.const 1))))
  have witness : OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      OpenWitness p q Z (i+1) (mUnpair1 (v 0)) (v 1)) :=
    ((openWitness_definable h0 Z).comp
      ![fun _ : Fin 2 → M ↦ p, fun _ ↦ q, fun _ ↦ i+1,
        fun v ↦ mUnpair1 (v 0), fun v ↦ v 1]
      (by intro j; fin_cases j
          · exact .const p
          · exact .const q
          · exact .const (i+1)
          · exact .unpairLeft h0 (.var 0)
          · exact .var 1)).congr (fun _ ↦ Iff.rfl)
  have predef : OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      Prefix (witnessString (v 1)) (mk l (mUnpair2 (v 0)))) :=
    .of_delta0 (((prefix_definable h0).comp
      ![fun v : Fin 2 → M ↦ witnessString (v 1), fun v ↦ mk l (mUnpair2 (v 0))]
      (by intro j; fin_cases j
          · exact .unpairLeft h0 (.unpairRight h0 (.var 1))
          · exact .pair h0 (.const l) (.unpairRight h0 (.var 0)))).congr (fun _ ↦ Iff.rfl))
  have relation := guard.imp (witness.and predef)
  let B := d+1+exp2 l
  obtain ⟨Q, bound⟩ := OracleSigmaDefinable.uniformBound (OracleArithDefinable.of_delta0 relation) hi
    (pairIndexBound B) (by
      intro z _hz
      by_cases hg : mUnpair1 z < d+1 ∧ mUnpair2 z < exp2 l ∧ bitM D (mUnpair2 z) = 1
      · obtain ⟨j, hj, pre⟩ := cover _ hg.2.1 hg.2.2
        obtain ⟨k, hk, sub⟩ := strict (i+1) (mUnpair1 z) d j
          ((lt_add_one_iff).mp hg.1) hj
        obtain ⟨w, run, eqs⟩ := openWitness_complete h0 P hp hq hk
        exact ⟨w, fun _ ↦ ⟨run, eqs.symm ▸ sub.trans pre⟩⟩
      · exact ⟨0, fun yes ↦ (hg yes).elim⟩)
  refine ⟨Q, fun h hh x hx win ↦ ?_⟩
  have hb : h < B := lt_of_lt_of_le hh le_self_add
  have xb : x < B := lt_of_lt_of_le hx le_add_self
  obtain ⟨w, hw, result⟩ := bound (mPair h x) (mPair_lt_pairIndexBound h0 hb.le xb.le)
  have result' : (h < d+1 ∧ x < exp2 l ∧ bitM D x = 1) →
      OpenWitness p q Z (i+1) h w ∧ Prefix (witnessString w) (mk l x) := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, mUnpair1_mPair h0, mUnpair2_mPair h0] using result
  exact ⟨w, hw, result' ⟨hh,hx,win⟩⟩

end Pigeonhole_Principle.HalfMeasureTrees.ADR
