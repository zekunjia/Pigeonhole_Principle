module

public import Pigeonhole_Principle.OracleFiniteRuns
public import Pigeonhole_Principle.SourceTreeTests
public import Pigeonhole_Principle.OracleHigherClosure
public import Pigeonhole_Principle.UniformBinaryStrings

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

namespace Randomness

def TreeUnion (p : M) (Z : Set M) (i d σ : M) : Prop :=
  ∃ j < d + 1, ProgramTree p Z i j σ

theorem treeUnion_sigma1 (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleSigmaDefinable 1 Z (fun v : Fin 4 → M ↦ TreeUnion (v 0) Z (v 1) (v 2) (v 3)) := by
  have hc : OracleSigmaDefinable 1 Z (fun v : Fin 5 → M ↦
      ProgramTree (v 0) Z (v 1) (v 4) (v 3)) :=
    (OracleSigmaDefinable.comp (OracleProgram.computes_sigma1 hI0 Z)
      ![fun v : Fin 5 → M ↦ v 0, fun v ↦ mPair (v 1) (mPair (v 4) (v 3)), fun _ ↦ 1]
      (by intro j; fin_cases j
          · exact .var 0
          · exact .pair hI0 (.var 1) (.pair hI0 (.var 4) (.var 3))
          · exact .const 1)).congr (fun _ ↦ Iff.rfl)
  exact (OracleSigmaDefinable.bounded_ex hc ((TermDefinable.var 2).add (.const 1))).congr
    (fun _ ↦ Iff.rfl)

theorem TreeUnion.mono {Z : Set M} {p i d d' σ : M} (hdd' : d ≤ d') :
    TreeUnion p Z i d σ → TreeUnion p Z i d' σ := by
  rintro ⟨j, hj, hT⟩
  exact ⟨j, lt_of_lt_of_le hj (add_le_add_left hdd' 1), hT⟩

theorem TreeTest.union_isTree {Z : Set M} {p : M} (ht : TreeTest p Z) (i d : M) :
    BinaryTree.IsTree (TreeUnion p Z i d) := by
  rintro σ ⟨j, hj, hσ⟩
  have htree := ht.2.1 i j σ hσ
  exact ⟨htree.1, fun τ hτ ↦ ⟨j, hj, htree.2 τ hτ⟩⟩

end Randomness

namespace OracleProgram

def LevelRun (Z : Set M) (p i d L t A : M) : Prop :=
  IsTrace Z (mUnpair1 t) (mUnpair2 t) ∧
    (∀ x < exp2 L, ∀ j < d + 1, ∃ y < mUnpair1 t,
      Value (mUnpair1 t) (mUnpair2 t) p (packInputs ![i, j, mk L x]) y) ∧
    A < exp2 (exp2 L) ∧ ∀ x < exp2 L, bitM A x = 1 ↔
      ∃ j < d + 1, Value (mUnpair1 t) (mUnpair2 t) p (packInputs ![i, j, mk L x]) 1

noncomputable def levelInput {r : ℕ} (I J L X : UniformBoundedFunction.{u} r) :
    UniformBoundedFunction.{u} r := I.pair (J.pair (L.pair X))

@[simp] theorem eval_levelInput {r : ℕ} (I J L X : UniformBoundedFunction.{u} r)
    (v : Fin r → M) : (levelInput I J L X).eval v =
      packInputs ![I.eval v, J.eval v, mk (L.eval v) (X.eval v)] := rfl

noncomputable def levelValue {r : ℕ}
    (T P I J L X Y : UniformBoundedFunction.{u} r) : UniformOraclePredicate.{u} r :=
  valueAt T.unpairLeft T.unpairRight P (levelInput I J L X) Y

@[simp] theorem eval_levelValue {r : ℕ}
    (T P I J L X Y : UniformBoundedFunction.{u} r) (Z : Set M) (v : Fin r → M) :
    (levelValue T P I J L X Y).eval Z v ↔
      Value (mUnpair1 (T.eval v)) (mUnpair2 (T.eval v)) (P.eval v)
        (packInputs ![I.eval v, J.eval v, mk (L.eval v) (X.eval v)]) (Y.eval v) := by
  simp only [levelValue, eval_valueAt, UniformBoundedFunction.eval_unpairLeft,
    UniformBoundedFunction.eval_unpairRight, eval_levelInput]

noncomputable def levelMemberPredicate : UniformOraclePredicate.{u} 7 :=
  (levelValue (.var 4) (.var 0) (.var 1) (.var 7) (.var 3) (.var 6) (.const 1)).exBound
    ((UniformBoundedFunction.var 2).add (.const 1))

noncomputable def levelRunPredicate : UniformOraclePredicate.{u} 6 :=
  (tracePredicate.comp ![.unpairLeft (.var 4), .unpairRight (.var 4)]).and
    (((((levelValue (.var 4) (.var 0) (.var 1) (.var 7) (.var 3) (.var 6) (.var 8)).exBound
      (.unpairLeft (.var 4))).allBound ((UniformBoundedFunction.var 2).add (.const 1))).allBound
        (UniformBoundedFunction.var 3).exp2).and
    ((lt (.var 5) (UniformBoundedFunction.var 3).exp2.exp2).and
      ((((eq (.bit (.var 5) (.var 6)) (.const 1)).imp levelMemberPredicate).and
        (levelMemberPredicate.imp (eq (.bit (.var 5) (.var 6)) (.const 1)))).allBound
          (UniformBoundedFunction.var 3).exp2)))

theorem eval_levelRunPredicate (Z : Set M) (v : Fin 6 → M) :
    levelRunPredicate.eval Z v ↔ LevelRun Z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  simp only [levelRunPredicate, UniformOraclePredicate.eval_and,
    UniformOraclePredicate.eval_comp, eval_tracePredicate,
    UniformOraclePredicate.eval_allBound, UniformOraclePredicate.eval_exBound,
    eval_levelValue, UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_unpairLeft,
    UniformBoundedFunction.eval_exp2,
    UniformBoundedFunction.eval_add, UniformBoundedFunction.eval_const, Nat.cast_one,
    lt, eq, UniformOraclePredicate.eval_arithmetic, UniformBoundedPredicate.eval_lt,
    UniformOraclePredicate.eval_imp, UniformBoundedPredicate.eval_eq,
    UniformBoundedFunction.eval_bit, levelMemberPredicate]
  simp [Fin.snoc, LevelRun, iff_def]
  exact ⟨fun hT hc hA hb ↦ ⟨hT, hc, hA, hb⟩, fun hT hc hA hb ↦ ⟨hT, hc, hA, hb⟩⟩

theorem levelRun_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 6 → M ↦
      LevelRun Z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) :=
  (levelRunPredicate.definable hI0 Z).congr (eval_levelRunPredicate Z)

theorem LevelRun.correct {Z : Set M} (hI0 : ModelsISigma 0 M ∅)
    {p i d L t A : M} (h : LevelRun Z p i d L t A) :
    A < exp2 (exp2 L) ∧ ∀ x < exp2 L, bitM A x = 1 ↔ Randomness.TreeUnion p Z i d (mk L x) := by
  refine ⟨h.2.2.1, fun x hx ↦ (h.2.2.2 x hx).trans ?_⟩
  constructor
  · rintro ⟨j, hj, hv⟩
    exact ⟨j, hj, _, _, h.1, hv⟩
  · rintro ⟨j, hj, hc⟩
    obtain ⟨y, _hy, hv⟩ := h.2.1 x hx j hj
    have heq : y = 1 := Computes.deterministic hI0 ⟨_, _, h.1, hv⟩ hc
    exact ⟨j, hj, heq ▸ hv⟩

theorem exists_levelRun {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {p : M} (ht : Total p Z) (i d L : M) : ∃ t A : M, LevelRun Z p i d L t A := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  let f : (Fin 1 → M) → M := fun v ↦ packInputs ![i, mUnpair1 (v 0), mk L (mUnpair2 (v 0))]
  have hf : Delta0Function f := .pair hI0 (.const i)
    (.pair hI0 (.unpairLeft hI0 (.var 0)) (.pair hI0 (.const L) (.unpairRight hI0 (.var 0))))
  let b := d + 1 + exp2 L
  obtain ⟨B, T, hT, hvalues⟩ := exists_commonTrace_outputs hI hf (pairIndexBound b) p
    (fun j _ ↦ ht (f ![j]))
  have hcoverage (x : M) (hx : x < exp2 L) (j : M) (hj : j < d + 1) :
      ∃ y < B, Value B T p (packInputs ![i, j, mk L x]) y := by
    have hjb : j < b := lt_of_lt_of_le hj le_self_add
    have hxb : x < b := lt_of_lt_of_le hx le_add_self
    have hpair := mPair_lt_pairIndexBound hI0 hjb.le hxb.le
    simpa only [f, Matrix.cons_val_zero, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
      hvalues (mPair j x) hpair
  have hmem : Delta0Definable (fun v : Fin 2 → M ↦
      Value B T p (packInputs ![i, v 1, mk L (v 0)]) 1) :=
    ((value_definable hI0).comp
      ![fun _ : Fin 2 → M ↦ B, fun _ ↦ T, fun _ ↦ p,
        fun v ↦ mPair i (mPair (v 1) (mk L (v 0))), fun _ ↦ 1]
      (by intro j; fin_cases j
          · exact .const B
          · exact .const T
          · exact .const p
          · exact .pair hI0 (.const i) (.pair hI0 (.var 1) (.pair hI0 (.const L) (.var 0)))
          · exact .const 1)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨A, hA, hbits⟩ := (hmem.bounded_ex (.const (d + 1))).exists_bitmask hI0 (exp2 L)
  refine ⟨mPair B T, A, ?_⟩
  simp only [LevelRun, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  exact ⟨hT, hcoverage, hA, hbits⟩

def LevelCount (Z : Set M) (p i d L c : M) : Prop :=
  ∃ t A : M, LevelRun Z p i d L t A ∧ cardMask (exp2 L) A = c

theorem levelCount_sigma1 (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleSigmaDefinable 1 Z (fun v : Fin 5 → M ↦
      LevelCount Z (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hrun : OracleDelta0Definable Z (fun v : Fin 7 → M ↦
      LevelRun Z (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)) :=
    ((levelRun_definable hI0 Z).reindex ![0, 1, 2, 3, 5, 6]).congr (fun _ ↦ Iff.rfl)
  have hcard : OracleDelta0Definable Z (fun v : Fin 7 → M ↦ cardMask (exp2 (v 3)) (v 6) = v 4) :=
    .of_delta0 ((Delta0Function.card hI0 (Delta0Function.var 3).exp2 (.var 6)).eq (.var 4))
  exact (OracleSigmaDefinable.ex (OracleSigmaDefinable.ex
    (OracleArithDefinable.of_delta0 (hrun.and hcard)))).congr (fun _ ↦ Iff.rfl)

theorem levelCount_total {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {p : M} (ht : Total p Z) (i d L : M) : ∃ c : M, LevelCount Z p i d L c := by
  obtain ⟨t, A, hrun⟩ := exists_levelRun hI ht i d L
  exact ⟨_, t, A, hrun, rfl⟩

end OracleProgram

end Pigeonhole_Principle
