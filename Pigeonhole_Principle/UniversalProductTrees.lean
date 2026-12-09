module

public import Pigeonhole_Principle.BinaryHalfLength
public import Pigeonhole_Principle.FiniteUniversalCertificate
public import Pigeonhole_Principle.OracleFunctionBounds
public import Pigeonhole_Principle.OracleDefinablePrograms

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

def ProductTree (Z : Set M) (i σ z η : M) : Prop :=
  Valid η ∧ ((Valid σ ∧
    (∀ x < halfLength η, x < length σ → bit η (2 * x + 1) = bit σ x) ∧
    (∀ v < halfLength η, universalUse i σ z v ≤ halfLength η →
      UniversalMatrix (OracleSetJoin Z (setOfString (column 0 η (halfLength η)))) i σ z v)) ∨
    (¬ Valid σ ∧ length η = 0))

def ProductTreeArray (Z : Set M) (i j η : M) : Prop :=
  ProductTree Z i (mUnpair1 j) (mUnpair2 j) η

theorem productTree_isTree (hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) (i σ z : M) : BinaryTree.IsTree (ProductTree Z i σ z) := by
  intro η hη
  refine ⟨hη.1, fun τ hτη ↦ ⟨hτη.1, ?_⟩⟩
  rcases hη.2 with ⟨hσ, hcompat, hchecks⟩ | ⟨hσ, hzero⟩
  · refine Or.inl ⟨hσ, ?_, ?_⟩
    · intro x hx hxl
      have heq := hτη.2.2.2 (2 * x + 1) (odd_position_lt_length hI0 hx)
      exact heq.trans (hcompat x (hx.trans_le (halfLength_mono hI0 hτη)) hxl)
    · intro v hv hu
      have hcol := column_halfLength_prefix hI0 (b := 0) (Or.inl rfl) hτη
      apply (universalUse_prefix hI0 Z i σ z v hcol ?_).mpr
        (hchecks v (hv.trans_le (halfLength_mono hI0 hτη))
          (hu.trans (halfLength_mono hI0 hτη)))
      simpa only [length_column hI0] using hu
  · refine Or.inr ⟨hσ, le_antisymm ?_ zero_le⟩
    simpa only [hzero] using hτη.2.2.1

theorem productTree_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 4 → M ↦
      ProductTree Z (v 0) (v 1) (v 2) (v 3)) := by
  have hr : Delta0Function (fun v : Fin 4 → M ↦ halfLength (v 3)) :=
    (halfLength_definable hI0).reindex ![3]
  have hr' : Delta0Function (fun v : Fin 5 → M ↦ halfLength (v 3)) :=
    (halfLength_definable hI0).reindex ![3]
  have hcol : Delta0Function (fun v : Fin 5 → M ↦ column 0 (v 3) (halfLength (v 3))) :=
    ((column_definable hI0 0).binary_comp hr' (.var 3)).congr (fun _ ↦ rfl)
  have hsmall : OracleDelta0Definable Z (fun v : Fin 5 → M ↦ v 4 < length (v 1)) :=
    .of_delta0 ((Delta0Function.var 4).lt (.unpairLeft hI0 (.var 1)))
  have hbits : OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      bit (v 3) (2 * v 4 + 1) = bit (v 1) (v 4)) :=
    .of_delta0 (((bit_definable hI0).binary_comp (.var 3)
      (((Delta0Function.const 2).mul (.var 4)).add (.const 1))).eq
        ((bit_definable hI0).binary_comp (.var 1) (.var 4)))
  have hcompat := (hsmall.imp hbits).bounded_all_function hr
  have hu : Delta0Function (fun v : Fin 5 → M ↦ universalUse (v 0) (v 1) (v 2) (v 4)) :=
    ((TermDefinable.of_term universalUseTerm.{u}).delta0Function.comp
      ![fun v : Fin 5 → M ↦ v 0, fun v ↦ v 1, fun v ↦ v 2, fun v ↦ v 4]
      (by intro j; fin_cases j
          · exact .var 0
          · exact .var 1
          · exact .var 2
          · exact .var 4)).congr (fun v ↦ by
            apply congrArg universalUseTerm.eval
            ext j
            fin_cases j <;> rfl)
  have hguard : OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      universalUse (v 0) (v 1) (v 2) (v 4) ≤ halfLength (v 3)) :=
    .of_delta0 (hu.le hr')
  have hmatrix : OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      UniversalMatrix (OracleSetJoin Z (setOfString (column 0 (v 3) (halfLength (v 3)))))
        (v 0) (v 1) (v 2) (v 4)) :=
    ((finiteUniversalMatrix_definable hI0 Z).comp
      ![fun v : Fin 5 → M ↦ v 0, fun v ↦ v 1, fun v ↦ v 2, fun v ↦ v 4,
        fun v ↦ column 0 (v 3) (halfLength (v 3))]
      (by intro j; fin_cases j
          · exact .var 0
          · exact .var 1
          · exact .var 2
          · exact .var 4
          · exact hcol)).congr (fun _ ↦ Iff.rfl)
  have hchecks := (hguard.imp hmatrix).bounded_all_function hr
  have hη : OracleDelta0Definable Z (fun v : Fin 4 → M ↦ Valid (v 3)) :=
    .of_delta0 ((valid_definable hI0).reindex ![3])
  have hσ : OracleDelta0Definable Z (fun v : Fin 4 → M ↦ Valid (v 1)) :=
    .of_delta0 ((valid_definable hI0).reindex ![1])
  have he : OracleDelta0Definable Z (fun v : Fin 4 → M ↦ length (v 3) = 0) :=
    .of_delta0 ((Delta0Function.unpairLeft hI0 (.var 3)).eq (.const 0))
  refine (hη.and ((hσ.and (hcompat.and hchecks)).or (hσ.not.and he))).congr fun v ↦ ?_
  have hv : v = ![v 0, v 1, v 2, v 3] := by ext j; fin_cases j <;> rfl
  rw [hv]
  simp only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, ProductTree]

theorem productTreeArray_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 3 → M ↦ ProductTreeArray Z (v 0) (v 1) (v 2)) :=
  ((productTree_definable hI0 Z).comp
    ![fun v : Fin 3 → M ↦ v 0, fun v ↦ mUnpair1 (v 1),
      fun v ↦ mUnpair2 (v 1), fun v ↦ v 2]
    (by intro j; fin_cases j
        · exact .var 0
        · exact .unpairLeft hI0 (.var 1)
        · exact .unpairRight hI0 (.var 1)
        · exact .var 2)).congr (fun _ ↦ Iff.rfl)

end Pigeonhole_Principle.Certificate
