module

public import Pigeonhole_Principle.CertificateTrees

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

theorem tree_definable (hI0 : ModelsISigma 0 M ∅) (R : OracleFormula 3)
    (hR : R.IsSigma0) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      Tree R Z (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hsmall : OracleDelta0Definable Z (fun v : Fin 6 → M ↦ v 5 < length (v 4)) :=
    .of_delta0 ((Delta0Function.var 5).lt (.unpairLeft hI0 (.var 4)))
  have hcheck : OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      ∀ x < length (v 4), ¬ Refuted R Z (v 0) (v 1) (v 2) (v 3) x) := by
    have h := (hsmall.imp ((refuted_definable hI0 R hR Z).reindex ![0, 1, 2, 3, 5]).not).bounded_all
      ((TermDefinable.var 4).add (.const 1))
    refine h.congr fun v ↦ ?_
    change (∀ x < v 4 + 1, x < length (v 4) →
      ¬ Refuted R Z (v 0) (v 1) (v 2) (v 3) x) ↔ _
    constructor
    · intro h x hx
      exact h x (lt_of_le_of_lt (le_trans hx.le (mUnpair1_le hI0 _))
        (ExpArith.lt_add_one _)) hx
    · exact fun h x _ hx ↦ h x hx
  have hσ : OracleDelta0Definable Z (fun v : Fin 5 → M ↦ Valid (v 2)) :=
    .of_delta0 ((valid_definable hI0).reindex ![2])
  have hτ : OracleDelta0Definable Z (fun v : Fin 5 → M ↦ Valid (v 4)) :=
    .of_delta0 ((valid_definable hI0).reindex ![4])
  have hp : OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      Prefix (v 4) (v 2) ∨ Prefix (v 2) (v 4)) :=
    (OracleDelta0Definable.of_delta0 ((prefix_definable hI0).reindex ![4, 2])).or
      (.of_delta0 ((prefix_definable hI0).reindex ![2, 4]))
  have he : OracleDelta0Definable Z (fun v : Fin 5 → M ↦ v 4 = empty) :=
    .of_delta0 ((Delta0Function.var 4).eq (.const empty))
  exact ((hσ.and (hτ.and (hp.and hcheck))).or (hσ.not.and he)).congr (fun _ ↦ Iff.rfl)

theorem treeArray_definable (hI0 : ModelsISigma 0 M ∅) (R : OracleFormula 3)
    (hR : R.IsSigma0) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 4 → M ↦
      TreeArray R Z (v 0) (v 1) (v 2) (v 3)) := by
  exact ((tree_definable hI0 R hR Z).comp
    ![fun v : Fin 4 → M ↦ v 0, fun v ↦ v 1,
      fun v ↦ mUnpair1 (v 2), fun v ↦ mUnpair2 (v 2), fun v ↦ v 3]
    (by intro j; fin_cases j
        · exact .var 0
        · exact .var 1
        · exact .unpairLeft hI0 (.var 2)
        · exact .unpairRight hI0 (.var 2)
        · exact .var 3)).congr (fun _ ↦ Iff.rfl)

end Pigeonhole_Principle.Certificate
