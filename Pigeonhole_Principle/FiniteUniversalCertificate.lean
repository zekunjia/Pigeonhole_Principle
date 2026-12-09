module

public import Pigeonhole_Principle.FiniteOracleSubstitution
public import Pigeonhole_Principle.UniversalCertificateVerification

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem finiteUniversalMatrix_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      UniversalMatrix (OracleSetJoin Z (setOfString (v 4))) (v 0) (v 1) (v 2) (v 3)) := by
  have h := finiteOracle_oracleFormula_definable hI0 Z universalMatrixPredicate.delta0
    (fun (j : Fin 4) (v : Fin 5 → M) ↦ v j.castSucc)
    (fun j ↦ TermDefinable.var j.castSucc) (fun v : Fin 5 → M ↦ v 4)
    (Delta0Function.var 4)
  refine h.congr fun v ↦ ?_
  exact (universalMatrixPredicate.holds_iff hI0 _ _).trans (eval_universalMatrixPredicate _ _)

noncomputable def universalUseTerm : L2Term 4 :=
  Classical.choose (boundedFormula_finiteOracle_agreement.{u} universalMatrixPredicate.{u}.delta0)

noncomputable def universalUse (i σ z v : M) : M := universalUseTerm.{u}.eval ![i, σ, z, v]

theorem universalUse_spec (hI0 : ModelsISigma 0 M ∅)
    (Z A : Set M) (i σ z v α : M) (hα : PrefixSet α A)
    (hlen : universalUse i σ z v ≤ length α) :
    UniversalMatrix (OracleSetJoin Z (setOfString α)) i σ z v ↔
      UniversalMatrix (OracleSetJoin Z A) i σ z v := by
  have h := Classical.choose_spec
    (boundedFormula_finiteOracle_agreement.{u} universalMatrixPredicate.{u}.delta0)
    hI0 Z A ![i, σ, z, v] α hα hlen
  have hfinite : OracleHolds universalMatrixPredicate.{u}.formula ![i, σ, z, v]
      (OracleSetJoin Z (setOfString α)) ↔
      UniversalMatrix (OracleSetJoin Z (setOfString α)) i σ z v :=
    (universalMatrixPredicate.holds_iff hI0 _ _).trans
      (eval_universalMatrixPredicate _ _)
  have hfull : OracleHolds universalMatrixPredicate.{u}.formula ![i, σ, z, v]
      (OracleSetJoin Z A) ↔ UniversalMatrix (OracleSetJoin Z A) i σ z v :=
    (universalMatrixPredicate.holds_iff hI0 _ _).trans
      (eval_universalMatrixPredicate _ _)
  exact hfinite.symm.trans (h.trans hfull)

theorem universalUse_prefix (hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) (i σ z v : M) {α β : M} (hαβ : Prefix α β)
    (hlen : universalUse i σ z v ≤ length α) :
    UniversalMatrix (OracleSetJoin Z (setOfString α)) i σ z v ↔
      UniversalMatrix (OracleSetJoin Z (setOfString β)) i σ z v := by
  have hβ : PrefixSet β (setOfString β) :=
    ⟨hαβ.2.1, fun x hx ↦ ⟨fun hb ↦ ⟨hx, hb⟩, fun hb ↦ hb.2⟩⟩
  exact universalUse_spec hI0 Z (setOfString β) i σ z v α (hβ.of_prefix hαβ) hlen

end Pigeonhole_Principle.Certificate
