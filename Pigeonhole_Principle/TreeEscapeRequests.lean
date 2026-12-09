module

public import Pigeonhole_Principle.OracleCommonGoodLevels
public import Pigeonhole_Principle.OraclePiCertificateCompiler

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M] {Z : Set M}

namespace BinaryString

theorem restrict_delta0 (hI0 : ModelsISigma 0 M ∅)
    {r : ℕ} {f g : (Fin r → M) → M} (hf : Delta0Function f) (hg : Delta0Function g) :
    Delta0Function (fun v ↦ restrict (f v) (g v)) :=
  .pair hI0 hg (.quotient hI0 (.unpairRight hI0 hf) ((Delta0Function.unpairLeft hI0 hf).subM hg).exp2)

end BinaryString

namespace BinaryTree

theorem goodLevel_pi1 (hI0 : ModelsISigma 0 M ∅) {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1))) :
    OraclePiDefinable 1 Z (fun v : Fin 3 → M ↦ GoodLevel (T (v 0)) (v 1) (v 2)) := by
  have hA : OracleDelta0Definable Z (fun v : Fin 6 → M ↦ IsLevelMask (T (v 0)) (v 2) (v 3)) :=
    (levelMask_definable hI0 hT).reindex ![0, 2, 3]
  have hB : OracleDelta0Definable Z (fun v : Fin 6 → M ↦ IsLevelMask (T (v 0)) (v 4) (v 5)) :=
    (levelMask_definable hI0 hT).reindex ![0, 4, 5]
  have hle : OracleDelta0Definable Z (fun v : Fin 6 → M ↦ v 2 ≤ v 4) :=
    .of_delta0 ((Delta0Function.var 2).le (.var 4))
  have hcA : Delta0Function (fun v : Fin 6 → M ↦ cardMask (exp2 (v 2)) (v 3)) :=
    .card hI0 (Delta0Function.var 2).exp2 (.var 3)
  have hcB : Delta0Function (fun v : Fin 6 → M ↦ cardMask (exp2 (v 4)) (v 5)) :=
    .card hI0 (Delta0Function.var 4).exp2 (.var 5)
  have hi : OracleDelta0Definable Z (fun v : Fin 6 → M ↦
      exp2 (v 1) * cardMask (exp2 (v 2)) (v 3) * exp2 (v 4) ≤
        exp2 (v 1) * cardMask (exp2 (v 4)) (v 5) * exp2 (v 2) + exp2 (v 2) * exp2 (v 4)) :=
    .of_delta0 ((((Delta0Function.var 1).exp2.mul hcA).mul (Delta0Function.var 4).exp2).le
      ((((Delta0Function.var 1).exp2.mul hcB).mul (Delta0Function.var 2).exp2).add
        ((Delta0Function.var 2).exp2.mul (Delta0Function.var 4).exp2)))
  have hm : OraclePiDefinable 1 Z (fun v : Fin 6 → M ↦
      IsLevelMask (T (v 0)) (v 2) (v 3) → v 2 ≤ v 4 →
        IsLevelMask (T (v 0)) (v 4) (v 5) →
          exp2 (v 1) * cardMask (exp2 (v 2)) (v 3) * exp2 (v 4) ≤
            exp2 (v 1) * cardMask (exp2 (v 4)) (v 5) * exp2 (v 2) + exp2 (v 2) * exp2 (v 4)) :=
    .of_delta0 (hA.imp (hle.imp (hB.imp hi)))
  refine (OraclePiDefinable.all (OraclePiDefinable.all (OraclePiDefinable.all hm))).congr
    fun v ↦ ?_
  change (∀ A L B : M, IsLevelMask (T (v 0)) (v 2) A → v 2 ≤ L →
    IsLevelMask (T (v 0)) L B → _) ↔ GoodLevel (T (v 0)) (v 1) (v 2)
  exact ⟨fun h A hA L hL B hB ↦ h A L B hA hL hB,
    fun h A L B hA hL hB ↦ h A hA L hL B hB⟩

def TreeEscapeRequest (T : M → M → Prop) (i σ w : M) : Prop :=
  (Valid σ ∧ mUnpair2 w ≤ length σ ∧
    T (mUnpair1 w) (restrict σ (mUnpair2 w)) ∧ ¬ T (mUnpair1 w) σ) ∧
      GoodLevel (T (mUnpair1 w)) (i + mUnpair1 w + 2) (mUnpair2 w)

theorem treeEscapeRequest_pi1 (hI0 : ModelsISigma 0 M ∅)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1))) :
    OraclePiDefinable 1 Z (fun v : Fin 3 → M ↦ TreeEscapeRequest T (v 0) (v 1) (v 2)) := by
  have hv : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ Valid (v 1)) :=
    .of_delta0 ((valid_definable hI0).reindex ![1])
  have hl : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ mUnpair2 (v 2) ≤ length (v 1)) :=
    .of_delta0 ((Delta0Function.unpairRight hI0 (.var 2)).le (.unpairLeft hI0 (.var 1)))
  have hp : OracleDelta0Definable Z (fun v : Fin 3 → M ↦
      T (mUnpair1 (v 2)) (restrict (v 1) (mUnpair2 (v 2)))) :=
    hT.comp ![fun v : Fin 3 → M ↦ mUnpair1 (v 2),
      fun v ↦ restrict (v 1) (mUnpair2 (v 2))]
      (by intro j; fin_cases j
          · exact .unpairLeft hI0 (.var 2)
          · exact restrict_delta0 hI0 (.var 1) (.unpairRight hI0 (.var 2)))
  have hn : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ ¬ T (mUnpair1 (v 2)) (v 1)) :=
    (hT.comp ![fun v : Fin 3 → M ↦ mUnpair1 (v 2), fun v ↦ v 1]
      (by intro j; fin_cases j
          · exact .unpairLeft hI0 (.var 2)
          · exact .var 1)).not
  have hg : OraclePiDefinable 1 Z (fun v : Fin 3 → M ↦
      GoodLevel (T (mUnpair1 (v 2))) (v 0 + mUnpair1 (v 2) + 2) (mUnpair2 (v 2))) :=
    (goodLevel_pi1 hI0 hT).comp
      ![fun v : Fin 3 → M ↦ mUnpair1 (v 2),
        fun v ↦ v 0 + mUnpair1 (v 2) + 2, fun v ↦ mUnpair2 (v 2)]
      (by intro j; fin_cases j
          · exact .unpairLeft hI0 (.var 2)
          · exact ((Delta0Function.var 0).add (.unpairLeft hI0 (.var 2))).add (.const 2)
          · exact .unpairRight hI0 (.var 2))
  exact (hg.and_delta0 (hv.and (hl.and (hp.and hn)))).congr (fun _ ↦ and_comm)

theorem exists_treeEscapeProgram (hI : ModelsOracleISigma 1 M Z)
    {T : M → M → Prop}
    (hT : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ T (v 0) (v 1))) :
    ∃ e : M, ∀ i σ w : M, Randomness.Cert e Z i σ w ↔ TreeEscapeRequest T i σ w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  exact (treeEscapeRequest_pi1 hI0 hT).exists_certificateProgram hI

end BinaryTree

end Pigeonhole_Principle
