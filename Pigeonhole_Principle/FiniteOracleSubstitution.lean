module

public import Pigeonhole_Principle.BoundedFormulaOracleUse
public import Pigeonhole_Principle.BoundedOracleFamilies
public import Pigeonhole_Principle.OracleIdealModels
public import Pigeonhole_Principle.BinaryStringDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

namespace BinaryString

noncomputable def setOfString (σ : M) : Set M :=
  {x | x < length σ ∧ bit σ x = 1}

theorem setOfString_definable (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 2 → M ↦ v 1 ∈ setOfString (v 0)) :=
  ((Delta0Function.var 1).lt (.unpairLeft hI0 (.var 0))).and
    ((bit_definable hI0).eq (.const 1))

theorem setOfString_deltaOne (hI0 : ModelsISigma 0 M ∅) (Z : Set M) (σ : M) :
    OracleDeltaOneSet Z (setOfString σ) :=
  OracleDeltaOneDefinable.of_delta0 (.of_delta0
    ((setOfString_definable hI0).comp ![fun _ : Fin 1 → M ↦ σ, fun v ↦ v 0]
      (by intro j; fin_cases j
          · exact .const σ
          · exact .var 0)))

theorem PrefixSet.setOfString_agrees {σ : M} {Y : Set M}
    (hσ : PrefixSet σ Y) {x : M} (hx : x < length σ) :
    x ∈ setOfString σ ↔ x ∈ Y := by
  exact ⟨fun h ↦ (hσ.2 x hx).mp h.2, fun h ↦ ⟨hx, (hσ.2 x hx).mpr h⟩⟩

theorem Prefix.setOfString_agrees {σ τ : M} (h : Prefix σ τ)
    {x : M} (hx : x < length σ) :
    x ∈ setOfString σ ↔ x ∈ setOfString τ := by
  have hx' := hx.trans_le h.2.2.1
  change (x < length σ ∧ bit σ x = 1) ↔ (x < length τ ∧ bit τ x = 1)
  rw [h.2.2.2 x hx]
  exact and_congr (iff_of_true hx hx') Iff.rfl

end BinaryString

open BinaryString

theorem finiteOracle_membership_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      v 1 ∈ OracleSetJoin Z (setOfString (v 0))) := by
  have he : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ v 1 = 2 * v 2) :=
    .of_delta0 ((Delta0Function.var 1).eq ((Delta0Function.const 2).mul (.var 2)))
  have ho : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ v 1 = 2 * v 2 + 1) :=
    .of_delta0 ((Delta0Function.var 1).eq
      (((Delta0Function.const 2).mul (.var 2)).add (.const 1)))
  have hZ : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ v 2 ∈ Z) :=
    (OracleDelta0Definable.of_formula (.mem 0 (.var 2)) (.mem _ _)).congr (fun _ ↦ Iff.rfl)
  have hs : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ v 2 ∈ setOfString (v 0)) :=
    .of_delta0 ((setOfString_definable hI0).reindex ![0, 2])
  have h := ((he.and hZ).or (ho.and hs)).bounded_ex ((TermDefinable.var 1).add (.const 1))
  refine h.congr fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [hv]
  simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using
    (oracleSetJoin_mem_iff hI0 Z (setOfString (v 0)) (v 1)).symm

theorem finiteOracle_formula_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    {m k q : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0)
    (V : Fin m → (Fin q → M) → M) (hV : ∀ j, TermDefinable (V j))
    (σ : (Fin q → M) → M) (hσ : Delta0Function σ) :
    OracleDelta0Definable Z (fun v : Fin q → M ↦
      φ.Holds (fun j ↦ V j v) (fun _ ↦ OracleSetJoin Z (setOfString (σ v)))) := by
  apply oracleDelta0_bounded_family hφ V hV
    (fun v _ ↦ OracleSetJoin Z (setOfString (σ v)))
  intro _j
  have hσ' : Delta0Function (fun v : Fin (q + 1) → M ↦ σ (Fin.init v)) :=
    hσ.reindex Fin.castSucc
  exact ((finiteOracle_membership_definable hI0 Z).comp
    ![fun v : Fin (q + 1) → M ↦ σ (Fin.init v), fun v ↦ v (Fin.last q)]
    (by intro j; fin_cases j
        · exact hσ'
        · exact .var (Fin.last q))).congr (fun _ ↦ Iff.rfl)

theorem finiteOracle_oracleFormula_definable (hI0 : ModelsISigma 0 M ∅) (Z : Set M)
    {m q : ℕ} {φ : OracleFormula m} (hφ : φ.IsSigma0)
    (V : Fin m → (Fin q → M) → M) (hV : ∀ j, TermDefinable (V j))
    (σ : (Fin q → M) → M) (hσ : Delta0Function σ) :
    OracleDelta0Definable Z (fun v : Fin q → M ↦
      OracleHolds φ (fun j ↦ V j v) (OracleSetJoin Z (setOfString (σ v)))) := by
  apply (finiteOracle_formula_definable hI0 Z hφ V hV σ hσ).congr
  intro v
  exact φ.holds_congr (fun _ ↦ rfl) (fun j ↦ by fin_cases j; rfl)

theorem oracleSetJoin_agrees_below (hI0 : ModelsISigma 0 M ∅)
    (Z A B : Set M) (b : M) (hAB : ∀ x < b, x ∈ A ↔ x ∈ B) :
    ∀ x < b, x ∈ OracleSetJoin Z A ↔ x ∈ OracleSetJoin Z B := by
  intro x hx
  have hq : divM x 2 < b := (divM_le hI0 ExpArith.two_pos).trans_lt hx
  exact or_congr Iff.rfl (and_congr Iff.rfl (hAB _ hq))

theorem boundedFormula_finiteOracle_agreement {m : ℕ} {φ : OracleFormula m}
    (hφ : φ.IsSigma0) :
    ∃ B : L2Term m,
      ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
        (Z Y : Set M) (v : Fin m → M) (σ : M),
        PrefixSet σ Y → B.eval v ≤ length σ →
        (OracleHolds φ v (OracleSetJoin Z (setOfString σ)) ↔
          OracleHolds φ v (OracleSetJoin Z Y)) := by
  obtain ⟨B, hB⟩ := boundedFormula_exists_oracleUse.{u} hφ
  refine ⟨B, fun {M} _ hI0 Z Y v σ hσ hlen ↦ ?_⟩
  apply hB v ![OracleSetJoin Z (setOfString σ)] ![OracleSetJoin Z Y]
  intro j x hx
  fin_cases j
  apply oracleSetJoin_agrees_below hI0 Z (setOfString σ) Y (B.eval v)
    (fun y hy ↦ hσ.setOfString_agrees (hy.trans_le hlen)) x hx

end Pigeonhole_Principle
