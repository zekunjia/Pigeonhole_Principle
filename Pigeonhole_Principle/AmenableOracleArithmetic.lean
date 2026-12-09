module

public import Pigeonhole_Principle.FiniteOracleSubstitution
public import Pigeonhole_Principle.BoundedTruthInduction

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem amenable_bounded_truth_masks {Z Y : Set M}
    (hI : ModelsOracleISigma 0 M Z) (hY : Amenable Y)
    {p k : ℕ} {φ : L2Formula (p + 1) k} (hφ : φ.IsSigma0)
    (params : Fin p → M) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔
      φ.Holds (Fin.snoc params x) (fun _ ↦ OracleSetJoin Z Y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI)
  obtain ⟨B, hB⟩ := boundedFormula_exists_oracleUse.{u} hφ
  obtain ⟨σ, hlen, hσ⟩ := hY (B.eval (Fin.snoc params a))
  let V : Fin (p + 1) → (Fin 1 → M) → M :=
    Fin.snoc (fun j _ ↦ params j) (fun v ↦ v 0)
  have hV : ∀ j, TermDefinable (V j) := by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [V, Fin.snoc_last] using (TermDefinable.var (M := M) (0 : Fin 1))
    | cast j => simpa only [V, Fin.snoc_castSucc] using (TermDefinable.const (n := 1) (params j))
  have he (v : Fin 1 → M) : (fun j ↦ V j v) = Fin.snoc params (v 0) := by
    ext j
    cases j using Fin.lastCases <;> simp [V]
  have hp : OracleDelta0Definable Z (fun v : Fin 1 → M ↦
      φ.Holds (Fin.snoc params (v 0)) (fun _ ↦ OracleSetJoin Z (setOfString σ))) :=
    (finiteOracle_formula_definable hI0 Z hφ V hV (fun _ ↦ σ) (.const σ)).congr
      (fun v ↦ by rw [he v])
  obtain ⟨A, hA, hbits⟩ := hp.exists_bitmask hI a
  refine ⟨A, hA, fun x hx ↦ (hbits x hx).trans ?_⟩
  have huse : B.eval (Fin.snoc params x) ≤ length σ := by
    rw [hlen]
    apply term_eval_mono B
    intro j
    cases j using Fin.lastCases with
    | last => simpa using hx.le
    | cast j => simp
  apply hB (Fin.snoc params x)
    (fun _ ↦ OracleSetJoin Z (setOfString σ)) (fun _ ↦ OracleSetJoin Z Y)
  intro _j y hy
  exact oracleSetJoin_agrees_below hI0 Z (setOfString σ) Y
    (B.eval (Fin.snoc params x))
    (fun t ht ↦ hσ.setOfString_agrees (ht.trans_le huse)) y hy

theorem amenable_oracleInduction_zero {Z Y : Set M}
    (hI : ModelsOracleISigma 0 M Z) (hY : Amenable Y) :
    ModelsOracleISigma 0 M (OracleSetJoin Z Y) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI)
  intro p k φ hφ params S hS hzero hstep
  have hsets (j : Fin k) : S j = OracleSetJoin Z Y := (Set.mem_singleton_iff.mp (hS j))
  apply induction_of_bounded_truth_masks hI0
    (P := fun x ↦ φ.Holds (Fin.snoc params x) S) ?_ hzero hstep
  intro a
  obtain ⟨A, hA, hbits⟩ := amenable_bounded_truth_masks hI hY hφ params a
  refine ⟨A, hA, fun x hx ↦ (hbits x hx).trans ?_⟩
  exact φ.holds_congr (fun _ ↦ rfl) (fun j ↦ (hsets j).symm)

end Pigeonhole_Principle
