module

public import Pigeonhole_Principle.BoundedFormulaComputability
public import Pigeonhole_Principle.UniformWitnessMatrix
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Pigeonhole_Principle

theorem exists_sigmaOne_code (φ : FOFormula 1) (hφ : φ.IsSigma 1) :
    ∃ c : Nat.Partrec.Code, ∀ x : ℕ,
      0 ∈ c.eval x ↔ FOHolds φ ![x] := by
  classical
  obtain ⟨θ, hθ, hθiff⟩ := exists_uniform_single_ex_of_sigma_succ hφ
  have htup : Primrec (fun p : ℕ × ℕ ↦ (![p.1, p.2] : Fin 2 → ℕ)) := by
    apply primrec_fin_coordinates
    intro i
    fin_cases i
    · exact Primrec.fst
    · exact Primrec.snd
  have hpred : PrimrecRel (fun x z : ℕ ↦ FOHolds θ ![x, z]) :=
    (primrec_bounded_foHolds hθ).comp htup
  let p (x z : ℕ) : Bool := decide (FOHolds θ ![x, z])
  have hp : Computable₂ p := hpred.decide.to_comp
  let f (x : ℕ) : Part ℕ :=
    (Nat.rfind (fun z ↦ Part.some (p x z))).map (fun _ ↦ 0)
  have hf : Partrec f :=
    (Partrec.rfind hp.partrec₂).map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨c, fun x ↦ ?_⟩
  rw [hc]
  have hbase : 0 ∈ f x ↔ ∃ z : ℕ, FOHolds θ ![x, z] := by
    change 0 ∈ (Nat.rfind (fun z ↦ Part.some (p x z))).map (fun _ ↦ 0) ↔ _
    rw [Part.mem_map_iff]
    constructor
    · rintro ⟨z, hz, _⟩
      have h := Nat.rfind_spec hz
      have hptrue : p x z = true := (Part.mem_some_iff.mp h).symm
      exact ⟨z, of_decide_eq_true hptrue⟩
    · rintro ⟨z, hz⟩
      have hd : (Nat.rfind (fun w ↦ Part.some (p x w))).Dom :=
        Nat.rfind_dom.mpr ⟨z, by simp [p, hz], fun _ ↦ trivial⟩
      exact ⟨_, Part.get_mem hd, rfl⟩
  have hvec (z : ℕ) : Fin.snoc ![x] z = ![x, z] := by
    ext i
    fin_cases i <;> rfl
  exact hbase.trans (by
    simpa only [FOHolds, hvec] using
      (hθiff ℕ (modelsISigma_nat 0 ∅) ![x] (emptySetAssignment ℕ)).symm)

end Pigeonhole_Principle
