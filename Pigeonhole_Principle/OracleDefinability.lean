module

public import Pigeonhole_Principle.OracleArithmetic

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace OracleDelta0Definable

variable {M : Type*} [ExpArith M] {Z : Set M}
    {n p : ℕ} {P Q : (Fin n → M) → Prop}

theorem of_formula (φ : OracleFormula n) (hφ : φ.IsSigma0) :
    OracleDelta0Definable Z (fun v : Fin n → M ↦ OracleHolds φ v Z) :=
  OracleArithDefinable.of_formula φ hφ

theorem of_delta0 (hP : Delta0Definable P) : OracleDelta0Definable Z P :=
  OracleArithDefinable.of_arith hP

theorem congr (hP : OracleDelta0Definable Z P) (h : ∀ v, P v ↔ Q v) :
    OracleDelta0Definable Z Q := OracleArithDefinable.congr hP h

theorem not (hP : OracleDelta0Definable Z P) :
    OracleDelta0Definable Z (fun v ↦ ¬ P v) := OracleArithDefinable.not hP

theorem and (hP : OracleDelta0Definable Z P) (hQ : OracleDelta0Definable Z Q) :
    OracleDelta0Definable Z (fun v ↦ P v ∧ Q v) := by
  obtain ⟨m₁, a₁, φ₁, hφ₁, heq₁⟩ := hP
  obtain ⟨m₂, a₂, φ₂, hφ₂, heq₂⟩ := hQ
  let ρ₁ : Fin (m₁ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd m₂ i)) (Fin.natAdd (m₁ + m₂))
  let ρ₂ : Fin (m₂ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))
  refine ⟨m₁ + m₂, Fin.append a₁ a₂, (φ₁.renameVars ρ₁).and (φ₂.renameVars ρ₂),
    .and (hφ₁.renameVars _) (hφ₂.renameVars _), fun v ↦ ?_⟩
  have hv₁ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₁ = Fin.append a₁ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  have hv₂ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₂ = Fin.append a₂ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  simp only [OracleHolds, L2Formula.holds_and, L2Formula.holds_renameVars, hv₁, hv₂, heq₁, heq₂]

theorem or (hP : OracleDelta0Definable Z P) (hQ : OracleDelta0Definable Z Q) :
    OracleDelta0Definable Z (fun v ↦ P v ∨ Q v) :=
  (hP.not.and hQ.not).not.congr (fun _ ↦ by tauto)

theorem imp (hP : OracleDelta0Definable Z P) (hQ : OracleDelta0Definable Z Q) :
    OracleDelta0Definable Z (fun v ↦ P v → Q v) :=
  (hP.and hQ.not).not.congr (fun _ ↦ by tauto)

theorem iff (hP : OracleDelta0Definable Z P) (hQ : OracleDelta0Definable Z Q) :
    OracleDelta0Definable Z (fun v ↦ P v ↔ Q v) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr (fun _ ↦ by tauto)

theorem reindex (hP : OracleDelta0Definable Z P) (ρ : Fin n → Fin p) :
    OracleDelta0Definable Z (fun v ↦ P (v ∘ ρ)) := by
  obtain ⟨m, a, φ, hφ, heq⟩ := hP
  let ρ' : Fin (m + n) → Fin (m + p) :=
    Fin.addCases (Fin.castAdd p) (fun i ↦ Fin.natAdd m (ρ i))
  refine ⟨m, a, φ.renameVars ρ', hφ.renameVars _, fun v ↦ ?_⟩
  rw [OracleHolds, L2Formula.holds_renameVars]
  have hv : Fin.append a v ∘ ρ' = Fin.append a (v ∘ ρ) := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ']) (fun j ↦ by simp [ρ']) i
  rw [hv]
  exact heq _

theorem specialize_last {P : (Fin (n + 1) → M) → Prop}
    (hP : OracleDelta0Definable Z P) (b : M) :
    OracleDelta0Definable Z (fun v ↦ P (Fin.snoc v b)) := by
  obtain ⟨m, a, φ, hφ, heq⟩ := hP
  let ρ : Fin (m + (n + 1)) → Fin ((m + 1) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n i.castSucc)
      (Fin.lastCases (Fin.castAdd n (Fin.last m)) (Fin.natAdd (m + 1)))
  refine ⟨m + 1, Fin.snoc a b, φ.renameVars ρ, hφ.renameVars _, fun v ↦ ?_⟩
  rw [OracleHolds, L2Formula.holds_renameVars]
  have hv : Fin.append (Fin.snoc a b) v ∘ ρ = Fin.append a (Fin.snoc v b) := by
    funext i
    refine Fin.addCases (fun j ↦ by simp [ρ]) (fun j ↦ ?_) i
    simp only [Function.comp_apply, ρ, Fin.addCases_right, Fin.append_right]
    cases j using Fin.lastCases <;> simp
  rw [hv]
  exact heq _

theorem truth : OracleDelta0Definable Z (fun _ : Fin n → M ↦ True) :=
  (of_formula (.top : OracleFormula n) .top).congr
    (fun _ ↦ L2Formula.holds_top _ _)

theorem falsity : OracleDelta0Definable Z (fun _ : Fin n → M ↦ False) :=
  (of_formula (.falsum : OracleFormula n) .falsum).congr (fun _ ↦ Iff.rfl)

theorem fin_all {q : ℕ} {P : Fin q → (Fin n → M) → Prop}
    (hP : ∀ i, OracleDelta0Definable Z (P i)) :
    OracleDelta0Definable Z (fun v ↦ ∀ i, P i v) := by
  induction q with
  | zero => exact truth.congr (fun _ ↦ by simp)
  | succ q ih =>
    exact ((hP 0).and (ih (fun i ↦ hP i.succ))).congr
      (fun _ ↦ ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i,
        fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩)

theorem bounded_ex {P : (Fin (n + 1) → M) → Prop} {b : (Fin n → M) → M}
    (hP : OracleDelta0Definable Z P) (hb : TermDefinable b) :
    OracleDelta0Definable Z (fun v ↦ ∃ x < b v, P (Fin.snoc v x)) := by
  obtain ⟨m₁, a₁, φ, hφ, heq⟩ := hP
  obtain ⟨m₂, a₂, t, ht⟩ := hb
  let ρ₁ : Fin (m₁ + (n + 1)) → Fin ((m₁ + m₂) + (n + 1)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + 1) (Fin.castAdd m₂ i))
      (Fin.natAdd (m₁ + m₂))
  let ρ₂ : Fin (m₂ + n) → Fin ((m₁ + m₂) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))
  refine ⟨m₁ + m₂, Fin.append a₁ a₂, .bdExLt (t.rename ρ₂) (φ.renameVars ρ₁),
    .bdExLt _ (hφ.renameVars _), fun v ↦ ?_⟩
  have hv₂ : Fin.append (Fin.append a₁ a₂) v ∘ ρ₂ = Fin.append a₂ v := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₂]) (fun j ↦ by simp [ρ₂]) i
  simp only [OracleHolds, L2Formula.holds_bdExLt, L2Term.eval_rename, hv₂, ht,
    L2Formula.holds_renameVars]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hv₁ : Fin.snoc (Fin.append (Fin.append a₁ a₂) v) x ∘ ρ₁ =
      Fin.append a₁ (Fin.snoc v x) := by
    rw [← Fin.append_snoc]
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ₁]) (fun j ↦ by simp [ρ₁]) i
  rw [hv₁]
  exact heq _

theorem bounded_all {P : (Fin (n + 1) → M) → Prop} {b : (Fin n → M) → M}
    (hP : OracleDelta0Definable Z P) (hb : TermDefinable b) :
    OracleDelta0Definable Z (fun v ↦ ∀ x < b v, P (Fin.snoc v x)) :=
  (hP.not.bounded_ex hb).not.congr (fun _ ↦ by simp)

end OracleDelta0Definable

namespace OracleSigmaDefinable

variable {M : Type*} [ExpArith M] {Z : Set M} {n : ℕ}

theorem induction {P : (Fin 1 → M) → Prop}
    (hP : OracleSigmaDefinable n Z P) (hI : ModelsOracleISigma n M Z)
    (h0 : P ![0]) (hstep : ∀ x, P ![x] → P ![x + 1]) : ∀ x, P ![x] := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  have hev (x : M) : OracleHolds φ (Fin.snoc v x) Z ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  exact fun x ↦ (hev x).mp (hI φ hφ v ![Z] (by intro j; fin_cases j; simp)
    ((hev 0).mpr h0) (fun y hy ↦ (hev (y+1)).mpr (hstep y ((hev y).mp hy))) x)

end OracleSigmaDefinable

end Pigeonhole_Principle
