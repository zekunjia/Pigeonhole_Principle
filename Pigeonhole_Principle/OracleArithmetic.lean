module

public import Pigeonhole_Principle.ArithDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

abbrev OracleFormula (m : ℕ) := L2Formula m 1

abbrev OracleHolds {M : Type*} [ExpArith M] {m : ℕ}
    (φ : OracleFormula m) (v : Fin m → M) (Z : Set M) : Prop :=
  φ.Holds v ![Z]

def ModelsOracleISigma (n : ℕ) (M : Type*) [ExpArith M] (Z : Set M) : Prop :=
  ModelsISigma n M {Z}

def ModelsOracleBSigma (n : ℕ) (M : Type*) [ExpArith M] (Z : Set M) : Prop :=
  ModelsBSigma n M {Z}

theorem modelsISigma_restrict_sets {M : Type*} [ExpArith M]
    {n : ℕ} {𝒮 𝒯 : Set (Set M)} (hI : ModelsISigma n M 𝒮) (hsub : 𝒯 ⊆ 𝒮) :
    ModelsISigma n M 𝒯 :=
  fun φ hφ v S hS ↦ hI φ hφ v S (fun j ↦ hsub (hS j))

namespace ModelsOracleISigma

variable {M : Type*} [ExpArith M] {n : ℕ} {Z : Set M}

theorem zero (hI : ModelsOracleISigma n M Z) : ModelsOracleISigma 0 M Z :=
  modelsISigma_zero_of hI

theorem firstOrder (hI : ModelsOracleISigma n M Z) : ModelsFirstOrderISigma n M :=
  (modelsFirstOrderISigma_iff n M).mpr (modelsISigma_restrict_sets hI (Set.empty_subset _))

theorem collection (hI : ModelsOracleISigma 1 M Z) : ModelsOracleBSigma 1 M Z :=
  ModelsISigma.modelsBSigma_one hI.zero hI

theorem boundedComprehension (hI : ModelsOracleISigma n M Z)
    {p : ℕ} (φ : OracleFormula (p + 1)) (hφ : φ.IsSigma n)
    (v : Fin p → M) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ OracleHolds φ (Fin.snoc v x) Z :=
  exists_bitmask_of_sigma hI φ hφ v ![Z] (by intro j; fin_cases j; simp) a

theorem boundedComprehensionPi (hI : ModelsOracleISigma n M Z)
    {p : ℕ} (φ : OracleFormula (p + 1)) (hφ : φ.IsPi n)
    (v : Fin p → M) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ OracleHolds φ (Fin.snoc v x) Z :=
  exists_bitmask_of_pi hI φ hφ v ![Z] (by intro j; fin_cases j; simp) a

theorem uniformBound (hI : ModelsOracleISigma 1 M Z)
    {p : ℕ} (φ : OracleFormula (p + 2)) (hφ : φ.IsSigma 1)
    (v : Fin p → M) (a : M)
    (h : ∀ x < a, ∃ y : M, OracleHolds φ (Fin.snoc (Fin.snoc v x) y) Z) :
    ∃ b : M, ∀ x < a, ∃ y < b, OracleHolds φ (Fin.snoc (Fin.snoc v x) y) Z :=
  hI.collection φ hφ v ![Z] (by intro j; fin_cases j; simp) a h

end ModelsOracleISigma

theorem oracleISigma_of_rca0 {M : Type*} [ExpArith M]
    {𝒮 : Set (Set M)} (hR : ModelsRCA0 M 𝒮) {Z : Set M} (hZ : Z ∈ 𝒮) :
    ModelsOracleISigma 1 M Z :=
  modelsISigma_restrict_sets hR.2 (Set.singleton_subset_iff.mpr hZ)

def OracleArithDefinable {M : Type*} [ExpArith M]
    (polarity : Bool) (n : ℕ) (Z : Set M) {q : ℕ}
    (P : (Fin q → M) → Prop) : Prop :=
  ∃ p : ℕ, ∃ v : Fin p → M, ∃ φ : OracleFormula (p + q),
    L2Formula.IsHier polarity n φ ∧
      ∀ x, OracleHolds φ (Fin.append v x) Z ↔ P x

abbrev OracleSigmaDefinable {M : Type*} [ExpArith M]
    (n : ℕ) (Z : Set M) {q : ℕ} (P : (Fin q → M) → Prop) :=
  OracleArithDefinable true n Z P

abbrev OraclePiDefinable {M : Type*} [ExpArith M]
    (n : ℕ) (Z : Set M) {q : ℕ} (P : (Fin q → M) → Prop) :=
  OracleArithDefinable false n Z P

abbrev OracleDelta0Definable {M : Type*} [ExpArith M]
    (Z : Set M) {q : ℕ} (P : (Fin q → M) → Prop) :=
  OracleArithDefinable true 0 Z P

namespace OracleArithDefinable

variable {M : Type*} [ExpArith M] {polarity : Bool} {n q q' : ℕ}
    {Z : Set M} {P Q : (Fin q → M) → Prop}

theorem of_formula_params {p : ℕ} (φ : OracleFormula (p + q))
    (hφ : L2Formula.IsHier polarity n φ) (v : Fin p → M) :
    OracleArithDefinable polarity n Z (fun x ↦ OracleHolds φ (Fin.append v x) Z) :=
  ⟨p, v, φ, hφ, fun _ ↦ Iff.rfl⟩

theorem of_formula (φ : OracleFormula q) (hφ : L2Formula.IsHier polarity n φ) :
    OracleArithDefinable polarity n Z (fun x : Fin q → M ↦ OracleHolds φ x Z) := by
  refine ⟨0, Fin.elim0, φ.renameVars (Fin.natAdd 0), hφ.substVars _, fun x ↦ ?_⟩
  rw [OracleHolds, L2Formula.holds_renameVars]
  exact φ.holds_congr (fun i ↦ Fin.append_right _ _ i) (fun _ ↦ rfl)

theorem of_arith (hP : ArithDefinable polarity n P) :
    OracleArithDefinable polarity n Z P := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  refine ⟨p, v, φ.mapParams Fin.elim0, hφ.mapParams _, fun x ↦ ?_⟩
  rw [OracleHolds, L2Formula.holds_mapParams]
  exact (φ.holds_congr (fun _ ↦ rfl) (fun j ↦ Fin.elim0 j)).trans (heq x)

theorem congr (hP : OracleArithDefinable polarity n Z P) (h : ∀ x, P x ↔ Q x) :
    OracleArithDefinable polarity n Z Q := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  exact ⟨p, v, φ, hφ, fun x ↦ (heq x).trans (h x)⟩

theorem reindex (hP : OracleArithDefinable polarity n Z P) (ρ : Fin q → Fin q') :
    OracleArithDefinable polarity n Z (fun x ↦ P (x ∘ ρ)) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  let ρ' : Fin (p + q) → Fin (p + q') :=
    Fin.addCases (Fin.castAdd q') (fun i ↦ Fin.natAdd p (ρ i))
  refine ⟨p, v, φ.renameVars ρ', hφ.substVars _, fun x ↦ ?_⟩
  rw [OracleHolds, L2Formula.holds_renameVars]
  have hx : Fin.append v x ∘ ρ' = Fin.append v (x ∘ ρ) := by
    funext i
    exact Fin.addCases (fun j ↦ by simp [ρ']) (fun j ↦ by simp [ρ']) i
  rw [hx]
  exact heq _

theorem not (hP : OracleArithDefinable polarity n Z P) :
    OracleArithDefinable (!polarity) n Z (fun x ↦ ¬ P x) := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isHier_not hφ
  exact ⟨p, v, ψ, hψ, fun x ↦
    (hψiff M (Fin.append v x) ![Z]).trans (not_congr (heq x))⟩

theorem exists_bitmask {P : (Fin 1 → M) → Prop}
    (hP : OracleArithDefinable polarity n Z P) (hI : ModelsOracleISigma n M Z) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ P ![x] := by
  obtain ⟨p, v, φ, hφ, heq⟩ := hP
  have hev (x : M) : OracleHolds φ (Fin.snoc v x) Z ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  have hex : ∃ A < exp2 a,
      ∀ x < a, bitM A x = 1 ↔ OracleHolds φ (Fin.snoc v x) Z := by
    cases polarity with
    | true => exact hI.boundedComprehension φ hφ v a
    | false => exact hI.boundedComprehensionPi φ hφ v a
  obtain ⟨A, hA, hAs⟩ := hex
  exact ⟨A, hA, fun x hx ↦ (hAs x hx).trans (hev x)⟩

theorem exists_least {P : (Fin 1 → M) → Prop}
    (hP : OracleArithDefinable polarity n Z P) (hI : ModelsOracleISigma n M Z)
    (hex : ∃ x : M, P ![x]) :
    ∃ x : M, P ![x] ∧ ∀ y < x, ¬ P ![y] := by
  obtain ⟨a, ha⟩ := hex
  obtain ⟨A, _, hA⟩ := hP.exists_bitmask hI (a + 1)
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hd : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 < a + 1 ∧ bitM A (v 0) = 1) :=
    ((Delta0Function.var 0).lt (.const (a + 1))).and
      ((Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1))
  obtain ⟨x, ⟨hx, hbit⟩, hmin⟩ := hd.exists_least hI0
    ⟨a, ExpArith.lt_add_one a, (hA a (ExpArith.lt_add_one a)).mpr ha⟩
  exact ⟨x, (hA x hx).mp hbit, fun y hy hPy ↦
    hmin y hy ⟨lt_trans hy hx, (hA y (lt_trans hy hx)).mpr hPy⟩⟩

end OracleArithDefinable

end Pigeonhole_Principle
