module

public import Pigeonhole_Principle.FiniteOracleSubstitution

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

noncomputable def finiteOracleUseTerm {m : ℕ} {φ : OracleFormula m}
    (hφ : φ.IsSigma0) : L2Term m :=
  Classical.choose (boundedFormula_finiteOracle_agreement.{u} hφ)

theorem finiteOracleUseTerm_spec {m : ℕ} {φ : OracleFormula m} (hφ : φ.IsSigma0)
    (hI0 : ModelsISigma 0 M ∅) (Z Y : Set M) (v : Fin m → M) (σ : M)
    (hσ : PrefixSet σ Y) (hlen : (finiteOracleUseTerm.{u} hφ).eval v ≤ length σ) :
    OracleHolds φ v (OracleSetJoin Z (setOfString σ)) ↔
      OracleHolds φ v (OracleSetJoin Z Y) :=
  Classical.choose_spec (boundedFormula_finiteOracle_agreement.{u} hφ)
    hI0 Z Y v σ hσ hlen

def BoundedOracleOpenApprox {p : ℕ} {θ : OracleFormula (p + 2)}
    (hθ : θ.IsSigma0) (params : Fin p → M) (Z : Set M) (e σ : M) : Prop :=
  Valid σ ∧ ∃ w < length σ,
    (finiteOracleUseTerm.{u} hθ).eval (Fin.snoc (Fin.snoc params e) w) ≤ length σ ∧
    OracleHolds θ (Fin.snoc (Fin.snoc params e) w) (OracleSetJoin Z (setOfString σ))

theorem boundedOracleOpenApprox_definable (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} {θ : OracleFormula (p + 2)} (hθ : θ.IsSigma0)
    (params : Fin p → M) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      BoundedOracleOpenApprox hθ params Z (v 0) (v 1)) := by
  let V : Fin (p + 2) → (Fin 3 → M) → M :=
    Fin.snoc (Fin.snoc (fun j _ ↦ params j) (fun v ↦ v 0)) (fun v ↦ v 2)
  have hV : ∀ j, TermDefinable (V j) := by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [V, Fin.snoc_last] using (TermDefinable.var (M := M) (2 : Fin 3))
    | cast j =>
      cases j using Fin.lastCases with
      | last => simpa only [V, Fin.snoc_castSucc, Fin.snoc_last] using
          (TermDefinable.var (M := M) (0 : Fin 3))
      | cast j => simpa only [V, Fin.snoc_castSucc] using
          (TermDefinable.const (n := 3) (params j))
  have he (v : Fin 3 → M) : (fun j ↦ V j v) = Fin.snoc (Fin.snoc params (v 0)) (v 2) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [V]
    | cast j => cases j using Fin.lastCases <;> simp [V]
  have hB : TermDefinable (fun v : Fin 3 → M ↦
      (finiteOracleUseTerm.{u} hθ).eval (Fin.snoc (Fin.snoc params (v 0)) (v 2))) :=
    (TermDefinable.eval _ V hV).congr (fun v ↦ by rw [he v])
  have hf : OracleDelta0Definable Z (fun v : Fin 3 → M ↦
      OracleHolds θ (Fin.snoc (Fin.snoc params (v 0)) (v 2))
        (OracleSetJoin Z (setOfString (v 1)))) :=
    (finiteOracle_oracleFormula_definable hI0 Z hθ V hV (fun v ↦ v 1) (.var 1)).congr
      (fun v ↦ by rw [he v])
  have hl : OracleDelta0Definable Z (fun v : Fin 3 → M ↦ v 2 < length (v 1)) :=
    .of_delta0 ((Delta0Function.var 2).lt (.unpairLeft hI0 (.var 1)))
  have hu : OracleDelta0Definable Z (fun v : Fin 3 → M ↦
      (finiteOracleUseTerm.{u} hθ).eval (Fin.snoc (Fin.snoc params (v 0)) (v 2)) ≤ length (v 1)) :=
    .of_delta0 (hB.delta0Function.le (.unpairLeft hI0 (.var 1)))
  have hw := (hl.and (hu.and hf)).bounded_ex ((TermDefinable.var 1).add (.const 1))
  have hvalid : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ Valid (v 1)) :=
    .of_delta0 ((valid_definable hI0).reindex ![1])
  refine (hvalid.and hw).congr fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [hv]
  simp only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨w, _hw, hwl, hu, hf⟩
    exact ⟨w, hwl, hu, hf⟩
  · rintro ⟨w, hw, hu, hf⟩
    exact ⟨w, hw.trans_le ((mUnpair1_le hI0 _).trans
      (le_add_of_nonneg_right zero_le)), hw, hu, hf⟩

theorem BoundedOracleOpenApprox.mono (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} {θ : OracleFormula (p + 2)} {hθ : θ.IsSigma0}
    {params : Fin p → M} {Z : Set M} {e σ τ : M}
    (h : BoundedOracleOpenApprox hθ params Z e σ) (hp : Prefix σ τ) :
    BoundedOracleOpenApprox hθ params Z e τ := by
  obtain ⟨hσ, w, hw, huse, htrue⟩ := h
  have hτ : PrefixSet τ (setOfString τ) :=
    ⟨hp.2.1, fun x hx ↦ ⟨fun hb ↦ ⟨hx, hb⟩, fun hb ↦ hb.2⟩⟩
  refine ⟨hp.2.1, w, hw.trans_le hp.2.2.1, huse.trans hp.2.2.1, ?_⟩
  exact (finiteOracleUseTerm_spec hθ hI0 Z (setOfString τ) _ σ
    (hτ.of_prefix hp) huse).mp htrue

theorem BoundedOracleOpenApprox.sound (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} {θ : OracleFormula (p + 2)} {hθ : θ.IsSigma0}
    {params : Fin p → M} {Z Y : Set M} {e σ : M}
    (h : BoundedOracleOpenApprox hθ params Z e σ) (hp : PrefixSet σ Y) :
    ∃ w : M, OracleHolds θ (Fin.snoc (Fin.snoc params e) w) (OracleSetJoin Z Y) := by
  obtain ⟨_hσ, w, _hw, huse, htrue⟩ := h
  exact ⟨w, (finiteOracleUseTerm_spec hθ hI0 Z Y _ σ hp huse).mp htrue⟩

theorem boundedOracleOpenApprox_complete (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} {θ : OracleFormula (p + 2)} (hθ : θ.IsSigma0)
    (params : Fin p → M) (Z Y : Set M) (hY : Amenable Y) (e : M)
    (htrue : ∃ w : M, OracleHolds θ (Fin.snoc (Fin.snoc params e) w) (OracleSetJoin Z Y)) :
    ∃ σ : M, PrefixSet σ Y ∧ BoundedOracleOpenApprox hθ params Z e σ := by
  obtain ⟨w, hw⟩ := htrue
  let b := (finiteOracleUseTerm.{u} hθ).eval (Fin.snoc (Fin.snoc params e) w)
  obtain ⟨σ, hlen, hσ⟩ := hY (w + b + 1)
  have hwb : w < length σ := by rw [hlen]; exact le_self_add.trans_lt (ExpArith.lt_add_one _)
  have hb : b ≤ length σ := by rw [hlen]; exact le_add_self.trans (le_add_of_nonneg_right zero_le)
  refine ⟨σ, hσ, hσ.1, w, hwb, hb, ?_⟩
  exact (finiteOracleUseTerm_spec hθ hI0 Z Y _ σ hσ hb).mpr hw

end Pigeonhole_Principle
