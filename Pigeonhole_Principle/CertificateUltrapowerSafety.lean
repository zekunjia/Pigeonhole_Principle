module

public import Pigeonhole_Principle.CertificateElementaryTransfer
public import Pigeonhole_Principle.CodedUltrapowerLos
public import Pigeonhole_Principle.UniversalCapturedPrefixes

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString CodedUltrapower

universe u

variable {M : Type u} [ExpArith M]

theorem ultrapower_prefix_safety
    (hI : ModelsFirstOrderISigma 1 M) (hI0 : ModelsISigma 0 M ∅)
    (D : M) (U : Ultrafilter {x : M // x < D}) (e i : M)
    {σ : (Fin 1 → M) → M} (hσ : Delta0Function σ)
    (havoid : ∀ Q : M, ¬ ∀ᶠ x in (U : Filter {x : M // x < D}),
      ∃ l ≤ length (σ ![x.1]), ∃ w < Q,
        Randomness.Cert e ∅ i (restrict (σ ![x.1]) l) w) :
    ∀ l ≤ length (ofDefinable D U hI0 hσ),
      ∀ w : Carrier D U hI0,
        ¬ Randomness.Cert (embed D U hI0 e) ∅ (embed D U hI0 i)
          (restrict (ofDefinable D U hI0 hσ) l) w := by
  intro l hl w hc
  obtain ⟨⟨Kl, cl⟩, rfl⟩ := ofRow_surjective D U hI0 l
  obtain ⟨⟨Kw, cw⟩, rfl⟩ := ofRow_surjective D U hI0 w
  let f : Fin 5 → (Fin 1 → M) → M :=
    ![fun _ ↦ e, fun _ ↦ i, σ,
      fun v ↦ seqAt Kl cl (v 0), fun v ↦ seqAt Kw cw (v 0)]
  have hf : ∀ j, Delta0Function (f j) := by
    intro j
    fin_cases j
    · exact .const e
    · exact .const i
    · exact hσ
    · exact .seqEntry hI0 (.const Kl) (.const cl) (.var 0)
    · exact .seqEntry hI0 (.const Kw) (.const cw) (.var 0)
  have hU0 : ModelsISigma 0 (Carrier D U hI0) ∅ := modelsISigma_zero D U hI0
  have hφ : anyPrefixMatrix.{u}.formula.all.IsPi 1 :=
    (L2Formula.IsPi.of_isSigma0 anyPrefixMatrix.delta0).all
  have ht : FOHolds anyPrefixMatrix.{u}.formula.all
      (fun j ↦ ofDefinable D U hI0 (hf j)) := by
    change ∀ v : Carrier D U hI0,
      FOHolds anyPrefixMatrix.formula
        (Fin.snoc (fun j ↦ ofDefinable D U hI0 (hf j)) v)
    intro v
    apply (anyPrefixMatrix_iff.{u, u} hU0 _).mpr
    exact ⟨hl, hc v⟩
  have hs := (hasLos_pi D U hI0 hI hφ f hf).mp ht
  apply havoid (exp2 Kw)
  refine hs.mono fun x hx ↦ ?_
  change ∀ v : M, FOHolds anyPrefixMatrix.formula
    (Fin.snoc (fun j ↦ f j ![x.1]) v) at hx
  have hlen : seqAt Kl cl x.1 ≤ length (σ ![x.1]) :=
    ((anyPrefixMatrix_iff.{u, u} hI0 _).mp (hx 0)).1
  refine ⟨seqAt Kl cl x.1, hlen, seqAt Kw cw x.1,
    seqAt_lt hI0 Kw cw x.1, ?_⟩
  intro v
  exact ((anyPrefixMatrix_iff.{u, u} hI0 _).mp (hx v)).2

theorem ultrapower_prefix_safety_of_capture_avoidance
    (hI : ModelsFirstOrderISigma 1 M) (hI0 : ModelsISigma 0 M ∅)
    (D : M) (U : Ultrafilter {x : M // x < D}) (e i : M)
    {σ : (Fin 1 → M) → M} (hσ : Delta0Function σ)
    (hvalid : ∀ x < D, Valid (σ ![x]))
    (havoid : ∀ Q : M, ¬ ∀ᶠ x in (U : Filter {x : M // x < D}),
      Captured e ∅ i Q (length (σ ![x.1])) (value (σ ![x.1]))) :
    ∀ l ≤ length (ofDefinable D U hI0 hσ),
      ∀ w : Carrier D U hI0,
        ¬ Randomness.Cert (embed D U hI0 e) ∅ (embed D U hI0 i)
          (restrict (ofDefinable D U hI0 hσ) l) w := by
  apply ultrapower_prefix_safety hI hI0 D U e i hσ
  intro Q h
  apply havoid Q
  refine h.mono fun x hx ↦ ?_
  rw [captured_iff_restrict hI0 e ∅ i Q _ _ (hvalid x.1 x.2), mk_length_value hI0]
  exact hx

end Pigeonhole_Principle.Certificate
