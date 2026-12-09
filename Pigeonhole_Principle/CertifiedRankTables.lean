module

public import Pigeonhole_Principle.CertifiedTableResults
public import Pigeonhole_Principle.ConcentrationTransport
public import Pigeonhole_Principle.RankedInjection
public import Pigeonhole_Principle.GraphSystems

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

def RankTableExact (S : WitnessSystem n M) (W T : M) : Prop :=
  ∀ x, S.Mem x → ∀ z < W, bitM T (mPair x z) = 1 ↔ S.Rel x z

theorem exists_pi_rankTableCertificate (hI : ModelsFirstOrderISigma n M)
    (S : WitnessSystem n M) :
    ∃ P : (Fin 3 → M) → Prop, PiDefinable n P ∧
      (∀ W : M, ∃ T C : M, P ![W, T, C]) ∧
      ∀ W T C : M, P ![W, T, C] → RankTableExact S W T := by
  cases n with
  | zero =>
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI
    have hR : Delta0Definable (fun w : Fin 2 → M ↦ S.Rel (w 0) (w 1)) := by
      obtain ⟨p, v, φ, hφ, heq⟩ := S.pi_relation
      exact ⟨p, v, φ, hφ, heq⟩
    have hBody : Delta0Definable (fun w : Fin 5 → M ↦
        bitM (w 1) (mPair (w 3) (w 4)) = 1 ↔ S.Rel (w 3) (w 4)) :=
      ((Delta0Function.bit hI0 (.var 1)
        (Delta0Function.pair hI0 (.var 3) (.var 4))).eq (.const 1)).iff
        (hR.reindex ![3, 4])
    have hAll : Delta0Definable (fun w : Fin 4 → M ↦
        ∀ z < w 0, bitM (w 1) (mPair (w 3) z) = 1 ↔ S.Rel (w 3) z) :=
      hBody.bounded_all (.var 0)
    have hMem : Delta0Definable (fun w : Fin 4 → M ↦ bitM S.code (w 3) = 1) :=
      (Delta0Function.bit hI0 (.const S.code) (.var 3)).eq (.const 1)
    have hP : Delta0Definable (fun w : Fin 3 → M ↦ RankTableExact S (w 0) (w 1)) :=
      ((hMem.imp hAll).bounded_all (.const S.bound)).congr (fun _ ↦ by
        simp only [RankTableExact, WitnessSystem.Mem]
        constructor
        · intro h x ⟨hx, hbit⟩
          exact h x hx hbit
        · intro h x hx hbit
          exact h x ⟨hx, hbit⟩)
    refine ⟨_, hP.pi 0, ?_, fun _ _ _ h ↦ h⟩
    intro W
    obtain ⟨T, hT⟩ := exists_exactWitnessTable hI S.formula S.isPi S.values S.bound S.code W
    exact ⟨T, 0, fun x hx z hz ↦ hT.2 x hx.1 hx.2 z hz⟩
  | succ k =>
    obtain ⟨α, ψ, _hα, hψ, hspec⟩ := exists_uniform_certified_table_formula S.formula S.isPi
    let v : Fin (S.parameters + 2) → M := Fin.snoc (Fin.snoc S.values S.bound) S.code
    let P : (Fin 3 → M) → Prop := fun w ↦
      FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc v (w 0)) (w 1)) (w 2))
    have hP : PiDefinable (k + 1) P := by
      refine (PiDefinable.of_formula_params (p := S.parameters + 2) (q := 3) ψ hψ v).congr ?_
      intro w
      have hw : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
      rw [hw, append_three]
      rfl
    have hev (W T C : M) : P ![W, T, C] ↔
        CertifiedTable S.formula α S.values S.bound S.code W T C := by
      have h := (hspec M hI S.values S.bound S.code W).2.1 T C
      simpa [P, v] using h
    refine ⟨P, hP, fun W ↦ ?_, fun W T C h ↦ ?_⟩
    · obtain ⟨T, C, hTC⟩ := (hspec M hI S.values S.bound S.code W).2.2.2
      exact ⟨T, C, (hev W T C).mpr hTC⟩
    · have hex := (hspec M hI S.values S.bound S.code W).2.2.1 T C ((hev W T C).mp h)
      exact fun x hx z hz ↦ hex.2 x hx.1 hx.2 z hz

end Pigeonhole_Principle
