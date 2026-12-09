module

public import Pigeonhole_Principle.EndExtensionElementarity
public import Pigeonhole_Principle.UniformBoundedClosure
public import Pigeonhole_Principle.CountableChainPreservation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M N : Type u} [ExpArith M] [ExpArith N]

theorem IsSigmaElementary.succ_of_cofinal {n : ℕ} {e : M → N}
    (he : IsSigmaElementary n e) (hc : IsCofinalMap e)
    (hM : ModelsFirstOrderISigma n M) (hN : ModelsFirstOrderISigma n N) :
    IsSigmaElementary (n + 1) e := by
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  apply isSigmaElementary_succ_of_piWitnesses hM0 hN0 he
  intro p θ hθ v hw
  obtain ⟨w, hw⟩ := hw
  obtain ⟨b, hb⟩ := hc w
  let ρ : Fin (p + 1) → Fin (p + 1 + 1) :=
    Fin.snoc (fun j : Fin p ↦ j.castSucc.castSucc) (Fin.last (p + 1))
  have hρ {A : Type u} [ExpArith A] (v : Fin p → A) (b w : A) :
      FOHolds (θ.renameVars ρ) (Fin.snoc (Fin.snoc v b) w) ↔
        FOHolds θ (Fin.snoc v w) := by
    rw [FOHolds, L2Formula.holds_renameVars]
    have hh : Fin.snoc (Fin.snoc v b) w ∘ ρ = Fin.snoc v w := by
      funext j
      cases j using Fin.lastCases <;> simp only [ρ, Function.comp_apply,
        Fin.snoc_last, Fin.snoc_castSucc]
    rw [hh]
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_boundedEx_lt.{u}
    (.add (.var (Fin.last p)) .one) (hθ.renameVars ρ)
  have hn : FOHolds ψ (Fin.snoc (e ∘ v) (e b)) := by
    apply (hψiff N hN (Fin.snoc (e ∘ v) (e b))).mpr
    refine ⟨w, ?_, (hρ (e ∘ v) (e b) w).mpr hw⟩
    simpa only [L2Term.eval_add, L2Term.eval_var, L2Term.eval_one, Fin.snoc_last]
      using lt_add_one_iff.mpr hb
  have hm : FOHolds ψ (Fin.snoc v b) := by
    apply (he.pi hψ (Fin.snoc v b)).mpr
    simpa only [Fin.comp_snoc] using hn
  obtain ⟨a, _ha, hθa⟩ := (hψiff M hM (Fin.snoc v b)).mp hm
  refine ⟨a, ?_⟩
  simpa only [Fin.comp_snoc] using
    (he.pi hθ (Fin.snoc v a)).mp ((hρ v b a).mp hθa)

end Pigeonhole_Principle
