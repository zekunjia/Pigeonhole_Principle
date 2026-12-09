module

public import Pigeonhole_Principle.UniformBoundedClosure
public import Pigeonhole_Principle.TableSupportFormulas
public import Pigeonhole_Principle.PrenexClosure

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

theorem exists_certifiedTable_conditions_formula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (hρ : ρ.IsPi (n + 1)) (hα : α.IsPi n) :
    ∃ ψ : FOFormula (p + 5), ψ.IsPi (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A W T C : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) W) T) C) ↔
          ∀ x < a, bitM A x = 1 → ∀ z < W,
            (bitM T (mPair x z) = 1 → FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ∧
            (bitM T (mPair x z) ≠ 1 →
              ∃ t < C, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t)) := by
  let renρ : Fin (p + 2) → Fin (p + 7) :=
    Fin.snoc (Fin.snoc (fun i ↦
      i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 5)).castSucc) (Fin.last (p + 6))
  let renα : Fin (p + 3) → Fin (p + 8) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦
      i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (p + 5)).castSucc.castSucc) (Fin.last (p + 6)).castSucc)
      (Fin.last (p + 7))
  let tx : L2Term (p + 7) := .var (Fin.last (p + 5)).castSucc
  let tz : L2Term (p + 7) := .var (Fin.last (p + 6))
  let ta : L2Term (p + 7) :=
    .var (Fin.last p).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let tA : L2Term (p + 7) :=
    .var (Fin.last (p + 1)).castSucc.castSucc.castSucc.castSucc.castSucc
  let tW : L2Term (p + 7) :=
    .var (Fin.last (p + 2)).castSucc.castSucc.castSucc.castSucc
  let tT : L2Term (p + 7) := .var (Fin.last (p + 3)).castSucc.castSucc.castSucc
  let tC : L2Term (p + 7) := .var (Fin.last (p + 4)).castSucc.castSucc
  let positiveGuard : FOFormula (p + 7) := .and (.lt tx ta)
    (.and (bitMEqFormula tA tx .one) (.and (.lt tz tW) (pairBitFormula tT tx tz)))
  let negativeGuard : FOFormula (p + 7) := .and (.lt tx ta)
    (.and (bitMEqFormula tA tx .one) (.and (.lt tz tW) (pairBitFormula tT tx tz).not))
  have hpositiveGuard : positiveGuard.IsSigma0 := .and (.lt _ _)
    (.and (isSigma0_bitMEqFormula _ _ _) (.and (.lt _ _) (isSigma0_pairBitFormula _ _ _)))
  have hnegativeGuard : negativeGuard.IsSigma0 := .and (.lt _ _)
    (.and (isSigma0_bitMEqFormula _ _ _)
      (.and (.lt _ _) (isSigma0_pairBitFormula _ _ _).not))
  obtain ⟨χ, hχ, hχiff⟩ := exists_uniform_isPi_boundedEx_lt.{u} tC (hα.renameVars renα)
  obtain ⟨φpos, hφpos, hφposiff⟩ := exists_isPi_imp_sigma0.{u}
    (hρ.renameVars renρ) positiveGuard hpositiveGuard
  obtain ⟨φneg, hφneg, hφnegiff⟩ := exists_isPi_imp_sigma0.{u}
    (isPi_mono (Nat.le_succ n) hχ) negativeGuard hnegativeGuard
  obtain ⟨θ, hθ, hθiff⟩ := exists_isPi_and.{u} hφpos hφneg
  refine ⟨θ.all.all, hθ.all.all, ?_⟩
  intro M _ hI v a A W T C
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hIn : ModelsFirstOrderISigma n M := hI.mono (Nat.le_succ n)
  have henvρ (x z : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) W)
        T) C) x) z ∘ renρ = Fin.snoc (Fin.snoc v x) z := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [renρ]
    | cast i => cases i using Fin.lastCases <;> simp [renρ]
  have henvα (x z t : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc v a) A) W) T) C) x) z) t ∘ renα =
          Fin.snoc (Fin.snoc (Fin.snoc v x) z) t := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [renα]
    | cast i => cases i using Fin.lastCases with
      | last => simp [renα]
      | cast i => cases i using Fin.lastCases <;> simp [renα]
  have hnegative (x z : M) :
      χ.Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc v a) A) W) T) C) x) z) (emptySetAssignment M) ↔
        ∃ t < C, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t) := by
    change FOHolds χ _ ↔ _
    rw [hχiff M hIn]
    simp only [tC, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc,
      FOHolds, L2Formula.holds_renameVars, henvα]
  change θ.all.all.Holds _ (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_all]
  simp_rw [hθiff M, hφposiff M, hφnegiff M]
  simp only [positiveGuard, negativeGuard, tx, tz, ta, tA, tW, tT,
    L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_not,
    holds_bitMEqFormula_iff hI0, holds_pairBitFormula_iff hI0,
    L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_one,
    Fin.snoc_last, Fin.snoc_castSucc, henvρ, hnegative]
  constructor
  · intro h x hx hA z hz
    exact ⟨fun hT ↦ (h x z).1 ⟨hx, hA, hz, hT⟩,
      fun hT ↦ (h x z).2 ⟨hx, hA, hz, hT⟩⟩
  · intro h x z
    exact ⟨fun ⟨hx, hA, hz, hT⟩ ↦ (h x hx hA z hz).1 hT,
      fun ⟨hx, hA, hz, hT⟩ ↦ (h x hx hA z hz).2 hT⟩

theorem exists_certifiedTable_formula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (hρ : ρ.IsPi (n + 1)) (hα : α.IsPi n) :
    ∃ ψ : FOFormula (p + 5), ψ.IsPi (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (a A W T C : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) A) W) T) C) ↔
          CertifiedTable ρ α v a A W T C := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_certifiedTable_conditions_formula.{u} ρ α hρ hα
  let ta : L2Term (p + 5) := .var (Fin.last p).castSucc.castSucc.castSucc.castSucc
  let tA : L2Term (p + 5) := .var (Fin.last (p + 1)).castSucc.castSucc.castSucc
  let tW : L2Term (p + 5) := .var (Fin.last (p + 2)).castSucc.castSucc
  let tT : L2Term (p + 5) := .var (Fin.last (p + 3)).castSucc
  let support : FOFormula (p + 5) := tableSupportFormula ta tA tW tT
  have hsupport : support.IsSigma0 := isSigma0_tableSupportFormula _ _ _ _
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isPi_and_sigma0.{u} hχ support hsupport
  refine ⟨ψ, hψ, fun M _ hI v a A W T C ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  change ψ.Holds _ (emptySetAssignment M) ↔ _
  rw [hψiff M]
  change (FOHolds χ _ ∧ FOHolds support _) ↔ _
  rw [hχiff M hI]
  simp only [FOHolds, support, holds_tableSupportFormula_iff hI0,
    ta, tA, tW, tT, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc,
    CertifiedTable]
  exact and_comm

end Pigeonhole_Principle
