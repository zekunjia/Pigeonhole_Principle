module

public import Pigeonhole_Principle.UniformRankCheck

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

private def rankEnvironment {M : Type*} {p : ℕ} (v : Fin p → M)
    (B A x y W T C z D : M) : Fin (p + 9) → M :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc v B) A) x) y) W) T) C) z) D

private def rankSlot (p : ℕ) : Fin 9 → Fin (p + 9) :=
  ![(Fin.last p).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc,
    (Fin.last (p + 1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc,
    (Fin.last (p + 2)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc,
    (Fin.last (p + 3)).castSucc.castSucc.castSucc.castSucc.castSucc,
    (Fin.last (p + 4)).castSucc.castSucc.castSucc.castSucc,
    (Fin.last (p + 5)).castSucc.castSucc.castSucc,
    (Fin.last (p + 6)).castSucc.castSucc,
    (Fin.last (p + 7)).castSucc, Fin.last (p + 8)]

private theorem rankSlot_eval {p : ℕ} {M : Type*} (v : Fin p → M)
    (B A x y W T C z D : M) (i : Fin 9) :
    rankEnvironment v B A x y W T C z D (rankSlot p i) =
      ![B,A,x,y,W,T,C,z,D] i := by
  fin_cases i <;> simp [rankSlot, rankEnvironment]

theorem exists_uniform_rank_graph {n p : ℕ} (ρ : FOFormula (p + 2)) (hρ : ρ.IsPi (n + 1)) :
    ∃ θ : FOFormula ((p + 2) + 2), θ.IsSigma (n + 2) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (B A x y : M), A < exp2 B →
        (∀ j < B, bitM A j = 1 → ∃ z, FOHolds ρ (Fin.snoc (Fin.snoc v j) z)) →
        (FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v B) A) x) y) ↔
          WitnessRankRelation (fun j z ↦ FOHolds ρ (Fin.snoc (Fin.snoc v j) z)) B A x y) := by
  obtain ⟨α, table, _hα, htable, spec⟩ := exists_uniform_certified_table_formula.{u} ρ hρ
  let tableVars : Fin (p + 5) → Fin (p + 9) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin (p + 2) ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (rankSlot p 4)) (rankSlot p 5)) (rankSlot p 6)
  let checkVars : Fin 8 → Fin (p + 9) :=
    fun i ↦ rankSlot p (![0,1,2,3,4,5,7,8] i)
  obtain ⟨body, hbody, body_iff⟩ := exists_isPi_and_sigma0.{u}
    (htable.renameVars tableVars) (uniformRankCheck.{u}.formula.renameVars checkVars)
    (uniformRankCheck.delta0.renameVars checkVars)
  refine ⟨body.ex.ex.ex.ex.ex, (L2Formula.IsSigma.of_isPi hbody).ex.ex.ex.ex.ex, ?_⟩
  intro M _ hI v B A x y hA total
  let S : WitnessSystem (n + 1) M := ⟨p, ρ, hρ, v, B, A, hA⟩
  have htotal : S.Total := fun j hj ↦ total j hj.1 hj.2
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have body_spec (W T C z D : M) :
      FOHolds body (rankEnvironment v B A x y W T C z D) ↔
        CertifiedTable ρ α v B A W T C ∧ RankCertificateCheck S x y W T z D := by
    have et : rankEnvironment v B A x y W T C z D ∘ tableVars =
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v B) A) W) T) C := by
      ext i
      cases i using Fin.lastCases with
      | last => simp [tableVars, rankSlot_eval]
      | cast i => cases i using Fin.lastCases with
        | last => simp [tableVars, rankSlot_eval]
        | cast i => cases i using Fin.lastCases <;> simp [tableVars, rankEnvironment, rankSlot]
    have ec : rankEnvironment v B A x y W T C z D ∘ checkVars = ![B,A,x,y,W,T,z,D] := by
      ext i
      fin_cases i <;> simp [checkVars, rankSlot_eval]
    change body.Holds _ _ ↔ _
    rw [body_iff M]
    simp only [L2Formula.holds_renameVars, et, ec]
    exact and_congr ((spec M hI v B A W).2.1 T C)
      ((uniformRankCheck.holds_iff hI0 _).trans (uniformRankCheck_iff S x y W T z D))
  have exactTable {W T C : M} (ht : CertifiedTable ρ α v B A W T C) :
      RankTableExact S W T :=
    fun j hj w hw ↦ ((spec M hI v B A W).2.2.1 T C ht).2 j hj.1 hj.2 w hw
  change body.ex.ex.ex.ex.ex.Holds _ _ ↔ _
  simp only [L2Formula.holds_ex]
  change (∃ W T C z D : M, FOHolds body (rankEnvironment v B A x y W T C z D)) ↔
    WitnessRankRelation S.Rel B A x y
  simp_rw [body_spec]
  constructor
  · rintro ⟨W, T, C, z, D, table_ok, check⟩
    exact check.rankRelation hI0 (exactTable table_ok)
  · intro hr
    have htot := fun j hj hb ↦ htotal j ⟨hj, hb⟩
    obtain ⟨hx, hb, hy⟩ := (witnessRankRelation_iff hI S.pi_relation htot x y).mp hr
    obtain ⟨w, hw⟩ := htotal x ⟨hx, hb⟩
    let W := mPair (w + 1) B + 1
    obtain ⟨T, C, hTC⟩ := (spec M hI v B A W).2.2.2
    obtain ⟨z, _, D, _, check⟩ := exists_rankCertificateCheck hI S htotal (w + 1) W T
      (exactTable hTC) (ExpArith.lt_add_one _) ⟨hx, hb⟩ ⟨w, ExpArith.lt_add_one _, hw⟩
    exact ⟨W, T, C, z, D, hTC, hy.symm ▸ check⟩

end Pigeonhole_Principle
