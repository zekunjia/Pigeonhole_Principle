module

public import Pigeonhole_Principle.RandomBlockPackageUltrapower
public import Pigeonhole_Principle.PreservationTasks

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open Randomness

universe u

noncomputable def collisionMatrix : FOFormula 8 :=
  .and (.lt (.var 4) (.var 1)) (.and (.not (.eq (.var 2) (.var 3)))
    (.and (universalGraphMatrix.{u}.formula.renameVars ![0,2,4,5,7])
      (universalGraphMatrix.{u}.formula.renameVars ![0,3,4,6,7])))

theorem collisionMatrix_bounded : collisionMatrix.{u}.IsSigma0 :=
  .and (.lt _ _) (.and (.not (.eq _ _))
    (.and (universalGraphMatrix.delta0.renameVars _) (universalGraphMatrix.delta0.renameVars _)))

noncomputable def collisionFormula : FOFormula 2 := collisionMatrix.{u}.all.ex.ex.ex.ex.ex

theorem collisionFormula_sigma : collisionFormula.{u}.IsSigma 2 :=
  .ex (.ex (.ex (.ex (.ex_all_isSigma0 collisionMatrix_bounded))))

variable {M : Type u} [ExpArith M]

theorem collisionMatrix_iff (hM : ModelsISigma 0 M ∅) (p c x y a w w' t : M) :
    FOHolds collisionMatrix.{u} ![p,c,x,y,a,w,w',t] ↔ a < c ∧ x ≠ y ∧
      universalGraphMatrix.{u}.eval ![p,x,a,w,t] ∧ universalGraphMatrix.{u}.eval ![p,y,a,w',t] := by
  have e₁ : ![p,c,x,y,a,w,w',t] ∘ ![(0 : Fin 8),2,4,5,7] = ![p,x,a,w,t] := by
    ext k; fin_cases k <;> rfl
  have e₂ : ![p,c,x,y,a,w,w',t] ∘ ![(0 : Fin 8),3,4,6,7] = ![p,y,a,w',t] := by
    ext k; fin_cases k <;> rfl
  simp only [collisionMatrix, FOHolds, L2Formula.holds_and, L2Formula.holds_not,
    L2Formula.holds_lt, L2Formula.holds_eq, L2Term.eval_var, L2Formula.holds_renameVars, e₁,e₂]
  change _ ∧ _ ∧ FOHolds _ _ ∧ FOHolds _ _ ↔ _
  rw [universalGraphMatrix.holds_iff hM, universalGraphMatrix.holds_iff hM]
  rfl

theorem collisionFormula_iff (hM : ModelsISigma 0 M ∅) (p c : M) :
    FOHolds collisionFormula.{u} ![p,c] ↔ ∃ x y a : M, a < c ∧ x ≠ y ∧
      UniversalGraph x a p ∧ UniversalGraph y a p := by
  simp only [collisionFormula, FOHolds, L2Formula.holds_ex, L2Formula.holds_all,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty]
  change (∃ x y a w w' : M, ∀ t : M, FOHolds collisionMatrix.{u} ![p,c,x,y,a,w,w',t]) ↔ _
  simp_rw [collisionMatrix_iff hM]
  constructor
  · rintro ⟨x,y,a,w,w',ht⟩
    exact ⟨x,y,a,(ht 0).1,(ht 0).2.1,
      (exists_graphWitness_iff hM ..).mp ⟨w,fun t ↦ (ht t).2.2.1⟩,
      (exists_graphWitness_iff hM ..).mp ⟨w',fun t ↦ (ht t).2.2.2⟩⟩
  · rintro ⟨x,y,a,ha,hxy,h,h'⟩
    obtain ⟨w,hw⟩ := (exists_graphWitness_iff hM ..).mpr h
    obtain ⟨w',hw'⟩ := (exists_graphWitness_iff hM ..).mpr h'
    exact ⟨x,y,a,w,w',fun t ↦ ⟨ha,hxy,hw t,hw' t⟩⟩

theorem transfer_ground_injectivity {N : Type u} [ExpArith N] {e : M → N}
    (he : IsSigmaElementary 2 e) (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅)
    (p c : M) (inj : ∀ x y a : M, a < c → UniversalGraph x a p → UniversalGraph y a p → x = y) :
    ∀ x y a : N, a < e c → UniversalGraph x a (e p) → UniversalGraph y a (e p) → x = y := by
  intro x y a ha hx hy
  by_contra hxy
  have eqv : e ∘ ![p,c] = ![e p,e c] := by ext k; fin_cases k <;> rfl
  have h := he collisionFormula.{u} collisionFormula_sigma ![p,c]
  rw [eqv, collisionFormula_iff hM, collisionFormula_iff hN] at h
  obtain ⟨x',y',a',ha',ne,h₁,h₂⟩ := h.mpr ⟨x,y,a,ha,hxy,hx,hy⟩
  exact ne (inj _ _ _ ha' h₁ h₂)

theorem compiled_injection_of_total (hI : ModelsFirstOrderISigma 1 M)
    (p c S y K g : M)
    (inj : ∀ r r' b, b < c → UniversalGraph r b p → UniversalGraph r' b p → r = r')
    (hit : ∀ x < y, ∃ a < c, UniversalGraph x a (leastPackageCompiler.{u}.eval ![p,c,S,y,K,g])) :
    FormulaInjection universalGraphFormula.{u} ![leastPackageCompiler.{u}.eval ![p,c,S,y,K,g]] y c := by
  have hM : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 _).mp hI.zero
  let q := leastPackageCompiler.{u}.eval ![p,c,S,y,K,g]
  have edge (x a : M) : FOHolds universalGraphFormula.{u} (Fin.snoc (Fin.snoc ![q] x) a)
      ↔ UniversalGraph x a q := by
    have v : Fin.snoc (Fin.snoc ![q] x) a = ![q,x,a] := by ext k; fin_cases k <;> rfl
    rw [v, universalGraphFormula_iff hM]
  constructor
  · intro x hx
    obtain ⟨a,ha,he⟩ := hit x hx
    exact ⟨a,ha,(edge _ _).mpr he⟩
  · intro x _ x' _ a _ a' _ hx hx'
    have h := (leastPackageCompiler_spec hI ..).mpr ((edge _ _).mp hx)
    have h' := (leastPackageCompiler_spec hI ..).mpr ((edge _ _).mp hx')
    constructor
    · rintro rfl
      exact leastPackage_functional h h'
    · rintro rfl
      exact leastPackage_injective hM inj h h'

end Pigeonhole_Principle.RandomBlock
