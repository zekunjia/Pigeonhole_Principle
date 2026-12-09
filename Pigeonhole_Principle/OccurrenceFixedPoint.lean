module

public import Pigeonhole_Principle.CertificateUniversalGraph
public import Pigeonhole_Principle.UniformSigmaSubstitution

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

open ExpArith Randomness

universe u

def SelfApplication {M : Type u} [ExpArith M] (e q : M) : Prop :=
  UniversalGraph (mPair e q) 0 e

theorem exists_selfApplication_formula :
    ∃ δ : FOFormula 2, δ.IsSigma 2 ∧ ∀ (M : Type u) [ExpArith M]
      (_hI0 : ModelsISigma 0 M ∅) (e q : M),
      FOHolds δ ![e,q] ↔ SelfApplication e q := by
  let f : Fin 3 → UniformBoundedFunction.{u} 2 :=
    ![.var 0, .pair (.var 0) (.var 1), .const 0]
  obtain ⟨δ,hδ,eqn⟩ :=
    exists_uniform_sigma_function_comp universalGraphFormula.{u} universalGraphFormula_sigma2 f
  refine ⟨δ,hδ,?_⟩
  intro M _ hI0 e q
  have hv : (fun j => (f j).eval ![e,q]) = ![e,mPair e q,0] := by
    ext j; fin_cases j <;> simp [f]
  exact (eqn M hI0 _).trans (hv ▸ universalGraphFormula_iff hI0 e (mPair e q) 0)

theorem exists_occurrence_fixed_point (body : FOFormula 2) (hbody : body.IsSigma 2) :
    ∃ code : UniformBoundedFunction.{u} 0, ∃ occ : FOFormula 1, occ.IsSigma 2 ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M) (q : M),
        (FOHolds occ ![q] ↔ SelfApplication (code.eval (Fin.elim0 : Fin 0 → M)) q) ∧
        (SelfApplication (code.eval (Fin.elim0 : Fin 0 → M)) q ↔
          FOHolds body ![code.eval (Fin.elim0 : Fin 0 → M),q]) := by
  let unpack : Fin 2 → UniformBoundedFunction.{u} 2 :=
    ![(UniformBoundedFunction.var 0).unpairLeft, (UniformBoundedFunction.var 0).unpairRight]
  obtain ⟨ψ,hψ,hcomp⟩ := exists_uniform_sigma_function_comp body hbody unpack
  obtain ⟨code,hcode⟩ := exists_universalGraph_compiler (p := 0) ψ hψ
  obtain ⟨δ,hδ,dSpec⟩ := exists_selfApplication_formula.{u}
  let f : Fin 2 → UniformBoundedFunction.{u} 1 := ![code.comp Fin.elim0, .var 0]
  obtain ⟨occ,hocc,eqn⟩ := exists_uniform_sigma_function_comp δ hδ f
  refine ⟨code,occ,hocc,?_⟩
  intro M _ hI q
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let d : M := code.eval Fin.elim0
  have hv : (fun i => (f i).eval ![q]) = ![d,q] := by
    ext i
    fin_cases i
    · change code.eval _ = code.eval _
      apply congrArg (fun v : Fin 0 → M => code.eval v)
      funext j; exact j.elim0
    · rfl
  have fix₁ := (eqn M hI0 ![q]).trans (hv ▸ dSpec M hI0 d q)
  have hvec : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) (mPair d q)) (0 : M) =
      ![mPair d q,0] := by ext j; fin_cases j <;> rfl
  have args : (fun i => (unpack i).eval ![mPair d q,0]) = ![d,q] := by
    ext j; fin_cases j <;> simp [unpack, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
  have g := hcode hI Fin.elim0 (mPair d q) 0
  rw [hvec] at g
  exact ⟨fix₁, g.symm.trans ((hcomp M hI0 _).trans (args ▸ Iff.rfl))⟩

end Pigeonhole_Principle.UniversalSequence
