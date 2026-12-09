module

public import Pigeonhole_Principle.SignedJumpDiagram
public import Pigeonhole_Principle.InitialArithmetic
public import Pigeonhole_Principle.PackedRowTransfer
public import Pigeonhole_Principle.OracleMultitapeSigmaCompiler
public import Pigeonhole_Principle.PredicateSubstitution
public import Pigeonhole_Principle.FullArithmeticDefinability

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.OrderedMachine

open ExpArith
universe u
variable {M : Type u} [ExpArith M]

def haltingOracle (M : Type u) [ExpArith M] : Set M := {q | FOHolds signedJumpFormula.{u} ![q]}

theorem mem_haltingOracle (h0 : ModelsISigma 0 M ∅) (q : M) :
    q ∈ haltingOracle M ↔ OracleProgram.Computes ∅ q 0 0 := signedJumpFormula_iff h0 q

theorem haltingOracle_induction (hPA : ModelsFirstOrderPA M) (n : ℕ) :
    ModelsOracleISigma n M (haltingOracle M) := by
  intro p k φ _ v S hS
  let ψ : FOFormula (p+1) := HalfMeasureTrees.insertPred (fun _ : Fin k ↦ signedJumpFormula.{u}) φ Fin.elim0 id
  have spec (w : Fin (p+1) → M) : FOHolds ψ w ↔ φ.Holds w S := by
    apply (HalfMeasureTrees.holds_insertPred ..).trans
    apply φ.holds_congr (fun _ ↦ rfl)
    intro j
    have z : S j = haltingOracle M := Set.mem_singleton_iff.mp (hS j)
    rw [z]
    ext x
    change FOHolds signedJumpFormula _ ↔ FOHolds signedJumpFormula ![x]
    apply iff_of_eq
    apply congrArg (fun t : Fin 1 → M ↦ FOHolds signedJumpFormula.{u} t)
    ext a; fin_cases a; rfl
  intro hz hs t
  exact (spec _).mp (hPA ψ v ((spec _).mpr hz) (fun x hx ↦ (spec _).mpr (hs x ((spec _).mp hx))) t)

theorem compile (φ : FOFormula 1) (hφ : φ.IsSigma 2) :
    ∃ (r : ℕ) (C : UniformBoundedFunction.{u} 0), ∀ {M : Type u} [ExpArith M]
      (_hPA : ModelsFirstOrderPA M)
      (_functional : ∀ i x y : M, FOHolds φ ![mPair i x] → FOHolds φ ![mPair i y] → x=y)
      (i x : M), OracleMultitape.Computes r (haltingOracle M) (C.eval Fin.elim0) i x ↔
        FOHolds φ ![mPair i x] := by
  obtain ⟨η,hη,he⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hφ
  obtain ⟨ψ,hψ,hd⟩ := L2Formula.exists_isSigma_iff_not_of_isPi.{u} hη
  obtain ⟨A,reduce⟩ := exists_signedJump_reduction.{u} hψ
  let K := A.comp (![.pair (.var 1) (.var 2),.var 3] : Fin 2 → UniformBoundedFunction.{u} 4)
  let P := (UniformOraclePredicate.oracleMem K).not
  obtain ⟨r,C,prog⟩ := OracleMultitape.exists_sigma_graph_compiler P
  refine ⟨r,C.comp ![.const 0],?_⟩
  intro M _ hPA functional
  have one (i x w : M) : P.eval (haltingOracle M) ![0,i,x,w] ↔
      FOHolds η (Fin.snoc ![mPair i x] w) := by
    have args : (fun j ↦ ((![.pair (.var 1) (.var 2),.var 3] : Fin 2 →
       UniformBoundedFunction.{u} 4) j).eval ![(0:M),i,x,w]) = Fin.snoc ![mPair i x] w := by
      ext j; fin_cases j <;> rfl
    change ¬ FOHolds signedJumpFormula ![A.eval _] ↔ _
    rw [args,← reduce (hPA.isSigma 1)]
    exact (not_congr (hd M _ (emptySetAssignment M))).trans Classical.not_not
  have sem (i x : M) : (∃ w, P.eval (haltingOracle M) ![0,i,x,w]) ↔ FOHolds φ ![mPair i x] :=
    (exists_congr (one i x)).trans (he M hPA.isSigma0 _ (emptySetAssignment M)).symm
  have same : C.eval (fun j ↦ ((![.const 0] : Fin 1 → UniformBoundedFunction.{u} 0) j).eval
      (Fin.elim0 : Fin 0 → M)) = C.eval ![(0:M)] := by
    apply congrArg C.eval; ext j; fin_cases j; rfl
  intro i x
  change OracleMultitape.Computes r (haltingOracle M) (C.eval _) i x ↔ _
  rw [same,prog (haltingOracle M) (haltingOracle_induction hPA 1) 0
    (fun i x y w z hx hy ↦ functional i x y ((sem ..).mp ⟨w,hx⟩) ((sem ..).mp ⟨z,hy⟩))]
  exact sem i x

end Pigeonhole_Principle.UniversalSequence.OrderedMachine
