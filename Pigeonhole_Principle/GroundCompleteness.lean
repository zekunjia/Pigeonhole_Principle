module

public import Pigeonhole_Principle.GroundConstraint
public import Pigeonhole_Principle.GroundLocalRealization
public import Pigeonhole_Principle.GroundLocalSemantics
public import Pigeonhole_Principle.GroundCompactness

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch

open ExpArith Ground SeparatorDiagonal

universe u
variable {M : Type u} [ExpArith M]

private theorem signed_iff_oracle (hI0 : ModelsISigma 0 M ∅) (q : M) :
    FOHolds signedJumpFormula.{u} ![q] ↔ q ∈ oracle signedJumpMatrix M := by
  change signedJumpMatrix.formula.ex.Holds _ _ ↔ ∃ t, signedJumpMatrix.eval ![q,t]
  rw [L2Formula.holds_ex]
  apply exists_congr; intro t
  have eqv : Fin.snoc ![q] t = ![q,t] := by ext i; fin_cases i <;> rfl
  exact eqv ▸ signedJumpMatrix.holds_iff hI0 _

private theorem fiber_definable (hPA : ModelsFirstOrderPA M) (δ : FOFormula 2) (e list k : M) :
    FirstOrderDefinable (fun v : Fin 2 → M =>
      (constraint δ).eval (oracle signedJumpMatrix M) ![e,list,k,v 0,v 1]) := by
  obtain ⟨φ,_,spec⟩ := exists_sigmaTwo_oracle_formula signedJumpMatrix (constraint δ)
  let f : Fin 5 → (Fin 2 → M) → M := ![fun _ => e,fun _ => list,fun _ => k,fun v => v 0,fun v => v 1]
  have hf (i : Fin 5) : FirstOrderFunction (f i) := by
    fin_cases i <;> first | exact .const _ | exact .var _
  apply (((FirstOrderDefinable.of_formula φ).congr (spec (hPA.isSigma 1))).comp f hf).congr
  intro v
  have h : (fun i => f i v) = ![e,list,k,v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [h]

theorem endComplete (δ : FOFormula 2)
    (prescribe : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (e list : M), FOHolds δ ![e,list] ↔ ∀ q, SelfApplication e q ↔ (unpack list).Occurs q) :
    EndComplete (constraint δ) signedJumpMatrix.{u} := by
  intro M _ pa e t k high con
  let Z := oracle signedJumpMatrix M
  let list := pack t
  let R := fun b a : M => (constraint δ).eval Z ![e,list,k,b,a]
  obtain ⟨X,hX,approx⟩ := exists_definable_assignment pa R (fiber_definable pa δ e list k) con
  have sf : Static.Facts X := by
    apply Static.facts_of_approximations
    intro n B
    obtain ⟨b,a,hB,_,_,test,h⟩ := approx n B
    exact ⟨b,a,hB,((constraint_iff δ Z e list k b a).mp test).1,h⟩
  have localL : GroundAux.Laws k X := by
    apply GroundAux.laws_of_checks pa.isSigma0
    intro n B
    obtain ⟨b,a,hB,hn,_,test,h⟩ := approx n B
    exact ⟨b,a,hB,hn,((constraint_iff δ Z e list k b a).mp test).2.1,h⟩
  have fixed : GroundFixed.Satisfies δ Z X e list := by
    apply GroundFixed.satisfies_of_approximations (k := k)
    intro n B
    obtain ⟨b,a,hB,hn,_,test,h⟩ := approx n B
    exact ⟨b,a,hB,hn,((constraint_iff δ Z e list k b a).mp test).2.2,h⟩
  have dyn := ((GroundAux.rules_iff k X).mp localL).required pa.isSigma0 high
  let counter : Counter M := canonicalCounter GroundCode.formulaKey
  let pred : Counter M := inductionPredecessor GroundCode.formulaKey
  have coh := sf.coherent counter dyn.instantiate
  have param : lit ∘ ![e,list] = ![lit e,lit list] := by ext i; fin_cases i <;> rfl
  obtain ⟨N,arith,extension⟩ := coh.exists_end_extension_of_ground_assignment pa hX sf.numeral
    fixed.laws pred dyn.predecessor (fun q => (signed_iff_oracle pa.isSigma0 q).trans (fixed.signed q))
    δ ![e,list] (param ▸ fixed.target)
  let _ : ExpArith N := arith
  obtain ⟨f,paN,elem,endf,target⟩ := extension
  have vmap : f ∘ ![e,list] = ![f e,f list] := by ext i; fin_cases i <;> rfl
  have packMap : f list = pack (t.map f) := by
    simp only [list,pack,CodedList.map,elem.map_mPair pa.isSigma0 paN.isSigma0]
  have code := (prescribe paN.isSigma0 _ _).mp (vmap ▸ target)
  rw [packMap,unpack_pack paN.isSigma0] at code
  exact ⟨N,arith,paN,f,elem,endf,code⟩

end Pigeonhole_Principle.UniversalSequence.GroundSearch
