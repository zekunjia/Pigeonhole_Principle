module

public import Pigeonhole_Principle.GroundConstraint
public import Pigeonhole_Principle.GroundAuxFormulaSound
public import Pigeonhole_Principle.GroundAuxTermSound
public import Pigeonhole_Principle.GroundAuxDefinability
public import Pigeonhole_Principle.GroundLocalSemantics
public import Pigeonhole_Principle.GroundFixedReflection
public import Pigeonhole_Principle.GroundSourceDefinability

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch

open ExpArith Ground GroundAux GroundFixed

universe u

theorem standardSound (δ : FOFormula 2)
    (prescription : ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (e list : M), FOHolds δ ![e,list] ↔ ∀ q, SelfApplication e q ↔ (unpack list).Occurs q) :
    StandardSound (constraint δ) signedJumpMatrix.{u} := by
  intro M _ hPA e list matching n
  let K := max n (fixedBound.{u} δ)
  obtain ⟨D⟩ := exists_fragment hPA K GroundCode.decode
  let Y := source D.assignment n
  have base : SameAtoms D.assignment Y :=
    fun s t => ⟨(source_zero hPA.isSigma0 _ n s t).symm,(source_one hPA.isSigma0 _ n s t).symm⟩
  have fixed := (satisfies_in_fragment hPA D δ (le_max_right ..) e list
    ((prescription hPA.isSigma0 _ _).mpr matching)).transfer base
  have stat : Static.Facts Y := by
    apply Static.facts_of_interpretation Y D.val D.interpret _ _ D.evaluation.numeral D.evaluation.application
      D.add D.mul (fun a => D.exp a 0)
    · intro s t
      exact (base s t).1.symm.trans ((D.atom_mem ..).trans (by simp [Fragment.relation]))
    · intro s t
      exact (base s t).2.symm.trans ((D.atom_mem ..).trans (by simp [Fragment.relation]))
  have tr := source_term_rules hPA.isSigma0 D.assignment n
  have fr := fragment_formula_rules hPA D n (le_max_left ..)
  have dyn : Rules (n:M) Y :=
    ⟨tr.var,tr.zero,tr.one,tr.add,tr.mul,tr.exp,fr.bot,fr.equ,fr.ord,fr.imp,fr.all,fr.inst,fr.ind⟩
  have hd := source_definable hPA.isSigma0 D.assignment_definable n
  intro b
  obtain ⟨a,ha,agree⟩ := prefix_of_definable hPA Y hd b
  refine ⟨a,ha,(constraint_iff ..).mpr ⟨Static.check_of_agreement b a Y stat agree,
    check_of_laws hPA.isSigma0 ((rules_iff _ _).mpr dyn) agree,fixed.check_prefix n b a agree⟩⟩

end Pigeonhole_Principle.UniversalSequence.GroundSearch
