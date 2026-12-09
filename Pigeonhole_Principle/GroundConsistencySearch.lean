module

public import Pigeonhole_Principle.FiniteOccurrenceSearch
public import Pigeonhole_Principle.SignedJumpDiagram

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch

open ExpArith SeparatorDiagonal

universe u
variable {M : Type u} [ExpArith M]

noncomputable def pack (t : CodedList M) : M := mPair t.len (mPair t.width t.data)

noncomputable def unpack (c : M) : CodedList M :=
  ⟨mUnpair1 c,mUnpair1 (mUnpair2 c),mUnpair2 (mUnpair2 c)⟩

theorem unpack_pack (hI0 : ModelsISigma 0 M ∅) (t : CodedList M) : unpack (pack t) = t := by
  simp [unpack, pack, mUnpair1_mPair hI0,mUnpair2_mPair hI0]

noncomputable def listOf (s : M) : M := mUnpair1 (mUnpair2 s)
noncomputable def boundOf (s : M) : M := mUnpair2 (mUnpair2 s)

theorem output_eq_unpack (s : M) : output s = unpack (listOf s) := rfl

noncomputable def state (k list b : M) : M := mPair k (mPair list b)

theorem state_components (hI0 : ModelsISigma 0 M ∅) (k list b : M) :
    fragmentRank (state k list b) = k ∧ listOf (state k list b) = list ∧
    boundOf (state k list b) = b := by
  simp [fragmentRank, listOf, boundOf, state, mUnpair1_mPair hI0,mUnpair2_mPair hI0]

noncomputable def listMember : UniformBoundedPredicate.{u} 2 :=
  (UniformBoundedPredicate.eq (UniformBoundedFunction.seq
    (UniformBoundedFunction.var 0).unpairRight.unpairLeft
    (UniformBoundedFunction.var 0).unpairRight.unpairRight (.var 2))
    (.var 1)).exBound (UniformBoundedFunction.var 0).unpairLeft

theorem listMember_iff (l q : M) : listMember.eval ![l,q] ↔ (unpack l).Occurs q := by
  rw [listMember,UniformBoundedPredicate.eval_exBound]
  rfl

theorem exists_prescription :
    ∃ φ : FOFormula 2, ∀ {M : Type u} [ExpArith M] (_hI0 : ModelsISigma 0 M ∅)
      (e list : M), FOHolds φ ![e,list] ↔ ∀ q, SelfApplication e q ↔ (unpack list).Occurs q := by
  obtain ⟨δ,_,hδ⟩ := exists_selfApplication_formula.{u}
  let p : FOFormula 3 := δ.renameVars ![0,2]
  let l : FOFormula 3 := listMember.{u}.formula.renameVars ![1,2]
  refine ⟨(p.iff l).all,?_⟩
  intro M _ hI0 e list
  change ((p.iff l).all).Holds ![e,list] (emptySetAssignment M) ↔ _
  rw [L2Formula.holds_all]
  apply forall_congr'
  intro q
  simp only [L2Formula.holds_iff, p,l,L2Formula.holds_renameVars]
  have he : (Fin.snoc ![e,list] q) ∘ (![0,2] : Fin 2 → Fin 3) = ![e,q] := by ext i; fin_cases i <;> rfl
  have hl : (Fin.snoc ![e,list] q) ∘ (![1,2] : Fin 2 → Fin 3) = ![list,q] := by ext i; fin_cases i <;> rfl
  rw [he,hl]
  exact iff_congr (hδ M hI0 e q) ((listMember.holds_iff hI0 _).trans (listMember_iff list q))

abbrev Constraint := UniformOraclePredicate.{u} 5

noncomputable def noAssignment (R : Constraint.{u}) : UniformOraclePredicate.{u} 4 :=
  R.not.allBound (UniformBoundedFunction.var 3).exp2

noncomputable def candidate (R : Constraint.{u}) : UniformOraclePredicate.{u} 2 :=
  (noAssignment R).comp ![.var 0,(UniformBoundedFunction.var 1).unpairRight.unpairLeft,
    (UniformBoundedFunction.var 1).unpairLeft,(UniformBoundedFunction.var 1).unpairRight.unpairRight]

noncomputable def search (R : Constraint.{u}) : ProofSearch.{u} :=
  ⟨candidate R,(candidate R).comp ![.var 0,.var 2]⟩

theorem first_iff (R : Constraint.{u}) (Z : Set M) (e s : M) :
    (search R).first.eval Z ![e,s] ↔
      ∀ a < exp2 (boundOf s), ¬R.eval Z ![e,listOf s,fragmentRank s,boundOf s,a] := by
  change (∀ a < _, ¬R.eval Z _) ↔ _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  apply not_congr
  apply iff_of_eq
  apply congrArg (R.eval Z)
  ext i; fin_cases i <;> rfl

theorem more_iff_first (R : Constraint.{u}) (Z : Set M) (e old s : M) :
    (search R).more.eval Z ![e,old,s] ↔ (search R).first.eval Z ![e,s] := by
  change (candidate R).eval Z _ ↔ (candidate R).eval Z _
  apply iff_of_eq
  apply congrArg ((candidate R).eval Z)
  ext i; fin_cases i <;> rfl

def Consistent (R : Constraint.{u}) (Z : Set M) (e list k : M) : Prop :=
  ∀ b, ∃ a < exp2 b, R.eval Z ![e,list,k,b,a]

private theorem consistent_of_no_first (hI0 : ModelsISigma 0 M ∅)
    {R : Constraint.{u}} {Z : Set M} {e : M}
    (noFirst : ∀ s, ¬(search R).first.eval Z ![e,s]) (list k : M) : Consistent R Z e list k := by
  intro b
  by_contra! impossible
  apply noFirst (state k list b)
  apply (first_iff ..).mpr
  obtain ⟨hk,hl,hb⟩ := state_components hI0 k list b
  simpa [hk,hl,hb] using impossible

private theorem consistent_of_exhaustion (hI0 : ModelsISigma 0 M ∅)
    {R : Constraint.{u}} {Z : Set M} {e last : M}
    (stop : ∀ y, fragmentRank y < fragmentRank last → ¬(search R).Candidate Z e last y)
    (t : CodedList M) (extend : (output last).Prefix t)
    (k : M) (below : k < fragmentRank last) : Consistent R Z e (pack t) k := by
  intro b
  let s := state k (pack t) b
  obtain ⟨hk,hl,hb⟩ := state_components hI0 k (pack t) b
  have hout : output s = t := (output_eq_unpack s).trans (hl ▸ unpack_pack hI0 t)
  by_contra! impossible
  apply stop s (hk ▸ below)
  refine ⟨hout ▸ extend,(more_iff_first R Z e last s).mpr ((first_iff ..).mpr ?_)⟩
  simpa [s,hk,hl,hb] using impossible

theorem exists_consistent_extensions (R : Constraint.{u}) (H : UniformBoundedPredicate.{u} 2)
    (hPA : ModelsFirstOrderPA M) (e : M) :
    let Z : Set M := {x | ∃ z, H.eval ![x,z]}
    ∃ out : CodedList M, (∀ q, (search R).Occurs Z e q ↔ out.Occurs q) ∧
      ((out.len = 0 ∧ ∀ (t : CodedList M) (k : M), Consistent R Z e (pack t) k) ∨
       ∃ last, out = output last ∧ (search R).first.eval Z ![e,last] ∧
         ∀ (t : CodedList M), out.Prefix t → ∀ k < fragmentRank last,
           Consistent R Z e (pack t) k) := by
  let Z : Set M := {x | ∃ z, H.eval ![x,z]}
  obtain ⟨out,hout,none | ⟨n,w,s,starts,run,hout',stop⟩⟩ :=
    (search R).exists_coded_outcome H hPA e
  · exact ⟨out,hout,.inl ⟨none.1,fun t k => consistent_of_no_first hPA.isSigma0 none.2 _ k⟩⟩
  · have selected : (search R).first.eval Z ![e,seqAt w s n] := by
      by_cases hn : n = 0
      · simpa [hn] using starts.1
      · let j := subM n 1
        have hj : j+1 = n := subM_add_cancel (by simpa using add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm hn)))
        obtain ⟨_,_,check⟩ := (run.2 j (hj ▸ ExpArith.lt_add_one j)).1
        exact hj ▸ (more_iff_first R Z e _ _).mp check
    refine ⟨out,hout,.inr ⟨_,hout',selected,fun t hp k hk => ?_⟩⟩
    exact consistent_of_exhaustion hPA.isSigma0 stop t (hout' ▸ hp) k hk

end Pigeonhole_Principle.UniversalSequence.GroundSearch
