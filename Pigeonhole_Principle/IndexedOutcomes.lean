module

public import Pigeonhole_Principle.GroundStandardSound
public import Pigeonhole_Principle.GroundCompleteness

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered

open ExpArith SeparatorDiagonal

universe u
variable {M : Type u} [ExpArith M]

noncomputable def indexTest : UniformBoundedPredicate.{u} 1 :=
  ((UniformBoundedPredicate.eq
    ((UniformBoundedFunction.seq (UniformBoundedFunction.var 0).unpairRight.unpairLeft
      (UniformBoundedFunction.var 0).unpairRight.unpairRight (.var 1)).unpairLeft) (.var 1))).allBound
      (UniformBoundedFunction.var 0).unpairLeft

theorem indexTest_iff (c : M) : indexTest.eval ![c] ↔
    ∀ i < (unpack c).len, mUnpair1 (seqAt (unpack c).width (unpack c).data i) = i := by
  rw [indexTest,UniformBoundedPredicate.eval_allBound]; rfl

noncomputable def guarded (R : Constraint.{u}) : Constraint.{u} :=
  (UniformOraclePredicate.arithmetic (indexTest.comp ![.var 1])).imp R

private theorem guarded_iff (R : Constraint.{u}) (Z : Set M) (e c k b a : M) :
    (guarded R).eval Z ![e,c,k,b,a] ↔ (indexTest.eval ![c] → R.eval Z ![e,c,k,b,a]) := by
  rfl

private theorem selected (R : Constraint.{u}) (Z : Set M) {e s : M}
    (h : (search (guarded R)).first.eval Z ![e,s]) :
    indexTest.eval ![listOf s] ∧ (search R).first.eval Z ![e,s] := by
  have no := (first_iff ..).mp h
  have ok : indexTest.eval ![listOf s] := by
    by_contra bad
    exact no 0 (exp2_pos _) ((guarded_iff ..).mpr fun hh ↦ (bad hh).elim)
  exact ⟨ok,(first_iff ..).mpr (fun a ha sat ↦ no a ha ((guarded_iff ..).mpr fun _ ↦ sat))⟩

private theorem unguard {R : Constraint.{u}} {Z : Set M} {e list k : M}
    (ok : indexTest.eval ![list]) (h : Consistent (guarded R) Z e list k) :
    Consistent R Z e list k := by
  intro b
  obtain ⟨a,ha,y⟩ := h b
  exact ⟨a,ha,(guarded_iff ..).mp y ok⟩

theorem exists_indexed_outcome :
    ∃ φ : FOFormula 1, φ.IsSigma 2 ∧ ∀ (M : Type u) [ExpArith M] (_hM : ModelsFirstOrderPA M),
      ∃ s : CodedList M, indexTest.eval ![pack s] ∧ (∀ q, FOHolds φ ![q] ↔ s.Occurs q) ∧
        ∀ t : CodedList M, s.Prefix t → indexTest.eval ![pack t] →
          ∃ (N : Type u) (alg : ExpArith N), let _ := alg
            ∃ (_ : ModelsFirstOrderPA N) (g : M → N), IsSigmaElementary 1 g ∧ InitialImage g ∧
              ∀ q, FOHolds φ ![q] ↔ (t.map g).Occurs q := by
  obtain ⟨δ,hδ⟩ := exists_prescription.{u}
  let R := constraint.{u} δ
  let H := signedJumpMatrix.{u}
  have sound : StandardSound R H := standardSound δ hδ
  have complete : EndComplete R H := endComplete δ hδ
  obtain ⟨code,φ,hφ,fixed⟩ := (search (guarded R)).exists_self_referential_occurrence H
  refine ⟨φ,hφ,?_⟩
  intro M _ hM
  let e := code.eval (Fin.elim0 : Fin 0 → M)
  obtain ⟨s,hs,branch⟩ := exists_consistent_extensions (guarded R) H hM e
  have truth (q : M) : SelfApplication e q ↔ s.Occurs q := (fixed M (hM.isSigma 1) q).2.trans (hs q)
  have ok : indexTest.eval ![pack s] := by
    rw [indexTest_iff,unpack_pack hM.isSigma0]
    rcases branch with ⟨empty,_⟩ | ⟨last,hout,refute,_⟩
    · intro i hi; rw [empty] at hi; exact (not_lt_of_ge zero_le hi).elim
    · rw [hout,output_eq_unpack]
      exact (indexTest_iff _).mp (selected R (oracle H M) refute).1
  refine ⟨s,ok,fun q ↦ (fixed M (hM.isSigma 1) q).1.trans (truth q),?_⟩
  intro t ht good
  have finish {N : Type u} [ExpArith N] (hN : ModelsFirstOrderPA N) (g : M → N)
      (hg : IsSigmaElementary 1 g) (endg : InitialImage g)
      (h : ∀ q, SelfApplication (g e) q ↔ (t.map g).Occurs q) :
      ∃ (K : Type u) (alg : ExpArith K), let _ := alg
        ∃ (_ : ModelsFirstOrderPA K) (j : M → K), IsSigmaElementary 1 j ∧ InitialImage j ∧
          ∀ q, FOHolds φ ![q] ↔ (t.map j).Occurs q := by
    have eqIndex : g e = code.eval (Fin.elim0 : Fin 0 → N) :=
      (hg.map_uniformBoundedFunction hM.isSigma0 hN.isSigma0 code Fin.elim0).trans
        (congrArg code.eval (Subsingleton.elim _ _))
    exact ⟨N,inferInstance,hN,g,hg,endg,fun q ↦ (fixed N (hN.isSigma 1) q).1.trans (eqIndex ▸ h q)⟩
  rcases branch with ⟨_,allRanks⟩ | ⟨last,hout,refute,lower⟩
  · obtain ⟨P,alg,hP⟩ := MacDowellSpecker.exists_proper_elementary_end_extension hM
    let _ : ExpArith P := alg
    obtain ⟨pa,f,c,full,endf,above,_⟩ := hP
    have f0 : IsSigmaElementary 0 f := full.sigma 0
    have nonstd (n : ℕ) : (n : P) < c := (f0.map_natCast n) ▸ above (n:M)
    have eqPack : f (pack t) = pack (t.map f) := by
      simp only [pack,CodedList.map,f0.map_mPair hM.isSigma0 pa.isSigma0]
    have con := transfer_all_ranks R H hM pa full e (pack t) (fun k ↦ unguard good (allRanks t k)) c
    obtain ⟨N,alg',hn⟩ := complete P pa (f e) (t.map f) c nonstd (eqPack ▸ con)
    let _ : ExpArith N := alg'
    obtain ⟨pa',g,hg,endg,hq⟩ := hn
    exact finish pa' (g ∘ f) (hg.comp (full.sigma 1)) (endg.comp endf (fun x y ↦ (hg.le_iff x y).mpr)) hq
  · have self (q : M) : SelfApplication e q ↔ (unpack (listOf last)).Occurs q := by
      rw [← output_eq_unpack,← hout]; exact truth q
    have high (n : ℕ) : (n : M) < fragmentRank last := by
      by_contra! below
      obtain ⟨i,eqi⟩ := exists_fin_cast_of_lt_natCast (n+1) (lt_of_le_of_lt below (by simp))
      obtain ⟨a,ha,sat⟩ := sound M hM e (listOf last) self i.val (boundOf last)
      apply (first_iff R (oracle H M) e last).mp (selected R (oracle H M) refute).2 a ha
      simpa [eqi] using sat
    let k := subM (fragmentRank last) 1
    have eqn : k+1 = fragmentRank last := subM_add_cancel (by simpa using (high 1).le)
    have hk : k < fragmentRank last := eqn ▸ ExpArith.lt_add_one k
    have hn (n : ℕ) : (n:M) < k := by
      have h := high (n+1)
      rw [Nat.cast_add,Nat.cast_one,← eqn] at h
      exact (add_lt_add_iff_right 1).mp h
    obtain ⟨N,alg,hN⟩ := complete M hM e t k hn (unguard good (lower t ht k hk))
    let _ : ExpArith N := alg
    obtain ⟨pa,f,hf,endf,hq⟩ := hN
    exact finish pa f hf endf hq

end Pigeonhole_Principle.UniversalSequence.GroundSearch.Ordered
