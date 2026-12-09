module

public import Pigeonhole_Principle.GroundConsistencySearch
public import Pigeonhole_Principle.MacDowellSpecker
public import Pigeonhole_Principle.SeparatorFrames
public import Pigeonhole_Principle.PackedRowTransfer

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundSearch
open ExpArith SeparatorDiagonal
universe u
abbrev oracle (H : UniformBoundedPredicate.{u} 2) (M : Type u) [ExpArith M] : Set M :=
  {x | ∃ z, H.eval ![x,z]}

def StandardSound (R : Constraint.{u}) (H : UniformBoundedPredicate.{u} 2) : Prop :=
  ∀ (M : Type u) [ExpArith M], ModelsFirstOrderPA M → ∀ (e list : M),
    (∀ q, SelfApplication e q ↔ (unpack list).Occurs q) →
      ∀ n : ℕ, Consistent R (oracle H M) e list n

def EndComplete (R : Constraint.{u}) (H : UniformBoundedPredicate.{u} 2) : Prop :=
  ∀ (M : Type u) [ExpArith M], ModelsFirstOrderPA M → ∀ (e : M) (t : CodedList M) (k : M),
    (∀ n : ℕ, (n:M) < k) → Consistent R (oracle H M) e (pack t) k →
      ∃ (N : Type u) (arith : ExpArith N), let _ := arith
        ∃ (_ : ModelsFirstOrderPA N) (f : M → N), IsSigmaElementary 1 f ∧ InitialImage f ∧
          ∀ q, SelfApplication (f e) q ↔ (t.map f).Occurs q

theorem transfer_all_ranks (R : Constraint.{u}) (H : UniformBoundedPredicate.{u} 2)
    {M N : Type u} [ExpArith M] [ExpArith N] (hM : ModelsFirstOrderPA M)
    (hN : ModelsFirstOrderPA N) {f : M → N} (full : IsFirstOrderElementary f) (e s : M)
    (allRanks : ∀ k, Consistent R (oracle H M) e s k) :
    ∀ k, Consistent R (oracle H N) (f e) (f s) k := by
  obtain ⟨δ,_,hδ⟩ := exists_sigmaTwo_oracle_formula H (noAssignment R)
  let φ : FOFormula 2 := δ.not.all.all
  have corr {K : Type u} [ExpArith K] (hK : ModelsFirstOrderPA K) (x y : K) :
      FOHolds φ ![x,y] ↔ ∀ k, Consistent R (oracle H K) x y k := by
    change (∀ k b : K, ¬ FOHolds δ (Fin.snoc (Fin.snoc ![x,y] k) b)) ↔ _
    apply forall_congr'; intro k
    apply forall_congr'; intro b
    have evec : Fin.snoc (Fin.snoc ![x,y] k) b = ![x,y,k,b] := by ext i; fin_cases i <;> rfl
    rw [evec,hδ (hK.isSigma 1)]
    change (¬∀ a < exp2 b, ¬ R.eval (oracle H K) (Fin.snoc ![x,y,k,b] a)) ↔ _
    simp only [not_forall,exists_prop,not_not]
    apply exists_congr
    intro a
    have ev : Fin.snoc ![x,y,k,b] a = ![x,y,k,b,a] := by ext j; fin_cases j <;> rfl
    rw [ev]
  apply (corr hN _ _).mp
  have trans := (full φ ![e,s]).mp ((corr hM e s).mpr allRanks)
  have eqn : f ∘ ![e,s] = ![f e,f s] := by ext i; fin_cases i <;> rfl
  rwa [eqn] at trans

theorem universal_sequence_of_ground (R : Constraint.{u}) (H : UniformBoundedPredicate.{u} 2)
    (sound : StandardSound R H) (complete : EndComplete R H) :
    ∃ occ : FOFormula 1, occ.IsSigma 2 ∧ UniversalSequenceProperty.{u} occ := by
  obtain ⟨code,occ,hocc,fixed⟩ := (search R).exists_self_referential_occurrence H
  refine ⟨occ,hocc,?_⟩
  intro M _ hM
  let e := code.eval (Fin.elim0 : Fin 0 → M)
  obtain ⟨s,hs,branch⟩ := exists_consistent_extensions R H hM e
  have truth (q : M) : SelfApplication e q ↔ s.Occurs q :=
    (fixed M (hM.isSigma 1) q).2.trans (hs q)
  refine ⟨s,fun q ↦ (fixed M (hM.isSigma 1) q).1.trans (truth q),?_⟩
  intro t ht
  have finish {N : Type u} [ExpArith N] (hN : ModelsFirstOrderPA N) (g : M → N)
      (hg : IsSigmaElementary 1 g) (endg : InitialImage g)
      (h : ∀ q, SelfApplication (g e) q ↔ (t.map g).Occurs q) :
      ∃ (K : Type u) (arith : ExpArith K), let _ := arith
        ∃ (_ : ModelsFirstOrderPA K) (j : M → K), IsSigmaElementary 1 j ∧ InitialImage j ∧
          ∀ q, FOHolds occ ![q] ↔ (t.map j).Occurs q := by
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
    have con := transfer_all_ranks R H hM pa full e (pack t) (allRanks t) c
    obtain ⟨N,alg',hN⟩ := complete P pa (f e) (t.map f) c nonstd (eqPack ▸ con)
    let _ : ExpArith N := alg'
    obtain ⟨pa',g,hg,endg,hq⟩ := hN
    exact finish pa' (g ∘ f) (hg.comp (full.sigma 1)) (endg.comp endf (fun x y ↦ (hg.le_iff x y).mpr)) hq
  · have self (q : M) : SelfApplication e q ↔ (unpack (listOf last)).Occurs q := by
      rw [← output_eq_unpack,← hout]; exact truth q
    have high (n : ℕ) : (n : M) < fragmentRank last := by
      by_contra! below
      obtain ⟨i,eqi⟩ := exists_fin_cast_of_lt_natCast (n+1)
        (lt_of_le_of_lt below (by simp))
      obtain ⟨a,ha,sat⟩ := sound M hM e (listOf last) self i.val (boundOf last)
      apply (first_iff R (oracle H M) e last).mp refute a ha
      simpa [eqi] using sat
    let k := subM (fragmentRank last) 1
    have eqn : k+1 = fragmentRank last := subM_add_cancel (by simpa using (high 1).le)
    have hk : k < fragmentRank last := eqn ▸ ExpArith.lt_add_one k
    have hn (n : ℕ) : (n:M) < k := by
      have h := high (n+1)
      rw [Nat.cast_add,Nat.cast_one,← eqn] at h
      exact (add_lt_add_iff_right 1).mp h
    obtain ⟨N,alg,hN⟩ := complete M hM e t k hn (lower t ht k hk)
    let _ : ExpArith N := alg
    obtain ⟨pa,f,hf,endf,hq⟩ := hN
    exact finish pa f hf endf hq

end Pigeonhole_Principle.UniversalSequence.GroundSearch
