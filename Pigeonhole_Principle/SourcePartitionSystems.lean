module

public import Pigeonhole_Principle.SourcePartitionFormulas
public import Pigeonhole_Principle.PartitionSystems

@[expose] public section

namespace Pigeonhole_Principle.SourcePartition

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

def domainFormula : FOFormula 2 :=
  .bdExLt (.var 0) (.bdExLt (.var 0)
    (.and (.lt (.var 2) (.var 3))
      (mPairEqFormula (.var 2) (.var 3) (.var 1))))

theorem domainFormula_bounded : domainFormula.IsSigma0 :=
  .bdExLt _ (.bdExLt _ (.and (.lt _ _) (isSigma0_mPairEqFormula _ _ _)))

theorem domainFormula_iff (hI0 : ModelsISigma 0 M ∅) (s x : M) :
    FOHolds domainFormula ![s, x] ↔ PairDomain s x := by
  simp only [FOHolds, domainFormula, L2Formula.holds_bdExLt,
    L2Formula.holds_and, L2Formula.holds_lt, holds_mPairEqFormula_iff hI0,
    L2Term.eval_var, Matrix.cons_val_zero]
  constructor
  · rintro ⟨u, _, v, hv, huv, hpair⟩
    exact ⟨u, v, huv, hv, hpair⟩
  · rintro ⟨u, v, huv, hv, hpair⟩
    exact ⟨u, lt_trans huv hv, v, hv, huv, hpair⟩

theorem exists_domainCode (hI0 : ModelsISigma 0 M ∅) (s : M) :
    ∃ C < exp2 (pairIndexBound s), ∀ x < pairIndexBound s,
      bitM C x = 1 ↔ PairDomain s x := by
  obtain ⟨C, hC, hCs⟩ := exists_bitmask_of_sigma0 hI0 domainFormula
    domainFormula_bounded ![s] (emptySetAssignment M) (fun j ↦ j.elim0)
    (pairIndexBound s)
  refine ⟨C, hC, fun x hx ↦ (hCs x hx).trans ?_⟩
  simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using
    domainFormula_iff hI0 s x

noncomputable def system {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d : M) : WitnessSystem n M where
  parameters := 2
  formula := formula.{u} γ hγ
  isPi := formula_isPi γ hγ
  values := ![s, d]
  bound := pairIndexBound s
  code := (exists_domainCode hI0 s).choose
  code_lt := (exists_domainCode hI0 s).choose_spec.1

theorem system_rel_iff {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d x z : M) :
    (system γ hγ hI0 s d).Rel x z ↔ RawWitness γ s d x z := by
  change FOHolds (formula γ hγ) (Fin.snoc (Fin.snoc ![s, d] x) z) ↔ _
  simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using
    formula_iff γ hγ hI0 s d x z

theorem system_rel_pair_iff {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d u v j y w : M) :
    (system γ hγ hI0 s d).Rel (mPair u v) (mPair j (mPair y w)) ↔
      u < v ∧ v < s ∧ j < exp2 s ∧ y < d ∧
        FOHolds γ ![d, j, y, w] ∧ bitM j u ≠ bitM j v :=
  (system_rel_iff γ hγ hI0 s d _ _).trans (rawWitness_pair hI0 γ s d u v j y w)

theorem system_mem_iff {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d x : M) :
    (system γ hγ hI0 s d).Mem x ↔ PairDomain s x := by
  change (x < pairIndexBound s ∧ bitM (exists_domainCode hI0 s).choose x = 1) ↔ _
  constructor
  · rintro ⟨hx, hbit⟩
    exact ((exists_domainCode hI0 s).choose_spec.2 x hx).mp hbit
  · intro hx
    have hbound := pairDomain_lt_bound hI0 hx
    exact ⟨hbound, ((exists_domainCode hI0 s).choose_spec.2 x hbound).mpr hx⟩

theorem rawWitness_unordered_iff (hI0 : ModelsISigma 0 M ∅)
    (γ : FOFormula 4) (s d z : M) {u v : M} (hu : u < s) (hv : v < s) :
    RawWitness γ s d (unorderedPair u v) z ↔
      mUnpair1 z < exp2 s ∧ DecodedGraph γ d (mUnpair1 z) z ∧
        bitM (mUnpair1 z) u ≠ bitM (mUnpair1 z) v := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · simp only [unorderedPair_of_le huv.le, RawWitness, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, huv, hv, true_and, DecodedGraph, and_assoc]
  · simp only [unorderedPair_of_le le_rfl, RawWitness, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, lt_self_iff_false, ne_eq, not_true_eq_false,
      and_false]
  · rw [unorderedPair_comm]
    simp only [unorderedPair_of_le hvu.le, RawWitness, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, hvu, hu, true_and, DecodedGraph, ne_comm, and_assoc]

theorem cutoff_iff {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d B : M) {u v : M} (hu : u < s) (hv : v < s) :
    (system γ hγ hI0 s d).Cutoff B u v ↔
      ∀ j : M, Verified γ s d B j → bitM j u = bitM j v := by
  rw [WitnessSystem.cutoff_iff]
  constructor
  · rintro (rfl | hno) j hj
    · rfl
    · by_contra hbit
      obtain ⟨hjbound, z, hz, hgraph⟩ := hj
      have hjz := hgraph.1
      apply hno
      refine ⟨z, hz, (system_rel_iff γ hγ hI0 s d _ _).mpr
        ((rawWitness_unordered_iff hI0 γ s d z hu hv).mpr ?_)⟩
      simpa only [hjz] using And.intro hjbound (And.intro hgraph hbit)
  · intro h
    right
    rintro ⟨z, hz, hrel⟩
    obtain ⟨hjbound, hgraph, hbit⟩ := (rawWitness_unordered_iff hI0 γ s d z hu hv).mp
      ((system_rel_iff γ hγ hI0 s d _ _).mp hrel)
    exact hbit (h _ ⟨hjbound, z, hz, hgraph⟩)

noncomputable def partition {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d : M) (hs : 2 ≤ s) : PartitionSystem n M where
  system := system γ hγ hI0 s d
  size := s
  two_le_size := hs
  domain_iff := system_mem_iff γ hγ hI0 s d
  cutoff_trans := by
    intro B u v w hu hv hw huv hvw
    apply (cutoff_iff γ hγ hI0 s d B hu hw).mpr
    intro j hj
    exact ((cutoff_iff γ hγ hI0 s d B hu hv).mp huv j hj).trans
      ((cutoff_iff γ hγ hI0 s d B hv hw).mp hvw j hj)

theorem system_total {n : ℕ} (γ : FOFormula 4) (hγ : γ.IsPi n)
    (hI0 : ModelsISigma 0 M ∅) (s d : M)
    (hG : GroundInjection.IsInjectionInto (GroundInjection.MatrixGraph γ d) d) :
    (system γ hγ hI0 s d).Total := by
  intro x hx
  obtain ⟨u, v, huv, hv, rfl⟩ := (system_mem_iff γ hγ hI0 s d x).mp hx
  obtain ⟨j, hj, hjs⟩ := ((Delta0Function.var 0).eq (.const u)).exists_bitmask hI0 s
  obtain ⟨y, hy⟩ := hG.1 j
  have hyd := hG.2.1 j y hy
  obtain ⟨w, hw⟩ := hy
  refine ⟨mPair j (mPair y w), (system_rel_pair_iff γ hγ hI0 s d u v j y w).mpr
    ⟨huv, hv, hj, hyd, hw, ?_⟩⟩
  have hju : bitM j u = 1 := (hjs u (lt_trans huv hv)).mpr rfl
  intro heq
  exact (ne_of_lt huv).symm ((hjs v hv).mp (heq ▸ hju))

end Pigeonhole_Principle.SourcePartition
