module

public import Pigeonhole_Principle.GroundInjection
public import Pigeonhole_Principle.PartitionPairCoding

@[expose] public section

namespace Pigeonhole_Principle.SourcePartition

open ExpArith

variable {M : Type*} [ExpArith M]

def RawWitness (γ : FOFormula 4) (s d x z : M) : Prop :=
  mUnpair1 x < mUnpair2 x ∧ mUnpair2 x < s ∧
    mUnpair1 z < exp2 s ∧ mUnpair1 (mUnpair2 z) < d ∧
    FOHolds γ ![d, mUnpair1 z, mUnpair1 (mUnpair2 z), mUnpair2 (mUnpair2 z)] ∧
    bitM (mUnpair1 z) (mUnpair1 x) ≠ bitM (mUnpair1 z) (mUnpair2 x)

def PairDomain (s x : M) : Prop :=
  ∃ u v : M, u < v ∧ v < s ∧ mPair u v = x

def DecodedGraph (γ : FOFormula 4) (d j z : M) : Prop :=
  mUnpair1 z = j ∧ mUnpair1 (mUnpair2 z) < d ∧
    FOHolds γ ![d, j, mUnpair1 (mUnpair2 z), mUnpair2 (mUnpair2 z)]

def Verified (γ : FOFormula 4) (s d B j : M) : Prop :=
  j < exp2 s ∧ ∃ z < B, DecodedGraph γ d j z

theorem rawWitness_pair (hI0 : ModelsISigma 0 M ∅)
    (γ : FOFormula 4) (s d u v j y w : M) :
    RawWitness γ s d (mPair u v) (mPair j (mPair y w)) ↔
      u < v ∧ v < s ∧ j < exp2 s ∧ y < d ∧
        FOHolds γ ![d, j, y, w] ∧ bitM j u ≠ bitM j v := by
  simp only [RawWitness, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem pairDomain_lt_bound (hI0 : ModelsISigma 0 M ∅)
    {s x : M} (hx : PairDomain s x) : x < pairIndexBound s := by
  obtain ⟨u, v, huv, hv, rfl⟩ := hx
  exact mPair_lt_pairIndexBound hI0 (lt_trans huv hv).le hv.le

end Pigeonhole_Principle.SourcePartition
