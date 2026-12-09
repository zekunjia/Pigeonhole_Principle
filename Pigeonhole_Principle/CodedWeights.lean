module

public import Pigeonhole_Principle.UnpairDefinability
public import Pigeonhole_Principle.FunctionTabulation
public import Pigeonhole_Principle.DefinablePairColoring
public import Pigeonhole_Principle.RankSupport
public import Pigeonhole_Principle.CodedImages

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def weightCopyBound (B K : M) : M := pairIndexBound (B + exp2 K)

def WeightCopy (B A K c p : M) : Prop :=
  mUnpair1 p < B ∧ bitM A (mUnpair1 p) = 1 ∧
    mUnpair2 p < seqAt K c (mUnpair1 p)

theorem mPair_lt_weightCopyBound (hI0 : ModelsISigma 0 M ∅)
    {B K x j : M} (hx : x < B) (hj : j < exp2 K) :
    mPair x j < weightCopyBound B K :=
  mPair_lt_pairIndexBound hI0 (le_trans hx.le le_self_add)
    (le_trans hj.le le_add_self)

theorem weightCopy_pair_iff (hI0 : ModelsISigma 0 M ∅)
    (B A K c x j : M) :
    WeightCopy B A K c (mPair x j) ↔ x < B ∧ bitM A x = 1 ∧ j < seqAt K c x := by
  simp only [WeightCopy, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem delta0_weightCopy (hI0 : ModelsISigma 0 M ∅) (B A K c : M) :
    Delta0Definable (fun v : Fin 1 → M ↦ WeightCopy B A K c (v 0)) := by
  have hx := (Delta0Function.unpair1 hI0).lt (.const B)
  have hmem := (Delta0Function.bit hI0 (.const A) (Delta0Function.unpair1 hI0)).eq (.const 1)
  have hj := (Delta0Function.unpair2 hI0).lt
    (Delta0Function.seq hI0 (.const K) (.const c) (Delta0Function.unpair1 hI0))
  exact hx.and (hmem.and hj)

theorem exists_weight_copies (hI0 : ModelsISigma 0 M ∅) (B A K c : M) :
    ∃ D < exp2 (weightCopyBound B K), ∀ p < weightCopyBound B K,
      bitM D p = 1 ↔ WeightCopy B A K c p :=
  (delta0_weightCopy hI0 B A K c).exists_bitmask hI0 (weightCopyBound B K)

structure CodedWeight (B A : M) where
  width : M
  row : M
  row_lt : row < exp2 (width * B)
  copies : M
  copies_lt : copies < exp2 (weightCopyBound B width)
  copies_spec : ∀ p < weightCopyBound B width,
    bitM copies p = 1 ↔ WeightCopy B A width row p

namespace CodedWeight

variable {B A : M}

noncomputable def value (μ : CodedWeight B A) (x : M) : M := seqAt μ.width μ.row x

def copyBound (μ : CodedWeight B A) : M := weightCopyBound B μ.width

noncomputable def norm (μ : CodedWeight B A) : M := cardMask μ.copyBound μ.copies

theorem value_lt (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A) (x : M) :
    μ.value x < exp2 μ.width := seqAt_lt hI0 _ _ _

theorem mem_owner (μ : CodedWeight B A) {p : M} (hp : p < μ.copyBound)
    (hbit : bitM μ.copies p = 1) :
    mUnpair1 p < B ∧ bitM A (mUnpair1 p) = 1 := by
  obtain ⟨hx, hmem, _⟩ := (μ.copies_spec p hp).mp hbit
  exact ⟨hx, hmem⟩

theorem pair_mem (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A)
    {x j : M} (hx : x < B) (hmem : bitM A x = 1) (hj : j < μ.value x) :
    mPair x j < μ.copyBound ∧ bitM μ.copies (mPair x j) = 1 := by
  have hp := mPair_lt_weightCopyBound hI0 hx (lt_trans hj (μ.value_lt hI0 x))
  exact ⟨hp, (μ.copies_spec _ hp).mpr
    ((weightCopy_pair_iff hI0 B A μ.width μ.row x j).mpr ⟨hx, hmem, hj⟩)⟩

noncomputable def ofRow (hI0 : ModelsISigma 0 M ∅)
    (B A K c : M) (hc : c < exp2 (K * B)) : CodedWeight B A := by
  classical
  let D := Classical.choose (exists_weight_copies hI0 B A K c)
  have hD := Classical.choose_spec (exists_weight_copies hI0 B A K c)
  exact ⟨K, c, hc, D, hD.1, hD.2⟩

theorem ofRow_value (hI0 : ModelsISigma 0 M ∅)
    (B A K c : M) (hc : c < exp2 (K * B)) (x : M) :
    (ofRow hI0 B A K c hc).value x = seqAt K c x := rfl

theorem fibre_cardinality (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A)
    (x : M) (hx : x < B) (hmem : bitM A x = 1) :
    ∃ H < exp2 μ.copyBound,
      (∀ p < μ.copyBound, bitM H p = 1 ↔
        bitM μ.copies p = 1 ∧ mUnpair1 p = x) ∧
      cardMask μ.copyBound H = μ.value x := by
  have hfibre : Delta0Definable (fun v : Fin 1 → M ↦
      bitM μ.copies (v 0) = 1 ∧ mUnpair1 (v 0) = x) :=
    ((Delta0Function.bit hI0 (.const μ.copies) (.var 0)).eq (.const 1)).and
      ((Delta0Function.unpair1 hI0).eq (.const x))
  obtain ⟨H, hH, hHs⟩ := hfibre.exists_bitmask hI0 μ.copyBound
  simp only [Matrix.cons_val_zero] at hHs
  have hpair : Delta0Function (fun v : Fin 1 → M ↦ mPair x (v 0)) :=
    Delta0Function.pair hI0 (.const x) (.var 0)
  obtain ⟨d, _, hd⟩ := hpair.exists_seq_code hI0 μ.copyBound (μ.value x)
    (fun j hj ↦ lt_trans (μ.pair_mem hI0 hx hmem hj).1 (ExpArith.lt_exp2 _))
  simp only [Matrix.cons_val_zero] at hd
  refine ⟨H, hH, hHs, cardMask_coded_image hI0 μ.copyBound H μ.copyBound d
    (μ.value x) ?_ ?_ ?_⟩
  · intro j hj
    rw [hd j hj]
    exact (μ.pair_mem hI0 hx hmem hj).1
  · intro i j hij hj
    rw [hd i (lt_trans hij hj), hd j hj]
    exact mPair_strictMono_right hI0 x hij
  · intro p hp
    rw [hHs p hp]
    constructor
    · rintro ⟨hbit, howner⟩
      have hj := ((μ.copies_spec p hp).mp hbit).2.2
      change mUnpair2 p < μ.value (mUnpair1 p) at hj
      rw [howner] at hj
      refine ⟨mUnpair2 p, hj, ?_⟩
      rw [hd _ hj, ← howner]
      exact mPair_mUnpair hI0 p
    · rintro ⟨j, hj, heq⟩
      rw [hd j hj] at heq
      rw [← heq]
      exact ⟨(μ.pair_mem hI0 hx hmem hj).2, mUnpair1_mPair hI0 x j⟩

end CodedWeight

end Pigeonhole_Principle
