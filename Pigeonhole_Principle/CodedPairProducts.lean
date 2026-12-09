module

public import Pigeonhole_Principle.PartitionPairCoding
public import Pigeonhole_Principle.CodedSetOperations
public import Pigeonhole_Principle.TupleCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def rowAt (R j : M) : M :=
  seqAt (mUnpair1 R) (mUnpair2 R) j

theorem rowAt_pair (hI0 : ModelsISigma 0 M ∅) (K t j : M) :
    rowAt (mPair K t) j = seqAt K t j := by
  simp only [rowAt, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem rowAt_lt (hI0 : ModelsISigma 0 M ∅) (R j : M) :
    rowAt R j < exp2 (mUnpair1 R) := seqAt_lt hI0 _ _ _

noncomputable def pairProductDigitWidth (L : M) : M :=
  pairIndexBound (exp2 (mUnpair1 L))

noncomputable def pairProductBound (h L : M) : M :=
  exp2 (pairProductDigitWidth L * h)

noncomputable def pairProductEntry (L π j : M) : M :=
  seqAt (pairProductDigitWidth L) π j

def PairProduct (h L π : M) : Prop :=
  π < pairProductBound h L ∧ ∀ j < h,
    mUnpair1 (pairProductEntry L π j) < mUnpair2 (pairProductEntry L π j) ∧
    mUnpair2 (pairProductEntry L π j) < rowAt L j

def SelectedPairProduct (h L W π : M) : Prop :=
  PairProduct h L π ∧ ∀ j < h,
    bitM (rowAt W j) (mUnpair1 (pairProductEntry L π j)) = 1 ∧
    bitM (rowAt W j) (mUnpair2 (pairProductEntry L π j)) = 1

def Selection (h L W l : M) : Prop :=
  ∀ j < h, rowAt W j < exp2 (rowAt L j) ∧
    cardMask (rowAt L j) (rowAt W j) = rowAt l j

def SelectionRefines (h L W V : M) : Prop :=
  ∀ j < h, ∀ x < rowAt L j,
    bitM (rowAt W j) x = 1 → bitM (rowAt V j) x = 1

theorem SelectionRefines.refl (h L W : M) : SelectionRefines h L W W := by
  intro _ _ _ _ hbit
  exact hbit

theorem SelectionRefines.trans {h L U V W : M}
    (hUV : SelectionRefines h L U V) (hVW : SelectionRefines h L V W) :
    SelectionRefines h L U W := by
  intro j hj x hx hbit
  exact hVW j hj x hx (hUV j hj x hx hbit)

theorem SelectedPairProduct.mono {h L U V π : M}
    (hUV : SelectionRefines h L U V) (hπ : SelectedPairProduct h L U π) :
    SelectedPairProduct h L V π := by
  refine ⟨hπ.1, fun j hj ↦ ?_⟩
  have hb := hπ.1.2 j hj
  exact ⟨hUV j hj _ (lt_trans hb.1 hb.2) (hπ.2 j hj).1,
    hUV j hj _ hb.2 (hπ.2 j hj).2⟩

theorem pairProduct_zero_height (L π : M) : PairProduct 0 L π ↔ π = 0 := by
  simp only [PairProduct, pairProductBound, mul_zero, exp2_zero]
  constructor
  · exact fun h ↦ le_antisymm
      (lt_add_one_iff.mp (by simpa only [zero_add] using h.1)) zero_le
  · rintro rfl
    exact ⟨zero_lt_one, fun j hj ↦ (not_lt_of_ge zero_le hj).elim⟩

theorem selectedPairProduct_zero_height (L W π : M) :
    SelectedPairProduct 0 L W π ↔ π = 0 := by
  rw [SelectedPairProduct, pairProduct_zero_height]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦ (not_lt_of_ge zero_le hj).elim⟩⟩

theorem selection_zero_height (L W l : M) : Selection 0 L W l := by
  exact fun j hj ↦ (not_lt_of_ge zero_le hj).elim

noncomputable def tripleCode (x y z : M) : M := mPair x (mPair y z)

noncomputable def tripleFirst (τ : M) : M := mUnpair1 τ
noncomputable def tripleSecond (τ : M) : M := mUnpair1 (mUnpair2 τ)
noncomputable def tripleThird (τ : M) : M := mUnpair2 (mUnpair2 τ)

def TripleBelow (d τ : M) : Prop :=
  tripleFirst τ < tripleSecond τ ∧ tripleSecond τ < tripleThird τ ∧ tripleThird τ < d

@[simp] theorem tripleFirst_code (hI0 : ModelsISigma 0 M ∅) (x y z : M) :
    tripleFirst (tripleCode x y z) = x := by
  exact mUnpair1_mPair hI0 _ _

@[simp] theorem tripleSecond_code (hI0 : ModelsISigma 0 M ∅) (x y z : M) :
    tripleSecond (tripleCode x y z) = y := by
  simp only [tripleSecond, tripleCode, mUnpair2_mPair hI0, mUnpair1_mPair hI0]

@[simp] theorem tripleThird_code (hI0 : ModelsISigma 0 M ∅) (x y z : M) :
    tripleThird (tripleCode x y z) = z := by
  simp only [tripleThird, tripleCode, mUnpair2_mPair hI0]

theorem tripleCode_components (hI0 : ModelsISigma 0 M ∅) (τ : M) :
    tripleCode (tripleFirst τ) (tripleSecond τ) (tripleThird τ) = τ := by
  simp only [tripleCode, tripleFirst, tripleSecond, tripleThird, mPair_mUnpair hI0]

theorem tripleCode_injective (hI0 : ModelsISigma 0 M ∅) {x y z x' y' z' : M}
    (heq : tripleCode x y z = tripleCode x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  exact ⟨by simpa only [tripleFirst_code hI0] using congrArg tripleFirst heq,
    by simpa only [tripleSecond_code hI0] using congrArg tripleSecond heq,
    by simpa only [tripleThird_code hI0] using congrArg tripleThird heq⟩

namespace Delta0Function

theorem rowAt {q : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {R j : (Fin q → M) → M} (hR : Delta0Function R) (hj : Delta0Function j) :
    Delta0Function (fun v ↦ Pigeonhole_Principle.rowAt (R v) (j v)) :=
  seqEntry hI0 (.unpairLeft hI0 hR) (.unpairRight hI0 hR) hj

theorem pairIndexBound {q : ℕ} {f : (Fin q → M) → M}
    (hf : Delta0Function f) : Delta0Function (fun v ↦ Pigeonhole_Principle.pairIndexBound (f v)) :=
  (((hf.add hf).mul ((hf.add hf).add (.const 1))).add hf).add (.const 1)

theorem pairProductDigitWidth {q : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {L : (Fin q → M) → M} (hL : Delta0Function L) :
    Delta0Function (fun v ↦ Pigeonhole_Principle.pairProductDigitWidth (L v)) :=
  ((Delta0Function.unpairLeft hI0 hL).exp2).pairIndexBound

theorem pairProductBound {q : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {h L : (Fin q → M) → M} (hh : Delta0Function h) (hL : Delta0Function L) :
    Delta0Function (fun v ↦ Pigeonhole_Principle.pairProductBound (h v) (L v)) :=
  ((pairProductDigitWidth hI0 hL).mul hh).exp2

theorem pairProductEntry {q : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {L π j : (Fin q → M) → M} (hL : Delta0Function L)
    (hπ : Delta0Function π) (hj : Delta0Function j) :
    Delta0Function (fun v ↦ Pigeonhole_Principle.pairProductEntry (L v) (π v) (j v)) :=
  seqEntry hI0 (pairProductDigitWidth hI0 hL) hπ hj

theorem tripleCode {q : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {x y z : (Fin q → M) → M} (hx : Delta0Function x)
    (hy : Delta0Function y) (hz : Delta0Function z) :
    Delta0Function (fun v ↦ Pigeonhole_Principle.tripleCode (x v) (y v) (z v)) :=
  .pair hI0 hx (.pair hI0 hy hz)

end Delta0Function

end Pigeonhole_Principle
