module

public import Pigeonhole_Principle.IteratedProductThinning
public import Pigeonhole_Principle.CodedTripleCliques

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M] {h : ℕ}

noncomputable def standardRow (h : ℕ) (R : M) : Fin h → M :=
  fun j ↦ rowAt R (j.val : M)

noncomputable def packedProductCode (L : M) (s : Fin h → Pair M) : M :=
  tupleCode (pairProductDigitWidth L) (fun j ↦ mPair (s j).left (s j).right)

theorem packedProductCode_entries_lt (hI0 : ModelsISigma 0 M ∅) (L W : M)
    {s : Fin h → Pair M} (hs : BoxMem (standardRow h L) (standardRow h W) s) (j : Fin h) :
    mPair (s j).left (s j).right < exp2 (pairProductDigitWidth L) := by
  have hu := (hs j).1.1.trans (rowAt_lt hI0 L (j.val : M))
  have hv := (hs j).2.1.trans (rowAt_lt hI0 L (j.val : M))
  exact (mPair_lt_pairIndexBound hI0 hu.le hv.le).trans (lt_exp2 _)

theorem packedProductCode_selected (hI0 : ModelsISigma 0 M ∅) (L W : M)
    {s : Fin h → Pair M} (hs : BoxMem (standardRow h L) (standardRow h W) s) :
    SelectedPairProduct (h : M) L W (packedProductCode L s) := by
  have he (j : Fin h) : pairProductEntry L (packedProductCode L s) (j.val : M) =
      mPair (s j).left (s j).right :=
    seqAt_tupleCode hI0 _ _ (packedProductCode_entries_lt hI0 L W hs) j
  refine ⟨⟨tupleCode_lt hI0 _ _ (packedProductCode_entries_lt hI0 L W hs), ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
    rw [he i, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨(s i).increasing, (hs i).2.1⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := exists_fin_cast_of_lt_natCast h hj
    rw [he i, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact ⟨(hs i).1.2, (hs i).2.2⟩

noncomputable def selectedProductPairs (L W π : M)
    (hπ : SelectedPairProduct (h : M) L W π) : Fin h → Pair M :=
  fun j ↦ ⟨mUnpair1 (pairProductEntry L π (j.val : M)),
    mUnpair2 (pairProductEntry L π (j.val : M)),
    (hπ.1.2 (j.val : M) (natCast_strictMono j.isLt)).1⟩

theorem selectedProductPairs_mem (L W π : M)
    (hπ : SelectedPairProduct (h : M) L W π) :
    BoxMem (standardRow h L) (standardRow h W) (selectedProductPairs L W π hπ) := by
  intro j
  have hp := hπ.1.2 (j.val : M) (natCast_strictMono j.isLt)
  have hs := hπ.2 (j.val : M) (natCast_strictMono j.isLt)
  exact ⟨⟨hp.1.trans hp.2, hs.1⟩, hp.2, hs.2⟩

theorem packedProductCode_selectedProductPairs (hI0 : ModelsISigma 0 M ∅) (L W π : M)
    (hπ : SelectedPairProduct (h : M) L W π) :
    packedProductCode L (selectedProductPairs L W π hπ) = π := by
  unfold packedProductCode selectedProductPairs
  simp only [mPair_mUnpair hI0]
  exact tupleCode_tupleDecode hI0 _ _ hπ.1.1

noncomputable def packedProductFamily (h : ℕ) (L F : M) : ProductFamily h M :=
  fun c v ↦ tripleCoordinates (rowAt (rowAt F (v (Fin.last (h + h))))
    (tupleCode (pairProductDigitWidth L)
      (fun j : Fin h ↦ mPair (v (Fin.castAdd h j).castSucc)
        (v (Fin.natAdd h j).castSucc)))) c

theorem delta0_packedProductFamily (hI0 : ModelsISigma 0 M ∅) (h : ℕ) (L F : M)
    (c : Fin 3) : Delta0Function (packedProductFamily h L F c) := by
  have hp : Delta0Function (fun v : Fin (h + h + 1) → M ↦
      tupleCode (pairProductDigitWidth L)
        (fun j : Fin h ↦ mPair (v (Fin.castAdd h j).castSucc)
          (v (Fin.natAdd h j).castSucc))) :=
    .tupleCode (.const _) (fun _ ↦ .pair hI0 (.var _) (.var _))
  have ht : Delta0Function (fun v : Fin (h + h + 1) → M ↦
      rowAt (rowAt F (v (Fin.last (h + h))))
        (tupleCode (pairProductDigitWidth L)
          (fun j : Fin h ↦ mPair (v (Fin.castAdd h j).castSucc)
            (v (Fin.natAdd h j).castSucc)))) :=
    .rowAt hI0 (.rowAt hI0 (.const F) (.var _)) hp
  fin_cases c
  · exact .unpairLeft hI0 ht
  · exact .unpairLeft hI0 (.unpairRight hI0 ht)
  · exact .unpairRight hI0 (.unpairRight hI0 ht)

theorem packedProductFamily_eval (L F ℓ : M) (s : Fin h → Pair M) :
    productValue (packedProductFamily h L F) ℓ s =
      tripleCoordinates (rowAt (rowAt F ℓ) (packedProductCode L s)) := by
  funext c
  simp only [productValue, productVector, packedProductFamily, packedProductCode,
    Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left, Fin.append_right]

theorem coordinates_strictMono {d τ : M} (hτ : TripleBelow d τ) :
    StrictMono (tripleCoordinates τ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact hτ.1
  · exact hτ.1.trans hτ.2.1
  · exact hτ.2.1

theorem coordinates_lt {d τ : M} (hτ : TripleBelow d τ) (c : Fin 3) :
    tripleCoordinates τ c < d := by
  fin_cases c
  · exact hτ.1.trans (hτ.2.1.trans hτ.2.2)
  · exact hτ.2.1.trans hτ.2.2
  · exact hτ.2.2

theorem packedProductFamily_maps (hI0 : ModelsISigma 0 M ∅) (L W k F d : M)
    (hF : ProductTripleMaps (h : M) L W k F d) :
    ProductMaps (packedProductFamily h L F) k (standardRow h L) (standardRow h W) d := by
  intro ℓ hℓ s hs
  rw [packedProductFamily_eval]
  have hτ := hF ℓ hℓ _ (packedProductCode_selected hI0 L W hs)
  exact ⟨coordinates_strictMono hτ, coordinates_lt hτ⟩

theorem packedProductFamily_clique (hI0 : ModelsISigma 0 M ∅) (L W k F d H R : M)
    (hR : ∀ τ < tripleIndexBound d, bitM R τ = 1 → ProductTripleImage (h : M) L W k F τ)
    (hC : IsTripleClique d R H) :
    ProductImageClique (packedProductFamily h L F) k
      (standardRow h L) (standardRow h W) (maskSet d H) := by
  intro T
  have hbit := hC T.first T.first_mem.1 T.middle T.middle_mem.1 T.last T.last_mem.1
    T.first_lt_middle T.middle_lt_last T.first_mem.2 T.middle_mem.2 T.last_mem.2
  have hcode := tripleCode_lt_bound hI0 T.first_mem.1.le T.middle_mem.1.le T.last_mem.1.le
  obtain ⟨ℓ, hℓ, π, _hπ, hs, he⟩ := hR _ hcode hbit
  refine ⟨ℓ, hℓ, selectedProductPairs L W π hs, selectedProductPairs_mem L W π hs, ?_⟩
  intro c
  rw [congrFun (packedProductFamily_eval L F ℓ _) c,
    packedProductCode_selectedProductPairs hI0 L W π hs, he]
  fin_cases c
  · exact tripleFirst_code hI0 _ _ _
  · exact tripleSecond_code hI0 _ _ _
  · exact tripleThird_code hI0 _ _ _

theorem exists_standard_row (hI0 : ModelsISigma 0 M ∅) (v : Fin h → M) :
    ∃ R : M, standardRow h R = v := by
  let K : M := ∑ j, v j
  have hv : ∀ j, v j < exp2 K := by
    intro j
    apply lt_of_le_of_lt _ (lt_exp2 K)
    exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  refine ⟨mPair K (tupleCode K v), funext fun j ↦ ?_⟩
  exact (rowAt_pair hI0 K _ _).trans (seqAt_tupleCode hI0 K v hv j)

end Pigeonhole_Principle.Thinning
