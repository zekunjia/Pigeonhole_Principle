module

public import Pigeonhole_Principle.ThinningTransferDefinability
public import Pigeonhole_Principle.ThinningSpacedSets
public import Pigeonhole_Principle.CodedTripleCliques

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_clique_transfer_map (hI0 : ModelsISigma 0 M ∅)
    (G : Fin 3 → (Fin 3 → M) → M) (hG : ∀ c, Delta0Function (G c))
    (B Y W k d H : M)
    (hspaced : Spaced (maskSet B Y) (maskSet B W))
    (hpattern : PatternHomogeneous (component (boundedComponentFamily G k)) (maskSet B Y))
    (hinc : IncreasingTripleMaps (boundedComponentFamily G k) (maskSet B Y))
    (hbound : ∀ ℓ s, s.In (maskSet B Y) → ∀ c, boundedComponentFamily G k ℓ s c < d)
    (P : FourIn (maskSet B W)) (hcard : 3 ≤ cardMask d H)
    (hclique : TripleImageClique (boundedComponentFamily G k) (maskSet B W) (maskSet d H)) :
    ∃ e < exp2 (d * d), ∃ H' < exp2 d,
      cardMask d H' = cardMask d H ∧
      TripleImageClique (boundedComponentFamily G k) P.support (maskSet d H') ∧
      (∀ x < d, bitM H x = 1 → seqAt d e x < d) ∧
      (∀ z < d, bitM H' z = 1 ↔ ∃ x < d, bitM H x = 1 ∧ seqAt d e x = z) := by
  obtain ⟨TS⟩ := exists_tripleIn_mask hI0 d H hcard
  let T : TripleIn (maskSet B Y) :=
    ⟨P.first, P.middle₁, P.middle₂, P.first_lt, P.middle_lt,
      hspaced.1 P.first_mem, hspaced.1 P.middle₁_mem, hspaced.1 P.middle₂_mem⟩
  let C : TransferContext (boundedComponentFamily G k) (maskSet B Y)
      (maskSet B W) (maskSet d H) :=
    { homogeneous := hpattern, baseline := T, subset := hspaced.1
      gaps := hspaced.rightGaps hI0 B Y, room := hspaced.twoSidedRoom
      clique := hclique, source := TS, target := P }
  obtain ⟨a, b, hab, hcover⟩ := C.exists_motion
  let A := C.motion a b hab hcover
  have hR : Delta0Definable (fun v : Fin 2 → M ↦
      ValueTransfer (boundedComponentFamily G k) C.baseline (maskSet B W)
        C.target.support A.forward (v 0) (v 1)) :=
    delta0_valueTransfer hI0 G hG B W k T P a
  have htarget : ∀ s : Pair M, s.In P.support → s.In (maskSet B Y) :=
    fun _ hs ↦ ⟨hspaced.1 (P.support_subset hs.1), hspaced.1 (P.support_subset hs.2)⟩
  obtain ⟨e, he, H', hH', hcard', hc', hmap, himage⟩ :=
    exists_coded_transfer hI0 d H C A (C.motion_range a b hab hcover)
      (fun ℓ s hs ↦ hinc ℓ s (htarget s hs))
      (fun ℓ s hs c ↦ hbound ℓ s (htarget s hs) c) hR
  exact ⟨e, he, H', hH', hcard', hc', fun x hx hHx ↦ (hmap x hx hHx).1, himage⟩

noncomputable def tripleCoordinates (τ : M) : Fin 3 → M :=
  ![tripleFirst τ, tripleSecond τ, tripleThird τ]

noncomputable def arrayPairComponents (F : M) (c : Fin 3) (v : Fin 3 → M) : M :=
  tripleCoordinates (rowAt (rowAt F (v 0)) (mPair (v 1) (v 2))) c

theorem delta0_arrayPairComponents (hI0 : ModelsISigma 0 M ∅) (F : M) (c : Fin 3) :
    Delta0Function (arrayPairComponents F c) := by
  have hτ : Delta0Function (fun v : Fin 3 → M ↦
      rowAt (rowAt F (v 0)) (mPair (v 1) (v 2))) :=
    .rowAt hI0 (.rowAt hI0 (.const F) (.var 0)) (.pair hI0 (.var 1) (.var 2))
  fin_cases c
  · exact .unpairLeft hI0 hτ
  · exact .unpairLeft hI0 (.unpairRight hI0 hτ)
  · exact .unpairRight hI0 (.unpairRight hI0 hτ)

theorem exists_coded_clique_transfer_map (hI0 : ModelsISigma 0 M ∅) (F B Y W k d H : M)
    (hspaced : Spaced (maskSet B Y) (maskSet B W))
    (hpattern : PatternHomogeneous
      (component (boundedComponentFamily (arrayPairComponents F) k)) (maskSet B Y))
    (hinc : IncreasingTripleMaps
      (boundedComponentFamily (arrayPairComponents F) k) (maskSet B Y))
    (hbound : ∀ ℓ s, s.In (maskSet B Y) → ∀ c,
      boundedComponentFamily (arrayPairComponents F) k ℓ s c < d)
    (P : FourIn (maskSet B W)) (hcard : 3 ≤ cardMask d H)
    (hclique : TripleImageClique (boundedComponentFamily (arrayPairComponents F) k)
      (maskSet B W) (maskSet d H)) :
    ∃ e < exp2 (d * d), ∃ H' < exp2 d,
      cardMask d H' = cardMask d H ∧
      TripleImageClique (boundedComponentFamily (arrayPairComponents F) k)
        P.support (maskSet d H') ∧
      (∀ x < d, bitM H x = 1 → seqAt d e x < d) ∧
      (∀ z < d, bitM H' z = 1 ↔ ∃ x < d, bitM H x = 1 ∧ seqAt d e x = z) :=
  exists_clique_transfer_map hI0 (arrayPairComponents F) (delta0_arrayPairComponents hI0 F)
    B Y W k d H hspaced hpattern hinc hbound P hcard hclique

end Pigeonhole_Principle.Thinning
