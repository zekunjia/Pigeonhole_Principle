module

public import Pigeonhole_Principle.ThinningTailFamily
public import Pigeonhole_Principle.ThinningFrozenFamily

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M] {h : ℕ}

theorem thin_one_level (hI1 : ModelsFirstOrderISigma 1 M) (k : ℕ)
    (B₀ V₀ t d : M) (B V : Fin h → M) (G : ProductFamily (h + 1) M)
    (hG : ∀ c, Delta0Function (G c)) (hd : 3 ≤ d)
    (hmaps : ProductMaps G (k : M) (Fin.cons B₀ B) (Fin.cons V₀ V) d)
    (ht : ∀ m : ℕ, (m : M) < t) (hcard : ∀ j, cardMask (B j) (V j) ≤ t)
    (hsize : towerM hI1 12 t ≤ cardMask B₀ V₀) :
    ∃ W₀ < exp2 B₀, cardMask B₀ W₀ = t ∧ (maskSet B₀ W₀ ⊆ maskSet B₀ V₀) ∧
      ∃ G' : ProductFamily h M, (∀ c, Delta0Function (G' c)) ∧
        ProductMaps G' (6 * (k : M)) B V d ∧
        ∀ U : Fin h → M, BoxSubset B U V → ∀ H : M,
          3 ≤ cardMask d H →
          ProductImageClique G (k : M) (Fin.cons B₀ B) (Fin.cons W₀ U) (maskSet d H) →
          ∃ H' < exp2 d, cardMask d H' = cardMask d H ∧
            ProductImageClique G' (6 * (k : M)) B U (maskSet d H') := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI1.zero
  have htpos : 0 < t := by simpa only [Nat.cast_zero] using ht 0
  obtain ⟨E⟩ := exists_boxEnumeration hI0 B V
  let F := tailFamily E (k : M) t G
  have hF : ∀ c, Delta0Function (F c) := delta0_tailFamily hI0 E (k : M) t G hG
  obtain ⟨Y, _hY, W₀, hW₀, _hYcard, hWcard, hYV, hspaced, hpattern⟩ :=
    exists_pattern_homogeneous_spaced_tower hI1 F hF B₀ V₀
      (tailLabelBound h (k : M) t) t ht h k (by rw [tailLabelBound_eq]) hsize
  have hWV : maskSet B₀ W₀ ⊆ maskSet B₀ V₀ := hspaced.1.trans hYV
  have hWfour : 4 ≤ cardMask B₀ W₀ := by
    rw [hWcard]
    simpa only [Nat.cast_ofNat] using (ht 4).le
  obtain ⟨P⟩ := exists_fourIn_mask hI0 B₀ W₀ hWfour
  obtain ⟨e, _he, hes⟩ := P.exists_pair_code hI0
  let G' := frozenFamily (pairIndexBound B₀) e G
  have hG' : ∀ c, Delta0Function (G' c) := delta0_frozenFamily hI0 _ e G hG
  have hmapsW : ProductMaps G (k : M) (Fin.cons B₀ B) (Fin.cons W₀ V) d := by
    apply hmaps.mono
    intro j
    cases j using Fin.cases with
    | zero => exact hWV
    | succ j => exact Set.Subset.refl _
  have hmaps' : ProductMaps G' (6 * (k : M)) B V d :=
    frozenFamily_maps hI0 B₀ W₀ (k : M) d _ e P hes G hmapsW
  have hFmaps := tailFamily_maps E (k : M) t B₀ V₀ d G hd hmaps
  have hFinc : IncreasingTripleMaps (boundedComponentFamily F (tailLabelBound h (k : M) t))
      (maskSet B₀ Y) := fun z s hs ↦ hFmaps.1 z s ⟨hYV hs.1, hYV hs.2⟩
  have hFb : ∀ z s, s.In (maskSet B₀ Y) → ∀ c,
      boundedComponentFamily F (tailLabelBound h (k : M) t) z s c < d :=
    fun z s hs ↦ hFmaps.2 z s ⟨hYV hs.1, hYV hs.2⟩
  refine ⟨W₀, hW₀, hWcard, hWV, G', hG', hmaps', ?_⟩
  intro U hUV H hHcard hclique
  let D : {z : M // z < tailLabelBound h (k : M) t} → Prop := fun z ↦
    ∃ hz : TailLabelValid B V (k : M) t z.val, BoxMem B U (labelPairs E (k : M) t z.val hz)
  have hc : RestrictedTripleImageClique
      (boundedComponentFamily F (tailLabelBound h (k : M) t)) D (maskSet B₀ W₀) (maskSet d H) := by
    intro T
    obtain ⟨ℓ, hℓ, s, hs, hvals⟩ := hclique T
    let r : Fin h → Pair M := fun j ↦ s j.succ
    have hrU : BoxMem B U r := fun j ↦ hs j.succ
    have hrV := hrU.mono hUV
    obtain ⟨z, hzb, hz, hm, hleft, hright⟩ :=
      exists_tail_label hI0 E (k : M) t htpos hcard ℓ hℓ r hrV
    have hepair : labelPairs E (k : M) t z hz = r :=
      labelPairs_eq E (k : M) t z hz r hleft hright
    have hcons : Fin.cons (s 0) r = s := by
      funext j
      cases j using Fin.cases <;> rfl
    have heval := tailFamily_at_encoded E (k : M) t G ⟨z, hzb⟩ hz ℓ hm r hleft hright (s 0)
    rw [hcons] at heval
    refine ⟨⟨z, hzb⟩, ⟨hz, hepair.symm ▸ hrU⟩, s 0, hs 0, fun c ↦ ?_⟩
    exact (congrFun heval c).trans (hvals c)
  obtain ⟨H', hH', hcard', hc'⟩ := transfer_lemma_subfamily hI0 F hF B₀ Y W₀
    (tailLabelBound h (k : M) t) d H hspaced hpattern hFinc hFb P hHcard D hc
  refine ⟨H', hH', hcard', fun T ↦ ?_⟩
  obtain ⟨z, ⟨hz, htailU⟩, p, hp, hvalues⟩ := hc' T
  obtain ⟨q, hq, hqvals⟩ := frozenFamily_covers hI0 P (k : M) _ e hes G
    (tailLabelMap h t z.val) hz.1 p hp (labelPairs E (k : M) t z.val hz)
  have heval := tailFamily_valid E (k : M) t G z hz p
  refine ⟨q, hq, labelPairs E (k : M) t z.val hz, htailU, fun c ↦ ?_⟩
  exact (congrFun hqvals c).trans ((congrFun heval c).symm.trans (hvalues c))

end Pigeonhole_Principle.Thinning
