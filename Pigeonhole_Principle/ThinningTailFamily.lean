module

public import Pigeonhole_Principle.ThinningTailLabels

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M] {h : ℕ}

noncomputable def tailValueLeft {B V : Fin h → M} (E : BoxEnumeration B V) (t z : M)
    (j : Fin h) : M := seqAt (B j) (E.code j) (tailLabelLeft h t z j)

noncomputable def tailValueRight {B V : Fin h → M} (E : BoxEnumeration B V) (t z : M)
    (j : Fin h) : M := seqAt (B j) (E.code j) (tailLabelRight h t z j)

noncomputable def tailFamily {B V : Fin h → M} (E : BoxEnumeration B V) (k t : M)
    (G : ProductFamily (h + 1) M) (c : Fin 3) (v : Fin 3 → M) : M := by
  classical
  exact if TailLabelValid B V k t (v 0) then
    G c (Fin.snoc
      (Fin.append (Fin.cons (v 1) (tailValueLeft E t (v 0)))
        (Fin.cons (v 2) (tailValueRight E t (v 0))))
      (tailLabelMap h t (v 0))) else (c.val : M)

theorem delta0_tailFamily (hI0 : ModelsISigma 0 M ∅) {B V : Fin h → M}
    (E : BoxEnumeration B V) (k t : M) (G : ProductFamily (h + 1) M)
    (hG : ∀ c, Delta0Function (G c)) (c : Fin 3) : Delta0Function (tailFamily E k t G c) := by
  classical
  have hx (j : Fin (h + 1)) : Delta0Function (fun v : Fin 3 → M ↦
      (Fin.cons (v 1) (tailValueLeft E t (v 0)) : Fin (h + 1) → M) j) := by
    cases j using Fin.cases with
    | zero => exact .var 1
    | succ j =>
      exact .seq hI0 (.const _) (.const _)
        (delta0_tailLabelTuple hI0 h t (.var 0) (Fin.castAdd h j))
  have hy (j : Fin (h + 1)) : Delta0Function (fun v : Fin 3 → M ↦
      (Fin.cons (v 2) (tailValueRight E t (v 0)) : Fin (h + 1) → M) j) := by
    cases j using Fin.cases with
    | zero => exact .var 2
    | succ j =>
      exact .seq hI0 (.const _) (.const _)
        (delta0_tailLabelTuple hI0 h t (.var 0) (Fin.natAdd h j))
  exact .ite (delta0_tailLabelValid hI0 B V k t (.var 0))
    (delta0_product_evaluation hG hx hy (delta0_tailLabelMap hI0 h t (.var 0)) c) (.const _)

theorem tailFamily_valid {B V : Fin h → M} (E : BoxEnumeration B V) (k t : M)
    (G : ProductFamily (h + 1) M) (z : {z : M // z < tailLabelBound h k t})
    (hz : TailLabelValid B V k t z.val) (s : Pair M) :
    (fun c ↦ boundedComponentFamily (tailFamily E k t G) (tailLabelBound h k t) z s c) =
      productValue G (tailLabelMap h t z.val) (Fin.cons s (labelPairs E k t z.val hz)) := by
  have hl : (fun j : Fin (h + 1) ↦ ((Fin.cons s (labelPairs E k t z.val hz) : Fin (h + 1) → Pair M) j).left) =
      Fin.cons s.left (tailValueLeft E t z.val) := by
    funext j
    cases j using Fin.cases <;> rfl
  have hr : (fun j : Fin (h + 1) ↦ ((Fin.cons s (labelPairs E k t z.val hz) : Fin (h + 1) → Pair M) j).right) =
      Fin.cons s.right (tailValueRight E t z.val) := by
    funext j
    cases j using Fin.cases <;> rfl
  funext c
  simp [boundedComponentFamily, tailFamily, hz, productValue, productVector, hl, hr]

theorem tailFamily_invalid {B V : Fin h → M} (E : BoxEnumeration B V) (k t : M)
    (G : ProductFamily (h + 1) M) (z : {z : M // z < tailLabelBound h k t})
    (hz : ¬TailLabelValid B V k t z.val) (s : Pair M) :
    (fun c ↦ boundedComponentFamily (tailFamily E k t G) (tailLabelBound h k t) z s c) =
      (fun c : Fin 3 ↦ (c.val : M)) := by
  funext c
  simp [boundedComponentFamily, tailFamily, hz]

theorem tailFamily_maps {B V : Fin h → M} (E : BoxEnumeration B V) (k t B₀ V₀ d : M)
    (G : ProductFamily (h + 1) M) (hd : 3 ≤ d)
    (hG : ProductMaps G k (Fin.cons B₀ B) (Fin.cons V₀ V) d) :
    IncreasingTripleMaps (boundedComponentFamily (tailFamily E k t G) (tailLabelBound h k t))
        (maskSet B₀ V₀) ∧
      ∀ z s, s.In (maskSet B₀ V₀) → ∀ c,
        boundedComponentFamily (tailFamily E k t G) (tailLabelBound h k t) z s c < d := by
  have hgood (z : {z : M // z < tailLabelBound h k t}) (s : Pair M)
      (hs : s.In (maskSet B₀ V₀)) :
      StrictMono (fun c ↦ boundedComponentFamily (tailFamily E k t G) (tailLabelBound h k t) z s c) ∧
        ∀ c, boundedComponentFamily (tailFamily E k t G) (tailLabelBound h k t) z s c < d := by
    by_cases hz : TailLabelValid B V k t z.val
    · have hm : BoxMem (Fin.cons B₀ B) (Fin.cons V₀ V)
          (Fin.cons s (labelPairs E k t z.val hz)) := by
        intro j
        cases j using Fin.cases with
        | zero => exact hs
        | succ j => exact labelPairs_mem E k t z.val hz j
      have hh := hG _ hz.1 _ hm
      constructor
      · rw [tailFamily_valid E k t G z hz s]
        exact hh.1
      · intro c
        rw [congrFun (tailFamily_valid E k t G z hz s) c]
        exact hh.2 c
    · constructor
      · rw [tailFamily_invalid E k t G z hz s]
        exact fun i j hij ↦ ExpArith.natCast_strictMono hij
      · intro c
        rw [congrFun (tailFamily_invalid E k t G z hz s) c]
        exact (show (c.val : M) < 3 from by
          simpa only [Nat.cast_ofNat] using ExpArith.natCast_strictMono c.isLt).trans_le hd
  exact ⟨fun z s hs ↦ (hgood z s hs).1, fun z s hs ↦ (hgood z s hs).2⟩

theorem labelPairs_eq {B V : Fin h → M} (E : BoxEnumeration B V) (k t z : M)
    (hz : TailLabelValid B V k t z) (s : Fin h → Pair M)
    (hl : ∀ j, tailValueLeft E t z j = (s j).left)
    (hr : ∀ j, tailValueRight E t z j = (s j).right) : labelPairs E k t z hz = s := by
  funext j
  exact Pair.ext (hl j) (hr j)

theorem tailFamily_at_encoded {B V : Fin h → M} (E : BoxEnumeration B V) (k t : M)
    (G : ProductFamily (h + 1) M) (z : {z : M // z < tailLabelBound h k t})
    (hz : TailLabelValid B V k t z.val) (ℓ : M) (hm : tailLabelMap h t z.val = ℓ)
    (s : Fin h → Pair M)
    (hl : ∀ j, tailValueLeft E t z.val j = (s j).left)
    (hr : ∀ j, tailValueRight E t z.val j = (s j).right) (p : Pair M) :
    (fun c ↦ boundedComponentFamily (tailFamily E k t G) (tailLabelBound h k t) z p c) =
      productValue G ℓ (Fin.cons p s) := by
  rw [tailFamily_valid E k t G z hz p, labelPairs_eq E k t z.val hz s hl hr, hm]

end Pigeonhole_Principle.Thinning
