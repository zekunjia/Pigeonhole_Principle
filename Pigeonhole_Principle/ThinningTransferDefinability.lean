module

public import Pigeonhole_Principle.CodedThinningTransfer
public import Pigeonhole_Principle.DefinablePiecewise

@[expose] public section

namespace Pigeonhole_Principle.Thinning

open ExpArith

variable {M : Type*} [ExpArith M]

theorem delta0_comp_three {n : ℕ} {f : (Fin 3 → M) → M}
    (hf : Delta0Function f) {g₀ g₁ g₂ : (Fin n → M) → M}
    (h₀ : Delta0Function g₀) (h₁ : Delta0Function g₁) (h₂ : Delta0Function g₂) :
    Delta0Function (fun v ↦ f ![g₀ v, g₁ v, g₂ v]) := by
  apply (hf.comp ![g₀, g₁, g₂] (by intro i; fin_cases i <;> assumption)).congr
  intro v
  congr 1
  funext i
  fin_cases i <;> rfl

def boundedComponentFamily (G : Fin 3 → (Fin 3 → M) → M) (k : M)
    (ℓ : {ℓ : M // ℓ < k}) (s : Pair M) (c : Fin 3) : M :=
  G c ![ℓ.val, s.left, s.right]

def RawValueTransfer (G : Fin 3 → (Fin 3 → M) → M) (B W k : M)
    {Y : Set M} (T : TripleIn Y) (P : FourIn (maskSet B W)) (a x y : M) : Prop :=
  ∃ ℓ < k, ∃ u < B, ∃ v < B, ∃ u' < B, ∃ v' < B,
    u < v ∧ u' < v' ∧ bitM W u = 1 ∧ bitM W v = 1 ∧
      u' ∈ P.support ∧ v' ∈ P.support ∧
      ∃ c : Fin 3, G c ![ℓ, u, v] = x ∧ G c ![ℓ, u', v'] = y ∧
        (G c ![ℓ, T.first, T.last] ≠ G c ![ℓ, T.middle, T.last] →
          u' = twoPointMap a P.middle₁ P.middle₂ u) ∧
        (G c ![ℓ, T.first, T.middle] ≠ G c ![ℓ, T.first, T.last] →
          v' = twoPointMap a P.middle₁ P.middle₂ v)

theorem rawValueTransfer_iff (G : Fin 3 → (Fin 3 → M) → M) (B W k : M)
    {Y : Set M} (T : TripleIn Y) (P : FourIn (maskSet B W)) (a x y : M) :
    RawValueTransfer G B W k T P a x y ↔
      ValueTransfer (boundedComponentFamily G k) T (maskSet B W) P.support
        (twoPointMap a P.middle₁ P.middle₂) x y := by
  constructor
  · rintro ⟨ℓ, hℓ, u, hu, v, hv, u', _hu', v', _hv', huv, huv', hWu, hWv,
      hPu, hPv, c, hx, hy, h₀, h₁⟩
    exact ⟨(⟨ℓ, hℓ⟩, c), ⟨u, v, huv⟩, ⟨u', v', huv'⟩,
      ⟨⟨hu, hWu⟩, ⟨hv, hWv⟩⟩, ⟨hPu, hPv⟩, hx, hy, h₀, h₁⟩
  · rintro ⟨⟨⟨ℓ, hℓ⟩, c⟩, s, r, hs, hr, hx, hy, h₀, h₁⟩
    exact ⟨ℓ, hℓ, s.left, hs.1.1, s.right, hs.2.1,
      r.left, (P.support_subset hr.1).1, r.right, (P.support_subset hr.2).1,
      s.increasing, r.increasing, hs.1.2, hs.2.2, hr.1, hr.2, c, hx, hy, h₀, h₁⟩

theorem delta0_rawValueTransfer (hI0 : ModelsISigma 0 M ∅)
    (G : Fin 3 → (Fin 3 → M) → M) (hG : ∀ c, Delta0Function (G c)) (B W k : M)
    {Y : Set M} (T : TripleIn Y) (P : FourIn (maskSet B W)) (a : M) :
    Delta0Definable (fun v : Fin 2 → M ↦ RawValueTransfer G B W k T P a (v 0) (v 1)) := by
  classical
  have hγ (i : Fin 7) : Delta0Function
      (fun v : Fin 7 → M ↦ twoPointMap a P.middle₁ P.middle₂ (v i)) :=
    Delta0Function.ite ((Delta0Function.var i).eq (.const a))
      (.const P.middle₁) (.const P.middle₂)
  have hP (i : Fin 7) : Delta0Definable (fun v : Fin 7 → M ↦ v i ∈ P.support) :=
    ((Delta0Function.var i).eq (.const P.first)).or
      (((Delta0Function.var i).eq (.const P.middle₁)).or
        (((Delta0Function.var i).eq (.const P.middle₂)).or
          ((Delta0Function.var i).eq (.const P.last))))
  have hcoords (c : Fin 3) : Delta0Definable (fun v : Fin 7 → M ↦
      G c ![v 2, v 3, v 4] = v 0 ∧ G c ![v 2, v 5, v 6] = v 1 ∧
        (G c ![v 2, T.first, T.last] ≠ G c ![v 2, T.middle, T.last] →
          v 5 = twoPointMap a P.middle₁ P.middle₂ (v 3)) ∧
        (G c ![v 2, T.first, T.middle] ≠ G c ![v 2, T.first, T.last] →
          v 6 = twoPointMap a P.middle₁ P.middle₂ (v 4))) := by
    have hsource : Delta0Function (fun v : Fin 7 → M ↦ G c ![v 2, v 3, v 4]) :=
      delta0_comp_three (hG c) (.var 2) (.var 3) (.var 4)
    have htarget : Delta0Function (fun v : Fin 7 → M ↦ G c ![v 2, v 5, v 6]) :=
      delta0_comp_three (hG c) (.var 2) (.var 5) (.var 6)
    have h01 : Delta0Function (fun v : Fin 7 → M ↦ G c ![v 2, T.first, T.middle]) :=
      delta0_comp_three (hG c) (.var 2) (.const _) (.const _)
    have h02 : Delta0Function (fun v : Fin 7 → M ↦ G c ![v 2, T.first, T.last]) :=
      delta0_comp_three (hG c) (.var 2) (.const _) (.const _)
    have h12 : Delta0Function (fun v : Fin 7 → M ↦ G c ![v 2, T.middle, T.last]) :=
      delta0_comp_three (hG c) (.var 2) (.const _) (.const _)
    exact (hsource.eq (.var 0)).and ((htarget.eq (.var 1)).and
      (((h02.eq h12).not.imp ((Delta0Function.var 5).eq (hγ 3))).and
        ((h01.eq h02).not.imp ((Delta0Function.var 6).eq (hγ 4)))))
  have hsome : Delta0Definable (fun v : Fin 7 → M ↦ ∃ c : Fin 3,
      G c ![v 2, v 3, v 4] = v 0 ∧ G c ![v 2, v 5, v 6] = v 1 ∧
        (G c ![v 2, T.first, T.last] ≠ G c ![v 2, T.middle, T.last] →
          v 5 = twoPointMap a P.middle₁ P.middle₂ (v 3)) ∧
        (G c ![v 2, T.first, T.middle] ≠ G c ![v 2, T.first, T.last] →
          v 6 = twoPointMap a P.middle₁ P.middle₂ (v 4))) := by
    apply ((hcoords 0).or ((hcoords 1).or (hcoords 2))).congr
    intro v
    constructor
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · rintro ⟨c, hc⟩
      fin_cases c
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
  have hbody := ((Delta0Function.var (3 : Fin 7)).lt (.var 4)).and
    (((Delta0Function.var (5 : Fin 7)).lt (.var 6)).and
      (((Delta0Function.bit hI0 (.const W) (.var 3)).eq (.const 1)).and
        (((Delta0Function.bit hI0 (.const W) (.var 4)).eq (.const 1)).and
          ((hP 5).and ((hP 6).and hsome)))))
  exact (((((hbody.bounded_ex (.const B)).bounded_ex (.const B)).bounded_ex
    (.const B)).bounded_ex (.const B)).bounded_ex (.const k)).congr (fun _ ↦ Iff.rfl)

theorem delta0_valueTransfer (hI0 : ModelsISigma 0 M ∅)
    (G : Fin 3 → (Fin 3 → M) → M) (hG : ∀ c, Delta0Function (G c)) (B W k : M)
    {Y : Set M} (T : TripleIn Y) (P : FourIn (maskSet B W)) (a : M) :
    Delta0Definable (fun v : Fin 2 → M ↦
      ValueTransfer (boundedComponentFamily G k) T (maskSet B W) P.support
        (twoPointMap a P.middle₁ P.middle₂) (v 0) (v 1)) :=
  (delta0_rawValueTransfer hI0 G hG B W k T P a).congr
    (fun v ↦ rawValueTransfer_iff G B W k T P a (v 0) (v 1))

end Pigeonhole_Principle.Thinning
