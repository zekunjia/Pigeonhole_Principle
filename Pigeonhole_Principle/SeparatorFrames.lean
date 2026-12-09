module

public import Pigeonhole_Principle.SeparatorEndMaps

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

universe u

def UniversalSequenceProperty (occ : FOFormula 1) : Prop :=
  ∀ (M : Type u) [ExpArith M], ModelsFirstOrderPA M → ∃ s : CodedList M,
    (∀ q, FOHolds occ ![q] ↔ s.Occurs q) ∧ ∀ t : CodedList M, s.Prefix t →
      ∃ (N : Type u) (arith : ExpArith N), let _ := arith
        ∃ (_hN : ModelsFirstOrderPA N) (e : M → N),
          IsSigmaElementary 1 e ∧ InitialImage e ∧ ∀ q, FOHolds occ ![q] ↔ (t.map e).Occurs q

structure Frame (n : ℕ) where
  Carrier : Type u
  [arith : ExpArith Carrier]
  pa : ModelsFirstOrderPA Carrier
  cofinal : ∃ v : ℕ → Carrier, ∀ a, ∃ k, a < v k
  z : Carrier
  rows : Fin n → RowCodes Carrier

attribute [instance] Frame.arith

structure FrameStep {n : ℕ} (occ : FOFormula 1) (F : Frame.{u} n) (G : Frame.{u} (n+1)) where
  e : F.Carrier → G.Carrier
  elementary : IsSigmaElementary 1 e
  initial : InitialImage e
  growth : Cardinal.mk F.Carrier < Cardinal.mk G.Carrier
  z_eq : G.z = e F.z
  oldScale : ∀ i : Fin n, (G.rows i.castSucc).scale = e (F.rows i).scale
  oldMask : ∀ (i : Fin n) k, (G.rows i.castSucc).mask k = e ((F.rows i).mask k)
  above : ∀ a, e a < (G.rows (Fin.last n)).scale
  append : ∀ j x a : G.Carrier, FOHolds occ ![tag G.z j x a] ↔
    (∃ j' x' a', e j' = j ∧ e x' = x ∧ e a' = a ∧ FOHolds occ ![tag F.z j' x' a']) ∨
      ∃ i : Fin (n+1), j = (G.rows i).scale ∧ Edge ((G.rows i).mask (n-i.val)) x a

end Pigeonhole_Principle.SeparatorDiagonal
