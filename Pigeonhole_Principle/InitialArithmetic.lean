module

public import Pigeonhole_Principle.ElementaryEmbeddings

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

open ExpArith

universe u
variable {M N : Type u} [ExpArith M] [ExpArith N]

theorem sigma_zero_of_initial_arithmetic (e : M → N)
    (h0 : e 0 = 0) (h1 : e 1 = 1)
    (ha : ∀ x y, e (x+y) = e x+e y) (hm : ∀ x y, e (x*y) = e x*e y)
    (hp : ∀ x, e (exp2 x) = exp2 (e x))
    (ho : ∀ x y, x ≤ y ↔ e x ≤ e y)
    (initial : ∀ x (y : N), y ≤ e x → ∃ t, e t = y) :
    IsSigmaElementary 0 e := by
  have inject : Function.Injective e :=
    fun {x y} h ↦ le_antisymm ((ho x y).mpr h.le) ((ho y x).mpr h.ge)
  have ht {n : ℕ} (t : L2Term n) (v : Fin n → M) :
      e (t.eval v) = t.eval (e ∘ v) := by
    induction t with
    | var => rfl
    | zero => exact h0
    | one => exact h1
    | add t s ht hs => exact (ha _ _).trans (congrArg₂ (· + ·) ht hs)
    | mul t s ht hs => exact (hm _ _).trans (congrArg₂ (· * ·) ht hs)
    | exp2 t ih => exact (hp _).trans (congrArg exp2 ih)
  have bounded {n k : ℕ} {φ : L2Formula n k} (hb : φ.IsSigma0) (hk : k = 0) (v : Fin n → M) :
      φ.Holds v (hk ▸ Fin.elim0) ↔ φ.Holds (e ∘ v) (hk ▸ Fin.elim0) := by
    induction hb with
    | falsum => rfl
    | eq t s => simp only [L2Formula.holds_eq, ← ht, inject.eq_iff]
    | le t s => simp only [L2Formula.holds_le, ← ht, ← ho]
    | mem i _ => exact Fin.elim0 (hk ▸ i)
    | bdAllLe t _ ih =>
      simp only [L2Formula.holds_bdAllLe, ← ht]
      constructor
      · intro h y hy
        obtain ⟨x,rfl⟩ := initial _ y hy
        simpa only [Fin.comp_snoc] using (ih hk (Fin.snoc v x)).mp (h x ((ho ..).mpr hy))
      · intro h x hx
        apply (ih hk (Fin.snoc v x)).mpr
        simpa only [Fin.comp_snoc] using h (e x) ((ho ..).mp hx)
    | bdExLe t _ ih =>
      simp only [L2Formula.holds_bdExLe, ← ht]
      constructor
      · rintro ⟨x,hx,hy⟩
        exact ⟨e x,(ho ..).mp hx,by simpa only [Fin.comp_snoc] using (ih hk (Fin.snoc v x)).mp hy⟩
      · rintro ⟨y,hy,h⟩
        obtain ⟨x,rfl⟩ := initial _ y hy
        exact ⟨x,(ho ..).mpr hy,(ih hk (Fin.snoc v x)).mpr (by simpa only [Fin.comp_snoc] using h)⟩
    | imp _ _ ihφ ihψ => exact imp_congr (ihφ hk v) (ihψ hk v)
  intro n φ hφ v
  exact bounded hφ rfl v

end Pigeonhole_Principle.UniversalSequence
