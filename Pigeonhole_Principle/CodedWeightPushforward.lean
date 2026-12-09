module

public import Pigeonhole_Principle.DefinableCardinality
public import Pigeonhole_Principle.BitmaskFunction

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

structure CodedWeightPushforward (L D B A : M) (f : M → M) where
  weight : CodedWeight B A
  copyMap : M → M
  definable : Delta0Function (fun v : Fin 1 → M ↦ copyMap (v 0))
  owner : ∀ p, mUnpair1 (copyMap p) = f p
  bound : ∀ p < L, bitM D p = 1 → copyMap p < weight.copyBound
  injective : ∀ p < L, bitM D p = 1 →
    ∀ q < L, bitM D q = 1 → copyMap p = copyMap q → p = q
  image : ∀ q < weight.copyBound, bitM weight.copies q = 1 ↔
    ∃ p < L, bitM D p = 1 ∧ copyMap p = q
  norm_eq : weight.norm = cardMask L D

theorem exists_codedWeightPushforward (hI0 : ModelsISigma 0 M ∅)
    (L D B A : M) (f : M → M)
    (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hmap : ∀ p < L, bitM D p = 1 → f p < B ∧ bitM A (f p) = 1) :
    Nonempty (CodedWeightPushforward L D B A f) := by
  have hF : Delta0Definable (fun v : Fin 2 → M ↦
      bitM D (v 1) = 1 ∧ f (v 1) = v 0) :=
    ((Delta0Function.bit hI0 (.const D) (.var 1)).eq (.const 1)).and
      ((hf.reindex ![1]).eq (.var 0))
  obtain ⟨H, hH, _hHb, hHs⟩ := hF.exists_bitmask_function hI0 L
  have hbits (x p : M) (hp : p < L) :
      bitM (H ![x]) p = 1 ↔ bitM D p = 1 ∧ f p = x := by
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hHs ![x] p hp
  have hmass : Delta0Function (fun v : Fin 1 → M ↦ cardMask L (H v)) :=
    Delta0Function.card hI0 (.const L) hH
  obtain ⟨c, hc, hcs⟩ := hmass.exists_seq_code hI0 (L + 1) B
    (fun x _hx ↦ lt_of_le_of_lt (cardMask_le hI0 L (H ![x]))
      (lt_trans (ExpArith.lt_add_one L) (lt_exp2 (L + 1))))
  let ν := CodedWeight.ofRow hI0 B A (L + 1) c hc
  have hvalue (x : M) (hx : x < B) : ν.value x = cardMask L (H ![x]) := hcs x hx
  let F : M → M := fun p ↦ mPair (f p) (cardMask p (H ![f p]))
  have hHF : Delta0Function (fun v : Fin 1 → M ↦ H ![f (v 0)]) :=
    (hH.comp ![(fun v : Fin 1 → M ↦ f (v 0))]
      (by intro i; fin_cases i; exact hf)).congr (fun v ↦ by
        congr 1
        ext i
        fin_cases i
        rfl)
  have hdef : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    Delta0Function.pair hI0 hf (Delta0Function.card hI0 (.var 0) hHF)
  have howner (p : M) : mUnpair1 (F p) = f p := mUnpair1_mPair hI0 _ _
  have hbound (p : M) (hp : p < L) (hD : bitM D p = 1) : F p < ν.copyBound := by
    obtain ⟨hfb, hAm⟩ := hmap p hp hD
    have hrank : cardMask p (H ![f p]) < ν.value (f p) := by
      rw [hvalue _ hfb]
      exact cardMask_lt_of_bit hI0 hp ((hbits (f p) p hp).mpr ⟨hD, rfl⟩)
    exact (ν.pair_mem hI0 hfb hAm hrank).1
  have hinj : ∀ p < L, bitM D p = 1 →
      ∀ q < L, bitM D q = 1 → F p = F q → p = q := by
    intro p hp hDp q hq hDq heq
    obtain ⟨hownerEq, hrank⟩ := mPair_injective hI0 heq
    change f p = f q at hownerEq
    change cardMask p (H ![f p]) = cardMask q (H ![f q]) at hrank
    rw [← hownerEq] at hrank
    have hHp : bitM (H ![f p]) p = 1 := (hbits _ _ hp).mpr ⟨hDp, rfl⟩
    have hHq : bitM (H ![f p]) q = 1 := (hbits _ _ hq).mpr ⟨hDq, hownerEq.symm⟩
    rcases lt_trichotomy p q with hpq | hpq | hqp
    · exact (ne_of_lt (cardMask_lt_of_bit hI0 hpq hHp) hrank).elim
    · exact hpq
    · exact (ne_of_lt (cardMask_lt_of_bit hI0 hqp hHq) hrank.symm).elim
  have himage (q : M) (hq : q < ν.copyBound) :
      bitM ν.copies q = 1 ↔ ∃ p < L, bitM D p = 1 ∧ F p = q := by
    constructor
    · intro hqbit
      obtain ⟨hx, _hAx, hj⟩ := (ν.copies_spec q hq).mp hqbit
      change mUnpair2 q < ν.value (mUnpair1 q) at hj
      rw [hvalue _ hx] at hj
      obtain ⟨p, hp, hHp, hrank⟩ := exists_bit_at_rank hI0 L (H ![mUnpair1 q])
        (mUnpair2 q) hj
      obtain ⟨hDp, hfp⟩ := (hbits _ _ hp).mp hHp
      refine ⟨p, hp, hDp, ?_⟩
      dsimp [F]
      rw [hfp, hrank, mPair_mUnpair hI0]
    · rintro ⟨p, hp, hDp, rfl⟩
      obtain ⟨hfb, hAm⟩ := hmap p hp hDp
      have hrank : cardMask p (H ![f p]) < ν.value (f p) := by
        rw [hvalue _ hfb]
        exact cardMask_lt_of_bit hI0 hp ((hbits _ _ hp).mpr ⟨hDp, rfl⟩)
      exact (ν.pair_mem hI0 hfb hAm hrank).2
  exact ⟨⟨ν, F, hdef, howner, hbound, hinj, himage,
    cardMask_definable_injective_image hI0 L D ν.copyBound ν.copies F hdef
      hbound hinj himage⟩⟩

end Pigeonhole_Principle
