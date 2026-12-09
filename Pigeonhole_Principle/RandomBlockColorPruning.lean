module

public import Pigeonhole_Principle.RandomBlockTreePruning
public import Pigeonhole_Principle.CodedPartitionSums
public import Pigeonhole_Principle.BoundedChoiceFunctions

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_large_color_family (hI0 : ModelsISigma 0 M ∅)
    (I k : M) (hk : 0 < k) (V G : M → M)
    (hV : Delta0Function (fun v : Fin 1 → M ↦ V (v 0)))
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGb : ∀ x, G x < k) :
    ∃ f P : M → M,
      Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) ∧
      Delta0Function (fun v : Fin 1 → M ↦ P (v 0)) ∧
      ∀ x, f x < k ∧ P x < exp2 I ∧
        cardMask I (V x) ≤ k * cardMask I (P x) ∧
        ∀ i < I, bitM (P x) i = 1 ↔ bitM (V x) i = 1 ∧ G i = f x := by
  have hp : Delta0Definable (fun v : Fin 3 → M ↦
      bitM (V (v 0)) (v 2) = 1 ∧ G (v 2) = v 1) :=
    ((Delta0Function.bit hI0 (hV.onVar 0) (.var 2)).eq (.const 1)).and
      ((hG.onVar 2).eq (.var 1))
  obtain ⟨C, hC, hCb, hCs⟩ := hp.exists_bitmask_function hI0 I
  have hbits (x a i : M) (hi : i < I) :
      bitM (C ![x, a]) i = 1 ↔ bitM (V x) i = 1 ∧ G i = a := by
    exact hCs ![x, a] i hi
  have hgood : Delta0Definable (fun v : Fin 2 → M ↦
      cardMask I (V (v 0)) ≤ k * cardMask I (C v)) :=
    (Delta0Function.card hI0 (.const I) (hV.onVar 0)).le
      ((Delta0Function.const k).mul (.card hI0 (.const I) hC))
  have hex (x : M) : ∃ a < k, cardMask I (V x) ≤ k * cardMask I (C ![x, a]) := by
    have hJ : Delta0Function (fun v : Fin 1 → M ↦ C ![x, v 0]) :=
      hC.binary_comp (.const x) (.var 0)
    have himage : Delta0Definable (fun v : Fin 1 → M ↦
        ∃ a < k, cardMask I (C ![x, a]) = v 0) := by
      have hg : Delta0Definable (fun v : Fin 2 → M ↦
          cardMask I (C ![x, v 1]) = v 0) :=
        (Delta0Function.card hI0 (.const I) (hC.binary_comp (.const x) (.var 1))).eq (.var 0)
      exact (hg.bounded_ex (.const k)).congr (fun _ ↦ Iff.rfl)
    obtain ⟨m, _hm, ⟨a, ha, hma⟩, hmax⟩ := himage.exists_greatest hI0 (I + 1)
      ⟨cardMask I (C ![x, 0]), lt_of_le_of_lt (cardMask_le hI0 _ _) (ExpArith.lt_add_one I),
        0, hk, rfl⟩
    have hm (b : M) (hb : b < k) : cardMask I (C ![x, b]) ≤ cardMask I (C ![x, a]) := by
      rw [hma]
      exact hmax _ (lt_of_le_of_lt (cardMask_le hI0 _ _) (ExpArith.lt_add_one I)) ⟨b, hb, rfl⟩
    have hcover (i : M) (hi : i < I) : bitM (V x) i = 1 ↔
        ∃ b < k, bitM (C ![x, b]) i = 1 := by
      constructor
      · intro hVi
        exact ⟨G i, hGb i, (hbits x (G i) i hi).mpr ⟨hVi, rfl⟩⟩
      · rintro ⟨b, _hb, hCi⟩
        exact ((hbits x b i hi).mp hCi).1
    have hunique (a : M) (_ha : a < k) (b : M) (_hb : b < k)
        (i : M) (hi : i < I) (ha : bitM (C ![x, a]) i = 1)
        (hb : bitM (C ![x, b]) i = 1) : a = b :=
      ((hbits x a i hi).mp ha).2.symm.trans ((hbits x b i hi).mp hb).2
    obtain ⟨F, hF, hFs, htotal⟩ := exists_partition_card_sum hI0 I k (V x)
      (fun a ↦ C ![x, a]) hJ hcover hunique
    refine ⟨a, ha, ?_⟩
    rw [← htotal]
    exact IsInternalSum.mono hI0 (F := F)
      (G := fun t ↦ t * cardMask I (C ![x, a])) hF
      ((Delta0Function.var 0).mul (.const (cardMask I (C ![x, a])))) hFs
      (IsInternalSum.constant k (cardMask I (C ![x, a]))) hm k le_rfl
  obtain ⟨f, hf, hfs⟩ := hgood.exists_bounded_choice_function hI0 k hex
  let P : M → M := fun x ↦ C ![x, f x]
  have hP : Delta0Function (fun v : Fin 1 → M ↦ P (v 0)) :=
    hC.binary_comp (.var 0) hf
  exact ⟨f, P, hf, hP, fun x ↦ ⟨(hfs x).1, hCb ![x, f x], (hfs x).2,
    fun i hi ↦ hbits x (f x) i hi⟩⟩

def PrunesColor (k : M) : (d : ℕ) → (Fin d → M) →
    (Fin d → M → M) → (Fin d → M → M) → M → M → (M → M) → Prop
  | 0, _, _, _, x, a, G => G x = a
  | d + 1, I, V, P, x, a, G =>
      P 0 x < exp2 (I 0) ∧ cardMask (I 0) (V 0 x) ≤ k * cardMask (I 0) (P 0 x) ∧
      ∀ i < I 0, bitM (P 0 x) i = 1 → bitM (V 0 x) i = 1 ∧
        PrunesColor k d (fun j ↦ I j.succ) (fun j ↦ V j.succ)
          (fun j ↦ P j.succ) i a G

theorem exists_color_pruned_tree_family (hI0 : ModelsISigma 0 M ∅)
    (d : ℕ) (I : Fin d → M) (V : Fin d → M → M)
    (hV : ∀ j, Delta0Function (fun v : Fin 1 → M ↦ V j (v 0)))
    (k : M) (hk : 0 < k) (G : M → M)
    (hG : Delta0Function (fun v : Fin 1 → M ↦ G (v 0)))
    (hGb : ∀ x, G x < k) :
    ∃ f : M → M, ∃ P : Fin d → M → M,
      Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) ∧
      (∀ j, Delta0Function (fun v : Fin 1 → M ↦ P j (v 0))) ∧
      ∀ x, f x < k ∧ PrunesColor k d I V P x (f x) G := by
  induction d with
  | zero =>
    exact ⟨G, Fin.elim0, hG, fun j ↦ j.elim0, fun x ↦ ⟨hGb x, rfl⟩⟩
  | succ d ih =>
    obtain ⟨ft, Pt, hft, hPt, hprune⟩ := ih (fun j ↦ I j.succ)
      (fun j ↦ V j.succ) (fun j ↦ hV j.succ)
    obtain ⟨f, E, hf, hE, hs⟩ := exists_large_color_family hI0 (I 0) k hk
      (V 0) ft (hV 0) hft (fun x ↦ (hprune x).1)
    refine ⟨f, Fin.cons E Pt, hf, ?_, fun x ↦ ⟨(hs x).1, (hs x).2.1, (hs x).2.2.1, ?_⟩⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hE
      | succ j => exact hPt j
    · intro i hi hEi
      obtain ⟨hVi, hfi⟩ := ((hs x).2.2.2 i hi).mp hEi
      exact ⟨hVi, hfi ▸ (hprune i).2⟩

end Pigeonhole_Principle.RandomBlock
