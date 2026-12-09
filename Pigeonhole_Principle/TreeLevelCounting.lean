module

public import Pigeonhole_Principle.BinaryCylinderLifts
public import Pigeonhole_Principle.CodedMaskDifferences
public import Pigeonhole_Principle.CertificateTrees

@[expose] public section

namespace Pigeonhole_Principle.BinaryTree

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

def IsLevelMask (T : M → Prop) (L A : M) : Prop :=
  A < exp2 (exp2 L) ∧ ∀ u < exp2 L, bitM A u = 1 ↔ T (mk L u)

def GoodLevel (T : M → Prop) (m l : M) : Prop :=
  ∀ A : M, IsLevelMask T l A → ∀ L : M, l ≤ L → ∀ B : M, IsLevelMask T L B →
    exp2 m * cardMask (exp2 l) A * exp2 L ≤
      exp2 m * cardMask (exp2 L) B * exp2 l + exp2 l * exp2 L

theorem levelMask_subset_lift (hI0 : ModelsISigma 0 M ∅)
    {T : M → Prop} (hT : IsTree T) {l L A B C : M} (hl : l ≤ L)
    (hA : IsLevelMask T l A) (hB : IsLevelMask T L B)
    (hC : IsLevelLiftMask l A L C) : MaskSubset (exp2 L) B C := by
  intro u hu hBu
  let σ := restrict (mk L u) l
  have hp : Prefix σ (mk L u) := restrict_prefix hI0 (valid_mk hI0 hu)
    (by simpa only [length_mk hI0] using hl)
  have hσ : T σ := (hT _ ((hB.2 u hu).mp hBu)).2 σ hp
  have hv : value σ < exp2 l := by
    simpa only [σ, Valid, length_restrict hI0] using hp.1
  have heq : mk l (value σ) = σ := by
    simpa only [σ, length_restrict hI0] using mk_length_value hI0 σ
  apply (hC.2 u hu).mpr
  exact ⟨value σ, hv, (hA.2 _ hv).mpr (heq.symm ▸ hσ), heq.symm ▸ hp⟩

theorem level_density_mono (hI0 : ModelsISigma 0 M ∅)
    {T : M → Prop} (hT : IsTree T) {l L A B : M} (hl : l ≤ L)
    (hA : IsLevelMask T l A) (hB : IsLevelMask T L B) :
    exp2 l * cardMask (exp2 L) B ≤ exp2 L * cardMask (exp2 l) A := by
  obtain ⟨C, hC⟩ := exists_levelLiftMask hI0 l A L
  calc
    exp2 l * cardMask (exp2 L) B ≤ exp2 l * cardMask (exp2 L) C :=
      mul_le_mul_of_nonneg_left ((levelMask_subset_lift hI0 hT hl hA hB hC).card_le hI0) zero_le
    _ = exp2 L * cardMask (exp2 l) A := levelLift_scaled_card hI0 hl hC

theorem GoodLevel.loss_bound (hI0 : ModelsISigma 0 M ∅)
    {T : M → Prop} (hT : IsTree T) {m l L A B C D : M}
    (hg : GoodLevel T m l) (hl : l ≤ L)
    (hA : IsLevelMask T l A) (hB : IsLevelMask T L B)
    (hC : IsLevelLiftMask l A L C) (hD : IsMaskDifference (exp2 L) C B D) :
    exp2 m * cardMask (exp2 L) D ≤ exp2 L := by
  have hpart := hD.card hI0 (levelMask_subset_lift hI0 hT hl hA hB hC)
  have hs := levelLift_scaled_card hI0 hl hC
  have hgood := hg A hA L hl B hB
  have hbase : exp2 m * cardMask (exp2 L) C ≤
      exp2 m * cardMask (exp2 L) B + exp2 L := by
    apply (mul_le_mul_iff_right₀ (exp2_pos l)).mp
    calc
      exp2 l * (exp2 m * cardMask (exp2 L) C) =
          exp2 m * (exp2 l * cardMask (exp2 L) C) := by ring
      _ = exp2 m * (exp2 L * cardMask (exp2 l) A) := by rw [hs]
      _ = exp2 m * cardMask (exp2 l) A * exp2 L := by ring
      _ ≤ exp2 m * cardMask (exp2 L) B * exp2 l + exp2 l * exp2 L := hgood
      _ = exp2 l * (exp2 m * cardMask (exp2 L) B + exp2 L) := by ring
  rw [← hpart, mul_add] at hbase
  exact (add_le_add_iff_left _).mp hbase

end Pigeonhole_Principle.BinaryTree
