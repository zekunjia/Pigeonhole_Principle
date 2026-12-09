module

public import Pigeonhole_Principle.CodedPartitionSums
public import Pigeonhole_Principle.BinaryCylinderLevelTransfer
public import Pigeonhole_Principle.DyadicGeometricSums

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

def IsGroupCoverMask (K c k L : M) (owner : M → M) (e A : M) : Prop :=
  A < exp2 (exp2 L) ∧ ∀ u < exp2 L,
    bitM A u = 1 ↔ ∃ h < k, owner h = e ∧ Prefix (seqAt K c h) (mk L u)

theorem exists_groupCoverMask_family (hI0 : ModelsISigma 0 M ∅)
    (K c k L : M) (owner : M → M)
    (howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0))) :
    ∃ J : M → M, Delta0Function (fun v : Fin 1 → M ↦ J (v 0)) ∧
      ∀ e : M, IsGroupCoverMask K c k L owner e (J e) := by
  have ho : Delta0Function (fun v : Fin 3 → M ↦ owner (v 2)) :=
    (howner.comp ![fun v : Fin 3 → M ↦ v 2]
      (by intro i; fin_cases i; exact .var 2)).congr (fun _ ↦ rfl)
  have hp : Delta0Definable (fun v : Fin 3 → M ↦
      Prefix (seqAt K c (v 2)) (mk L (v 1))) :=
    (prefix_definable hI0).comp
      ![fun v ↦ seqAt K c (v 2), fun v ↦ mk L (v 1)]
      (by intro i; fin_cases i
          · exact .seq hI0 (.const K) (.const c) (.var 2)
          · exact .pair hI0 (.const L) (.var 1))
  have hpred : Delta0Definable (fun v : Fin 2 → M ↦
      ∃ h < k, owner h = v 0 ∧ Prefix (seqAt K c h) (mk L (v 1))) :=
    (((ho.eq (.var 0)).and hp).bounded_ex (.const k)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨J, hJ, hJb, hJs⟩ := hpred.exists_bitmask_function hI0 (exp2 L)
  refine ⟨fun e ↦ J ![e], ?_, fun e ↦ ⟨hJb ![e], ?_⟩⟩
  · exact hJ.congr fun v ↦ congrArg J (by ext i; fin_cases i; rfl)
  · intro u hu
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hJs ![e] u hu

theorem exists_groupCover_sum (hI0 : ModelsISigma 0 M ∅)
    (K c k L E : M) (owner : M → M)
    (howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)))
    (hlist : IsPrefixFreeList K c k) (hE : ∀ h < k, owner h < E)
    (A : M) (hA : IsListCoverMask K c k L A) :
    ∃ J : M → M, Delta0Function (fun v : Fin 1 → M ↦ J (v 0)) ∧
      (∀ e : M, IsGroupCoverMask K c k L owner e (J e)) ∧
      ∃ F : M → M, Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) ∧
        IsInternalSum E (fun e ↦ cardMask (exp2 L) (J e)) F ∧
        F E = cardMask (exp2 L) A := by
  obtain ⟨J, hJ, hJs⟩ := exists_groupCoverMask_family hI0 K c k L owner howner
  have hcover : ∀ u < exp2 L, bitM A u = 1 ↔ ∃ e < E, bitM (J e) u = 1 := by
    intro u hu
    constructor
    · intro hbit
      obtain ⟨j, hj, hp⟩ := (hA.2 u hu).mp hbit
      exact ⟨owner j, hE j hj, ((hJs (owner j)).2 u hu).mpr ⟨j, hj, rfl, hp⟩⟩
    · rintro ⟨e, _he, hbit⟩
      obtain ⟨j, hj, _ho, hp⟩ := ((hJs e).2 u hu).mp hbit
      exact (hA.2 u hu).mpr ⟨j, hj, hp⟩
  have hunique : ∀ e < E, ∀ e' < E, ∀ u < exp2 L,
      bitM (J e) u = 1 → bitM (J e') u = 1 → e = e' := by
    intro e _he e' _he' u hu hbit hbit'
    obtain ⟨j, hj, hje, hjp⟩ := ((hJs e).2 u hu).mp hbit
    obtain ⟨j', hj', hje', hjp'⟩ := ((hJs e').2 u hu).mp hbit'
    have hjj := hlist.unique_cover hj hj' hjp hjp'
    exact hje.symm.trans ((congrArg owner hjj).trans hje')
  obtain ⟨F, hF, hs, heq⟩ := exists_partition_card_sum hI0 (exp2 L) E A J hJ hcover hunique
  exact ⟨J, hJ, hJs, F, hF, hs, heq⟩

theorem grouped_kraft_bound (hI0 : ModelsISigma 0 M ∅)
    (i K c k E : M) (owner : M → M)
    (howner : Delta0Function (fun v : Fin 1 → M ↦ owner (v 0)))
    (hlist : IsPrefixFreeList K c k) (hE : ∀ h < k, owner h < E)
    (hbudget : ∀ e < E, ∀ L : M, ListLengthBound K c k L →
      ∀ A : M, IsGroupCoverMask K c k L owner e A →
        exp2 (i + e + 1) * cardMask (exp2 L) A ≤ exp2 L) :
    KraftBound i K c k := by
  intro L hL A hA
  obtain ⟨J, _hJ, hJs, F, hF, hsum, heq⟩ :=
    exists_groupCover_sum hI0 K c k L E owner howner hlist hE A hA
  rw [← heq]
  exact internal_dyadic_geometric_bound hI0 hF hsum
    (fun e he ↦ hbudget e he L hL (J e) (hJs e))

end Pigeonhole_Principle.BinaryString
