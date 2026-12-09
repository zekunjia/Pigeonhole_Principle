module

public import Pigeonhole_Principle.BinaryCylinderCounting

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

open ExpArith

variable {M : Type*} [ExpArith M]

def IsStringList (K c k : M) : Prop :=
  c < exp2 (K * k) ∧ ∀ h < k, Valid (seqAt K c h)

def IsPrefixFreeList (K c k : M) : Prop :=
  IsStringList K c k ∧ ∀ h < k, ∀ j < k, h ≠ j →
    ¬ Prefix (seqAt K c h) (seqAt K c j)

def ListLengthBound (K c k L : M) : Prop :=
  ∀ h < k, length (seqAt K c h) ≤ L

def IsListCoverMask (K c k L A : M) : Prop :=
  A < exp2 (exp2 L) ∧ ∀ u < exp2 L,
    bitM A u = 1 ↔ ∃ h < k, Prefix (seqAt K c h) (mk L u)

def KraftBound (i K c k : M) : Prop :=
  ∀ L : M, ListLengthBound K c k L → ∀ A : M, IsListCoverMask K c k L A →
    exp2 i * cardMask (exp2 L) A ≤ exp2 L

theorem exists_listCoverMask (hI0 : ModelsISigma 0 M ∅) (K c k L : M) :
    ∃ A : M, IsListCoverMask K c k L A := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      Prefix (seqAt K c (v 1)) (mk L (v 0))) :=
    (prefix_definable hI0).comp
      ![fun v ↦ seqAt K c (v 1), fun v ↦ mk L (v 0)]
      (by intro i; fin_cases i
          · exact .seq hI0 (.const K) (.const c) (.var 1)
          · exact .pair hI0 (.const L) (.var 0))
  exact (hp.bounded_ex (.const k)).exists_bitmask hI0 (exp2 L)

theorem listCoverMask_unique (hI0 : ModelsISigma 0 M ∅)
    {K c k L A D : M} (hA : IsListCoverMask K c k L A)
    (hD : IsListCoverMask K c k L D) : A = D := by
  apply bitmask_ext hI0 hA.1 hD.1
  intro u hu
  exact bitM_eq_of_one_iff hI0 A D u ((hA.2 u hu).trans (hD.2 u hu).symm)

theorem IsPrefixFreeList.entries_injective {K c k : M}
    (h : IsPrefixFreeList K c k) {i j : M} (hi : i < k) (hj : j < k)
    (heq : seqAt K c i = seqAt K c j) : i = j := by
  by_contra hne
  apply h.2 i hi j hj hne
  rw [heq]
  exact prefix_refl (h.1.2 j hj)

theorem IsPrefixFreeList.unique_cover {K c k L u : M}
    (h : IsPrefixFreeList K c k) {i j : M} (hi : i < k) (hj : j < k)
    (hip : Prefix (seqAt K c i) (mk L u))
    (hjp : Prefix (seqAt K c j) (mk L u)) : i = j := by
  by_contra hne
  exact (hip.comparable hjp).elim (h.2 i hi j hj hne) (h.2 j hj i hi (Ne.symm hne))

theorem KraftBound.mono {i j K c k : M} (h : KraftBound j K c k) (hij : i ≤ j) :
    KraftBound i K c k := by
  intro L hL A hA
  exact le_trans (mul_le_mul_of_nonneg_right (exp2_mono hij) zero_le) (h L hL A hA)

theorem KraftBound.zero_length (hI0 : ModelsISigma 0 M ∅) (i K c : M) :
    KraftBound i K c 0 := by
  intro L _ A hA
  have hc : cardMask (exp2 L) A = 0 := by
    calc
      cardMask (exp2 L) A = cardMask (exp2 L) 0 := by
        apply cardMask_congr hI0
        intro u hu
        rw [bitM_zero]
        rcases bitM_eq_zero_or_one hI0 A u with hz | ho
        · exact hz
        · obtain ⟨j, hj, _⟩ := (hA.2 u hu).mp ho
          exact (not_lt_of_ge zero_le hj).elim
      _ = 0 := cardMask_zero hI0 _
  rw [hc, mul_zero]
  exact zero_le

theorem singleton_list (hI0 : ModelsISigma 0 M ∅) {σ : M} (hσ : Valid σ) :
    ∃ K c : M, IsPrefixFreeList K c 1 ∧ ∀ h < (1 : M), seqAt K c h = σ := by
  obtain ⟨c, hc, hcs⟩ := (Delta0Function.const σ : Delta0Function
    (fun _ : Fin 1 → M ↦ σ)).exists_seq_code hI0 (σ + 1) 1
      (fun _ _ ↦ lt_trans (ExpArith.lt_add_one σ) (lt_exp2 (σ + 1)))
  refine ⟨σ + 1, c, ⟨⟨hc, ?_⟩, ?_⟩, hcs⟩
  · intro h hh
    rw [hcs h hh]
    exact hσ
  · intro h hh j hj hne
    have hh0 : h = 0 := le_antisymm (lt_add_one_iff.mp (by simpa only [zero_add] using hh)) zero_le
    have hj0 : j = 0 := le_antisymm (lt_add_one_iff.mp (by simpa only [zero_add] using hj)) zero_le
    exact (hne (hh0.trans hj0.symm)).elim

theorem singleton_Kraft_iff (hI0 : ModelsISigma 0 M ∅)
    {i K c σ : M} (hσ : Valid σ)
    (hentry : ∀ h < (1 : M), seqAt K c h = σ) :
    KraftBound i K c 1 ↔ i ≤ length σ := by
  constructor
  · intro hK
    obtain ⟨A, hA⟩ := exists_levelCylinderMask hI0 σ (length σ)
    have hc : IsListCoverMask K c 1 (length σ) A := by
      refine ⟨hA.1, fun u hu ↦ (hA.2 u hu).trans ?_⟩
      constructor
      · exact fun hp ↦ ⟨0, one_pos, by simpa only [hentry 0 one_pos] using hp⟩
      · rintro ⟨h, hh, hp⟩
        simpa only [hentry h hh] using hp
    have hle := hK (length σ) (fun h hh ↦ by rw [hentry h hh]) A hc
    rw [levelCylinder_card hI0 hσ le_rfl hA, subM_self, exp2_zero, mul_one] at hle
    exact exp2_strictMono.le_iff_le.mp hle
  · intro hilen L hL A hA
    have hlen : length σ ≤ L := by simpa only [hentry 0 one_pos] using hL 0 one_pos
    have hc : IsLevelCylinderMask σ L A := by
      refine ⟨hA.1, fun u hu ↦ (hA.2 u hu).trans ?_⟩
      constructor
      · rintro ⟨h, hh, hp⟩
        simpa only [hentry h hh] using hp
      · exact fun hp ↦ ⟨0, one_pos, by simpa only [hentry 0 one_pos] using hp⟩
    rw [levelCylinder_card hI0 hσ hlen hc]
    calc exp2 i * exp2 (subM L (length σ)) ≤
        exp2 (length σ) * exp2 (subM L (length σ)) :=
          mul_le_mul_of_nonneg_right (exp2_mono hilen) zero_le
      _ = exp2 L := by rw [← exp2_add, add_subM_cancel hlen]

end Pigeonhole_Principle.BinaryString
