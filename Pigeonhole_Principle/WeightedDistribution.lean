module

public import Pigeonhole_Principle.CodedWeightSums
public import Pigeonhole_Principle.UnitWeights
public import Pigeonhole_Principle.WitnessWeightSums

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace CodedWeight

variable {B A : M}

def IsValuePrefix (μ : CodedWeight B A) (K c x C : M) : Prop :=
  C < exp2 μ.copyBound ∧ ∀ p < μ.copyBound,
    bitM C p = 1 ↔ bitM μ.copies p = 1 ∧ seqAt K c (mUnpair1 p) ≤ x

def IsValueWindow (μ : CodedWeight B A) (K c a b C : M) : Prop :=
  C < exp2 μ.copyBound ∧ ∀ p < μ.copyBound,
    bitM C p = 1 ↔ bitM μ.copies p = 1 ∧
      a < seqAt K c (mUnpair1 p) ∧ seqAt K c (mUnpair1 p) < b

def IsValueInterval (_μ : CodedWeight B A) (K c a b E : M) : Prop :=
  E < exp2 B ∧ ∀ x < B,
    bitM E x = 1 ↔ bitM A x = 1 ∧ a < seqAt K c x ∧ seqAt K c x < b

theorem exists_value_prefix_function (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) (K c : M) :
    ∃ g : (Fin 1 → M) → M, Delta0Function g ∧
      ∀ x : M, μ.IsValuePrefix K c x (g ![x]) := by
  have hp : Delta0Definable (fun v : Fin 2 → M ↦
      bitM μ.copies (v 1) = 1 ∧ seqAt K c (mUnpair1 (v 1)) ≤ v 0) :=
    ((Delta0Function.bit hI0 (.const μ.copies) (.var 1)).eq (.const 1)).and
      ((Delta0Function.seq hI0 (.const K) (.const c)
        (Delta0Function.unpairLeft hI0 (.var 1))).le (.var 0))
  obtain ⟨g, hg, hgb, hgs⟩ := hp.exists_bitmask_function hI0 μ.copyBound
  exact ⟨g, hg, fun x ↦ ⟨hgb _, fun p hp ↦ hgs ![x] p hp⟩⟩

theorem exists_value_window (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) (K c a b : M) :
    ∃ C : M, μ.IsValueWindow K c a b C := by
  have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K c (mUnpair1 (v 0))) :=
    Delta0Function.seq hI0 (.const K) (.const c) (Delta0Function.unpair1 hI0)
  have hp := ((Delta0Function.bit hI0 (.const μ.copies) (.var 0)).eq (.const 1)).and
    (((Delta0Function.const a).lt hf).and (hf.lt (.const b)))
  exact hp.exists_bitmask hI0 μ.copyBound

theorem exists_value_interval (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) (K c a b : M) :
    ∃ E : M, μ.IsValueInterval K c a b E := by
  have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K c (v 0)) :=
    Delta0Function.seq hI0 (.const K) (.const c) (.var 0)
  have hp := ((Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1)).and
    (((Delta0Function.const a).lt hf).and (hf.lt (.const b)))
  exact hp.exists_bitmask hI0 B

theorem value_prefix_le_norm (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) {K c x C : M} (hC : μ.IsValuePrefix K c x C) :
    cardMask μ.copyBound C ≤ μ.norm := by
  apply cardMask_le_of_bits_le hI0
  intro p hp
  rcases bitM_eq_zero_or_one hI0 C p with hz | ho
  · rw [hz]; exact zero_le
  · rw [ho, ((hC.2 p hp).mp ho).1]

theorem value_prefix_full (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) {K c C : M}
    (hC : μ.IsValuePrefix K c (exp2 K) C) :
    cardMask μ.copyBound C = μ.norm := by
  apply cardMask_congr_of_one_iff hI0
  intro p hp
  rw [hC.2 p hp]
  exact ⟨And.left, fun h ↦ ⟨h, (seqAt_lt hI0 K c _).le⟩⟩

theorem value_window_partition (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) {K c a t D E C : M} (hat : a ≤ t)
    (hD : μ.IsValuePrefix K c a D) (hE : μ.IsValuePrefix K c t E)
    (hC : μ.IsValueWindow K c a (t + 1) C) :
    cardMask μ.copyBound D + cardMask μ.copyBound C = cardMask μ.copyBound E := by
  apply cardMask_partition hI0
  intro p hp
  have hiff : bitM E p = 1 ↔ bitM D p = 1 ∨ bitM C p = 1 := by
    rw [hE.2 p hp, hD.2 p hp, hC.2 p hp]
    constructor
    · rintro ⟨hmem, hft⟩
      rcases le_or_gt (seqAt K c (mUnpair1 p)) a with hfa | haf
      · exact Or.inl ⟨hmem, hfa⟩
      · exact Or.inr ⟨hmem, haf, lt_add_one_iff.mpr hft⟩
    · rintro (⟨hmem, hfa⟩ | ⟨hmem, _, hft⟩)
      · exact ⟨hmem, hfa.trans hat⟩
      · exact ⟨hmem, lt_add_one_iff.mp hft⟩
  have hdisj : ¬ (bitM D p = 1 ∧ bitM C p = 1) := by
    rintro ⟨hd, hc⟩
    exact not_lt_of_ge ((hD.2 p hp).mp hd).2 ((hC.2 p hp).mp hc).2.1
  rcases bitM_eq_zero_or_one hI0 D p with hd | hd <;>
    rcases bitM_eq_zero_or_one hI0 C p with hc | hc <;>
    rcases bitM_eq_zero_or_one hI0 E p with he | he <;> simp_all

def valueIntervalWeight (μ : CodedWeight B A) {K c a b E C : M}
    (hE : μ.IsValueInterval K c a b E) (hC : μ.IsValueWindow K c a b C) :
    CodedWeight B E := by
  refine ⟨μ.width, μ.row, μ.row_lt, C, hC.1, ?_⟩
  intro p hp
  rw [hC.2 p hp]
  constructor
  · rintro ⟨hcopy, hlo, hhi⟩
    obtain ⟨hx, hmem, hj⟩ := (μ.copies_spec p hp).mp hcopy
    exact ⟨hx, (hE.2 _ hx).mpr ⟨hmem, hlo, hhi⟩, hj⟩
  · rintro ⟨hx, hmem, hj⟩
    obtain ⟨hmem', hlo, hhi⟩ := (hE.2 _ hx).mp hmem
    exact ⟨(μ.copies_spec p hp).mpr ⟨hx, hmem', hj⟩, hlo, hhi⟩

theorem value_window_sum (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) {K c a b E C : M}
    (hE : μ.IsValueInterval K c a b E) (hC : μ.IsValueWindow K c a b C) :
    ∃ L d : M, CodedRowSum B E μ.width μ.row L d ∧
      seqAt L d B = cardMask μ.copyBound C :=
  (μ.valueIntervalWeight hE hC).exists_sum_trace hI0

theorem value_window_unit_card (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) (hu : ∀ x < B, μ.value x = 1)
    {K c a b E C : M} (hE : μ.IsValueInterval K c a b E)
    (hC : μ.IsValueWindow K c a b C) :
    cardMask μ.copyBound C = cardMask B E :=
  (μ.valueIntervalWeight hE hC).norm_eq_card_of_unit hI0 hu

end CodedWeight

end Pigeonhole_Principle
