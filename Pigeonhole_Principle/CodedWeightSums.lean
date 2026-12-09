module

public import Pigeonhole_Principle.CodedWeights
public import Pigeonhole_Principle.CardinalPartitions
public import Pigeonhole_Principle.BitmaskFunction

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem cardMask_congr_of_one_iff (hI0 : ModelsISigma 0 M ∅) (B A D : M)
    (h : ∀ x < B, bitM A x = 1 ↔ bitM D x = 1) :
    cardMask B A = cardMask B D := by
  apply cardMask_congr hI0
  intro x hx
  have hx' := h x hx
  rcases bitM_eq_zero_or_one hI0 A x with hA | hA <;>
    rcases bitM_eq_zero_or_one hI0 D x with hD | hD <;> simp_all

namespace CodedWeight

variable {B A : M}

def IsPrefix (μ : CodedWeight B A) (x D : M) : Prop :=
  D < exp2 μ.copyBound ∧ ∀ p < μ.copyBound,
    bitM D p = 1 ↔ bitM μ.copies p = 1 ∧ mUnpair1 p < x

theorem prefix_zero_card (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A)
    {D : M} (hD : μ.IsPrefix 0 D) : cardMask μ.copyBound D = 0 := by
  rw [← cardMask_zero hI0 μ.copyBound]
  apply cardMask_congr_of_one_iff hI0
  intro p hp
  rw [hD.2 p hp, bitM_zero]
  simp only [zero_ne_one, iff_false, not_and]
  exact fun _ ↦ not_lt_of_ge zero_le

theorem prefix_full_card (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A)
    {D : M} (hD : μ.IsPrefix B D) : cardMask μ.copyBound D = μ.norm := by
  apply cardMask_congr_of_one_iff hI0
  intro p hp
  rw [hD.2 p hp]
  exact ⟨And.left, fun h ↦ ⟨h, (μ.mem_owner hp h).1⟩⟩

theorem prefix_succ_card (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A)
    {x D E : M} (hx : x < B) (hD : μ.IsPrefix x D) (hE : μ.IsPrefix (x + 1) E) :
    cardMask μ.copyBound E = cardMask μ.copyBound D + bitM A x * μ.value x := by
  rcases bitM_eq_zero_or_one hI0 A x with hz | ho
  · rw [hz, zero_mul, add_zero]
    apply cardMask_congr_of_one_iff hI0
    intro p hp
    rw [hE.2 p hp, hD.2 p hp]
    constructor
    · rintro ⟨hmem, hpx⟩
      refine ⟨hmem, ?_⟩
      rcases lt_or_eq_of_le (lt_add_one_iff.mp hpx) with hlt | heq
      · exact hlt
      · have hbit := (μ.mem_owner hp hmem).2
        rw [heq, hz] at hbit
        exact (zero_ne_one hbit).elim
    · rintro ⟨hmem, hpx⟩
      exact ⟨hmem, lt_trans hpx (ExpArith.lt_add_one _)⟩
  · obtain ⟨F, _, hFs, hFc⟩ := μ.fibre_cardinality hI0 x hx ho
    have hpart : cardMask μ.copyBound D + cardMask μ.copyBound F =
        cardMask μ.copyBound E := by
      apply cardMask_partition hI0
      intro p hp
      have hiff : bitM E p = 1 ↔ bitM D p = 1 ∨ bitM F p = 1 := by
        rw [hE.2 p hp, hD.2 p hp, hFs p hp]
        constructor
        · rintro ⟨hmem, hpx⟩
          rcases lt_or_eq_of_le (lt_add_one_iff.mp hpx) with hlt | heq
          · exact Or.inl ⟨hmem, hlt⟩
          · exact Or.inr ⟨hmem, heq⟩
        · rintro (⟨hmem, hlt⟩ | ⟨hmem, heq⟩)
          · exact ⟨hmem, lt_trans hlt (ExpArith.lt_add_one _)⟩
          · exact ⟨hmem, heq.symm ▸ ExpArith.lt_add_one x⟩
      have hdisj : ¬ (bitM D p = 1 ∧ bitM F p = 1) := by
        rintro ⟨hd, hf⟩
        have hlt := ((hD.2 p hp).mp hd).2
        have heq := ((hFs p hp).mp hf).2
        exact (ne_of_lt hlt) heq
      rcases bitM_eq_zero_or_one hI0 D p with hd | hd <;>
        rcases bitM_eq_zero_or_one hI0 F p with hf | hf <;>
        rcases bitM_eq_zero_or_one hI0 E p with he | he <;> simp_all
    simpa only [ho, one_mul, hFc] using hpart.symm

def IsSumTrace (μ : CodedWeight B A) (K c : M) : Prop :=
  c < exp2 (K * (B + 1)) ∧ seqAt K c 0 = 0 ∧
    ∀ x < B, seqAt K c (x + 1) = seqAt K c x + bitM A x * μ.value x

theorem exists_sum_trace (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A) :
    ∃ K c : M, μ.IsSumTrace K c ∧ seqAt K c B = μ.norm := by
  have hpref : Delta0Definable (fun v : Fin 2 → M ↦
      bitM μ.copies (v 1) = 1 ∧ mUnpair1 (v 1) < v 0) :=
    ((Delta0Function.bit hI0 (.const μ.copies) (.var 1)).eq (.const 1)).and
      ((Delta0Function.unpairLeft hI0 (.var 1)).lt (.var 0))
  obtain ⟨g, hg, hgb, hgs⟩ := hpref.exists_bitmask_function hI0 μ.copyBound
  have hprefix (x : M) : μ.IsPrefix x (g ![x]) :=
    ⟨hgb _, fun p hp ↦ hgs ![x] p hp⟩
  have hsum : Delta0Function (fun v : Fin 1 → M ↦ cardMask μ.copyBound (g v)) :=
    Delta0Function.card hI0 (.const μ.copyBound) hg
  obtain ⟨c, hc, hs⟩ := hsum.exists_seq_code hI0 (μ.copyBound + 1) (B + 1)
    (fun x _ ↦ lt_of_le_of_lt (cardMask_le hI0 _ _)
      (lt_trans (ExpArith.lt_add_one _) (ExpArith.lt_exp2 _)))
  refine ⟨μ.copyBound + 1, c, ⟨hc, ?_, ?_⟩, ?_⟩
  · rw [hs 0 (lt_of_le_of_lt zero_le (ExpArith.lt_add_one B))]
    exact μ.prefix_zero_card hI0 (hprefix 0)
  · intro x hx
    rw [hs (x + 1) (lt_add_one_iff.mpr (add_one_le_iff.mpr hx)),
      hs x (lt_trans hx (ExpArith.lt_add_one B))]
    exact μ.prefix_succ_card hI0 hx (hprefix x) (hprefix (x + 1))
  · rw [hs B (ExpArith.lt_add_one B)]
    exact μ.prefix_full_card hI0 (hprefix B)

theorem sum_trace_endpoint (hI0 : ModelsISigma 0 M ∅) (μ : CodedWeight B A)
    {K c : M} (hc : μ.IsSumTrace K c) : seqAt K c B = μ.norm := by
  obtain ⟨L, d, hd, hnorm⟩ := μ.exists_sum_trace hI0
  have heq : seqAt K c B = seqAt L d B := by
    apply coded_trace_eq hI0 B K c L d _ _ B le_rfl
    · rw [hc.2.1, hd.2.1]
    · intro x hx hsame
      rw [hc.2.2 x hx, hd.2.2 x hx, hsame]
  exact heq.trans hnorm

theorem norm_eq_of_values (hI0 : ModelsISigma 0 M ∅) (μ ν : CodedWeight B A)
    (heq : ∀ x < B, bitM A x = 1 → μ.value x = ν.value x) : μ.norm = ν.norm := by
  obtain ⟨K, c, hc, hμ⟩ := μ.exists_sum_trace hI0
  obtain ⟨L, d, hd, hν⟩ := ν.exists_sum_trace hI0
  have hsum : seqAt K c B = seqAt L d B := by
    apply coded_trace_eq hI0 B K c L d _ _ B le_rfl
    · rw [hc.2.1, hd.2.1]
    · intro x hx hsame
      rw [hc.2.2 x hx, hd.2.2 x hx, hsame]
      rcases bitM_eq_zero_or_one hI0 A x with hz | ho
      · rw [hz, zero_mul, zero_mul]
      · rw [heq x hx ho]
  exact hμ.symm.trans (hsum.trans hν)

end CodedWeight

end Pigeonhole_Principle
