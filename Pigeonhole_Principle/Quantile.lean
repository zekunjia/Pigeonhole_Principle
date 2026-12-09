module

public import Pigeonhole_Principle.WeightedDistribution
public import Pigeonhole_Principle.Cuts
import Mathlib.Data.Nat.Find

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace CodedWeight

variable {B A : M}

theorem exists_quantile_window (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) (K c : M) (_hc : c < exp2 (K * B))
    {I : Set M} (hI : IsCut I) (k : ℕ) (_hk : 1 ≤ k) (hpos : 0 < μ.norm) :
    ∃ a : M, a ∈ I ∧ ∃ b : M, b ∉ I ∧ ∃ C : M,
      μ.IsValueWindow K c a b C ∧ (k : M) * cardMask μ.copyBound C < μ.norm := by
  classical
  obtain ⟨g, hg, hgs⟩ := μ.exists_value_prefix_function hI0 K c
  let Λ : (Fin 1 → M) → M := fun v ↦ cardMask μ.copyBound (g v)
  have hΛ : Delta0Function Λ := Delta0Function.card hI0 (.const μ.copyBound) hg
  let P : ℕ → Prop := fun j ↦ ∃ a : M, a ∈ I ∧ (j : M) * μ.norm ≤ (k : M) * Λ ![a]
  have hP0 : P 0 := by
    obtain ⟨a, ha⟩ := hI.nonempty
    exact ⟨a, ha, by simp only [Nat.cast_zero, zero_mul]; exact zero_le⟩
  let j := Nat.findGreatest P k
  have hjk : j ≤ k := Nat.findGreatest_le k
  obtain ⟨a, ha, hja⟩ := Nat.findGreatest_spec (Nat.zero_le k) hP0
  have hpred (b : M) (hb : b ∉ I) : ∃ t : M, b = t + 1 ∧ a ≤ t := by
    have hab := hI.lt_of_mem_of_notMem ha hb
    have hbpos : 0 < b := lt_of_le_of_lt zero_le hab
    obtain ⟨t, ht⟩ := exists_add_of_le
      (show (1 : M) ≤ b by simpa using add_one_le_iff.mpr hbpos)
    have hbt : b = t + 1 := by simpa only [add_comm] using ht
    exact ⟨t, hbt, lt_add_one_iff.mp (hbt ▸ hab)⟩
  by_cases heq : j = k
  · obtain ⟨b, hb⟩ := hI.proper
    obtain ⟨t, hbt, hat⟩ := hpred b hb
    obtain ⟨C, hC⟩ := μ.exists_value_window hI0 K c a b
    have hpart := μ.value_window_partition hI0 hat (hgs a) (hgs t) (hbt ▸ hC)
    change Λ ![a] + cardMask μ.copyBound C = Λ ![t] at hpart
    have hbound : (k : M) * Λ ![a] + (k : M) * cardMask μ.copyBound C ≤
        (k : M) * μ.norm := by
      rw [← mul_add, hpart]
      exact mul_le_mul_of_nonneg_left (μ.value_prefix_le_norm hI0 (hgs t)) zero_le
    have hja' : (k : M) * μ.norm ≤ (k : M) * Λ ![a] := by
      change (j : M) * μ.norm ≤ (k : M) * Λ ![a] at hja
      simpa only [heq] using hja
    have hzero : (k : M) * cardMask μ.copyBound C ≤ 0 := by
      apply (add_le_add_iff_left ((k : M) * Λ ![a])).mp
      simpa only [add_zero] using hbound.trans hja'
    exact ⟨a, ha, b, hb, C, hC, lt_of_le_of_lt hzero hpos⟩
  · have hjlt : j < k := lt_of_le_of_ne hjk heq
    have hsucc : j + 1 ≤ k := Nat.add_one_le_iff.mpr hjlt
    have hthreshold : Delta0Definable (fun v : Fin 1 → M ↦
        ((j + 1 : ℕ) : M) * μ.norm ≤ (k : M) * Λ v) :=
      (Delta0Function.const (((j + 1 : ℕ) : M) * μ.norm)).le
        ((Delta0Function.const (k : M)).mul hΛ)
    have hex : ∃ b : M, ((j + 1 : ℕ) : M) * μ.norm ≤ (k : M) * Λ ![b] := by
      refine ⟨exp2 K, ?_⟩
      have hfull : Λ ![exp2 K] = μ.norm := μ.value_prefix_full hI0 (hgs (exp2 K))
      rw [hfull]
      exact mul_le_mul_of_nonneg_right
        (ExpArith.natCast_strictMono.monotone hsucc) zero_le
    obtain ⟨b, hb, hleast⟩ := hthreshold.exists_least hI0 hex
    have hbI : b ∉ I := by
      intro hbmem
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self j) hsucc ⟨b, hbmem, hb⟩
    obtain ⟨t, hbt, hat⟩ := hpred b hbI
    have htb : t < b := by rw [hbt]; exact ExpArith.lt_add_one t
    have hbelow : (k : M) * Λ ![t] < ((j + 1 : ℕ) : M) * μ.norm :=
      lt_of_not_ge (hleast t htb)
    obtain ⟨C, hC⟩ := μ.exists_value_window hI0 K c a b
    have hpart := μ.value_window_partition hI0 hat (hgs a) (hgs t) (hbt ▸ hC)
    change Λ ![a] + cardMask μ.copyBound C = Λ ![t] at hpart
    have hsmall : (j : M) * μ.norm + (k : M) * cardMask μ.copyBound C <
        (j : M) * μ.norm + μ.norm := by
      calc
        (j : M) * μ.norm + (k : M) * cardMask μ.copyBound C ≤
            (k : M) * Λ ![a] + (k : M) * cardMask μ.copyBound C :=
          add_le_add hja le_rfl
        _ = (k : M) * Λ ![t] := by rw [← mul_add, hpart]
        _ < ((j + 1 : ℕ) : M) * μ.norm := hbelow
        _ = (j : M) * μ.norm + μ.norm := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ⟨a, ha, b, hbI, C, hC, (add_lt_add_iff_left ((j : M) * μ.norm)).mp hsmall⟩

theorem exists_quantile (hI0 : ModelsISigma 0 M ∅)
    (μ : CodedWeight B A) (K c : M) (hc : c < exp2 (K * B))
    {I : Set M} (hI : IsCut I) (k : ℕ) (hk : 1 ≤ k) (hpos : 0 < μ.norm) :
    ∃ a : M, a ∈ I ∧ ∃ b : M, b ∉ I ∧ ∃ E C L d : M,
      μ.IsValueInterval K c a b E ∧ μ.IsValueWindow K c a b C ∧
      CodedRowSum B E μ.width μ.row L d ∧
      seqAt L d B = cardMask μ.copyBound C ∧ (k : M) * seqAt L d B < μ.norm := by
  obtain ⟨a, ha, b, hb, C, hC, hsmall⟩ := μ.exists_quantile_window hI0 K c hc hI k hk hpos
  obtain ⟨E, hE⟩ := μ.exists_value_interval hI0 K c a b
  obtain ⟨L, d, hd, heq⟩ := μ.value_window_sum hI0 hE hC
  exact ⟨a, ha, b, hb, E, C, L, d, hE, hC, hd, heq, heq ▸ hsmall⟩

end CodedWeight

theorem coded_cardinality_quantile (hI0 : ModelsISigma 0 M ∅)
    (B A K c : M) (hc : c < exp2 (K * B))
    {I : Set M} (hI : IsCut I) (k : ℕ) (hk : 1 ≤ k) (hpos : 0 < cardMask B A) :
    ∃ a : M, a ∈ I ∧ ∃ b : M, b ∉ I ∧ ∃ E < exp2 B,
      (∀ x < B, bitM E x = 1 ↔
        bitM A x = 1 ∧ a < seqAt K c x ∧ seqAt K c x < b) ∧
      (k : M) * cardMask B E < cardMask B A := by
  obtain ⟨μ, hu, hnorm⟩ := CodedWeight.exists_unit hI0 B A
  obtain ⟨a, ha, b, hb, C, hC, hsmall⟩ := μ.exists_quantile_window hI0 K c hc hI k hk
    (by rwa [hnorm])
  obtain ⟨E, hE⟩ := μ.exists_value_interval hI0 K c a b
  rw [μ.value_window_unit_card hI0 hu hE hC, hnorm] at hsmall
  exact ⟨a, ha, b, hb, E, hE.1, hE.2, hsmall⟩

theorem coded_cardinality_quantile_avoiding (hI0 : ModelsISigma 0 M ∅)
    (B A K c : M) (hc : c < exp2 (K * B))
    {I : Set M} (hI : IsCut I) (k : ℕ) (hk : 1 ≤ k) (hpos : 0 < cardMask B A) :
    ∃ a : M, a ∈ I ∧ ∃ b : M, b ∉ I ∧ ∃ S < exp2 B, ∃ E < exp2 B,
      (∀ x < B, bitM S x = 1 ↔
        bitM A x = 1 ∧ (seqAt K c x ≤ a ∨ b ≤ seqAt K c x)) ∧
      (∀ x < B, bitM E x = 1 ↔
        bitM A x = 1 ∧ a < seqAt K c x ∧ seqAt K c x < b) ∧
      cardMask B S + cardMask B E = cardMask B A ∧
      (k : M) * cardMask B E < cardMask B A := by
  obtain ⟨a, ha, b, hb, E, hE, hes, hsmall⟩ :=
    coded_cardinality_quantile hI0 B A K c hc hI k hk hpos
  have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K c (v 0)) :=
    Delta0Function.seq hI0 (.const K) (.const c) (.var 0)
  have hp := ((Delta0Function.bit hI0 (.const A) (.var 0)).eq (.const 1)).and
    ((hf.le (.const a)).or ((Delta0Function.const b).le hf))
  obtain ⟨S, hS, hss⟩ := hp.exists_bitmask hI0 B
  refine ⟨a, ha, b, hb, S, hS, E, hE, hss, hes, ?_, hsmall⟩
  apply cardMask_partition hI0
  intro x hx
  have hcomp : bitM S x = 1 ↔ bitM A x = 1 ∧ ¬ (bitM E x = 1) := by
    rw [hss x hx, hes x hx]
    constructor
    · rintro ⟨hmem, hlo | hhi⟩
      · exact ⟨hmem, fun ⟨_, haf, _⟩ ↦ not_lt_of_ge hlo haf⟩
      · exact ⟨hmem, fun ⟨_, _, hfb⟩ ↦ not_lt_of_ge hhi hfb⟩
    · rintro ⟨hmem, hnot⟩
      refine ⟨hmem, ?_⟩
      by_cases hlo : seqAt K c x ≤ a
      · exact Or.inl hlo
      · exact Or.inr (le_of_not_gt (fun hhi ↦ hnot ⟨hmem, lt_of_not_ge hlo, hhi⟩))
  have hsub : bitM E x = 1 → bitM A x = 1 := fun h ↦ ((hes x hx).mp h).1
  rcases bitM_eq_zero_or_one hI0 S x with hs | hs <;>
    rcases bitM_eq_zero_or_one hI0 E x with he | he <;>
    rcases bitM_eq_zero_or_one hI0 A x with hm | hm <;> simp_all

end Pigeonhole_Principle
