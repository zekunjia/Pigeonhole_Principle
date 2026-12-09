module

public import Pigeonhole_Principle.AllSubsetPartitionFormulas

@[expose] public section

namespace Pigeonhole_Principle.AllSubsetPartition

open ExpArith

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

noncomputable def system (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s : M) : WitnessSystem n M where
  parameters := S.parameters + 1
  formula := formula.{u} S.formula S.isPi
  isPi := formula_isPi S.formula S.isPi
  values := Fin.snoc S.values s
  bound := pairIndexBound s
  code := (SourcePartition.exists_domainCode hI0 s).choose
  code_lt := (SourcePartition.exists_domainCode hI0 s).choose_spec.1

theorem system_rel_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s q z : M) :
    (system S hI0 s).Rel q z ↔ RawRel S.Rel s q z :=
  formula_iff S.formula S.isPi hI0 S.values s q z

theorem system_rel_pair_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s a b j w : M) :
    (system S hI0 s).Rel (mPair a b) (mPair j w) ↔
      a < b ∧ b < s ∧ j < exp2 s ∧ S.Rel j w ∧ bitM j a ≠ bitM j b := by
  rw [system_rel_iff]
  simp only [RawRel, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem system_mem_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s q : M) :
    (system S hI0 s).Mem q ↔ SourcePartition.PairDomain s q := by
  change (q < pairIndexBound s ∧
    bitM (SourcePartition.exists_domainCode hI0 s).choose q = 1) ↔ _
  constructor
  · rintro ⟨hq, hbit⟩
    exact ((SourcePartition.exists_domainCode hI0 s).choose_spec.2 q hq).mp hbit
  · intro hq
    have hb := SourcePartition.pairDomain_lt_bound hI0 hq
    exact ⟨hb, ((SourcePartition.exists_domainCode hI0 s).choose_spec.2 q hb).mpr hq⟩

theorem rawRel_unordered_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s z : M) {a b : M}
    (ha : a < s) (hb : b < s) :
    RawRel S.Rel s (unorderedPair a b) z ↔
      mUnpair1 z < exp2 s ∧ S.Rel (mUnpair1 z) (mUnpair2 z) ∧
        bitM (mUnpair1 z) a ≠ bitM (mUnpair1 z) b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [unorderedPair_of_le hab.le, RawRel, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, hab, hb, true_and]
  · simp only [unorderedPair_of_le le_rfl, RawRel, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, lt_self_iff_false, ne_eq, not_true_eq_false,
      and_false]
  · rw [unorderedPair_comm]
    simp only [unorderedPair_of_le hba.le, RawRel, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, hba, ha, true_and, ne_comm]

def Verified (S : WitnessSystem n M) (s B j : M) : Prop :=
  j < exp2 s ∧ ∃ w, mPair j w < B ∧ S.Rel j w

theorem cutoff_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s B : M) {a b : M}
    (ha : a < s) (hb : b < s) :
    (system S hI0 s).Cutoff B a b ↔
      ∀ j, Verified S s B j → bitM j a = bitM j b := by
  rw [WitnessSystem.cutoff_iff]
  constructor
  · rintro (rfl | hno) j hj
    · rfl
    · by_contra hdiff
      obtain ⟨hj, w, hw, hr⟩ := hj
      apply hno
      refine ⟨mPair j w, hw, (system_rel_iff S hI0 s _ _).mpr
        ((rawRel_unordered_iff S hI0 s _ ha hb).mpr ?_)⟩
      simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hj (And.intro hr hdiff)
  · intro h
    right
    rintro ⟨z, hz, hr⟩
    obtain ⟨hj, hr, hdiff⟩ := (rawRel_unordered_iff S hI0 s z ha hb).mp
      ((system_rel_iff S hI0 s _ _).mp hr)
    exact hdiff (h _ ⟨hj, mUnpair2 z, by rwa [mPair_mUnpair hI0], hr⟩)

noncomputable def partition (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s : M) (hs : 2 ≤ s) : PartitionSystem n M where
  system := system S hI0 s
  size := s
  two_le_size := hs
  domain_iff := system_mem_iff S hI0 s
  cutoff_trans := by
    intro B a b c ha hb hc hab hbc
    apply (cutoff_iff S hI0 s B ha hc).mpr
    intro j hj
    exact ((cutoff_iff S hI0 s B ha hb).mp hab j hj).trans
      ((cutoff_iff S hI0 s B hb hc).mp hbc j hj)

theorem cut_witness (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s : M)
    (hdom : ∀ j, S.Mem j ↔ j < exp2 s) (hT : S.Total)
    {j : M} (hj : j < exp2 s) :
    ∃ z : M, ∀ a < s, ∀ b < s, bitM j a ≠ bitM j b →
      (system S hI0 s).Rel (unorderedPair a b) z := by
  obtain ⟨w, hw⟩ := hT j ((hdom j).mpr hj)
  refine ⟨mPair j w, fun a ha b hb hbit ↦ ?_⟩
  apply (system_rel_iff S hI0 s _ _).mpr
  apply (rawRel_unordered_iff S hI0 s _ ha hb).mpr
  simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
    And.intro hj (And.intro hw hbit)

theorem star_resolved (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s : M)
    (hdom : ∀ j, S.Mem j ↔ j < exp2 s) (hT : S.Total)
    {x : M} (hx : x < s) :
    ∃ B : M, ∀ y < s, y ≠ x → ∃ z < B,
      (system S hI0 s).Rel (unorderedPair x y) z := by
  obtain ⟨j, hj, hjs⟩ := ((Delta0Function.var 0).eq (.const x)).exists_bitmask hI0 s
  obtain ⟨z, hz⟩ := cut_witness S hI0 s hdom hT hj
  refine ⟨z + 1, fun y hy hne ↦ ⟨z, ExpArith.lt_add_one _, hz x hx y hy ?_⟩⟩
  have hjx : bitM j x = 1 := (hjs x hx).mpr rfl
  intro heq
  exact hne ((hjs y hy).mp (heq ▸ hjx))

theorem system_total (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (s : M)
    (hdom : ∀ j, S.Mem j ↔ j < exp2 s) (hT : S.Total) : (system S hI0 s).Total := by
  intro q hq
  obtain ⟨a, b, hab, hb, rfl⟩ := (system_mem_iff S hI0 s q).mp hq
  obtain ⟨B, hB⟩ := star_resolved S hI0 s hdom hT (lt_trans hab hb)
  obtain ⟨z, _hz, hr⟩ := hB b hb (ne_of_gt hab)
  exact ⟨z, by simpa only [unorderedPair_of_le hab.le] using hr⟩

end Pigeonhole_Principle.AllSubsetPartition
