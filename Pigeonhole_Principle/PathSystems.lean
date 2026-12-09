module

public import Pigeonhole_Principle.PathSystemFormulas

@[expose] public section

namespace Pigeonhole_Principle.PathSystem

open ExpArith

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

noncomputable def system (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g : M) : WitnessSystem n M where
  parameters := S.parameters + 1
  formula := formula.{u} S.formula S.isPi
  isPi := formula_isPi S.formula S.isPi
  values := Fin.snoc S.values g
  bound := pairIndexBound (g + 1)
  code := (SourcePartition.exists_domainCode hI0 (g + 1)).choose
  code_lt := (SourcePartition.exists_domainCode hI0 (g + 1)).choose_spec.1

theorem system_rel_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g q z : M) :
    (system S hI0 g).Rel q z ↔ RawRel S.Rel g q z :=
  formula_iff S.formula S.isPi hI0 S.values g q z

theorem system_rel_pair_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g a b x w : M) :
    (system S hI0 g).Rel (mPair a b) (mPair x w) ↔
      a < b ∧ b < g + 1 ∧ a ≤ x ∧ x < b ∧ S.Rel x w := by
  rw [system_rel_iff]
  simp only [RawRel, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem system_mem_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g q : M) :
    (system S hI0 g).Mem q ↔ SourcePartition.PairDomain (g + 1) q := by
  change (q < pairIndexBound (g + 1) ∧
    bitM (SourcePartition.exists_domainCode hI0 (g + 1)).choose q = 1) ↔ _
  constructor
  · rintro ⟨hq, hbit⟩
    exact ((SourcePartition.exists_domainCode hI0 (g + 1)).choose_spec.2 q hq).mp hbit
  · intro hq
    have hb := SourcePartition.pairDomain_lt_bound hI0 hq
    exact ⟨hb, ((SourcePartition.exists_domainCode hI0 (g + 1)).choose_spec.2 q hb).mpr hq⟩

theorem not_prefix_iff {a b x : M} (hab : a < b) :
    ¬ (x < a ↔ x < b) ↔ a ≤ x ∧ x < b := by
  constructor
  · intro h
    have hxa : ¬ x < a := fun hxa ↦ h ⟨fun _ ↦ lt_trans hxa hab, fun _ ↦ hxa⟩
    have hxb : x < b := by
      by_contra hx
      exact h ⟨fun hxa ↦ (hx (lt_trans hxa hab)).elim, fun hxb ↦ (hx hxb).elim⟩
    exact ⟨le_of_not_gt hxa, hxb⟩
  · rintro ⟨hax, hxb⟩ h
    exact not_lt_of_ge hax (h.mpr hxb)

theorem rawRel_unordered_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g z : M) {a b : M}
    (ha : a < g + 1) (hb : b < g + 1) :
    RawRel S.Rel g (unorderedPair a b) z ↔
      S.Rel (mUnpair1 z) (mUnpair2 z) ∧
        ¬ (mUnpair1 z < a ↔ mUnpair1 z < b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [unorderedPair_of_le hab.le, RawRel, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, hab, hb, true_and, not_prefix_iff hab]
    tauto
  · simp only [unorderedPair_of_le le_rfl, RawRel, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, lt_self_iff_false, false_and, iff_self, not_true_eq_false,
      and_false]
  · rw [unorderedPair_comm]
    simp only [unorderedPair_of_le hba.le, RawRel, mUnpair1_mPair hI0,
      mUnpair2_mPair hI0, hba, ha, true_and]
    rw [iff_comm (a := mUnpair1 z < a), not_prefix_iff hba]
    tauto

def Verified (S : WitnessSystem n M) (B x : M) : Prop :=
  ∃ w : M, mPair x w < B ∧ S.Rel x w

theorem cutoff_iff (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g B : M) {a b : M}
    (ha : a < g + 1) (hb : b < g + 1) :
    (system S hI0 g).Cutoff B a b ↔
      ∀ x, Verified S B x → (x < a ↔ x < b) := by
  rw [WitnessSystem.cutoff_iff]
  constructor
  · rintro (rfl | hno) x hx
    · rfl
    · by_contra hdiff
      obtain ⟨w, hw, hr⟩ := hx
      apply hno
      refine ⟨mPair x w, hw, (system_rel_iff S hI0 g _ _).mpr
        ((rawRel_unordered_iff S hI0 g _ ha hb).mpr ?_)⟩
      simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hr hdiff
  · intro h
    right
    rintro ⟨z, hz, hr⟩
    obtain ⟨hr, hdiff⟩ := (rawRel_unordered_iff S hI0 g z ha hb).mp
      ((system_rel_iff S hI0 g _ _).mp hr)
    exact hdiff (h _ ⟨mUnpair2 z, by rwa [mPair_mUnpair hI0], hr⟩)

noncomputable def partition (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g : M) (hg : 0 < g) : PartitionSystem n M where
  system := system S hI0 g
  size := g + 1
  two_le_size := by
    have hg1 : 1 ≤ g := by simpa only [zero_add] using (add_one_le_iff.mpr hg)
    have h := add_le_add_right hg1 1
    simpa only [one_add_one_eq_two, add_comm] using h
  domain_iff := system_mem_iff S hI0 g
  cutoff_trans := by
    intro B a b c ha hb hc hab hbc
    apply (cutoff_iff S hI0 g B ha hc).mpr
    intro x hx
    exact ((cutoff_iff S hI0 g B ha hb).mp hab x hx).trans
      ((cutoff_iff S hI0 g B hb hc).mp hbc x hx)

theorem system_total (S : WitnessSystem n M)
    (hI0 : ModelsISigma 0 M ∅) (g : M)
    (hdom : ∀ x, S.Mem x ↔ x < g) (hT : S.Total) : (system S hI0 g).Total := by
  intro q hq
  obtain ⟨a, b, hab, hb, rfl⟩ := (system_mem_iff S hI0 g q).mp hq
  have hag : a < g := lt_of_lt_of_le hab (lt_add_one_iff.mp hb)
  obtain ⟨w, hw⟩ := hT a ((hdom a).mpr hag)
  exact ⟨mPair a w, (system_rel_pair_iff S hI0 g a b a w).mpr
    ⟨hab, hb, le_rfl, hab, hw⟩⟩

end Pigeonhole_Principle.PathSystem
