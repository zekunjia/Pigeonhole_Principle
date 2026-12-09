module

public import Pigeonhole_Principle.PathSystems
public import Pigeonhole_Principle.ComparisonHomogeneousSequences

@[expose] public section

namespace Pigeonhole_Principle.PathSystem

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem classMin_lt_of_separated (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (g : M) (hg : 0 < g) (B : M) {a b : M}
    (hab : a < b) (hb : b < g + 1)
    (hsep : ¬ (partition S hI0 g hg).Cutoff B a b) :
    (partition S hI0 g hg).classMin hI B a <
      (partition S hI0 g hg).classMin hI B b := by
  let P := partition S hI0 g hg
  have ha : a < g + 1 := lt_trans hab hb
  obtain ⟨_, z, hz, hr⟩ := ((system S hI0 g).not_cutoff_iff B a b).mp hsep
  rw [unorderedPair_of_le hab.le] at hr
  have hraw := (system_rel_iff S hI0 g _ z).mp hr
  simp only [RawRel, mUnpair1_mPair hI0, mUnpair2_mPair hI0] at hraw
  have hmin := P.classMin_spec hI B hb
  have heq := (cutoff_iff S hI0 g B hmin.1 hb).mp hmin.2.1
  have hcut : Verified S B (mUnpair1 z) :=
    ⟨mUnpair2 z, by rwa [mPair_mUnpair hI0], hraw.2.2.2.2⟩
  exact lt_of_le_of_lt ((P.classMin_le hI B ha).trans hraw.2.2.1)
    ((heq _ hcut).mpr hraw.2.2.2.1)

theorem compare_of_lt (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (g : M) (hg : 0 < g) (hdom : ∀ x, S.Mem x ↔ x < g) (hT : S.Total)
    {a b : M} (hab : a < b) (hb : b < g + 1) :
    (partition S hI0 g hg).Compare hI a b := by
  let P := partition S hI0 g hg
  have hPT : P.Total := system_total S hI0 g hdom hT
  have hsep : ¬ P.Cutoff (P.split hI a b) a b := by
    rw [P.cutoff_iff_lt_split hI hPT _ (lt_trans hab hb) hb (ne_of_lt hab)]
    exact lt_irrefl _
  exact ⟨ne_of_lt hab, classMin_lt_of_separated S hI hI0 g hg _ hab hb hsep⟩

theorem compare_iff (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (g : M) (hg : 0 < g) (hdom : ∀ x, S.Mem x ↔ x < g) (hT : S.Total)
    {a b : M} (ha : a < g + 1) (hb : b < g + 1) :
    (partition S hI0 g hg).Compare hI a b ↔ a < b := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne h.1 with hab | hba
    · exact hab
    · exact ((partition S hI0 g hg).compare_asymm hI
        (system_total S hI0 g hdom hT) ha hb h
        (compare_of_lt S hI hI0 g hg hdom hT hba ha)).elim
  · exact fun hab ↦ compare_of_lt S hI hI0 g hg hdom hT hab hb

theorem exists_identity_homogeneous (S : WitnessSystem n M)
    (hI : ModelsFirstOrderISigma n M) (hI0 : ModelsISigma 0 M ∅)
    (g : M) (hg : 0 < g) (hdom : ∀ x, S.Mem x ↔ x < g) (hT : S.Total) :
    ∃ t : M, (partition S hI0 g hg).HomogeneousSequence (g + 1) t (g + 1) 0 ∧
      ∀ j < g + 1, seqAt (g + 1) t j = j := by
  obtain ⟨t, ht, hts⟩ := (Delta0Function.var (M := M) (0 : Fin 1)).exists_seq_code
    hI0 (g + 1) (g + 1) (fun j hj ↦ lt_trans hj (lt_exp2 (g + 1)))
  simp only [Matrix.cons_val_zero] at hts
  refine ⟨t, ⟨ht, ?_, ?_, ?_⟩, hts⟩
  · intro j hj
    rw [hts j hj]
    exact hj
  · intro j l hjl hl
    rw [hts j (lt_trans hjl hl), hts l hl]
    exact hjl
  · intro j l hjl hl
    rw [hts j (lt_trans hjl hl), hts l hl]
    exact ((partition S hI0 g hg).rawColor_zero_iff hI
      (system_total S hI0 g hdom hT) hjl hl).mpr
      (compare_of_lt S hI hI0 g hg hdom hT hjl hl)

end Pigeonhole_Principle.PathSystem
