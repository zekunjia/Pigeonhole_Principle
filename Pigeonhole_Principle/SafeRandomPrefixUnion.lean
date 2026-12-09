module

public import Pigeonhole_Principle.UniversalCertificateUniversality
public import Pigeonhole_Principle.OracleEmptyInterpretation

@[expose] public section

namespace Pigeonhole_Principle.BinaryString

universe u

variable {M : Type u} [ExpArith M]

def coherentUnion (σ : ℕ → M) : Set M :=
  {x | ∃ t : ℕ, x < length (σ t) ∧ bit (σ t) x = 1}

theorem prefix_of_nat_le {σ : ℕ → M}
    (hvalid : ∀ t, Valid (σ t)) (hstep : ∀ t, Prefix (σ t) (σ (t + 1)))
    {t s : ℕ} (hts : t ≤ s) : Prefix (σ t) (σ s) := by
  induction s, hts using Nat.le_induction with
  | base => exact prefix_refl (hvalid t)
  | succ s _ ih => exact ih.trans (hstep s)

theorem prefixSet_coherentUnion {σ : ℕ → M}
    (hvalid : ∀ t, Valid (σ t)) (hstep : ∀ t, Prefix (σ t) (σ (t + 1)))
    (t : ℕ) : PrefixSet (σ t) (coherentUnion σ) := by
  refine ⟨hvalid t, fun x hx ↦ ⟨fun hb ↦ ⟨t, hx, hb⟩, ?_⟩⟩
  rintro ⟨s, hs, hb⟩
  rcases le_total t s with hts | hst
  · exact ((prefix_of_nat_le hvalid hstep hts).2.2.2 x hx).trans hb
  · exact ((prefix_of_nat_le hvalid hstep hst).2.2.2 x hs).symm.trans hb

theorem amenable_coherentUnion (hI0 : ModelsISigma 0 M ∅) {σ : ℕ → M}
    (hvalid : ∀ t, Valid (σ t)) (hstep : ∀ t, Prefix (σ t) (σ (t + 1)))
    (hcofinal : ∀ b : M, ∃ t : ℕ, b < length (σ t)) :
    Amenable (coherentUnion σ) := by
  intro b
  obtain ⟨t, ht⟩ := hcofinal b
  exact ⟨restrict (σ t) b, length_restrict hI0 _ _,
    (prefixSet_coherentUnion hvalid hstep t).of_prefix
      (restrict_prefix hI0 (hvalid t) ht.le)⟩

end Pigeonhole_Principle.BinaryString

namespace Pigeonhole_Principle.Randomness

open BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem rand_coherentUnion (hI : ModelsFirstOrderISigma 1 M) {σ : ℕ → M} (c : M)
    (hvalid : ∀ t, Valid (σ t)) (hstep : ∀ t, Prefix (σ t) (σ (t + 1)))
    (hcofinal : ∀ b : M, ∃ t : ℕ, b < length (σ t))
    (hsafe : ∀ t : ℕ, ∀ l ≤ length (σ t), ∀ w : M,
      ¬ Cert (Certificate.universalIndex.eval Fin.elim0) ∅ c (restrict (σ t) l) w) :
    Rand (coherentUnion σ) ∅ := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  apply (rand_iff_avoidUniversal ∅ (oracleISigma_empty_of_firstOrder hI)
    (coherentUnion σ)).mpr
  refine ⟨c, ?_⟩
  rintro ⟨τ, w, hτ, hc⟩
  obtain ⟨t, ht⟩ := hcofinal (length τ)
  have hp := (prefixSet_coherentUnion hvalid hstep t).of_prefix
    (restrict_prefix hI0 (hvalid t) ht.le)
  have heq : restrict (σ t) (length τ) = τ :=
    hp.unique hI0 hτ (length_restrict hI0 _ _)
  exact hsafe t (length τ) ht.le w (heq.symm ▸ hc)

theorem exists_amenable_random_of_safe_prefixes
    (hI : ModelsFirstOrderISigma 1 M) {σ : ℕ → M} (c : M)
    (hvalid : ∀ t, Valid (σ t)) (hstep : ∀ t, Prefix (σ t) (σ (t + 1)))
    (hcofinal : ∀ b : M, ∃ t : ℕ, b < length (σ t))
    (hsafe : ∀ t : ℕ, ∀ l ≤ length (σ t), ∀ w : M,
      ¬ Cert (Certificate.universalIndex.eval Fin.elim0) ∅ c (restrict (σ t) l) w) :
    ∃ Y : Set M, Amenable Y ∧ Rand Y ∅ :=
  ⟨coherentUnion σ,
    amenable_coherentUnion ((modelsFirstOrderISigma_iff 0 M).mp hI.zero)
      hvalid hstep hcofinal,
    rand_coherentUnion hI c hvalid hstep hcofinal hsafe⟩

end Pigeonhole_Principle.Randomness
