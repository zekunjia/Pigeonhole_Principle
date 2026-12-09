module

public import Pigeonhole_Principle.OracleProgramCodes

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

variable {M : Type*} [ExpArith M]

theorem Rule.mono {kind : Kind} {Z : Set M} {B C p x y : M}
    {V W : M → M → M → Prop} (hBC : B ≤ C)
    (hVW : ∀ q u v : M, V q u v → W q u v) (h : Rule kind Z B V p x y) :
    Rule kind Z C W p x y := by
  fin_cases kind <;> simp only [Rule] at h ⊢
  · exact h
  · exact h
  · obtain ⟨a, ha, b, hb, h1, h2, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, b, lt_of_lt_of_le hb hBC, hVW _ _ _ h1, hVW _ _ _ h2, heq⟩
  · obtain ⟨a, ha, b, hb, h1, h2, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, b, lt_of_lt_of_le hb hBC, hVW _ _ _ h1, hVW _ _ _ h2, heq⟩
  · obtain ⟨a, ha, h1, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, hVW _ _ _ h1, heq⟩
  · obtain ⟨a, ha, h1, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, hVW _ _ _ h1, heq⟩
  · obtain ⟨a, ha, h1, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, hVW _ _ _ h1, heq⟩
  · obtain ⟨a, ha, b, hb, h1, h2, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, b, lt_of_lt_of_le hb hBC, hVW _ _ _ h1, hVW _ _ _ h2, heq⟩
  · obtain ⟨a, ha, b, hb, h1, h2, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, b, lt_of_lt_of_le hb hBC, hVW _ _ _ h1, hVW _ _ _ h2, heq⟩
  · obtain ⟨a, ha, h1, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, hVW _ _ _ h1, heq⟩
  · obtain ⟨a, ha, h1, heq⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, hVW _ _ _ h1, heq⟩
  · obtain ⟨b, hb, a, ha, h1, h2, heq⟩ := h
    exact ⟨b, lt_of_lt_of_le hb hBC, a, lt_of_lt_of_le ha hBC, hVW _ _ _ h1, hVW _ _ _ h2, heq⟩
  · obtain ⟨b, hb, h1, hcases⟩ := h
    refine ⟨b, lt_of_lt_of_le hb hBC, hVW _ _ _ h1, ?_⟩
    rcases hcases with ⟨hy, ht⟩ | ⟨hy, j, hj, hf⟩
    · refine Or.inl ⟨hy, fun j hj ↦ ?_⟩
      obtain ⟨a, ha, hv, hne⟩ := ht j hj
      exact ⟨a, lt_of_lt_of_le ha hBC, hVW _ _ _ hv, hne⟩
    · exact Or.inr ⟨hy, j, hj, hVW _ _ _ hf⟩
  · obtain ⟨b, hb, h1, hcases⟩ := h
    refine ⟨b, lt_of_lt_of_le hb hBC, hVW _ _ _ h1, ?_⟩
    rcases hcases with ⟨hy, j, hj, a, ha, ht, hne⟩ | ⟨hy, hf⟩
    · exact Or.inl ⟨hy, j, hj, a, lt_of_lt_of_le ha hBC, hVW _ _ _ ht, hne⟩
    · exact Or.inr ⟨hy, fun j hj ↦ hVW _ _ _ (hf j hj)⟩
  · obtain ⟨a, ha, h1, h2⟩ := h
    exact ⟨a, lt_of_lt_of_le ha hBC, hVW _ _ _ h1, hVW _ _ _ h2⟩
  · refine ⟨hVW _ _ _ h.1, fun j hj ↦ ?_⟩
    obtain ⟨a, ha, hv, hne⟩ := h.2 j hj
    exact ⟨a, lt_of_lt_of_le ha hBC, hVW _ _ _ hv, hne⟩

theorem Step.mono {Z : Set M} {B C p x y : M} {V W : M → M → M → Prop}
    (hBC : B ≤ C) (hVW : ∀ q u v : M, V q u v → W q u v)
    (h : Step Z B V p x y) : Step Z C W p x y := by
  obtain ⟨hp, kind, htag, hr⟩ := h
  exact ⟨hp, kind, htag, hr.mono hBC hVW⟩

private theorem truth_output_unique {P : Prop} {y z : M}
    (h : (y = 1 ∧ P) ∨ (y = 0 ∧ ¬ P))
    (h' : (z = 1 ∧ P) ∨ (z = 0 ∧ ¬ P)) : y = z := by
  rcases h with ⟨hy, hp⟩ | ⟨hy, hp⟩ <;> rcases h' with ⟨hz, hq⟩ | ⟨hz, hq⟩
  · exact hy.trans hz.symm
  · exact (hq hp).elim
  · exact (hp hq).elim
  · exact hy.trans hz.symm

theorem Rule.deterministic (hI0 : ModelsISigma 0 M ∅)
    {kind : Kind} {Z : Set M} {B C p x y z : M} {V W : M → M → M → Prop}
    (hp : 0 < p)
    (hunique : ∀ q < p, ∀ u a b : M, V q u a → W q u b → a = b)
    (h : Rule kind Z B V p x y) (h' : Rule kind Z C W p x z) : y = z := by
  have hd := hunique (data p) (data_lt hI0 hp)
  have hl := hunique (left p) (left_lt hI0 hp)
  have hr := hunique (right p) (right_lt hI0 hp)
  fin_cases kind <;> simp only [Rule] at h h'
  · exact h.trans h'.symm
  · exact h.trans h'.symm
  · obtain ⟨a, _, b, _, h1, h2, heq⟩ := h
    obtain ⟨a', _, b', _, h1', h2', heq'⟩ := h'
    have ha := hl _ _ _ h1 h1'
    have hb := hr _ _ _ h2 h2'
    simpa only [ha, hb, heq'] using heq
  · obtain ⟨a, _, b, _, h1, h2, heq⟩ := h
    obtain ⟨a', _, b', _, h1', h2', heq'⟩ := h'
    have ha := hl _ _ _ h1 h1'
    have hb := hr _ _ _ h2 h2'
    simpa only [ha, hb, heq'] using heq
  · obtain ⟨a, _, h1, heq⟩ := h
    obtain ⟨a', _, h1', heq'⟩ := h'
    have ha := hd _ _ _ h1 h1'
    exact heq.trans ((congrArg exp2 ha).trans heq'.symm)
  · obtain ⟨a, _, h1, heq⟩ := h
    obtain ⟨a', _, h1', heq'⟩ := h'
    have ha := hd _ _ _ h1 h1'
    exact heq.trans ((congrArg mUnpair1 ha).trans heq'.symm)
  · obtain ⟨a, _, h1, heq⟩ := h
    obtain ⟨a', _, h1', heq'⟩ := h'
    have ha := hd _ _ _ h1 h1'
    exact heq.trans ((congrArg mUnpair2 ha).trans heq'.symm)
  · obtain ⟨a, _, b, _, h1, h2, heq⟩ := h
    obtain ⟨a', _, b', _, h1', h2', heq'⟩ := h'
    have ha := hl _ _ _ h1 h1'
    have hb := hr _ _ _ h2 h2'
    apply truth_output_unique heq
    simpa only [ha, hb] using heq'
  · obtain ⟨a, _, b, _, h1, h2, heq⟩ := h
    obtain ⟨a', _, b', _, h1', h2', heq'⟩ := h'
    have ha := hl _ _ _ h1 h1'
    have hb := hr _ _ _ h2 h2'
    apply truth_output_unique heq
    simpa only [ha, hb] using heq'
  · obtain ⟨a, _, h1, heq⟩ := h
    obtain ⟨a', _, h1', heq'⟩ := h'
    have ha := hd _ _ _ h1 h1'
    apply truth_output_unique heq
    simpa only [ha] using heq'
  · obtain ⟨a, _, h1, heq⟩ := h
    obtain ⟨a', _, h1', heq'⟩ := h'
    have ha := hd _ _ _ h1 h1'
    apply truth_output_unique heq
    simpa only [ha] using heq'
  · obtain ⟨a, _, b, _, h1, h2, heq⟩ := h
    obtain ⟨a', _, b', _, h1', h2', heq'⟩ := h'
    have ha := hl _ _ _ h1 h1'
    have hb := hr _ _ _ h2 h2'
    have hy : (y = 1 ∧ (a = 0 ∨ b ≠ 0)) ∨ (y = 0 ∧ ¬ (a = 0 ∨ b ≠ 0)) := by
      simpa only [not_or, not_not] using heq
    apply truth_output_unique hy
    simpa only [ha, hb, not_or, not_not] using heq'
  · obtain ⟨b, _, hv, ht⟩ := h
    obtain ⟨b', _, hv', ht'⟩ := h'
    have hb := hl _ _ _ hv hv'
    subst b'
    rcases ht with ⟨hy, hall⟩ | ⟨hy, j, hj, hf⟩ <;>
      rcases ht' with ⟨hz, hall'⟩ | ⟨hz, j', hj', hf'⟩
    · exact hy.trans hz.symm
    · obtain ⟨a, _, hva, hne⟩ := hall j' hj'
      exact (hne (hr _ _ _ hva hf')).elim
    · obtain ⟨a, _, hva, hne⟩ := hall' j hj
      exact (hne (hr _ _ _ hf hva).symm).elim
    · exact hy.trans hz.symm
  · obtain ⟨b, _, hv, ht⟩ := h
    obtain ⟨b', _, hv', ht'⟩ := h'
    have hb := hl _ _ _ hv hv'
    subst b'
    rcases ht with ⟨hy, j, hj, a, _, hva, hne⟩ | ⟨hy, hall⟩ <;>
      rcases ht' with ⟨hz, j', hj', a', _, hva', hne'⟩ | ⟨hz, hall'⟩
    · exact hy.trans hz.symm
    · exact (hne (hr _ _ _ hva (hall' j hj))).elim
    · exact (hne' (hr _ _ _ (hall j' hj') hva').symm).elim
    · exact hy.trans hz.symm
  · obtain ⟨a, _, h1, h2⟩ := h
    obtain ⟨a', _, h1', h2'⟩ := h'
    have ha := hr _ _ _ h1 h1'
    subst a'
    exact hl _ _ _ h2 h2'
  · rcases lt_trichotomy y z with hlt | heq | hgt
    · obtain ⟨a, _, hva, hne⟩ := h'.2 y hlt
      exact (hne (hd _ _ _ h.1 hva).symm).elim
    · exact heq
    · obtain ⟨a, _, hva, hne⟩ := h.2 z hgt
      exact (hne (hd _ _ _ hva h'.1)).elim

theorem Step.deterministic (hI0 : ModelsISigma 0 M ∅)
    {Z : Set M} {B C p x y z : M} {V W : M → M → M → Prop}
    (hunique : ∀ q < p, ∀ u a b : M, V q u a → W q u b → a = b)
    (h : Step Z B V p x y) (h' : Step Z C W p x z) : y = z := by
  obtain ⟨hp, kind, htag, hr⟩ := h
  obtain ⟨_, kind', htag', hr'⟩ := h'
  have hk : kind = kind' := Fin.ext (Nat.cast_injective (htag.symm.trans htag'))
  subst kind'
  exact hr.deterministic hI0 hp hunique hr'

end Pigeonhole_Principle.OracleProgram
