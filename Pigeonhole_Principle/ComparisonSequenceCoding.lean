module

public import Pigeonhole_Principle.PartitionPairCoding
public import Pigeonhole_Principle.CodedUltrapowerRows

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem subM_strictAnti_on {g i j : M} (hij : i < j) (hjg : j ≤ g) :
    subM g j < subM g i := by
  by_contra hn
  have hi := le_trans hij.le hjg
  have hlt := add_lt_add_of_lt_of_le hij (le_of_not_gt hn)
  rw [add_subM_cancel hi, add_subM_cancel hjg] at hlt
  exact (lt_irrefl g) hlt

theorem exists_reversed_sequence (hI0 : ModelsISigma 0 M ∅)
    (s K t g : M) (hbound : ∀ j ≤ g, seqAt K t j < s) :
    ∃ d < exp2 (s * (g + 1)), ∀ j ≤ g,
      seqAt s d j = seqAt K t (subM g j) := by
  have hf : Delta0Function (fun v : Fin 1 → M ↦ seqAt K t (subM g (v 0))) :=
    Delta0Function.seq hI0 (.const K) (.const t)
      ((Delta0Function.const g).subM (.var 0))
  obtain ⟨d, hd, hds⟩ := hf.exists_seq_code hI0 s (g + 1)
    (fun j _hj ↦ lt_trans (hbound _ (subM_le g j)) (lt_exp2 s))
  exact ⟨d, hd, fun j hj ↦ hds j (lt_add_one_iff.mpr hj)⟩

theorem unorderedPair_eq_iff (hI0 : ModelsISigma 0 M ∅) (a b c d : M) :
    unorderedPair a b = unorderedPair c d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hp := mPair_injective hI0 h
    by_cases hab : a ≤ b
    · by_cases hcd : c ≤ d
      · exact Or.inl (by simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using hp)
      · exact Or.inr (by simpa only [min_eq_left hab, max_eq_right hab, min_eq_right (le_of_not_ge hcd), max_eq_left (le_of_not_ge hcd)] using hp)
    · by_cases hcd : c ≤ d
      · have h' : b = c ∧ a = d := by
          simpa only [min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab),
            min_eq_left hcd, max_eq_right hcd] using hp
        exact Or.inr ⟨h'.2, h'.1⟩
      · have h' : b = d ∧ a = c := by
          simpa only [min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab),
            min_eq_right (le_of_not_ge hcd), max_eq_left (le_of_not_ge hcd)] using hp
        exact Or.inl ⟨h'.2, h'.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact unorderedPair_comm _ _

theorem adjacent_pairs_injective (hI0 : ModelsISigma 0 M ∅)
    (t : M → M) (g : M)
    (hinj : ∀ i ≤ g, ∀ j ≤ g, t i = t j → i = j) :
    ∀ i < g, ∀ j < g,
      unorderedPair (t i) (t (i + 1)) =
        unorderedPair (t j) (t (j + 1)) → i = j := by
  intro i hi j hj hp
  rcases (unorderedPair_eq_iff hI0 _ _ _ _).mp hp with h | h
  · exact hinj i hi.le j hj.le h.1
  · have hij := hinj i hi.le (j + 1) (add_one_le_iff.mpr hj) h.1
    have hji := hinj (i + 1) (add_one_le_iff.mpr hi) j hj.le h.2
    have hlt : i < j := by rw [← hji]; exact ExpArith.lt_add_one i
    have hgt : j < i := by rw [hij]; exact ExpArith.lt_add_one j
    exact (lt_asymm hlt hgt).elim

theorem monotone_relation_injective {R : M → M → Prop}
    (hirr : ∀ x, ¬ R x x) (t : M → M) (g : M)
    (hmono : ∀ i j, i < j → j ≤ g → R (t i) (t j)) :
    ∀ i ≤ g, ∀ j ≤ g, t i = t j → i = j := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hij | hij | hji
  · have h := hmono i j hij hj
    rw [heq] at h
    exact (hirr _ h).elim
  · exact hij
  · have h := hmono j i hji hi
    rw [heq] at h
    exact (hirr _ h).elim

end Pigeonhole_Principle
