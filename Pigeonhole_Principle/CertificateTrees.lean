module

public import Pigeonhole_Principle.CertificatePredicates

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

namespace BinaryTree

def IsTree (T : M → Prop) : Prop :=
  ∀ τ : M, T τ → Valid τ ∧ ∀ σ : M, Prefix σ τ → T σ

def IsPath (T : M → Prop) (Y : Set M) : Prop :=
  Amenable Y ∧ ∀ τ : M, PrefixSet τ Y → T τ

end BinaryTree

namespace Certificate

def Tree (R : OracleFormula 3) (Z : Set M) (e i σ w τ : M) : Prop :=
  (Valid σ ∧ Valid τ ∧ (Prefix τ σ ∨ Prefix σ τ) ∧
    ∀ v < length τ, ¬ Refuted R Z e i σ w v) ∨
  (¬ Valid σ ∧ τ = empty)

theorem tree_root (hI0 : ModelsISigma 0 M ∅)
    (R : OracleFormula 3) (Z : Set M) (e i σ w : M) : Tree R Z e i σ w empty := by
  by_cases hσ : Valid σ
  · refine Or.inl ⟨hσ, valid_empty hI0, Or.inl (prefix_empty hI0 hσ), ?_⟩
    intro v hv
    have hv0 : v < 0 := by simpa only [empty, length_mk hI0] using hv
    exact (not_lt_of_ge zero_le hv0).elim
  · exact Or.inr ⟨hσ, rfl⟩

theorem isTree (hI0 : ModelsISigma 0 M ∅)
    (R : OracleFormula 3) (Z : Set M) (e i σ w : M) :
    BinaryTree.IsTree (Tree R Z e i σ w) := by
  intro τ hτ
  rcases hτ with ⟨hσ, hτ, hpre, hcheck⟩ | ⟨hσ, rfl⟩
  · refine ⟨hτ, fun β hβ ↦ Or.inl ⟨hσ, hβ.1, ?_, ?_⟩⟩
    · rcases hpre with hpre | hpre
      · exact Or.inl (hβ.trans hpre)
      · exact hβ.comparable hpre
    · intro v hv
      exact hcheck v (lt_of_lt_of_le hv hβ.2.2.1)
  · refine ⟨valid_empty hI0, fun β hβ ↦ Or.inr ⟨hσ, ?_⟩⟩
    apply hβ.same_length hI0
    exact le_antisymm hβ.2.2.1 (by simpa only [empty, length_mk hI0] using (zero_le : (0 : M) ≤ length β))

theorem isPath_iff (hI0 : ModelsISigma 0 M ∅)
    {R : OracleFormula 3} {Z Y : Set M} {e i σ w : M} (hY : Amenable Y) :
    BinaryTree.IsPath (Tree R Z e i σ w) Y ↔ PrefixSet σ Y ∧ Holds R Z e i σ w := by
  constructor
  · intro hp
    have hσ : Valid σ := by
      obtain ⟨τ, hlen, hτ⟩ := hY 1
      rcases hp.2 τ hτ with h | ⟨_, heq⟩
      · exact h.1
      · have hlen0 : length τ = 0 := by rw [heq]; exact length_mk hI0 _ _
        exact (one_ne_zero (hlen.symm.trans hlen0)).elim
    have hprefix : PrefixSet σ Y := by
      obtain ⟨τ, hlen, hτ⟩ := hY (length σ)
      rcases hp.2 τ hτ with ⟨_, _, hpre, _⟩ | ⟨hbad, _⟩
      · rcases hpre with hpre | hpre
        · exact (hpre.same_length hI0 hlen) ▸ hτ
        · exact (hpre.same_length hI0 hlen.symm).symm ▸ hτ
      · exact (hbad hσ).elim
    refine ⟨hprefix, fun v ↦ ?_⟩
    obtain ⟨τ, hlen, hτ⟩ := hY (v + 1)
    rcases hp.2 τ hτ with h | ⟨hbad, _⟩
    · exact h.2.2.2 v (by rw [hlen]; exact ExpArith.lt_add_one v)
    · exact (hbad hσ).elim
  · rintro ⟨hprefix, hcert⟩
    exact ⟨hY, fun τ hτ ↦ Or.inl ⟨hprefix.1, hτ.1,
      hτ.comparable hI0 hprefix, fun v _ ↦ hcert v⟩⟩

def TreeArray (R : OracleFormula 3) (Z : Set M) (e i j τ : M) : Prop :=
  Tree R Z e i (mUnpair1 j) (mUnpair2 j) τ

theorem treeArray_component_iff (hI0 : ModelsISigma 0 M ∅)
    {R : OracleFormula 3} {Z Y : Set M} {e i : M} (hY : Amenable Y) :
    (∃ j : M, BinaryTree.IsPath (TreeArray R Z e i j) Y) ↔ Component R Z e i Y := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨mUnpair1 j, mUnpair2 j, (isPath_iff hI0 hY).mp hj⟩
  · rintro ⟨σ, w, hσ, hw⟩
    refine ⟨mPair σ w, ?_⟩
    change BinaryTree.IsPath (Tree R Z e i (mUnpair1 (mPair σ w))
      (mUnpair2 (mPair σ w))) Y
    rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
    exact (isPath_iff hI0 hY).mpr ⟨hσ, hw⟩

end Certificate

end Pigeonhole_Principle
