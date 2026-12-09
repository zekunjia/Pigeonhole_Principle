module

public import Pigeonhole_Principle.CertificatePairBounds
public import Pigeonhole_Principle.CertificateCodedSubcovers

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

namespace BinaryTree

def IsUnionLevelMask (T : M → M → M → Prop) (i d L A : M) : Prop :=
  A < exp2 (exp2 L) ∧ ∀ u < exp2 L,
    bitM A u = 1 ↔ ∃ j < d + 1, T i j (mk L u)

def ArrayBounds (T : M → M → M → Prop) : Prop :=
  (∀ i j : M, IsTree (T i j)) ∧
    ∀ i d : M, ∃ L A : M, IsUnionLevelMask T i d L A ∧
      exp2 i * cardMask (exp2 L) A ≤ exp2 L

end BinaryTree

namespace Certificate

theorem exists_treeArray_levelMask {Z : Set M} (hI : ModelsOracleISigma 0 M Z)
    (R : OracleFormula 3) (hR : R.IsSigma0) (e i d L : M) :
    ∃ A : M, BinaryTree.IsUnionLevelMask (TreeArray R Z e) i d L A := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI)
  have hp : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ TreeArray R Z e i (v 1) (mk L (v 0))) :=
    ((treeArray_definable hI0 R hR Z).comp
      ![fun _ : Fin 2 → M ↦ e, fun _ ↦ i, fun v ↦ v 1, fun v ↦ mk L (v 0)]
      (by intro j; fin_cases j
          · exact .const e
          · exact .const i
          · exact .var 1
          · exact .pair hI0 (.const L) (.var 0))).congr (fun _ ↦ Iff.rfl)
  exact (hp.bounded_ex (.const (d + 1))).exists_bitmask hI (exp2 L)

theorem Test.treeArray_bounds {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    {R : OracleFormula 3} (hR : R.IsSigma0) {e : M} (ht : Test R Z e) :
    BinaryTree.ArrayBounds (TreeArray R Z e) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  refine ⟨fun i j ↦ isTree hI0 R Z e i (mUnpair1 j) (mUnpair2 j), ?_⟩
  intro i d
  let B := d + 1
  obtain ⟨C, _hC, hCbits, Q, hQ⟩ :=
    exists_certifiedPair_mask_and_refutation_bound hI R hR e i B
  obtain ⟨c, w, k, hfree, hw, hcert, hentries, hcover⟩ :=
    exists_certified_prefixFree_subcover hI0 (fun j hj hCj ↦ (hCbits j hj).mp hCj)
  let L := B + Q + 1
  have hBL : B ≤ L := le_trans le_self_add le_self_add
  have hQL : Q ≤ L := le_trans le_add_self le_self_add
  have hLpos : 0 < L := lt_of_le_of_lt zero_le (ExpArith.lt_add_one (B + Q))
  have hlen : ListLengthBound B c k L := by
    intro h hh
    exact le_trans (mUnpair1_le hI0 _) (le_trans (hentries h hh).le hBL)
  obtain ⟨A, hA⟩ := exists_listCoverMask hI0 B c k L
  have hKraft := ht i B c B w k hfree hw hcert L hlen A hA
  obtain ⟨U, hU⟩ := exists_treeArray_levelMask (ModelsOracleISigma.zero hI) R hR e i d L
  have hsub : ∀ u < exp2 L, bitM U u = 1 → bitM A u = 1 := by
    intro u hu hUu
    obtain ⟨j, hj, hjtree⟩ := (hU.2 u hu).mp hUu
    have hjB : j < B := hj
    have hσlen : length (mUnpair1 j) < L :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (mUnpair1_le hI0 _) (mUnpair1_le hI0 j)) hjB) hBL
    rcases hjtree with ⟨hσ, _hτ, hpre, hcheck⟩ | ⟨_hbad, heq⟩
    · have hCj : bitM C j = 1 := by
        by_contra hn
        obtain ⟨v, hv, hr⟩ := hQ j hjB hσ hn
        exact hcheck v (by
          rw [length_mk hI0]
          exact lt_of_lt_of_le hv hQL) hr
      have hστ : Prefix (mUnpair1 j) (mk L u) := by
        rcases hpre with hpre | hpre
        · have hle : L ≤ length (mUnpair1 j) := by
            simpa only [length_mk hI0] using hpre.2.2.1
          exact (not_lt_of_ge hle hσlen).elim
        · exact hpre
      obtain ⟨h, hh, hp⟩ := hcover j hjB hCj
      exact (hA.2 u hu).mpr ⟨h, hh, hp.trans hστ⟩
    · have heqLen := congrArg length heq
      simp only [empty, length_mk hI0] at heqLen
      exact (ne_of_gt hLpos heqLen).elim
  have hcard : cardMask (exp2 L) U ≤ cardMask (exp2 L) A := by
    apply cardMask_le_of_bits_le hI0
    intro u hu
    rcases bitM_eq_zero_or_one hI0 U u with hz | ho
    · rw [hz]
      exact zero_le
    · rw [ho, hsub u hu ho]
  exact ⟨L, U, hU, le_trans (mul_le_mul_of_nonneg_left hcard zero_le) hKraft⟩

end Certificate

end Pigeonhole_Principle
