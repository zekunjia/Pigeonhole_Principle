module

public import Pigeonhole_Principle.UniversalProductTreePaths
public import Pigeonhole_Principle.UniversalFiniteCoverBound
public import Pigeonhole_Principle.BinaryInterleavingBounds

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M] {Z : Set M}

theorem productTree_interleave (hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) {i σ z r α β : M} (hr : 0 < r)
    (hα : Valid α) (hβ : Valid β) (hlα : length α = r) (hlβ : length β = r)
    (hσlen : length σ ≤ r) (h : ProductTree Z i σ z (interleave r α β)) :
    Valid σ ∧ Prefix σ β ∧ ∀ v < r, universalUse i σ z v ≤ r →
      UniversalMatrix (OracleSetJoin Z (setOfString α)) i σ z v := by
  have hh : halfLength (interleave r α β) = r :=
    halfLength_of_length_double hI0 (length_interleave hI0 _ _ _)
  rcases h.2 with ⟨hσ, hcompat, hcheck⟩ | ⟨_hσ, hz⟩
  · have hbits (x : M) (hx : x < length σ) : bit σ x = bit β x := by
      have hxr : x < r := hx.trans_le hσlen
      have hc := hcompat x (by simpa only [hh] using hxr) hx
      simpa only [bit_interleave_odd hI0 _ _ _ _ hxr] using hc.symm
    refine ⟨hσ, ⟨hσ, hβ, hlβ.symm ▸ hσlen, hbits⟩, ?_⟩
    intro v hv hu
    have hc := hcheck v (by simpa only [hh] using hv) (by simpa only [hh] using hu)
    simpa only [hh, column_interleave_even hI0 hα hlα] using hc
  · have hpos : 0 < length (interleave r α β) := by
      rw [length_interleave hI0]
      exact mul_pos ExpArith.two_pos hr
    exact (ne_of_gt hpos hz).elim

theorem exists_finiteUniversal_pairMask (hI : ModelsOracleISigma 1 M Z)
    (i B Q α : M) :
    ∃ C < exp2 B, ∀ j < B, bitM C j = 1 ↔
      Valid (mUnpair1 j) ∧ ∀ v < Q,
        UniversalMatrix (OracleSetJoin Z (setOfString α)) i (mUnpair1 j) (mUnpair2 j) v := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hm : OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      UniversalMatrix (OracleSetJoin Z (setOfString α)) i (mUnpair1 (v 0)) (mUnpair2 (v 0)) (v 1)) :=
    ((finiteUniversalMatrix_definable hI0 Z).comp
      ![fun _ : Fin 2 → M ↦ i, fun v ↦ mUnpair1 (v 0), fun v ↦ mUnpair2 (v 0),
        fun v ↦ v 1, fun _ ↦ α]
      (by intro j; fin_cases j
          · exact .const i
          · exact .unpairLeft hI0 (.var 0)
          · exact .unpairRight hI0 (.var 0)
          · exact .var 1
          · exact .const α)).congr (fun _ ↦ Iff.rfl)
  have hv : OracleDelta0Definable Z (fun v : Fin 1 → M ↦ Valid (mUnpair1 (v 0))) :=
    .of_delta0 ((valid_definable hI0).comp ![fun v : Fin 1 → M ↦ mUnpair1 (v 0)]
      (by intro j; fin_cases j; exact .unpairLeft hI0 (.var 0)))
  obtain ⟨C, hC, hCs⟩ := (hv.and (hm.bounded_all (.const Q))).exists_bitmask hI.zero B
  refine ⟨C, hC, fun j hj ↦ ?_⟩
  simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hCs j hj

theorem universalUse_pair_bound (hI0 : ModelsISigma 0 M ∅) (i B : M)
    {j v : M} (hj : j < B) (hv : v < B) :
    universalUse i (mUnpair1 j) (mUnpair2 j) v ≤ universalUse i B B B := by
  apply term_eval_mono
  intro k
  fin_cases k
  · exact le_rfl
  · exact (mUnpair1_le hI0 j).trans hj.le
  · exact (mUnpair2_le hI0 j).trans hj.le
  · exact hv.le

theorem exists_productTree_levelMask (hI : ModelsOracleISigma 1 M Z)
    (i d L : M) :
    ∃ U : M, BinaryTree.IsUnionLevelMask (ProductTreeArray Z) i d L U := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  have hp : OracleDelta0Definable Z (fun v : Fin 2 → M ↦
      ProductTreeArray Z i (v 1) (mk L (v 0))) :=
    ((productTreeArray_definable hI0 Z).comp
      ![fun _ : Fin 2 → M ↦ i, fun v ↦ v 1, fun v ↦ mk L (v 0)]
      (by intro j; fin_cases j
          · exact .const i
          · exact .var 1
          · exact .pair hI0 (.const L) (.var 0))).congr (fun _ ↦ Iff.rfl)
  exact (hp.bounded_ex (.const (d + 1))).exists_bitmask hI.zero (exp2 L)

theorem productTreeArray_bounds (Z : Set M) (hI : ModelsOracleISigma 1 M Z) :
    BinaryTree.ArrayBounds (ProductTreeArray Z) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  refine ⟨fun i j ↦ productTree_isTree hI0 Z i (mUnpair1 j) (mUnpair2 j), ?_⟩
  intro i d
  let B := d + 1
  let r := B + universalUse i B B B + 1
  have hBpos : 0 < B := lt_of_le_of_lt zero_le (ExpArith.lt_add_one d)
  have hrpos : 0 < r := lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)
  have hBr : B ≤ r := le_trans le_self_add le_self_add
  have hur : universalUse i B B B ≤ r := le_trans le_add_self le_self_add
  obtain ⟨U, hU⟩ := exists_productTree_levelMask hI i d (2 * r)
  refine ⟨2 * r, U, hU, ?_⟩
  have hstrong : exp2 (i + 1) * cardMask (exp2 (2 * r)) U ≤ exp2 (2 * r) := by
    apply interleave_density_bound hI0 r U (exp2 (i + 1))
    intro a ha D _hD hDbits
    let α := mk r a
    have hα : Valid α := valid_mk hI0 ha
    have hlα : length α = r := length_mk hI0 r a
    obtain ⟨C, _hC, hCs⟩ := exists_finiteUniversal_pairMask hI i B B α
    apply universal_finite_cover_bound hI0 (OracleSetJoin Z (setOfString α))
      i B C B r D hBpos hBr
    · intro j hj hCj
      obtain ⟨hv, hp⟩ := (hCs j hj).mp hCj
      exact ⟨hv, (witnessBound_le hI0 _).trans_lt ((mUnpair2_le hI0 j).trans_lt hj), hp⟩
    · intro b hb hDb
      obtain ⟨j, hj, hjt⟩ := (hU.2 _ (interleaveValue_lt hI0 r a b)).mp
        ((hDbits b hb).mp hDb)
      have hjB : j < B := hj
      have hσlen : length (mUnpair1 j) ≤ r :=
        (mUnpair1_le hI0 _).trans ((mUnpair1_le hI0 j).trans (hjB.le.trans hBr))
      change ProductTree Z i (mUnpair1 j) (mUnpair2 j)
        (mk (2 * r) (value (interleave r α (mk r b)))) at hjt
      rw [mk_interleave_value hI0] at hjt
      obtain ⟨hσ, hpre, hchecks⟩ := productTree_interleave hI0 Z hrpos
        hα (valid_mk hI0 hb) hlα (length_mk hI0 r b) hσlen hjt
      refine ⟨j, hjB, (hCs j hjB).mpr ⟨hσ, ?_⟩, hpre⟩
      intro v hv
      exact hchecks v (hv.trans_le hBr) ((universalUse_pair_bound hI0 i B hjB hv).trans hur)
  exact (mul_le_mul_of_nonneg_right (exp2_mono le_self_add) zero_le).trans hstrong

end Pigeonhole_Principle.Certificate
