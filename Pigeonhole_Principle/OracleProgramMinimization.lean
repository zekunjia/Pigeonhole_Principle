module

public import Pigeonhole_Principle.OracleProgramQuantifiers

@[expose] public section

namespace Pigeonhole_Principle.OracleProgram

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

theorem IsTrace.node_rule (hI0 : ModelsISigma 0 M ∅)
    {B T a x y : M} {kind : Kind} (hT : IsTrace Z B T)
    (hv : Value B T (node kind a) x y) :
    Rule kind Z B (Value B T) (node kind a) x y := by
  obtain ⟨_, kind', htag, hrule⟩ := hT.step hv
  have hk : kind = kind' := Fin.ext
    (Nat.cast_injective ((tag_node hI0 kind a).symm.trans htag))
  subst kind'
  exact hrule

theorem Computes.minimize_zero (hI0 : ModelsISigma 0 M ∅)
    {p x y : M} (h : Computes Z (node 15 p) x y) :
    Computes Z p (mPair y x) 0 := by
  obtain ⟨B, T, hT, hv⟩ := h
  have hrule := hT.node_rule hI0 hv
  change Value B T (data (node 15 p)) (mPair y x) 0 ∧ _ at hrule
  rw [data_node hI0] at hrule
  exact ⟨B, T, hT, hrule.1⟩

theorem Computes.unpairLeft_inv (hI0 : ModelsISigma 0 M ∅)
    {p x y : M} (h : Computes Z (node 5 p) x y) :
    ∃ a : M, Computes Z p x a ∧ y = mUnpair1 a := by
  obtain ⟨B, T, hT, hv⟩ := h
  have hrule := hT.node_rule hI0 hv
  change ∃ a < B, Value B T (data (node 5 p)) x a ∧ y = mUnpair1 a at hrule
  rw [data_node hI0] at hrule
  obtain ⟨a, _, ha, hy⟩ := hrule
  exact ⟨a, ⟨B, T, hT, ha⟩, hy⟩

theorem Computes.minimize (hI : ModelsOracleISigma 1 M Z)
    {p x y : M} (hzero : Computes Z p (mPair y x) 0)
    (hbefore : ∀ j < y, Computes Z p (mPair j x) 1) :
    Computes Z (node 15 p) x y := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hI))
  obtain ⟨B, T, hT, hvalues⟩ := exists_commonTrace hI
    (Delta0Function.pair hI0 (.var 0) (.const x)) y p 1 (by
      intro j hj
      simpa only [Matrix.cons_val_zero] using hbefore j hj)
  obtain ⟨C, U, hU, hvzero⟩ := hzero
  obtain ⟨D, W, hW, hTV, hUV⟩ := hT.union hI0 hU
  have hzero' := hUV _ _ _ hvzero
  have hbefore' (j : M) (hj : j < y) : Value D W p (mPair j x) 1 :=
    hTV _ _ _ (hvalues j hj)
  apply hW.adjoin hI0
  refine ⟨node_pos 15 _, 15, tag_node hI0 _ _, ?_⟩
  change Value D W (data (node 15 p)) (mPair y x) 0 ∧
    ∀ j < y, ∃ a < D, Value D W (data (node 15 p)) (mPair j x) a ∧ a ≠ 0
  rw [data_node hI0]
  exact ⟨hzero', fun j hj ↦
    ⟨1, (hbefore' j hj).output_lt hI0, hbefore' j hj, one_ne_zero⟩⟩

end Pigeonhole_Principle.OracleProgram
