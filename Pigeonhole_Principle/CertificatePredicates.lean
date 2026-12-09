module

public import Pigeonhole_Principle.OracleHierarchy
public import Pigeonhole_Principle.BinaryCylinderSums

@[expose] public section

namespace Pigeonhole_Principle.Certificate

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

noncomputable def input (i σ w s : M) : M := mPair i (mPair σ (mPair w s))

def Refuted (R : OracleFormula 3) (Z : Set M) (e i σ w v : M) : Prop :=
  OracleHolds R ![e, input i σ w (mUnpair1 v), mUnpair2 v] Z

def Holds (R : OracleFormula 3) (Z : Set M) (e i σ w : M) : Prop :=
  ∀ v : M, ¬ Refuted R Z e i σ w v

def Component (R : OracleFormula 3) (Z : Set M) (e i : M) (Y : Set M) : Prop :=
  ∃ σ w : M, PrefixSet σ Y ∧ Holds R Z e i σ w

def Test (R : OracleFormula 3) (Z : Set M) (e : M) : Prop :=
  ∀ i K c W d k : M, IsPrefixFreeList K c k → d < exp2 (W * k) →
    (∀ h < k, Holds R Z e i (seqAt K c h) (seqAt W d h)) → KraftBound i K c k

def Random (R : OracleFormula 3) (Y Z : Set M) : Prop :=
  ∀ e : M, Test R Z e → ∃ i : M, ¬ Component R Z e i Y

theorem refuted_definable (hI0 : ModelsISigma 0 M ∅) (R : OracleFormula 3)
    (hR : R.IsSigma0) (Z : Set M) :
    OracleDelta0Definable Z (fun v : Fin 5 → M ↦
      Refuted R Z (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hf : Delta0Function (fun v : Fin 5 → M ↦
      input (v 1) (v 2) (v 3) (mUnpair1 (v 4))) :=
    .pair hI0 (.var 1) (.pair hI0 (.var 2)
      (.pair hI0 (.var 3) (.unpairLeft hI0 (.var 4))))
  exact ((OracleDelta0Definable.of_formula (Z := Z) R hR).comp
    ![fun v : Fin 5 → M ↦ v 0,
      fun v ↦ input (v 1) (v 2) (v 3) (mUnpair1 (v 4)),
      fun v ↦ mUnpair2 (v 4)]
    (by intro j; fin_cases j
        · exact .var 0
        · exact hf
        · exact .unpairRight hI0 (.var 4))).congr (fun v ↦ by
          have hv : (fun i ↦ ![fun v : Fin 5 → M ↦ v 0,
              fun v ↦ input (v 1) (v 2) (v 3) (mUnpair1 (v 4)),
              fun v ↦ mUnpair2 (v 4)] i v) =
              ![v 0, input (v 1) (v 2) (v 3) (mUnpair1 (v 4)), mUnpair2 (v 4)] := by
            funext j
            fin_cases j <;> rfl
          rw [hv]
          rfl)

theorem holds_pi1 (hI0 : ModelsISigma 0 M ∅) (R : OracleFormula 3)
    (hR : R.IsSigma0) (Z : Set M) :
    OraclePiDefinable 1 Z (fun v : Fin 4 → M ↦ Holds R Z (v 0) (v 1) (v 2) (v 3)) := by
  exact (OraclePiDefinable.all (n := 0)
    (OracleArithDefinable.of_delta0 (refuted_definable hI0 R hR Z).not)).congr
      (fun _ ↦ Iff.rfl)

theorem not_holds_iff {R : OracleFormula 3} {Z : Set M} {e i σ w : M} :
    ¬ Holds R Z e i σ w ↔ ∃ v : M, Refuted R Z e i σ w v := by
  classical
  simp only [Holds, not_forall, not_not]

theorem holds_iff_no_rejection (hI0 : ModelsISigma 0 M ∅)
    {R : OracleFormula 3} {Z : Set M} {e i σ w : M} :
    Holds R Z e i σ w ↔
      ∀ s t : M, ¬ OracleHolds R ![e, input i σ w s, t] Z := by
  constructor
  · intro h s t
    simpa only [Refuted, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using h (mPair s t)
  · intro h v
    exact h (mUnpair1 v) (mUnpair2 v)

theorem Test.certificate_length (hI0 : ModelsISigma 0 M ∅)
    {R : OracleFormula 3} {Z : Set M} {e i σ w : M}
    (ht : Test R Z e) (hσ : Valid σ) (hc : Holds R Z e i σ w) : i ≤ length σ := by
  obtain ⟨K, c, hlist, hentry⟩ := singleton_list hI0 hσ
  obtain ⟨d, hd, hds⟩ := (Delta0Function.const w : Delta0Function
    (fun _ : Fin 1 → M ↦ w)).exists_seq_code hI0 (w + 1) 1
      (fun _ _ ↦ lt_trans (ExpArith.lt_add_one w) (lt_exp2 (w + 1)))
  apply (singleton_Kraft_iff hI0 hσ hentry).mp
  apply ht i K c (w + 1) d 1 hlist hd
  intro h hh
  simpa only [hentry h hh, hds h hh] using hc

end Pigeonhole_Principle.Certificate
