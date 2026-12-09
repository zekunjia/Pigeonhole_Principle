module

public import Pigeonhole_Principle.RankCertificateChecks

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace RankCertificate

variable {M : Type*} [ExpArith M]

noncomputable def pack (y W T C z D : M) : M :=
  mPair y (mPair W (mPair T (mPair C (mPair z D))))

noncomputable def fields (w : M) : Fin 6 → M :=
  ![mUnpair1 w, mUnpair1 (mUnpair2 w), mUnpair1 (mUnpair2 (mUnpair2 w)),
    mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 w))),
    mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 (mUnpair2 w)))),
    mUnpair2 (mUnpair2 (mUnpair2 (mUnpair2 (mUnpair2 w))))]

theorem fields_pack (hI0 : ModelsISigma 0 M ∅) (y W T C z D : M) :
    fields (pack y W T C z D) = ![y, W, T, C, z, D] := by
  simp only [fields, pack, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem pack_mono (hI0 : ModelsISigma 0 M ∅)
    {y y' W W' T T' C C' z z' D D' : M}
    (hy : y ≤ y') (hW : W ≤ W') (hT : T ≤ T')
    (hC : C ≤ C') (hz : z ≤ z') (hD : D ≤ D') :
    pack y W T C z D ≤ pack y' W' T' C' z' D' := by
  have hp {a a' b b' : M} (ha : a ≤ a') (hb : b ≤ b') : mPair a b ≤ mPair a' b' :=
    (mPair_mono_left hI0 ha).trans (mPair_mono_right hI0 hb)
  exact hp hy (hp hW (hp hT (hp hC (hp hz hD))))

theorem delta0_field (hI0 : ModelsISigma 0 M ∅) (i : Fin 6) :
    Delta0Function (fun v : Fin 1 → M ↦ fields (v 0) i) := by
  fin_cases i
  · exact .unpairLeft hI0 (.var 0)
  · exact .unpairLeft hI0 (.unpairRight hI0 (.var 0))
  · exact .unpairLeft hI0 (.unpairRight hI0 (.unpairRight hI0 (.var 0)))
  · exact .unpairLeft hI0 (.unpairRight hI0 (.unpairRight hI0 (.unpairRight hI0 (.var 0))))
  · exact .unpairLeft hI0 (.unpairRight hI0 (.unpairRight hI0
      (.unpairRight hI0 (.unpairRight hI0 (.var 0)))))
  · exact .unpairRight hI0 (.unpairRight hI0 (.unpairRight hI0
      (.unpairRight hI0 (.unpairRight hI0 (.var 0)))))

def Relation {n : ℕ} (S : WitnessSystem n M) (P : (Fin 3 → M) → Prop) (x w : M) : Prop :=
  P ![fields w 1, fields w 2, fields w 3] ∧
    RankCertificateCheck S x (fields w 0) (fields w 1) (fields w 2) (fields w 4) (fields w 5)

theorem pi_relation {n : ℕ} (hI0 : ModelsISigma 0 M ∅) (S : WitnessSystem n M)
    {P : (Fin 3 → M) → Prop} (hP : PiDefinable n P) :
    PiDefinable n (fun v : Fin 2 → M ↦ Relation S P (v 0) (v 1)) := by
  have hf (i : Fin 6) : Delta0Function (fun v : Fin 2 → M ↦ fields (v 1) i) :=
    (delta0_field hI0 i).reindex ![1]
  have hCert : PiDefinable n (fun v : Fin 2 → M ↦
      P ![fields (v 1) 1, fields (v 1) 2, fields (v 1) 3]) := by
    exact (hP.comp ![fun v ↦ fields (v 1) 1, fun v ↦ fields (v 1) 2,
      fun v ↦ fields (v 1) 3] (by intro i; fin_cases i; exact hf 1; exact hf 2; exact hf 3)).congr
      (fun v ↦ by
        have he : (fun i ↦ (![fun v : Fin 2 → M ↦ fields (v 1) 1,
            fun v ↦ fields (v 1) 2, fun v ↦ fields (v 1) 3] i) v) =
            ![fields (v 1) 1, fields (v 1) 2, fields (v 1) 3] := by
          ext i
          fin_cases i <;> rfl
        rw [he])
  have hCheck : Delta0Definable (fun v : Fin 2 → M ↦
      RankCertificateCheck S (v 0) (fields (v 1) 0) (fields (v 1) 1)
        (fields (v 1) 2) (fields (v 1) 4) (fields (v 1) 5)) := by
    exact ((delta0_rankCertificateCheck hI0 S).comp
      ![fun v ↦ v 0, fun v ↦ fields (v 1) 0, fun v ↦ fields (v 1) 1,
        fun v ↦ fields (v 1) 2, fun v ↦ fields (v 1) 4, fun v ↦ fields (v 1) 5]
      (by intro i; fin_cases i; exact .var 0; exact hf 0; exact hf 1; exact hf 2;
          exact hf 4; exact hf 5)).congr (fun _ ↦ Iff.rfl)
  exact hCert.and_delta0 hCheck

end RankCertificate

variable {n : ℕ} {M : Type*} [ExpArith M]

theorem exists_concentrated_rankSystem (hI : ModelsFirstOrderISigma n M)
    (S : WitnessSystem n M) (hTotal : S.Total) (hhalf : S.HalfConcentrated) :
    ∃ T : WitnessSystem n M, T.bound = S.bound ∧ T.code = S.code ∧
      (∀ x, T.Mem x ↔ S.Mem x) ∧ T.Total ∧ T.HalfConcentrated ∧
      ∀ x, T.Mem x → ∀ w, T.Rel x w →
        mUnpair1 w = witnessRank hI S.pi_relation S.bound S.code
          (fun x hx hbit ↦ hTotal x ⟨hx, hbit⟩) x := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨P, hP, hExists, hExact⟩ := exists_pi_rankTableCertificate hI S
  obtain ⟨T, hTb, hTc, hRel⟩ := WitnessSystem.exists_of_pi
    (RankCertificate.pi_relation hI0 S hP) S.bound S.code S.code_lt
  have hMem (x : M) : T.Mem x ↔ S.Mem x := by simp only [WitnessSystem.Mem, hTb, hTc]
  have hred : ∀ B : M, ∃ V : M, ∀ x, T.Mem x →
      (∃ w < B, S.Rel x w) → ∃ z < V, T.Rel x z := by
    intro B
    let W := mPair B S.bound + 1
    obtain ⟨Q, C, hQC⟩ := hExists W
    refine ⟨RankCertificate.pack S.bound W Q C B (exp2 S.bound) + 1, fun x hx hb ↦ ?_⟩
    obtain ⟨z, hz, D, hD, hc⟩ := exists_rankCertificateCheck hI S hTotal B W Q
      (hExact W Q C hQC) (ExpArith.lt_add_one _) ((hMem x).mp hx) hb
    let y := witnessRank hI S.pi_relation S.bound S.code
      (fun x hx hbit ↦ hTotal x ⟨hx, hbit⟩) x
    have hy : y ≤ S.bound := by
      have hh := hc.2.2.2.2.2.2.2
      exact hh.symm.le.trans (cardMask_le hI0 S.bound D)
    refine ⟨RankCertificate.pack y W Q C z D,
      lt_of_le_of_lt (RankCertificate.pack_mono hI0 hy le_rfl le_rfl le_rfl hz.le hD.le)
        (ExpArith.lt_add_one _), (hRel x _).mpr ?_⟩
    simp only [RankCertificate.Relation, RankCertificate.fields_pack hI0]
    exact ⟨hQC, hc⟩
  have hTtotal : T.Total := by
    intro x hx
    obtain ⟨w, hw⟩ := hTotal x ((hMem x).mp hx)
    obtain ⟨V, hv⟩ := hred (w + 1)
    obtain ⟨z, _hz, hzrel⟩ := hv x hx ⟨w, ExpArith.lt_add_one w, hw⟩
    exact ⟨z, hzrel⟩
  refine ⟨T, hTb, hTc, hMem, hTtotal,
    WitnessSystem.halfConcentrated_of_bounded_witness_reduction hI S T id
      (.var 0) (fun x hx ↦ (hMem x).mp hx) hred hhalf, ?_⟩
  intro x _hx w hw
  obtain ⟨hcert, hcheck⟩ := (hRel x w).mp hw
  have hr := hcheck.rankRelation hI0 (hExact _ _ _ hcert)
  exact ((witnessRankRelation_iff hI S.pi_relation
    (fun x hx hbit ↦ hTotal x ⟨hx, hbit⟩) x (mUnpair1 w)).mp hr).2.2

end Pigeonhole_Principle
