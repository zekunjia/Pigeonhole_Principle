module

public import Pigeonhole_Principle.RandomPaths

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness
universe u
variable {M : Type u} [ExpArith M]

def capturedAt (Z : Set M) (k s : M) : Prop := ∃ σ w : M, Prefix σ s ∧ w < length s ∧
  Cert (Certificate.universalIndex.eval Fin.elim0) Z k σ w

def safeAt (Z : Set M) (k s : M) : Prop := Valid s ∧ ¬ capturedAt Z k s

theorem safeAt_tree (Z : Set M) (k : M) : IsTree (safeAt Z k) := by
  intro s h
  refine ⟨h.1,fun t p ↦ ⟨p.1,?_⟩⟩
  rintro ⟨σ,w,hp,hw,hc⟩
  exact h.2 ⟨σ,w,hp.trans p,hw.trans_le p.2.2.1,hc⟩

theorem safeAt_sigma (Z : Set M) (k : M) (hi : ModelsOracleISigma 1 M Z) :
    OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ safeAt Z k (v 0)) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  let e : M := Certificate.universalIndex.eval Fin.elim0
  let f : Fin 4 → (Fin 3 → M) → M := ![fun _ ↦ e, fun _ ↦ k, fun v ↦ v 1, fun v ↦ v 2]
  have hf (j : Fin 4) : Delta0Function (f j) := by
    fin_cases j
    · exact .const e
    · exact .const k
    · exact .var 1
    · exact .var 2
  have pref : Delta0Definable (fun v : Fin 3 → M ↦ Prefix (v 1) (v 0)) :=
    (prefix_definable h0).reindex ![1,0]
  have limit : Delta0Definable (fun v : Fin 3 → M ↦ v 2 < length (v 0)) :=
    (Delta0Function.var 2).lt (.unpairLeft h0 (.var 0))
  have test := ((cert_pi1 h0 Z).comp f hf).and_delta0 (.of_delta0 (pref.and limit))
  have cut := OraclePiDefinable.bounded_ex (OraclePiDefinable.bounded_ex test hi ((TermDefinable.var 0).add (.const 1))) hi
    ((TermDefinable.var 0).add (.const 1))
  have cap : OraclePiDefinable 1 Z (fun v : Fin 1 → M ↦ capturedAt Z k (v 0)) := by
    apply cut.congr
    intro v
    constructor
    · rintro ⟨σ,_,w,_,hc,hp,hw⟩
      exact ⟨σ,w,hp,hw,hc⟩
    · rintro ⟨σ,w,hp,hw,hc⟩
      exact ⟨σ,(hp.code_le h0).trans_lt (ExpArith.lt_add_one _),w,
        (hw.trans_le (mUnpair1_le h0 _)).trans (ExpArith.lt_add_one _),hc,hp,hw⟩
  exact (cap.not.and_delta0 (.of_delta0 (valid_definable h0))).congr (fun _ ↦ and_comm)

theorem safeAt_level {Z : Set M} (k : M) (hi : ModelsOracleISigma 1 M Z) (l : M) :
    ∃ A, IsLevelMask (safeAt Z k) l A ∧ ∃ loss : M, cardMask (exp2 l) A + loss = exp2 l ∧ exp2 k * loss ≤ exp2 l := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  obtain ⟨C,_,hc,bound⟩ := Certificate.exists_universalCaptureMask_and_bound hi k l l
  obtain ⟨F,_,hf,full⟩ := exists_full_mask h0 (exp2 l)
  obtain ⟨A,ha⟩ := exists_maskDifference h0 (exp2 l) F C
  have part := ha.card h0 (fun i hi _ ↦ full i hi)
  rw [hf] at part
  refine ⟨A,⟨ha.1,?_⟩,?_⟩
  · intro i hi'
    rw [ha.2 i hi', and_iff_right (full i hi')]
    change (bitM C i ≠ 1) ↔ Valid (mk l i) ∧ ¬ capturedAt Z k (mk l i)
    rw [and_iff_right (valid_mk h0 hi')]
    exact not_congr ((hc i hi').trans (by simp [capturedAt,Certificate.Captured,length_mk h0]))
  · exact ⟨_,(add_comm ..).trans part,bound⟩

theorem avoid_of_safeAt_path {Z Y : Set M} {k : M} (hi : ModelsOracleISigma 1 M Z) (p : IsPath (safeAt Z k) Y) :
    ¬ Component (Certificate.universalIndex.eval Fin.elim0) Z k Y := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  rintro ⟨σ,w,hσ,hcert⟩
  obtain ⟨s,hs,hmem⟩ := p.1 (max (length σ) w + 1)
  have hl : length σ < length s := hs ▸ (le_max_left ..).trans_lt (ExpArith.lt_add_one _)
  have hw : w < length s := hs ▸ (le_max_right ..).trans_lt (ExpArith.lt_add_one _)
  apply (p.2 s hmem).2
  refine ⟨σ,w,?_,hw,hcert⟩
  exact (hσ.comparable h0 hmem).resolve_right (fun h ↦ (not_le_of_gt hl h.2.2.1))

theorem safeAt_path_induction {Z Y : Set M} {k : M} (hi : ModelsOracleISigma 1 M Z)
    (h : IsPath (safeAt Z k) Y) : ModelsOracleISigma 1 M (OracleSetJoin Z Y) :=
  ((rand_iff_avoidUniversal Z hi Y).mpr ⟨k,avoid_of_safeAt_path hi h⟩).oracleInduction hi h.1

end Pigeonhole_Principle.HalfMeasureTrees
