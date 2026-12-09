module

public import Pigeonhole_Principle.GenericPaths
public import Pigeonhole_Principle.ForcingDecision
public import Pigeonhole_Principle.FiniteHits
public import Pigeonhole_Principle.PathIteration

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree Randomness
universe u
variable {M : Type u} [ExpArith M] {Z : Set M}

private abbrev Request (M : Type u) := Σ p : ℕ, (Fin p → M) × OracleFormula (p+2) × M × ℕ

private def fulfilled (Z : Set M) (r : Request M) (Y : Set M) : Prop :=
  let ⟨_,v,φ,B,n⟩ := r
  let P := fun i t ↦ OracleHolds φ (Fin.snoc (Fin.snoc v i) t) (OracleSetJoin Z Y)
  φ.IsSigma 2 → 0<B → (∀ i<B, ∃ t, P i t) →
    ∃ W E : M, (n:M)*cardMask B E<B ∧ ∀ i<B, bitM E i=0 → ∃ t<W, P i t

private theorem request_refinement (hi : ModelsOracleISigma 1 M Z) (hc : OracleConcentration Z)
    (req : Request M) (c : ForceCondition Z) (b : M) :
    ∃ d : ForceCondition Z, d.Stronger c ∧ b < d.l ∧ ∀ Y, d.MetBy Y →
      ¬Component (Certificate.universalIndex.eval Fin.elim0) Z 2 Y → fulfilled Z req Y := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hi.zero)
  obtain ⟨a,sc,larger⟩ := ForceCondition.extend_length hi hc c (b+1)
  have hlarge : b<a.l := larger ▸ (ExpArith.lt_add_one _).trans_le le_add_self
  obtain ⟨p,v,φ,B,n⟩ := req
  by_cases h : φ.IsSigma 2 ∧ 0<B
  · obtain ⟨hit,hhit,mono,controls⟩ := exists_finite_hits hi 2 φ h.1 v
    obtain ⟨d,sa,choice⟩ := ForceCondition.decide hi hc a hit hhit mono B h.2 (n+1) (by omega)
    have le : a.l ≤ d.l := by simpa only [length_mk h0] using sa.1.2.2.1
    refine ⟨d,ForceCondition.strength_trans sa sc,hlarge.trans_le le,?_⟩
    intro Y met avoid _ _ total
    rcases choice with ⟨i,iB,none⟩ | ⟨E,bound,seen⟩
    · obtain ⟨s,ps,hs⟩ := (controls met.1.1 avoid i).2 (total i iB)
      exact (none s (met.1.2 s ps) hs).elim
    · have smaller : (n:M) ≤ ((n+1:ℕ):M) := Nat.cast_le.mpr (by omega)
      exact ⟨length d.stem,E,(mul_le_mul_of_nonneg_right smaller zero_le).trans_lt bound,
        fun i ib z ↦ (controls met.1.1 avoid i).1 d.stem met.2 (seen i ib z)⟩
  · exact ⟨a,sc,hlarge,fun _ _ _ hφ hB _ ↦ (h ⟨hφ,hB⟩).elim⟩

theorem exists_concentrated_path [Countable M] (hi : ModelsOracleISigma 1 M Z)
    (hc : OracleConcentration Z) {T : M → Prop} (ht : IsTree T)
    (hp : OraclePiDefinable 2 Z (fun v : Fin 1 → M ↦ T (v 0))) (density : HalfSyntax.HalfLevels T) :
    ∃ Y : Set M, IsPath T Y ∧
      ModelsOracleISigma 1 M (OracleSetJoin Z Y) ∧ OracleConcentration (OracleSetJoin Z Y) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hi.zero)
  obtain ⟨U,tree,sigma,large,path⟩ := exists_controlled_tree hi ht hp density
  have root : Dense U 0 0 (4:M) := by
    intro t A ha
    obtain ⟨B,hB,lb⟩ := large t
    have level : IsLevelMask U t A := by simpa using ha
    have same := cardMask_congr_of_one_iff h0 (exp2 t) B A
      (fun i hi ↦ (hB.2 i hi).trans (level.2 i hi).symm)
    have hz : cardMask 0 A = 0 := le_antisymm (cardMask_le h0 ..) zero_le
    simpa [mass,hz,subM_zero,same] using lb
  let c : ForceCondition Z := ⟨U,tree,sigma,0,0,by rw [exp2_zero]; exact zero_lt_one,4,root⟩
  let _ : Nonempty (Request M) := ⟨⟨0,Fin.elim0,.falsum,0,0⟩⟩
  obtain ⟨schedule,onto⟩ := exists_surjective_nat (Request M)
  let D (i : ℕ) (d : ForceCondition Z) := ∀ Y, d.MetBy Y →
    ¬Component (Certificate.universalIndex.eval Fin.elim0) Z 2 Y → fulfilled Z (schedule i) Y
  obtain ⟨Y,met,allMet⟩ := ForceCondition.exists_generic_path hi c D
    (fun j a b ↦ request_refinement hi hc (schedule j) a b)
  have py := path Y met.1
  refine ⟨Y,py.1,safeAt_path_induction hi py.2,?_⟩
  rintro P ⟨p,v,φ,hφ,hP⟩ B hB total n
  obtain ⟨j,hj⟩ := onto ⟨p,v,φ,B,n⟩
  obtain ⟨d,dm,go⟩ := allMet j
  have allReq := go Y dm (avoid_of_safeAt_path hi py.2)
  rw [hj] at allReq
  have eqP (i t : M) :
      OracleHolds φ (Fin.snoc (Fin.snoc v i) t) (OracleSetJoin Z Y) ↔ P ![i,t] := by
    simpa only [append_two] using hP ![i,t]
  obtain ⟨W,E,bd,f⟩ := allReq hφ hB (fun i ib ↦ (exists_congr (eqP i)).mpr (total i ib))
  exact ⟨W,E,bd,fun i ib z ↦ (exists_congr (fun t ↦ and_congr_right (fun _ ↦ eqP i t))).mp (f i ib z)⟩

theorem halfPathStep [Countable M] : HalfPathStep M :=
  fun _ hi hc _ ht hp hd ↦ exists_concentrated_path hi hc ht hp hd

end Pigeonhole_Principle.HalfMeasureTrees
