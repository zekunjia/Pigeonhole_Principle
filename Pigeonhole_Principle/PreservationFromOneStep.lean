module

public import Pigeonhole_Principle.PreservationChainResults
public import Pigeonhole_Principle.PreservationNecessity

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {n : ℕ} {M : Type u} [ExpArith M]

def HasCommonConcentratedWPHPExtension
    (systems : Set (WitnessSystem (n + 1) M)) (cuts : Set (Set M)) : Prop :=
  ∃ (N : Type u) (arith : ExpArith N),
    let _ : ExpArith N := arith
    ∃ (e : M → N) (he : IsSigmaElementary (n + 2) e),
      Countable N ∧ ModelsFirstOrderISigma (n + 1) N ∧ ModelsWPHP (n + 2) N ∧
      IsCofinalMap e ∧
      (∀ S ∈ systems, (S.map he).Concentrated ∧ (S.map he).Total) ∧
      ∀ I ∈ cuts, LeavesCutUnfilled e I

def HasPreservationTower (n : ℕ) (M : Type u) [ExpArith M] (cuts : Set (Set M)) : Prop :=
  ∃ C : ArithmeticChain.{u} (n + 2),
    ∃ hzero : C.Model 0 = M,
    ∃ (entry : M → C.Model 0) (_he : IsSigmaElementary (n + 2) entry),
      entry = (fun x ↦ cast hzero.symm x) ∧ Function.Bijective entry ∧
      (∀ i, Countable (C.Model i)) ∧
      (∀ i, ModelsFirstOrderISigma (n + 1) (C.Model i)) ∧
      (∀ i j (hij : i ≤ j), IsCofinalMap (C.transition i j hij)) ∧
      (∀ i (S : WitnessSystem (n + 1) (C.Model i)), S.Concentrated →
        (∀ j (hij : i ≤ j), (S.map (C.elementary i j hij)).Concentrated) ∧
          (S.map (C.of_elementary i)).Concentrated) ∧
      Countable C.Limit ∧ ModelsFirstOrderISigma (n + 1) C.Limit ∧
      ModelsWPHP (n + 2) C.Limit ∧
      (∀ i, IsCofinalMap (C.of i)) ∧
      ∀ I ∈ cuts, LeavesCutUnfilled (C.of 0 ∘ entry) I

theorem common_extension_implies_individual
    {systems : Set (WitnessSystem (n + 1) M)} {cuts : Set (Set M)}
    (h : HasCommonConcentratedWPHPExtension systems cuts) :
    ∀ S ∈ systems, S.HasTotalWPHPExtension := by
  obtain ⟨N, arith, e, he, _hc, hN, hW, _hcof, hs, _hcuts⟩ := h
  let _ : ExpArith N := arith
  intro S hS
  exact ⟨N, arith, e, he, hN, hW, (hs S hS).2⟩

variable [Countable M] (hstep : PreservingStepExists.{u} n)
  (hM : ModelsFirstOrderISigma (n + 1) M)
  (cuts : Set (Set M)) (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I)

include hstep hM hcount hcuts

theorem preservation_tower_from_oneStep : HasPreservationTower n M cuts := by
  let C := PreservationSchedule.chain hstep hcount hcuts hM
  let _ : ∀ i, Countable (C.Model i) :=
    fun i ↦ (PreservationSchedule.stage hstep hcount hcuts hM i).countable
  have hI (i : ℕ) : ModelsFirstOrderISigma (n + 1) (C.Model i) :=
    PreservationSchedule.stage_induction hstep hcount hcuts hM i
  have hK : ModelsFirstOrderISigma (n + 1) C.Limit :=
    C.limit_modelsISigma (Nat.le_succ (n + 1)) hI
  have hK0 : ModelsISigma 0 C.Limit ∅ := (modelsFirstOrderISigma_iff 0 C.Limit).mp hK.zero
  have hcof (i j : ℕ) (hij : i ≤ j) : IsCofinalMap (C.transition i j hij) :=
    PreservationSchedule.transition_cofinal hstep hcount hcuts hM i j hij
  refine ⟨C, rfl, id, IsSigmaElementary.refl (n + 2), rfl, Function.bijective_id,
    (fun _ ↦ inferInstance), hI, hcof, ?_, inferInstance, hK,
    PreservationSchedule.limit_modelsWPHP hstep hcount hcuts hM,
    C.of_cofinal hcof, ?_⟩
  · intro i S hS
    have hr := hS.rowConcentrated (hI i)
    constructor
    · intro j hij
      have hj0 : ModelsISigma 0 (C.Model j) ∅ :=
        (modelsFirstOrderISigma_iff 0 (C.Model j)).mp (ModelsFirstOrderISigma.zero (hI j))
      exact (PreservationSchedule.transition_concentrated hstep hcount hcuts hM i j hij S hr).concentrated hj0
    · exact (PreservationSchedule.limit_concentrated hstep hcount hcuts hM i S hr).concentrated hK0
  · intro I hI
    exact PreservationSchedule.limit_unfilled hstep hcount hcuts hM I hI

theorem common_extension_from_oneStep
    (systems : Set (WitnessSystem (n + 1) M))
    (hs : ∀ S ∈ systems, S.HalfConcentrated) :
    HasCommonConcentratedWPHPExtension systems cuts := by
  let C := PreservationSchedule.chain hstep hcount hcuts hM
  let _ : ∀ i, Countable (C.Model i) :=
    fun i ↦ (PreservationSchedule.stage hstep hcount hcuts hM i).countable
  have hI (i : ℕ) : ModelsFirstOrderISigma (n + 1) (C.Model i) :=
    PreservationSchedule.stage_induction hstep hcount hcuts hM i
  have hK : ModelsFirstOrderISigma (n + 1) C.Limit :=
    C.limit_modelsISigma (Nat.le_succ (n + 1)) hI
  have hK0 : ModelsISigma 0 C.Limit ∅ := (modelsFirstOrderISigma_iff 0 C.Limit).mp hK.zero
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  refine ⟨C.Limit, inferInstance, C.of 0, C.of_elementary 0, inferInstance, hK,
    PreservationSchedule.limit_modelsWPHP hstep hcount hcuts hM,
    C.of_cofinal (PreservationSchedule.transition_cofinal hstep hcount hcuts hM) 0, ?_, ?_⟩
  · intro S hS
    have hr := ((hs S hS).concentrated hM0).rowConcentrated hM
    have ht := PreservationSchedule.limit_concentrated hstep hcount hcuts hM 0 S hr
    exact ⟨ht.concentrated hK0, ht.total hK0⟩
  · intro I hI
    exact PreservationSchedule.limit_unfilled hstep hcount hcuts hM I hI

theorem preservation_equivalences_from_oneStep
    (systems : Set (WitnessSystem (n + 1) M)) :
    ((∀ S ∈ systems, S.HalfConcentrated) ↔
      ∀ S ∈ systems, S.HasTotalWPHPExtension) ∧
    ((∀ S ∈ systems, S.HalfConcentrated) ↔
      HasCommonConcentratedWPHPExtension systems cuts) ∧
    HasPreservationTower n M cuts := by
  have hforward : (∀ S ∈ systems, S.HalfConcentrated) →
      HasCommonConcentratedWPHPExtension systems cuts :=
    common_extension_from_oneStep hstep hM cuts hcount hcuts systems
  have hback : (∀ S ∈ systems, S.HasTotalWPHPExtension) →
      ∀ S ∈ systems, S.HalfConcentrated :=
    fun h S hS ↦ (concentration_of_individually_preservable_systems hM systems h S hS).1
  exact ⟨⟨fun h ↦ common_extension_implies_individual (hforward h), hback⟩,
    ⟨hforward, fun h ↦ hback (common_extension_implies_individual h)⟩,
    preservation_tower_from_oneStep hstep hM cuts hcount hcuts⟩

end Pigeonhole_Principle
