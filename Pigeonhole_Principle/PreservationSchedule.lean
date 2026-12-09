module

public import Pigeonhole_Principle.PreservationTasks
public import Pigeonhole_Principle.CountableChainSteps
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Pigeonhole_Principle

universe u

structure PreservingStep {n : ℕ} (M : Type u) [ExpArith M]
    (cuts : Set (Set M)) (task : InjectionTask n M) where
  Model : Type u
  arith : ExpArith Model
  countable : Countable Model
  induction : let _ : ExpArith Model := arith; ModelsFirstOrderISigma (n + 1) Model
  embed : M → Model
  elementary : @IsSigmaElementary M Model _ arith (n + 2) embed
  cofinal : let _ : ExpArith Model := arith; IsCofinalMap embed
  concentrated : let _ : ExpArith Model := arith
    ∀ S : WitnessSystem (n + 1) M, S.RowConcentrated → (S.map elementary).RowConcentrated
  unfilled : let _ : ExpArith Model := arith
    ∀ I ∈ cuts, LeavesCutUnfilled embed I
  killed : let _ : ExpArith Model := arith
    task.IsInjection → (task.map elementary).Killed

attribute [instance] PreservingStep.arith PreservingStep.countable

noncomputable def PreservingStep.identity {n : ℕ} {M : Type u}
    [ExpArith M] [Countable M] (hM : ModelsFirstOrderISigma (n + 1) M)
    (cuts : Set (Set M)) (task : InjectionTask n M) (h : ¬ task.IsInjection) :
    PreservingStep M cuts task where
  Model := M
  arith := inferInstance
  countable := inferInstance
  induction := hM
  embed := id
  elementary := IsSigmaElementary.refl (n + 2)
  cofinal := IsCofinalMap.refl
  concentrated := fun S hS ↦ by simpa only [WitnessSystem.map_id] using hS
  unfilled := fun I _ ↦ LeavesCutUnfilled.refl I
  killed := fun hT ↦ (h hT).elim

def PreservingStepExists (n : ℕ) : Prop :=
  ∀ (M : Type u) [ExpArith M] [Countable M], ModelsFirstOrderISigma (n + 1) M →
    ∀ cuts : Set (Set M), cuts.Countable → (∀ I ∈ cuts, IsCut I) →
      ∀ task : InjectionTask n M, Nonempty (PreservingStep M cuts task)

namespace PreservationSchedule

variable {n : ℕ} {M : Type u} [ExpArith M]

structure State (cuts : Set (Set M)) (t : ℕ) where
  Model : Type u
  arith : ExpArith Model
  countable : Countable Model
  induction : let _ : ExpArith Model := arith; ModelsFirstOrderISigma (n + 1) Model
  original : M → Model
  elementary : @IsSigmaElementary M Model _ arith (n + 2) original
  unfilled : let _ : ExpArith Model := arith
    ∀ I ∈ cuts, LeavesCutUnfilled original I
  tasks : let _ : ExpArith Model := arith; ℕ → ℕ → InjectionTask n Model
  enumerates : Function.Surjective (tasks t)

attribute [instance] State.arith State.countable

variable (cuts : Set (Set M))

noncomputable def initial [Countable M] (hM : ModelsFirstOrderISigma (n + 1) M) :
    State (n := n) cuts 0 where
  Model := M
  arith := inferInstance
  countable := inferInstance
  induction := hM
  original := id
  elementary := IsSigmaElementary.refl (n + 2)
  unfilled := fun I _ ↦ LeavesCutUnfilled.refl I
  tasks := fun _ ↦ InjectionTask.enumeration
  enumerates := InjectionTask.enumeration_surjective

variable {cuts}

def State.carriedCuts {t : ℕ} (S : State (n := n) cuts t) : Set (Set S.Model) :=
  CutDown S.original '' cuts

theorem State.carriedCuts_countable {t : ℕ} (S : State (n := n) cuts t)
    (hcuts : cuts.Countable) : S.carriedCuts.Countable := hcuts.image _

theorem State.carriedCuts_areCuts {t : ℕ} (S : State (n := n) cuts t)
    (hcuts : ∀ I ∈ cuts, IsCut I) : ∀ J ∈ S.carriedCuts, IsCut J := by
  rintro J ⟨I, hI, rfl⟩
  exact (hcuts I hI).cutDown_elementary S.elementary

theorem scheduled_origin_le (t : ℕ) : (Nat.unpair t).1 ≤ t := Nat.unpair_left_le t

noncomputable def extension (hstep : PreservingStepExists.{u} n)
    (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I)
    {t : ℕ} (S : State (n := n) cuts t) :
    PreservingStep S.Model S.carriedCuts (S.tasks (Nat.unpair t).1 (Nat.unpair t).2) :=
  Classical.choice (hstep S.Model S.induction S.carriedCuts
    (S.carriedCuts_countable hcount) (S.carriedCuts_areCuts hcuts)
    (S.tasks (Nat.unpair t).1 (Nat.unpair t).2))

noncomputable def next (hstep : PreservingStepExists.{u} n)
    (hcount : cuts.Countable) (hcuts : ∀ I ∈ cuts, IsCut I)
    {t : ℕ} (S : State (n := n) cuts t) : State (n := n) cuts (t + 1) := by
  classical
  let E := extension hstep hcount hcuts S
  refine {
    Model := E.Model
    arith := E.arith
    countable := E.countable
    induction := E.induction
    original := E.embed ∘ S.original
    elementary := IsSigmaElementary.comp E.elementary S.elementary
    unfilled := ?_
    tasks := fun a b ↦ if a ≤ t then (S.tasks a b).map E.elementary
      else InjectionTask.enumeration b
    enumerates := ?_
  }
  · dsimp only
    intro I hI
    exact LeavesCutUnfilled.comp (S.unfilled I hI)
      (E.unfilled (CutDown S.original I) ⟨I, hI, rfl⟩) (hcuts I hI)
      (IsSigmaElementary.strictMono S.elementary)
      (IsSigmaElementary.strictMono E.elementary).monotone
  · simpa only [Nat.add_one_le_iff, lt_irrefl, ↓reduceIte] using
      (InjectionTask.enumeration_surjective (n := n) (M := E.Model))

variable (hstep : PreservingStepExists.{u} n) (hcount : cuts.Countable)
  (hcuts : ∀ I ∈ cuts, IsCut I) [Countable M]
  (hM : ModelsFirstOrderISigma (n + 1) M)

noncomputable def stage : (t : ℕ) → State (n := n) cuts t
  | 0 => initial cuts hM
  | t + 1 => next hstep hcount hcuts (stage t)

noncomputable def stepMap (t : ℕ) :
    (stage hstep hcount hcuts hM t).Model → (stage hstep hcount hcuts hM (t + 1)).Model :=
  (extension hstep hcount hcuts (stage hstep hcount hcuts hM t)).embed

theorem step_elementary (t : ℕ) : IsSigmaElementary (n + 2) (stepMap hstep hcount hcuts hM t) :=
  (extension hstep hcount hcuts (stage hstep hcount hcuts hM t)).elementary

noncomputable def chain : ArithmeticChain.{u} (n + 2) :=
  ArithmeticChain.ofSequence (fun t ↦ (stage hstep hcount hcuts hM t).Model)
    (stepMap hstep hcount hcuts hM) (step_elementary hstep hcount hcuts hM)

end PreservationSchedule

end Pigeonhole_Principle
