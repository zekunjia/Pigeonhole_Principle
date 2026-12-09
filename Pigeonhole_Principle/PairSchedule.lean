module

public import Pigeonhole_Principle.PairTasks
public import Pigeonhole_Principle.CountableChainSteps
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Pigeonhole_Principle.PairSchedule

open ExpArith

universe u

variable {n : ℕ} {A : Type u} [ExpArith A]

structure State (n : ℕ) (δ : A) (t : ℕ) where
  Model : Type u
  arith : ExpArith Model
  countable : Countable Model
  induction : let _ : ExpArith Model := arith; ModelsFirstOrderISigma n Model
  original : A → Model
  elementary : @IsSigmaElementary A Model _ arith (n + 1) original
  cofinal : let _ : ExpArith Model := arith; IsCofinalMap original
  robust : let _ : ExpArith Model := arith
    ∀ (hA1 : ModelsFirstOrderISigma 1 A) (hM1 : ModelsFirstOrderISigma 1 Model),
      ∀ (Φ : FOFormula 3), Φ.IsPi n → ∀ p : A,
        RobustIn hA1 id δ Φ p → RobustIn hM1 original (original δ) Φ (original p)
  tasks : ℕ → ℕ → PairTask n A Model
  enumerates : Function.Surjective (tasks t)

attribute [instance] State.arith State.countable

variable (hn : 1 ≤ n) (hA : ModelsFirstOrderISigma n A) (δ : A) [Countable A]

noncomputable def initial : State n δ 0 where
  Model := A
  arith := inferInstance
  countable := inferInstance
  induction := hA
  original := id
  elementary := IsSigmaElementary.refl (n + 1)
  cofinal := IsCofinalMap.refl
  robust := fun _ _ Φ _ p h ↦ show RobustIn (hA.mono hn) id δ Φ p from h
  tasks := fun _ ↦ PairTask.enumeration
  enumerates := PairTask.enumeration_surjective

variable (β : A) (hβ : TowerBudget δ β)

noncomputable def extension {t : ℕ} (S : State n δ t) :
    RobustPairExtension hn S.induction S.original δ :=
  (PairTask.exists_handled_extension hn (hA.mono hn) S.induction S.original S.elementary
    δ β hβ (S.tasks (Nat.unpair t).1 (Nat.unpair t).2)).choose

theorem extension_handled {t : ℕ} (S : State n δ t) :
    let E := extension hn hA δ β hβ S
    let _ : ExpArith E.Model := E.arith
    2 ≤ S.original (S.tasks (Nat.unpair t).1 (Nat.unpair t).2).size →
      ((S.tasks (Nat.unpair t).1 (Nat.unpair t).2).map E.embed).Handled
        (hA.mono hn) (E.embed ∘ S.original) β :=
  (PairTask.exists_handled_extension hn (hA.mono hn) S.induction S.original S.elementary
    δ β hβ (S.tasks (Nat.unpair t).1 (Nat.unpair t).2)).choose_spec

noncomputable def next {t : ℕ} (S : State n δ t) : State n δ (t + 1) := by
  classical
  let E := extension hn hA δ β hβ S
  letI : ExpArith E.Model := E.arith
  letI : Countable E.Model := E.countable
  refine {
    Model := E.Model
    arith := E.arith
    countable := E.countable
    induction := E.induction
    original := E.embed ∘ S.original
    elementary := IsSigmaElementary.comp E.elementary S.elementary
    cofinal := S.cofinal.comp E.cofinal (IsSigmaElementary.strictMono E.elementary).monotone
    robust := fun hA1 _ Φ hΦ p hp ↦ E.robust Φ hΦ (S.original p)
      (S.robust hA1 (ModelsFirstOrderISigma.mono S.induction hn) Φ hΦ p hp)
    tasks := fun a b ↦ if a ≤ t then (S.tasks a b).map E.embed
      else PairTask.enumeration b
    enumerates := ?_
  }
  simpa only [Nat.add_one_le_iff, lt_irrefl, ↓reduceIte] using
    (PairTask.enumeration_surjective (n := n) (A := A) (M := E.Model))

noncomputable def stage : (t : ℕ) → State n δ t
  | 0 => initial hn hA δ
  | t + 1 => next hn hA δ β hβ (stage t)

noncomputable def stepMap (t : ℕ) :
    (stage hn hA δ β hβ t).Model → (stage hn hA δ β hβ (t + 1)).Model :=
  (extension hn hA δ β hβ (stage hn hA δ β hβ t)).embed

theorem step_elementary (t : ℕ) : IsSigmaElementary (n + 1) (stepMap hn hA δ β hβ t) :=
  (extension hn hA δ β hβ (stage hn hA δ β hβ t)).elementary

noncomputable def chain : ArithmeticChain.{u} (n + 1) :=
  ArithmeticChain.ofSequence (fun t ↦ (stage hn hA δ β hβ t).Model)
    (stepMap hn hA δ β hβ) (step_elementary hn hA δ β hβ)

theorem transition_succ (i j : ℕ) (hij : i ≤ j) :
    (chain hn hA δ β hβ).transition i (j + 1) (Nat.le_succ_of_le hij) =
      stepMap hn hA δ β hβ j ∘ (chain hn hA δ β hβ).transition i j hij :=
  ArithmeticChain.sequenceTransition_succ _ _ i j hij

theorem stage_original_eq_transition (t : ℕ) :
    (stage hn hA δ β hβ t).original =
      (chain hn hA δ β hβ).transition 0 t (Nat.zero_le t) := by
  induction t with
  | zero =>
    funext x
    exact ((chain hn hA δ β hβ).self 0 x).symm
  | succ t ih =>
    change stepMap hn hA δ β hβ t ∘ (stage hn hA δ β hβ t).original = _
    erw [transition_succ hn hA δ β hβ 0 t (Nat.zero_le t), ih]
    rfl

theorem transition_cofinal (i j : ℕ) (hij : i ≤ j) :
    IsCofinalMap ((chain hn hA δ β hβ).transition i j hij) :=
  ArithmeticChain.sequenceTransition_cofinal _ _ (step_elementary hn hA δ β hβ)
    (fun t ↦ (extension hn hA δ β hβ (stage hn hA δ β hβ t)).cofinal) i j hij

theorem stage_induction (t : ℕ) :
    ModelsFirstOrderISigma n ((chain hn hA δ β hβ).Model t) :=
  (stage hn hA δ β hβ t).induction

theorem limit_induction : ModelsFirstOrderISigma n (chain hn hA δ β hβ).Limit :=
  (chain hn hA δ β hβ).limit_modelsISigma (Nat.le_succ n) (stage_induction hn hA δ β hβ)

theorem old_tasks_next (t a b : ℕ) (ha : a ≤ t) :
    (stage hn hA δ β hβ (t + 1)).tasks a b =
      ((stage hn hA δ β hβ t).tasks a b).map (stepMap hn hA δ β hβ t) := by
  change (if a ≤ t then _ else _) = _
  simp only [ha, ↓reduceIte]
  rfl

theorem old_tasks_transition (i j : ℕ) (hij : i ≤ j) (b : ℕ) :
    (stage hn hA δ β hβ j).tasks i b =
      ((stage hn hA δ β hβ i).tasks i b).map
        ((chain hn hA δ β hβ).transition i j hij) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hself : (chain hn hA δ β hβ).transition i i le_rfl = id :=
      funext ((chain hn hA δ β hβ).self i)
    erw [hself, PairTask.map_id]
  | succ j hij ih =>
    erw [old_tasks_next hn hA δ β hβ j i b hij, ih, PairTask.map_comp,
      transition_succ hn hA δ β hβ i j hij]
    rfl

end Pigeonhole_Principle.PairSchedule
