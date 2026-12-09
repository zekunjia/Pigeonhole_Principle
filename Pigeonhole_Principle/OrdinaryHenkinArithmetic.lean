module

public import Pigeonhole_Principle.RawOrdinaryArithmetic
public import Pigeonhole_Principle.OrdinaryExponentialGraph
public import Pigeonhole_Principle.SecondOrderArithmeticTheories

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryRelative

open FFL FirstOrder
open FirstOrderProof SecondOrderProof

theorem raw_translateFormula_isOrdinary {ξ : Type*} {n : ℕ}
    (φ : ArithmeticSemiformula ξ n) :
    ∀ {q : ℕ} (ρ : ξ → L2Term q) (σ : Fin n → L2Term q),
      (∀ i, TermIsOrdinary (ρ i)) → (∀ i, TermIsOrdinary (σ i)) →
      FormulaIsOrdinary (RawOrdinaryArithmetic.translateFormula φ ρ σ) := by
  induction φ with
  | verum => intro q ρ σ hρ hσ; exact ⟨trivial, trivial⟩
  | falsum => intro q ρ σ hρ hσ; trivial
  | rel f ts =>
      intro q ρ σ hρ hσ
      cases f
      · exact ⟨translateTerm_isOrdinary ρ σ hρ hσ _, translateTerm_isOrdinary ρ σ hρ hσ _⟩
      · exact (show FormulaIsOrdinary (.le (OrdinaryArithmetic.translateTerm ρ σ (ts 1))
          (OrdinaryArithmetic.translateTerm ρ σ (ts 0)) : FOFormula q) from
          ⟨translateTerm_isOrdinary ρ σ hρ hσ _, translateTerm_isOrdinary ρ σ hρ hσ _⟩).not
  | nrel f ts =>
      intro q ρ σ hρ hσ
      cases f
      · exact (show FormulaIsOrdinary (.eq (OrdinaryArithmetic.translateTerm ρ σ (ts 0))
          (OrdinaryArithmetic.translateTerm ρ σ (ts 1)) : FOFormula q) from
          ⟨translateTerm_isOrdinary ρ σ hρ hσ _, translateTerm_isOrdinary ρ σ hρ hσ _⟩).not
      · exact (show FormulaIsOrdinary (.le (OrdinaryArithmetic.translateTerm ρ σ (ts 1))
          (OrdinaryArithmetic.translateTerm ρ σ (ts 0)) : FOFormula q) from
          ⟨translateTerm_isOrdinary ρ σ hρ hσ _, translateTerm_isOrdinary ρ σ hρ hσ _⟩).not.not
  | and φ ψ ihφ ihψ => intro q ρ σ hρ hσ; exact (ihφ ρ σ hρ hσ).and (ihψ ρ σ hρ hσ)
  | or φ ψ ihφ ihψ => intro q ρ σ hρ hσ; exact (ihφ ρ σ hρ hσ).or (ihψ ρ σ hρ hσ)
  | all φ ih =>
      intro q ρ σ hρ hσ
      exact ih _ _ (fun i ↦ (hρ i).lift) (liftBounds_isOrdinary σ hσ)
  | exs φ ih =>
      intro q ρ σ hρ hσ
      exact (ih _ _ (fun i ↦ (hρ i).lift) (liftBounds_isOrdinary σ hσ)).ex

theorem ordinaryArithmeticTheory_isOrdinary {φ : FOFormula 0}
    (hφ : φ ∈ OrdinaryArithmeticTheory) : FormulaIsOrdinary φ := by
  obtain ⟨ψ, _, rfl⟩ := hφ
  exact raw_translateFormula_isOrdinary ψ Empty.elim Fin.elim0 (fun i ↦ i.elim) (fun i ↦ i.elim0)

def SecondOrderIsOrdinary {m k : ℕ} : SecondOrderProof.Formula m k → Prop
  | .arith φ => FormulaIsOrdinary φ
  | .imp φ ψ => SecondOrderIsOrdinary φ ∧ SecondOrderIsOrdinary ψ
  | .allNumber φ => SecondOrderIsOrdinary φ
  | .allSet φ => SecondOrderIsOrdinary φ

namespace SecondOrderIsOrdinary

theorem not {m k : ℕ} {φ : SecondOrderProof.Formula m k} (h : SecondOrderIsOrdinary φ) :
    SecondOrderIsOrdinary φ.not := ⟨h, trivial⟩

theorem exSet {m k : ℕ} {φ : SecondOrderProof.Formula m (k + 1)}
    (h : SecondOrderIsOrdinary φ) : SecondOrderIsOrdinary φ.exSet := ⟨h.not, trivial⟩

theorem allNumbers {m k : ℕ} {φ : SecondOrderProof.Formula m k}
    (h : SecondOrderIsOrdinary φ) : SecondOrderIsOrdinary φ.allNumbers := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih (φ := .allNumber φ) h

theorem allSets {m k : ℕ} {φ : SecondOrderProof.Formula m k}
    (h : SecondOrderIsOrdinary φ) : SecondOrderIsOrdinary φ.allSets := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (φ := .allSet φ) h

end SecondOrderIsOrdinary

def OrdinaryBaseTheory : SecondOrderProof.Theory :=
  SecondOrderProof.Formula.arith '' OrdinaryArithmeticTheory

def OrdinaryInductionTheory (n : ℕ) : SecondOrderProof.Theory :=
  {σ | ∃ (m k : ℕ) (φ : L2Formula (m + 1) k), φ.IsSigma n ∧ FormulaIsOrdinary φ ∧
    σ = ArithmeticSchemas.inductionSentence φ}

def OrdinaryComprehensionTheory : SecondOrderProof.Theory :=
  {σ | ∃ (m k : ℕ) (φ ψ : L2Formula (m + 1) k),
    φ.IsSigma 1 ∧ ψ.IsPi 1 ∧ FormulaIsOrdinary φ ∧ FormulaIsOrdinary ψ ∧
      σ = ArithmeticSchemas.comprehensionSentence φ ψ}

def OrdinaryRCA0Theory : SecondOrderProof.Theory :=
  OrdinaryBaseTheory ∪ ((OrdinaryInductionTheory 0 ∪ OrdinaryComprehensionTheory) ∪ OrdinaryInductionTheory 1)

theorem ordinaryBaseTheory_subset : OrdinaryBaseTheory ⊆ OrdinaryRCA0Theory :=
  fun _ h ↦ Or.inl h

theorem inductionSentence_isOrdinary {m k : ℕ} {φ : L2Formula (m + 1) k}
    (hφ : FormulaIsOrdinary φ) : SecondOrderIsOrdinary (ArithmeticSchemas.inductionSentence φ) := by
  apply SecondOrderIsOrdinary.allSets
  apply SecondOrderIsOrdinary.allNumbers
  change FormulaIsOrdinary (ArithmeticSchemas.induction φ)
  refine ⟨?_, ⟨⟨hφ, ?_⟩, hφ⟩⟩
  · exact hφ.substVars (Fin.snoc (fun i ↦ .var i) .zero) (by
      intro i
      cases i using Fin.lastCases <;> simp [TermIsOrdinary])
  · exact hφ.substVars (successorSubstitution m) (by
      intro i
      cases i using Fin.lastCases <;> simp [successorSubstitution, TermIsOrdinary])

theorem comprehensionSentence_isOrdinary {m k : ℕ} {φ ψ : L2Formula (m + 1) k}
    (hφ : FormulaIsOrdinary φ) (hψ : FormulaIsOrdinary ψ) :
    SecondOrderIsOrdinary (ArithmeticSchemas.comprehensionSentence φ ψ) := by
  apply SecondOrderIsOrdinary.allSets
  apply SecondOrderIsOrdinary.allNumbers
  refine ⟨hφ.iff hψ, ?_⟩
  apply SecondOrderIsOrdinary.exSet
  exact (show FormulaIsOrdinary (.mem (Fin.last k) (.var (Fin.last m)) : L2Formula (m + 1) (k + 1)) from
    trivial).iff (hφ.mapParams Fin.castSucc)

theorem ordinaryRCA0Theory_isOrdinary {φ : SecondOrderProof.Formula 0 0}
    (hφ : φ ∈ OrdinaryRCA0Theory) : SecondOrderIsOrdinary φ := by
  rcases hφ with hφ | ((hφ | hφ) | hφ)
  · obtain ⟨ψ, hψ, rfl⟩ := hφ
    exact ordinaryArithmeticTheory_isOrdinary hψ
  · obtain ⟨m, k, ψ, _, hψ, rfl⟩ := hφ
    exact inductionSentence_isOrdinary hψ
  · obtain ⟨m, k, ψ, χ, _, _, hψ, hχ, rfl⟩ := hφ
    exact comprehensionSentence_isOrdinary hψ hχ
  · obtain ⟨m, k, ψ, _, hψ, rfl⟩ := hφ
    exact inductionSentence_isOrdinary hψ

theorem modelsOrdinaryBaseTheory_iff {M : Type*} [ExpArith M] (𝒮 : Set (Set M)) :
    SecondOrderProof.ModelsTheory OrdinaryBaseTheory M 𝒮 ↔
      FirstOrderProof.ModelsTheory OrdinaryArithmeticTheory M := by
  constructor
  · intro h φ hφ
    exact h (.arith φ) ⟨φ, hφ, rfl⟩
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact h φ hφ

theorem modelsOrdinaryInductionTheory_iff {M : Type*} [ExpArith M]
    (n : ℕ) (𝒮 : Set (Set M)) :
    SecondOrderProof.ModelsTheory (OrdinaryInductionTheory n) M 𝒮 ↔ ModelsOrdinaryISigma n M 𝒮 := by
  constructor
  · intro h m k φ hφ ho v S hS
    exact (ArithmeticSchemas.holds_inductionSentence φ 𝒮).mp
      (h _ ⟨m, k, φ, hφ, ho, rfl⟩) S hS v
  · rintro h _ ⟨m, k, φ, hφ, ho, rfl⟩
    exact (ArithmeticSchemas.holds_inductionSentence φ 𝒮).mpr
      (fun S hS v ↦ h φ hφ ho v S hS)

theorem modelsOrdinaryComprehensionTheory_iff {M : Type*} [ExpArith M] (𝒮 : Set (Set M)) :
    SecondOrderProof.ModelsTheory OrdinaryComprehensionTheory M 𝒮 ↔ ModelsOrdinaryDelta1CA M 𝒮 := by
  constructor
  · intro h m k φ ψ hφ hψ hoφ hoψ v S hS
    exact (ArithmeticSchemas.holds_comprehensionSentence φ ψ 𝒮).mp
      (h _ ⟨m, k, φ, ψ, hφ, hψ, hoφ, hoψ, rfl⟩) S hS v
  · rintro h _ ⟨m, k, φ, ψ, hφ, hψ, hoφ, hoψ, rfl⟩
    exact (ArithmeticSchemas.holds_comprehensionSentence φ ψ 𝒮).mpr
      (fun S hS v ↦ h φ ψ hφ hψ hoφ hoψ v S hS)

theorem modelsOrdinaryRCA0Theory_iff {M : Type*} [ExpArith M] (𝒮 : Set (Set M)) :
    SecondOrderProof.ModelsTheory OrdinaryRCA0Theory M 𝒮 ↔
      FirstOrderProof.ModelsTheory OrdinaryArithmeticTheory M ∧ ModelsOrdinaryRCA0 M 𝒮 := by
  simp only [OrdinaryRCA0Theory, SecondOrderProof.modelsTheory_union_iff,
    modelsOrdinaryBaseTheory_iff, modelsOrdinaryInductionTheory_iff,
    modelsOrdinaryComprehensionTheory_iff, ModelsOrdinaryRCA0]

end Pigeonhole_Principle.OrdinaryRelative

namespace Pigeonhole_Principle.RawOrdinaryArithmetic

open FirstOrderProof OrdinaryRelative

variable {M : Type*} (A : RawArithmetic M) (h : A.Models OrdinaryArithmeticTheory)

theorem evalTerm_expansion {m : ℕ} {t : L2Term m} (ht : TermIsOrdinary t) (v : Fin m → M) :
    letI := expansion A h
    t.eval v = A.evalTerm v t := by
  let _ := expansion A h
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add t s iht ihs => exact congrArg₂ A.add (iht ht.1) (ihs ht.2)
  | mul t s iht ihs => exact congrArg₂ A.mul (iht ht.1) (ihs ht.2)
  | exp2 t _ => exact ht.elim

theorem holdsWith_expansion {m k : ℕ} {φ : L2Formula m k}
    (hφ : FormulaIsOrdinary φ) (v : Fin m → M) (S : Fin k → Set M) :
    letI := expansion A h
    φ.Holds v S ↔ A.HoldsWith φ v S := by
  let _ := expansion A h
  induction φ with
  | falsum => rfl
  | eq t s => simp only [L2Formula.holds_eq, RawArithmetic.HoldsWith,
      evalTerm_expansion A h hφ.1, evalTerm_expansion A h hφ.2]
  | le t s =>
      simp only [L2Formula.holds_le, RawArithmetic.HoldsWith,
        evalTerm_expansion A h hφ.1, evalTerm_expansion A h hφ.2]
      exact expansion_le_iff A h _ _
  | mem i t => simp only [L2Formula.holds_mem, RawArithmetic.HoldsWith, evalTerm_expansion A h hφ]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1 v S) (ihψ hφ.2 v S)
  | all φ ih => exact forall_congr' fun x ↦ ih hφ (Fin.snoc v x) S

theorem secondOrder_holds_expansion {m k : ℕ} {φ : SecondOrderProof.Formula m k}
    (hφ : SecondOrderIsOrdinary φ) (v : Fin m → M) (S : Fin k → Set M) (𝒮 : Set (Set M)) :
    letI := expansion A h
    φ.Holds v S 𝒮 ↔ φ.rawHolds A v S 𝒮 := by
  let _ := expansion A h
  induction φ with
  | arith φ => exact holdsWith_expansion A h hφ v S
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1 v S) (ihψ hφ.2 v S)
  | allNumber φ ih => exact forall_congr' fun x ↦ ih hφ (Fin.snoc v x) S
  | allSet φ ih => exact forall_congr' fun X ↦ imp_congr Iff.rfl (ih hφ v (Fin.snoc S X))

end Pigeonhole_Principle.RawOrdinaryArithmetic
