module

/-
Portions adapted from FormalizedFormalLogic/Foundation,
Foundation/FirstOrder/Arithmetic/PeanoMinus/Basic.lean,
revision 1a233b4f9b1ca44146563c55fa36c5567dd9fab9.
Copyright 2026 Formalized Formal Logic
Local adaptation: `PeanoMinus.models_PeanoMinus` for the natural numbers is
generalized to the ordered arithmetic structures used by the expansion bridge.
The adapted portions are licensed under Apache-2.0; see vendor/Foundation/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.OrdinaryHenkinArithmetic
public import Pigeonhole_Principle.OrdinaryRelativeFullElimination
public import Pigeonhole_Principle.FullArithmeticDefinability
public import PaperLib.ModelTheory.Arithmetic.PeanoTheory

@[expose] public section

namespace Pigeonhole_Principle.PaperLibExpansion

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Arithmetic
open FirstOrderProof OrdinaryRelative
universe u

def raw (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] : RawArithmetic M where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  le := (· ≤ ·)
  exp2 := fun _ => 0

def rawTerm {m : ℕ} : L2Term m → Language.arithmetic.Term (Empty ⊕ Fin m)
  | .var i => .var (.inr i)
  | .zero | .exp2 _ => 0
  | .one => 1
  | .add s t => rawTerm s + rawTerm t
  | .mul s t => rawTerm s * rawTerm t

def rawFormula : {m k : ℕ} → L2Formula m k → Language.arithmetic.BoundedFormula Empty m
  | _, _, .falsum | _, _, .mem _ _ => .falsum
  | _, _, .eq s t => .equal (rawTerm s) (rawTerm t)
  | _, _, .le s t => .rel (.inr .le) ![rawTerm s, rawTerm t]
  | _, _, .imp φ ψ => .imp (rawFormula φ) (rawFormula ψ)
  | _, _, .all φ => .all (rawFormula φ)

section Compatible
variable {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]

theorem rawTerm_correct {m : ℕ} (t : L2Term m) (v : Fin m → M) (u : Empty → M) :
    (rawTerm t).realize (Sum.elim u v) = (raw M).evalTerm v t := by
  induction t with
  | var i => rfl
  | zero | exp2 => exact realize_zero _
  | one => exact realize_one _
  | add s t hs ht => exact (realize_add ..).trans (congrArg₂ (· + ·) hs ht)
  | mul s t hs ht => exact (realize_mul ..).trans (congrArg₂ (· * ·) hs ht)

theorem rawFormula_correct {m k : ℕ} (φ : L2Formula m k) (hk : k = 0)
    (v : Fin m → M) (u : Empty → M) (S : Fin k → Set M) :
    (rawFormula φ).Realize u v ↔ (raw M).HoldsWith φ v S := by
  induction φ with
  | falsum => rfl
  | eq s t => exact iff_of_eq (congrArg₂ Eq (rawTerm_correct s v u) (rawTerm_correct t v u))
  | le s t =>
    exact (CompatibleArithmetic.relMap_le _).trans <|
      iff_of_eq (congrArg₂ (· ≤ ·) (rawTerm_correct s v u) (rawTerm_correct t v u))
  | mem i _ => subst hk; exact Fin.elim0 i
  | imp _ _ hφ hψ => exact imp_congr (hφ hk v S) (hψ hk v S)
  | all _ ih => exact forall_congr' fun x => ih hk (Fin.snoc v x) S

variable [M ⊨ peanoTheory]

theorem raw_induction {m : ℕ} (φ : FOFormula (m+1)) (v : Fin m → M)
    (hz : (raw M).Holds φ (Fin.snoc v 0))
    (hs : ∀ x : M, (raw M).Holds φ (Fin.snoc v x) →
        (raw M).Holds φ (Fin.snoc v (x+1))) (x : M) : (raw M).Holds φ (Fin.snoc v x) := by
  have hi := (realize_inductionSentence (M := M) (rawFormula φ)).mp
    (Theory.realize_sentence_of_mem peanoTheory
      (inductionSentence_mem_peanoTheory (rawFormula φ)))
  have h (a : M) := rawFormula_correct φ rfl (Fin.snoc v a) default Fin.elim0
  exact (h x).mp (hi v ⟨(h 0).mpr hz, fun a ha => (h (a+1)).mpr (hs a ((h a).mp ha))⟩ x)
end Compatible

section Foundation
open FFL FFL.FirstOrder RawOrdinaryArithmetic

variable {M : Type u} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]

@[instance_reducible] private def ordered (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LT M] :
    FFL.ORingStructure M where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  lt := (· < ·)

omit [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] in
private theorem raw_structure_eq : ordinaryStructure (raw M) = ordered M := by
  have e : (fun x y : M => ¬ y ≤ x) = (· < ·) := funext fun x => funext fun y => propext not_le
  unfold ordinaryStructure raw ordered
  congr 2

attribute [local instance low] ordered

omit [CompatibleArithmetic M] [M ⊨ peanoTheory] in
private theorem foundationPeanoMinus : M↓[ℒₒᵣ] ⊧* Arithmetic.PeanoMinus := ⟨by
  intro τ h
  rcases h <;> simp [models_iff, Semiformula.eval_bexsLTSucc]
  case addAssoc => intros; exact add_assoc _ _ _
  case addComm => intros; exact add_comm _ _
  case mulAssoc => intros; exact mul_assoc _ _ _
  case mulComm => intros; exact mul_comm _ _
  case addEqOfLt =>
    intro a b hab
    obtain ⟨c, hc⟩ := exists_add_of_le (le_of_lt hab)
    refine ⟨c, ?_, hc.symm⟩
    rw [hc]
    exact le_add_self
  case oneLeOfZeroLt =>
    intro a ha
    simpa using Order.add_one_le_iff.mpr ha
  case mulLtMul => intro a b c hab hc; exact mul_lt_mul_of_pos_right hab hc
  case distr => intros; exact mul_add _ _ _
  case ltTrans => intro a b c hab hbc; exact lt_trans hab hbc
  case ltTri => intros; exact lt_trichotomy _ _
  case equal h =>
    have hEq : M↓[ℒₒᵣ] ⊧* (FFL.FirstOrder.Theory.Eq ℒₒᵣ) := inferInstance
    exact models_theory_iff.mp hEq _ h⟩

omit [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M] in
private theorem foundation_induction (φ : ArithmeticSemiproposition 1) (f : ℕ → M) :
    φ.Eval ![(0 : M)] f → (∀ x : M, φ.Eval ![x] f → φ.Eval ![x+1] f) →
    ∀ x : M, φ.Eval ![x] f := by
  let v : Fin φ.fvSup → M := fun i => f i
  let ρ : ℕ → L2Term (φ.fvSup+1) := fun i =>
    if h : i < φ.fvSup then .var (Fin.castSucc ⟨i,h⟩) else .zero
  let σ : Fin 1 → L2Term (φ.fvSup+1) := fun _ => .var (Fin.last φ.fvSup)
  let ψ := translateFormula φ ρ σ
  have corr (x : M) : (raw M).Holds ψ (Fin.snoc v x) ↔ φ.Eval ![x] f := by
    rw [show ψ = translateFormula φ ρ σ from rfl, holds_translateFormula]
    have hb : (fun i => (raw M).evalTerm (Fin.snoc v x) (σ i)) = ![x] := by
      funext i
      obtain rfl := Subsingleton.elim i 0
      simp [σ, RawArithmetic.evalTerm]
    rw [hb,raw_structure_eq]
    apply Semiformula.eval_iff_of_funEqOn
    intro i hi
    simp only [ρ, dite_eq_left (Semiformula.lt_fvSup_of_fvar? hi), RawArithmetic.evalTerm]
    exact Fin.snoc_castSucc _ _ _
  intro hz hs x
  exact (corr x).mp <| raw_induction ψ v ((corr 0).mpr hz)
    (fun a ha => (corr (a+1)).mpr (hs a ((corr a).mp ha))) x

private theorem foundationISigmaOne : M↓[ℒₒᵣ] ⊧* Arithmetic.ISigma 1 := by
  rw [Arithmetic.ISigma, Arithmetic.InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff]
  refine ⟨foundationPeanoMinus, Semantics.modelsSet_iff.mpr ?_⟩
  rintro _ ⟨φ, _, rfl⟩
  simpa [models_iff, Semiformula.eval_univCl, Arithmetic.succInd,
    Semiformula.eval_substs, Matrix.constant_eq_singleton] using foundation_induction (M := M) φ

theorem rawBase : (raw M).Models OrdinaryArithmeticTheory := by
  apply (RawOrdinaryArithmetic.models_ordinaryBase_iff _).mpr
  rw [raw_structure_eq]
  exact foundationISigmaOne

theorem expansion_pa :
    letI := RawOrdinaryArithmetic.expansion (raw M) rawBase
    ModelsFirstOrderPA M := by
  let A := raw M
  have hb : A.Models OrdinaryArithmeticTheory := rawBase
  let _ := RawOrdinaryArithmetic.expansion A hb
  have hI : ModelsFirstOrderISigma 1 M := RawOrdinaryArithmetic.expansion_modelsISigma A hb
  intro m φ v hz hs x
  obtain ⟨ψ, ho, he⟩ := exists_ordinary_translation.{u} φ
  have corr (a : M) : A.Holds ψ (Fin.snoc v a) ↔ FOHolds φ (Fin.snoc v a) :=
    (RawOrdinaryArithmetic.holdsWith_expansion A hb ho (Fin.snoc v a) (emptySetAssignment M)).symm.trans
      (he hI (Fin.snoc v a) (emptySetAssignment M))
  exact (corr x).mp <| raw_induction ψ v ((corr 0).mpr hz)
    (fun a ha => (corr (a+1)).mpr (hs a ((corr a).mp ha))) x

end Foundation

section Abstract
variable (M : Type u) [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
attribute [local instance] commSemiringOfPaMinus linearOrderOfPaMinus
  isStrictOrderedRingOfPaMinus canonicallyOrderedAddOfPaMinus succAddOrderOfPaMinus
  compatibleArithmeticOfPaMinus

@[instance_reducible] noncomputable def expansion : ExpArith M :=
  RawOrdinaryArithmetic.expansion (raw M) rawBase

theorem models_expansion : @ModelsFirstOrderPA M (expansion M) := expansion_pa

end Abstract

end Pigeonhole_Principle.PaperLibExpansion
