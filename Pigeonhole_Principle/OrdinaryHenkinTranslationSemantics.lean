module

public import Pigeonhole_Principle.OrdinaryHenkinLanguage

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryHenkinBridge

open FFL FFL.FirstOrder
open Pigeonhole_Principle.FirstOrderProof OrdinaryRelative

universe u

private theorem env_extend {U V : Type*} {m n : ℕ}
    (f : V → U) (η : Fin m → Fin n) (e : Fin n → U) (v : Fin m → V)
    (x : V) (hη : ∀ i, e (η i) = f (v i)) :
    ∀ i : Fin (m + 1), Matrix.vecCons (f x) e (extendPositions η i) =
      f ((Fin.snoc v x : Fin (m + 1) → V) i) := by
  intro i
  cases i using Fin.lastCases <;> simp [extendPositions, hη]

private theorem env_lift {U V : Type*} {m n : ℕ}
    (f : V → U) (η : Fin m → Fin n) (e : Fin n → U) (v : Fin m → V)
    (x : U) (hη : ∀ i, e (η i) = f (v i)) :
    ∀ i, Matrix.vecCons x e ((Fin.succ ∘ η) i) = f (v i) := by
  intro i
  simpa only [Function.comp_apply, Matrix.cons_val_succ] using hη i

variable {U : Type u} [S : Tarski.Structure language U]

theorem val_translateTerm (h : SortLaws U) {m n : ℕ} (t : L2Term m) (ht : TermIsOrdinary t)
    (η : Fin m → Fin n) (e : Fin n → U) (v : Fin m → NumberDomain U)
    (hη : ∀ i, e (η i) = (v i).val) :
    (translateTerm η t).val e Empty.elim = ((rawArithmetic U h).evalTerm v t).val := by
  induction t with
  | var i => exact hη i
  | zero => simp [translateTerm, RawArithmetic.evalTerm, rawArithmetic]
  | one => simp [translateTerm, RawArithmetic.evalTerm, rawArithmetic]
  | add t s iht ihs =>
      simp only [translateTerm, Semiterm.val_func, Matrix.comp₂, iht ht.1, ihs ht.2]
      rfl
  | mul t s iht ihs =>
      simp only [translateTerm, Semiterm.val_func, Matrix.comp₂, iht ht.1, ihs ht.2]
      rfl
  | exp2 t _ => exact ht.elim

theorem eval_translateArith [Tarski.Structure.Eq language U]
    (h : SortLaws U) {m k n : ℕ} (φ : L2Formula m k) (hφ : FormulaIsOrdinary φ)
    (η : Fin m → Fin n) (σ : Fin k → Fin n) (e : Fin n → U)
    (v : Fin m → NumberDomain U) (X : Fin k → SetDomain U)
    (hη : ∀ i, e (η i) = (v i).val) (hσ : ∀ i, e (σ i) = (X i).val) :
    (translateArith φ η σ).Eval e Empty.elim ↔
      (rawArithmetic U h).HoldsWith φ v (extension U ∘ X) := by
  induction φ generalizing n with
  | falsum => rfl
  | eq t s =>
      rw [translateArith, Semiformula.eval_rel, Matrix.comp₂]
      simp only [val_translateTerm h _ hφ.1 η e v hη, val_translateTerm h _ hφ.2 η e v hη, RawArithmetic.HoldsWith]
      exact (Tarski.Structure.eq_lang (L := language)).trans Subtype.val_inj
  | le t s =>
      simp only [translateArith, Semiformula.eval_rel, Matrix.comp₂,
        val_translateTerm h _ hφ.1 η e v hη, val_translateTerm h _ hφ.2 η e v hη, RawArithmetic.HoldsWith, rawArithmetic]
  | mem i t =>
      simp only [translateArith, Semiformula.eval_rel, Matrix.comp₂,
        Semiterm.val_bvar, hσ, val_translateTerm h _ hφ η e v hη,
        RawArithmetic.HoldsWith, Function.comp_apply, extension, Set.mem_ofPred_eq]
  | imp φ ψ ihφ ihψ =>
      simp only [translateArith, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, RawArithmetic.HoldsWith]
      exact imp_congr (ihφ hφ.1 η σ e v X hη hσ) (ihψ hφ.2 η σ e v X hη hσ)
  | all φ ih =>
      simp only [translateArith, eval_all_constructor, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, numberAtom, Semiformula.eval_rel, Matrix.comp₁,
        Semiterm.val_bvar, Matrix.cons_val_zero]
      change (∀ x : U, IsNumber U x →
        (translateArith φ (extendPositions η) (Fin.succ ∘ σ)).Eval
          (Matrix.vecCons x e) Empty.elim) ↔
        ∀ x : NumberDomain U, (rawArithmetic U h).HoldsWith φ
          (Fin.snoc v x) (extension U ∘ X)
      constructor
      · intro hall x
        exact (ih hφ _ _ _ _ X (env_extend Subtype.val η e v x hη)
          (env_lift Subtype.val σ e X x.val hσ)).mp (hall x.val x.property)
      · intro hall x hx
        exact (ih hφ _ _ _ _ X (env_extend Subtype.val η e v ⟨x, hx⟩ hη)
          (env_lift Subtype.val σ e X x hσ)).mpr (hall ⟨x, hx⟩)

theorem eval_translate [Tarski.Structure.Eq language U]
    (h : SortLaws U) {m k n : ℕ} (φ : SecondOrderProof.Formula m k) (hφ : SecondOrderIsOrdinary φ)
    (η : Fin m → Fin n) (σ : Fin k → Fin n) (e : Fin n → U)
    (v : Fin m → NumberDomain U) (X : Fin k → SetDomain U)
    (hη : ∀ i, e (η i) = (v i).val) (hσ : ∀ i, e (σ i) = (X i).val) :
    (translate φ η σ).Eval e Empty.elim ↔
      φ.rawHolds (rawArithmetic U h) v (extension U ∘ X) (secondOrderDomain U) := by
  induction φ generalizing n with
  | arith φ => exact eval_translateArith h φ hφ η σ e v X hη hσ
  | imp φ ψ ihφ ihψ =>
      simp only [translate, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, SecondOrderProof.Formula.rawHolds]
      exact imp_congr (ihφ hφ.1 η σ e v X hη hσ) (ihψ hφ.2 η σ e v X hη hσ)
  | allNumber φ ih =>
      simp only [translate, eval_all_constructor, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, numberAtom, Semiformula.eval_rel, Matrix.comp₁,
        Semiterm.val_bvar, Matrix.cons_val_zero]
      change (∀ x : U, IsNumber U x →
        (translate φ (extendPositions η) (Fin.succ ∘ σ)).Eval
          (Matrix.vecCons x e) Empty.elim) ↔
        ∀ x : NumberDomain U, φ.rawHolds (rawArithmetic U h)
          (Fin.snoc v x) (extension U ∘ X) (secondOrderDomain U)
      constructor
      · intro hall x
        exact (ih hφ _ _ _ _ X (env_extend Subtype.val η e v x hη)
          (env_lift Subtype.val σ e X x.val hσ)).mp (hall x.val x.property)
      · intro hall x hx
        exact (ih hφ _ _ _ _ X (env_extend Subtype.val η e v ⟨x, hx⟩ hη)
          (env_lift Subtype.val σ e X x hσ)).mpr (hall ⟨x, hx⟩)
  | allSet φ ih =>
      simp only [translate, eval_all_constructor, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, setAtom, Semiformula.eval_rel, Matrix.comp₁,
        Semiterm.val_bvar, Matrix.cons_val_zero]
      change (∀ x : U, IsSet U x →
        (translate φ (Fin.succ ∘ η) (extendPositions σ)).Eval
          (Matrix.vecCons x e) Empty.elim) ↔
        ∀ Y : Set (NumberDomain U), Y ∈ secondOrderDomain U →
          φ.rawHolds (rawArithmetic U h) v (Fin.snoc (extension U ∘ X) Y)
            (secondOrderDomain U)
      constructor
      · intro hall Y hY
        obtain ⟨y, rfl⟩ := hY
        have hy := (ih hφ _ _ _ v (Fin.snoc X y)
          (env_lift Subtype.val η e v y.val hη)
          (env_extend Subtype.val σ e X y hσ)).mp (hall y.val y.property)
        simpa only [Fin.comp_snoc] using hy
      · intro hall y hy
        apply (ih hφ _ _ _ v (Fin.snoc X ⟨y, hy⟩)
          (env_lift Subtype.val η e v y hη)
          (env_extend Subtype.val σ e X ⟨y, hy⟩ hσ)).mpr
        simpa only [Fin.comp_snoc] using
          hall (extension U ⟨y, hy⟩) ⟨⟨y, hy⟩, rfl⟩

theorem models_translateSentence [Nonempty U] [Tarski.Structure.Eq language U]
    (h : SortLaws U) (φ : SecondOrderProof.Formula 0 0) (hφ : SecondOrderIsOrdinary φ) :
    U↓[language] ⊧ translateSentence φ ↔
      φ.rawHolds (rawArithmetic U h) Fin.elim0 Fin.elim0 (secondOrderDomain U) := by
  have hcomp : extension U ∘ (Fin.elim0 : Fin 0 → SetDomain U) = Fin.elim0 :=
    funext fun i ↦ Fin.elim0 i
  simpa only [models_iff, Semiformula.Realize, translateSentence, hcomp, Matrix.empty_eq] using
    eval_translate h φ hφ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

end Pigeonhole_Principle.OrdinaryHenkinBridge
