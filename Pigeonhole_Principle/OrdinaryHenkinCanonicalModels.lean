module

public import Pigeonhole_Principle.OrdinaryHenkinLanguage

@[expose] public section

namespace Pigeonhole_Principle.OrdinaryHenkinBridge

open FFL FFL.FirstOrder OrdinaryRelative

universe u

abbrev CanonicalCarrier (M : Type u) (𝒮 : Set (Set M)) := Sum M {X : Set M // X ∈ 𝒮}

def canonicalNumberValue {M : Type u} [ExpArith M] {𝒮 : Set (Set M)} :
    CanonicalCarrier M 𝒮 → M
  | .inl x => x
  | .inr _ => 0

@[instance_reducible] def canonicalInterpretation (M : Type u) [ExpArith M]
    (𝒮 : Set (Set M)) : Tarski.Structure language (CanonicalCarrier M 𝒮) where
  func
    | _, .zero, _ => .inl 0
    | _, .one, _ => .inl 1
    | _, .add, v => .inl (canonicalNumberValue (v 0) + canonicalNumberValue (v 1))
    | _, .mul, v => .inl (canonicalNumberValue (v 0) * canonicalNumberValue (v 1))
  rel
    | _, .equal, v => v 0 = v 1
    | _, .le, v => canonicalNumberValue (v 0) ≤ canonicalNumberValue (v 1)
    | _, .number, v => ∃ x : M, v 0 = .inl x
    | _, .set, v => ∃ X : {X : Set M // X ∈ 𝒮}, v 0 = .inr X
    | _, .member, v => match v 0, v 1 with
      | .inl x, .inr X => x ∈ X.val
      | _, _ => False

attribute [local instance] canonicalInterpretation

instance canonicalInterpretationEq (M : Type u) [ExpArith M] (𝒮 : Set (Set M)) :
    Tarski.Structure.Eq language (CanonicalCarrier M 𝒮) where
  eq _ _ := Iff.rfl

private theorem canonical_env_extend {U V : Type*} {m n : ℕ}
    (f : V → U) (η : Fin m → Fin n) (e : Fin n → U) (v : Fin m → V)
    (x : V) (hη : ∀ i, e (η i) = f (v i)) :
    ∀ i : Fin (m + 1), Matrix.vecCons (f x) e (extendPositions η i) =
      f (Fin.snoc (α := fun _ ↦ V) v x i) := by
  intro i
  cases i using Fin.lastCases <;> simp [extendPositions, hη]

private theorem canonical_env_lift {U V : Type*} {m n : ℕ}
    (f : V → U) (η : Fin m → Fin n) (e : Fin n → U) (v : Fin m → V)
    (x : U) (hη : ∀ i, e (η i) = f (v i)) :
    ∀ i, Matrix.vecCons x e ((Fin.succ ∘ η) i) = f (v i) := by
  intro i
  simpa only [Function.comp_apply, Matrix.cons_val_succ] using hη i

theorem canonical_val_translateTerm {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    {m n : ℕ} (t : L2Term m) (ht : TermIsOrdinary t) (η : Fin m → Fin n)
    (e : Fin n → CanonicalCarrier M 𝒮) (v : Fin m → M)
    (hη : ∀ i, e (η i) = .inl (v i)) :
    (translateTerm η t).val e Empty.elim = .inl (t.eval v) := by
  induction t with
  | var i => exact hη i
  | zero => rfl
  | one => rfl
  | add t s iht ihs =>
      simp only [translateTerm, Semiterm.val_func, Matrix.comp₂, iht ht.1, ihs ht.2]
      rfl
  | mul t s iht ihs =>
      simp only [translateTerm, Semiterm.val_func, Matrix.comp₂, iht ht.1, ihs ht.2]
      rfl
  | exp2 t _ => exact ht.elim

theorem canonical_eval_translateArith {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    {m k n : ℕ} (φ : L2Formula m k) (hφ : FormulaIsOrdinary φ) (η : Fin m → Fin n) (σ : Fin k → Fin n)
    (e : Fin n → CanonicalCarrier M 𝒮) (v : Fin m → M)
    (X : Fin k → {X : Set M // X ∈ 𝒮})
    (hη : ∀ i, e (η i) = .inl (v i)) (hσ : ∀ i, e (σ i) = .inr (X i)) :
    (translateArith φ η σ).Eval e Empty.elim ↔ φ.Holds v (Subtype.val ∘ X) := by
  induction φ generalizing n with
  | falsum => rfl
  | eq t s =>
      simp only [translateArith, Semiformula.eval_rel, Matrix.comp₂,
        canonical_val_translateTerm t hφ.1 η e v hη,
        canonical_val_translateTerm s hφ.2 η e v hη, L2Formula.holds_eq]
      change (Sum.inl (t.eval v) : CanonicalCarrier M 𝒮) = .inl (s.eval v) ↔ _
      exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
  | le t s =>
      simp only [translateArith, Semiformula.eval_rel, Matrix.comp₂,
        canonical_val_translateTerm t hφ.1 η e v hη,
        canonical_val_translateTerm s hφ.2 η e v hη, L2Formula.holds_le]
      rfl
  | mem i t =>
      simp only [translateArith, Semiformula.eval_rel, Matrix.comp₂,
        canonical_val_translateTerm t hφ η e v hη, Semiterm.val_bvar, hσ,
        L2Formula.holds_mem]
      rfl
  | imp φ ψ ihφ ihψ =>
      simp only [translateArith, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, L2Formula.holds_imp]
      exact imp_congr (ihφ hφ.1 η σ e v X hη hσ) (ihψ hφ.2 η σ e v X hη hσ)
  | all φ ih =>
      simp only [translateArith, eval_all_constructor, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, numberAtom, Semiformula.eval_rel, Matrix.comp₁,
        Semiterm.val_bvar, Matrix.cons_val_zero]
      change (∀ x : CanonicalCarrier M 𝒮, (∃ a : M, x = .inl a) →
        (translateArith φ (extendPositions η) (Fin.succ ∘ σ)).Eval
          (Matrix.vecCons x e) Empty.elim) ↔
        ∀ a : M, φ.Holds (Fin.snoc v a) (Subtype.val ∘ X)
      constructor
      · intro hall a
        exact (ih hφ _ _ _ _ X (canonical_env_extend Sum.inl η e v a hη)
          (canonical_env_lift Sum.inr σ e X (.inl a) hσ)).mp
            (hall (.inl a) ⟨a, rfl⟩)
      · rintro hall _ ⟨a, rfl⟩
        exact (ih hφ _ _ _ _ X (canonical_env_extend Sum.inl η e v a hη)
          (canonical_env_lift Sum.inr σ e X (.inl a) hσ)).mpr (hall a)

theorem canonical_eval_translate {M : Type u} [ExpArith M] {𝒮 : Set (Set M)}
    {m k n : ℕ} (φ : SecondOrderProof.Formula m k) (hφ : SecondOrderIsOrdinary φ)
    (η : Fin m → Fin n) (σ : Fin k → Fin n)
    (e : Fin n → CanonicalCarrier M 𝒮) (v : Fin m → M)
    (X : Fin k → {X : Set M // X ∈ 𝒮})
    (hη : ∀ i, e (η i) = .inl (v i)) (hσ : ∀ i, e (σ i) = .inr (X i)) :
    (translate φ η σ).Eval e Empty.elim ↔ φ.Holds v (Subtype.val ∘ X) 𝒮 := by
  induction φ generalizing n with
  | arith φ => exact canonical_eval_translateArith φ hφ η σ e v X hη hσ
  | imp φ ψ ihφ ihψ =>
      simp only [translate, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, SecondOrderProof.Formula.holds_imp]
      exact imp_congr (ihφ hφ.1 η σ e v X hη hσ) (ihψ hφ.2 η σ e v X hη hσ)
  | allNumber φ ih =>
      simp only [translate, eval_all_constructor, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, numberAtom, Semiformula.eval_rel, Matrix.comp₁,
        Semiterm.val_bvar, Matrix.cons_val_zero]
      change (∀ x : CanonicalCarrier M 𝒮, (∃ a : M, x = .inl a) →
        (translate φ (extendPositions η) (Fin.succ ∘ σ)).Eval
          (Matrix.vecCons x e) Empty.elim) ↔
        ∀ a : M, φ.Holds (Fin.snoc v a) (Subtype.val ∘ X) 𝒮
      constructor
      · intro hall a
        exact (ih hφ _ _ _ _ X (canonical_env_extend Sum.inl η e v a hη)
          (canonical_env_lift Sum.inr σ e X (.inl a) hσ)).mp
            (hall (.inl a) ⟨a, rfl⟩)
      · rintro hall _ ⟨a, rfl⟩
        exact (ih hφ _ _ _ _ X (canonical_env_extend Sum.inl η e v a hη)
          (canonical_env_lift Sum.inr σ e X (.inl a) hσ)).mpr (hall a)
  | allSet φ ih =>
      simp only [translate, eval_all_constructor, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq, setAtom, Semiformula.eval_rel, Matrix.comp₁,
        Semiterm.val_bvar, Matrix.cons_val_zero]
      change (∀ x : CanonicalCarrier M 𝒮, (∃ A : {A : Set M // A ∈ 𝒮}, x = .inr A) →
        (translate φ (Fin.succ ∘ η) (extendPositions σ)).Eval
          (Matrix.vecCons x e) Empty.elim) ↔
        ∀ A : Set M, A ∈ 𝒮 → φ.Holds v (Fin.snoc (Subtype.val ∘ X) A) 𝒮
      constructor
      · intro hall A hA
        have h := (ih hφ _ _ _ v (Fin.snoc X ⟨A, hA⟩)
          (canonical_env_lift Sum.inl η e v (.inr ⟨A, hA⟩) hη)
          (canonical_env_extend Sum.inr σ e X ⟨A, hA⟩ hσ)).mp
            (hall (.inr ⟨A, hA⟩) ⟨⟨A, hA⟩, rfl⟩)
        simpa only [Fin.comp_snoc] using h
      · rintro hall _ ⟨A, rfl⟩
        apply (ih hφ _ _ _ v (Fin.snoc X A)
          (canonical_env_lift Sum.inl η e v (.inr A) hη)
          (canonical_env_extend Sum.inr σ e X A hσ)).mpr
        simpa only [Fin.comp_snoc] using hall A.val A.property

theorem canonical_models_translateSentence {M : Type u} [ExpArith M]
    (𝒮 : Set (Set M)) (φ : SecondOrderProof.Formula 0 0) (hφ : SecondOrderIsOrdinary φ) :
    (CanonicalCarrier M 𝒮)↓[language] ⊧ translateSentence φ ↔
      φ.Holds (Fin.elim0 : Fin 0 → M) Fin.elim0 𝒮 := by
  have hcomp : Subtype.val ∘ (Fin.elim0 : Fin 0 → {X : Set M // X ∈ 𝒮}) = Fin.elim0 :=
    funext fun i ↦ Fin.elim0 i
  simpa only [models_iff, Semiformula.Realize, translateSentence, hcomp, Matrix.empty_eq] using
    canonical_eval_translate (𝒮 := 𝒮) φ hφ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

theorem canonical_models_sortTheory {M : Type u} [ExpArith M] (𝒮 : Set (Set M)) :
    (CanonicalCarrier M 𝒮)↓[language] ⊧* sortTheory := by
  constructor
  rintro _ ⟨a, rfl⟩
  cases a <;>
    simp [models_iff, Semiformula.Realize, sortAxiom, numberAtom, canonicalInterpretation]

end Pigeonhole_Principle.OrdinaryHenkinBridge
