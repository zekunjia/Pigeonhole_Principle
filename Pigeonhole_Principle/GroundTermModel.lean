module

public import Pigeonhole_Principle.GroundSyntax
public import Pigeonhole_Principle.RawArithmeticModels
public import Pigeonhole_Principle.FullArithmeticDefinability

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

open ExpArith FirstOrderProof

universe u
variable {M : Type u} [ExpArith M]

abbrev Counter (M : Type u) := {m : ℕ} → FOFormula (m+1) → (Fin m → M) → M

noncomputable def groundTerm {m : ℕ} (v : Fin m → M) : L2Term m → M
  | .var i => v i
  | .zero => lit 0
  | .one => lit 1
  | .add s t => app 0 (groundTerm v s) (groundTerm v t)
  | .mul s t => app 1 (groundTerm v s) (groundTerm v t)
  | .exp2 t => app 2 (groundTerm v t) (lit 0)

def sat (X : Set M) (w : Counter M) : {m : ℕ} → FOFormula m → (Fin m → M) → Prop
  | _, .falsum, _ => False
  | _, .eq s t, v => atom 0 (groundTerm v s) (groundTerm v t) ∈ X
  | _, .le s t, v => atom 1 (groundTerm v s) (groundTerm v t) ∈ X
  | _, .mem i _, _ => i.elim0
  | _, .imp φ ψ, v => sat X w φ v → sat X w ψ v
  | _, .all ψ, v => sat X w ψ (Fin.snoc v (w ψ v))

structure Coherent (X : Set M) (w : Counter M) : Prop where
  refl (s : M) : atom 0 s s ∈ X
  symm {s t : M} : atom 0 s t ∈ X → atom 0 t s ∈ X
  trans {s t r : M} : atom 0 s t ∈ X → atom 0 t r ∈ X → atom 0 s r ∈ X
  appCong (f : M) {s s' t t' : M} : atom 0 s s' ∈ X → atom 0 t t' ∈ X →
    atom 0 (app f s t) (app f s' t') ∈ X
  leCong {s s' t t' : M} : atom 0 s s' ∈ X → atom 0 t t' ∈ X → atom 1 s t ∈ X →
    atom 1 s' t' ∈ X
  instantiate {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) (t : M) :
    sat X w ψ (Fin.snoc v (w ψ v)) → sat X w ψ (Fin.snoc v t)

namespace Coherent

variable {X : Set M} {w : Counter M} (D : Coherent X w)

def setoid : Setoid M where
  r := fun s t ↦ atom 0 s t ∈ X
  iseqv := ⟨D.refl, D.symm, D.trans⟩

abbrev Model := Quotient D.setoid

def ofTerm (s : M) : D.Model := Quotient.mk D.setoid s

theorem ofTerm_eq_iff (s t : M) : D.ofTerm s = D.ofTerm t ↔ atom 0 s t ∈ X :=
  Quotient.eq

noncomputable def interpretApp (f : M) : D.Model → D.Model → D.Model :=
  Quotient.map₂ (app f) (fun _ _ hs _ _ ht ↦ D.appCong f hs ht)

def interpretLe : D.Model → D.Model → Prop :=
  Quotient.lift₂ (fun s t ↦ atom 1 s t ∈ X) (fun _ _ _ _ hs ht ↦
    propext ⟨D.leCong hs ht, D.leCong (D.symm hs) (D.symm ht)⟩)

noncomputable def raw : RawArithmetic D.Model where
  zero := D.ofTerm (lit 0)
  one := D.ofTerm (lit 1)
  add := D.interpretApp 0
  mul := D.interpretApp 1
  exp2 := fun s ↦ D.interpretApp 2 s (D.ofTerm (lit 0))
  le := D.interpretLe

theorem value_term {m : ℕ} (v : Fin m → M) (t : L2Term m) :
    D.raw.evalTerm (D.ofTerm ∘ v) t = D.ofTerm (groundTerm v t) := by
  induction t with
  | var | zero | one => rfl
  | add t s ht hs => exact congrArg₂ D.raw.add ht hs
  | mul t s ht hs => exact congrArg₂ D.raw.mul ht hs
  | exp2 t h => exact congrArg D.raw.exp2 h

theorem truth : {m : ℕ} → (φ : FOFormula m) → (v : Fin m → M) →
    (D.raw.Holds φ (D.ofTerm ∘ v) ↔ sat X w φ v)
  | _, .falsum, _ => by rw [sat]; rfl
  | _, .eq t s, v => by
    rw [sat]
    exact (congrArg₂ (· = ·) (D.value_term v t) (D.value_term v s)).to_iff.trans (D.ofTerm_eq_iff _ _)
  | _, .le t s, v => by
    rw [sat]
    exact (congrArg₂ D.raw.le (D.value_term v t) (D.value_term v s)).to_iff
  | _, .mem i _, _ => i.elim0
  | _, .imp φ ψ, v => by
    rw [sat]
    exact imp_congr (truth φ v) (truth ψ v)
  | _, .all ψ, v => by
    rw [sat]
    have hyp (t : M) :
        D.raw.Holds ψ (Fin.snoc (D.ofTerm ∘ v) (D.ofTerm t)) ↔ sat X w ψ (Fin.snoc v t) := by
      rw [← Fin.comp_snoc]
      exact truth ψ _
    constructor
    · intro h
      exact (hyp _).mp (h _)
    · intro h y
      induction y using Quotient.inductionOn with
      | _ t => exact (hyp t).mpr (D.instantiate ψ v t h)

theorem arithmetic (axioms : ∀ a : ArithmeticAxiom, sat X w (arithmeticAxiomSentence a) Fin.elim0) :
    D.raw.Laws := by
  apply D.raw.laws_of_models
  rintro _ ⟨a,rfl⟩
  have h := (D.truth (arithmeticAxiomSentence a) Fin.elim0).mpr (axioms a)
  have he : D.ofTerm ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := funext fun i ↦ i.elim0
  rwa [he] at h

theorem formula_truth (a : D.raw.Laws) {m : ℕ} (φ : FOFormula m) (v : Fin m → M) :
    letI := a.expArith
    FOHolds φ (D.ofTerm ∘ v) ↔ sat X w φ v :=
  (D.raw.holds_expArith a φ _).trans (D.truth φ v)

theorem pa (a : D.raw.Laws)
    (ind : ∀ {m : ℕ} (φ : FOFormula (m+1)) (v : Fin m → M), sat X w (inductionInstance φ) v) :
    letI := a.expArith
    ModelsFirstOrderPA D.Model := by
  let _ := a.expArith
  intro m φ vs
  let v (i : Fin m) : M := (vs i).out
  have same : D.ofTerm ∘ v = vs := funext fun i ↦ Quotient.out_eq (vs i)
  apply (holds_inductionInstance_iff φ vs).mp
  rw [← same]
  exact (D.formula_truth a _ v).mpr (ind φ v)

theorem pa_of_predecessor (a : D.raw.Laws) (pred : Counter M)
    (failStep : ∀ {m : ℕ} (φ : FOFormula (m+1)) (v : Fin m → M) (t : M),
      sat X w φ (Fin.snoc v (lit 0)) → ¬ sat X w φ (Fin.snoc v t) →
      sat X w φ (Fin.snoc v (pred φ v)) ∧
        ¬ sat X w φ (Fin.snoc v (app 0 (pred φ v) (lit 1)))) :
    letI := a.expArith
    ModelsFirstOrderPA D.Model := by
  let _ := a.expArith
  intro m φ vs hz step y
  let v (i : Fin m) := (vs i).out
  have same : D.ofTerm ∘ v = vs := funext fun i ↦ Quotient.out_eq (vs i)
  have equiv (q : M) : FOHolds φ (Fin.snoc vs (D.ofTerm q)) ↔ sat X w φ (Fin.snoc v q) := by
    have h := D.formula_truth a φ (Fin.snoc v q)
    rwa [Fin.comp_snoc,same] at h
  induction y using Quotient.inductionOn with
  | _ t =>
    by_contra h
    obtain ⟨hy,hn⟩ := failStep φ v t ((equiv _).mp hz) (fun h' ↦ h ((equiv _).mpr h'))
    exact hn ((equiv _).mp (step (D.ofTerm (pred φ v)) ((equiv _).mpr hy)))

end Coherent
end Pigeonhole_Principle.UniversalSequence.Ground
