module

public import Pigeonhole_Principle.SignedJumpDiagram
public import Pigeonhole_Principle.FirstOrderDefinableFunctions
public import Pigeonhole_Principle.ArithmeticTheorySyntax
public import Pigeonhole_Principle.ProofSoundness

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.FiniteProof

open ExpArith FirstOrderProof

universe u

variable {d : ℕ} (F : Fin d → FOFormula 1)

structure Instance (vars : ℕ) (d : ℕ) where
  schema : Fin d
  parameter : L2Term vars

def Instance.formula {r : ℕ} (a : Instance r d) : FOFormula r :=
  (F a.schema).substVars ![a.parameter]

theorem Instance.holds {M : Type u} [ExpArith M] {r : ℕ} (a : Instance r d) (v : Fin r → M) :
    FOHolds (a.formula F) v ↔ FOHolds (F a.schema) ![a.parameter.eval v] := by
  change ((F a.schema).substVars _).Holds v _ ↔ _
  rw [L2Formula.holds_substVars]
  apply (F a.schema).holds_congr _ (fun _ ↦ rfl)
  intro j
  fin_cases j
  rfl

structure Rule (T : FirstOrderProof.Theory) where
  vars : ℕ
  premises : List (Instance vars d)
  conclusion : Instance vars d
  derivation : Derivation T (premises.map (Instance.formula F)) (conclusion.formula F)

structure Trace (M : Type u) where
  length : M
  width : M
  tags : M
  parameters : M

variable {M : Type u} [ExpArith M]

def Trace.Matches (π : Trace M) (i : M) (j : Fin d) (q : M) : Prop :=
  seqAt π.width π.tags i = (j.val : M) ∧ seqAt π.width π.parameters i = q

def Trace.TrueAt (π : Trace M) (i : M) : Prop :=
  ∀ j : Fin d, seqAt π.width π.tags i = (j.val : M) →
    FOHolds (F j) ![seqAt π.width π.parameters i]

private theorem trueAt_definable (π : Trace M) (hI0 : ModelsISigma 0 M ∅) :
    FirstOrderDefinable (fun v : Fin 1 → M ↦ π.TrueAt F (v 0)) := by
  apply FirstOrderDefinable.fin_all
  intro j
  have ht : FirstOrderDefinable (fun v : Fin 1 → M ↦ seqAt π.width π.tags (v 0) = (j.val : M)) :=
    .of_delta0 ((Delta0Function.seq hI0 (.const _) (.const _) (.var 0)).eq (.const _))
  have hq : FirstOrderFunction (fun v : Fin 1 → M ↦ seqAt π.width π.parameters (v 0)) :=
    .of_delta0 (.seq hI0 (.const _) (.const _) (.var 0))
  exact ht.imp (((FirstOrderDefinable.of_formula (F j)).comp
    ![fun v : Fin 1 → M ↦ seqAt π.width π.parameters (v 0)] (by intro k; fin_cases k; exact hq)).congr
    (fun v ↦ iff_of_eq (congrArg (FOHolds (F j)) (by ext k; fin_cases k; rfl))))

def Trace.Checked (π : Trace M) {T : FirstOrderProof.Theory} (rules : List (Rule F T)) : Prop :=
  ∀ i < π.length, (∃ (j : Fin d) (q : M), π.Matches i j q ∧
    ((F j = signedJumpFormula.{u} ∧ OracleProgram.Computes ∅ q 0 0) ∨
     (F j = signedJumpFormula.{u}.not ∧ ¬OracleProgram.Computes ∅ q 0 0))) ∨
    ∃ R ∈ rules, ∃ v : Fin R.vars → M,
      π.Matches i R.conclusion.schema (R.conclusion.parameter.eval v) ∧
      ∀ a ∈ R.premises, ∃ l < i, π.Matches l a.schema (a.parameter.eval v)

theorem sound (hPA : ModelsFirstOrderPA M) {T : FirstOrderProof.Theory} (hT : ModelsTheory T M)
    (π : Trace M) {rules : List (Rule F T)} (checked : π.Checked F rules) :
    ∀ i < π.length, π.TrueAt F i := by
  classical
  have defbad : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 < π.length ∧ ¬π.TrueAt F (v 0)) :=
    (FirstOrderDefinable.of_delta0 ((Delta0Function.var 0).lt (.const _))).and
      (trueAt_definable F π hPA.isSigma0).not
  by_contra! hn
  obtain ⟨i,hi,ht⟩ := hn
  obtain ⟨i,⟨hi,ht⟩,least⟩ := defbad.exists_least hPA ⟨i,hi,ht⟩
  apply ht
  have use {j : Fin d} {q : M} (atRow : π.Matches i j q) (yes : FOHolds (F j) ![q]) : π.TrueAt F i := by
    intro k hk
    have hjk : j = k := Fin.ext (Nat.cast_injective (R := M) (atRow.1.symm.trans hk))
    simpa only [← hjk,atRow.2] using yes
  obtain ⟨j,q,atRow,(⟨he,hy⟩ | ⟨he,hn⟩)⟩ | ⟨R,_,v,atRow,prev⟩ := checked i hi
  · apply use atRow
    rw [he,signedJumpFormula_iff hPA.isSigma0]; exact hy
  · apply use atRow
    simpa only [he,FOHolds,L2Formula.holds_not] using (not_congr (signedJumpFormula_iff hPA.isSigma0 q)).mpr hn
  · apply use atRow
    apply (R.conclusion.holds F v).mp
    apply R.derivation.sound hT v
    intro ψ hψ
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hψ
    obtain ⟨l,hl,hrow⟩ := prev a ha
    have ok : π.TrueAt F l := by
      by_contra bad
      exact least l hl ⟨hl.trans hi,bad⟩
    have hp := ok a.schema hrow.1
    rw [hrow.2] at hp
    exact (a.holds F v).mpr hp

theorem no_refutation (hPA : ModelsFirstOrderPA M) (n : ℕ) (π : Trace M)
    {rules : List (Rule F (ISigmaTheory n))} (checked : π.Checked F rules) (i : M) (hi : i < π.length)
    (j : Fin d) (hj : F j = .falsum) : seqAt π.width π.tags i ≠ (j.val : M) := by
  intro h
  have hv := sound F hPA ((modelsISigmaTheory_iff n M).mpr (hPA.isSigma n)) π checked i hi j h
  rwa [hj] at hv

end Pigeonhole_Principle.UniversalSequence.FiniteProof
