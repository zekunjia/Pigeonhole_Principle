module

public import Pigeonhole_Principle.GroundSkolemReflection
public import Pigeonhole_Principle.GroundTermModel
public import Pigeonhole_Principle.GroundWitnessSyntax

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

open ExpArith

universe u
variable {M : Type u} [ExpArith M] {hPA : ModelsFirstOrderPA M} {K : ℕ} {decode : ℕ → Schema}

abbrev Key := {p : ℕ} → FOFormula (p+1) → ℕ

def supported (key : Key) (K : ℕ) : {p : ℕ} → FOFormula p → Prop
  | _, .falsum | _, .eq _ _ | _, .le _ _ => True
  | _, .mem i _ => i.elim0
  | _, .imp φ ψ => supported key K φ ∧ supported key K ψ
  | _, .all ψ => key ψ < K ∧ supported key K ψ

def supportBound (key : Key) : {p : ℕ} → FOFormula p → ℕ
  | _, .falsum | _, .eq _ _ | _, .le _ _ => 0
  | _, .mem i _ => i.elim0
  | _, .imp φ ψ => max (supportBound key φ) (supportBound key ψ)
  | _, .all ψ => max (key ψ+1) (supportBound key ψ)

theorem supported_of_bound (key : Key) {p : ℕ} (φ : FOFormula p) (K : ℕ)
    (hb : supportBound key φ ≤ K) : supported key K φ := by
  cases φ with
  | falsum | eq | le => simp [supported]
  | mem j _ => exact j.elim0
  | imp φ ψ =>
    rw [supported]
    rw [supportBound] at hb
    exact ⟨supported_of_bound key φ K ((le_max_left ..).trans hb),supported_of_bound key ψ K ((le_max_right ..).trans hb)⟩
  | all ψ =>
    rw [supported]
    rw [supportBound] at hb
    exact ⟨(le_max_left ..).trans hb,supported_of_bound key ψ K ((le_max_right ..).trans hb)⟩
termination_by sizeOf φ

namespace Fragment

variable (D : Fragment hPA K decode)

abbrev val := D.evaluation.eval

private theorem val_app (f s t : M) : D.val (app f s t) = D.interpret f (D.val s) (D.val t) := D.evaluation.application ..
private theorem val_lit (a : M) : D.val (lit a) = a := D.evaluation.numeral a

theorem eval_packedArgs {n : ℕ} (v : Fin n → M) : D.val (packedArgs v) = pack (D.val ∘ v) := by
  induction n with
  | zero => exact D.evaluation.numeral 0
  | succ n ih =>
    change D.val (app 3 (v 0) (packedArgs (Fin.tail v))) = mPair (D.val (v 0)) (pack _)
    rw [D.val_app,D.pair,ih]
    rfl

theorem eval_groundTerm {n : ℕ} (v : Fin n → M) (t : L2Term n) :
    D.val (groundTerm v t) = t.eval (D.val ∘ v) := by
  induction t with
  | var => rfl
  | zero => exact D.evaluation.numeral 0
  | one => exact D.evaluation.numeral 1
  | add s t hs ht => exact (D.evaluation.application ..).trans ((D.add ..).trans (congrArg₂ (·+·) hs ht))
  | mul s t hs ht => exact (D.evaluation.application ..).trans ((D.mul ..).trans (congrArg₂ (·*·) hs ht))
  | exp2 t h => exact (D.evaluation.application ..).trans ((D.exp ..).trans (congrArg exp2 h))

def relation (p x y : M) : Prop := (p = 0 ∧ x = y) ∨ (p = 1 ∧ x ≤ y)

private theorem relation_definable : FirstOrderDefinable (fun v : Fin 3 → M ↦ relation (v 0) (v 1) (v 2)) :=
  .of_delta0 ((((Delta0Function.var 0).eq (.const 0)).and ((Delta0Function.var 1).eq (.var 2))).or
    (((Delta0Function.var 0).eq (.const 1)).and ((Delta0Function.var 1).le (.var 2))))

noncomputable def assignment : Set M := {q | relation (mUnpair1 q)
  (D.val (mUnpair1 (mUnpair2 q))) (D.val (mUnpair2 (mUnpair2 q)))}

theorem atom_mem (p s t : M) : atom p s t ∈ D.assignment ↔ relation p (D.val s) (D.val t) := by
  change relation _ _ _ ↔ _
  simp only [atom,mUnpair1_mPair hPA.isSigma0,mUnpair2_mPair hPA.isSigma0]

theorem assignment_mask (b : M) : ∃ A < exp2 b, ∀ q < b, bitM A q = 1 ↔ q ∈ D.assignment := by
  obtain ⟨A,hA,ht⟩ := finite_atomic_truth hPA D.evaluation relation relation_definable b
  refine ⟨A,hA,fun q hq ↦ ?_⟩
  have hp : atom (mUnpair1 q) (mUnpair1 (mUnpair2 q)) (mUnpair2 (mUnpair2 q)) = q := by
    simp only [atom,mPair_mUnpair hPA.isSigma0]
  rw [←hp] at hq ⊢
  exact (ht _ _ _ hq).trans (D.atom_mem ..).symm

variable (key : Key) (hkey : ∀ {n : ℕ} (ψ : FOFormula (n+1)), decode (key ψ) = ⟨n,ψ⟩)

include hkey

theorem eval_counter {n : ℕ} {ψ : FOFormula (n+1)} (ok : key ψ < K) (v : Fin n → M) :
    D.val (canonicalCounter key ψ v) = counterValue hPA ⟨n,ψ⟩ (pack (D.val ∘ v)) := by
  rw [canonicalCounter,D.val_app,D.counter ok,D.eval_packedArgs,hkey]

theorem eval_predecessor {n : ℕ} {ψ : FOFormula (n+1)} (ok : key ψ < K) (v : Fin n → M) :
    D.val (inductionPredecessor key ψ v) = subM (counterValue hPA ⟨n,ψ⟩ (pack (D.val ∘ v))) 1 := by
  rw [inductionPredecessor,D.val_app,D.predecessor ok,D.eval_packedArgs,hkey]

theorem sat_iff {n : ℕ} (ψ : FOFormula n) (ok : supported key K ψ) (v : Fin n → M) :
    sat D.assignment (canonicalCounter key) ψ v ↔ FOHolds ψ (D.val ∘ v) := by
  cases ψ with
  | falsum => rw [sat]; rfl
  | mem i _ => exact i.elim0
  | eq a b =>
    rw [sat]
    simp only [D.atom_mem,relation,zero_ne_one,false_and,or_false,true_and,D.eval_groundTerm]
    rfl
  | le a b =>
    rw [sat]
    simp only [D.atom_mem,relation,one_ne_zero,false_and,false_or,true_and,D.eval_groundTerm]
    rfl
  | imp φ ψ =>
    rw [supported] at ok
    rw [sat]
    exact imp_congr (sat_iff φ ok.1 v) (sat_iff ψ ok.2 v)
  | all ψ =>
    rw [supported] at ok
    rw [sat,sat_iff ψ ok.2,Fin.comp_snoc,D.eval_counter key hkey ok.1]
    exact (universal_counter_iff hPA ψ (D.val ∘ v)).symm
termination_by sizeOf ψ

theorem instantiate {n : ℕ} (ψ : FOFormula (n+1)) (ok : key ψ < K) (inside : supported key K ψ)
    (v : Fin n → M) (t : M) : sat D.assignment (canonicalCounter key) ψ (Fin.snoc v (canonicalCounter key ψ v)) →
      sat D.assignment (canonicalCounter key) ψ (Fin.snoc v t) := by
  rw [D.sat_iff key hkey ψ inside,D.sat_iff key hkey ψ inside,Fin.comp_snoc,Fin.comp_snoc,D.eval_counter key hkey ok]
  exact fun h ↦ (universal_counter_iff hPA ψ _).mpr h _

theorem induction_failure {n : ℕ} (ψ : FOFormula (n+1)) (ok : key ψ < K) (inside : supported key K ψ)
    (v : Fin n → M) (t : M) :
    let S a := sat D.assignment (canonicalCounter key) ψ (Fin.snoc v a)
    let c := inductionPredecessor key ψ v
    S (lit 0) → ¬S t → S c ∧ ¬ S (app 0 c (lit 1)) := by
  dsimp only
  simp_rw [D.sat_iff key hkey ψ inside,Fin.comp_snoc]
  rw [D.val_lit,D.val_app,D.add,D.val_lit,D.eval_predecessor key hkey ok]
  intro h₀ hbad
  exact predecessor_of_failure hPA ψ (D.val ∘ v) h₀ (D.val t) hbad

end Fragment
end Pigeonhole_Principle.UniversalSequence.Ground
