module

public import Pigeonhole_Principle.DeltaOneParameters
public import Pigeonhole_Principle.HalfTreeSyntax

@[expose] public section
namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith Pigeonhole_Principle.BinaryTree Randomness

universe u
variable {M : Type u} [ExpArith M]

def HalfPathStep (M : Type u) [ExpArith M] : Prop :=
  ∀ Z : Set M, ModelsOracleISigma 1 M Z → OracleConcentration Z →
    ∀ T : M → Prop, IsTree T → OraclePiDefinable 2 Z (fun v : Fin 1 → M ↦ T (v 0)) →
      HalfSyntax.HalfLevels T → ∃ Y : Set M, IsPath T Y ∧
        ModelsOracleISigma 1 M (OracleSetJoin Z Y) ∧ OracleConcentration (OracleSetJoin Z Y)

private structure World (M : Type u) [ExpArith M] where
  oracle : Set M
  induction : ModelsOracleISigma 1 M oracle
  concentration : OracleConcentration oracle

private abbrev Syntax (M : Type u) := Σ p : ℕ, (Fin p → M) × OracleFormula (p+1)
private def interpretation (s : Syntax M) (A : Set M) : Set M :=
  {x | OracleHolds s.2.2 (Fin.append s.2.1 ![x]) A}

private theorem named {n : ℕ} {Z A : Set M}
    (h : OracleSigmaDefinable n Z (fun v : Fin 1 → M ↦ v 0 ∈ A)) :
    ∃ s : Syntax M, interpretation s Z = A := by
  obtain ⟨p,a,φ,_,h⟩ := h
  exact ⟨⟨p,a,φ⟩,Set.ext (fun x => h ![x])⟩

private def Ready (Z : Set M) (T : M → Prop) : Prop :=
  IsTree T ∧ OraclePiDefinable 2 Z (fun v : Fin 1 → M ↦ T (v 0)) ∧ HalfSyntax.HalfLevels T

private theorem advance (step : HalfPathStep M) (w : World M) (T : M → Prop) :
    ∃ w' : World M, OracleDeltaOneIdeal w.oracle ⊆ OracleDeltaOneIdeal w'.oracle ∧
      (Ready w.oracle T → ∃ Y ∈ OracleDeltaOneIdeal w'.oracle, IsPath T Y) := by
  by_cases h : Ready w.oracle T
  · obtain ⟨Y,path,hi,hc⟩ := step w.oracle w.induction w.concentration T h.1 h.2.1 h.2.2
    exact ⟨⟨_,hi,hc⟩,OracleDeltaOneIdeal.mono hi (OracleDeltaOneSet.left_join ..),
      fun _ => ⟨Y,OracleDeltaOneSet.right_join ..,path⟩⟩
  · exact ⟨w,fun _ h => h,fun r => (h r).elim⟩

private def task (read : ℕ → Syntax M × Syntax M) (w : World M) (i : ℕ) : M → Prop := fun x =>
  x ∈ interpretation (read i).2 (interpretation (read i).1 w.oracle)

private noncomputable def history (step : HalfPathStep M) (start : World M)
    (read : ℕ → Syntax M × Syntax M) : ℕ → ℕ → World M
  | 0 => fun _ => start
  | n+1 => fun i => if i = n+1 then
      (advance step (history step start read n n)
        (task read (history step start read n (Nat.unpair n).1) (Nat.unpair n).2)).choose
    else history step start read n i

private theorem saved (step : HalfPathStep M) (start : World M)
    (read : ℕ → Syntax M × Syntax M) (i n : ℕ) (hi : i ≤ n) :
    history step start read n i = history step start read i i := by
  induction n with
  | zero => have := Nat.eq_zero_of_le_zero hi; subst i; rfl
  | succ n ih =>
    by_cases eqn : i = n+1
    · subst i; rfl
    · simpa [history,eqn] using ih (by omega)

theorem halfWWKL_expansion_of_step [Countable M] (hI : ModelsFirstOrderISigma 1 M)
    (hw : ModelsWPHP 2 M) (step : HalfPathStep M) :
    ∃ S : Set (Set M), S.Countable ∧ ModelsRCA0 M S ∧ ModelsHalfWWKL M S := by
  let _ : Nonempty (Syntax M) := ⟨⟨0,Fin.elim0,.falsum⟩⟩
  obtain ⟨read,onto⟩ := exists_surjective_nat (Syntax M × Syntax M)
  let start : World M := ⟨∅,oracleISigma_empty_of_firstOrder hI,empty_concentration hI hw⟩
  let w := fun n => history step start read n n
  let I := fun n => OracleDeltaOneIdeal (w n).oracle
  have next (n : ℕ) :
      I n ⊆ I (n+1) ∧
        (Ready (w n).oracle (task read (w (Nat.unpair n).1) (Nat.unpair n).2) →
          ∃ Y ∈ I (n+1), IsPath (task read (w (Nat.unpair n).1) (Nat.unpair n).2) Y) := by
    have h := (advance step (history step start read n n)
      (task read (history step start read n (Nat.unpair n).1) (Nat.unpair n).2)).choose_spec
    dsimp only [I,w]
    simp only [history]
    rw [← saved step start read (Nat.unpair n).1 n (Nat.unpair_left_le n)]
    exact h
  have mono : Monotone I := monotone_nat_of_le_succ (fun n => (next n).1)
  refine ⟨SecondOrderUnion I,secondOrderUnion_countable (fun n => OracleDeltaOneIdeal.countable _),
    modelsRCA0_secondOrderUnion mono (fun n => OracleDeltaOneIdeal.modelsRCA0 (w n).induction),?_⟩
  rintro A ⟨j,hA⟩ T hs hp ht hd
  obtain ⟨a,ha⟩ := named hA.1
  obtain ⟨b,hb⟩ := named (A := {x | T x}) hs
  obtain ⟨i,hi⟩ := onto (a,b)
  let t := Nat.pair j i
  have req : task read (w (Nat.unpair t).1) (Nat.unpair t).2 = T := by
    funext x
    simp only [t,Nat.unpair_pair,task,hi,ha,hb,Set.mem_ofPred_eq]
  have le : j ≤ t := Nat.left_le_pair j i
  have transfer := piTwo_changeOracle (w t).induction (mono le hA) hp
  obtain ⟨Y,hy,path⟩ := (next t).2 (req ▸ And.intro ht (And.intro transfer hd))
  exact ⟨Y,⟨t+1,hy⟩,req ▸ path⟩

end Pigeonhole_Principle.HalfMeasureTrees
