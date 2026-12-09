module

public import Pigeonhole_Principle.OracleCounterSearchCorrectness
public import Pigeonhole_Principle.OracleCounterDivergence
public import Pigeonhole_Principle.OracleCounterBranches
public import Pigeonhole_Principle.OracleCounterPrefix
public import Pigeonhole_Principle.OracleProgramEvaluation

@[expose] public section

namespace Pigeonhole_Principle.OracleCounter.Routine

open ExpArith

variable {r n : ℕ}

@[reducible] def searchBody (candidate flag : Fin r) (B : Routine r) : Routine r :=
  B.seq (branchZero flag (inc candidate) skip)

@[reducible] def search (candidate flag : Fin r) (B : Routine r) : Routine r :=
  repeatUntil flag (searchBody candidate flag B)

variable {M : Type*} [ExpArith M] {Z : Set M}

def SearchInvariant (pc : Fin (n + 1)) (candidate : Fin r) (base : Fin r → M)
    (v : Fin 2 → M) : Prop :=
  v 1 = encode (⟨pc, registers (r := r) (v 1)⟩ : Configuration r n M) ∧
    registers (r := r) (v 1) candidate = v 0 ∧
    PreservesBelow candidate.val base (registers (r := r) (v 1))

theorem searchInvariant_definable (hI0 : ModelsISigma 0 M ∅) (pc : Fin (n + 1))
    (candidate : Fin r) (base : Fin r → M) :
    Delta0Definable (SearchInvariant pc candidate base) := by
  have hregs (i : Fin r) : Delta0Function (fun v : Fin 2 → M ↦ registers (r := r) (v 1) i) :=
    (((Syntax.registers (r := r) (UniformBoundedFunction.var 1)) i).delta0 hI0).congr
      (fun v ↦ by simp)
  have hcode : Delta0Function (fun v : Fin 2 → M ↦
      encode (⟨pc, registers (r := r) (v 1)⟩ : Configuration r n M)) :=
    encode_configuration_delta0 hI0 pc (fun i v ↦ registers (r := r) (v 1) i) hregs
  have hframe : Delta0Definable (fun v : Fin 2 → M ↦
      PreservesBelow candidate.val base (registers (r := r) (v 1))) := by
    apply Delta0Definable.fin_all
    intro i
    by_cases hi : i.val < candidate.val
    · exact ((hregs i).eq (.const (base i))).congr (fun v ↦ by simp only [hi, true_implies])
    · exact Delta0Definable.truth.congr (fun v ↦ by simp only [hi, false_implies])
  exact ((Delta0Function.var 1).eq hcode).and (((hregs candidate).eq (.var 0)).and hframe)

@[simp] theorem searchInvariant_encode (hI0 : ModelsISigma 0 M ∅) (pc : Fin (n + 1))
    (candidate : Fin r) (base w : Fin r → M) (j : M) :
    SearchInvariant pc candidate base ![j, encode (⟨pc, w⟩ : Configuration r n M)] ↔
      w candidate = j ∧ PreservesBelow candidate.val base w := by
  simp only [SearchInvariant, Matrix.cons_val_zero, Matrix.cons_val_one, registers_encode hI0,
    true_and]

theorem searchInvariant_shape (pc : Fin (n + 1)) (candidate : Fin r) (base : Fin r → M)
    {j b : M} (h : SearchInvariant pc candidate base ![j, b]) :
    ∃ w : Fin r → M, b = encode (⟨pc, w⟩ : Configuration r n M) :=
  ⟨registers b, h.1⟩

theorem searchBody_spec (hI : ModelsOracleISigma 1 M Z)
    (candidate flag : Fin r) (hcf : candidate.val < flag.val) (B : Routine r)
    (v : Fin r → M) {A : M → Prop}
    (hcheck : ∀ w : Fin r → M, PreservesBelow candidate.val v w →
      ComputesAt Z B flag w (OracleProgram.truthValue (A (w candidate)))) :
    ∀ j w, SearchInvariant (search candidate flag B).entry candidate v
        ![j, encode (⟨(search candidate flag B).entry, w⟩ :
          Configuration r (search candidate flag B).size M)] →
      ∃ w', Runs Z (searchBody candidate flag B) w w' ∧ (w' flag = 0 ↔ ¬ A j) ∧
        (¬ A j → SearchInvariant (search candidate flag B).entry candidate v
          ![j + 1, encode (⟨(search candidate flag B).entry, w'⟩ :
            Configuration r (search candidate flag B).size M)]) ∧
        (A j → (Function.update w' flag (subM (w' flag) 1)) candidate = j ∧
          (Function.update w' flag (subM (w' flag) 1)) flag = 0 ∧
          PreservesBelow candidate.val v (Function.update w' flag (subM (w' flag) 1))) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hne : candidate ≠ flag := fun h ↦ (Nat.ne_of_lt hcf) (congrArg Fin.val h)
  intro j w hw
  obtain ⟨hcand, hprefix⟩ := (searchInvariant_encode hI0 _ candidate v w j).mp hw
  obtain ⟨u, hrun, hflag, hframe⟩ := hcheck w hprefix
  have huc : u candidate = j := (hframe candidate hcf).trans hcand
  have huframe : PreservesBelow candidate.val v u :=
    hprefix.trans (hframe.mono hcf.le)
  rw [hcand] at hflag
  by_cases hj : A j
  · have hu1 : u flag = 1 := by simpa [OracleProgram.truthValue, hj] using hflag
    have hb := Runs.branchZero_nonzero hI flag (by rw [hu1]; exact one_ne_zero)
      (runs_skip hI0 Z u) (A := inc candidate)
    refine ⟨u, hrun.seq hI hb, by simp [hu1, hj], fun h ↦ (h hj).elim, ?_⟩
    intro _
    refine ⟨by simp [Function.update_of_ne hne, huc], by simp [hu1], ?_⟩
    exact huframe.trans (PreservesBelow.update candidate.val u flag _ hcf.le)
  · have hu0 : u flag = 0 := by simpa [OracleProgram.truthValue, hj] using hflag
    let u' := Function.update u candidate (u candidate + 1)
    have hb := Runs.branchZero_zero hI flag hu0 (runs_inc hI0 Z candidate u) (B := skip)
    refine ⟨u', hrun.seq hI hb, ?_, ?_, fun h ↦ (hj h).elim⟩
    · simp [u', Function.update_of_ne (Ne.symm hne), hu0, hj]
    · intro _
      apply (searchInvariant_encode hI0 _ candidate v u' (j + 1)).mpr
      exact ⟨by simp [u', huc], huframe.trans
        (PreservesBelow.update candidate.val u candidate _ le_rfl)⟩

section Correctness

variable (hI : ModelsOracleISigma 1 M Z) (candidate flag : Fin r)
  (hcf : candidate.val < flag.val) (B : Routine r) (v : Fin r → M) (hv : v candidate = 0)
  {A : M → Prop} (hAd : OracleDelta0Definable Z (fun w : Fin 1 → M ↦ A (w 0)))
  (hcheck : ∀ w : Fin r → M, PreservesBelow candidate.val v w →
    ComputesAt Z B flag w (OracleProgram.truthValue (A (w candidate))))

include hI hcf hv hAd hcheck

theorem search_complete (hex : ∃ j, A j) :
    ∃ j w, A j ∧ (∀ k < j, ¬ A k) ∧ Runs Z (search candidate flag B) v w ∧
      w candidate = j ∧ w flag = 0 ∧ PreservesBelow candidate.val v w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  exact repeatUntil_complete hI flag (searchBody candidate flag B)
    (.of_delta0 (searchInvariant_definable hI0 _ candidate v)) hAd v
    ((searchInvariant_encode hI0 _ candidate v v 0).mpr ⟨hv, .refl _ _⟩)
    (fun _ _ h ↦ searchInvariant_shape _ candidate v h)
    (searchBody_spec hI candidate flag hcf B v hcheck) hex

theorem search_halting_iff :
    (∃ w : Fin r → M, Reaches Z (search candidate flag B).program
      ⟨(search candidate flag B).entry, v⟩ ⟨0, w⟩) ↔ ∃ j, A j := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  exact repeatUntil_halting_iff hI flag (searchBody candidate flag B)
    (Q := fun j w ↦ w candidate = j ∧ w flag = 0 ∧ PreservesBelow candidate.val v w)
    (.of_delta0 (searchInvariant_definable hI0 _ candidate v)) hAd v
    ((searchInvariant_encode hI0 _ candidate v v 0).mpr ⟨hv, .refl _ _⟩)
    (fun _ _ h ↦ searchInvariant_shape _ candidate v h)
    (searchBody_spec hI candidate flag hcf B v hcheck)

theorem search_sound {w : Fin r → M}
    (h : Reaches Z (search candidate flag B).program
      ⟨(search candidate flag B).entry, v⟩ ⟨0, w⟩) :
    A (w candidate) ∧ (∀ k < w candidate, ¬ A k) ∧
      w flag = 0 ∧ PreservesBelow candidate.val v w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨j, hj, hmin, hcand, hflag, hprefix⟩ := repeatUntil_sound hI flag
    (searchBody candidate flag B)
    (Q := fun j w ↦ w candidate = j ∧ w flag = 0 ∧ PreservesBelow candidate.val v w)
    (.of_delta0 (searchInvariant_definable hI0 _ candidate v)) hAd v
    ((searchInvariant_encode hI0 _ candidate v v 0).mpr ⟨hv, .refl _ _⟩)
    (fun _ _ h ↦ searchInvariant_shape _ candidate v h)
    (searchBody_spec hI candidate flag hcf B v hcheck) h
  exact ⟨hcand.symm ▸ hj, hcand.symm ▸ hmin, hflag, hprefix⟩

omit hAd in

theorem search_activePrefixes_of_none (hnone : ∀ j, ¬ A j) :
    ActivePrefixes Z (search candidate flag B) v := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  intro N
  obtain ⟨w, t, ht, hlong, _⟩ := repeatUntil_prefix hI flag (searchBody candidate flag B)
    (.of_delta0 (searchInvariant_definable hI0 _ candidate v)) N v
    ((searchInvariant_encode hI0 _ candidate v v 0).mpr ⟨hv, .refl _ _⟩)
    (fun _ _ _ h ↦ searchInvariant_shape _ candidate v h) (by
      intro j _ u hu
      obtain ⟨u', hrun, hflag, hnext, _⟩ := searchBody_spec hI candidate flag hcf B v hcheck j u hu
      exact ⟨u', hrun, hflag.mpr (hnone j), hnext (hnone j)⟩)
  exact ⟨⟨(search candidate flag B).entry, w⟩, t, ht, hlong⟩

end Correctness

end Pigeonhole_Principle.OracleCounter.Routine
