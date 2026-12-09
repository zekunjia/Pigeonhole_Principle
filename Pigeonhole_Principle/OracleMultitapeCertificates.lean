module

public import Pigeonhole_Principle.OracleMultitapeRandomnessEquivalence
public import Pigeonhole_Principle.OracleCertificateCompiler

@[expose] public section

namespace Pigeonhole_Principle.Certificate

variable {M : Type*} [ExpArith M] {R Q : OracleFormula 3} {Z : Set M} {e f : M}

theorem component_congr {i : M} {Y : Set M}
    (h : ∀ σ w : M, Holds R Z e i σ w ↔ Holds Q Z f i σ w) :
    Component R Z e i Y ↔ Component Q Z f i Y :=
  exists_congr fun σ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦ h σ w

theorem test_congr (h : ∀ i σ w : M, Holds R Z e i σ w ↔ Holds Q Z f i σ w) :
    Test R Z e ↔ Test Q Z f := by
  constructor
  · intro ht i K c W d k hp hd hc
    exact ht i K c W d k hp hd (fun j hj ↦ (h i _ _).mpr (hc j hj))
  · intro ht i K c W d k hp hd hc
    exact ht i K c W d k hp hd (fun j hj ↦ (h i _ _).mp (hc j hj))

end Pigeonhole_Principle.Certificate

namespace Pigeonhole_Principle.OracleMultitape

open ExpArith BinaryString

universe u

noncomputable def rejectionPredicate (r : ℕ) : UniformOraclePredicate.{u} 3 :=
  (haltingPredicate r).comp ![.var 0, .var 1, .const 0, .var 2]

noncomputable def rejectionFormula (r : ℕ) : OracleFormula 3 :=
  (rejectionPredicate.{u} r).formula

theorem rejectionFormula_delta0 (r : ℕ) : (rejectionFormula.{u} r).IsSigma0 :=
  (rejectionPredicate r).delta0

theorem rejectionFormula_iff {M : Type u} [ExpArith M]
    (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (Z : Set M) (e x t : M) :
    OracleHolds (rejectionFormula.{u} r) ![e, x, t] Z ↔ Halts r Z e x 0 t := by
  rw [rejectionFormula, (rejectionPredicate r).holds_iff hI0, rejectionPredicate,
    UniformOraclePredicate.eval_comp, eval_haltingPredicate hI0]
  rfl

variable {M : Type u} [ExpArith M]

def Cert (r : ℕ) (e : M) (Z : Set M) (i σ w : M) : Prop :=
  Certificate.Holds (rejectionFormula.{u} r) Z e i σ w

def Component (r : ℕ) (e : M) (Z : Set M) (i : M) (Y : Set M) : Prop :=
  Certificate.Component (rejectionFormula.{u} r) Z e i Y

def Test (r : ℕ) (e : M) (Z : Set M) : Prop :=
  Certificate.Test (rejectionFormula.{u} r) Z e

def RandAt (r : ℕ) (Y Z : Set M) : Prop :=
  Certificate.Random (rejectionFormula.{u} r) Y Z

def Rand (Y Z : Set M) : Prop := RandAt arithmeticTapeCount.{u} Y Z

theorem cert_pi1 (hI0 : ModelsISigma 0 M ∅) (r : ℕ) (Z : Set M) :
    OraclePiDefinable 1 Z (fun v : Fin 4 → M ↦ Cert r (v 0) Z (v 1) (v 2) (v 3)) :=
  Certificate.holds_pi1 hI0 _ (rejectionFormula_delta0 r) Z

theorem cert_iff_no_computation (hI0 : ModelsISigma 0 M ∅)
    (r : ℕ) (Z : Set M) (e i σ w : M) :
    Cert r e Z i σ w ↔ ∀ s : M, ¬ Computes r Z e (Certificate.input i σ w s) 0 := by
  rw [Cert, Certificate.holds_iff_no_rejection hI0]
  simp only [rejectionFormula_iff hI0, Computes, not_exists]

theorem arithmetic_cert_iff_no_computation (hI0 : ModelsISigma 0 M ∅)
    (Z : Set M) (e i σ w : M) :
    Randomness.Cert e Z i σ w ↔
      ∀ s : M, ¬ OracleProgram.Computes Z e (Certificate.input i σ w s) 0 := by
  rw [Randomness.Cert, Certificate.holds_iff_no_rejection hI0]
  simp only [OracleProgram.computes_zero_iff_rejection hI0, not_exists]

theorem cert_compileToArithmetic_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (r : ℕ) (e i σ w : M) :
    Randomness.Cert (compileToArithmetic r e) Z i σ w ↔ Cert r e Z i σ w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  rw [arithmetic_cert_iff_no_computation hI0, cert_iff_no_computation hI0]
  exact forall_congr' fun s ↦ not_congr (computes_compileToArithmetic_iff hI r e _ 0)

theorem cert_compileFromArithmetic_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (e i σ w : M) :
    Cert arithmeticTapeCount.{u} (compileFromArithmetic e) Z i σ w ↔ Randomness.Cert e Z i σ w := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  rw [arithmetic_cert_iff_no_computation hI0, cert_iff_no_computation hI0]
  exact forall_congr' fun s ↦ not_congr (computes_compileFromArithmetic_iff hI e _ 0)

theorem component_compileToArithmetic_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (r : ℕ) (e i : M) (Y : Set M) :
    Randomness.Component (compileToArithmetic r e) Z i Y ↔ Component r e Z i Y :=
  Certificate.component_congr (cert_compileToArithmetic_iff hI r e i)

theorem component_compileFromArithmetic_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (e i : M) (Y : Set M) :
    Component arithmeticTapeCount.{u} (compileFromArithmetic e) Z i Y ↔ Randomness.Component e Z i Y :=
  Certificate.component_congr (cert_compileFromArithmetic_iff hI e i)

theorem test_compileToArithmetic_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (r : ℕ) (e : M) : Randomness.Test (compileToArithmetic r e) Z ↔ Test r e Z :=
  Certificate.test_congr (cert_compileToArithmetic_iff hI r e)

theorem test_compileFromArithmetic_iff {Z : Set M} (hI : ModelsOracleISigma 1 M Z) (e : M) :
    Test arithmeticTapeCount.{u} (compileFromArithmetic e) Z ↔ Randomness.Test e Z :=
  Certificate.test_congr (cert_compileFromArithmetic_iff hI e)

theorem randAt_of_arithmetic {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (r : ℕ) (hY : Randomness.Rand Y Z) : RandAt r Y Z := by
  intro e he
  obtain ⟨i, hi⟩ := hY (compileToArithmetic r e) ((test_compileToArithmetic_iff hI r e).mpr he)
  exact ⟨i, fun h ↦ hi ((component_compileToArithmetic_iff hI r e i Y).mpr h)⟩

theorem rand_iff_arithmetic {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z) :
    Rand Y Z ↔ Randomness.Rand Y Z := by
  constructor
  · intro hY e he
    obtain ⟨i, hi⟩ := hY (compileFromArithmetic e) ((test_compileFromArithmetic_iff hI e).mpr he)
    exact ⟨i, fun h ↦ hi ((component_compileFromArithmetic_iff hI e i Y).mpr h)⟩
  · exact randAt_of_arithmetic hI arithmeticTapeCount.{u}

theorem rand_iff_sourceRandom {Y Z : Set M} (hI : ModelsOracleISigma 1 M Z)
    (hY : Amenable Y) : Rand Y Z ↔ SourceRandom Y Z :=
  (rand_iff_arithmetic hI).trans (sourceRandom_iff_certificate hI hY).symm

theorem exists_certificateCompiler {p : ℕ} (B : OracleFormula (p + 4)) (hB : B.IsSigma0) :
    ∃ C : UniformBoundedFunction.{u} p,
      ∀ {M : Type u} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M) (i σ w : M),
        Cert arithmeticTapeCount.{u} (C.eval params) Z i σ w ↔
          ∀ s : M, OracleHolds B (Fin.append params ![i, σ, w, s]) Z := by
  obtain ⟨C, hC⟩ := OracleProgram.exists_certificateCompiler.{u} B hB
  refine ⟨fromArithmeticCompiler.comp ![C], ?_⟩
  intro M _ Z hI params i σ w
  have he : (fromArithmeticCompiler.comp ![C]).eval params = compileFromArithmetic (C.eval params) := by
    rw [UniformBoundedFunction.eval_comp, compileFromArithmetic]
    congr 1
    funext j
    fin_cases j
    rfl
  rw [he, cert_compileFromArithmetic_iff hI]
  exact hC Z hI params i σ w

theorem exists_primitiveRecursive_certificateCompiler {p : ℕ}
    (B : OracleFormula (p + 4)) (hB : B.IsSigma0) :
    ∃ C : UniformBoundedFunction.{0} p, Primrec (C.eval (M := ℕ)) ∧
      ∀ {M : Type} [ExpArith M] (Z : Set M) (_hI : ModelsOracleISigma 1 M Z)
        (params : Fin p → M) (i σ w : M),
        Cert arithmeticTapeCount.{0} (C.eval params) Z i σ w ↔
          ∀ s : M, OracleHolds B (Fin.append params ![i, σ, w, s]) Z := by
  obtain ⟨C, hC⟩ := exists_certificateCompiler.{0} B hB
  exact ⟨C, C.primrec_eval, hC⟩

end Pigeonhole_Principle.OracleMultitape
