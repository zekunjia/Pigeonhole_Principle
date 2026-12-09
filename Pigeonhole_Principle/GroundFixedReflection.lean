module

public import Pigeonhole_Principle.GroundFixed
public import Pigeonhole_Principle.GroundUniversality

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundFixed

open ExpArith Ground GroundMatrix FirstOrderProof

universe u
variable {M : Type u} [ExpArith M]

def SameAtoms (X Y : Set M) : Prop := ∀ (s t : M),
  (atom 0 s t ∈ X ↔ atom 0 s t ∈ Y) ∧ (atom 1 s t ∈ X ↔ atom 1 s t ∈ Y)

theorem SameAtoms.truth {X Y : Set M} (h : SameAtoms X Y) (w : Counter M) {m : ℕ}
    (φ : FOFormula m) (v : Fin m → M) : sat X w φ v ↔ sat Y w φ v := by
  cases φ with
  | falsum => simp only [sat]
  | eq a b => simp only [sat]; exact (h _ _).1
  | le a b => simp only [sat]; exact (h _ _).2
  | mem i _ => exact i.elim0
  | imp φ ψ => simp only [sat]; exact imp_congr (truth h w φ v) (truth h w ψ v)
  | all φ => rw [sat,sat]; exact truth h w φ _
termination_by sizeOf φ

theorem Satisfies.transfer {X Y Z : Set M} (h : SameAtoms X Y) {δ : FOFormula 2} {e l : M}
    (old : Satisfies δ Z X e l) : Satisfies δ Z Y e l :=
  ⟨fun a ↦ (h.truth _ _ _).mp (old.laws a), (h.truth _ _ _).mp old.target,
    fun q ↦ (old.signed q).trans (h.truth _ _ _)⟩

noncomputable def arithmeticBound (l : List ArithmeticAxiom) : ℕ :=
  (l.map (fun a ↦ supportBound GroundCode.formulaKey (arithmeticAxiomSentence a))).sum

private theorem law_le {a : ArithmeticAxiom} {as : List ArithmeticAxiom} (ha : a ∈ as) :
    supportBound GroundCode.formulaKey (arithmeticAxiomSentence a) ≤ arithmeticBound as := by
  induction as with
  | nil => exact (List.not_mem_nil ha).elim
  | cons x xs ih =>
    rw [arithmeticBound,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hm
    · exact Nat.le_add_right ..
    · exact (ih hm).trans (Nat.le_add_left ..)

noncomputable def fixedBound (δ : FOFormula 2) : ℕ :=
  arithmeticBound laws + (supportBound GroundCode.formulaKey δ + supportBound GroundCode.formulaKey signedJumpFormula.{u})

theorem satisfies_in_fragment (hPA : ModelsFirstOrderPA M) {K : ℕ} (D : Fragment hPA K GroundCode.decode)
    (δ : FOFormula 2) (fits : fixedBound.{u} δ ≤ K) (e list : M) (target : FOHolds δ ![e,list]) :
    Satisfies δ (GroundSearch.oracle signedJumpMatrix M) D.assignment e list := by
  have hlaw (a : ArithmeticAxiom) : supportBound GroundCode.formulaKey (arithmeticAxiomSentence a) ≤ K :=
    (law_le (in_laws a)).trans ((Nat.le_add_right ..).trans fits)
  have hbase : supportBound GroundCode.formulaKey δ + supportBound GroundCode.formulaKey signedJumpFormula.{u} ≤ K :=
    (Nat.le_add_left ..).trans fits
  have hv {m : ℕ} (v : Fin m → M) : D.val ∘ (lit ∘ v) = v := by
    ext i; exact D.evaluation.numeral (v i)
  constructor
  · intro a
    apply (D.sat_iff GroundCode.formulaKey GroundCode.decode_formulaKey _
      (supported_of_bound _ _ _ (hlaw a)) _).mpr
    have empty : D.val ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := funext fun j ↦ j.elim0
    rw [empty]
    exact modelsExpArithmeticTheory M _ ⟨a,rfl⟩
  · apply (D.sat_iff GroundCode.formulaKey GroundCode.decode_formulaKey _
      (supported_of_bound _ _ _ ((Nat.le_add_right ..).trans hbase)) _).mpr
    have he : D.val ∘ ![lit e,lit list] = ![e,list] := by
      ext i; fin_cases i <;> exact D.evaluation.numeral _
    rwa [he]
  · intro q
    rw [D.sat_iff GroundCode.formulaKey GroundCode.decode_formulaKey _
      (supported_of_bound _ _ _ ((Nat.le_add_left ..).trans hbase))]
    have he : D.val ∘ ![lit q] = ![q] := by ext i; fin_cases i; exact D.evaluation.numeral _
    rw [he]
    change (∃ t, signedJumpMatrix.eval ![q,t]) ↔ signedJumpMatrix.formula.ex.Holds _ _
    rw [L2Formula.holds_ex]
    apply exists_congr
    intro t
    have va : Fin.snoc ![q] t = ![q,t] := by ext i; fin_cases i <;> rfl
    exact va ▸ (signedJumpMatrix.holds_iff hPA.isSigma0 _).symm

theorem prefix_of_definable (hPA : ModelsFirstOrderPA M) (X : Set M)
    (hX : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X)) (b : M) :
    ∃ A < exp2 b, Agree X (BinaryString.mk b A) b := by
  have dr : Delta0Function (fun v : Fin 1 → M ↦ BinaryString.reverseIndex b (v 0)) :=
    (Delta0Function.const b).subM ((Delta0Function.var 0).add (.const 1))
  have hd : FirstOrderDefinable (fun v : Fin 1 → M ↦ BinaryString.reverseIndex b (v 0) ∈ X) :=
    hX.comp ![fun v : Fin 1 → M ↦ BinaryString.reverseIndex b (v 0)] (by
      intro i; fin_cases i; exact .of_delta0 dr)
  obtain ⟨A,hA,agree⟩ := CodedSkolemCover.mask_of_definable hd hPA b
  refine ⟨A,hA,fun i hi ↦ ?_⟩
  simp only [BinaryString.bit,BinaryString.length_mk hPA.isSigma0,BinaryString.value_mk hPA.isSigma0]
  simpa only [Matrix.cons_val_zero,BinaryString.reverseIndex_invol hi] using
    agree _ (BinaryString.reverseIndex_lt hi)

end Pigeonhole_Principle.UniversalSequence.GroundFixed
