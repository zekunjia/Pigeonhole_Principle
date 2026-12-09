module

public import Pigeonhole_Principle.GroundLocalRules

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground

universe u
variable {M : Type u} [ExpArith M]

noncomputable def readsBit : UniformBoundedPredicate.{u} 2 :=
  .eq (BinaryString.Uniform.bit (.var 0) (.var 1)) (.const 1)

private theorem readsBit_spec (s x : M) : readsBit.eval ![s,x] ↔ BinaryString.bit s x = 1 := by
  simp [readsBit]

noncomputable def bound : L2Term 2 := rule.{u}.exists_oracleUse.choose

private theorem bound_spec (hI0 : ModelsISigma 0 M ∅) (v : Fin 2 → M) (X Y : Set M)
    (h : ∀ i < bound.{u}.eval v, i ∈ X ↔ i ∈ Y) : rule.eval X v ↔ rule.eval Y v :=
  rule.{u}.exists_oracleUse.choose_spec hI0 v X Y h

theorem finiteInstance :
    ∃ P : UniformBoundedPredicate.{u} 3, ∀ {M : Type u} [ExpArith M]
      (_hI0 : ModelsISigma 0 M ∅) (s k r : M),
      P.eval ![s,k,r] ↔ rule.eval {i | BinaryString.bit s i = 1} ![k,r] := by
  obtain ⟨φ,hφ,h⟩ := substituteOracle rule.{u}.delta0 readsBit
  refine ⟨.of_formula φ hφ,?_⟩
  intro M _ hI0 s k r
  have v : Fin.cons s ![k,r] = ![s,k,r] := by ext j; fin_cases j <;> rfl
  have aux := h hI0 s ![k,r]
  rw [v] at aux
  refine aux.trans ?_
  have hs : (fun _ : Fin 1 => {i : M | readsBit.eval ![s,i]}) =
      ![{i : M | BinaryString.bit s i = 1}] := by
    ext j i; fin_cases j; exact readsBit_spec s i
  rw [hs]
  exact rule.holds_iff hI0 _ _

noncomputable def check : UniformBoundedPredicate.{u} 3 :=
  let test := finiteInstance.{u}.choose.comp ![BinaryString.Uniform.mk (.var 1) (.var 2),.var 0,.var 3]
  let b := (UniformBoundedFunction.term bound.{u}).comp ![.var 0,.var 3]
  ((UniformBoundedPredicate.le b (.var 1)).imp test).allBound (.var 1)

theorem check_iff (hI0 : ModelsISigma 0 M ∅) (k b a : M) :
    check.{u}.eval ![k,b,a] ↔ ∀ r < b, bound.{u}.eval ![k,r] ≤ b →
      rule.eval {i | BinaryString.bit (BinaryString.mk b a) i = 1} ![k,r] := by
  simp only [check, UniformBoundedPredicate.eval_allBound,UniformBoundedPredicate.eval_imp,
    UniformBoundedPredicate.eval_le,UniformBoundedFunction.eval_var]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  have v : (fun i => ((![UniformBoundedFunction.var 0,.var 3] :
      Fin 2 → UniformBoundedFunction.{u} 4) i).eval (Fin.snoc ![k,b,a] r)) = ![k,r] := by
    ext i; fin_cases i <;> rfl
  simp only [UniformBoundedFunction.eval_comp, UniformBoundedFunction.eval_term,v]
  apply imp_congr_right
  intro _
  rw [UniformBoundedPredicate.eval_comp]
  have args : (fun i => ((![BinaryString.Uniform.mk (.var 1) (.var 2),.var 0,.var 3] :
      Fin 3 → UniformBoundedFunction.{u} 4) i).eval (Fin.snoc ![k,b,a] r)) =
      ![BinaryString.mk b a,k,r] := by ext i; fin_cases i <;> rfl
  rw [args]
  exact finiteInstance.choose_spec hI0 _ _ _

theorem check_of_laws (hI0 : ModelsISigma 0 M ∅) {k b a : M} {X : Set M}
    (h : Laws k X) (agree : ∀ i < b, BinaryString.bit (BinaryString.mk b a) i = 1 ↔ i ∈ X) :
    check.eval ![k,b,a] := by
  apply (check_iff hI0 k b a).mpr
  intro r _ hr
  exact (bound_spec hI0 ![k,r] _ X (fun i hi => agree i (hi.trans_le hr))).mpr
    ((laws_iff hI0 _ _).mp h r)

theorem laws_of_checks (hI0 : ModelsISigma 0 M ∅) {k : M} {X : Set M}
    (approximate : ∀ n B : M, ∃ b a, B ≤ b ∧ n ≤ b ∧ check.eval ![k,b,a] ∧
      ∀ i < n, BinaryString.bit (BinaryString.mk b a) i = 1 ↔ i ∈ X) : Laws k X := by
  apply (laws_iff hI0 _ _).mpr
  intro r
  obtain ⟨b,a,hB,hn,checked,agree⟩ := approximate (bound.eval ![k,r]) (r+1)
  exact (bound_spec hI0 ![k,r] _ X agree).mp
    ((check_iff hI0 _ _ _).mp checked r (add_one_le_iff.mp hB) hn)

end Pigeonhole_Principle.UniversalSequence.GroundAux
