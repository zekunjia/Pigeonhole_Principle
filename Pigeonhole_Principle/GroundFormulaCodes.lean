module

public import Pigeonhole_Principle.GroundSyntax
public import Pigeonhole_Principle.FullArithmeticDefinability

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundCode

open ExpArith

variable {M : Type*} [ExpArith M]

theorem natCast_pair (a b : ℕ) : ((mPair a b : ℕ) : M) = mPair (a : M) (b : M) := by
  let d := (a+b)*(a+b+1)
  have eq : (d : M) = 2 * (↑(d/2) : M) + ↑(d%2) := by
    exact_mod_cast (Nat.div_add_mod d 2).symm
  have lt : (↑(d%2) : M) < 2 := by exact_mod_cast Nat.mod_lt d (by decide : 0<2)
  have hd := (divM_eq_and_modM_eq eq lt).1
  simp [d, mPair, divM_nat (b := 2) (by decide), d] at hd ⊢
  rw [hd]

noncomputable def node (tag payload : M) : M := mPair tag payload + 1

noncomputable def termKey {m : ℕ} : L2Term m → ℕ
  | .var i => node 0 i.val
  | .zero => node 1 0
  | .one => node 2 0
  | .add a b => node 3 (mPair (termKey a) (termKey b))
  | .mul a b => node 4 (mPair (termKey a) (termKey b))
  | .exp2 a => node 5 (termKey a)

noncomputable def formNode (m tag payload : M) : M := node tag (mPair m payload)

noncomputable def formulaKey : {m : ℕ} → FOFormula m → ℕ
  | m,.falsum => formNode m 0 0
  | m,.eq s t => formNode m 1 (mPair (termKey s) (termKey t))
  | m,.le s t => formNode m 2 (mPair (termKey s) (termKey t))
  | _,.mem i _ => i.elim0
  | m,.imp φ ψ => formNode m 3 (mPair (formulaKey φ) (formulaKey ψ))
  | m,.all φ => formNode m 4 (formulaKey φ)

theorem node_inj (hI0 : ModelsISigma 0 M ∅) {a b c d : M} (h : node a b = node c d) :
    a = c ∧ b = d := mPair_injective hI0 (add_right_cancel h)

theorem formNode_inj (hI0 : ModelsISigma 0 M ∅) {m n a b c d : M}
    (h : formNode m a b = formNode n c d) : a = c ∧ m = n ∧ b = d := by
  obtain ⟨t,e⟩ := node_inj hI0 h
  exact ⟨t,mPair_injective hI0 e⟩

theorem natCast_node (a b : ℕ) : ((node a b : ℕ) : M) = node (a : M) (b : M) := by
  simp [node, natCast_pair]

theorem natCast_formNode (m a b : ℕ) : ((formNode m a b : ℕ) : M) = formNode (m : M) (a : M) (b : M) := by
  simp [formNode,natCast_node,natCast_pair]

private theorem node_inj_nat {a b c d : ℕ} : node a b = node c d ↔ a = c ∧ b = d :=
  ⟨node_inj (modelsFirstOrderPA_nat.isSigma0),fun ⟨h,g⟩ => h ▸ g ▸ rfl⟩

private theorem formNode_inj_nat {m n a b c d : ℕ} :
    formNode m a b = formNode n c d ↔ a = c ∧ m = n ∧ b = d :=
  ⟨formNode_inj (modelsFirstOrderPA_nat.isSigma0),fun ⟨h,g,f⟩ => h ▸ g ▸ f ▸ rfl⟩

private theorem pair_inj_nat {a b c d : ℕ} : mPair a b = mPair c d ↔ a = c ∧ b = d :=
  ⟨mPair_injective modelsFirstOrderPA_nat.isSigma0,fun ⟨h,g⟩ => h ▸ g ▸ rfl⟩

theorem termKey_injective {m : ℕ} : Function.Injective (@termKey m) := by
  intro a b
  induction a generalizing b with
  | var i => cases b <;> simp [termKey,node_inj_nat,Fin.ext_iff]
  | zero => cases b <;> simp [termKey,node_inj_nat]
  | one => cases b <;> simp [termKey,node_inj_nat]
  | add s t hs ht =>
    cases b <;> simp [termKey,node_inj_nat,pair_inj_nat]
    exact fun e1 e2 => ⟨hs e1, ht e2⟩
  | mul s t hs ht =>
    cases b <;> simp [termKey,node_inj_nat,pair_inj_nat]
    exact fun e1 e2 => ⟨hs e1, ht e2⟩
  | exp2 s hs => cases b <;> simp [termKey,node_inj_nat]; exact fun h => hs h

private theorem formKey_unique {m : ℕ} (a b : FOFormula m) (h : formulaKey a = formulaKey b) : a = b := by
  cases a with
  | falsum => cases b <;> simp_all [formulaKey,formNode_inj_nat]; exact Fin.elim0 ‹Fin 0›
  | eq s t => cases b <;> simp_all [formulaKey,formNode_inj_nat,pair_inj_nat,termKey_injective.eq_iff]; exact Fin.elim0 ‹Fin 0›
  | le s t => cases b <;> simp_all [formulaKey,formNode_inj_nat,pair_inj_nat,termKey_injective.eq_iff]; exact Fin.elim0 ‹Fin 0›
  | mem i _ => exact i.elim0
  | imp f g =>
    cases b <;> simp_all [formulaKey,formNode_inj_nat,pair_inj_nat]
    · exact Fin.elim0 ‹Fin 0›
    · exact ⟨formKey_unique _ _ h.1,formKey_unique _ _ h.2⟩
  | all f =>
    cases b <;> simp_all [formulaKey,formNode_inj_nat]
    · exact Fin.elim0 ‹Fin 0›
    · exact formKey_unique _ _ h
termination_by sizeOf a

theorem formulaKey_injective {m : ℕ} : Function.Injective (@formulaKey m) := fun _ _ h => formKey_unique _ _ h

noncomputable def arity (c : M) := mUnpair1 (mUnpair2 (subM c 1))

theorem arity_formNode (hI0 : ModelsISigma 0 M ∅) (m a b : M) : arity (formNode m a b) = m := by
  simp [arity, formNode, node, mUnpair2_mPair hI0,mUnpair1_mPair hI0]

theorem arity_formulaKey {m : ℕ} (φ : FOFormula m) : arity (formulaKey φ) = m := by
  cases φ <;> simp only [formulaKey,arity_formNode modelsFirstOrderPA_nat.isSigma0]
  exact Fin.elim0 ‹Fin 0›

noncomputable def decode (i : ℕ) : Σ m, FOFormula (m+1) := by
  classical
  exact if h : ∃ p : Σ m, FOFormula (m+1), formulaKey p.2 = i then h.choose else ⟨0,.falsum⟩

theorem decode_formulaKey {m : ℕ} (φ : FOFormula (m+1)) : decode (formulaKey φ) = ⟨m,φ⟩ := by
  classical
  let i := formulaKey φ
  have h : ∃ p : Σ m, FOFormula (m+1), formulaKey p.2 = i := ⟨⟨m,φ⟩,rfl⟩
  have hx : decode i = h.choose := dite_eq_left h
  rw [show formulaKey φ = i from rfl,hx]
  let p := h.choose
  have eq : formulaKey p.2 = formulaKey φ := h.choose_spec
  have ar := congrArg arity eq
  rw [arity_formulaKey,arity_formulaKey] at ar
  change p = ⟨m,φ⟩
  obtain ⟨j,ψ⟩ := p
  change j+1 = m+1 at ar
  obtain rfl := Nat.add_right_cancel ar
  exact congrArg (Sigma.mk (β := fun m => FOFormula (m+1)) j) (formulaKey_injective eq)

end Pigeonhole_Principle.UniversalSequence.GroundCode
