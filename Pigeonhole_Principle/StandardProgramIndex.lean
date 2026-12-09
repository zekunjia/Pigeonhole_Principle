module

public import Pigeonhole_Principle.OrderedMachine
public import Pigeonhole_Principle.InternalExponentialBounds

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.OrderedMachine

open ExpArith
universe u
variable {M : Type u} [ExpArith M]

private theorem numeral_term {m : ℕ} (t : L2Term m) (v : Fin m → ℕ) :
    t.eval (fun j ↦ (v j : M)) = (t.eval v : ℕ) := by
  induction t with
  | var => rfl
  | zero => simp
  | one => simp
  | add a b ha hb => simp [ha,hb]
  | mul a b ha hb => simp [ha,hb]
  | exp2 a ha => simp only [L2Term.eval_exp2,ha,exp2_natCast]; rfl

private theorem numerals_bounded {k m : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma0) (v : Fin m → ℕ) (S : Fin k → Set M) :
    φ.Holds v (fun j ↦ Nat.cast ⁻¹' S j) ↔ φ.Holds (fun j ↦ (v j : M)) S := by
  have ini (x : ℕ) (y : M) (hy : y ≤ (x:M)) : ∃ t : ℕ, (t : M)=y := by
    obtain ⟨i,hi⟩ := exists_fin_cast_of_lt_natCast (x+1) (hy.trans_lt (by simp))
    exact ⟨i.val,hi⟩
  have snoc {n : ℕ} (v : Fin n → ℕ) (x : ℕ) :
      (fun j : Fin (n+1) ↦ ((Fin.snoc (α := fun _ ↦ ℕ) v x j : ℕ) : M)) = Fin.snoc (fun j ↦ (v j : M)) (x:M) := Fin.comp_snoc (fun n : ℕ ↦ (n : M)) v x
  induction hφ with
  | falsum => rfl
  | eq a b => simp only [L2Formula.holds_eq,numeral_term,Nat.cast_inj]
  | le a b => simp only [L2Formula.holds_le,numeral_term,Nat.cast_le]
  | mem j t => simp only [L2Formula.holds_mem,numeral_term,Set.mem_preimage]
  | imp _ _ h g => exact imp_congr (h v S) (g v S)
  | bdAllLe t h ih =>
    simp only [L2Formula.holds_bdAllLe,numeral_term]
    constructor
    · intro f y hy
      obtain ⟨x,rfl⟩ := ini _ _ hy
      exact snoc v x ▸ (ih (Fin.snoc v x) S).mp (f x (Nat.cast_le.mp hy))
    · intro f x hx
      apply (ih (Fin.snoc v x) S).mpr
      rw [snoc]
      exact f _ (Nat.cast_le.mpr hx)
  | bdExLe t h ih =>
    simp only [L2Formula.holds_bdExLe,numeral_term]
    constructor
    · rintro ⟨x,hx,f⟩
      exact ⟨(x:M),Nat.cast_le.mpr hx,snoc v x ▸ (ih (Fin.snoc v x) S).mp f⟩
    · rintro ⟨y,hy,f⟩
      obtain ⟨x,rfl⟩ := ini _ _ hy
      exact ⟨x,Nat.cast_le.mp hy,(ih (Fin.snoc v x) S).mpr (snoc v x ▸ f)⟩

noncomputable def standardIndex (C : UniformBoundedFunction.{u} 0) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, FOHolds C.graph ![n] then h.choose else 0

theorem standardIndex_cast (C : UniformBoundedFunction.{u} 0) (h0 : ModelsISigma 0 M ∅) :
    (standardIndex C : M) = C.eval Fin.elim0 := by
  have transfer (n : ℕ) : FOHolds C.graph ![n] ↔ FOHolds C.graph (Fin.snoc Fin.elim0 (n:M)) := by
    have h := numerals_bounded C.graph_delta0 ![n] (emptySetAssignment M)
    have e : (fun j : Fin 0 ↦ Nat.cast ⁻¹' emptySetAssignment M j) = emptySetAssignment ℕ :=
      Subsingleton.elim ..
    have v : (fun j ↦ (Nat.cast (![n] j) : M)) = Fin.snoc Fin.elim0 (n:M) := by ext i; fin_cases i; rfl
    rw [e,v] at h
    exact h
  have bound : C.eval (Fin.elim0 : Fin 0 → M) < (C.bound.eval (Fin.elim0 : Fin 0 → ℕ) : ℕ) := by
    have b := numeral_term (M := M) C.bound (Fin.elim0 : Fin 0 → ℕ)
    rw [←b]
    simpa only [show (fun j : Fin 0 ↦ ((Fin.elim0 j : ℕ) : M)) = Fin.elim0 from Subsingleton.elim ..] using
      C.lt_bound h0 Fin.elim0
  obtain ⟨i,eqi⟩ := exists_fin_cast_of_lt_natCast _ bound
  have inhabited : ∃ n : ℕ, FOHolds C.graph ![n] :=
    ⟨i.val,(transfer _).mpr ((C.graph_iff h0 Fin.elim0 _).mpr eqi.symm)⟩
  rw [standardIndex,dite_eq_left inhabited]
  exact ((C.graph_iff h0 Fin.elim0 _).mp ((transfer _).mp inhabited.choose_spec)).symm

end Pigeonhole_Principle.UniversalSequence.OrderedMachine
