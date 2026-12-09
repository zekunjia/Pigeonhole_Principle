module

public import Pigeonhole_Principle.Arithmetic
public import Mathlib.Computability.PartrecCode

@[expose] public section

namespace Pigeonhole_Principle

theorem primrec_fin_coordinates {α : Type} [Primcodable α] {m : ℕ}
    (f : α → Fin m → ℕ) (hf : ∀ i, Primrec (fun a ↦ f a i)) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hf).swap

theorem primrec_fin_snoc (m : ℕ) :
    Primrec₂ (fun (v : Fin m → ℕ) (x : ℕ) ↦ (Fin.snoc v x : Fin (m + 1) → ℕ)) := by
  apply primrec_fin_coordinates
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using
      (Primrec.snd : Primrec (fun p : (Fin m → ℕ) × ℕ ↦ p.2))
  · simpa only [Fin.snoc_castSucc, id_eq] using
      (Primrec.fin_app.comp Primrec.fst (Primrec.const j) :
        Primrec (fun p : (Fin m → ℕ) × ℕ ↦ p.1 j))

theorem primrec_term_eval {m : ℕ} (t : L2Term m) :
    Primrec (fun v : Fin m → ℕ ↦ t.eval v) := by
  induction t with
  | var i => exact Primrec.fin_app.comp .id (.const i)
  | zero => exact .const 0
  | one => exact .const 1
  | add t s ht hs => exact Primrec.nat_add.comp ht hs
  | mul t s ht hs => exact Primrec.nat_mul.comp ht hs
  | exp2 t ht =>
    exact (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (.const 2) ht

theorem primrec_bounded_holds {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma0) (S : Fin k → Set ℕ)
    (hS : ∀ j, PrimrecPred (fun x ↦ x ∈ S j)) :
    PrimrecPred (fun v : Fin m → ℕ ↦ φ.Holds v S) := by
  induction hφ with
  | falsum =>
    change PrimrecPred (fun _ : Fin _ → ℕ ↦ False)
    exact ⟨fun _ ↦ inferInstance, .const false⟩
  | eq t s => exact Primrec.eq.comp (primrec_term_eval t) (primrec_term_eval s)
  | le t s => exact Primrec.nat_le.comp (primrec_term_eval t) (primrec_term_eval s)
  | mem j t => exact (hS j).comp (primrec_term_eval t)
  | imp _ _ hφ hψ =>
    exact ((hφ S hS).not.or (hψ S hS)).of_eq
      (fun _ ↦ by rw [L2Formula.holds_imp]; tauto)
  | @bdAllLe m k b φ _ ih =>
    have hrel : PrimrecRel (fun (x : ℕ) (v : Fin m → ℕ) ↦
        φ.Holds (Fin.snoc v x) S) :=
      (ih S hS).comp ((primrec_fin_snoc m).comp Primrec.snd Primrec.fst)
    exact (hrel.forall_mem_list.comp
      (Primrec.list_range.comp (Primrec.succ.comp (primrec_term_eval b)))
      Primrec.id).of_eq (fun v ↦ by
        simp only [List.mem_range, Nat.lt_succ_iff, L2Formula.holds_bdAllLe, id_eq])
  | @bdExLe m k b φ _ ih =>
    have hrel : PrimrecRel (fun (x : ℕ) (v : Fin m → ℕ) ↦
        φ.Holds (Fin.snoc v x) S) :=
      (ih S hS).comp ((primrec_fin_snoc m).comp Primrec.snd Primrec.fst)
    exact (hrel.exists_mem_list.comp
      (Primrec.list_range.comp (Primrec.succ.comp (primrec_term_eval b)))
      Primrec.id).of_eq (fun v ↦ by
        simp only [List.mem_range, Nat.lt_succ_iff, L2Formula.holds_bdExLe, id_eq])

theorem primrec_bounded_foHolds {m : ℕ} {φ : FOFormula m} (hφ : φ.IsSigma0) :
    PrimrecPred (fun v : Fin m → ℕ ↦ FOHolds φ v) :=
  primrec_bounded_holds hφ (emptySetAssignment ℕ) (fun j ↦ Fin.elim0 j)

end Pigeonhole_Principle
