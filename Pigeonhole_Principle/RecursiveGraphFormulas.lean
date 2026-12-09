module

public import Pigeonhole_Principle.RecursiveComputationTraces

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith Nat.Partrec

namespace RecursiveEvaluation

private theorem graph_sigma (c : Code) :
    SigmaDefinable 1 (fun v : Fin 2 → ℕ ↦ v 1 ∈ c.eval (v 0)) := by
  induction c with
  | zero =>
    exact ((Delta0Function.var 1).eq (.const 0)).sigma 1 |>.congr
      (fun v ↦ by simp [Code.eval, pure, PFun.pure])
  | succ =>
    exact ((Delta0Function.var 1).eq ((Delta0Function.var 0).add (.const 1))).sigma 1 |>.congr
      (fun v ↦ by simp [Code.eval])
  | left =>
    exact ((Delta0Function.var 1).eq ((Delta0Function.var 0).natUnpairLeft)).sigma 1 |>.congr
      (fun v ↦ by simp [Code.eval])
  | right =>
    exact ((Delta0Function.var 1).eq ((Delta0Function.var 0).natUnpairRight)).sigma 1 |>.congr
      (fun v ↦ by simp [Code.eval])
  | pair cf cg ihf ihg =>
    have hf : SigmaDefinable 1 (fun v : Fin 4 → ℕ ↦ v 2 ∈ cf.eval (v 0)) :=
      (ihf.reindex ![0, 2]).congr (fun _ ↦ Iff.rfl)
    have hg : SigmaDefinable 1 (fun v : Fin 4 → ℕ ↦ v 3 ∈ cg.eval (v 0)) :=
      (ihg.reindex ![0, 3]).congr (fun _ ↦ Iff.rfl)
    have heq : Delta0Definable (fun v : Fin 4 → ℕ ↦ Nat.pair (v 2) (v 3) = v 1) :=
      (Delta0Function.natPair (Delta0Function.var 2) (Delta0Function.var 3)).eq (Delta0Function.var 1)
    refine (hf.and (hg.and_delta0 heq)).ex.ex.congr fun v ↦ ?_
    change (∃ a b, a ∈ cf.eval (v 0) ∧ b ∈ cg.eval (v 0) ∧ Nat.pair a b = v 1) ↔ _
    simp only [Code.eval, Seq.seq, Part.map_eq_map, Part.bind_map,
      Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨a, b, ha, hb, he⟩
      exact ⟨a, ha, b, hb, he⟩
    · rintro ⟨a, ha, b, hb, he⟩
      exact ⟨a, b, ha, hb, he⟩
  | comp cf cg ihf ihg =>
    have hg : SigmaDefinable 1 (fun v : Fin 3 → ℕ ↦ v 2 ∈ cg.eval (v 0)) :=
      (ihg.reindex ![0, 2]).congr (fun _ ↦ Iff.rfl)
    have hf : SigmaDefinable 1 (fun v : Fin 3 → ℕ ↦ v 1 ∈ cf.eval (v 2)) :=
      (ihf.reindex ![2, 1]).congr (fun _ ↦ Iff.rfl)
    refine (hg.and hf).ex.congr fun v ↦ ?_
    change (∃ z, z ∈ cg.eval (v 0) ∧ v 1 ∈ cf.eval z) ↔
      v 1 ∈ Part.bind (cg.eval (v 0)) (fun z ↦ cf.eval z)
    exact Part.mem_bind_iff.symm
  | prec cf cg ihf ihg =>
    have h0 : SigmaDefinable 1 (fun v : Fin 5 → ℕ ↦
        seqAt (v 3) (v 4) 0 ∈ cf.eval (v 0)) := by
      exact (ihf.comp ![fun v : Fin 5 → ℕ ↦ v 0,
        fun v ↦ seqAt (v 3) (v 4) 0] (by
          intro i; fin_cases i
          · exact .var 0
          · exact .seq (modelsISigma_nat 0 ∅) (Delta0Function.var 3) (Delta0Function.var 4) (.const 0))).congr
        (fun _ ↦ Iff.rfl)
    have hs : SigmaDefinable 1 (fun v : Fin 6 → ℕ ↦
        seqAt (v 3) (v 4) (v 5 + 1) ∈
          cg.eval (Nat.pair (v 0) (Nat.pair (v 5) (seqAt (v 3) (v 4) (v 5))))) := by
      exact (ihg.comp ![fun v : Fin 6 → ℕ ↦
        Nat.pair (v 0) (Nat.pair (v 5) (seqAt (v 3) (v 4) (v 5))),
        fun v ↦ seqAt (v 3) (v 4) (v 5 + 1)] (by
          intro i; fin_cases i
          · exact .natPair (Delta0Function.var 0) (.natPair (Delta0Function.var 5)
              (.seq (modelsISigma_nat 0 ∅) (Delta0Function.var 3) (Delta0Function.var 4) (Delta0Function.var 5)))
          · exact .seq (modelsISigma_nat 0 ∅) (Delta0Function.var 3) (Delta0Function.var 4)
              ((Delta0Function.var 5).add (.const 1)))).congr (fun _ ↦ Iff.rfl)
    have hall := hs.bounded_all (modelsFirstOrderISigma_nat 1) (TermDefinable.var 1)
    have he : Delta0Definable (fun v : Fin 5 → ℕ ↦ seqAt (v 3) (v 4) (v 1) = v 2) :=
      (Delta0Function.seq (modelsISigma_nat 0 ∅) (Delta0Function.var 3) (Delta0Function.var 4) (Delta0Function.var 1)).eq (Delta0Function.var 2)
    have hp : SigmaDefinable 1 (fun v : Fin 3 → ℕ ↦
        v 2 ∈ (Code.prec cf cg).eval (Nat.pair (v 0) (v 1))) := by
      refine (h0.and (hall.and_delta0 he)).ex.ex.congr fun v ↦ ?_
      exact (mem_prec_iff_coded_trace cf cg (v 0) (v 1) (v 2)).symm
    refine (hp.comp ![fun v : Fin 2 → ℕ ↦ (v 0).unpair.1,
      fun v ↦ (v 0).unpair.2, fun v ↦ v 1] (by
        intro i; fin_cases i
        · exact (Delta0Function.var 0).natUnpairLeft
        · exact (Delta0Function.var 0).natUnpairRight
        · exact .var 1)).congr fun v ↦ ?_
    change v 1 ∈ (Code.prec cf cg).eval (Nat.pair (v 0).unpair.1 (v 0).unpair.2) ↔ _
    rw [Nat.pair_unpair]
  | rfind' cf ih =>
    have hs : SigmaDefinable 1 (fun v : Fin 6 → ℕ ↦
        v 5 ∈ cf.eval (Nat.pair (v 0) (v 4 + v 1))) := by
      exact (ih.comp ![fun v : Fin 6 → ℕ ↦ Nat.pair (v 0) (v 4 + v 1),
        fun v ↦ v 5] (by
          intro i; fin_cases i
          · exact .natPair (Delta0Function.var 0) ((Delta0Function.var 4).add (Delta0Function.var 1))
          · exact .var 5)).congr (fun _ ↦ Iff.rfl)
    have hne : Delta0Definable (fun v : Fin 6 → ℕ ↦ v 5 ≠ 0) :=
      ((Delta0Function.var 5).eq (.const 0)).not
    have hall := (hs.and_delta0 hne).ex.bounded_all
      (modelsFirstOrderISigma_nat 1) (TermDefinable.var 3)
    have hzero : SigmaDefinable 1 (fun v : Fin 4 → ℕ ↦
        0 ∈ cf.eval (Nat.pair (v 0) (v 3 + v 1))) := by
      exact (ih.comp ![fun v : Fin 4 → ℕ ↦ Nat.pair (v 0) (v 3 + v 1),
        fun _ ↦ 0] (by
          intro i; fin_cases i
          · exact .natPair (Delta0Function.var 0) ((Delta0Function.var 3).add (Delta0Function.var 1))
          · exact .const 0)).congr (fun _ ↦ Iff.rfl)
    have he : Delta0Definable (fun v : Fin 4 → ℕ ↦ v 3 + v 1 = v 2) :=
      ((Delta0Function.var 3).add (Delta0Function.var 1)).eq (Delta0Function.var 2)
    have hp : SigmaDefinable 1 (fun v : Fin 3 → ℕ ↦
        v 2 ∈ (Code.rfind' cf).eval (Nat.pair (v 0) (v 1))) := by
      refine ((hzero.and hall).and_delta0 he).ex.congr fun v ↦ ?_
      rw [mem_rfind_iff]
      change (∃ d, (0 ∈ cf.eval (Nat.pair (v 0) (d + v 1)) ∧
        ∀ i < d, ∃ w, w ∈ cf.eval (Nat.pair (v 0) (i + v 1)) ∧ w ≠ 0) ∧
        d + v 1 = v 2) ↔ _
      exact exists_congr fun _ ↦ by simp only [and_comm]
    refine (hp.comp ![fun v : Fin 2 → ℕ ↦ (v 0).unpair.1,
      fun v ↦ (v 0).unpair.2, fun v ↦ v 1] (by
        intro i; fin_cases i
        · exact (Delta0Function.var 0).natUnpairLeft
        · exact (Delta0Function.var 0).natUnpairRight
        · exact .var 1)).congr fun v ↦ ?_
    change v 1 ∈ (Code.rfind' cf).eval (Nat.pair (v 0).unpair.1 (v 0).unpair.2) ↔ _
    rw [Nat.pair_unpair]

end RecursiveEvaluation

theorem exists_codeGraphFormula (c : Nat.Partrec.Code) :
    ∃ φ : FOFormula 2, φ.IsSigma 1 ∧ ∀ x y : ℕ,
      FOHolds φ ![x, y] ↔ y ∈ c.eval x := by
  obtain ⟨φ, hφ, hiff⟩ :=
    ArithDefinable.exists_nat_formula (RecursiveEvaluation.graph_sigma c)
  exact ⟨φ, hφ, fun x y ↦ hiff ![x, y]⟩

theorem exists_universalCodeGraphFormula :
    ∃ U : FOFormula 3, U.IsSigma 1 ∧ ∀ e x y : ℕ,
      FOHolds U ![e, x, y] ↔
        y ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval x := by
  have hrec : Partrec₂ (fun e x : ℕ ↦ (Denumerable.ofNat Code e).eval x) :=
    (Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst)
      Computable.snd).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hrec)
  have hu : SigmaDefinable 1 (fun v : Fin 3 → ℕ ↦
      v 2 ∈ (Denumerable.ofNat Code (v 0)).eval (v 1)) := by
    refine ((RecursiveEvaluation.graph_sigma c).comp
      ![fun v : Fin 3 → ℕ ↦ Nat.pair (v 0) (v 1), fun v ↦ v 2]
      (by
        intro i; fin_cases i
        · exact .natPair (.var 0) (.var 1)
        · exact .var 2)).congr fun v ↦ ?_
    change v 2 ∈ c.eval (Nat.pair (v 0) (v 1)) ↔ _
    rw [hc]
    simp only [Nat.unpaired, Nat.unpair_pair]
  obtain ⟨U, hU, hiff⟩ := ArithDefinable.exists_nat_formula hu
  exact ⟨U, hU, fun e x y ↦ hiff ![e, x, y]⟩

noncomputable def universalCodeGraphFormula : FOFormula 3 :=
  Classical.choose exists_universalCodeGraphFormula

theorem universalCodeGraphFormula_isSigma : universalCodeGraphFormula.IsSigma 1 :=
  (Classical.choose_spec exists_universalCodeGraphFormula).1

theorem universalCodeGraphFormula_nat_iff (e x y : ℕ) :
    FOHolds universalCodeGraphFormula ![e, x, y] ↔
      y ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval x :=
  (Classical.choose_spec exists_universalCodeGraphFormula).2 e x y

theorem universalCodeGraphFormula_code_iff (c : Nat.Partrec.Code) (x y : ℕ) :
    FOHolds universalCodeGraphFormula ![Encodable.encode c, x, y] ↔ y ∈ c.eval x := by
  rw [universalCodeGraphFormula_nat_iff, Denumerable.ofNat_encode]

end Pigeonhole_Principle
