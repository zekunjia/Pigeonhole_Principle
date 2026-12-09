module

public import Pigeonhole_Principle.CollectionCoding
public import Pigeonhole_Principle.DefinableFiniteRamsey
public import Pigeonhole_Principle.DefinablePiecewise
public import Pigeonhole_Principle.WitnessSystems

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem exists_delta0_coloring_of_collection {n r p : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M)
    (θ : FOFormula (p + r + 1)) (hθ : θ.IsSigma (n + 1))
    (v : Fin p → M) (b k : M) (hk : 0 < k)
    (hcolor : FormulaColoring θ v b k) :
    ∃ F : (Fin r → M) → M, Delta0Function F ∧ (∀ x, F x < k) ∧
      ∀ x : Fin r → M, StrictMono x → (∀ t, x t < b) →
        FOHolds θ (Fin.snoc (Fin.append v x) (F x)) := by
  classical
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let valid (x : M) : Prop := StrictMono (tupleDecode b x (r := r)) ∧
    ∀ j : Fin r, tupleDecode b x j < b
  have hd (j : Fin r) : Delta0Function (fun w : Fin 2 → M ↦ tupleDecode b (w 0) j) :=
    Delta0Function.tupleDecode hI0 (.const b) (.var 0) j
  have hm : Delta0Definable (fun w : Fin 2 → M ↦
      ∀ i j : Fin r, i < j → tupleDecode b (w 0) i < tupleDecode b (w 0) j) :=
    Delta0Definable.fin_all (fun i ↦ Delta0Definable.fin_all (fun j ↦ by
      by_cases hij : i < j
      · exact ((hd i).lt (hd j)).congr (fun _ ↦ by simp only [hij, true_implies])
      · exact Delta0Definable.truth.congr (fun _ ↦ by simp only [hij, false_implies])))
  have hvalid : Delta0Definable (fun w : Fin 2 → M ↦ valid (w 0)) :=
    hm.and (Delta0Definable.fin_all (fun j ↦ (hd j).lt (.const b)))
  let fs : Fin (r + 1) → (Fin 2 → M) → M :=
    Fin.snoc (fun j w ↦ tupleDecode b (w 0) j) (fun w ↦ w 1)
  have hfs : ∀ j, Delta0Function (fs j) := by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [fs, Fin.snoc_last] using
        (Delta0Function.var (M := M) (1 : Fin 2))
    | cast j => simpa only [fs, Fin.snoc_castSucc] using hd j
  have hpred : SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦
      FOHolds θ (Fin.snoc (Fin.append v (tupleDecode b (w 0))) (w 1))) := by
    have hp := (SigmaDefinable.of_formula_params (p := p) (q := r + 1) θ hθ v).comp fs hfs
    refine hp.congr (fun w ↦ ?_)
    have hv : (fun j ↦ fs j w) = Fin.snoc (tupleDecode b (w 0) (r := r)) (w 1) := by
      ext j
      cases j using Fin.lastCases <;> simp [fs]
    rw [hv, Fin.append_snoc]
  let R : (Fin 2 → M) → Prop := fun w ↦
    ((FOHolds θ (Fin.snoc (Fin.append v (tupleDecode b (w 0))) (w 1)) ∧ valid (w 0)) ∨
      (¬ valid (w 0) ∧ w 1 = 0)) ∧ w 1 < k
  have hR : SigmaDefinable (n + 1) R :=
    ((hpred.and_delta0 hvalid).or_delta0
      (hvalid.not.and ((Delta0Function.var 1).eq (.const 0)))).and_delta0
        ((Delta0Function.var 1).lt (.const k))
  let L : M := exp2 (b * (r : M))
  obtain ⟨K, c, _hc, hrow⟩ := hR.codedChoice_of_collection hI hB L (fun x _hx ↦ by
    by_cases hx : valid x
    · obtain ⟨i, ⟨hi, hθi⟩, _⟩ := hcolor (tupleDecode b x) hx.1 hx.2
      exact ⟨i, Or.inl ⟨hθi, hx⟩, hi⟩
    · exact ⟨0, Or.inr ⟨hx, rfl⟩, hk⟩)
  let F : (Fin r → M) → M := fun x ↦
    if tupleCode b x < L then seqAt K c (tupleCode b x) else 0
  have hindex : Delta0Function (fun x : Fin r → M ↦ tupleCode b x) :=
    (termDefinable_tupleCode b r).delta0Function
  have hF : Delta0Function F :=
    Delta0Function.ite (hindex.lt (.const L))
      (Delta0Function.seqEntry hI0 (.const K) (.const c) hindex) (.const 0)
  have hFlt (x : Fin r → M) : F x < k := by
    dsimp [F]
    split_ifs with hx
    · exact (hrow _ hx).2
    · exact hk
  refine ⟨F, hF, hFlt, fun x hmono hx ↦ ?_⟩
  have hcode : tupleCode b x < L :=
    tupleCode_lt hI0 b x (fun j ↦ lt_trans (hx j) (lt_exp2 b))
  have hdecode : tupleDecode b (tupleCode b x) = x :=
    tupleDecode_tupleCode hI0 b x (fun j ↦ lt_trans (hx j) (lt_exp2 b))
  have hV : valid (tupleCode b x) := by
    change StrictMono (tupleDecode b (tupleCode b x)) ∧ _
    rw [hdecode]
    exact ⟨hmono, hx⟩
  have hr := (hrow _ hcode).1
  rcases hr with ⟨hθx, _⟩ | ⟨hnot, _⟩
  · simpa only [F, ite_eq_left hcode, Matrix.cons_val_zero, Matrix.cons_val_one,
      hdecode] using hθx
  · exact (hnot hV).elim

theorem modelsFRTBound_of_collection {n r : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M)
    (hr : 0 < r) : ModelsFRTBound r (n + 1) M (ramseyBound r) := by
  intro a k hk p θ hθ v hcolor
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨F, hF, hbound, hagree⟩ :=
    exists_delta0_coloring_of_collection hI hB θ hθ v (ramseyBound r a k) k hk hcolor
  obtain ⟨i, hi, c, hc⟩ := coded_ramsey_general hI0 hr F hF a k hk hbound
  exact ⟨c, i, hi, hc.to_formula hagree⟩

theorem modelsFRT_of_collection {n r : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M)
    (hr : 0 < r) : ModelsFRT r (n + 1) M :=
  (modelsFRTBound_of_collection hI hB hr).toScheme

theorem modelsWPHP_of_collection {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hB : ModelsFirstOrderBSigma (n + 1) M) :
    ModelsWPHP (n + 1) M := by
  intro p θ hθ v h hh hinj
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hR : SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦
      FOHolds θ (Fin.snoc (Fin.snoc v (w 0)) (w 1)) ∧ w 1 < h) := by
    have hp := SigmaDefinable.of_formula_params (p := p) (q := 2) θ hθ v
    have hp' : SigmaDefinable (n + 1) (fun w : Fin 2 → M ↦
        FOHolds θ (Fin.snoc (Fin.snoc v (w 0)) (w 1))) := hp.congr (fun w ↦ by
      have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
      rw [hw, append_two]
      rfl)
    exact hp'.and_delta0 ((Delta0Function.var 1).lt (.const h))
  obtain ⟨K, c, _hc, hrow⟩ := hR.codedChoice_of_collection hI hB (2 * h)
    (fun x hx ↦ by obtain ⟨y, hy, hxy⟩ := hinj.1 x hx; exact ⟨y, hxy, hy⟩)
  have hshort : h + 1 ≤ 2 * h := by
    have hone : (1 : M) ≤ h := by simpa only [zero_add] using add_one_le_iff.mpr hh
    calc
      h + 1 ≤ h + h := add_le_add_right hone h
      _ = 2 * h := by ring
  let ψ : FOFormula 4 := seqAtEqFormula (.var 0) (.var 1) (.var 2) (.var 3)
  have hψ : ψ.IsSigma0 := isSigma0_seqAtEqFormula _ _ _ _
  have hsem (x y : M) : FOHolds ψ (Fin.snoc (Fin.snoc ![K, c] x) y) ↔
      seqAt K c x = y := holds_seqAtEqFormula_iff hI0 _ _ _ _ _ _
  obtain ⟨x, y, z, hxy, hy, hz, hxz, hyz⟩ := pigeonhole_sigma0_of_isigma0
    hI0 ψ hψ ![K, c] (emptySetAssignment M) (fun j ↦ j.elim0) h (fun x hx ↦
      ⟨seqAt K c x, (hrow x (lt_of_lt_of_le hx hshort)).2, (hsem x _).mpr rfl⟩)
  have hy' : y < 2 * h := lt_of_lt_of_le hy hshort
  have hx' : x < 2 * h := lt_trans hxy hy'
  have heq : seqAt K c x = seqAt K c y := ((hsem x z).mp hxz).trans ((hsem y z).mp hyz).symm
  exact (ne_of_lt hxy) ((hinj.2 x hx' y hy' _ (hrow x hx').2 _ (hrow y hy').2
    (hrow x hx').1 (hrow y hy').1).mpr heq)

end Pigeonhole_Principle
