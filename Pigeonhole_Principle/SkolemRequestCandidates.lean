module

public import Pigeonhole_Principle.SkolemPresentationTransfer
public import Pigeonhole_Principle.GroundInjectionFormulas
public import Pigeonhole_Principle.ArithDefinability

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith GroundInjection

universe u

theorem exists_skolemRequestCandidate {n : ℕ} (G : FOFormula 3)
    (hG : G.IsSigma (n + 1)) :
    ∃ C : FOFormula 3, C.IsPi n ∧
      ∀ (M : Type u) [ExpArith M] (_hI0 : ModelsISigma 0 M ∅) (a e y : M),
        FOHolds G ![a, e, y] ↔
          ∃ t : M, Candidate C a e t ∧ mUnpair1 t = y := by
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hG
  obtain ⟨C, hC, hCiff⟩ := exists_uniform_isPi_pairFold.{u} (p := 2) ρ hρ
  refine ⟨C, hC, fun M _ hI0 a e y ↦ ?_⟩
  have hc (t : M) : Candidate C a e t ↔
      FOHolds ρ ![a, e, mUnpair1 t, mUnpair2 t] := by
    have h := hCiff M hI0 ![a, e] t
    simpa only [Candidate, FOHolds, Matrix.Fin.snoc_vecCons,
      Matrix.Fin.snoc_vecEmpty] using h
  have hg : FOHolds G ![a, e, y] ↔ ∃ z : M, FOHolds ρ ![a, e, y, z] := by
    have h := hρiff M hI0 ![a, e, y] (emptySetAssignment M)
    simpa only [FOHolds, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using h
  rw [hg]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨mPair y z, (hc _).mpr ?_, mUnpair1_mPair hI0 _ _⟩
    simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hz
  · rintro ⟨t, ht, hty⟩
    exact ⟨mUnpair2 t, hty ▸ (hc t).mp ht⟩

variable {M : Type u} [ExpArith M]

theorem SkolemPresentation.exists_least_request {n : ℕ}
    (S : SkolemPresentation n M) (hI : ModelsFirstOrderISigma n M)
    {C : FOFormula 3} (hC : C.IsPi n)
    (hCiff : ∀ a e y : M, S.Graph a e y ↔
      ∃ t : M, Candidate C a e t ∧ mUnpair1 t = y)
    {a e v : M} (hv : S.Graph a e v) :
    ∃ t : M, Candidate C a e t ∧ (∀ s < t, ¬ Candidate C a e s) ∧
      mUnpair1 t = v := by
  obtain ⟨q, hq, _⟩ := (hCiff a e v).mp hv
  obtain ⟨t, ht, hmin⟩ := exists_leastRelWitness hI (pi_candidate hC a) e ⟨q, hq⟩
  exact ⟨t, ht, hmin, S.functional a e _ v
    ((hCiff a e _).mpr ⟨t, ht, rfl⟩) hv⟩

def RequestTable (C : FOFormula 3) (a e₀ T Q : M) : Prop :=
  ∀ e < e₀, ∀ t ≤ T, bitM Q (mPair e t) = 1 ↔ Candidate C a e t

def RequestTrigger (Q e t : M) : Prop :=
  bitM Q (mPair e t) = 1 ∧ ∀ s < t, bitM Q (mPair e s) ≠ 1

theorem requestTrigger_iff_least {C : FOFormula 3} {a e₀ T Q e t : M}
    (hQ : RequestTable C a e₀ T Q) (he : e < e₀) (ht : t ≤ T) :
    RequestTrigger Q e t ↔ Candidate C a e t ∧ ∀ s < t, ¬ Candidate C a e s := by
  constructor
  · rintro ⟨het, hprev⟩
    exact ⟨(hQ e he t ht).mp het, fun s hs hcs ↦
      hprev s hs ((hQ e he s (le_trans hs.le ht)).mpr hcs)⟩
  · rintro ⟨het, hprev⟩
    exact ⟨(hQ e he t ht).mpr het, fun s hs hbs ↦
      hprev s hs ((hQ e he s (le_trans hs.le ht)).mp hbs)⟩

theorem requestTrigger_unique {Q e t t' : M}
    (ht : RequestTrigger Q e t) (ht' : RequestTrigger Q e t') : t = t' := by
  apply le_antisymm
  · by_contra h
    exact ht.2 t' (not_le.mp h) ht'.1
  · by_contra h
    exact ht'.2 t (not_le.mp h) ht.1

theorem requestTable_initial_segment {C : FOFormula 3} {a e₀ T T' Q Q' : M}
    (hQ : RequestTable C a e₀ T Q) (hQ' : RequestTable C a e₀ T' Q')
    (hTT' : T ≤ T') {e t : M} (he : e < e₀) (ht : t ≤ T) :
    RequestTrigger Q e t ↔ RequestTrigger Q' e t := by
  rw [requestTrigger_iff_least hQ he ht,
    requestTrigger_iff_least hQ' he (le_trans ht hTT')]

theorem exists_requestTable {n : ℕ} (hI : ModelsFirstOrderISigma n M)
    {C : FOFormula 3} (hC : C.IsPi n) (a e₀ T : M) :
    ∃ Q < exp2 (pairIndexBound (e₀ + T + 1)), RequestTable C a e₀ T Q := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hp : PiDefinable n (fun v : Fin 1 → M ↦
      Candidate C a (mUnpair1 (v 0)) (mUnpair2 (v 0))) := by
    exact ((PiDefinable.of_formula C hC).comp
      ![fun _ : Fin 1 → M ↦ a, fun v ↦ mUnpair1 (v 0), fun v ↦ mUnpair2 (v 0)]
      (by intro i; fin_cases i
          · exact .const a
          · exact .unpairLeft hI0 (.var 0)
          · exact .unpairRight hI0 (.var 0))).congr (fun v ↦
        C.holds_congr (by intro i; fin_cases i <;> rfl) (fun _ ↦ rfl))
  obtain ⟨Q, hQ, hbits⟩ := hp.exists_bitmask hI (pairIndexBound (e₀ + T + 1))
  refine ⟨Q, hQ, fun e he t ht ↦ ?_⟩
  have heB : e ≤ e₀ + T + 1 := he.le.trans (le_self_add.trans le_self_add)
  have htB : t ≤ e₀ + T + 1 := ht.trans (le_add_self.trans le_self_add)
  simpa only [Matrix.cons_val_zero, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using
    hbits (mPair e t) (mPair_lt_pairIndexBound hI0 heB htB)

end Pigeonhole_Principle
