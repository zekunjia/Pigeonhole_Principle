module

public import Pigeonhole_Principle.PairWitnessStages
public import Pigeonhole_Principle.CodedUltrapowerLos

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

namespace CodedUltrapower

theorem exists_missing_pair {n p : ℕ} (hM : ModelsFirstOrderISigma n M)
    (ρ : FOFormula (p + 4)) (hρ : ρ.IsPi n) (v : Fin p → M) (k y : M)
    (U : Ultrafilter {q : M // q < pairIndexBound y}) (hI0 : ModelsISigma 0 M ∅)
    (hvalid : {q | mUnpair1 q.val < mUnpair2 q.val ∧ mUnpair2 q.val < y} ∈ U)
    (havoid : ∀ B : M, {q | ¬ ResolvedPairAt ρ v k B (mUnpair1 q.val) (mUnpair2 q.val)} ∈ U) :
    ∃ a b : Carrier (pairIndexBound y) U hI0,
      a < b ∧ b < embed (pairIndexBound y) U hI0 y ∧
        ∀ i < embed (pairIndexBound y) U hI0 k, ∀ z,
          ¬ PairWitness ρ (embed (pairIndexBound y) U hI0 ∘ v) a b i z := by
  let D := pairIndexBound y
  let left := fun w : Fin 1 → M ↦ mUnpair1 (w 0)
  let right := fun w : Fin 1 → M ↦ mUnpair2 (w 0)
  have hleft : Delta0Function left := .unpairLeft hI0 (.var 0)
  have hright : Delta0Function right := .unpairRight hI0 (.var 0)
  let a := ofDefinable D U hI0 hleft
  let b := ofDefinable D U hI0 hright
  refine ⟨a, b, ?_, ?_, ?_⟩
  · exact (ofDefinable_lt_iff D U hI0 hleft hright).mpr
      (Filter.mem_of_superset hvalid (fun _ h ↦ h.1))
  · exact (ofDefinable_lt_iff D U hI0 hright (.const y)).mpr
      (Filter.mem_of_superset hvalid (fun _ h ↦ h.2))
  · intro i hi z hz
    obtain ⟨f, hf, rfl⟩ := exists_definable_representative D U hI0 i
    obtain ⟨g, hg, rfl⟩ := exists_definable_representative D U hI0 z
    obtain ⟨K, c, _hc, hcode⟩ := hg.exists_interval_code hI0 D
    let fs : Fin (p + 4) → (Fin 1 → M) → M :=
      Fin.append (fun j _ ↦ v j) ![left, right, f, g]
    have hfs : ∀ j, Delta0Function (fs j) := by
      intro j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simpa only [fs, Fin.append_left] using (Delta0Function.const (v i) :
          Delta0Function (fun _ : Fin 1 → M ↦ v i))
      · simp only [fs, Fin.append_right]
        fin_cases i
        · exact hleft
        · exact hright
        · exact hf
        · exact hg
    have hvec : (fun j ↦ ofDefinable D U hI0 (hfs j)) =
        Fin.append (embed D U hI0 ∘ v)
          ![a, b, ofDefinable D U hI0 hf, ofDefinable D U hI0 hg] := by
      apply funext
      intro j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · apply Subtype.ext
        simp only [ofDefinable, embed, fs, Fin.append_left, Function.comp_apply]
      · apply Subtype.ext
        simp only [ofDefinable, fs, Fin.append_right]
        fin_cases i <;> rfl
    have hsource (q : {q : M // q < D}) : (fun j ↦ fs j ![q.val]) =
        Fin.append v ![mUnpair1 q.val, mUnpair2 q.val, f ![q.val], g ![q.val]] := by
      ext j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simp only [fs, Fin.append_left]
      · simp only [fs, Fin.append_right]
        fin_cases i <;> rfl
    have hh : FOHolds ρ (fun j ↦ ofDefinable D U hI0 (hfs j)) := by
      rw [hvec]
      exact hz
    have hρU := (hasLos_pi D U hI0 hM hρ fs hfs).mp hh
    have hiU := (ofDefinable_lt_iff D U hI0 hf (.const k)).mp hi
    have hav : ∀ᶠ q in (U : Filter {q : M // q < D}),
        ¬ ResolvedPairAt ρ v k (exp2 K) (mUnpair1 q.val) (mUnpair2 q.val) := havoid (exp2 K)
    obtain ⟨q, hρq, hiq, hnq⟩ := (hρU.and (hiU.and hav)).exists
    have hgz : g ![q.val] < exp2 K := by
      rw [← hcode q.val q.property]
      exact seqAt_lt hI0 K c q.val
    apply hnq
    refine ⟨f ![q.val], hiq, g ![q.val], hgz, ?_⟩
    change FOHolds ρ (Fin.append v ![mUnpair1 q.val, mUnpair2 q.val, f ![q.val], g ![q.val]])
    rw [← hsource q]
    exact hρq

end CodedUltrapower

end Pigeonhole_Principle
