module

public import Pigeonhole_Principle.ConcentrationResults
public import Pigeonhole_Principle.GraphSystems
public import Pigeonhole_Principle.FinitePartition
public import Pigeonhole_Principle.GeneralRamseyScheme

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def unaryWPHPBound (a k : M) : M := 2 * (k * a + 1)

theorem modelsFRTBound_one_of_wphp {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hW : ModelsWPHP (n + 1) M) :
    ModelsFRTBound 1 (n + 1) M unaryWPHPBound := by
  intro a k hk p θ hθ v hcolor
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let b := unaryWPHPBound a k
  have hbpos : 0 < b :=
    mul_pos zero_lt_two (lt_of_le_of_lt zero_le (ExpArith.lt_add_one (k * a)))
  have hcx (x : M) (hx : x < b) :
      ∃ i < k, FOHolds θ (Fin.snoc (Fin.snoc v x) i) := by
    have hmono : StrictMono (![x] : Fin 1 → M) := by
      intro i j hij
      fin_cases i
      fin_cases j
      exact (lt_irrefl _ hij).elim
    obtain ⟨i, hi, _⟩ := hcolor ![x] hmono (by intro j; fin_cases j; exact hx)
    exact ⟨i, hi.1, by simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using hi.2⟩
  obtain ⟨η, hη, hηiff⟩ := exists_single_ex_of_sigma_succ hI0 hθ
  let R : M → M → Prop := fun x z ↦ mUnpair1 z < k ∧
    FOHolds η (Fin.snoc (Fin.snoc (Fin.snoc v x) (mUnpair1 z)) (mUnpair2 z))
  have hmatrix : PiDefinable n (fun w : Fin 3 → M ↦
      FOHolds η (Fin.snoc (Fin.snoc (Fin.snoc v (w 0)) (w 1)) (w 2))) := by
    refine (PiDefinable.of_formula_params (p := p) (q := 3) η hη v).congr fun w ↦ ?_
    have hw : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw, append_three]
    rfl
  have hR : PiDefinable n (fun w : Fin 2 → M ↦ R (w 0) (w 1)) := by
    have h := hmatrix.comp
      ![fun w : Fin 2 → M ↦ w 0, fun w ↦ mUnpair1 (w 1), fun w ↦ mUnpair2 (w 1)]
      (by intro i; fin_cases i
          · exact .var 0
          · exact .unpairLeft hI0 (.var 1)
          · exact .unpairRight hI0 (.var 1))
    exact (h.and_delta0 ((Delta0Function.unpairLeft hI0 (.var 1)).lt (.const k))).congr
      (fun _ ↦ and_comm)
  obtain ⟨A, hA, hcardA, _hfull⟩ := exists_full_mask hI0 b
  obtain ⟨S, hSB, hSA, hSR⟩ := WitnessSystem.exists_of_pi hR b A hA
  have hScard : cardMask S.bound S.code = b := by rw [hSB, hSA]; exact hcardA
  have hStotal : S.Total := by
    intro x hx
    obtain ⟨i, hi, hθi⟩ := hcx x (by simpa only [hSB] using hx.1)
    obtain ⟨w, hw⟩ := (hηiff (Fin.snoc (Fin.snoc v x) i) (emptySetAssignment M)).mp hθi
    refine ⟨mPair i w, (hSR x _).mpr ?_⟩
    simpa only [R, mUnpair1_mPair hI0, mUnpair2_mPair hI0] using And.intro hi hw
  have hScolor (x z : M) (hz : S.Rel x z) :
      mUnpair1 z < k ∧ FOHolds θ (Fin.snoc (Fin.snoc v x) (mUnpair1 z)) := by
    obtain ⟨hi, hw⟩ := (hSR x z).mp hz
    exact ⟨hi, (hηiff (Fin.snoc (Fin.snoc v x) (mUnpair1 z))
      (emptySetAssignment M)).mpr ⟨mUnpair2 z, hw⟩⟩
  obtain ⟨W, E, hE, hhalf⟩ := (wphp_iff_allTotalUnitHalf hI).mp hW S hStotal
    (by rw [hScard]; exact hbpos)
  obtain ⟨D, hD⟩ := S.stage_exists hI W
  have hpartition := S.stage_remaining_card hI0 hD hE
  rw [hScard] at hhalf hpartition
  rw [hSB] at hhalf hpartition
  have hsize : k * a ≤ cardMask b D := by
    have hrem : cardMask b E < cardMask b D := by
      have h : cardMask b E + cardMask b E < cardMask b D + cardMask b E := calc
        _ = 2 * cardMask b E := (two_mul _).symm
        _ < b := hhalf
        _ = cardMask b D + cardMask b E := hpartition.symm
      exact lt_of_add_lt_add_right h
    have hbig : 2 * (k * a + 1) < 2 * cardMask b D := calc
      2 * (k * a + 1) = cardMask b D + cardMask b E := hpartition.symm
      _ < cardMask b D + cardMask b D := add_lt_add_of_le_of_lt le_rfl hrem
      _ = 2 * cardMask b D := (two_mul _).symm
    have hlarge : k * a + 1 < cardMask b D :=
      (mul_lt_mul_iff_right₀ (show (0 : M) < 2 from zero_lt_two)).mp hbig
    exact (le_add_of_nonneg_right zero_le).trans hlarge.le
  have hpred : PiDefinable n (fun w : Fin 2 → M ↦
      bitM D (w 0) = 1 → S.Rel (w 0) (w 1) ∧ w 1 < W) :=
    (S.pi_relation.and_delta0 ((Delta0Function.var 1).lt (.const W))).guard_delta0
      ((Delta0Function.bit hI0 (.const D) (.var 0)).eq (.const 1))
  obtain ⟨c, _hc, hcs⟩ := hpred.exists_seq_code hI W b (by
    intro x hx
    by_cases hDx : bitM D x = 1
    · obtain ⟨_, z, hz, hrel⟩ := (hD.2 x (by simpa only [hSB] using hx)).mp hDx
      exact ⟨z, lt_trans hz (lt_exp2 W), fun _ ↦ ⟨hrel, hz⟩⟩
    · exact ⟨0, exp2_pos W, fun h ↦ (hDx h).elim⟩)
  have hvalue : Delta0Function (fun w : Fin 1 → M ↦ mUnpair1 (seqAt W c (w 0))) :=
    .unpairLeft hI0 (.seq hI0 (.const W) (.const c) (.var 0))
  obtain ⟨t, _ht, hts⟩ := hvalue.exists_seq_code hI0 W b (fun x _ ↦
    lt_of_le_of_lt (mUnpair1_le hI0 _) (seqAt_lt hI0 W c x))
  have htbound (x : M) (hx : x < b) (hDx : bitM D x = 1) : seqAt W t x < k := by
    rw [hts x hx]
    exact (hScolor x _ ((hcs x hx) hDx).1).1
  have htagree (x : M) (hx : x < b) (hDx : bitM D x = 1) :
      FOHolds θ (Fin.snoc (Fin.snoc v x) (seqAt W t x)) := by
    rw [hts x hx]
    exact (hScolor x _ ((hcs x hx) hDx).1).2
  obtain ⟨i, hi, H, _hH, hHcard, hHs⟩ :=
    exists_monochromatic_subset_of_mul_le hI0 b D W t k a hk hsize htbound
  obtain ⟨q, hq, hqentry, hqinc⟩ := exists_coded_enumeration hI0 b H a hHcard.ge
  refine ⟨q, i, hi, hq, fun j hj ↦ (hqentry j hj).1, hqinc, ?_⟩
  intro j _hj hja
  have hx := hqentry (j 0) (hja 0)
  obtain ⟨hDx, hcolorx⟩ := hHs _ hx.1 hx.2.1
  have hθx := htagree _ hx.1 hDx
  rw [hcolorx] at hθx
  have hvec : (fun t : Fin 1 ↦ seqAt b q (j t)) = ![seqAt b q (j 0)] := by
    ext t
    fin_cases t
    rfl
  simpa only [hvec, Fin.append_right_eq_snoc] using hθx

theorem modelsFRT_one_of_wphp {n : ℕ}
    (hI : ModelsFirstOrderISigma n M) (hW : ModelsWPHP (n + 1) M) :
    ModelsFRT 1 (n + 1) M := (modelsFRTBound_one_of_wphp hI hW).toScheme

end Pigeonhole_Principle
