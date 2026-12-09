module

public import Pigeonhole_Principle.CodedRadixProducts
public import Pigeonhole_Principle.InternalPowerLaws
public import Pigeonhole_Principle.BinaryStringPrefixes
public import Pigeonhole_Principle.BinaryCylinderSums
public import Pigeonhole_Principle.CodedMaskDifferences

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def TableAvoid (K B a t g : M) : Prop :=
  ∀ r < t, bitM B r = 1 → seqAt K g r ≠ a

theorem tableAvoid_definable (hI0 : ModelsISigma 0 M ∅) (K B a : M) :
    Delta0Definable (fun v : Fin 2 → M ↦ TableAvoid K B a (v 0) (v 1)) := by
  have hb : Delta0Definable (fun v : Fin 3 → M ↦ bitM B (v 2) = 1) :=
    (Delta0Function.bit hI0 (.const B) (.var 2)).eq (.const 1)
  have hn : Delta0Definable (fun v : Fin 3 → M ↦ seqAt K (v 1) (v 2) ≠ a) :=
    ((Delta0Function.seq hI0 (.const K) (.var 1) (.var 2)).eq (.const a)).not
  exact ((hb.imp hn).bounded_all (.var 0)).congr (fun _ ↦ Iff.rfl)

theorem tableAvoid_append_iff (hI0 : ModelsISigma 0 M ∅)
    {K B a t x d : M} (hx : x < exp2 (K * t)) (hd : d < exp2 K) :
    TableAvoid K B a (t + 1) (x + exp2 (K * t) * d) ↔
      TableAvoid K B a t x ∧ (bitM B t = 1 → d ≠ a) := by
  obtain ⟨_hnew, hlast, hprev⟩ := seqAt_append hI0 hx hd
  constructor
  · intro h
    refine ⟨fun r hr hb ↦ ?_, fun hb ↦ ?_⟩
    · simpa only [hprev r hr] using h r (hr.trans (ExpArith.lt_add_one t)) hb
    · simpa only [hlast] using h t (ExpArith.lt_add_one t) hb
  · rintro ⟨h, hlast'⟩ r hr hb
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hr) with hrt | rfl
    · rw [hprev r hrt]
      exact h r hrt hb
    · rw [hlast]
      exact hlast' hb

theorem exists_tableAvoidDigitMask (hI0 : ModelsISigma 0 M ∅)
    (y a b : M) (ha : a < y) :
    ∃ D < exp2 y,
      (∀ d < y, bitM D d = 1 ↔ (b = 1 → d ≠ a)) ∧
      cardMask y D = if b = 1 then subM y 1 else y := by
  classical
  have hp : Delta0Definable (fun v : Fin 1 → M ↦ b = 1 → v 0 ≠ a) :=
    ((Delta0Function.const b).eq (.const 1)).imp ((Delta0Function.var 0).eq (.const a)).not
  obtain ⟨D, hD, hbits⟩ := hp.exists_bitmask hI0 y
  refine ⟨D, hD, hbits, ?_⟩
  by_cases hb : b = 1
  · rw [ite_eq_left hb]
    obtain ⟨C, hC, hCbits⟩ := ((Delta0Function.var (M := M) (0 : Fin 1)).eq (.const a)).exists_bitmask hI0 y
    have hCc : cardMask y C = 1 := BinaryString.cardMask_eq_one_of_unique hI0 ha
      ((hCbits a ha).mpr rfl) (fun d hd hCd ↦ (hCbits d hd).mp hCd)
    obtain ⟨F, _hF, hFc, hFbits⟩ := exists_full_mask hI0 y
    have hdiff : IsMaskDifference y F C D := by
      refine ⟨hD, fun d hd ↦ ?_⟩
      constructor
      · intro hdD
        refine ⟨hFbits d hd, ?_⟩
        intro hdC
        exact ((hbits d hd).mp hdD) hb ((hCbits d hd).mp hdC)
      · rintro ⟨_, hn⟩
        apply (hbits d hd).mpr
        intro _ hda
        exact hn ((hCbits d hd).mpr hda)
    have hpart := hdiff.card hI0 (fun d hd _ ↦ hFbits d hd)
    rw [hCc, hFc] at hpart
    have hy : 1 ≤ y := by
      have hpos : (0 : M) < y := zero_le.trans_lt ha
      simpa only [zero_add] using (add_one_le_iff.mpr hpos)
    exact ((subM_eq_iff hy).mpr hpart).symm
  · rw [ite_eq_right hb]
    exact cardMask_eq_endpoint_of_all_bits hI0 y D
      (fun d hd ↦ (hbits d hd).mpr (fun h ↦ (hb h).elim))

theorem tableAvoid_card_step (hI0 : ModelsISigma 0 M ∅)
    (K B a t A A' : M) (ha : a < exp2 K)
    (hA : ∀ g < exp2 (K * t), bitM A g = 1 ↔ TableAvoid K B a t g)
    (hA' : ∀ g < exp2 (K * (t + 1)), bitM A' g = 1 ↔ TableAvoid K B a (t + 1) g) :
    cardMask (exp2 (K * (t + 1))) A' =
      cardMask (exp2 (K * t)) A *
        (if bitM B t = 1 then subM (exp2 K) 1 else exp2 K) := by
  classical
  obtain ⟨D, _hD, hDbits, hDc⟩ := exists_tableAvoidDigitMask hI0 (exp2 K) a (bitM B t) ha
  obtain ⟨R, _hR, hRc, hRbits⟩ := exists_radix_product_mask hI0 (exp2 (K * t)) A (exp2 K) D
  have hbound : exp2 (K * (t + 1)) = exp2 (K * t) * exp2 K := by
    rw [mul_add, mul_one, exp2_add]
  have hcount : cardMask (exp2 (K * (t + 1))) A' =
      cardMask (exp2 (K * t) * exp2 K) R := by
    rw [hbound]
    apply cardMask_congr hI0
    intro g hg
    apply bitM_eq_of_one_iff hI0
    rw [hRbits g hg, hA' g (hbound ▸ hg)]
    constructor
    · intro havoid
      let x := modM g (exp2 (K * t))
      let d := divM g (exp2 (K * t))
      have hx : x < exp2 (K * t) := modM_lt hI0 (exp2_pos _)
      have hd : d < exp2 K := BinaryString.divM_lt_of_lt_mul hI0 (exp2_pos _) hg
      have heq : x + exp2 (K * t) * d = g :=
        (add_comm _ _).trans (mul_divM_add_modM hI0 (exp2_pos _))
      have happ := (tableAvoid_append_iff hI0 hx hd).mp (heq.symm ▸ havoid)
      exact ⟨x, hx, (hA x hx).mpr happ.1, d, hd, (hDbits d hd).mpr happ.2, heq⟩
    · rintro ⟨x, hx, hAx, d, hd, hDd, rfl⟩
      exact (tableAvoid_append_iff hI0 hx hd).mpr
        ⟨(hA x hx).mp hAx, (hDbits d hd).mp hDd⟩
  rw [hcount, hRc, hDc]

theorem exists_tableAvoidMaskFamily (hI0 : ModelsISigma 0 M ∅) (K B a S : M) :
    ∃ V : M → M, Delta0Function (fun v : Fin 1 → M ↦ V (v 0)) ∧
      (∀ t : M, V t < exp2 (exp2 (K * S))) ∧
      ∀ t ≤ S, ∀ g < exp2 (K * t), bitM (V t) g = 1 ↔ TableAvoid K B a t g := by
  obtain ⟨F, hF, hFb, hFs⟩ := (tableAvoid_definable hI0 K B a).exists_bitmask_function
    hI0 (exp2 (K * S))
  refine ⟨fun t ↦ F ![t], hF.congr (fun v ↦ congrArg F (by ext j; fin_cases j; rfl)),
    fun t ↦ hFb ![t], ?_⟩
  intro t ht g hg
  have hgS : g < exp2 (K * S) :=
    hg.trans_le (exp2_mono (mul_le_mul_of_nonneg_left ht zero_le))
  simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hFs ![t] g hgS

theorem tableAvoid_card_family (hI0 : ModelsISigma 0 M ∅)
    (K B a S : M) (ha : a < exp2 K) (V : M → M)
    (hV : Delta0Function (fun v : Fin 1 → M ↦ V (v 0)))
    (hbits : ∀ t ≤ S, ∀ g < exp2 (K * t), bitM (V t) g = 1 ↔ TableAvoid K B a t g) :
    ∀ t ≤ S, cardMask (exp2 (K * t)) (V t) * powerM (exp2 K) (cardMask t B) =
      powerM (subM (exp2 K) 1) (cardMask t B) * exp2 (K * t) := by
  have hcount : Delta0Function (fun v : Fin 1 → M ↦ cardMask (exp2 (K * v 0)) (V (v 0))) :=
    .card hI0 ((Delta0Function.const K).mul (.var 0)).exp2 hV
  have hsel : Delta0Function (fun v : Fin 1 → M ↦ cardMask (v 0) B) :=
    .card hI0 (.var 0) (.const B)
  have hp : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ≤ S →
      cardMask (exp2 (K * v 0)) (V (v 0)) * powerM (exp2 K) (cardMask (v 0) B) =
        powerM (subM (exp2 K) 1) (cardMask (v 0) B) * exp2 (K * v 0)) :=
    ((Delta0Function.var 0).le (.const S)).imp
      ((hcount.mul ((Delta0Function.const (exp2 K)).powerM hI0 hsel)).eq
        (((Delta0Function.const (subM (exp2 K) 1)).powerM hI0 hsel).mul
          ((Delta0Function.const K).mul (.var 0)).exp2))
  apply hp.induction hI0
  · intro _hS
    have hzero : cardMask (exp2 (K * 0)) (V 0) = exp2 (K * 0) :=
      cardMask_eq_endpoint_of_all_bits hI0 _ _ (fun g hg ↦ (hbits 0 zero_le g hg).mpr
        (fun r hr _ ↦ (not_lt_of_ge zero_le hr).elim))
    have hcard0 : cardMask 0 B = 0 := le_antisymm (cardMask_le hI0 0 B) zero_le
    simp only [Matrix.cons_val_zero, hzero, hcard0, powerM_zero hI0, mul_one, one_mul]
  · intro t ih htS
    have ht : t ≤ S := (add_one_le_iff.mp htS).le
    have hc := tableAvoid_card_step hI0 K B a t (V t) (V (t + 1)) ha (hbits t ht) (hbits _ htS)
    have hs : exp2 (K * (t + 1)) = exp2 (K * t) * exp2 K := by
      rw [mul_add, mul_one, exp2_add]
    have hi := ih ht
    change cardMask (exp2 (K * t)) (V t) * powerM (exp2 K) (cardMask t B) =
      powerM (subM (exp2 K) 1) (cardMask t B) * exp2 (K * t) at hi
    change cardMask (exp2 (K * (t + 1))) (V (t + 1)) * powerM (exp2 K) (cardMask (t + 1) B) =
      powerM (subM (exp2 K) 1) (cardMask (t + 1) B) * exp2 (K * (t + 1))
    rw [hc, cardMask_succ hI0]
    rcases bitM_eq_zero_or_one hI0 B t with hb | hb
    · simp only [hb, zero_ne_one, ↓reduceIte, add_zero, hs]
      calc
        cardMask (exp2 (K * t)) (V t) * exp2 K * powerM (exp2 K) (cardMask t B) =
            (cardMask (exp2 (K * t)) (V t) * powerM (exp2 K) (cardMask t B)) * exp2 K := by ring
        _ = (powerM (subM (exp2 K) 1) (cardMask t B) * exp2 (K * t)) * exp2 K := by rw [hi]
        _ = _ := by ring
    · simp only [hb, ↓reduceIte, powerM_succ hI0, hs]
      calc
        cardMask (exp2 (K * t)) (V t) * subM (exp2 K) 1 *
            (exp2 K * powerM (exp2 K) (cardMask t B)) =
          (subM (exp2 K) 1 * exp2 K) *
            (cardMask (exp2 (K * t)) (V t) * powerM (exp2 K) (cardMask t B)) := by ring
        _ = (subM (exp2 K) 1 * exp2 K) *
            (powerM (subM (exp2 K) 1) (cardMask t B) * exp2 (K * t)) := by rw [hi]
        _ = _ := by ring

theorem tableAvoid_card (hI0 : ModelsISigma 0 M ∅) (K B a S A : M) (ha : a < exp2 K)
    (hbits : ∀ g < exp2 (K * S), bitM A g = 1 ↔ TableAvoid K B a S g) :
    cardMask (exp2 (K * S)) A * powerM (exp2 K) (cardMask S B) =
      powerM (subM (exp2 K) 1) (cardMask S B) * exp2 (K * S) := by
  obtain ⟨V, hV, _hVb, hVs⟩ := exists_tableAvoidMaskFamily hI0 K B a S
  have he : cardMask (exp2 (K * S)) A = cardMask (exp2 (K * S)) (V S) := by
    apply cardMask_congr hI0
    intro g hg
    exact bitM_eq_of_one_iff hI0 A (V S) g ((hbits g hg).trans (hVs S le_rfl g hg).symm)
  rw [he]
  exact tableAvoid_card_family hI0 K B a S ha V hV hVs S le_rfl

end Pigeonhole_Principle
