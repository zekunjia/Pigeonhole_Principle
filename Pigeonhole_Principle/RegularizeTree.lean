module

public import Pigeonhole_Principle.OracleConcentration
public import Pigeonhole_Principle.HalfTreeSyntax

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees

open ExpArith BinaryString Pigeonhole_Principle.BinaryTree
universe u
variable {M : Type u} [ExpArith M] {Z : Set M}

def delayed (R : (Fin 2 → M) → Prop) (s : M) : Prop :=
  Valid s ∧ ¬∃ σ w, Prefix σ s ∧ w < length s ∧ R ![σ,w]

theorem delayed_tree (R : (Fin 2 → M) → Prop) : IsTree (delayed R) := by
  rintro s ⟨valid,no⟩
  refine ⟨valid,fun t hp ↦ ⟨hp.1,?_⟩⟩
  rintro ⟨σ,w,hσ,hw,h⟩
  exact no ⟨σ,w,hσ.trans hp,hw.trans_le hp.2.2.1,h⟩

theorem delayed_sigma (hi : ModelsOracleISigma 1 M Z) {R : (Fin 2 → M) → Prop}
    (hd : OraclePiDefinable 1 Z R) :
    OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ delayed R (v 0)) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  have R' : OraclePiDefinable 1 Z (fun v : Fin 3 → M ↦ R ![v 1,v 2]) := by
    apply (hd.reindex (![1,2] : Fin 2 → Fin 3)).congr
    intro v; apply iff_of_eq; apply congrArg R; ext j; fin_cases j <;> rfl
  have pref : Delta0Definable (fun v : Fin 3 → M ↦ Prefix (v 1) (v 0)) := (prefix_definable h0).reindex ![1,0]
  have limit : Delta0Definable (fun v : Fin 3 → M ↦ v 2 < length (v 0)) :=
    (Delta0Function.var 2).lt (.unpairLeft h0 (.var 0))
  have test := R'.and_delta0 (.of_delta0 (pref.and limit))
  have cut := OraclePiDefinable.bounded_ex (OraclePiDefinable.bounded_ex test hi ((TermDefinable.var 0).add (.const 1))) hi
    ((TermDefinable.var 0).add (.const 1))
  apply (cut.not.and_delta0 (.of_delta0 (valid_definable h0))).congr
  intro v
  rw [and_comm]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨σ,_,w,_,hc,hp,hw⟩
    exact ⟨σ,w,hp,hw,hc⟩
  · rintro ⟨σ,w,hp,hw,hc⟩
    exact ⟨σ,(hp.code_le h0).trans_lt (ExpArith.lt_add_one _),w,
      (hw.trans_le (mUnpair1_le h0 _)).trans (ExpArith.lt_add_one _),hc,hp,hw⟩

theorem regularize_tree (hi : ModelsOracleISigma 1 M Z) {T : M → Prop}
    (ht : IsTree T) (hp : OraclePiDefinable 2 Z (fun v : Fin 1 → M ↦ T (v 0)))
    (density : HalfSyntax.HalfLevels T) :
    ∃ U : M → Prop, IsTree U ∧ OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ U (v 0)) ∧
      (∀ l, ∃ A, IsLevelMask U l A ∧ exp2 l ≤ 2*cardMask (exp2 l) A) ∧
      (∀ Y : Set M, IsPath U Y ↔ IsPath T Y) := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))
  obtain ⟨R,hR,eqR⟩ := OracleSigmaDefinable.exists_pi_matrix hp.not h0
  have b (σ : M) : ¬T σ ↔ ∃ w, R ![σ,w] := by
    have e (w : M) : Fin.snoc ![σ] w = ![σ,w] := by ext i; fin_cases i <;> rfl
    simpa only [e,Matrix.cons_val_zero] using eqR ![σ]
  let U := delayed R
  have sub (s : M) (h : T s) : U s := by
    refine ⟨(ht s h).1,?_⟩
    rintro ⟨σ,w,hp,_,hw⟩
    exact ((b σ).mpr ⟨w,hw⟩) ((ht s h).2 _ hp)
  have us := delayed_sigma hi hR
  refine ⟨U,delayed_tree R,us,?_,?_⟩
  · intro l
    have test : OracleSigmaDefinable 1 Z (fun v : Fin 1 → M ↦ U (mk l (v 0))) :=
      us.comp ![fun v ↦ mk l (v 0)] (by intro j; fin_cases j; exact .pair h0 (.const l) (.var 0))
    obtain ⟨A,hA,hbits⟩ := test.exists_bitmask hi (exp2 l)
    have mask : IsLevelMask U l A := ⟨hA,hbits⟩
    obtain ⟨B,_,inside,size⟩ := density l
    have le := cardMask_le_of_bits_le h0 (exp2 l) B A (fun i h ↦ by
      rcases bitM_eq_zero_or_one h0 B i with e|e
      · rw [e]; exact zero_le
      · rw [e,(mask.2 i h).mpr (sub _ (inside i h e))])
    exact ⟨A,mask,size.trans (mul_le_mul_of_nonneg_left le zero_le)⟩
  · intro Y
    constructor
    · rintro ⟨am,paths⟩
      refine ⟨am,fun σ hσ ↦ ?_⟩
      by_contra bad
      obtain ⟨w,hw⟩ := (b σ).mp bad
      obtain ⟨s,hs,hmem⟩ := am (max (length σ) w+1)
      have hl : length σ < length s := hs ▸ (le_max_left ..).trans_lt (ExpArith.lt_add_one _)
      have more : w < length s := hs ▸ (le_max_right ..).trans_lt (ExpArith.lt_add_one _)
      have p := (hσ.comparable h0 hmem).resolve_right (fun h ↦ not_le_of_gt hl h.2.2.1)
      exact (paths s hmem).2 ⟨σ,w,p,more,hw⟩
    · rintro ⟨am,path⟩
      exact ⟨am,fun s hs ↦ sub s (path s hs)⟩

end Pigeonhole_Principle.HalfMeasureTrees
