module

public import Pigeonhole_Principle.ForceConditions
public import Pigeonhole_Principle.IncidenceEstimate
public import Pigeonhole_Principle.OracleCylinders

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees.ForceCondition
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree
variable {M : Type*} [ExpArith M] {Z : Set M}

private theorem child {c : ForceCondition Z} (h0 : ModelsISigma 0 M ∅)
    {r j : M} (hj : j<exp2 r) {den : ℕ} (hd : Dense c.T (c.l+r) (c.x*exp2 r+j) den) :
    ∃ c' : ForceCondition Z, Stronger c' c ∧ c'.l = c.l+r ∧ c'.x = c.x*exp2 r+j := by
  have v : c.x*exp2 r+j < exp2 (c.l+r) := by
    calc _ < c.x*exp2 r+exp2 r := add_lt_add_right hj _
         _ = (c.x+1)*exp2 r := by ring
         _ ≤ exp2 c.l*exp2 r := mul_le_mul_of_nonneg_right (add_one_le_iff.mpr c.valid) zero_le
         _ = _ := (exp2_add ..).symm
  refine ⟨⟨c.T,c.tree,c.definable,_,_,v,den,hd⟩,⟨?_,fun _ h ↦ h⟩,rfl,rfl⟩
  apply (prefix_at_level_iff h0 v (by rw [length_mk h0]; exact le_self_add)).mpr
  simpa [length_mk h0,value_mk h0,add_subM_cancel_left,mul_comm] using
    (show ∃ a<exp2 r, c.x*exp2 r+j = c.x*exp2 r+a from ⟨j,hj,rfl⟩)

theorem extend_length (hi : ModelsOracleISigma 1 M Z) (hc : OracleConcentration Z)
    (c : ForceCondition Z) (r : M) : ∃ c', Stronger c' c ∧ c'.l=c.l+r := by
  have h0 : ModelsISigma 0 M ∅ := oracle0 hi
  obtain ⟨j,hj,_,hd⟩ := avoiding_extension hi hc c.tree c.definable c.l c.x r 0 c.valid c.d c.dense
    (by rw [cardMask_zero h0,mul_zero]; exact zero_le)
  obtain ⟨c',sc,hl,_⟩ := child h0 hj (den := 4*c.d) (by simpa using hd)
  exact ⟨c',sc,hl⟩

private theorem local_rows (hi : ModelsOracleISigma 1 M Z) {D : M → M → Prop}
    (hd : OracleSigmaDefinable 1 Z (fun w : Fin 2 → M ↦ D (w 0) (w 1)))
    (l x B W : M) (hx : x < exp2 l) :
    ∃ G : M → M, Delta0Function (fun v : Fin 1 → M ↦ G (v 0)) ∧
    ∀ i < B, ∃ A, IsLevelMask (D i) (l+W) A ∧
      mass A (x*exp2 W) (exp2 W) = cardMask (exp2 W) (G i) ∧
      ∀ j < exp2 W, bitM (G i) j = 1 ↔ D i (BinaryString.mk (l+W) (x*exp2 W+j)) := by
  have h0 : ModelsISigma 0 M ∅ := oracle0 hi
  obtain ⟨J,hJ,rows⟩ := exists_sigma_tree_level_rows hi hd B (l+W)
  have pred : Delta0Definable (fun v : Fin 2 → M ↦ bitM (J (v 0)) (x*exp2 W+v 1) = 1) :=
    (Delta0Function.bit h0 (hJ.onVar 0) ((Delta0Function.const (x*exp2 W)).add (.var 1))).eq (.const 1)
  obtain ⟨G,hG,_,hbits⟩ := pred.exists_bitmask_function h0 (exp2 W)
  refine ⟨fun i ↦ G ![i],hG.congr (fun v ↦ congrArg G (by ext i; fin_cases i; rfl)),?_⟩
  intro i hi'
  have bits (j : M) (hj : j<exp2 W) : bitM (G ![i]) j = 1 ↔ bitM (J i) (x*exp2 W+j) = 1 := by
    simpa only [Matrix.Fin.snoc_vecCons,Matrix.Fin.snoc_vecEmpty,Matrix.cons_val_zero,Matrix.cons_val_one]
      using hbits ![i] j hj
  refine ⟨J i,rows i hi',mass_copy h0 (fun j hj ↦ ?_),fun j hj ↦ (bits j hj).trans ((rows i hi').2 _ ?_)⟩
  · rcases bitM_eq_zero_or_one h0 (G ![i]) j with z|o
    · exact z.trans ((bitM_eq_zero_or_one h0 _ _).resolve_right (fun h ↦ zero_ne_one (z.symm.trans ((bits j hj).mpr h)))).symm
    · exact o.trans ((bits j hj).mp o).symm
  · rw [exp2_add]
    calc _ < x*exp2 W+exp2 W := add_lt_add_right hj _
         _ = (x+1)*exp2 W := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_iff.mpr hx) zero_le

theorem decide (hi : ModelsOracleISigma 1 M Z) (hc : OracleConcentration Z)
    (c : ForceCondition Z) (hit : M → M → Prop)
    (hhit : OraclePiDefinable 1 Z (fun w : Fin 2 → M ↦ hit (w 0) (w 1)))
    (mono : ∀ {s t i}, Prefix s t → hit s i → hit t i) (B : M) (hB : 0<B) (r : ℕ) (hr : 0<r) :
    ∃ c', Stronger c' c ∧ ((∃ i < B, ∀ s, c'.T s → ¬ hit s i) ∨
      ∃ E, (r:M)*cardMask B E<B ∧ ∀ i<B, bitM E i=0 → hit (BinaryString.mk c'.l c'.x) i) := by
  have h0 : ModelsISigma 0 M ∅ := oracle0 hi
  let D (i s : M) := c.T s ∧ ¬hit s i
  have dt (i : M) : IsTree (D i) := by
    intro t ht
    exact ⟨(c.tree t ht.1).1,fun s hp ↦ ⟨(c.tree t ht.1).2 s hp,fun h ↦ ht.2 (mono hp h)⟩⟩
  have dd : OracleSigmaDefinable 1 Z (fun w : Fin 2 → M ↦ D (w 0) (w 1)) :=
    OracleArithDefinable.and (c.definable.reindex (fun _ ↦ 1)) (hhit.not.reindex ![1,0])
  let K := 4*r*c.d
  by_cases denseRow : ∃ i < B, Dense (D i) c.l c.x K
  · obtain ⟨i,hi',d⟩ := denseRow
    have defrow : OracleSigmaDefinable 1 Z (fun w : Fin 1 → M ↦ D i (w 0)) :=
      dd.comp ![fun _ ↦ i,fun v ↦ v 0] (by intro j; fin_cases j
                                           · exact .const i
                                           · exact .var 0)
    let c' : ForceCondition Z := ⟨D i,dt i,defrow,c.l,c.x,c.valid,K,d⟩
    exact ⟨c',⟨prefix_refl (valid_mk h0 c.valid),fun _ h ↦ h.1⟩,Or.inl ⟨i,hi',fun _ h ↦ h.2⟩⟩
  · have total (i : M) (hi' : i<B) : ∃ t, Thin (D i) c.l c.x (K:M) t := by
      have no : ¬ Dense (D i) c.l c.x K := fun h ↦ denseRow ⟨i,hi',h⟩
      simp only [Dense,not_forall] at no
      obtain ⟨t,A,h,b⟩ := no
      exact ⟨t,A,h,lt_of_not_ge b⟩
    have defthin := oracle_thin (f := fun _ ↦ c.x) hi dd c.l (K:M) (.const c.x)
    obtain ⟨W,E,sparse,almost⟩ := hc defthin B hB total K
    obtain ⟨G,hG,rows⟩ := local_rows hi dd c.l c.x B W c.valid
    have small (i : M) (hi' : i<B) (he : bitM E i=0) :
        4*(r:M)*(c.d:M)*cardMask (exp2 W) (G i) ≤ exp2 W := by
      obtain ⟨t,ht,thin⟩ := almost i hi' he
      obtain ⟨A,ha,card,_⟩ := rows i hi'
      have h := thin_mono h0 (dt i) c.valid thin ht.le ha
      rw [card] at h
      simpa only [K,Nat.cast_mul,Nat.cast_ofNat] using h.le
    obtain ⟨C,Q,_,bits,_,qbits,loss⟩ := few_bad_columns h0 B (exp2 W) E hB
      (Nat.cast_pos.mpr hr) G hG (by simpa only [K,Nat.cast_mul,Nat.cast_ofNat] using sparse) small
    obtain ⟨j,hj,zero,den⟩ := avoiding_extension hi hc c.tree c.definable c.l c.x W Q c.valid c.d c.dense loss
    have good : (r:M)*cardMask B (C j) < B := lt_of_not_ge (fun h ↦ zero_ne_one (zero.symm.trans ((qbits j hj).mpr h)))
    obtain ⟨c',sc,cl,cx⟩ := child h0 hj (den := 4*c.d) (by simpa using den)
    have member : c.T (BinaryString.mk c'.l c'.x) := sc.2 _ (dense_mem h0 (regular_single hi c'.definable) c'.valid c'.dense)
    refine ⟨c',sc,Or.inr ⟨C j,good,fun i hi' missing ↦ ?_⟩⟩
    by_contra failure
    rw [cl,cx] at member failure
    obtain ⟨_,_,_,eq⟩ := rows i hi'
    exact zero_ne_one (missing.symm.trans ((bits j i hi').trans ((eq j hj).mpr ⟨member,failure⟩)))

end Pigeonhole_Principle.HalfMeasureTrees.ForceCondition
