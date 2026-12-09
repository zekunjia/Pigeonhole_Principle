module

public import Pigeonhole_Principle.ForestUltrafilters
public import Pigeonhole_Principle.RandomTowerRepresentatives
public import Pigeonhole_Principle.RandomCountermodelLimit
public import Pigeonhole_Principle.CertificateUltrapowerSafety

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock.PackedShape

open ExpArith BinaryString CodedUltrapower

universe u
variable {M : Type u} [ExpArith M]

noncomputable def forestTower (hI0 : ModelsISigma 0 M ∅) (scale : M) (K L : ℕ → M)
    (U : ∀ t, Ultrafilter (ForestIndex hI0 scale K L t))
    (compatible : ∀ t, (forestProjection hI0 scale K L t).sourceUltrafilter (U (t+1)) = U t) :
    CoherentTower M where
  bound t := (forest hI0 scale K L t).size
  projection := forestProjection hI0 scale K L
  ultrafilter := U
  compatible := compatible

private theorem liftPredicate₂ (hI0 : ModelsISigma 0 M ∅) (D : M)
    (U : Ultrafilter {x : M // x < D}) (P : UniformBoundedPredicate.{u} 2)
    {f g : M → M} (hf : Delta0Function (fun v : Fin 1 → M => f (v 0)))
    (hg : Delta0Function (fun v : Fin 1 → M => g (v 0)))
    (hp : ∀ x < D, P.eval ![f x,g x]) :
    P.eval ![ofDefinable D U hI0 hf, ofDefinable D U hI0 hg] := by
  let row : Fin 2 → (Fin 1 → M) → M := ![fun v => f (v 0),fun v => g (v 0)]
  have hrow (j : Fin 2) : Delta0Function (row j) := by
    fin_cases j
    · exact hf
    · exact hg
  have hs : ∀ᶠ i in (U : Filter {x : M // x < D}), FOHolds P.formula (fun j => row j ![i.val]) :=
    Filter.Eventually.of_forall fun i => (P.holds_iff hI0 _).mpr (by
      have htu : (fun j => row j ![i.val]) = ![f i.val,g i.val] := by ext j; fin_cases j <;> rfl
      rw [htu]; exact hp _ i.property)
  have ht := (P.holds_iff (modelsISigma_zero D U hI0) _).mp
    ((hasLos_delta0 D U hI0 P.delta0 row hrow).mpr hs)
  have htu : (fun j => ofDefinable D U hI0 (hrow j)) =
      ![ofDefinable D U hI0 hf,ofDefinable D U hI0 hg] := by ext j; fin_cases j <;> rfl
  rwa [htu] at ht

private theorem diag_transition (T : CoherentTower M) (hI0 : ModelsISigma 0 M ∅)
    (hI : ModelsFirstOrderISigma 1 M) {i k : ℕ} (h : i ≤ k) (a : M) :
    (T.chain hI0 hI).transition i k h (embed (T.bound i) (T.ultrafilter i) hI0 a) =
      embed (T.bound k) (T.ultrafilter k) hI0 a := by
  induction h with
  | refl => exact (T.chain hI0 hI).self _ _
  | step h ih => rw [T.transition_succ_apply hI0 hI h, ih, T.step_embed]

theorem forest_stage_prefixes (hI : ModelsFirstOrderISigma 1 M)
    (hI0 : ModelsISigma 0 M ∅) (c : M) (K L : ℕ → M) (cofinalL : ∀ a : M, ∃ j, a < L j)
    (U : ∀ t, Ultrafilter (ForestIndex hI0 (c+1) K L t))
    (compatible : ∀ t, (forestProjection hI0 (c+1) K L t).sourceUltrafilter (U (t+1)) = U t)
    (avoid : ∀ t Q, ¬ ∀ᶠ x in (U t : Filter (ForestIndex hI0 (c+1) K L t)),
      Certificate.Captured (Certificate.universalIndex.eval Fin.elim0) ∅ c Q (blockLength L t)
        (randomValue hI0 (c+1) K L t x.val)) :
    let T := forestTower hI0 (c+1) K L U compatible
    let C := T.chain hI0 hI
    let c₀ := embed (T.bound 0) (U 0) hI0 c
    ∃ σ : ∀ t, C.Model t,
      (∀ t, Valid (σ t)) ∧
      (∀ t, Prefix (C.transition t (t+1) (Nat.le_succ t) (σ t)) (σ (t+1))) ∧
      (∀ t (x : C.Model t), ∃ s, ∃ h : t ≤ s, C.transition t s h x < length (σ s)) ∧
      ∀ t l, l ≤ length (σ t) → ∀ w : C.Model t,
        ¬Randomness.Cert (Certificate.universalIndex.eval Fin.elim0) ∅
          (C.transition 0 t (Nat.zero_le t) c₀) (restrict (σ t) l) w := by
  let T := forestTower hI0 (c+1) K L U compatible
  let C := T.chain hI0 hI
  let s := randomString hI0 (c+1) K L
  have hs (t : ℕ) : Delta0Function (fun v : Fin 1 → M => s t (v 0)) :=
    randomString_definable hI0 (c+1) K L t
  let σ (t : ℕ) : T.Stage hI0 t := ofDefinable (T.bound t) (T.ultrafilter t) hI0 (hs t)
  have hl (t : ℕ) : length (σ t) = embed (T.bound t) (T.ultrafilter t) hI0 (blockLength L t) := by
    apply liftPredicate₂ hI0 (T.bound t) (T.ultrafilter t)
      (UniformBoundedPredicate.eq (Uniform.length (.var 0)) (.var 1))
      (g := fun _ => blockLength L t) (hs t) (.const (blockLength L t))
    intro x _
    exact length_mk hI0 _ _
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro t
    apply (Uniform.eval_valid (.var 0) ![σ t, σ t]).mp
    apply liftPredicate₂ hI0 (T.bound t) (T.ultrafilter t) (Uniform.valid (.var 0)) (hs t) (hs t)
    exact fun x hx => (Uniform.eval_valid _ _).mpr (randomString_valid hI0 (c+1) K L t hx)
  · intro t
    change Prefix ((T.chain hI0 hI).transition t (t+1) _ (σ t)) (σ (t+1))
    rw [T.transition_next, show σ t = ofDefinable _ (T.ultrafilter t) hI0 (hs t) from rfl, T.step_row]
    apply (Uniform.eval_prefix ![_,σ (t+1)]).mp
    apply liftPredicate₂ hI0 (T.bound (t+1)) (T.ultrafilter (t+1)) Uniform.prefixPredicate
      (f := fun x => s t ((T.projection t).value x)) ((T.projection t).compose_definable (hs t)) (hs (t+1))
    exact fun x hx => (Uniform.eval_prefix _).mpr (forget_prefix hI0 (c+1) K L t hx)
  · intro t x
    obtain ⟨a,ha⟩ := cofinal (T.bound t) (T.ultrafilter t) hI0 x
    obtain ⟨j,hj⟩ := cofinalL a
    let k := max t (j+1)
    have htk : t ≤ k := Nat.le_max_left _ _
    have hjk : j+1 ≤ k := Nat.le_max_right _ _
    have inc : Monotone (blockLength L) := monotone_nat_of_le_succ (fun _ => le_self_add)
    have haj : a < blockLength L (j+1) := hj.trans_le le_add_self
    refine ⟨k,htk,?_⟩
    refine lt_of_lt_of_eq ?_ (hl k).symm
    have h₁ := (IsSigmaElementary.strictMono (C.elementary t k htk)) ha
    have h₂ := (IsSigmaElementary.strictMono
      (embed_isSigmaElementary (T.bound k) (T.ultrafilter k) hI0 hI)) (haj.trans_le (inc hjk))
    exact lt_trans (by simpa only [C, diag_transition T hI0 hI htk] using h₁) h₂
  · intro t
    have hsafe := Certificate.ultrapower_prefix_safety_of_capture_avoidance hI hI0
      (T.bound t) (T.ultrafilter t) (Certificate.universalIndex.eval Fin.elim0) c (hs t)
      (fun x hx => randomString_valid hI0 (c+1) K L t hx) (by
        intro Q he
        apply avoid t Q
        exact he.mono (fun i hi => by
          simpa only [s,randomString,length_mk hI0,value_mk hI0, Matrix.cons_val_zero] using hi))
    have he : IsSigmaElementary 2 (embed (T.bound t) (T.ultrafilter t) hI0) :=
      embed_isSigmaElementary (T.bound t) (T.ultrafilter t) hI0 hI
    rw [he.map_universalIndex hI0 (modelsISigma_zero _ _ _)] at hsafe
    change ∀ l ≤ length (σ t), ∀ w : T.Stage hI0 t,
      ¬Randomness.Cert (Certificate.universalIndex.eval Fin.elim0) ∅
        ((T.chain hI0 hI).transition 0 t (Nat.zero_le _) (embed (T.bound 0) (T.ultrafilter 0) hI0 c))
        (restrict (σ t) l) w
    rw [diag_transition T hI0 hI (Nat.zero_le t) c]
    exact hsafe

end Pigeonhole_Principle.RandomBlock.PackedShape
