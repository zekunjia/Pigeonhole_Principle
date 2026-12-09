module

public import Pigeonhole_Principle.RandomBlockPackageUltrapower
public import Pigeonhole_Principle.PreservationTasks

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith CodedUltrapower Randomness

universe u

variable {M : Type u} [ExpArith M]

theorem bounded_representative (I : M) (U : Ultrafilter {x : M // x < I})
    (hI0 : ModelsISigma 0 M ∅) (y : M) (hy : 0 < y)
    (x : Carrier I U hI0) (hx : x < embed I U hI0 y) :
    ∃ (f : M → M) (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0))),
      (∀ i, f i < y) ∧ ofDefinable I U hI0 hf = x := by
  classical
  obtain ⟨⟨K,F⟩, rfl⟩ := ofRow_surjective I U hI0 x
  let g i := seqAt K F i
  have hg : Delta0Function (fun v : Fin 1 → M ↦ g (v 0)) := .seq hI0 (.const K) (.const F) (.var 0)
  let f i := if g i < y then g i else 0
  have hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) := .ite (hg.lt (.const y)) hg (.const 0)
  refine ⟨f, hf, fun i ↦ ?_, ?_⟩
  · simp only [f]
    split_ifs with hb
    · exact hb
    · exact hy
  · apply (ofDefinable_eq_iff I U hI0 hf hg).mpr
    exact ((ofDefinable_lt_iff I U hI0 hg (.const y)).mp hx).mono
      (fun i hi ↦ ite_eq_left hi)

theorem compiled_output_of_large_match (hI : ModelsFirstOrderISigma 1 M)
    (hI0 : ModelsISigma 0 M ∅) (I : M) (U : Ultrafilter {x : M // x < I})
    (p c S y K : M) (f g : M → M)
    (hf : Delta0Function (fun v : Fin 1 → M ↦ f (v 0)))
    (hg : Delta0Function (fun v : Fin 1 → M ↦ g (v 0)))
    (hb : ∀ i < I, f i < y)
    (ground : ∀ r < S, ∃ a < c, ∃ w, GraphWitness p r a w)
    (hit : ∃ r < S, ∀ᶠ i in (U : Filter {x : M // x < I}), seqAt K (g i.val) r = f i.val) :
    ∃ b : Carrier I U hI0, b < embed I U hI0 c ∧
      UniversalGraph (ofDefinable I U hI0 hf) b
        (leastPackageCompiler.{u}.eval ![embed I U hI0 p, embed I U hI0 c,
          embed I U hI0 S, embed I U hI0 y, embed I U hI0 K, ofDefinable I U hI0 hg]) := by
  obtain ⟨r, hr, hm⟩ := hit
  obtain ⟨a,ha,w,hw⟩ := ground r hr
  obtain ⟨Kf,F,_,hF⟩ := hf.exists_interval_code hI0 I
  obtain ⟨Kg,G,_,hG⟩ := hg.exists_interval_code hI0 I
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ seqAt K (g (v 0)) r = f (v 0)) :=
    (Delta0Function.seq hI0 (.const K) hg (.const r)).eq hf
  obtain ⟨W,_,hW⟩ := hd.exists_bitmask hI0 I
  obtain ⟨b, hb', he⟩ := exists_compiled_output_of_matching_set hI hI0 I U
    p c S y K W Kg G Kf F r a w hr ha hw
    (fun i hi _ ↦ (hF i hi) ▸ hb i hi)
    (fun i hi h ↦ by simpa only [hG i hi, hF i hi] using (hW i hi).mp h)
    (hm.mono (fun i hi ↦ (hW i.val i.property).mpr hi))
  have eqRow (H A : M) (v : M → M)
      (hv : Delta0Function (fun s : Fin 1 → M ↦ v (s 0))) (Hrow : ∀ i < I, seqAt H A i = v i) :
      ofRow I U hI0 H A = ofDefinable I U hI0 hv :=
    (ofDefinable_eq_iff I U hI0 (Delta0Function.seq hI0 (.const H) (.const A) (.var 0)) hv).mpr
      (Filter.Eventually.of_forall (fun i ↦ Hrow _ i.property))
  rw [eqRow Kf F f hf hF, eqRow Kg G g hg hG] at he
  exact ⟨b,hb',he⟩

theorem output_iff_of_embedding {N : Type u} [ExpArith N] {e : M → N}
    (he : IsSigmaElementary 2 e) (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅)
    (q x c : M) : (∃ a < c, UniversalGraph x a q) ↔ ∃ b < e c, UniversalGraph (e x) b (e q) := by
  have h := IsSigmaElementary.exists_lt_iff he universalGraphFormula_sigma2 ![q,x] c
  have edge {A : Type u} [ExpArith A] (hA : ModelsISigma 0 A ∅) (t v a : A) :
      FOHolds universalGraphFormula.{u} (Fin.snoc ![t,v] a) ↔ UniversalGraph v a t := by
    have eqv : Fin.snoc ![t,v] a = ![t,v,a] := by ext k; fin_cases k <;> rfl
    rw [eqv, universalGraphFormula_iff hA]
  have eqv : e ∘ ![q,x] = ![e q,e x] := by ext k; fin_cases k <;> rfl
  rw [eqv] at h
  constructor
  · rintro ⟨a,ha,hh⟩
    obtain ⟨b,hb,hb'⟩ := h.mp ⟨a,ha,(edge hM q x a).mpr hh⟩
    exact ⟨b,hb,(edge hN _ _ _).mp hb'⟩
  · rintro ⟨b,hb,hh⟩
    obtain ⟨a,ha,ha'⟩ := h.mpr ⟨b,hb,(edge hN (e q) (e x) b).mpr hh⟩
    exact ⟨a,ha,(edge hM _ _ _).mp ha'⟩

end Pigeonhole_Principle.RandomBlock
