module

public import Pigeonhole_Principle.GroundTripleHullRequests

@[expose] public section

namespace Pigeonhole_Principle.GroundTriples

open ExpArith GroundInjection

universe u

variable {M : Type u} [ExpArith M]

theorem definableHull_robust_queries {n : ℕ} (hn : 1 ≤ n)
    (hI : ModelsFirstOrderISigma (n + 1) M)
    (S : SkolemPresentation n M) (hI0 : ModelsISigma 0 M ∅)
    (c e₀ : M) (he₀ : ∀ k : ℕ, (k : M) < e₀)
    (hRamsey : ramseyBound 3 (e₀ + 1) (3 * e₀) ≤ c)
    (C : FOFormula 3) (hC : C.IsPi n)
    (hCiff : ∀ a e y : M, S.Graph a e y ↔
      ∃ t : M, Candidate C a e t ∧ mUnpair1 t = y)
    (κ : FOFormula 4) (hκ : κ.IsPi n)
    (hintro : ∀ p T Q τ i : M,
      RequestTable C (parameterA p) (parameterE0 p) T Q → TripleBelow (parameterE p) τ →
        HasColor (runColor p T Q) τ i → ∃ z, FOHolds κ ![z, τ, i, p]) :
    let H := DefinableHull S hI0 (mPair c e₀)
    let hH : ModelsFirstOrderISigma n H := DefinableHull.modelsFirstOrderISigma S hI0 (mPair c e₀)
      (hI.mono (Nat.le_succ n))
    let aH := DefinableHull.parameter S hI0 (mPair c e₀)
    ∀ E : H, RobustIn (hH.mono hn) id (4 * mUnpair2 aH)
      (queryWitnessFormula.{u} κ hκ) (mPair aH E) := by
  let a := mPair c e₀
  let H := DefinableHull S hI0 a
  let hIn : ModelsFirstOrderISigma n M := hI.mono (Nat.le_succ n)
  let hH : ModelsFirstOrderISigma n H := DefinableHull.modelsFirstOrderISigma S hI0 a hIn
  let aH : H := DefinableHull.parameter S hI0 a
  let v : H → M := DefinableHull.val S hI0 a
  have hv : IsSigmaElementary (n + 1) v := DefinableHull.val_isSigmaElementary S hI0 a
  have hH0 : ModelsISigma 0 H ∅ := (modelsFirstOrderISigma_iff 0 H).mp hH.zero
  let hH1 : ModelsFirstOrderISigma 1 H := hH.mono hn
  let hM1 : ModelsFirstOrderISigma 1 M := hI.mono (by omega)
  change ∀ E : H, RobustIn hH1 id (4 * mUnpair2 aH)
    (queryWitnessFormula.{u} κ hκ) (mPair aH E)
  intro E h L l hwidth F
  let p : H := mPair aH E
  have hp : v p = mPair a (v E) := hv.map_mPair hH0 hI0 aH E
  have hpA : parameterA (v p) = a := by
    unfold parameterA
    rw [hp, mUnpair1_mPair hI0]
  have hpE₀ : parameterE0 (v p) = e₀ := by
    rw [parameterE0, hpA]
    exact mUnpair2_mPair hI0 c e₀
  have hpC : parameterC (v p) = c := by
    rw [parameterC, hpA]
    exact mUnpair1_mPair hI0 c e₀
  have he₀map : v (mUnpair2 aH) = e₀ :=
    (hv.map_mUnpair2 hH0 hI0 aH).trans (mUnpair2_mPair hI0 c e₀)
  have hmul (k : ℕ) : v ((k : H) * mUnpair2 aH) = (k : M) * e₀ := by
    rw [hv.map_mul, hv.map_natCast, he₀map]
  have hmul₂ : v (2 * mUnpair2 aH) = 2 * e₀ := by simpa only [Nat.cast_ofNat] using hmul 2
  have hmul₃ : v (3 * mUnpair2 aH) = 3 * e₀ := by simpa only [Nat.cast_ofNat] using hmul 3
  have hmul₄ : v (4 * mUnpair2 aH) = 4 * e₀ := by simpa only [Nat.cast_ofNat] using hmul 4
  have hwM : RobustWidths hM1 (4 * e₀) (h : M) (v L) (v l) := by
    have hh := hv.robustWidths_standard_map (by omega) hH1 hM1
      (4 * mUnpair2 aH) L l h hwidth
    simpa only [hmul₄] using hh
  obtain ⟨d₁, hd₁⟩ := exists_tower_row hH1 h (3 * mUnpair2 aH) l
  obtain ⟨d₂, hd₂⟩ := exists_tower_row hH1 h (2 * mUnpair2 aH) l
  obtain ⟨d₃, hd₃⟩ := exists_tower_row hH1 h (mUnpair2 aH) l
  have hd₁M : ∀ j < (h : M), rowAt (v d₁) j = towerM hM1 (3 * e₀) (rowAt (v l) j) := by
    simpa only [hmul₃] using tower_row_map hv (by omega) hH1 hM1 h _ l d₁ hd₁
  have hd₂M : ∀ j < (h : M), rowAt (v d₂) j = towerM hM1 (2 * e₀) (rowAt (v l) j) := by
    simpa only [hmul₂] using tower_row_map hv (by omega) hH1 hM1 h _ l d₂ hd₂
  have hd₃M : ∀ j < (h : M), rowAt (v d₃) j = towerM hM1 e₀ (rowAt (v l) j) := by
    simpa only [he₀map] using tower_row_map hv (by omega) hH1 hM1 h _ l d₃ hd₃
  obtain ⟨request, hrequest⟩ := exists_encodedRequest hH0 (h : H) L F d₁ d₂ d₃
  have hrequestM : EncodesRequest (v request) (h : M) (v L) (v F) (v d₁) (v d₂) (v d₃) := by
    simpa only [hv.map_natCast] using encodesRequest_map hv hH0 hI0 hrequest
  let index : ℕ := DefinableHull.standardIndex S hI0 a request
  have hgraph : S.Graph a (index : M) (v request) :=
    DefinableHull.standardIndex_spec S hI0 a request
  obtain ⟨t, ht, hleast, houtput⟩ := S.exists_least_request hIn hC hCiff hgraph
  have hambient : ∃ W Z : M, Selection (h : M) (v L) W (v l) ∧
      ArrayWitnessList (queryWitnessFormula.{u} κ hκ) (v p) (h : M) (v L) W (v F) Z := by
    apply ground_request_witnesses hI hM1 C hC κ hκ hintro h
      (v p) (v L) (v l) (v F) (v d₁) (v d₂) (v d₃) (v request) (index : M) t
    · simpa only [hpE₀] using he₀
    · simpa only [hpE₀, hpC] using hRamsey
    · simpa only [hpE₀] using hwM
    · simpa only [hpE₀] using hd₁M
    · simpa only [hpE₀] using hd₂M
    · simpa only [hpE₀] using hd₃M
    · exact hrequestM
    · simpa only [hpE₀] using he₀ index
    · simpa only [hpA] using ht
    · simpa only [hpA] using hleast
    · exact houtput
  apply (hv.selectedArrayWitness_iff hH hIn (queryWitnessFormula.{u} κ hκ)
    (queryWitnessFormula_isPi κ hκ) p (h : H) L l F).mpr
  simpa only [hv.map_natCast] using hambient

end Pigeonhole_Principle.GroundTriples
