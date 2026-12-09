module

public import Pigeonhole_Principle.RandomTowerRepresentatives
public import Pigeonhole_Principle.RandomInjectionUnion

@[expose] public section

namespace Pigeonhole_Principle.CodedUltrapower.CoherentTower

open ExpArith RandomBlock Randomness

universe u

variable {M : Type u} [ExpArith M]

private theorem graph_map {A B : Type u} [ExpArith A] [ExpArith B] {e : A → B}
    (he : IsSigmaElementary 2 e) (hA : ModelsISigma 0 A ∅) (hB : ModelsISigma 0 B ∅)
    (x a p : A) (h : UniversalGraph x a p) : UniversalGraph (e x) (e a) (e p) := by
  have v : e ∘ ![p,x,a] = ![e p,e x,e a] := by ext i; fin_cases i <;> rfl
  have h' := (he universalGraphFormula universalGraphFormula_sigma2 ![p,x,a]).mp
    ((universalGraphFormula_iff hA ..).mpr h)
  exact (universalGraphFormula_iff hB ..).mp (v ▸ h')

private theorem compiler_map {A B : Type u} [ExpArith A] [ExpArith B] {e : A → B}
    (he : IsSigmaElementary 2 e) (hA : ModelsISigma 0 A ∅) (hB : ModelsISigma 0 B ∅)
    (p c s y k g : A) : e (leastPackageCompiler.{u}.eval ![p,c,s,y,k,g]) =
      leastPackageCompiler.{u}.eval ![e p,e c,e s,e y,e k,e g] := by
  rw [he.map_uniformBoundedFunction hA hB]
  exact congrArg _ (by ext i; fin_cases i <;> rfl)

theorem injection_of_matched_requests
    (T : CoherentTower M) (hI0 : ModelsISigma 0 M ∅) (hM : ModelsFirstOrderISigma 1 M)
    (p c S y K : M) (hy : 0 < y)
    (ground : ∀ r < S, ∃ a < c, ∃ w, GraphWitness p r a w)
    (inj : ∀ x x' a : M, a < c → UniversalGraph x a p → UniversalGraph x' a p → x = x')
    (start : ℕ) (g : ℕ → M → M)
    (hg : ∀ t, Delta0Function (fun v : Fin 1 → M ↦ g t (v 0)))
    (step : ∀ t, start ≤ t → ∀ i : {x : M // x < T.bound (t+1)},
      g (t+1) i.val = g t ((T.projection t).index i).val)
    (request : ∀ t, start ≤ t → ∀ f : M → M,
      Delta0Function (fun v : Fin 1 → M ↦ f (v 0)) → (∀ i, f i < y) →
      ∃ k, ∃ h : t ≤ k, ∃ r < S, ∀ᶠ i in (T.ultrafilter k : Filter {x : M // x < T.bound k}),
        seqAt K (g k i.val) r = f (T.projectNumber h i.val)) :
    ∃ q, FormulaInjection universalGraphFormula.{u} ![q]
      (T.original hI0 hM y) (T.original hI0 hM c) := by
  let C := T.chain hI0 hM
  let e := T.original hI0 hM
  have hL : ModelsFirstOrderISigma 1 C.Limit := T.limit_induction hI0 hM
  have hL0 : ModelsISigma 0 C.Limit ∅ := (modelsFirstOrderISigma_iff 0 _).mp hL.zero
  let G t := ofDefinable (T.bound t) (T.ultrafilter t) hI0 (hg t)
  let table := C.of start (G start)
  have tab (k) (hs : start ≤ k) : C.of k (G k) = table := by
    change C.of k (G k) = C.of start (G start)
    rw [← C.of_transition start k hs (G start)]
    exact congrArg (C.of k) (T.transition_coordinate hI0 hM start g hg step le_rfl hs).symm
  have eAt (k) (v : M) : C.of k (embed (T.bound k) (T.ultrafilter k) hI0 v) = e v :=
    (T.original_eq_stage hI0 hM k v).symm
  refine ⟨_, compiled_injection_of_total hL (e p) (e c) (e S) (e y) (e K) table
    (transfer_ground_injectivity (T.original_elementary hI0 hM) hI0 hL0 p c inj) ?_⟩
  intro b hb
  obtain ⟨t,hst,x,rfl⟩ := C.exists_of_above start b
  have hx : x < embed (T.bound t) (T.ultrafilter t) hI0 y :=
    (C.of_lt_of t _ _).mp (by simpa only [eAt] using hb)
  obtain ⟨f,hf,fb,hx'⟩ := bounded_representative _ _ hI0 y hy x hx
  obtain ⟨k,htk,r,hr,matchAt⟩ := request t hst f hf fb
  let f' a := f (T.projectNumber htk a)
  have hf' : Delta0Function (fun v : Fin 1 → M ↦ f' (v 0)) := composed hf (T.projectNumber_definable htk)
  obtain ⟨b',hb',he⟩ := compiled_output_of_large_match hM hI0 (T.bound k) (T.ultrafilter k)
    p c S y K f' (g k) hf' (hg k) (fun a _ ↦ fb _) ground ⟨r,hr,matchAt⟩
  have hStage : ModelsFirstOrderISigma 1 (C.Model k) :=
    CodedUltrapower.modelsFirstOrderISigma _ _ hI0 hM
  have hStage0 : ModelsISigma 0 (C.Model k) ∅ := (modelsFirstOrderISigma_iff 0 _).mp hStage.zero
  have fx : C.of k (ofDefinable (T.bound k) (T.ultrafilter k) hI0 hf') = C.of t x := by
    rw [← hx', ← C.of_transition t k htk (ofDefinable (T.bound t) _ hI0 hf)]
    exact congrArg (C.of k) (T.transition_rep hI0 hM htk hf).symm
  refine ⟨C.of k b', ?_, ?_⟩
  · simpa only [eAt] using (C.of_lt_of k _ _).mpr hb'
  · have out := graph_map (C.of_elementary k) hStage0 hL0 _ _ _ he
    let d : M → C.Model k := embed (T.bound k) (T.ultrafilter k) hI0
    have eqp := compiler_map (C.of_elementary k) hStage0 hL0 (d p) (d c) (d S) (d y) (d K) (G k)
    change UniversalGraph _ _ (C.of k (leastPackageCompiler.eval ![d p,d c,d S,d y,d K,G k])) at out
    rw [fx,eqp] at out
    simpa only [d, eAt,tab k (hst.trans htk)] using out

end Pigeonhole_Principle.CodedUltrapower.CoherentTower
