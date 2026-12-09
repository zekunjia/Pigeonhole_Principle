module

public import Pigeonhole_Principle.CofinalEndExtension
public import Pigeonhole_Principle.GeneratedExtensionCover
public import Pigeonhole_Principle.PackedRowTransfer
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

namespace Pigeonhole_Principle.CodedIntervalExtension

open ExpArith DefinableEndExtension CodedSkolemCover

universe u
variable {M N : Type u} [ExpArith M] [ExpArith N]

noncomputable def skolemAt (hN : ModelsFirstOrderPA N) (j : N)
    (i : Σ p : ℕ, FOFormula (p+2)) (s : N) : N :=
  leastSkolem hN i.2 (Fin.snoc (packedParameters s : Fin i.1 → N) j)

theorem skolemAt_definable (hN : ModelsFirstOrderPA N) (j : N)
    (i : Σ p : ℕ, FOFormula (p+2)) :
    FirstOrderFunction (fun w : Fin 1 → N ↦ skolemAt hN j i (w 0)) := by
  let fs : Fin (i.1+1) → (Fin 1 → N) → N :=
    Fin.snoc (fun k w ↦ packedParameters (w 0) k) (fun _ ↦ j)
  have hf : ∀ k, FirstOrderFunction (fs k) := by
    intro k
    cases k using Fin.lastCases with
    | last => simpa only [fs, Fin.snoc_last] using FirstOrderFunction.const (q := 1) j
    | cast k => simpa only [fs, Fin.snoc_castSucc] using FirstOrderFunction.of_delta0
                  (Delta0Function.packedParameter hN.isSigma0 (Delta0Function.var (0 : Fin 1)) k)
  apply ((leastSkolem_definable hN i.2).comp fs hf).congr
  intro w
  apply congrArg (leastSkolem hN i.2)
  funext k
  cases k using Fin.lastCases <;> simp [fs]

private theorem map_packed {e : M → N} (he : IsSigmaElementary 0 e)
    (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅) {p : ℕ} (s : M) :
    packedParameters (e s) = e ∘ (packedParameters s : Fin p → M) := by
  funext i
  simp only [packedParameters, tupleDecode, Function.comp_apply, he.map_seqAt hM hN,
    he.map_mUnpair1 hM hN, he.map_mUnpair2 hM hN, he.map_natCast]

theorem generated_by_diagonal (hPA : ModelsFirstOrderPA M) (U : Ultrafilter M)
    (x : Carrier hPA U) :
    ∃ (i : Σ p : ℕ, FOFormula (p+2)) (s : M),
      skolemAt (modelsFirstOrderPA hPA U) (diagonal hPA U) i (embed hPA U s) = x := by
  obtain ⟨r, rfl⟩ := ofRep_surjective hPA U x
  obtain ⟨p, v, θ, hθ⟩ := r.eval_definable hPA
  obtain ⟨s, hs⟩ := exists_packedParameters hPA.isSigma0 v
  let e := embed hPA U
  let c := diagonal hPA U
  have hN : ModelsFirstOrderPA (Carrier hPA U) := modelsFirstOrderPA hPA U
  have he0 : IsSigmaElementary 0 e := IsFirstOrderElementary.sigma (embed_elementary hPA U) 0
  have packed : (packedParameters (e s) : Fin p → _) = e ∘ v := by
    rw [map_packed he0 hPA.isSigma0 hN.isSigma0, hs]
  have pointwise (t : Representative M) :
      FOHolds θ (Fin.snoc (Fin.snoc (e ∘ v) c) (ofRep hPA U t)) ↔
        ofRep hPA U r = ofRep hPA U t := by
    let reps : Fin (p+2) → Representative M :=
      Fin.snoc (Fin.snoc (Representative.constant ∘ v) Representative.diagonal) t
    have hvals : (ofRep hPA U ∘ reps) = Fin.snoc (Fin.snoc (e ∘ v) c) (ofRep hPA U t) := by
      simp only [reps, Fin.comp_snoc]
      rfl
    have hp (a : M) : (fun k ↦ (reps k).eval hPA a) =
        Fin.append v ![a, t.eval hPA a] := by
      change (fun q ↦ Representative.eval hPA q a) ∘ reps = _
      simp only [reps, Fin.comp_snoc, append_two]
      rfl
    rw [← hvals, ofRep_eq_iff]
    refine (hasLos hPA U θ reps).trans ?_
    apply Filter.eventually_congr
    exact Filter.Eventually.of_forall (fun a ↦ by
      rw [hp]
      exact hθ ![a, t.eval hPA a])
  refine ⟨⟨p,θ⟩, s, ?_⟩
  change leastSkolem hN θ (Fin.snoc (packedParameters (e s)) c) = ofRep hPA U r
  rw [packed]
  have realized := (pointwise r).mpr rfl
  have hleast := (leastSkolem_spec hN θ (Fin.snoc (e ∘ v) c) ⟨_, realized⟩).1
  obtain ⟨t, ht⟩ := ofRep_surjective hPA U (leastSkolem hN θ (Fin.snoc (e ∘ v) c))
  rw [← ht] at hleast ⊢
  exact ((pointwise t).mp hleast).symm

theorem exists_coded_interval_extension (hPA : ModelsFirstOrderPA M)
    (v : ℕ → M) (cofinal : ∀ a, ∃ k, a < v k) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (hN : ModelsFirstOrderPA N) (e : M → N) (j : N),
        IsFirstOrderElementary e ∧ (∀ (a : M) (y : N), y ≤ e a → ∃ b, e b = y) ∧
        (∀ a, e a < j) ∧ Cardinal.mk N = Cardinal.mk M ∧
        (∀ y : N, ∃ i s, skolemAt hN j i (e s) = y) ∧ Nonempty (CodedCover e j) := by
  classical
  obtain ⟨U, hu, complete⟩ := CofinalEndExtension.exists_cofinal_complete hPA v cofinal
  let N : Type u := Carrier hPA U
  have hN : ModelsFirstOrderPA (Carrier hPA U) := modelsFirstOrderPA hPA U
  let e := embed hPA U
  let j := diagonal hPA U
  have he : IsFirstOrderElementary e := embed_elementary hPA U
  have above : ∀ a, e a < j := diagonal_above_constants hPA U hu
  obtain ⟨idx, onto⟩ := exists_surjective_nat (Σ p : ℕ, FOFormula (p+2))
  have gen (y : N) : ∃ i s, skolemAt hN j (idx i) (e s) = y := by
    obtain ⟨t,s,hs⟩ := generated_by_diagonal hPA U y
    obtain ⟨i, rfl⟩ := onto t
    exact ⟨i, s, hs⟩
  have card : Cardinal.mk N = Cardinal.mk M := by
    let f (b : ℕ × M) := skolemAt hN j (idx b.1) (e b.2)
    have hf : Function.Surjective f := fun y ↦ by
      obtain ⟨i,s,hs⟩ := gen y
      exact ⟨⟨i,s⟩, hs⟩
    apply le_antisymm _ (Cardinal.mk_le_of_injective he.injective)
    simpa using Cardinal.mk_le_of_surjective hf
  exact ⟨N, inferInstance, hN, e, j, he, embed_initial hPA U
    (fun r ↦ complete (r.eval hPA) (r.eval_definable hPA)), above, card,
    generated_by_diagonal hPA U, coded_cover_of_skolem_presentation he hN j above
      (fun i ↦ skolemAt hN j (idx i)) (fun i ↦ skolemAt_definable hN j (idx i))
      (fun x _ ↦ gen x) ⟨v, cofinal⟩⟩

end Pigeonhole_Principle.CodedIntervalExtension
