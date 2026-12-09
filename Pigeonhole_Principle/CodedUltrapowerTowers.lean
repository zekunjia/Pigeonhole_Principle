module

public import Pigeonhole_Principle.CodedUltrapowerPullback
public import Pigeonhole_Principle.CountableChainSteps

@[expose] public section

noncomputable section

namespace Pigeonhole_Principle.CodedUltrapower

universe u

variable {M : Type u} [ExpArith M]

structure CoherentTower (M : Type u) [ExpArith M] where
  bound : ℕ → M
  projection : ∀ t, IndexProjection (bound t) (bound (t + 1))
  ultrafilter : ∀ t, Ultrafilter {i : M // i < bound t}
  compatible : ∀ t, (projection t).sourceUltrafilter (ultrafilter (t + 1)) = ultrafilter t

namespace CoherentTower

variable (T : CoherentTower M) (hI0 : ModelsISigma 0 M ∅)

abbrev Stage (t : ℕ) : Type u := Carrier (T.bound t) (T.ultrafilter t) hI0

variable {n : ℕ} (hM : ModelsFirstOrderISigma n M)

def step (t : ℕ) : T.Stage hI0 t → T.Stage hI0 (t + 1) :=
  ((T.projection t).exists_elementary_pullback (T.ultrafilter (t + 1)) hI0 hM
    (T.ultrafilter t) (T.compatible t)).choose

theorem step_elementary (t : ℕ) : IsSigmaElementary (n + 1) (T.step hI0 hM t) :=
  ((T.projection t).exists_elementary_pullback (T.ultrafilter (t + 1)) hI0 hM
    (T.ultrafilter t) (T.compatible t)).choose_spec.1

theorem step_cofinal (t : ℕ) : IsCofinalMap (T.step hI0 hM t) :=
  ((T.projection t).exists_elementary_pullback (T.ultrafilter (t + 1)) hI0 hM
    (T.ultrafilter t) (T.compatible t)).choose_spec.2.1

theorem step_embed (t : ℕ) (x : M) :
    T.step hI0 hM t (embed (T.bound t) (T.ultrafilter t) hI0 x) =
      embed (T.bound (t + 1)) (T.ultrafilter (t + 1)) hI0 x :=
  ((T.projection t).exists_elementary_pullback (T.ultrafilter (t + 1)) hI0 hM
    (T.ultrafilter t) (T.compatible t)).choose_spec.2.2.1 x

theorem step_row (t : ℕ) {f : (Fin 1 → M) → M} (hf : Delta0Function f) :
    T.step hI0 hM t (ofDefinable (T.bound t) (T.ultrafilter t) hI0 hf) =
      ofDefinable (T.bound (t + 1)) (T.ultrafilter (t + 1)) hI0
        ((T.projection t).compose_definable hf) :=
  ((T.projection t).exists_elementary_pullback (T.ultrafilter (t + 1)) hI0 hM
    (T.ultrafilter t) (T.compatible t)).choose_spec.2.2.2 f hf

def chain : ArithmeticChain.{u} (n + 1) :=
  ArithmeticChain.ofSequence (T.Stage hI0) (T.step hI0 hM) (T.step_elementary hI0 hM)

theorem transition_cofinal (i j : ℕ) (hij : i ≤ j) :
    IsCofinalMap ((T.chain hI0 hM).transition i j hij) :=
  ArithmeticChain.sequenceTransition_cofinal (T.Stage hI0) (T.step hI0 hM)
    (T.step_elementary hI0 hM) (T.step_cofinal hI0 hM) i j hij

theorem transition_next (t : ℕ) :
    (T.chain hI0 hM).transition t (t + 1) (Nat.le_succ t) = T.step hI0 hM t := by
  funext x
  have hs := congrFun (ArithmeticChain.sequenceTransition_succ
    (T.Stage hI0) (T.step hI0 hM) t t le_rfl) x
  have hz := ArithmeticChain.sequenceTransition_self (T.Stage hI0) (T.step hI0 hM) t x
  exact hs.trans (congrArg (T.step hI0 hM t) hz)

theorem limit_induction : ModelsFirstOrderISigma n (T.chain hI0 hM).Limit :=
  (T.chain hI0 hM).limit_modelsISigma (Nat.le_succ n)
    (fun t ↦ modelsFirstOrderISigma (T.bound t) (T.ultrafilter t) hI0 hM)

theorem inclusion_cofinal (t : ℕ) : IsCofinalMap ((T.chain hI0 hM).of t) :=
  (T.chain hI0 hM).of_cofinal (T.transition_cofinal hI0 hM) t

def original : M → (T.chain hI0 hM).Limit :=
  (T.chain hI0 hM).of 0 ∘ embed (T.bound 0) (T.ultrafilter 0) hI0

theorem original_elementary : IsSigmaElementary (n + 1) (T.original hI0 hM) :=
  IsSigmaElementary.comp ((T.chain hI0 hM).of_elementary 0)
    (embed_isSigmaElementary (T.bound 0) (T.ultrafilter 0) hI0 hM)

theorem original_cofinal : IsCofinalMap (T.original hI0 hM) := by
  apply IsCofinalMap.comp (e := embed (T.bound 0) (T.ultrafilter 0) hI0)
    (f := (T.chain hI0 hM).of 0) ?_ (T.inclusion_cofinal hI0 hM 0)
    (IsSigmaElementary.strictMono ((T.chain hI0 hM).of_elementary 0)).monotone
  intro x
  obtain ⟨a, ha⟩ := cofinal (T.bound 0) (T.ultrafilter 0) hI0 x
  exact ⟨a, ha.le⟩

theorem original_eq_stage (t : ℕ) (x : M) :
    T.original hI0 hM x =
      (T.chain hI0 hM).of t (embed (T.bound t) (T.ultrafilter t) hI0 x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    calc
      T.original hI0 hM x =
          (T.chain hI0 hM).of t (embed (T.bound t) (T.ultrafilter t) hI0 x) := ih
      _ = (T.chain hI0 hM).of (t + 1) ((T.chain hI0 hM).transition t (t + 1)
          (Nat.le_succ t) (embed (T.bound t) (T.ultrafilter t) hI0 x)) :=
        ((T.chain hI0 hM).of_transition t (t + 1) (Nat.le_succ t)
          (embed (T.bound t) (T.ultrafilter t) hI0 x)).symm
      _ = (T.chain hI0 hM).of (t + 1)
          (embed (T.bound (t + 1)) (T.ultrafilter (t + 1)) hI0 x) :=
        congrArg ((T.chain hI0 hM).of (t + 1))
          ((congrFun (T.transition_next hI0 hM t)
            (embed (T.bound t) (T.ultrafilter t) hI0 x)).trans (T.step_embed hI0 hM t x))

theorem original_cofinal_sequence (y : ℕ → M)
    (hy : ∀ a : M, ∃ t, a ≤ y t) :
    ∀ x : (T.chain hI0 hM).Limit, ∃ t, x ≤ T.original hI0 hM (y t) := by
  intro x
  obtain ⟨a, ha⟩ := T.original_cofinal hI0 hM x
  obtain ⟨t, ht⟩ := hy a
  exact ⟨t, ha.trans ((IsSigmaElementary.strictMono
    (T.original_elementary hI0 hM)).monotone ht)⟩

instance [Countable M] : Countable (T.chain hI0 hM).Limit := by
  let : ∀ t, Countable ((T.chain hI0 hM).Model t) := fun t ↦
    inferInstanceAs (Countable (T.Stage hI0 t))
  infer_instance

end CoherentTower

end Pigeonhole_Principle.CodedUltrapower
