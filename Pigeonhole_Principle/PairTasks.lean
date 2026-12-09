module

public import Pigeonhole_Principle.RobustPairExtension
public import Pigeonhole_Principle.ResolvedPairTransfer
public import Pigeonhole_Principle.PreservationTasks

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

structure PairTask (n : ℕ) (A M : Type u) where
  parameters : ℕ
  matrix : FOFormula (parameters + 4)
  isPi : matrix.IsPi n
  values : Fin parameters → M
  colors : M
  size : A

namespace PairTask

variable {n : ℕ} {A M N P : Type u} [ExpArith A] [ExpArith M]
  [ExpArith N] [ExpArith P]

instance [Countable A] [Countable M] : Countable (PairTask n A M) := by
  let f : PairTask n A M → Σ p : ℕ, FOFormula (p + 4) × (Fin p → M) × M × A :=
    fun T ↦ ⟨T.parameters, T.matrix, T.values, T.colors, T.size⟩
  refine Function.Injective.countable (f := f) ?_
  intro S T h
  cases S
  cases T
  cases h
  rfl

instance : Nonempty (PairTask n A M) :=
  ⟨⟨0, .falsum, .of_isSigma0 .falsum, Fin.elim0, 1, 2⟩⟩

noncomputable def enumeration [Countable A] [Countable M] : ℕ → PairTask n A M :=
  (exists_surjective_nat (PairTask n A M)).choose

theorem enumeration_surjective [Countable A] [Countable M] :
    Function.Surjective (enumeration (n := n) (A := A) (M := M)) :=
  (exists_surjective_nat (PairTask n A M)).choose_spec

def map (T : PairTask n A M) (e : M → N) : PairTask n A N where
  parameters := T.parameters
  matrix := T.matrix
  isPi := T.isPi
  values := e ∘ T.values
  colors := e T.colors
  size := T.size

omit [ExpArith A] [ExpArith M] [ExpArith N] [ExpArith P] in
theorem map_comp (T : PairTask n A M) (e : M → N) (f : N → P) :
    (T.map e).map f = T.map (f ∘ e) := by cases T; rfl

omit [ExpArith A] [ExpArith M] in
theorem map_id (T : PairTask n A M) : T.map id = T := by cases T; rfl

def Good (hA1 : ModelsFirstOrderISigma 1 A) (e : A → M) (β : A)
    (T : PairTask n A M) : Prop :=
  ∃ B H : M, H < exp2 (e (towerM hA1 β T.size)) ∧
    e (towerM hA1 3 T.size) ≤ cardMask (e (towerM hA1 β T.size)) H ∧
      PairClique (e (towerM hA1 β T.size)) H
        (ResolvedPairAt T.matrix T.values T.colors B)

def Killed (hA1 : ModelsFirstOrderISigma 1 A) (e : A → M) (β : A)
    (T : PairTask n A M) : Prop :=
  ∃ a b : M, a < b ∧ b < e (towerM hA1 β T.size) ∧
    ∀ i < T.colors, ∀ z, ¬ PairWitness T.matrix T.values a b i z

def Handled (hA1 : ModelsFirstOrderISigma 1 A) (e : A → M) (β : A)
    (T : PairTask n A M) : Prop := T.Good hA1 e β ∨ T.Killed hA1 e β

theorem good_map (hA1 : ModelsFirstOrderISigma 1 A) {e : A → M} {f : M → N}
    (hf : IsSigmaElementary (n + 1) f)
    (hM : ModelsFirstOrderISigma n M) (hN : ModelsFirstOrderISigma n N)
    (β : A) (T : PairTask n A M) (h : T.Good hA1 e β) :
    (T.map f).Good hA1 (f ∘ e) β := by
  obtain ⟨B, H, hH, hcard, hclique⟩ := h
  have hM0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hM.zero
  have hN0 : ModelsISigma 0 N ∅ := (modelsFirstOrderISigma_iff 0 N).mp hN.zero
  refine ⟨f B, f H, ?_, ?_, ?_⟩
  · simpa only [map, Function.comp_apply, hf.map_exp2] using
      (hf.lt_iff H (exp2 (e (towerM hA1 β T.size)))).mp hH
  · simpa only [map, Function.comp_apply, hf.map_cardMask hM0 hN0] using
      (hf.le_iff _ _).mp hcard
  · exact (hf.resolvedPairClique_iff hM hN T.matrix T.isPi T.values T.colors B
      (e (towerM hA1 β T.size)) H).mp hclique

theorem killed_map (hA1 : ModelsFirstOrderISigma 1 A) {e : A → M} {f : M → N}
    (hf : IsSigmaElementary (n + 1) f) (β : A) (T : PairTask n A M)
    (h : T.Killed hA1 e β) : (T.map f).Killed hA1 (f ∘ e) β := by
  obtain ⟨a, b, hab, hb, hnone⟩ := h
  refine ⟨f a, f b, (hf.lt_iff a b).mp hab, (hf.lt_iff _ _).mp hb, ?_⟩
  have ht := hf.exists_lt_iff ((L2Formula.IsSigma.of_isPi T.isPi).ex)
    (Fin.append T.values ![a, b]) T.colors
  have henv : f ∘ Fin.append T.values ![a, b] =
      Fin.append (f ∘ T.values) ![f a, f b] := by
    ext j
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · simp only [Function.comp_apply, Fin.append_left]
    · simp only [Function.comp_apply, Fin.append_right]
      fin_cases j <;> rfl
  rw [henv] at ht
  have hvec {X : Type u} (w : Fin T.parameters → X) (a b i z : X) :
      Fin.snoc (Fin.snoc (Fin.append w ![a, b]) i) z = Fin.append w ![a, b, i, z] := by
    simp only [← Fin.append_snoc]
    congr 1
    ext j
    fin_cases j <;> rfl
  have hs : ¬ ∃ i < T.colors,
      FOHolds T.matrix.ex (Fin.snoc (Fin.append T.values ![a, b]) i) := by
    rintro ⟨i, hi, hh⟩
    obtain ⟨z, hz⟩ := (L2Formula.holds_ex _ _ _).mp hh
    apply hnone i hi z
    simpa only [PairWitness, FOHolds, hvec] using hz
  intro i hi z hz
  apply hs
  apply ht.mpr
  refine ⟨i, hi, ?_⟩
  apply (L2Formula.holds_ex _ _ _).mpr
  refine ⟨z, ?_⟩
  simpa only [PairWitness, map, FOHolds, hvec] using hz

theorem handled_map (hA1 : ModelsFirstOrderISigma 1 A) {e : A → M} {f : M → N}
    (hf : IsSigmaElementary (n + 1) f)
    (hM : ModelsFirstOrderISigma n M) (hN : ModelsFirstOrderISigma n N)
    (β : A) (T : PairTask n A M) (h : T.Handled hA1 e β) :
    (T.map f).Handled hA1 (f ∘ e) β :=
  h.elim (fun h ↦ Or.inl (T.good_map hA1 hf hM hN β h))
    (fun h ↦ Or.inr (T.killed_map hA1 hf β h))

theorem exists_handled_extension (hn : 1 ≤ n) [Countable A] [Countable M]
    (hA1 : ModelsFirstOrderISigma 1 A) (hM : ModelsFirstOrderISigma n M)
    (e : A → M) (he : IsSigmaElementary (n + 1) e)
    (δ β : A) (hβ : TowerBudget δ β) (T : PairTask n A M) :
    ∃ E : RobustPairExtension hn hM e δ, let _ : ExpArith E.Model := E.arith
      2 ≤ e T.size → (T.map E.embed).Handled hA1 (E.embed ∘ e) β := by
  classical
  by_cases h : 2 ≤ e T.size ∧ ¬ T.Good hA1 e β
  · have hno : ∀ B H : M, H < exp2 (e (towerM hA1 β T.size)) →
        e (towerM hA1 3 T.size) ≤ cardMask (e (towerM hA1 β T.size)) H →
        ¬ PairClique (e (towerM hA1 β T.size)) H
          (ResolvedPairAt T.matrix T.values T.colors B) := by
      intro B H hH hcard hclique
      exact h.2 ⟨B, H, hH, hcard, hclique⟩
    obtain ⟨E, hE⟩ := exists_robust_pair_extension hn hA1 hM e he δ β T.size hβ h.1
      T.matrix T.isPi T.values T.colors hno
    exact ⟨E, fun _ ↦ Or.inr hE⟩
  · refine ⟨RobustPairExtension.identity hn hM e δ, fun hx ↦ Or.inl ?_⟩
    have hg : T.Good hA1 e β := not_not.mp (fun hnot ↦ h ⟨hx, hnot⟩)
    simpa only [RobustPairExtension.identity, map_id, Function.id_comp] using hg

end PairTask

end Pigeonhole_Principle
