module

/-
Portions adapted from google-deepmind/formal-papers (PaperLib),
PaperLib/Logic/ReverseMathematics/ElementaryCut.lean,
revision 91adefe6461210c45db016e24d90cbff62062886.
Local adaptation: the bounded-formula transfer proof uses Skolem witnesses
for definable hulls in place of the downward closure of `ElemCut`.
The adapted portions are licensed under Apache-2.0; see vendor/PaperLib/LICENSE
and THIRD_PARTY_NOTICES.md for the license and declaration-level provenance.
-/

public import Pigeonhole_Principle.DefinableHullArithmetic
public import Pigeonhole_Principle.ElementaryEmbeddings
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Pigeonhole_Principle

universe u

namespace DefinableHull

variable {n : ℕ} {M : Type u} [ExpArith M]
    (S : SkolemPresentation n M) (hI0 : ModelsISigma 0 M ∅) (a : M)

theorem witness {m : ℕ} (φ : FOFormula (m + 1)) (hφ : φ.IsSigma (n + 1))
    (v : Fin m → DefinableHull S hI0 a)
    (hex : ∃ y : M, FOHolds φ (Fin.snoc (val S hI0 a ∘ v) y)) :
    ∃ y : DefinableHull S hI0 a,
      FOHolds φ (Fin.snoc (val S hI0 a ∘ v) (val S hI0 a y)) := by
  obtain ⟨y, hy, hφy⟩ := S.witness hI0 (val S hI0 a ∘ v) (fun j ↦ (v j).2) φ hφ hex
  exact ⟨⟨y, hy⟩, hφy⟩

private theorem holds_isSigma0_iff_aux {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma0) (hk : k = 0) (v : Fin m → DefinableHull S hI0 a) :
    φ.Holds v (hk ▸ Fin.elim0) ↔ φ.Holds (val S hI0 a ∘ v) (hk ▸ Fin.elim0) := by
  classical
  induction hφ with
  | falsum => exact Iff.rfl
  | eq _ _ => simp only [L2Formula.holds_eq, ← eval_val]; exact Subtype.ext_iff
  | le _ _ => simp only [L2Formula.holds_le, ← eval_val, val_le_iff]
  | mem j _ => exact Fin.elim0 (hk ▸ j)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hk v) (ih₂ hk v)
  | @bdAllLe m k b φ hφ ih =>
    cases hk
    simp only [L2Formula.holds_bdAllLe, ← eval_val]
    constructor
    · intro h y hy
      by_contra hn
      let χ : FOFormula (m + 1) := (L2Formula.le (.var (Fin.last m)) b.lift).and φ.not
      have hχ : χ.IsSigma (n + 1) := .of_isSigma0 ((L2Formula.IsSigma0.le _ _).and hφ.not)
      obtain ⟨z, hz⟩ := witness S hI0 a χ hχ v
        ⟨y, by simpa [χ, ← eval_val, emptySetAssignment] using And.intro hy hn⟩
      have hz' : val S hI0 a z ≤ val S hI0 a (b.eval v) ∧
          ¬ φ.Holds (Fin.snoc (val S hI0 a ∘ v) (val S hI0 a z)) Fin.elim0 := by
        simpa [χ, ← eval_val, emptySetAssignment] using hz
      apply hz'.2
      simpa only [Fin.comp_snoc] using (ih rfl (Fin.snoc v z)).mp (h z hz'.1)
    · intro h y hy
      have h' := h (val S hI0 a y) hy
      rw [← Fin.comp_snoc] at h'
      exact (ih rfl (Fin.snoc v y)).mpr h'
  | @bdExLe m k b φ hφ ih =>
    cases hk
    simp only [L2Formula.holds_bdExLe, ← eval_val]
    constructor
    · rintro ⟨y, hy, hφy⟩
      refine ⟨val S hI0 a y, hy, ?_⟩
      simpa only [Fin.comp_snoc] using (ih rfl (Fin.snoc v y)).mp hφy
    · rintro ⟨y, hy, hφy⟩
      let χ : FOFormula (m + 1) := (L2Formula.le (.var (Fin.last m)) b.lift).and φ
      have hχ : χ.IsSigma (n + 1) := .of_isSigma0 ((L2Formula.IsSigma0.le _ _).and hφ)
      obtain ⟨z, hz⟩ := witness S hI0 a χ hχ v
        ⟨y, by simpa [χ, ← eval_val, emptySetAssignment] using And.intro hy hφy⟩
      have hz' : val S hI0 a z ≤ val S hI0 a (b.eval v) ∧
          φ.Holds (Fin.snoc (val S hI0 a ∘ v) (val S hI0 a z)) Fin.elim0 := by
        simpa [χ, ← eval_val, emptySetAssignment] using hz
      refine ⟨z, hz'.1, (ih rfl (Fin.snoc v z)).mpr ?_⟩
      simpa only [Fin.comp_snoc] using hz'.2

theorem val_isSigmaElementary_zero : IsSigmaElementary 0 (val S hI0 a) := by
  intro m φ hφ v
  exact holds_isSigma0_iff_aux S hI0 a hφ rfl v

private theorem holds_sigma_succ_iff {r : ℕ} (hr : r + 1 ≤ n + 1)
    (he : IsSigmaElementary r (val S hI0 a))
    {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma (r + 1)) (hk : k = 0)
    (v : Fin m → DefinableHull S hI0 a) :
    φ.Holds v (hk ▸ Fin.elim0) ↔ φ.Holds (val S hI0 a ∘ v) (hk ▸ Fin.elim0) := by
  induction hφ with
  | base hφ =>
    cases hk
    exact he.pi hφ v
  | @ex m k φ hφ ih =>
    cases hk
    simp only [L2Formula.holds_ex]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨val S hI0 a y, ?_⟩
      simpa only [Fin.comp_snoc] using (ih rfl (Fin.snoc v y)).mp hy
    · intro h
      obtain ⟨y, hy⟩ := witness S hI0 a φ (isSigma_mono hr hφ) v h
      refine ⟨y, (ih rfl (Fin.snoc v y)).mpr ?_⟩
      simpa only [Fin.comp_snoc, FOHolds, emptySetAssignment] using hy

theorem val_isSigmaElementary_level {r : ℕ} (hr : r ≤ n + 1) :
    IsSigmaElementary r (val S hI0 a) := by
  induction r with
  | zero => exact val_isSigmaElementary_zero S hI0 a
  | succ r ih =>
    have he : IsSigmaElementary r (val S hI0 a) := ih ((Nat.le_succ r).trans hr)
    intro m φ hφ v
    exact holds_sigma_succ_iff S hI0 a hr he hφ rfl v

theorem val_isSigmaElementary : IsSigmaElementary (n + 1) (val S hI0 a) :=
  val_isSigmaElementary_level S hI0 a le_rfl

theorem modelsFirstOrderISigma (hI : ModelsFirstOrderISigma n M) :
    ModelsFirstOrderISigma n (DefinableHull S hI0 a) := by
  classical
  intro p φ hφ v hzero hstep x
  let e := val S hI0 a
  have he : IsSigmaElementary (n + 1) e := val_isSigmaElementary S hI0 a
  have hφtrans (y : DefinableHull S hI0 a) :
      FOHolds φ (Fin.snoc v y) ↔ FOHolds φ (Fin.snoc (e ∘ v) (e y)) := by
    simpa only [Fin.comp_snoc] using he.sigma_of_le (Nat.le_succ n) hφ (Fin.snoc v y)
  have hzero' : FOHolds φ (Fin.snoc (e ∘ v) 0) := (hφtrans 0).mp hzero
  by_contra hnot
  have hnot' : ¬ FOHolds φ (Fin.snoc (e ∘ v) (e x)) := fun hx ↦ hnot ((hφtrans x).mpr hx)
  have hex : ∃ y : M, FOHolds φ (Fin.snoc (e ∘ v) y) ∧
      ¬ FOHolds φ (Fin.snoc (e ∘ v) (y + 1)) := by
    by_contra hn
    have hstep' : ∀ y : M, FOHolds φ (Fin.snoc (e ∘ v) y) →
        FOHolds φ (Fin.snoc (e ∘ v) (y + 1)) := by
      intro y hy
      by_contra hy'
      exact hn ⟨y, hy, hy'⟩
    exact hnot' (hI φ hφ (e ∘ v) hzero' hstep' (e x))
  obtain ⟨ψ, hψ, hψiff⟩ := L2Formula.exists_isPi_iff_not_of_isSigma.{u} hφ
  let σ : Fin (p + 1) → L2Term (p + 1) :=
    Fin.snoc (fun j ↦ .var j.castSucc) (.add (.var (Fin.last p)) .one)
  obtain ⟨χ, hχ, hχiff⟩ := exists_isSigma_and.{u} (isSigma_mono (Nat.le_succ n) hφ)
    (L2Formula.IsSigma.of_isPi (hψ.substVars σ))
  have htransition (y : M) : FOHolds χ (Fin.snoc (e ∘ v) y) ↔
      FOHolds φ (Fin.snoc (e ∘ v) y) ∧ ¬ FOHolds φ (Fin.snoc (e ∘ v) (y + 1)) := by
    rw [FOHolds, hχiff M, L2Formula.holds_substVars, hψiff M]
    have hv : (fun i ↦ (σ i).eval (Fin.snoc (e ∘ v) y)) = Fin.snoc (e ∘ v) (y + 1) := by
      ext i
      cases i using Fin.lastCases <;> simp [σ]
    rw [hv]
  obtain ⟨y, hy⟩ := witness S hI0 a χ hχ v (by
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, (htransition y).mpr hy⟩)
  obtain ⟨hgood, hbad⟩ := (htransition (e y)).mp hy
  exact hbad ((hφtrans (y + 1)).mp (hstep y ((hφtrans y).mpr hgood)))

theorem modelsISigma_zero (hI : ModelsFirstOrderISigma n M) :
    ModelsISigma 0 (DefinableHull S hI0 a) ∅ :=
  (modelsFirstOrderISigma_iff 0 _).mp
    (ModelsFirstOrderISigma.zero (modelsFirstOrderISigma S hI0 a hI))

private theorem val_vec3 (x y z : DefinableHull S hI0 a) :
    val S hI0 a ∘ ![x, y, z] = ![val S hI0 a x, val S hI0 a y, val S hI0 a z] := by
  ext i
  fin_cases i <;> rfl

theorem indexed_graph (x : DefinableHull S hI0 a) :
    FOHolds S.graph ![parameter S hI0 a, (standardIndex S hI0 a x : DefinableHull S hI0 a), x] := by
  have he : IsSigmaElementary (n + 1) (val S hI0 a) := val_isSigmaElementary S hI0 a
  apply (he.sigma S.graph_sigma _).mpr
  rw [val_vec3, val_parameter, val_natCast]
  exact standardIndex_spec S hI0 a x

theorem standard_coverage : ∀ x : DefinableHull S hI0 a, ∃ e : ℕ,
    FOHolds S.graph ![parameter S hI0 a, (e : DefinableHull S hI0 a), x] :=
  fun x ↦ ⟨standardIndex S hI0 a x, indexed_graph S hI0 a x⟩

theorem graph_functional (d i x y : DefinableHull S hI0 a)
    (hx : FOHolds S.graph ![d, i, x]) (hy : FOHolds S.graph ![d, i, y]) : x = y := by
  apply Subtype.ext
  have he : IsSigmaElementary (n + 1) (val S hI0 a) := val_isSigmaElementary S hI0 a
  have hx' := (he.sigma S.graph_sigma ![d, i, x]).mp hx
  have hy' := (he.sigma S.graph_sigma ![d, i, y]).mp hy
  rw [val_vec3] at hx' hy'
  exact S.functional d.1 i.1 x.1 y.1 hx' hy'

end DefinableHull

end Pigeonhole_Principle
