module

public import Pigeonhole_Principle.ComparisonPredicates
public import Pigeonhole_Principle.PartitionPairCoding
public import Pigeonhole_Principle.WitnessRanks
public import Pigeonhole_Principle.WitnessSystemCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

namespace WitnessSystem

variable {n : ℕ} {M : Type*} [ExpArith M]

def Cutoff (S : WitnessSystem n M) (B u v : M) : Prop :=
  ComparisonFormula.RawCutoff S.formula S.values B u v

theorem cutoff_iff (S : WitnessSystem n M) (B u v : M) :
    S.Cutoff B u v ↔ u = v ∨ ¬ ∃ z < B, S.Rel (unorderedPair u v) z := Iff.rfl

theorem cutoff_refl (S : WitnessSystem n M) (B u : M) : S.Cutoff B u u := Or.inl rfl

theorem cutoff_symm (S : WitnessSystem n M) (B : M) {u v : M}
    (h : S.Cutoff B u v) : S.Cutoff B v u := by
  rw [S.cutoff_iff] at h ⊢
  simpa only [unorderedPair_comm v u, eq_comm] using h

theorem cutoff_mono (S : WitnessSystem n M) {B C u v : M}
    (hBC : B ≤ C) (h : S.Cutoff C u v) : S.Cutoff B u v := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (fun ⟨z, hz, hr⟩ ↦ h ⟨z, hz.trans_le hBC, hr⟩)

theorem not_cutoff_iff (S : WitnessSystem n M) (B u v : M) :
    ¬ S.Cutoff B u v ↔ u ≠ v ∧ ∃ z < B, S.Rel (unorderedPair u v) z := by
  rw [S.cutoff_iff]
  simp only [not_or, not_not]

theorem sigma_cutoff (S : WitnessSystem n M) (hI : ModelsFirstOrderISigma n M) :
    SigmaDefinable n (fun w : Fin 3 → M ↦ S.Cutoff (w 0) (w 1) (w 2)) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hR : PiDefinable n (fun w : Fin 4 → M ↦
      S.Rel (unorderedPair (w 1) (w 2)) (w 3)) :=
    S.pi_relation.comp ![(fun w : Fin 4 → M ↦ unorderedPair (w 1) (w 2)), (fun w ↦ w 3)]
      (by intro j; fin_cases j
          · exact Delta0Function.unorderedPair hI0 (.var 1) (.var 2)
          · exact .var 3)
  have hE : PiDefinable n (fun w : Fin 3 → M ↦
      ∃ z < w 0, S.Rel (unorderedPair (w 1) (w 2)) z) :=
    (hR.bounded_ex hI (.var 0)).congr (fun _ ↦ Iff.rfl)
  exact (hE.not.or_delta0 ((Delta0Function.var 1).eq (.var 2))).congr
    (fun w ↦ (or_comm).trans (S.cutoff_iff (w 0) (w 1) (w 2)).symm)

end WitnessSystem

structure PartitionSystem (n : ℕ) (M : Type*) [ExpArith M] where
  system : WitnessSystem n M
  size : M
  two_le_size : 2 ≤ size
  domain_iff : ∀ x : M, system.Mem x ↔
    ∃ u v : M, u < v ∧ v < size ∧ mPair u v = x
  cutoff_trans : ∀ (B : M) {u v w : M}, u < size → v < size → w < size →
    system.Cutoff B u v → system.Cutoff B v w → system.Cutoff B u w

namespace PartitionSystem

variable {n : ℕ} {M : Type*} [ExpArith M]
variable (P : PartitionSystem n M)

abbrev Cutoff (B u v : M) : Prop := P.system.Cutoff B u v

abbrev Total : Prop := P.system.Total

theorem cutoff_refl (B u : M) : P.Cutoff B u u := P.system.cutoff_refl B u

theorem cutoff_symm (B : M) {u v : M} (h : P.Cutoff B u v) : P.Cutoff B v u :=
  P.system.cutoff_symm B h

theorem cutoff_mono {B C u v : M} (hBC : B ≤ C)
    (h : P.Cutoff C u v) : P.Cutoff B u v := P.system.cutoff_mono hBC h

theorem unorderedPair_mem {u v : M} (hu : u < P.size) (hv : v < P.size) (hne : u ≠ v) :
    P.system.Mem (unorderedPair u v) := by
  apply (P.domain_iff _).mpr
  exact ⟨min u v, max u v, min_lt_max.mpr hne, max_lt hu hv, rfl⟩

theorem exists_pair_witness (hT : P.Total) {u v : M}
    (hu : u < P.size) (hv : v < P.size) (hne : u ≠ v) :
    ∃ z : M, P.system.Rel (unorderedPair u v) z :=
  hT _ (P.unorderedPair_mem hu hv hne)

theorem exists_classMin (hI : ModelsFirstOrderISigma n M) (B : M) {x : M}
    (hx : x < P.size) :
    ∃ a : M, a < P.size ∧ P.Cutoff B a x ∧
      ∀ b < P.size, P.Cutoff B b x → a ≤ b := by
  have hcut : SigmaDefinable n (fun w : Fin 1 → M ↦ P.Cutoff B (w 0) x) :=
    (P.system.sigma_cutoff hI).comp
      ![(fun _ : Fin 1 → M ↦ B), (fun w ↦ w 0), (fun _ ↦ x)]
      (by intro j; fin_cases j
          · exact .const B
          · exact .var 0
          · exact .const x)
  have hpred : SigmaDefinable n (fun w : Fin 1 → M ↦
      w 0 < P.size ∧ P.Cutoff B (w 0) x) :=
    (hcut.and_delta0 ((Delta0Function.var 0).lt (.const P.size))).congr
      (fun _ ↦ and_comm)
  obtain ⟨a, ⟨ha, hax⟩, hleast⟩ := hpred.exists_least hI ⟨x, hx, P.cutoff_refl B x⟩
  exact ⟨a, ha, hax, fun b hb hbx ↦ le_of_not_gt (fun hba ↦ hleast b hba ⟨hb, hbx⟩)⟩

noncomputable def classMin (hI : ModelsFirstOrderISigma n M) (B x : M) : M := by
  classical
  exact if hx : x < P.size then Classical.choose (P.exists_classMin hI B hx) else 0

theorem classMin_spec (hI : ModelsFirstOrderISigma n M) (B : M) {x : M}
    (hx : x < P.size) :
    P.classMin hI B x < P.size ∧ P.Cutoff B (P.classMin hI B x) x ∧
      ∀ b < P.size, P.Cutoff B b x → P.classMin hI B x ≤ b := by
  unfold classMin
  rw [dite_eq_left hx]
  exact Classical.choose_spec (P.exists_classMin hI B hx)

theorem classMin_le (hI : ModelsFirstOrderISigma n M) (B : M) {x : M}
    (hx : x < P.size) : P.classMin hI B x ≤ x :=
  (P.classMin_spec hI B hx).2.2 x hx (P.cutoff_refl B x)

theorem classMin_eq_iff (hI : ModelsFirstOrderISigma n M) (B : M) {x y : M}
    (hx : x < P.size) (hy : y < P.size) :
    P.classMin hI B x = P.classMin hI B y ↔ P.Cutoff B x y := by
  obtain ⟨hax, haxx, hxmin⟩ := P.classMin_spec hI B hx
  obtain ⟨hay, hayy, hymin⟩ := P.classMin_spec hI B hy
  constructor
  · intro heq
    have haxy : P.Cutoff B (P.classMin hI B x) y := heq ▸ hayy
    exact P.cutoff_trans B hx hax hy (P.cutoff_symm B haxx) haxy
  · intro hxy
    exact le_antisymm
      (hxmin _ hay (P.cutoff_trans B hay hy hx hayy (P.cutoff_symm B hxy)))
      (hymin _ hax (P.cutoff_trans B hax hx hy haxx hxy))

theorem lambda_iff (hI : ModelsFirstOrderISigma n M) (B : M) {x y : M}
    (hx : x < P.size) (hy : y < P.size) :
    ComparisonFormula.RawLambda P.system.formula P.system.values P.size x y B ↔
      P.classMin hI B x < P.classMin hI B y := by
  obtain ⟨hax, haxx, hxmin⟩ := P.classMin_spec hI B hx
  obtain ⟨hay, hayy, hymin⟩ := P.classMin_spec hI B hy
  constructor
  · rintro ⟨a, ha, hax', hlt⟩
    exact lt_of_le_of_lt (hxmin a ha hax') (hlt _ hay hayy)
  · intro hlt
    exact ⟨_, hax, haxx, fun b hb hby ↦ lt_of_lt_of_le hlt (hymin b hb hby)⟩

noncomputable def split (hI : ModelsFirstOrderISigma n M) (x y : M) : M :=
  leastRelWitness hI P.system.pi_relation (unorderedPair x y) + 1

theorem split_symm (hI : ModelsFirstOrderISigma n M) (x y : M) :
    P.split hI x y = P.split hI y x := by
  simp only [split, unorderedPair_comm x y]

theorem cutoff_iff_lt_split (hI : ModelsFirstOrderISigma n M) (hT : P.Total)
    (B : M) {x y : M} (hx : x < P.size) (hy : y < P.size) (hne : x ≠ y) :
    P.Cutoff B x y ↔ B < P.split hI x y := by
  have hex := P.exists_pair_witness hT hx hy hne
  have hw := leastRelWitness_spec hI P.system.pi_relation hex
  have hbelow : (∃ z < B, P.system.Rel (unorderedPair x y) z) ↔
      leastRelWitness hI P.system.pi_relation (unorderedPair x y) < B := by
    constructor
    · rintro ⟨z, hz, hr⟩
      exact lt_of_le_of_lt (leastRelWitness_le hI P.system.pi_relation hr) hz
    · intro hz
      exact ⟨_, hz, hw.1⟩
  change (x = y ∨ ¬ ∃ z < B, P.system.Rel (unorderedPair x y) z) ↔ _
  rw [hbelow]
  simp only [hne, false_or, not_lt, split, lt_add_one_iff]

end PartitionSystem

end Pigeonhole_Principle
