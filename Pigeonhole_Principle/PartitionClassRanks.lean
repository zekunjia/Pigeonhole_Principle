module

public import Pigeonhole_Principle.BitmaskFunction
public import Pigeonhole_Principle.RankSupport

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def ClassRepresentative (E : M → M → Prop) (x : M) : Prop :=
  ∀ y < x, ¬ E y x

def IsClassRepresentatives (s : M) (E : M → M → Prop) (A : M) : Prop :=
  A < exp2 s ∧ ∀ x < s, bitM A x = 1 ↔ ClassRepresentative E x

structure BoundedClassOrder (s : M) (E P : M → M → Prop) : Prop where
  refl : ∀ u < s, E u u
  symm : ∀ u < s, ∀ v < s, E u v → E v u
  trans : ∀ u < s, ∀ v < s, ∀ w < s, E u v → E v w → E u w
  irrefl : ∀ u < s, ¬ P u u
  lt_trans : ∀ u < s, ∀ v < s, ∀ w < s, P u v → P v w → P u w
  left_congr : ∀ u < s, ∀ v < s, ∀ w < s, E u v → (P u w ↔ P v w)
  right_congr : ∀ u < s, ∀ v < s, ∀ w < s, E v w → (P u v ↔ P u w)

theorem delta0_classRepresentative {E : M → M → Prop}
    (hE : Delta0Definable (fun v : Fin 2 → M ↦ E (v 0) (v 1))) :
    Delta0Definable (fun v : Fin 1 → M ↦ ClassRepresentative E (v 0)) := by
  exact ((hE.reindex ![1, 0]).not.bounded_all (.var 0)).congr (fun _ ↦ Iff.rfl)

theorem exists_class_representatives (hI0 : ModelsISigma 0 M ∅)
    (s : M) {E : M → M → Prop}
    (hE : Delta0Definable (fun v : Fin 2 → M ↦ E (v 0) (v 1))) :
    ∃ A : M, IsClassRepresentatives s E A :=
  (delta0_classRepresentative hE).exists_bitmask hI0 s

theorem exists_class_representative (hI0 : ModelsISigma 0 M ∅)
    {s : M} {E P : M → M → Prop} (hO : BoundedClassOrder s E P)
    (hE : Delta0Definable (fun v : Fin 2 → M ↦ E (v 0) (v 1)))
    {u : M} (hu : u < s) :
    ∃ r < s, ClassRepresentative E r ∧ E r u := by
  have hEu : Delta0Definable (fun v : Fin 1 → M ↦ E (v 0) u) :=
    hE.specialize_last u
  obtain ⟨r, hr, hmin⟩ := hEu.exists_least hI0 ⟨u, hO.refl u hu⟩
  have hru : r ≤ u := by
    by_contra hn
    exact hmin u (not_le.mp hn) (hO.refl u hu)
  have hrs : r < s := lt_of_le_of_lt hru hu
  refine ⟨r, hrs, ?_, hr⟩
  intro y hyr hyrE
  exact hmin y hyr (hO.trans y (lt_trans hyr hrs) r hrs u hu hyrE hr)

theorem exists_delta0_class_rank (hI0 : ModelsISigma 0 M ∅)
    {s : M} {E P : M → M → Prop} (hO : BoundedClassOrder s E P)
    (hE : Delta0Definable (fun v : Fin 2 → M ↦ E (v 0) (v 1)))
    (hP : Delta0Definable (fun v : Fin 2 → M ↦ P (v 0) (v 1)))
    {A : M} (hA : IsClassRepresentatives s E A) :
    ∃ π : M → M, Delta0Function (fun v : Fin 1 → M ↦ π (v 0)) ∧
      (∀ u < s, π u < cardMask s A) ∧
      (∀ u < s, ∀ v < s, E u v → π u = π v) ∧
      (∀ u < s, ∀ v < s, P u v → π u < π v) := by
  have hPred : Delta0Definable (fun v : Fin 2 → M ↦
      ClassRepresentative E (v 1) ∧ P (v 1) (v 0)) :=
    ((delta0_classRepresentative hE).reindex ![1]).and (hP.reindex ![1, 0])
  obtain ⟨f, hf, hfb, hfs⟩ := hPred.exists_bitmask_function hI0 s
  let π : M → M := fun u ↦ cardMask s (f ![u])
  have hπ : Delta0Function (fun v : Fin 1 → M ↦ π (v 0)) := by
    have heq : ∀ v : Fin 1 → M, ![v 0] = v := by
      intro v
      ext i
      fin_cases i
      rfl
    exact (Delta0Function.card hI0 (.const s) hf).congr (fun v ↦ by
      dsimp [π]
      rw [heq])
  have hbits (u x : M) (hx : x < s) :
      bitM (f ![u]) x = 1 ↔ ClassRepresentative E x ∧ P x u :=
    hfs ![u] x hx
  have hsub (u : M) : MaskSubset s (f ![u]) A := by
    intro x hx hbit
    exact (hA.2 x hx).mpr ((hbits u x hx).mp hbit).1
  have hzero {u r : M} (hu : u < s) (hr : r < s) (hru : E r u) :
      bitM (f ![u]) r = 0 := by
    rcases bitM_eq_zero_or_one hI0 (f ![u]) r with h0 | h1
    · exact h0
    · have hPu := ((hbits u r hr).mp h1).2
      exact (hO.irrefl u hu ((hO.left_congr r hr u hu u hu hru).mp hPu)).elim
  refine ⟨π, hπ, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨r, hr, hrep, hru⟩ := exists_class_representative hI0 hO hE hu
    exact cardMask_lt_of_proper_subset hI0 s (f ![u]) A (hfb ![u]) (hsub u)
      r hr ((hA.2 r hr).mpr hrep) (hzero hu hr hru)
  · intro u hu v hv huv
    apply cardMask_congr hI0 s
    intro x hx
    apply bitM_eq_of_one_iff hI0
    rw [hbits u x hx, hbits v x hx, hO.right_congr x hx u hu v hv huv]
  · intro u hu v hv huv
    obtain ⟨r, hr, hrep, hru⟩ := exists_class_representative hI0 hO hE hu
    apply cardMask_lt_of_proper_subset hI0 s (f ![u]) (f ![v]) (hfb ![u])
      (x := r) (hx := hr)
    · intro x hx hbit
      obtain ⟨hrepX, hxu⟩ := (hbits u x hx).mp hbit
      exact (hbits v x hx).mpr ⟨hrepX, hO.lt_trans x hx u hu v hv hxu huv⟩
    · exact (hbits v r hr).mpr
        ⟨hrep, (hO.left_congr r hr u hu v hv hru).mpr huv⟩
    · exact hzero hu hr hru

theorem exists_class_rank (hI0 : ModelsISigma 0 M ∅)
    {s : M} {E P : M → M → Prop} (hO : BoundedClassOrder s E P)
    (hE : Delta0Definable (fun v : Fin 2 → M ↦ E (v 0) (v 1)))
    (hP : Delta0Definable (fun v : Fin 2 → M ↦ P (v 0) (v 1)))
    {A : M} (hA : IsClassRepresentatives s E A) :
    ∃ q < exp2 (s * s),
      (∀ u < s, seqAt s q u < cardMask s A) ∧
      (∀ u < s, ∀ v < s, E u v → seqAt s q u = seqAt s q v) ∧
      (∀ u < s, ∀ v < s, P u v → seqAt s q u < seqAt s q v) := by
  obtain ⟨π, hπ, hbound, heq, hlt⟩ := exists_delta0_class_rank hI0 hO hE hP hA
  obtain ⟨q, hq, hqs⟩ := hπ.exists_seq_code hI0 s s (fun u hu ↦
    lt_of_lt_of_le (hbound u hu) (le_trans (cardMask_le hI0 s A) (lt_exp2 s).le))
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · intro u hu
    rw [hqs u hu]
    exact hbound u hu
  · intro u hu v hv huv
    rw [hqs u hu, hqs v hv]
    exact heq u hu v hv huv
  · intro u hu v hv huv
    rw [hqs u hu, hqs v hv]
    exact hlt u hu v hv huv

end Pigeonhole_Principle
