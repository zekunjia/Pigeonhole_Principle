module

public import Pigeonhole_Principle.CertifiedTableDefinitions

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem bitM_eq_zero_of_bound {a A q : M} (hA : A < exp2 a) (hq : a ≤ q) :
    bitM A q = 0 := by
  have hlt : A < exp2 q := hA.trans_le (exp2_strictMono.monotone hq)
  have hdiv : divM A (exp2 q) = 0 :=
    (divM_eq_and_modM_eq (q := 0) (r := A) (by simp) hlt).1
  have hmod : modM (0 : M) 2 = 0 :=
    (divM_eq_and_modM_eq (q := 0) (r := 0) (by simp) ExpArith.two_pos).2
  rw [bitM_def, hdiv, hmod]

theorem lt_bound_of_bitM_one {a A q : M} (hA : A < exp2 a) (hq : bitM A q = 1) :
    q < a := by
  by_contra h
  have hz := bitM_eq_zero_of_bound hA (le_of_not_gt h)
  exact zero_ne_one (hz.symm.trans hq)

theorem TableSupport.mem_pair (hI0 : ModelsISigma 0 M ∅)
    {a A W T x z : M} (hT : TableSupport a A W T)
    (hbit : bitM T (mPair x z) = 1) :
    x < a ∧ bitM A x = 1 ∧ z < W := by
  obtain ⟨x', hx', z', hz', hA', heq⟩ :=
    hT.2 _ (lt_bound_of_bitM_one hT.1 hbit) hbit
  obtain ⟨rfl, rfl⟩ := mPair_injective hI0 heq
  exact ⟨hx', hA', hz'⟩

theorem CertifiedTable.exact {p : ℕ} {ρ : FOFormula (p + 2)}
    {α : FOFormula (p + 3)} {v : Fin p → M} {a A W T C : M}
    (hneg : ∀ x z : M, (¬ FOHolds ρ (Fin.snoc (Fin.snoc v x) z)) ↔
      ∃ t : M, FOHolds α (Fin.snoc (Fin.snoc (Fin.snoc v x) z) t))
    (hT : CertifiedTable ρ α v a A W T C) :
    ExactWitnessTable ρ v a A W T := by
  refine ⟨hT.1, fun x hx hA z hz ↦ ⟨(hT.2 x hx hA z hz).1, ?_⟩⟩
  intro hρ
  by_contra hbit
  obtain ⟨t, _, ht⟩ := (hT.2 x hx hA z hz).2 hbit
  exact (hneg x z).mpr ⟨t, ht⟩ hρ

theorem ExactWitnessTable.set_eq
    {p : ℕ} {ρ : FOFormula (p + 2)} {v : Fin p → M} {a A W T : M}
    (hT : ExactWitnessTable ρ v a A W T) :
    {q : M | bitM T q = 1} =
      {q : M | ∃ x < a, ∃ z < W, bitM A x = 1 ∧
        FOHolds ρ (Fin.snoc (Fin.snoc v x) z) ∧ mPair x z = q} := by
  ext q
  constructor
  · intro hbit
    obtain ⟨x, hx, z, hz, hA, hpair⟩ :=
      hT.1.2 q (lt_bound_of_bitM_one hT.1.1 hbit) hbit
    exact ⟨x, hx, z, hz, hA, (hT.2 x hx hA z hz).mp (hpair ▸ hbit), hpair⟩
  · rintro ⟨x, hx, z, hz, hA, hρ, rfl⟩
    exact (hT.2 x hx hA z hz).mpr hρ

theorem exists_tableDomain (hI0 : ModelsISigma 0 M ∅) (a W T : M) :
    ∃ D : M, TableDomain a W T D := by
  have hrel : Delta0Definable (fun w : Fin 2 → M ↦
      bitM T (mPair (w 0) (w 1)) = 1) :=
    (Delta0Function.bit hI0 (.const T) (.pair hI0 (.var 0) (.var 1))).eq (.const 1)
  have hdom := hrel.bounded_ex (TermDefinable.const W)
  obtain ⟨D, hD, hbits⟩ := hdom.exists_bitmask hI0 a
  exact ⟨D, hD, fun x hx ↦ by simpa using hbits x hx⟩

theorem ExactWitnessTable.domain_set_eq (hI0 : ModelsISigma 0 M ∅)
    {p : ℕ} {ρ : FOFormula (p + 2)} {v : Fin p → M} {a A W T : M}
    (hT : ExactWitnessTable ρ v a A W T) :
    {x : M | ∃ z : M, bitM T (mPair x z) = 1} =
      {x : M | (x < a ∧ bitM A x = 1) ∧
        ∃ z < W, FOHolds ρ (Fin.snoc (Fin.snoc v x) z)} := by
  ext x
  constructor
  · rintro ⟨z, hbit⟩
    obtain ⟨hx, hA, hz⟩ := hT.1.mem_pair hI0 hbit
    exact ⟨⟨hx, hA⟩, z, hz, (hT.2 x hx hA z hz).mp hbit⟩
  · rintro ⟨⟨hx, hA⟩, z, hz, hrel⟩
    exact ⟨z, (hT.2 x hx hA z hz).mpr hrel⟩

namespace WitnessSystem

variable {n : ℕ} (S : WitnessSystem n M)

theorem IsExactTable.domain_isStage (hI0 : ModelsISigma 0 M ∅)
    {W T D : M} (hT : S.IsExactTable W T)
    (hD : TableDomain S.bound W T D) : S.IsStage W D := by
  refine ⟨hD.1, fun x hx ↦ ?_⟩
  rw [hD.2 x hx]
  constructor
  · rintro ⟨z, hz, hbit⟩
    have hs := hT.1.mem_pair hI0 hbit
    exact ⟨hs.2.1, z, hz, (hT.2 x hx hs.2.1 z hz).mp hbit⟩
  · rintro ⟨hA, z, hz, hrel⟩
    exact ⟨z, hz, (hT.2 x hx hA z hz).mpr hrel⟩

theorem IsExactTable.exists_domain (hI0 : ModelsISigma 0 M ∅)
    {W T : M} (hT : S.IsExactTable W T) :
    ∃ D : M, TableDomain S.bound W T D ∧ S.IsStage W D := by
  obtain ⟨D, hD⟩ := exists_tableDomain hI0 S.bound W T
  exact ⟨D, hD, hT.domain_isStage S hI0 hD⟩

theorem IsExactTable.domain_set_eq (hI0 : ModelsISigma 0 M ∅)
    {W T : M} (hT : S.IsExactTable W T) :
    {x : M | ∃ z : M, bitM T (mPair x z) = 1} =
      {x : M | S.Mem x ∧ ∃ z < W, S.Rel x z} := by
  ext x
  constructor
  · rintro ⟨z, hbit⟩
    obtain ⟨hx, hA, hz⟩ := hT.1.mem_pair hI0 hbit
    exact ⟨⟨hx, hA⟩, z, hz, (hT.2 x hx hA z hz).mp hbit⟩
  · rintro ⟨⟨hx, hA⟩, z, hz, hrel⟩
    exact ⟨z, (hT.2 x hx hA z hz).mpr hrel⟩

end WitnessSystem

end Pigeonhole_Principle
