module

public import Pigeonhole_Principle.SeparatorCertificates
public import Pigeonhole_Principle.GroupedCylinderBounds

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

noncomputable def separatorListScale (W d r : M) : M := separatorScale (seqAt W d r)
noncomputable def separatorListLabel (W d r : M) : M := separatorLabel (seqAt W d r)
noncomputable def separatorListOwner (i W d r : M) : M := subM (separatorListScale W d r) i

theorem delta0_separatorListOwner (hI0 : ModelsISigma 0 M ∅) (i W d : M) :
    Delta0Function (fun v : Fin 1 → M ↦ separatorListOwner i W d (v 0)) :=
  (Delta0Function.unpairLeft hI0 (.seq hI0 (.const W) (.const d) (.var 0))).subM (.const i)

theorem delta0_separatorListLabel (hI0 : ModelsISigma 0 M ∅) (W d : M) :
    Delta0Function (fun v : Fin 1 → M ↦ separatorListLabel W d (v 0)) :=
  .unpairLeft hI0 (.unpairRight hI0 (.seq hI0 (.const W) (.const d) (.var 0)))

theorem separatorListOwner_bound (hI0 : ModelsISigma 0 M ∅) (i W d r : M) :
    separatorListOwner i W d r < exp2 W :=
  (subM_le _ _).trans_lt ((mUnpair1_le hI0 _).trans_lt (seqAt_lt hI0 W d r))

theorem separatorList_scale_of_owner {ρ : FOFormula 5} {z i K c W d k e r : M}
    (hreq : ∀ r < k, SeparatorRequest ρ z i (seqAt K c r) (seqAt W d r))
    (hr : r < k) (he : separatorListOwner i W d r = e) :
    separatorListScale W d r = i + e := by
  have hh := add_subM_cancel (hreq r hr).1
  change i + separatorListOwner i W d r = separatorListScale W d r at hh
  rw [he] at hh
  exact hh.symm

theorem separatorList_group_length {ρ : FOFormula 5} {z i K c W d k e r : M}
    (hreq : ∀ r < k, SeparatorRequest ρ z i (seqAt K c r) (seqAt W d r))
    (hr : r < k) (he : separatorListOwner i W d r = e) :
    length (seqAt K c r) = 2 * (i + e) + 1 := by
  have hs := separatorList_scale_of_owner hreq hr he
  exact (hreq r hr).2.1.trans (congrArg (fun j ↦ 2 * j + 1) hs)

theorem separatorList_group_label_bound {ρ : FOFormula 5} {z i K c W d k e r : M}
    (hreq : ∀ r < k, SeparatorRequest ρ z i (seqAt K c r) (seqAt W d r))
    (hr : r < k) (he : separatorListOwner i W d r = e) :
    separatorListLabel W d r < exp2 (i + e) := by
  have hs := separatorList_scale_of_owner hreq hr he
  have hh := (hreq r hr).2.2.1
  change separatorListLabel W d r < exp2 (separatorListScale W d r) at hh
  rwa [hs] at hh

theorem separatorList_group_labels_injective (hI0 : ModelsISigma 0 M ∅)
    {φ : FOFormula 4} {ρ : FOFormula 5} {z i K c W d k e : M}
    (hρgraph : ∀ u a j q : M, FOHolds ρ ![u, a, j, z, q] → FOHolds φ ![u, a, j, z])
    (hsafe : Safe φ z) (hlist : IsPrefixFreeList K c k)
    (hreq : ∀ r < k, SeparatorRequest ρ z i (seqAt K c r) (seqAt W d r))
    {r r' : M} (hr : r < k) (hr' : r' < k)
    (he : separatorListOwner i W d r = e) (he' : separatorListOwner i W d r' = e)
    (ha : separatorListLabel W d r = separatorListLabel W d r') : r = r' := by
  have hsr := separatorList_scale_of_owner hreq hr he
  have hsr' := separatorList_scale_of_owner hreq hr' he'
  have hlr := separatorList_group_length hreq hr he
  have hlr' := separatorList_group_length hreq hr' he'
  have hu : value (seqAt K c r) < separatorDomain (i + e) := by
    simpa only [Valid, separatorDomain, hlr] using hlist.1.2 r hr
  have hu' : value (seqAt K c r') < separatorDomain (i + e) := by
    simpa only [Valid, separatorDomain, hlr'] using hlist.1.2 r' hr'
  have hφr : FOHolds φ ![value (seqAt K c r), separatorListLabel W d r, i + e, z] := by
    have hh := hρgraph _ _ _ _ (hreq r hr).2.2.2
    simpa only [separatorListScale] using hsr ▸ hh
  have hφr' : FOHolds φ ![value (seqAt K c r'), separatorListLabel W d r', i + e, z] := by
    have hh := hρgraph _ _ _ _ (hreq r' hr').2.2.2
    simpa only [separatorListScale] using hsr' ▸ hh
  have hval := (hsafe (i + e) _ hu _ hu' _ (separatorList_group_label_bound hreq hr he)
    _ (separatorList_group_label_bound hreq hr' he') hφr hφr').mpr ha
  apply hlist.entries_injective hr hr'
  rw [← mk_length_value hI0 (seqAt K c r), ← mk_length_value hI0 (seqAt K c r'), hlr, hlr', hval]

end Pigeonhole_Principle.Randomness
