module

public import Pigeonhole_Principle.SeparatorCertificateLists
public import Pigeonhole_Principle.SameLengthGroupBounds

@[expose] public section

namespace Pigeonhole_Principle.Randomness

open ExpArith BinaryString

universe u

variable {M : Type u} [ExpArith M]

theorem separatorProgram_isTest (hI0 : ModelsISigma 0 M ∅)
    {φ : FOFormula 4} {ρ : FOFormula 5} {z e : M}
    (hρgraph : ∀ u a j q : M, FOHolds ρ ![u, a, j, z, q] → FOHolds φ ![u, a, j, z])
    (hsafe : Safe φ z)
    (he : ∀ i σ w : M, Cert e ∅ i σ w ↔ SeparatorRequest ρ z i σ w) :
    Test e ∅ := by
  intro i K c W d k hlist _hd hcert
  have hreq : ∀ r < k, SeparatorRequest ρ z i (seqAt K c r) (seqAt W d r) :=
    fun r hr ↦ (he i _ _).mp (hcert r hr)
  apply grouped_kraft_bound hI0 i K c k (exp2 W) (separatorListOwner i W d)
    (delta0_separatorListOwner hI0 i W d) hlist
    (fun r _hr ↦ separatorListOwner_bound hI0 i W d r)
  intro group _hgroup L hL A hA
  apply sameLength_group_budget hI0 K c k L group (i + group) A
    (separatorListOwner i W d) (separatorListLabel W d)
    (delta0_separatorListOwner hI0 i W d) (delta0_separatorListLabel hI0 W d) hlist hL hA
  · exact fun r hr hrg ↦ separatorList_group_length hreq hr hrg
  · exact fun r hr hrg ↦ separatorList_group_label_bound hreq hr hrg
  · intro r hr hrg r' hr' hr'g ha
    exact separatorList_group_labels_injective hI0 hρgraph hsafe hlist hreq hr hr' hrg hr'g ha

end Pigeonhole_Principle.Randomness
