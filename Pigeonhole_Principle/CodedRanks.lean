module

public import Pigeonhole_Principle.RankSupport

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def IsOrderInitialCode (B A : M) (q : M → M) (t C : M) : Prop :=
  C < exp2 B ∧ ∀ x < B, bitM C x = 1 ↔ bitM A x = 1 ∧ q x < t

def HasCodedOrderInitials (B A : M) (q : M → M) : Prop :=
  ∀ t : M, ∃ C : M, IsOrderInitialCode B A q t C

noncomputable def orderInitialMask {B A : M} {q : M → M}
    (hcode : HasCodedOrderInitials B A q) (t : M) : M :=
  Classical.choose (hcode t)

theorem orderInitialMask_spec {B A : M} {q : M → M}
    (hcode : HasCodedOrderInitials B A q) (t : M) :
    IsOrderInitialCode B A q t (orderInitialMask hcode t) :=
  Classical.choose_spec (hcode t)

noncomputable def orderRank {B A : M} {q : M → M}
    (hcode : HasCodedOrderInitials B A q) (x : M) : M :=
  cardMask B (orderInitialMask hcode (q x))

theorem orderInitialMask_subset {B A : M} {q : M → M}
    (hcode : HasCodedOrderInitials B A q) (t : M) :
    MaskSubset B (orderInitialMask hcode t) A := by
  intro x hx hbit
  exact (((orderInitialMask_spec hcode t).2 x hx).mp hbit).1

theorem orderInitialMask_mono {B A : M} {q : M → M}
    (hcode : HasCodedOrderInitials B A q) {s t : M} (hst : s ≤ t) :
    MaskSubset B (orderInitialMask hcode s) (orderInitialMask hcode t) := by
  intro x hx hbit
  obtain ⟨hAx, hqx⟩ := ((orderInitialMask_spec hcode s).2 x hx).mp hbit
  exact ((orderInitialMask_spec hcode t).2 x hx).mpr ⟨hAx, lt_of_lt_of_le hqx hst⟩

theorem orderInitialMask_self_zero (hI0 : ModelsISigma 0 M ∅)
    {B A : M} {q : M → M} (hcode : HasCodedOrderInitials B A q)
    {x : M} (hx : x < B) : bitM (orderInitialMask hcode (q x)) x = 0 := by
  rcases bitM_eq_zero_or_one hI0 (orderInitialMask hcode (q x)) x with hz | ho
  · exact hz
  · exact (lt_irrefl _ (((orderInitialMask_spec hcode (q x)).2 x hx).mp ho).2).elim

theorem orderRank_strictMono (hI0 : ModelsISigma 0 M ∅)
    {B A : M} {q : M → M} (hcode : HasCodedOrderInitials B A q)
    {x y : M} (hx : x < B) (hAx : bitM A x = 1) (hxy : q x < q y) :
    orderRank hcode x < orderRank hcode y := by
  have hxIn : bitM (orderInitialMask hcode (q y)) x = 1 :=
    ((orderInitialMask_spec hcode (q y)).2 x hx).mpr ⟨hAx, hxy⟩
  exact cardMask_lt_of_proper_subset hI0 B
    (orderInitialMask hcode (q x)) (orderInitialMask hcode (q y))
    (orderInitialMask_spec hcode (q x)).1
    (orderInitialMask_mono hcode hxy.le) x hx hxIn
    (orderInitialMask_self_zero hI0 hcode hx)

theorem orderRank_lt_card (hI0 : ModelsISigma 0 M ∅)
    {B A : M} {q : M → M} (hcode : HasCodedOrderInitials B A q)
    {x : M} (hx : x < B) (hAx : bitM A x = 1) :
    orderRank hcode x < cardMask B A :=
  cardMask_lt_of_proper_subset hI0 B (orderInitialMask hcode (q x)) A
    (orderInitialMask_spec hcode (q x)).1 (orderInitialMask_subset hcode (q x))
    x hx hAx (orderInitialMask_self_zero hI0 hcode hx)

theorem orderRank_injective (hI0 : ModelsISigma 0 M ∅)
    {B A : M} {q : M → M} (hcode : HasCodedOrderInitials B A q)
    (hq : Function.Injective q) :
    Set.InjOn (orderRank hcode) {x : M | x < B ∧ bitM A x = 1} := by
  intro x hx y hy hrank
  apply hq
  rcases lt_trichotomy (q x) (q y) with hxy | heq | hyx
  · exact ((ne_of_lt (orderRank_strictMono hI0 hcode hx.1 hx.2 hxy)) hrank).elim
  · exact heq
  · exact ((ne_of_lt (orderRank_strictMono hI0 hcode hy.1 hy.2 hyx)) hrank.symm).elim

theorem orderRank_add_one_le_stage (hI0 : ModelsISigma 0 M ∅)
    {B A D : M} {q : M → M} (hcode : HasCodedOrderInitials B A q)
    {x : M} (hx : x < B) (hAx : bitM A x = 1)
    (hstage : ∀ y < B, bitM A y = 1 → q y ≤ q x → bitM D y = 1) :
    orderRank hcode x + 1 ≤ cardMask B D := by
  have hsub : MaskSubset B (orderInitialMask hcode (q x)) D := by
    intro y hy hbit
    obtain ⟨hAy, hqy⟩ := ((orderInitialMask_spec hcode (q x)).2 y hy).mp hbit
    exact hstage y hy hAy hqy.le
  exact add_one_le_iff.mpr (cardMask_lt_of_proper_subset hI0 B
    (orderInitialMask hcode (q x)) D (orderInitialMask_spec hcode (q x)).1
    hsub x hx (hstage x hx hAx le_rfl) (orderInitialMask_self_zero hI0 hcode hx))

end Pigeonhole_Principle
