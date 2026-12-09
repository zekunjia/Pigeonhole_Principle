module

public import Pigeonhole_Principle.Cuts

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M N P : Type u} [ExpArith M] [ExpArith N] [ExpArith P]

theorem cutDown_and_complement_of_unfilled {I : Set M} {e : M → N}
    (hI : IsCut I) (he : StrictMono e) (hsucc : ∀ a : M, e (a + 1) = e a + 1)
    (hU : LeavesCutUnfilled e I) :
    IsCut (CutDown e I) ∧
      (CutDown e I)ᶜ = {x : N | ∃ b : M, b ∉ I ∧ e b ≤ x} :=
  ⟨hI.cutDown he hsucc, hI.cutDown_compl_eq he hU⟩

theorem leavesCutUnfilled_comp {I : Set M} {e : M → N} {f : N → P}
    (hI : IsCut I) (he : StrictMono e) (hf : Monotone f)
    (hMN : LeavesCutUnfilled e I) (hNP : LeavesCutUnfilled f (CutDown e I)) :
    LeavesCutUnfilled (f ∘ e) I :=
  hMN.comp hNP hI he hf

theorem cutDown_and_complement_of_elementary_unfilled {I : Set M} {e : M → N} {k : ℕ}
    (hI : IsCut I) (he : IsSigmaElementary k e) (hU : LeavesCutUnfilled e I) :
    IsCut (CutDown e I) ∧
      (CutDown e I)ᶜ = {x : N | ∃ b : M, b ∉ I ∧ e b ≤ x} :=
  cutDown_and_complement_of_unfilled hI he.strictMono (fun a ↦ by rw [he.map_add, he.map_one]) hU

theorem leavesCutUnfilled_comp_elementary {I : Set M} {e : M → N} {f : N → P} {k l : ℕ}
    (hI : IsCut I) (he : IsSigmaElementary k e) (hf : IsSigmaElementary l f)
    (hMN : LeavesCutUnfilled e I) (hNP : LeavesCutUnfilled f (CutDown e I)) :
    LeavesCutUnfilled (f ∘ e) I :=
  leavesCutUnfilled_comp hI he.strictMono hf.strictMono.monotone hMN hNP

end Pigeonhole_Principle
