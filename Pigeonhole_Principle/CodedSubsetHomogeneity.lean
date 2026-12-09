module

public import Pigeonhole_Principle.FiniteRamseyScheme

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

def CodedSubsetOfCard (B A a H : M) : Prop :=
  H < exp2 B ∧ cardMask B H = a ∧
    ∀ x < B, bitM H x = 1 → bitM A x = 1

def HomogeneousSubsetMask (R : M → M → M → Prop) (B A a H i : M) : Prop :=
  CodedSubsetOfCard B A a H ∧
    ∀ x < B, ∀ y < B, bitM H x = 1 → bitM H y = 1 → x < y → R x y i

def HomogeneousSubsetSequence (R : M → M → M → Prop) (B A a c i : M) : Prop :=
  c < exp2 (B * a) ∧
    (∀ j < a, seqAt B c j < B ∧ bitM A (seqAt B c j) = 1) ∧
    (∀ j l : M, j < l → l < a → seqAt B c j < seqAt B c l) ∧
    ∀ j l : M, j < l → l < a → R (seqAt B c j) (seqAt B c l) i

theorem HomogeneousSubsetMask.exists_sequence
    (hI0 : ModelsISigma 0 M ∅) {R : M → M → M → Prop} {B A a H i : M}
    (h : HomogeneousSubsetMask R B A a H i) :
    ∃ c : M, HomogeneousSubsetSequence R B A a c i := by
  obtain ⟨⟨_, hcard, hsub⟩, hhom⟩ := h
  obtain ⟨c, hc, hentry, hinc⟩ := exists_coded_enumeration hI0 B H a hcard.ge
  refine ⟨c, hc, fun j hj ↦ ⟨(hentry j hj).1, ?_⟩, hinc, fun j l hjl hl ↦ ?_⟩
  · exact hsub _ (hentry j hj).1 (hentry j hj).2.1
  · have hj : j < a := lt_trans hjl hl
    exact hhom _ (hentry j hj).1 _ (hentry l hl).1
      (hentry j hj).2.1 (hentry l hl).2.1 (hinc j l hjl hl)

theorem HomogeneousSubsetSequence.exists_mask
    (hI0 : ModelsISigma 0 M ∅) {R : M → M → M → Prop} {B A a c i : M}
    (h : HomogeneousSubsetSequence R B A a c i) :
    ∃ H : M, HomogeneousSubsetMask R B A a H i := by
  obtain ⟨_, hbound, hinc, hhom⟩ := h
  let φ : L2Formula 4 0 := .bdExLt (.var 0)
    (seqAtEqFormula (.var 1) (.var 2) (.var 4) (.var 3))
  have hφ : φ.IsSigma0 := .bdExLt _ (isSigma0_seqAtEqFormula _ _ _ _)
  let w : Fin 3 → M := ![a, B, c]
  have hev (x : M) : φ.Holds (Fin.snoc w x) Fin.elim0 ↔
      ∃ j < a, seqAt B c j = x := by
    simp only [φ, L2Formula.holds_bdExLt, holds_seqAtEqFormula_iff hI0,
      L2Term.eval_var]
    rfl
  obtain ⟨H, hH, hHiff⟩ := exists_bitmask_of_sigma0 hI0 φ hφ w Fin.elim0
    (fun j ↦ j.elim0) B
  have himage : ∀ x < B, bitM H x = 1 ↔ ∃ j < a, seqAt B c j = x :=
    fun x hx ↦ (hHiff x hx).trans (hev x)
  refine ⟨H, ⟨hH, cardMask_coded_image hI0 B H B c a
    (fun j hj ↦ (hbound j hj).1) hinc himage, ?_⟩, ?_⟩
  · intro x hx hHx
    obtain ⟨j, hj, rfl⟩ := (himage x hx).mp hHx
    exact (hbound j hj).2
  · intro x hx y hy hHx hHy hxy
    obtain ⟨j, hj, hjx⟩ := (himage x hx).mp hHx
    obtain ⟨l, hl, hly⟩ := (himage y hy).mp hHy
    have hjl : j < l := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
      · subst l
        exact (ne_of_lt hxy) (hjx.symm.trans hly)
      · have hyx := hinc l j hlt hj
        rw [hjx, hly] at hyx
        exact lt_asymm hxy hyx
    simpa only [hjx, hly] using hhom j l hjl hl

theorem homogeneousSubsetMask_iff_sequence
    (hI0 : ModelsISigma 0 M ∅) (R : M → M → M → Prop) (B A a i : M) :
    (∃ H : M, HomogeneousSubsetMask R B A a H i) ↔
      ∃ c : M, HomogeneousSubsetSequence R B A a c i := by
  constructor
  · rintro ⟨H, hH⟩
    exact hH.exists_sequence hI0
  · rintro ⟨c, hc⟩
    exact hc.exists_mask hI0

theorem no_homogeneousSubsetSequence_iff
    (hI0 : ModelsISigma 0 M ∅) (R : M → M → M → Prop) (B A a : M) :
    (¬ ∃ c : M, ∃ i < 2, HomogeneousSubsetSequence R B A a c i) ↔
      ∀ H : M, CodedSubsetOfCard B A a H → ∀ i < 2,
        ∃ x < B, ∃ y < B,
          bitM H x = 1 ∧ bitM H y = 1 ∧ x < y ∧ ¬ R x y i := by
  classical
  constructor
  · intro h H hH i hi
    have hn : ¬ ∀ x < B, ∀ y < B,
        bitM H x = 1 → bitM H y = 1 → x < y → R x y i := by
      intro hh
      obtain ⟨c, hc⟩ := (show HomogeneousSubsetMask R B A a H i from ⟨hH, hh⟩).exists_sequence hI0
      exact h ⟨c, i, hi, hc⟩
    push Not at hn
    exact hn
  · intro h
    rintro ⟨c, i, hi, hc⟩
    obtain ⟨H, hH, hh⟩ := hc.exists_mask hI0
    obtain ⟨x, hx, y, hy, hHx, hHy, hxy, hn⟩ := h H hH i hi
    exact hn (hh x hx y hy hHx hHy hxy)

end Pigeonhole_Principle
