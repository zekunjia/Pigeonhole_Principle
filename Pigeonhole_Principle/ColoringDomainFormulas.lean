module

public import Pigeonhole_Principle.PresentedColorings
public import Pigeonhole_Principle.TableSupportFormulas

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

def PairSystemDomain (B A x : M) : Prop :=
  ∃ u < B, ∃ v < B, u < v ∧ bitM A u = 1 ∧ bitM A v = 1 ∧ mPair u v = x

def OppositeSystemDomain (B A a x : M) : Prop :=
  ∃ H : M, ∃ i < 2, CodedSubsetOfCard B A a H ∧ mPair H i = x

def pairSystemDomainFormula {m : ℕ} (tB tA tx : L2Term m) : FOFormula m :=
  .bdExLt tB (.bdExLt tB.lift
    (.and (.lt (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1))))
      (.and (bitMEqFormula tA.lift.lift (.var (Fin.last m).castSucc) .one)
        (.and (bitMEqFormula tA.lift.lift (.var (Fin.last (m + 1))) .one)
          (mPairEqFormula (.var (Fin.last m).castSucc)
            (.var (Fin.last (m + 1))) tx.lift.lift)))))

theorem isSigma0_pairSystemDomainFormula {m : ℕ} (tB tA tx : L2Term m) :
    (pairSystemDomainFormula tB tA tx).IsSigma0 :=
  .bdExLt _ (.bdExLt _ (.and (.lt _ _)
    (.and (isSigma0_bitMEqFormula _ _ _)
      (.and (isSigma0_bitMEqFormula _ _ _) (isSigma0_mPairEqFormula _ _ _)))))

theorem holds_pairSystemDomainFormula_iff (hI0 : ModelsISigma 0 M ∅)
    {m : ℕ} (v : Fin m → M) (tB tA tx : L2Term m) :
    FOHolds (pairSystemDomainFormula tB tA tx) v ↔
      PairSystemDomain (tB.eval v) (tA.eval v) (tx.eval v) := by
  simp only [FOHolds, pairSystemDomainFormula, PairSystemDomain,
    L2Formula.holds_bdExLt, L2Formula.holds_and, L2Formula.holds_lt,
    holds_bitMEqFormula_iff hI0, holds_mPairEqFormula_iff hI0,
    L2Term.eval_lift, L2Term.eval_var, L2Term.eval_one,
    Fin.snoc_castSucc, Fin.snoc_last]

def codedSubsetOfCardFormula {m : ℕ} (tB tA ta tH : L2Term m) : FOFormula m :=
  .and (.lt tH (.exp2 tB)) (.and (cardMaskEqFormula tB tH ta)
    (.bdAllLt tB (.imp (bitMEqFormula tH.lift (.var (Fin.last m)) .one)
      (bitMEqFormula tA.lift (.var (Fin.last m)) .one))))

theorem isSigma0_codedSubsetOfCardFormula {m : ℕ} (tB tA ta tH : L2Term m) :
    (codedSubsetOfCardFormula tB tA ta tH).IsSigma0 :=
  .and (.lt _ _) (.and (isSigma0_cardMaskEqFormula _ _ _)
    (.bdAllLt _ (.imp (isSigma0_bitMEqFormula _ _ _) (isSigma0_bitMEqFormula _ _ _))))

theorem holds_codedSubsetOfCardFormula_iff (hI0 : ModelsISigma 0 M ∅)
    {m : ℕ} (v : Fin m → M) (tB tA ta tH : L2Term m) :
    FOHolds (codedSubsetOfCardFormula tB tA ta tH) v ↔
      CodedSubsetOfCard (tB.eval v) (tA.eval v) (ta.eval v) (tH.eval v) := by
  simp only [FOHolds, codedSubsetOfCardFormula, CodedSubsetOfCard,
    L2Formula.holds_and, L2Formula.holds_lt, holds_cardMaskEqFormula_iff hI0,
    L2Formula.holds_bdAllLt, L2Formula.holds_imp, holds_bitMEqFormula_iff hI0,
    L2Term.eval_exp2, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_one,
    Fin.snoc_last]

def oppositeSystemDomainFormula {m : ℕ} (tB tA ta tx : L2Term m) : FOFormula m :=
  .bdExLt (.exp2 tB) (.bdExLt (.add .one .one)
    (.and (codedSubsetOfCardFormula tB.lift.lift tA.lift.lift ta.lift.lift
      (.var (Fin.last m).castSucc))
      (mPairEqFormula (.var (Fin.last m).castSucc)
        (.var (Fin.last (m + 1))) tx.lift.lift)))

theorem isSigma0_oppositeSystemDomainFormula {m : ℕ} (tB tA ta tx : L2Term m) :
    (oppositeSystemDomainFormula tB tA ta tx).IsSigma0 :=
  .bdExLt _ (.bdExLt _ (.and (isSigma0_codedSubsetOfCardFormula _ _ _ _)
    (isSigma0_mPairEqFormula _ _ _)))

theorem holds_oppositeSystemDomainFormula_iff (hI0 : ModelsISigma 0 M ∅)
    {m : ℕ} (v : Fin m → M) (tB tA ta tx : L2Term m) :
    FOHolds (oppositeSystemDomainFormula tB tA ta tx) v ↔
      OppositeSystemDomain (tB.eval v) (tA.eval v) (ta.eval v) (tx.eval v) := by
  simp only [FOHolds, oppositeSystemDomainFormula, L2Formula.holds_bdExLt,
    L2Formula.holds_and, holds_codedSubsetOfCardFormula_iff hI0,
    holds_mPairEqFormula_iff hI0, L2Term.eval_exp2, L2Term.eval_lift,
    L2Term.eval_var, L2Term.eval_add, L2Term.eval_one,
    Fin.snoc_castSucc, Fin.snoc_last, one_add_one_eq_two]
  constructor
  · rintro ⟨H, _, i, hi, hH, heq⟩
    exact ⟨H, i, hi, hH, heq⟩
  · rintro ⟨H, i, hi, hH, heq⟩
    exact ⟨H, hH.1, i, hi, hH, heq⟩

theorem PairSystemDomain.lt_bound (hI0 : ModelsISigma 0 M ∅)
    {B A x : M} (h : PairSystemDomain B A x) : x < pairIndexBound B := by
  obtain ⟨u, hu, v, hv, _, _, _, rfl⟩ := h
  exact mPair_lt_pairIndexBound hI0 hu.le hv.le

def oppositeSystemBound (B : M) : M := pairIndexBound (exp2 B + 2)

theorem OppositeSystemDomain.lt_bound (hI0 : ModelsISigma 0 M ∅)
    {B A a x : M} (h : OppositeSystemDomain B A a x) : x < oppositeSystemBound B := by
  obtain ⟨H, i, hi, hH, rfl⟩ := h
  exact mPair_lt_pairIndexBound hI0
    (hH.1.le.trans (le_add_of_nonneg_right zero_le))
    (hi.le.trans (le_add_of_nonneg_left zero_le))

namespace IsSigmaElementary

variable {N : Type u} [ExpArith N]

theorem map_pairIndexBound {k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (B : M) :
    e (pairIndexBound B) = pairIndexBound (e B) := by
  simp only [pairIndexBound, he.map_add, he.map_mul, he.map_one]

theorem map_oppositeSystemBound {k : ℕ} {e : M → N} (he : IsSigmaElementary k e)
    (B : M) : e (oppositeSystemBound B) = oppositeSystemBound (e B) := by
  have htwo : e (2 : M) = (2 : N) := by
    simpa only [he.map_one, one_add_one_eq_two] using he.map_add (1 : M) 1
  simp only [oppositeSystemBound, he.map_pairIndexBound, he.map_add,
    he.map_exp2, htwo]

theorem bitmaskFormula_transfer {k p : ℕ} {e : M → N}
    (he : IsSigmaElementary k e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅)
    (φ : FOFormula (p + 1)) (hφ : φ.IsSigma0)
    (v : Fin p → M) (B C : M)
    (hmask : ∀ x < B, bitM C x = 1 ↔ FOHolds φ (Fin.snoc v x)) :
    ∀ x < e B, bitM (e C) x = 1 ↔ FOHolds φ (Fin.snoc (e ∘ v) x) := by
  let σ : Fin (p + 1) → Fin (p + 3) :=
    Fin.snoc (fun j ↦ j.castSucc.castSucc.castSucc) (Fin.last (p + 2))
  let ψ : FOFormula (p + 2) := .bdAllLt (.var (Fin.last p).castSucc)
    ((bitMEqFormula (.var (Fin.last (p + 1)).castSucc)
      (.var (Fin.last (p + 2))) .one).iff (φ.renameVars σ))
  have hψ : ψ.IsSigma0 := .bdAllLt _
    ((isSigma0_bitMEqFormula _ _ _).iff (hφ.renameVars σ))
  have hsem (Q : Type u) [ExpArith Q] (hQ0 : ModelsISigma 0 Q ∅)
      (w : Fin p → Q) (b c : Q) :
      FOHolds ψ (Fin.snoc (Fin.snoc w b) c) ↔
        ∀ x < b, bitM c x = 1 ↔ FOHolds φ (Fin.snoc w x) := by
    have hvec (x : Q) : Fin.snoc (Fin.snoc (Fin.snoc w b) c) x ∘ σ =
        Fin.snoc w x := by
      ext j
      cases j using Fin.lastCases <;> simp [σ]
    simp only [FOHolds, ψ, L2Formula.holds_bdAllLt, L2Formula.holds_iff,
      holds_bitMEqFormula_iff hQ0, L2Formula.holds_renameVars, hvec,
      L2Term.eval_var, L2Term.eval_one, Fin.snoc_castSucc, Fin.snoc_last]
  apply (hsem N hN0 (e ∘ v) (e B) (e C)).mp
  have h := (he.delta0 hψ (Fin.snoc (Fin.snoc v B) C)).mp ((hsem M hM0 v B C).mpr hmask)
  simpa only [Fin.comp_snoc] using h

end IsSigmaElementary

theorem exists_pairSystemDomainCode (hI0 : ModelsISigma 0 M ∅) (B A : M) :
    ∃ C < exp2 (pairIndexBound B), ∀ x < pairIndexBound B,
      bitM C x = 1 ↔ PairSystemDomain B A x := by
  let φ : FOFormula 3 := pairSystemDomainFormula (.var 0) (.var 1) (.var 2)
  obtain ⟨C, hC, hbits⟩ := exists_bitmask_of_sigma0 hI0 φ
    (isSigma0_pairSystemDomainFormula _ _ _) ![B, A] (emptySetAssignment M)
    (fun j ↦ j.elim0) (pairIndexBound B)
  refine ⟨C, hC, fun x hx ↦ (hbits x hx).trans ?_⟩
  exact holds_pairSystemDomainFormula_iff hI0 (Fin.snoc ![B, A] x) _ _ _

theorem exists_oppositeSystemDomainCode (hI0 : ModelsISigma 0 M ∅) (B A a : M) :
    ∃ C < exp2 (oppositeSystemBound B), ∀ x < oppositeSystemBound B,
      bitM C x = 1 ↔ OppositeSystemDomain B A a x := by
  let φ : FOFormula 4 := oppositeSystemDomainFormula (.var 0) (.var 1) (.var 2) (.var 3)
  obtain ⟨C, hC, hbits⟩ := exists_bitmask_of_sigma0 hI0 φ
    (isSigma0_oppositeSystemDomainFormula _ _ _ _) ![B, A, a] (emptySetAssignment M)
    (fun j ↦ j.elim0) (oppositeSystemBound B)
  refine ⟨C, hC, fun x hx ↦ (hbits x hx).trans ?_⟩
  exact holds_oppositeSystemDomainFormula_iff hI0 (Fin.snoc ![B, A, a] x) _ _ _ _

end Pigeonhole_Principle
