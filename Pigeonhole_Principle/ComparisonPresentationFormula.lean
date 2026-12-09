module

public import Pigeonhole_Principle.ComparisonPresentationSyntax
public import Pigeonhole_Principle.CertifiedTableResults
public import Pigeonhole_Principle.UniformPairFormulas

@[expose] public section

namespace Pigeonhole_Principle.ComparisonPresentation

open ExpArith ComparisonFormula

universe u

variable {M : Type u} [ExpArith M]

def FullPairMask (s A : M) : Prop :=
  A < exp2 (pairIndexBound s) ∧ ∀ q < pairIndexBound s, bitM A q = 1

def TableWitness {p : ℕ} (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (v : Fin p → M) (s w : M) : Prop :=
  FullPairMask s (mUnpair1 (mUnpair2 w)) ∧
    CertifiedTable ρ α v (pairIndexBound s) (mUnpair1 (mUnpair2 w))
      (mUnpair1 w) (mUnpair1 (mUnpair2 (mUnpair2 w)))
      (mUnpair2 (mUnpair2 (mUnpair2 w)))

def Rel {p : ℕ} (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (v : Fin p → M) (s x y i w : M) : Prop :=
  TableWitness ρ α v s w ∧
    TableColorBelow (mUnpair1 (mUnpair2 (mUnpair2 w))) s (mUnpair1 w) x y i

noncomputable def pack (B A T C : M) : M := mPair B (mPair A (mPair T C))

theorem tableWitness_pack {p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (v : Fin p → M) (s B A T C : M) :
    TableWitness ρ α v s (pack B A T C) ↔
      FullPairMask s A ∧ CertifiedTable ρ α v (pairIndexBound s) A B T C := by
  simp only [TableWitness, pack, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem rel_pack {p : ℕ} (hI0 : ModelsISigma 0 M ∅)
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (v : Fin p → M) (s x y i B A T C : M) :
    Rel ρ α v s x y i (pack B A T C) ↔
      (FullPairMask s A ∧ CertifiedTable ρ α v (pairIndexBound s) A B T C) ∧
        TableColorBelow T s B x y i := by
  simp only [Rel, TableWitness, pack, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

private theorem exists_unpackedFormula {n p m : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (hρ : ρ.IsPi (n + 1)) (hα : α.IsPi n)
    (σ : Fin p → L2Term m) (ts tx ty ti tB tA tT tC : L2Term m) :
    ∃ ψ : FOFormula m, ψ.IsPi (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin m → M),
        FOHolds ψ v ↔
          (FullPairMask (ts.eval v) (tA.eval v) ∧
            CertifiedTable ρ α (fun j ↦ (σ j).eval v) (pairIndexBound (ts.eval v))
              (tA.eval v) (tB.eval v) (tT.eval v) (tC.eval v)) ∧
            TableColorBelow (tT.eval v) (ts.eval v) (tB.eval v)
              (tx.eval v) (ty.eval v) (ti.eval v) := by
  obtain ⟨χ, hχ, hχiff⟩ := exists_certifiedTable_formula.{u} ρ α hρ hα
  let L : L2Term m := tableBoundTerm ts .zero
  let τ : Fin (p + 5) → L2Term m :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc σ L) tA) tB) tT) tC
  let full : FOFormula m := .and (.lt tA (.exp2 L))
    (.bdAllLt L (bitMEqFormula tA.lift (.var (Fin.last m)) .one))
  have hfull : full.IsSigma0 := .and (.lt _ _) (.bdAllLt _ (isSigma0_bitMEqFormula _ _ _))
  let guard := full.and (tableColorFormula tT ts tB tx ty ti)
  have hguard : guard.IsSigma0 := hfull.and (tableColorFormula_isSigma0 _ _ _ _ _ _)
  obtain ⟨ψ, hψ, hψiff⟩ := exists_isPi_and_sigma0.{u} (hχ.substVars τ) guard hguard
  refine ⟨ψ, hψ, fun M _ hI v ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hL : L.eval v = pairIndexBound (ts.eval v) := by
    simp only [L, eval_tableBoundTerm, L2Term.eval_zero, tableBound, add_zero]
  have hvec : (fun j ↦ (τ j).eval v) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (fun j ↦ (σ j).eval v) (pairIndexBound (ts.eval v)))
          (tA.eval v)) (tB.eval v)) (tT.eval v)) (tC.eval v) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [τ]
    | cast j => cases j using Fin.lastCases with
      | last => simp [τ]
      | cast j => cases j using Fin.lastCases with
        | last => simp [τ]
        | cast j => cases j using Fin.lastCases with
          | last => simp [τ]
          | cast j => cases j using Fin.lastCases <;> simp [τ, hL]
  have hf : full.Holds v (emptySetAssignment M) ↔ FullPairMask (ts.eval v) (tA.eval v) := by
    simp only [full, L2Formula.holds_and, L2Formula.holds_lt, L2Term.eval_exp2,
      hL, L2Formula.holds_bdAllLt, holds_bitMEqFormula_iff hI0,
      L2Term.eval_lift, L2Term.eval_var, L2Term.eval_one, Fin.snoc_last, FullPairMask]
  change ψ.Holds v (emptySetAssignment M) ↔ _
  rw [hψiff M, L2Formula.holds_substVars, hvec]
  change (FOHolds χ _ ∧ guard.Holds v (emptySetAssignment M)) ↔ _
  rw [hχiff M hI]
  simp only [guard, L2Formula.holds_and, hf, tableColorFormula_iff hI0]
  tauto

theorem exists_formula {n p : ℕ}
    (ρ : FOFormula (p + 2)) (α : FOFormula (p + 3))
    (hρ : ρ.IsPi (n + 1)) (hα : α.IsPi n) :
    ∃ ψ : FOFormula (p + 5), ψ.IsPi (n + 1) ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma (n + 1) M)
        (v : Fin p → M) (s x y i w : M),
        FOHolds ψ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) i) w) ↔
          Rel ρ α v s x y i w := by
  let σ : Fin p → L2Term (p + 8) := fun j ↦
    .var j.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  obtain ⟨χ, hχ, hχiff⟩ := exists_unpackedFormula.{u} ρ α hρ hα σ
    (.var (Fin.last p).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
    (.var (Fin.last (p + 1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
    (.var (Fin.last (p + 2)).castSucc.castSucc.castSucc.castSucc.castSucc)
    (.var (Fin.last (p + 3)).castSucc.castSucc.castSucc.castSucc)
    (.var (Fin.last (p + 4)).castSucc.castSucc.castSucc)
    (.var (Fin.last (p + 5)).castSucc.castSucc)
    (.var (Fin.last (p + 6)).castSucc) (.var (Fin.last (p + 7)))
  obtain ⟨χ₁, hχ₁, hχ₁iff⟩ := exists_uniform_isPi_pairFold.{u} (p := p + 6) χ hχ
  obtain ⟨χ₂, hχ₂, hχ₂iff⟩ := exists_uniform_isPi_pairFold.{u} (p := p + 5) χ₁ hχ₁
  obtain ⟨ψ, hψ, hψiff⟩ := exists_uniform_isPi_pairFold.{u} (p := p + 4) χ₂ hχ₂
  refine ⟨ψ, hψ, fun M _ hI v s x y i w ↦ ?_⟩
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  rw [hψiff M hI0, hχ₂iff M hI0, hχ₁iff M hI0, hχiff M hI]
  simp only [σ, L2Term.eval_var, Fin.snoc_castSucc, Fin.snoc_last, Rel, TableWitness]

end Pigeonhole_Principle.ComparisonPresentation
