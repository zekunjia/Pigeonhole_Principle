module

public import Pigeonhole_Principle.CertificateUniversalGraph
public import Pigeonhole_Principle.BoundedLeastWitnessRows

@[expose] public section

namespace Pigeonhole_Principle.RandomBlock

open ExpArith

universe u

variable {M : Type u} [ExpArith M]

def GraphWitness (p x a w : M) : Prop :=
  ∀ v, Randomness.universalGraphMatrix.{u}.eval ![p, x, a, w, v]

theorem exists_graphWitness_iff (hI0 : ModelsISigma 0 M ∅) (p x a : M) :
    (∃ w, GraphWitness p x a w) ↔ Randomness.UniversalGraph x a p := by
  rw [← Randomness.universalGraphFormula_iff hI0]
  simp only [Randomness.universalGraphFormula, FOHolds,
    L2Formula.holds_ex, L2Formula.holds_all]
  apply exists_congr
  intro w
  apply forall_congr'
  intro v
  have hv : Fin.snoc (Fin.snoc ![p, x, a] w) v = ![p, x, a, w, v] := by
    ext j
    fin_cases j <;> rfl
  change Randomness.universalGraphMatrix.eval _ ↔ FOHolds _ _
  rw [hv, Randomness.universalGraphMatrix.holds_iff hI0]

def PackageCheck (p c S y K g x q v : M) : Prop :=
  x < y ∧ mUnpair1 (mUnpair2 q) < S ∧ mUnpair1 q < c ∧
    seqAt K g (mUnpair1 (mUnpair2 q)) = x ∧
      Randomness.universalGraphMatrix.{u}.eval
        ![p, mUnpair1 (mUnpair2 q), mUnpair1 q, mUnpair2 (mUnpair2 q), v]

def Package (p c S y K g x q : M) : Prop := ∀ v, PackageCheck p c S y K g x q v

noncomputable def packageWitnessInputs : Fin 5 → UniformBoundedFunction.{u} 9 :=
  ![.var 0, .unpairLeft (.unpairRight (.var 7)), .unpairLeft (.var 7),
    .unpairRight (.unpairRight (.var 7)), .var 8]

theorem eval_packageWitnessInputs (v : Fin 9 → M) :
    (fun j ↦ (packageWitnessInputs.{u} j).eval v) =
      ![v 0, mUnpair1 (mUnpair2 (v 7)), mUnpair1 (v 7),
        mUnpair2 (mUnpair2 (v 7)), v 8] := by
  ext j
  fin_cases j <;> rfl

noncomputable def packageMatrix : UniformBoundedPredicate.{u} 9 :=
  let a : UniformBoundedFunction.{u} 9 := .unpairLeft (.var 7)
  let r : UniformBoundedFunction.{u} 9 := .unpairLeft (.unpairRight (.var 7))
  (UniformBoundedPredicate.lt (.var 6) (.var 3)).and ((UniformBoundedPredicate.lt r (.var 2)).and
    ((UniformBoundedPredicate.lt a (.var 1)).and ((UniformBoundedPredicate.eq (.seq (.var 4) (.var 5) r) (.var 6)).and
      (Randomness.universalGraphMatrix.comp packageWitnessInputs))))

theorem packageMatrix_eval (v : Fin 9 → M) :
    packageMatrix.{u}.eval v ↔
      PackageCheck (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
  simp only [packageMatrix, UniformBoundedPredicate.eval_and,
    UniformBoundedPredicate.eval_lt, UniformBoundedPredicate.eval_eq,
    UniformBoundedPredicate.eval_comp, UniformBoundedFunction.eval_var,
    UniformBoundedFunction.eval_unpairLeft, UniformBoundedFunction.eval_unpairRight,
    UniformBoundedFunction.eval_seq, eval_packageWitnessInputs]
  rfl

theorem packageCheck_delta0 (hI0 : ModelsISigma 0 M ∅) :
    Delta0Definable (fun v : Fin 9 → M ↦
      PackageCheck (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) := by
  exact (Delta0Definable.of_formula packageMatrix.formula packageMatrix.delta0).congr
    (fun v ↦ (packageMatrix.holds_iff hI0 v).trans (packageMatrix_eval v))

theorem package_iff (p c S y K g x q : M) :
    Package p c S y K g x q ↔
      x < y ∧ mUnpair1 (mUnpair2 q) < S ∧ mUnpair1 q < c ∧
        seqAt K g (mUnpair1 (mUnpair2 q)) = x ∧
          GraphWitness p (mUnpair1 (mUnpair2 q)) (mUnpair1 q)
            (mUnpair2 (mUnpair2 q)) := by
  constructor
  · intro h
    have hz := h 0
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun v ↦ (h v).2.2.2.2⟩
  · rintro ⟨hx, hr, ha, hg, hw⟩ v
    exact ⟨hx, hr, ha, hg, hw v⟩

theorem package_pair (hI0 : ModelsISigma 0 M ∅)
    (p c S y K g x a r w : M) :
    Package p c S y K g x (mPair a (mPair r w)) ↔
      x < y ∧ r < S ∧ a < c ∧ seqAt K g r = x ∧ GraphWitness p r a w := by
  simp only [package_iff, mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem package_pi1 (hI0 : ModelsISigma 0 M ∅) (p c S y K g : M) :
    PiDefinable 1 (fun v : Fin 2 → M ↦ Package p c S y K g (v 0) (v 1)) := by
  have h : Delta0Definable (fun v : Fin 3 → M ↦
      PackageCheck p c S y K g (v 0) (v 1) (v 2)) :=
    (packageCheck_delta0 hI0).comp
      ![fun _ ↦ p, fun _ ↦ c, fun _ ↦ S, fun _ ↦ y, fun _ ↦ K, fun _ ↦ g,
        fun v : Fin 3 → M ↦ v 0, fun v ↦ v 1, fun v ↦ v 2]
      (by intro j; fin_cases j
          · exact .const p
          · exact .const c
          · exact .const S
          · exact .const y
          · exact .const K
          · exact .const g
          · exact .var 0
          · exact .var 1
          · exact .var 2)
  exact (h.pi 1).all

def LeastPackage (p c S y K g x a : M) : Prop :=
  ∃ q, IsLeastRelWitness (Package p c S y K g) x q ∧ mUnpair1 q = a

theorem leastPackage_functional {p c S y K g x a a' : M}
    (h : LeastPackage p c S y K g x a) (h' : LeastPackage p c S y K g x a') :
    a = a' := by
  obtain ⟨q, hq, hqa⟩ := h
  obtain ⟨q', hq', hqa'⟩ := h'
  rw [← hqa, ← hqa', hq.unique hq']

theorem leastPackage_bound {p c S y K g x a : M}
    (h : LeastPackage p c S y K g x a) : x < y ∧ a < c := by
  obtain ⟨q, hq, rfl⟩ := h
  have hp := (package_iff p c S y K g x q).mp hq.1
  exact ⟨hp.1, hp.2.2.1⟩

theorem leastPackage_domain (hI : ModelsFirstOrderISigma 1 M)
    (p c S y K g x : M) :
    (∃ a, LeastPackage p c S y K g x a) ↔
      x < y ∧ ∃ r < S, ∃ a < c, seqAt K g r = x ∧ Randomness.UniversalGraph r a p := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  constructor
  · rintro ⟨a, q, hq, _ha⟩
    obtain ⟨hx, hr, ha, hg, hw⟩ := (package_iff p c S y K g x q).mp hq.1
    exact ⟨hx, mUnpair1 (mUnpair2 q), hr, mUnpair1 q, ha, hg,
      (exists_graphWitness_iff hI0 p _ _).mp ⟨mUnpair2 (mUnpair2 q), hw⟩⟩
  · rintro ⟨hx, r, hr, a, ha, hg, hgraph⟩
    obtain ⟨w, hw⟩ := (exists_graphWitness_iff hI0 p r a).mpr hgraph
    have hpack : Package p c S y K g x (mPair a (mPair r w)) :=
      (package_pair hI0 p c S y K g x a r w).mpr ⟨hx, hr, ha, hg, hw⟩
    obtain ⟨q, hq⟩ := exists_leastRelWitness hI (package_pi1 hI0 p c S y K g) x
      ⟨mPair a (mPair r w), hpack⟩
    exact ⟨mUnpair1 q, q, hq, rfl⟩

theorem leastPackage_injective (hI0 : ModelsISigma 0 M ∅)
    {p c S y K g x x' a : M}
    (hinj : ∀ r r' b, b < c → Randomness.UniversalGraph r b p →
      Randomness.UniversalGraph r' b p → r = r')
    (h : LeastPackage p c S y K g x a) (h' : LeastPackage p c S y K g x' a) :
    x = x' := by
  obtain ⟨q, hq, hqa⟩ := h
  obtain ⟨q', hq', hqa'⟩ := h'
  obtain ⟨_hx, _hr, ha, hg, hw⟩ := (package_iff p c S y K g x q).mp hq.1
  obtain ⟨_hx', _hr', _ha', hg', hw'⟩ := (package_iff p c S y K g x' q').mp hq'.1
  have hgr := (exists_graphWitness_iff hI0 p _ _).mp ⟨mUnpair2 (mUnpair2 q), hw⟩
  have hgr' := (exists_graphWitness_iff hI0 p _ _).mp ⟨mUnpair2 (mUnpair2 q'), hw'⟩
  rw [hqa] at ha hgr
  rw [hqa'] at hgr'
  have hr := hinj _ _ a ha hgr hgr'
  exact hg.symm.trans ((congrArg (seqAt K g) hr).trans hg')

end Pigeonhole_Principle.RandomBlock
