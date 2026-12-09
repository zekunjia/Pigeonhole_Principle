module

public import Pigeonhole_Principle.CertifiedRankTables

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {n : ℕ} {M : Type*} [ExpArith M]

def TablePredecessor (S : WitnessSystem n M) (W T z x u : M) : Prop :=
  bitM S.code u = 1 ∧ ∃ t < W, mPair t u < mPair z x ∧ bitM T (mPair u t) = 1

def RankCertificateCheck (S : WitnessSystem n M) (x y W T z D : M) : Prop :=
  S.Mem x ∧ z < W ∧ mPair z x < W ∧ bitM T (mPair x z) = 1 ∧
    (∀ t < z, bitM T (mPair x t) ≠ 1) ∧ D < exp2 S.bound ∧
      (∀ u < S.bound, bitM D u = 1 ↔ TablePredecessor S W T z x u) ∧
        cardMask S.bound D = y

theorem delta0_tablePredecessor (hI0 : ModelsISigma 0 M ∅) (S : WitnessSystem n M) :
    Delta0Definable (fun v : Fin 5 → M ↦ TablePredecessor S (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hB : Delta0Definable (fun v : Fin 6 → M ↦
      mPair (v 5) (v 4) < mPair (v 2) (v 3) ∧ bitM (v 1) (mPair (v 4) (v 5)) = 1) :=
    ((Delta0Function.pair hI0 (.var 5) (.var 4)).lt
      (.pair hI0 (.var 2) (.var 3))).and
        ((Delta0Function.bit hI0 (.var 1) (.pair hI0 (.var 4) (.var 5))).eq (.const 1))
  exact ((Delta0Function.bit hI0 (.const S.code) (.var 4)).eq (.const 1)).and
    (hB.bounded_ex (.var 0))

theorem delta0_rankCertificateCheck (hI0 : ModelsISigma 0 M ∅) (S : WitnessSystem n M) :
    Delta0Definable (fun v : Fin 6 → M ↦
      RankCertificateCheck S (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  have hMem : Delta0Definable (fun v : Fin 6 → M ↦ S.Mem (v 0)) :=
    ((Delta0Function.var 0).lt (.const S.bound)).and
      ((Delta0Function.bit hI0 (.const S.code) (.var 0)).eq (.const 1))
  have hMin : Delta0Definable (fun v : Fin 6 → M ↦
      ∀ t < v 4, bitM (v 3) (mPair (v 0) t) ≠ 1) :=
    (((Delta0Function.bit hI0 (.var 3) (.pair hI0 (.var 0) (.var 6))).eq (.const 1)).not).bounded_all (.var 4)
  have hExact : Delta0Definable (fun v : Fin 6 → M ↦
      ∀ u < S.bound, bitM (v 5) u = 1 ↔ TablePredecessor S (v 2) (v 3) (v 4) (v 0) u) :=
    (((Delta0Function.bit hI0 (.var 5) (.var 6)).eq (.const 1)).iff
      ((delta0_tablePredecessor hI0 S).reindex ![2, 3, 4, 0, 6])).bounded_all (.const S.bound)
  exact hMem.and (((Delta0Function.var 4).lt (.var 2)).and
    (((Delta0Function.pair hI0 (.var 4) (.var 0)).lt (.var 2)).and
      (((Delta0Function.bit hI0 (.var 3) (.pair hI0 (.var 0) (.var 4))).eq (.const 1)).and
        (hMin.and (((Delta0Function.var 5).lt (.const (exp2 S.bound))).and
          (hExact.and ((Delta0Function.card hI0 (.const S.bound) (.var 5)).eq (.var 1))))))))

theorem tablePredecessor_iff (hI0 : ModelsISigma 0 M ∅) (S : WitnessSystem n M)
    {W T z x u : M} (hT : RankTableExact S W T) (hkey : mPair z x < W)
    (hu : u < S.bound) :
    TablePredecessor S W T z x u ↔ WitnessPredecessor S.Rel S.code (mPair z x) u := by
  constructor
  · rintro ⟨hbit, t, ht, htu, hTbit⟩
    exact ⟨hbit, t, lt_of_le_of_lt (le_mPair_left hI0 _ _) htu, htu,
      (hT u ⟨hu, hbit⟩ t ht).mp hTbit⟩
  · rintro ⟨hbit, t, ht, htu, hrel⟩
    exact ⟨hbit, t, lt_trans ht hkey, htu, (hT u ⟨hu, hbit⟩ t (lt_trans ht hkey)).mpr hrel⟩

theorem RankCertificateCheck.rankRelation (hI0 : ModelsISigma 0 M ∅)
    {S : WitnessSystem n M} {x y W T z D : M}
    (hT : RankTableExact S W T) (hc : RankCertificateCheck S x y W T z D) :
    WitnessRankRelation S.Rel S.bound S.code x y := by
  obtain ⟨hx, hz, hkey, hbit, hmin, hD, hpred, hcard⟩ := hc
  refine ⟨hx.1, hx.2, z, D, ⟨(hT x hx z hz).mp hbit, ?_⟩, hD, ?_, hcard⟩
  · intro t ht hrel
    exact hmin t ht ((hT x hx t (lt_trans ht hz)).mpr hrel)
  · intro u hu
    exact (hpred u hu).trans (tablePredecessor_iff hI0 S hT hkey hu)

theorem exists_rankCertificateCheck (hI : ModelsFirstOrderISigma n M)
    (S : WitnessSystem n M) (hTotal : S.Total) (B W T : M)
    (hT : RankTableExact S W T) (hW : mPair B S.bound < W)
    {x : M} (hx : S.Mem x) (hb : ∃ w < B, S.Rel x w) :
    ∃ z < B, ∃ D < exp2 S.bound,
      RankCertificateCheck S x
        (witnessRank hI S.pi_relation S.bound S.code (fun x hx hbit ↦ hTotal x ⟨hx, hbit⟩) x)
        W T z D := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  let z := leastRelWitness hI S.pi_relation x
  have hz : z < B := by
    obtain ⟨w, hw, hr⟩ := hb
    exact lt_of_le_of_lt (leastRelWitness_le hI S.pi_relation hr) hw
  have hkey : mPair z x < W :=
    lt_of_le_of_lt ((mPair_mono_left hI0 hz.le).trans (mPair_mono_right hI0 hx.1.le)) hW
  have hzW : z < W := lt_of_le_of_lt (le_mPair_left hI0 z x) hkey
  have ht : ∀ x < S.bound, bitM S.code x = 1 → ∃ z, S.Rel x z :=
    fun x hx hbit ↦ hTotal x ⟨hx, hbit⟩
  have hr := (witnessRankRelation_iff hI S.pi_relation ht x
    (witnessRank hI S.pi_relation S.bound S.code ht x)).mpr ⟨hx.1, hx.2, rfl⟩
  obtain ⟨_hx, _hbit, z', D, hleast, hD, hpred, hcard⟩ := hr
  have hzz : z' = z := hleast.unique (leastRelWitness_spec hI S.pi_relation (hTotal x hx))
  subst z'
  refine ⟨z, hz, D, hD, hx, hzW, hkey, (hT x hx z hzW).mpr hleast.1,
    fun t ht hbit ↦ hleast.2 t ht ((hT x hx t (lt_trans ht hzW)).mp hbit), hD, ?_, hcard⟩
  intro u hu
  exact (hpred u hu).trans (tablePredecessor_iff hI0 S hT hkey hu).symm

end Pigeonhole_Principle
