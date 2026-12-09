module

public import Pigeonhole_Principle.PairChainResults
public import Pigeonhole_Principle.ResolvedPairRamsey
public import Pigeonhole_Principle.RamseyTowerBounds

@[expose] public section

namespace Pigeonhole_Principle.PairSchedule

open ExpArith

universe u

variable {n : ℕ} {A : Type u} [ExpArith A] [Countable A]
  (hn : 1 ≤ n) (hA : ModelsFirstOrderISigma n A) (δ β : A) (hβ : TowerBudget δ β)

theorem limit_modelsFRT (hδ : ∀ m : ℕ, (m : A) < δ) :
    ModelsFRT 2 (n + 1) (chain hn hA δ β hβ).Limit := by
  let C := chain hn hA δ β hβ
  let e : A → C.Limit := C.of 0
  have he : IsSigmaElementary (n + 1) e := C.of_elementary 0
  have hK : ModelsFirstOrderISigma n C.Limit := limit_induction hn hA δ β hβ
  have hK0 : ModelsISigma 0 C.Limit ∅ := (modelsFirstOrderISigma_iff 0 _).mp hK.zero
  have hK1 : ModelsFirstOrderISigma 1 C.Limit := hK.mono hn
  have hA1 : ModelsFirstOrderISigma 1 A := hA.mono hn
  have hcof : IsCofinalMap e := C.of_cofinal (transition_cofinal hn hA δ β hβ) 0
  intro p θ hθ k hk a
  obtain ⟨z, hz⟩ := hcof (a + k)
  let x := δ + z
  have hδx : δ ≤ x := le_self_add
  have hzx : z ≤ x := le_add_self
  have hax : a ≤ e x := le_self_add.trans (hz.trans (he.strictMono.monotone hzx))
  have hkx : k ≤ e x := le_add_self.trans (hz.trans (he.strictMono.monotone hzx))
  have hx : ∀ m : ℕ, (m : A) < x := nonstandard_of_le hδ hδx
  have hxK : ∀ m : ℕ, (m : C.Limit) < e x := fun m ↦ by
    simpa only [he.map_natCast] using he.strictMono (hx m)
  have hx2 : 2 ≤ x := by simpa only [Nat.cast_ofNat] using (hx 2).le
  let y := e (towerM hA1 β x)
  refine ⟨y, fun v hcolor ↦ ?_⟩
  obtain ⟨ρ, hρ, hρiff⟩ := exists_uniform_single_ex_of_sigma_succ.{u} hθ
  have hnormal (w : Fin (p + 3) → C.Limit) : FOHolds θ w ↔ FOHolds ρ.ex w := by
    simpa only [FOHolds, L2Formula.holds_ex] using
      hρiff C.Limit hK0 w (emptySetAssignment _)
  let T : PairTask n A C.Limit := ⟨p, ρ, hρ, v, k, x⟩
  rcases every_pairTask_handled hn hA δ β hβ T hx2 with hgood | hkilled
  · obtain ⟨B, H, _hH, hcard, hclique⟩ := hgood
    have htower : e (towerM hA1 3 x) = towerM hK1 3 (e x) := by
      have h3 : e (3 : A) = 3 := by simpa only [Nat.cast_ofNat] using he.map_natCast 3
      rw [IsSigmaElementary.map_towerM (he.mono (by omega)) hA1 hK1, h3]
    have hsize : ramseyBound 2 a k ≤ cardMask y H := by
      exact (ramseyBound_pairs_le_tower_three hK1 hxK hax hkx).trans (htower ▸ hcard)
    obtain ⟨c, i, hi, hcode, hbound, hinc, hhom⟩ :=
      resolvedPairClique_exists_homogeneous hK ρ hρ v k B y H a hk hclique hsize
    exact ⟨c, i, hi, hcode, hbound, hinc,
      fun j hj hja ↦ (hnormal _).mpr (hhom j hj hja)⟩
  · obtain ⟨s, t, hst, ht, hnone⟩ := hkilled
    have hmono : StrictMono (![s, t] : Fin 2 → C.Limit) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hbelow : ∀ j : Fin 2, ![s, t] j < y := by
      intro j
      fin_cases j
      · exact hst.trans ht
      · exact ht
    obtain ⟨i, ⟨hi, hθi⟩, _huniq⟩ := hcolor ![s, t] hmono hbelow
    obtain ⟨w, hw⟩ := (L2Formula.holds_ex _ _ _).mp ((hnormal _).mp hθi)
    apply False.elim (hnone i hi w ?_)
    have hvec : Fin.snoc (Fin.snoc (Fin.append v ![s, t]) i) w =
        Fin.append v ![s, t, i, w] := by
      simp only [← Fin.append_snoc]
      congr 1
      ext j
      fin_cases j <;> rfl
    simpa only [PairWitness, T, hvec, FOHolds] using hw

end Pigeonhole_Principle.PairSchedule
