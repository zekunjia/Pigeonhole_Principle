module

public import Pigeonhole_Principle.SourcePartitionSystems
public import Pigeonhole_Principle.WitnessSystemExtensions

@[expose] public section

namespace Pigeonhole_Principle.PartitionSystem

open ExpArith

universe u

variable {n : ℕ} {M N : Type u} [ExpArith M] [ExpArith N]

theorem map_domain_iff (P : PartitionSystem n M) {e : M → N}
    (he : IsSigmaElementary (n + 1) e)
    (hM0 : ModelsISigma 0 M ∅) (hN0 : ModelsISigma 0 N ∅) (x : N) :
    (P.system.map he).Mem x ↔
      ∃ u v : N, u < v ∧ v < e P.size ∧ mPair u v = x := by
  let σ : Fin 2 → Fin 4 := ![2, 3]
  let ψ : FOFormula 4 :=
    ((L2Formula.lt (.var 3) (.var 0)).and (bitMEqFormula (.var 1) (.var 3) .one)).iff
      (SourcePartition.domainFormula.renameVars σ)
  have hψ : ψ.IsSigma0 :=
    ((L2Formula.IsSigma0.lt _ _).and (isSigma0_bitMEqFormula _ _ _)).iff
      (SourcePartition.domainFormula_bounded.renameVars σ)
  have hsem (Q : Type u) [ExpArith Q] (hQ0 : ModelsISigma 0 Q ∅) (b A s : Q) :
      FOHolds ψ.all ![b, A, s] ↔
        ∀ z : Q, (z < b ∧ bitM A z = 1) ↔ SourcePartition.PairDomain s z := by
    change ψ.all.Holds _ (emptySetAssignment Q) ↔ _
    rw [L2Formula.holds_all]
    apply forall_congr'
    intro z
    have hv : Fin.snoc ![b, A, s] z ∘ σ = ![s, z] := by
      ext i
      fin_cases i <;> rfl
    simp only [ψ, L2Formula.holds_iff, L2Formula.holds_and, L2Formula.holds_lt,
      holds_bitMEqFormula_iff hQ0, L2Term.eval_var, L2Term.eval_one,
      L2Formula.holds_renameVars, hv]
    exact iff_congr Iff.rfl (SourcePartition.domainFormula_iff hQ0 s z)
  have hsource : FOHolds ψ.all ![P.system.bound, P.system.code, P.size] :=
    (hsem M hM0 _ _ _).mpr P.domain_iff
  have htarget := (he.pi_of_le (Nat.succ_le_succ (Nat.zero_le n))
    (L2Formula.IsPi.all (L2Formula.IsPi.of_isSigma hψ))
    ![P.system.bound, P.system.code, P.size]).mp hsource
  have hv : e ∘ ![P.system.bound, P.system.code, P.size] =
      ![e P.system.bound, e P.system.code, e P.size] := by
    ext i
    fin_cases i <;> rfl
  rw [hv] at htarget
  exact (hsem N hN0 _ _ _).mp htarget x

end Pigeonhole_Principle.PartitionSystem
