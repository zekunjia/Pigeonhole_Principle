module

public import Pigeonhole_Principle.OracleCounterArithmeticRoutines

@[expose] public section

set_option maxHeartbeats 1500000

namespace Pigeonhole_Principle.OracleCounter

open ExpArith

universe u

def fourRegisters {r : ℕ} (b : ℕ) (h : b + 4 ≤ r) : Fin 4 ↪ Fin r where
  toFun := fun i ↦ ⟨b + i.val, by omega⟩
  inj' := by intro i j hij; apply Fin.ext; have hh := congrArg Fin.val hij; dsimp at hh; omega

@[simp] theorem fourRegisters_val {r : ℕ} (b : ℕ) (h : b + 4 ≤ r) (i : Fin 4) :
    (fourRegisters b h i).val = b + i.val := rfl

theorem below_ne_fourRegisters {r : ℕ} (b : ℕ) (h : b + 4 ≤ r)
    (i : Fin r) (hi : i.val < b) (j : Fin 4) : i ≠ fourRegisters b h j := by
  intro he
  have hv := congrArg Fin.val he
  simp only [fourRegisters_val] at hv
  omega

namespace Routine

theorem exists_termRoutine {m : ℕ} (t : L2Term m) :
    ∃ (s : ℕ) (hs : 0 < s),
      ∀ (r b : ℕ) (hr : b + s ≤ r) (V : Fin m → Fin r),
        (∀ i, (V i).val < b) → ∃ R : Routine r,
          ∀ {M : Type u} [ExpArith M] (Z : Set M), ModelsOracleISigma 1 M Z →
            ∀ v : Fin r → M,
              ComputesAt Z R ⟨b, by omega⟩ v (t.eval (fun i ↦ v (V i))) := by
  induction t with
  | var i =>
    refine ⟨2, by decide, ?_⟩
    intro r b hr V hV
    let out : Fin r := ⟨b, by omega⟩
    let tmp : Fin r := ⟨b + 1, by omega⟩
    have hso : V i ≠ out := by intro h; have hh := congrArg Fin.val h; dsimp [out] at hh; have := hV i; omega
    have hst : V i ≠ tmp := by intro h; have hh := congrArg Fin.val h; dsimp [tmp] at hh; have := hV i; omega
    have hot : out ≠ tmp := by intro h; have hh := congrArg Fin.val h; dsimp [out, tmp] at hh; omega
    refine ⟨copy (V i) out tmp, ?_⟩
    intro M _ Z hI v
    refine ⟨Function.update (Function.update v out (v (V i))) tmp 0,
      Runs.copy hI (V i) out tmp hso hst hot v, ?_, ?_⟩
    · change Function.update (Function.update v out (v (V i))) tmp 0 out = v (V i)
      simp only [Function.update_of_ne hot, Function.update_self]
    · exact (PreservesBelow.update b v out (v (V i)) le_rfl).trans
        (PreservesBelow.update b _ tmp 0 (by dsimp [tmp]; omega))
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro r b hr V _hV
    let out : Fin r := ⟨b, by omega⟩
    refine ⟨clear out, ?_⟩
    intro M _ Z hI v
    exact ⟨Function.update v out 0, Runs.clear hI out v, Function.update_self _ _ _,
      PreservesBelow.update b v out 0 le_rfl⟩
  | one =>
    refine ⟨1, by decide, ?_⟩
    intro r b hr V _hV
    let out : Fin r := ⟨b, by omega⟩
    refine ⟨(clear out).seq (inc out), ?_⟩
    intro M _ Z hI v
    have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
      (ModelsOracleISigma.firstOrder hI.zero)
    have hrun := (Runs.clear hI out v).seq hI (runs_inc hI0 Z out (Function.update v out 0))
    refine ⟨Function.update v out 1, ?_, Function.update_self _ _ _,
      PreservesBelow.update b v out 1 le_rfl⟩
    simpa only [Function.update_self, zero_add, Function.update_idem] using hrun
  | add t u iht ihu =>
    obtain ⟨s, hs, iht⟩ := iht
    obtain ⟨s', hs', ihu⟩ := ihu
    refine ⟨s + s' + 5, by omega, ?_⟩
    intro r b hr V hV
    let out : Fin r := ⟨b, by omega⟩
    let out' : Fin r := ⟨b + 1, by omega⟩
    have hne : out' ≠ out := by intro h; have hh := congrArg Fin.val h; dsimp [out', out] at hh; omega
    obtain ⟨A, hA⟩ := iht r b (by omega) V hV
    obtain ⟨B, hB⟩ := ihu r (b + 1) (by omega) V (fun i ↦ by have := hV i; omega)
    refine ⟨A.seq (B.seq (move out' out)), ?_⟩
    intro M _ Z hI v
    obtain ⟨v₁, hA', hvalA, hframeA⟩ := hA Z hI v
    obtain ⟨v₂, hB', hvalB, hframeB⟩ := hB Z hI v₁
    change PreservesBelow b v v₁ at hframeA
    change PreservesBelow (b + 1) v₁ v₂ at hframeB
    have henv := hframeA.assignment V hV
    rw [henv] at hvalB
    have hleft : v₂ out = t.eval (fun i ↦ v (V i)) :=
      (hframeB out (by dsimp [out]; omega)).trans hvalA
    let w := Function.update (Function.update v₂ out' 0) out (v₂ out + v₂ out')
    refine ⟨w, hA'.seq hI (hB'.seq hI (Runs.move hI out' out hne v₂)), ?_, ?_⟩
    · change Function.update (Function.update v₂ out' 0) out (v₂ out + v₂ out') out = _
      rw [Function.update_self, hleft, hvalB]
      rfl
    · exact ((hframeA.trans (hframeB.mono (by omega))).trans
        (PreservesBelow.update b v₂ out' 0 (by dsimp [out']; omega))).trans
          (PreservesBelow.update b _ out _ le_rfl)
  | mul t u iht ihu =>
    obtain ⟨s, hs, iht⟩ := iht
    obtain ⟨s', hs', ihu⟩ := ihu
    refine ⟨s + s' + 5, by omega, ?_⟩
    intro r b hr V hV
    let out : Fin r := ⟨b, by omega⟩
    let out' : Fin r := ⟨b + 1, by omega⟩
    let a := fourRegisters b (show b + 4 ≤ r by omega)
    obtain ⟨A, hA⟩ := iht r b (by omega) V hV
    obtain ⟨B, hB⟩ := ihu r (b + 1) (by omega) V (fun i ↦ by have := hV i; omega)
    refine ⟨A.seq (B.seq (multiply a)), ?_⟩
    intro M _ Z hI v
    obtain ⟨v₁, hA', hvalA, hframeA⟩ := hA Z hI v
    obtain ⟨v₂, hB', hvalB, hframeB⟩ := hB Z hI v₁
    change PreservesBelow b v v₁ at hframeA
    change PreservesBelow (b + 1) v₁ v₂ at hframeB
    have henv := hframeA.assignment V hV
    rw [henv] at hvalB
    have hleft : v₂ out = t.eval (fun i ↦ v (V i)) :=
      (hframeB out (by dsimp [out]; omega)).trans hvalA
    obtain ⟨w, hmul, hw, _hc, _ht, hframe⟩ := Runs.multiply hI a v₂
    refine ⟨w, hA'.seq hI (hB'.seq hI hmul), ?_, ?_⟩
    · change w (a 0) = _
      rw [hw]
      change v₂ out * v₂ out' = _
      rw [hleft, hvalB]
      rfl
    · apply (hframeA.trans (hframeB.mono (by omega))).trans
      intro i hi
      exact hframe i (below_ne_fourRegisters b _ i hi 0)
        (below_ne_fourRegisters b _ i hi 2) (below_ne_fourRegisters b _ i hi 3)
  | exp2 t ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨s + 4, by omega, ?_⟩
    intro r b hr V hV
    let a := fourRegisters b (show b + 4 ≤ r by omega)
    obtain ⟨A, hA⟩ := ih r b (by omega) V hV
    refine ⟨A.seq (powerTwo a), ?_⟩
    intro M _ Z hI v
    obtain ⟨v₁, hA', hvalA, hframeA⟩ := hA Z hI v
    obtain ⟨w, hp, hw, _hc, _ht, _hb, hframe⟩ := Runs.powerTwo hI a v₁
    refine ⟨w, hA'.seq hI hp, ?_, ?_⟩
    · change w (a 0) = _
      rw [hw]
      change exp2 (v₁ ⟨b, by omega⟩) = _
      rw [hvalA]
      rfl
    · apply hframeA.trans
      intro i hi
      exact hframe i (below_ne_fourRegisters b _ i hi 0)
        (below_ne_fourRegisters b _ i hi 1) (below_ne_fourRegisters b _ i hi 2)
        (below_ne_fourRegisters b _ i hi 3)

end Routine

end Pigeonhole_Principle.OracleCounter
