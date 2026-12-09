module

public import Pigeonhole_Principle.UniversalSequenceDecisionTree
public import Pigeonhole_Principle.BinaryCylinderCounting
public import Pigeonhole_Principle.PairBoundArithmetic

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

open ExpArith BinaryString

variable {M : Type*} [ExpArith M]

private def Live (R : M → M → Prop) (n s : M) : Prop :=
  ∀ c : M, ∃ b a : M, c ≤ b ∧ R b a ∧ Prefix (BinaryString.mk n s) (BinaryString.mk b a)

private theorem live_definable (hI0 : ModelsISigma 0 M ∅) (R : M → M → Prop)
    (hr : FirstOrderDefinable (fun v : Fin 2 → M ↦ R (v 0) (v 1))) :
    FirstOrderDefinable (fun v : Fin 2 → M ↦ Live R (v 0) (v 1)) := by
  have pre : FirstOrderDefinable (fun v : Fin 5 → M ↦
      Prefix (BinaryString.mk (v 0) (v 1)) (BinaryString.mk (v 3) (v 4))) :=
    (FirstOrderDefinable.of_delta0 (prefix_definable hI0)).comp
      ![fun v : Fin 5 → M ↦ BinaryString.mk (v 0) (v 1),
        fun v : Fin 5 → M ↦ BinaryString.mk (v 3) (v 4)] (by
      intro i; fin_cases i
      · exact .of_delta0 (.pair hI0 (.var 0) (.var 1))
      · exact .of_delta0 (.pair hI0 (.var 3) (.var 4)))
  have bound : FirstOrderDefinable (fun v : Fin 5 → M ↦ v 2 ≤ v 3) :=
    .of_delta0 ((Delta0Function.var 2).le (.var 3))
  exact (bound.and ((hr.reindex ![3,4]).and pre)).ex.ex.all.congr (fun _ ↦ Iff.rfl)

private theorem children (hI0 : ModelsISigma 0 M ∅) {n s u : M}
    (h : Prefix (BinaryString.mk n s) (BinaryString.mk (n+1) u)) :
    u = 2*s ∨ u = 2*s+1 := by
  have hu : u < exp2 (n+1) := by simpa [Valid,length_mk hI0,value_mk hI0] using h.2.1
  obtain ⟨r,hr,eq⟩ := (prefix_at_level_iff hI0 hu (by
    rw [length_mk hI0]; exact le_self_add)).mp h
  have rem : subM (n+1) n = 1 := (subM_eq_iff le_self_add).mpr rfl
  rw [length_mk hI0,rem] at hr eq
  simp only [exp2_one,value_mk hI0] at hr eq
  rcases (lt_two_iff r).mp hr with rfl | rfl
  · exact Or.inl (by simpa using eq)
  · exact Or.inr eq

private theorem intermediate (hI0 : ModelsISigma 0 M ∅) {n s b a : M}
    (pre : Prefix (BinaryString.mk n s) (BinaryString.mk b a)) (hl : n+1 ≤ b) :
    ∃ u : M, (u = 2*s ∨ u = 2*s+1) ∧ Prefix (BinaryString.mk (n+1) u) (BinaryString.mk b a) := by
  let τ := BinaryString.mk b a
  let ρ := restrict τ (n+1)
  have long : n+1 ≤ length τ := by simpa [τ,length_mk hI0] using hl
  have rp : Prefix ρ τ := restrict_prefix hI0 pre.2.1 long
  have len : length ρ = n+1 := length_restrict hI0 _ _
  have mid : Prefix (BinaryString.mk n s) ρ := by
    rcases pre.comparable rp with h | h
    · exact h
    · have bad := h.2.2.1
      rw [len,length_mk hI0] at bad
      exact (not_le_of_gt (ExpArith.lt_add_one n) bad).elim
  have rewrite : BinaryString.mk (n+1) (value ρ) = ρ :=
    len ▸ mk_length_value hI0 ρ
  exact ⟨value ρ,children hI0 (rewrite.symm ▸ mid),rewrite.symm ▸ rp⟩

private theorem live_children (hI0 : ModelsISigma 0 M ∅) (R : M → M → Prop) {n s : M}
    (live : Live R n s) : Live R (n+1) (2*s) ∨ Live R (n+1) (2*s+1) := by
  classical
  by_contra no
  obtain ⟨c₀,none₀⟩ := not_forall.mp (show ¬Live R (n+1) (2*s) from fun h ↦ no (.inl h))
  obtain ⟨c₁,none₁⟩ := not_forall.mp (show ¬Live R (n+1) (2*s+1) from fun h ↦ no (.inr h))
  obtain ⟨b,a,hb,ok,pre⟩ := live (max (n+1) (max c₀ c₁))
  have lower := (le_max_right (n+1) (max c₀ c₁)).trans hb
  obtain ⟨u,choose,hu⟩ := intermediate hI0 pre ((le_max_left ..).trans hb)
  rcases choose with rfl | rfl
  · exact none₀ ⟨b,a,(le_max_left ..).trans lower,ok,hu⟩
  · exact none₁ ⟨b,a,(le_max_right ..).trans lower,ok,hu⟩

private theorem live_parent (hI0 : ModelsISigma 0 M ∅) (R : M → M → Prop) {n u : M}
    (live : Live R (n+1) u) : ∃ s, Live R n s ∧ (u = 2*s ∨ u = 2*s+1) := by
  let τ := BinaryString.mk (n+1) u
  let ρ := restrict τ n
  obtain ⟨_,_,_,_,p⟩ := live 0
  have bound : n ≤ length τ := by simp [τ,length_mk hI0]
  have pre : Prefix ρ τ := restrict_prefix hI0 p.1 bound
  have len : length ρ = n := length_restrict hI0 _ _
  have rewrite : BinaryString.mk n (value ρ) = ρ := len ▸ mk_length_value hI0 ρ
  have hpre : Prefix (BinaryString.mk n (value ρ)) τ := rewrite.symm ▸ pre
  refine ⟨value ρ,?_,children hI0 hpre⟩
  intro c
  obtain ⟨b,a,lb,ok,p⟩ := live c
  exact ⟨b,a,lb,ok,hpre.trans p⟩

theorem exists_definable_assignment (hPA : ModelsFirstOrderPA M) (R : M → M → Prop)
    (hr : FirstOrderDefinable (fun v : Fin 2 → M ↦ R (v 0) (v 1)))
    (consistent : ∀ b, ∃ a < exp2 b, R b a) :
    ∃ X : Set M, FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X) ∧
      ∀ n B : M, ∃ b a : M, B ≤ b ∧ n ≤ b ∧ a < exp2 b ∧ R b a ∧
        ∀ i < n, BinaryString.bit (BinaryString.mk b a) i = 1 ↔ i ∈ X := by
  have hI0 : ModelsISigma 0 M ∅ := hPA.isSigma0
  have root : Live R 0 0 := by
    intro c
    obtain ⟨a,ha,ok⟩ := consistent c
    exact ⟨c,a,le_rfl,ok,prefix_empty hI0 (valid_mk hI0 ha)⟩
  obtain ⟨X,hX,branch⟩ := exists_definable_decision_set hPA (Live R) (live_definable hI0 R hr)
    root (fun _ _ ↦ live_children hI0 R) (fun _ _ ↦ live_parent hI0 R)
  refine ⟨X,hX,fun n B ↦ ?_⟩
  obtain ⟨s,_,live,pre⟩ := branch n
  obtain ⟨b,a,hB,ok,p⟩ := live B
  refine ⟨b,a,hB,by simpa only [length_mk hI0] using p.2.2.1,?_,ok,?_⟩
  · simpa only [Valid,length_mk hI0,value_mk hI0] using p.2.1
  · intro i hi
    have hil : i < BinaryString.length (BinaryString.mk n s) := by simpa only [length_mk hI0] using hi
    rw [← p.2.2.2 i hil]
    exact pre.2 i hil

end Pigeonhole_Principle.UniversalSequence.Ground
