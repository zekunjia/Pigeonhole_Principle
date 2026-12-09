module

public import Pigeonhole_Principle.SeparatorFrames
public import Pigeonhole_Principle.CountableChainSteps

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

open ExpArith Randomness

universe u

structure FrameTower (occ : FOFormula 1) where
  frame : ∀ n, Frame.{u} n
  step : ∀ n, FrameStep occ (frame n) (frame (n+1))

namespace FrameTower

variable {occ : FOFormula 1} (S : FrameTower.{u} occ)

abbrev chain : ArithmeticChain.{u} 1 := ArithmeticChain.ofSequence
  (fun i ↦ (S.frame i).Carrier) (fun i ↦ (S.step i).e) (fun i ↦ (S.step i).elementary)

theorem transition_succ (i : ℕ) (a : (S.frame i).Carrier) :
    S.chain.transition i (i+1) (Nat.le_succ i) a = (S.step i).e a := by
  change ArithmeticChain.sequenceTransition (fun n ↦ (S.frame n).Carrier) (fun n ↦ (S.step n).e) i (i+1) (Nat.le_succ i) a = _
  rw [ArithmeticChain.sequenceTransition_succ _ _ i i le_rfl,Function.comp_apply,
    ArithmeticChain.sequenceTransition_self]

theorem of_step (i : ℕ) (a : (S.frame i).Carrier) :
    S.chain.of (i+1) ((S.step i).e a) = S.chain.of i a := by
  rw [←S.transition_succ i a]
  exact S.chain.of_transition i (i+1) (Nat.le_succ i) a

theorem endChain : S.chain.IsEndChain := by
  apply S.chain.isEndChain_of_successor
  intro i x y h
  rw [S.transition_succ i x] at h
  obtain ⟨b,hb⟩ := (S.step i).initial x y h
  exact ⟨b,(S.transition_succ ..).trans hb⟩

theorem stageI (i : ℕ) : ModelsFirstOrderISigma 1 (S.chain.Model i) := ModelsFirstOrderPA.isSigma (S.frame i).pa 1

theorem limitI0 : ModelsISigma 0 S.chain.Limit ∅ :=
  (modelsFirstOrderISigma_iff 0 _).mp (ModelsFirstOrderISigma.zero (S.chain.limit_modelsISigma le_rfl S.stageI))

def z : S.chain.Limit := S.chain.of 0 (S.frame 0).z

theorem of_z (n : ℕ) : S.chain.of n (S.frame n).z = S.z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(S.step n).z_eq,S.of_step,ih]

noncomputable def row (r : ℕ) : RowCodes S.chain.Limit :=
  ((S.frame (r+1)).rows (Fin.last r)).map (S.chain.of_elementary (r+1))
    (S.chain.of_initial S.endChain _) (ModelsFirstOrderPA.isSigma0 (S.frame _).pa) S.limitI0

theorem scale_at {s : ℕ} (i : Fin s) :
    S.chain.of s ((S.frame s).rows i).scale = (S.row i.val).scale := by
  induction s with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [(S.step n).oldScale j,S.of_step]
      exact ih j

theorem mask_at {s : ℕ} (i : Fin s) (k : ℕ) :
    S.chain.of s (((S.frame s).rows i).mask k) = (S.row i.val).mask k := by
  induction s with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [(S.step n).oldMask j k,S.of_step]
      exact ih j

theorem above (n : ℕ) (x : (S.frame n).Carrier) :
    S.chain.of n x < (S.row n).scale := by
  rw [←S.of_step n x]
  exact (S.chain.of_lt_of (n+1) _ _).mpr ((S.step n).above x)

noncomputable def rows : Rows S.chain.Limit where
  scale r := (S.row r).scale
  distinct := (strictMono_nat_of_lt_succ (fun n ↦ S.above (n+1) ((S.frame (n+1)).rows (Fin.last n)).scale)).injective
  cofinal b := by
    obtain ⟨n,x,rfl⟩ := S.chain.exists_of b
    exact ⟨n,(S.above n x).le⟩
  fragment r k x a := Edge ((S.row r).mask k) x a
  grow := fun r _ _ h _ _ h' ↦ (S.row r).grow h h'
  partialInjection r k := (S.row r).compatible k
  cover r := (S.row r).cover

private theorem of_tag (i : ℕ) (z j x a : (S.frame i).Carrier) :
    S.chain.of i (tag z j x a) = tag (S.chain.of i z) (S.chain.of i j)
      (S.chain.of i x) (S.chain.of i a) := by
  have hp (b c : (S.frame i).Carrier) :
      S.chain.of i (mPair b c) = mPair (S.chain.of i b) (S.chain.of i c) :=
    IsSigmaElementary.map_mPair (S.chain.of_elementary i) (ModelsFirstOrderPA.isSigma0 (S.frame i).pa) S.limitI0 b c
  exact (hp _ _).trans (congrArg (mPair (S.chain.of i z))
    ((hp _ _).trans (congrArg (mPair (S.chain.of i j)) (hp _ _))))

private theorem from_stage (fresh : ∀ j x a, ¬ FOHolds occ ![tag (S.frame 0).z j x a]) :
    ∀ i (j x a : (S.frame i).Carrier), FOHolds occ ![tag (S.frame i).z j x a] →
      ∃ r k, S.chain.of i j = (S.row r).scale ∧ Edge ((S.row r).mask k) (S.chain.of i x) (S.chain.of i a)
  | 0, j, x, a, h => (fresh j x a h).elim
  | i+1, j, x, a, h => by
    rcases ((S.step i).append j x a).mp h with ⟨j',x',a',rfl,rfl,rfl,he⟩ | ⟨l,hj,he⟩
    · simp only [S.of_step]
      exact from_stage fresh i j' x' a' he
    · refine ⟨l.val,i-l.val,hj ▸ S.scale_at l,?_⟩
      rw [←S.mask_at l]
      exact (edge_map (S.chain.of_elementary _) (ModelsFirstOrderPA.isSigma0 (S.frame _).pa) S.limitI0 ..).mpr he

private theorem to_occ (hocc : occ.IsSigma 2) (r k : ℕ) {x a : S.chain.Limit}
    (edge : Edge ((S.row r).mask k) x a) :
    FOHolds occ ![tag S.z (S.row r).scale x a] := by
  let s := r+k
  let i : Fin (s+1) := ⟨r, by dsimp [s]; omega⟩
  have hdiff : s-i.val = k := by dsimp [s,i]; omega
  have mask := S.mask_at i k
  change S.chain.of (s+1) (((S.frame (s+1)).rows i).mask k) = (S.row r).mask k at mask
  rw [←mask] at edge
  obtain ⟨x',a',rfl,rfl,hedge⟩ :=
    (edge_in_image (S.chain.of_elementary (s+1)) (S.chain.of_initial S.endChain _)
      (ModelsFirstOrderPA.isSigma0 (S.frame _).pa) S.limitI0 ..).mp edge
  let j := ((S.frame (s+1)).rows i).scale
  have hs : FOHolds occ ![tag (S.frame (s+1)).z j x' a'] :=
    ((S.step s).append j x' a').mpr (Or.inr ⟨i,rfl,hdiff ▸ hedge⟩)
  let q := tag (S.frame (s+1)).z j x' a'
  have hv : (S.chain.of (s+1)) ∘ ![q] = ![S.chain.of (s+1) q] := by ext l; fin_cases l; rfl
  have h := S.chain.sigma_succ_of_stage S.stageI hocc (s+1) ![q] hs
  rw [hv,show S.chain.of (s+1) q = tag S.z (S.row r).scale (S.chain.of (s+1) x') (S.chain.of (s+1) a') from by
    exact (S.of_tag (s+1) (S.frame (s+1)).z j x' a').trans
      (congrArg₂ (fun z j ↦ tag z j (S.chain.of (s+1) x') (S.chain.of (s+1) a')) (S.of_z _) (S.scale_at i))] at h
  exact h

theorem graph (hocc : occ.IsSigma 2) (fresh : ∀ j x a, ¬ FOHolds occ ![tag (S.frame 0).z j x a])
    (j x a : S.chain.Limit) :
    FOHolds (formula.{u} occ hocc) ![x,a,j,S.z] ↔ ∃ r k, j = (S.row r).scale ∧ Edge ((S.row r).mask k) x a := by
  constructor
  · intro h
    obtain ⟨n,w,hw⟩ := S.chain.exists_tuple ![x,a,j,S.z]
    obtain ⟨s,hn,hs⟩ := (S.chain.sigma_succ_iff_exists_stage S.stageI (formula_sigma occ hocc) n w).mp (hw ▸ h)
    let t := S.chain.transition n s hn ∘ w
    have ht : S.chain.of s ∘ t = ![x,a,j,S.z] := (S.chain.of_comp_transition n s hn w).trans hw
    have hz : t 3 = (S.frame s).z := S.chain.of_injective s ((congrFun ht 3).trans (S.of_z s).symm)
    have he : FOHolds occ ![tag (S.frame s).z (t 2) (t 0) (t 1)] := by
      apply (formula_iff occ hocc (ModelsFirstOrderPA.isSigma0 (S.frame s).pa) ..).mp
      have hvec : ![t 0,t 1,t 2,(S.frame s).z] = t := by ext i; fin_cases i <;> first | rfl | exact hz.symm
      exact (congrArg (FOHolds (formula.{u} occ hocc)) hvec).mpr hs
    have H := S.from_stage fresh s (t 2) (t 0) (t 1) he
    have heq (i : Fin 4) : S.chain.of s (t i) = (![x,a,j,S.z] : Fin 4 → _) i := congrFun ht i
    obtain ⟨r,k,hj,hedge⟩ := H
    exact ⟨r,k,(heq 2).symm.trans hj, by rwa [heq 0,heq 1] at hedge⟩
  · rintro ⟨r,k,rfl,he⟩
    exact (formula_iff occ hocc S.limitI0 ..).mpr (S.to_occ hocc r k he)

theorem countable_countermodel (hocc : occ.IsSigma 2)
    (fresh : ∀ j x a, ¬ FOHolds occ ![tag (S.frame 0).z j x a]) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      Countable N ∧ ModelsFirstOrderISigma 1 N ∧ ModelsGPHP 2 N ∧ ¬Sep (formula.{u} occ hocc) N := by
  obtain ⟨hI,hG⟩ := S.chain.sigma_one_union_modelsISigma_and_GPHP S.stageI S.endChain (fun i ↦ (S.step i).growth)
  have h := S.rows.safe_and_cofinal (formula.{u} occ hocc) S.z (S.graph hocc fresh)
  exact countable_separator_countermodel_of_model _ hI hG (fun hs ↦ hs S.z h)

noncomputable def build (F : Frame.{u} 0)
    (next : ∀ {n} (A : Frame.{u} n), ∃ B : Frame (n+1), Nonempty (FrameStep occ A B)) : FrameTower occ :=
  let fs : (n : ℕ) → Frame n := Nat.rec F (fun _ a ↦ (next a).choose)
  ⟨fs,fun i ↦ (next (fs i)).choose_spec.some⟩

@[simp] theorem build_zero (F : Frame.{u} 0)
    (next : ∀ {n} (A : Frame.{u} n), ∃ B : Frame (n+1), Nonempty (FrameStep occ A B)) :
    (build F next).frame 0 = F := rfl

end FrameTower
end Pigeonhole_Principle.SeparatorDiagonal
