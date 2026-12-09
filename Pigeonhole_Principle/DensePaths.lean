module

public import Pigeonhole_Principle.TreeDensity
public import Pigeonhole_Principle.SafeRandomPrefixUnion

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree
variable {M : Type*} [ExpArith M] {T : M → Prop}

theorem thin_sigma (h0 : ModelsISigma 0 M ∅)
    (levels : SigmaDefinable 2 (fun v : Fin 2 → M ↦ IsLevelMask T (v 0) (v 1)))
    (l x D d : M) : SigmaDefinable 2 (fun v : Fin 2 → M ↦ Thin T l (x*D+v 0) d (v 1)) := by
  let f : Fin 2 → (Fin 3 → M) → M := ![fun v ↦ l + v 1, fun v ↦ v 2]
  have hf (j : Fin 2) : Delta0Function (f j) := by
    fin_cases j
    · exact (Delta0Function.const l).add (.var 1)
    · exact .var 2
  have hlt : Delta0Definable (fun v : Fin 3 → M ↦
      d*mass (v 2) ((x*D+v 0)*exp2 (v 1)) (exp2 (v 1)) < exp2 (v 1)) :=
    ((Delta0Function.const d).mul (mass_def h0 (.var 2)
      (((Delta0Function.const (x*D)).add (.var 0)).mul (Delta0Function.var 1).exp2)
      (Delta0Function.var 1).exp2)).lt (Delta0Function.var 1).exp2
  exact ((levels.comp f hf).and_delta0 hlt).ex.congr fun v ↦ by
    apply exists_congr
    intro A
    simp only [f,Matrix.cons_val_zero,Matrix.cons_val_one]
    rfl

theorem dense_mem (h0 : ModelsISigma 0 M ∅) (regular : ∀ L, ∃ A, IsLevelMask T L A)
    {l x d : M} (hx : x < exp2 l) (h : Dense T l x d) : T (mk l x) := by
  obtain ⟨A,hA⟩ := regular l
  have pos := h 0 A (by simpa using hA)
  simp only [exp2_zero,mul_one,mass_one h0] at pos
  apply (hA.2 x hx).mp
  rcases bitM_eq_zero_or_one h0 A x with he|he
  · rw [he,mul_zero] at pos
    exact (not_le_of_gt (zero_lt_one : (0:M)<1) pos).elim
  · exact he

private structure Cylinder (T : M → Prop) where
  len : M
  val : M
  denom : ℕ
  valid : val < exp2 len
  dense : Dense T len val denom

theorem exists_path [Countable M] (hI : ModelsFirstOrderISigma 1 M) (hw : ModelsWPHP 2 M)
    (ht : IsTree T) (regular : ∀ L, ∃ A, IsLevelMask T L A)
    (levels : SigmaDefinable 2 (fun v : Fin 2 → M ↦ IsLevelMask T (v 0) (v 1)))
    {d : ℕ} (density : ∀ L A, IsLevelMask T L A → exp2 L ≤ (d:M)*cardMask (exp2 L) A) :
    ∃ Y : Set M, IsPath T Y := by
  classical
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨enum,onto⟩ := exists_surjective_nat M
  have root : Dense T 0 0 d := by
    intro t A hA
    have hz : cardMask 0 A = 0 := le_antisymm (cardMask_le h0 ..) zero_le
    simpa [mass,hz,subM_zero] using density t A (by simpa using hA)
  let start : Cylinder T := ⟨0,0,d,by rw [exp2_zero]; exact zero_lt_one,root⟩
  have move (r : M) (s : Cylinder T) : ∃ b : Cylinder T,
      b.len = s.len+r ∧ Prefix (mk s.len s.val) (mk b.len b.val) := by
    obtain ⟨j,hj,hd⟩ := dense_extension hI hw ht regular (thin_sigma h0 levels) s.len s.val r s.valid s.denom s.dense
    have v : s.val*exp2 r+j < exp2 (s.len+r) := by
      calc
        _ < s.val*exp2 r+exp2 r := add_lt_add_right hj _
        _ = (s.val+1)*exp2 r := by ring
        _ ≤ exp2 s.len*exp2 r := mul_le_mul_of_nonneg_right (add_one_le_iff.mpr s.valid) zero_le
        _ = _ := (exp2_add ..).symm
    refine ⟨⟨s.len+r,_,2*s.denom,v,by simpa using hd⟩,rfl,
      (prefix_at_level_iff h0 v (by rw [length_mk h0]; exact le_self_add)).mpr ?_⟩
    simpa [length_mk h0,value_mk h0,add_subM_cancel_left,mul_comm] using
      (show ∃ a < exp2 r, s.val*exp2 r+j = s.val*exp2 r+a from ⟨j,hj,rfl⟩)
  let states : ℕ → Cylinder T := fun n ↦ Nat.rec start (fun i s ↦ (move (enum i+1) s).choose) n
  let seq (n : ℕ) := mk (states n).len (states n).val
  have step (n : ℕ) := (move (enum n+1) (states n)).choose_spec
  have valid (n : ℕ) : Valid (seq n) := valid_mk h0 (states n).valid
  have ext (n : ℕ) : Prefix (seq n) (seq (n+1)) := (step n).2
  have cofinal (b : M) : ∃ n, b < length (seq n) := by
    obtain ⟨i,rfl⟩ := onto b
    refine ⟨i+1,?_⟩
    change enum i < length (mk (states (i+1)).len (states (i+1)).val)
    rw [length_mk h0, show (states (i+1)).len = (states i).len + (enum i+1) from (step i).1]
    exact (ExpArith.lt_add_one _).trans_le le_add_self
  refine ⟨coherentUnion seq,amenable_coherentUnion h0 valid ext cofinal,fun σ hs ↦ ?_⟩
  obtain ⟨n,hn⟩ := cofinal (length σ)
  have inTree := dense_mem h0 regular (states n).valid (states n).dense
  apply (ht (seq n) inTree).2
  rcases hs.comparable h0 (prefixSet_coherentUnion valid ext n) with h|h
  · exact h
  · exact (not_le_of_gt hn h.2.2.1).elim

end Pigeonhole_Principle.HalfMeasureTrees
