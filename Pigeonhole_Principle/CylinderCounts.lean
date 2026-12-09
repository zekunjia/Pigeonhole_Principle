module

public import Pigeonhole_Principle.ConcentrationResults
public import Pigeonhole_Principle.TreeLevelCounting
public import Pigeonhole_Principle.HierarchyBoundedClosure

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString
variable {M : Type*} [ExpArith M]

noncomputable def mass (A a n : M) := subM (cardMask (a+n) A) (cardMask a A)

theorem mass_def {r : ℕ} {f g h : (Fin r → M) → M} (hI : ModelsISigma 0 M ∅)
    (hf : Delta0Function f) (hg : Delta0Function g) (hh : Delta0Function h) :
    Delta0Function (fun v ↦ mass (f v) (g v) (h v)) :=
  (Delta0Function.card hI (hg.add hh) hf).subM (.card hI hg hf)

theorem before_add_mass (hI : ModelsISigma 0 M ∅) (A a n : M) :
    cardMask a A + mass A a n = cardMask (a+n) A :=
  add_subM_cancel (cardMask_mono_endpoint hI A le_self_add)

theorem mass_add (hI : ModelsISigma 0 M ∅) (A a n m : M) :
    mass A a (n+m) = mass A a n + mass A (a+n) m := by
  apply add_left_cancel (a := cardMask a A)
  rw [before_add_mass hI, ← add_assoc (cardMask a A), before_add_mass hI, before_add_mass hI, add_assoc]

theorem mass_zero (A a : M) : mass A a 0 = 0 := by simp [mass,subM_self]
theorem mass_one (hI : ModelsISigma 0 M ∅) (A a : M) : mass A a 1 = bitM A a := by
  apply add_left_cancel (a := cardMask a A)
  rw [before_add_mass hI, cardMask_succ hI]

theorem mass_le (hI : ModelsISigma 0 M ∅) (A a n : M) : mass A a n ≤ n := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ mass A a (v 0) ≤ v 0) :=
    (mass_def hI (.const A) (.const a) (.var 0)).le (.var 0)
  apply hd.induction hI (by change mass A a 0 ≤ 0; rw [mass_zero]) _ n
  intro x hx
  change mass A a x ≤ x at hx
  change mass A a (x+1) ≤ x+1
  rw [mass_add hI, mass_one hI]
  exact add_le_add hx (bitM_le_one hI _ _)

theorem mass_copy (hI : ModelsISigma 0 M ∅) {A a n C : M}
    (hc : ∀ j < n, bitM C j = bitM A (a+j)) : mass A a n = cardMask n C := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ n → mass A a (v 0) = cardMask (v 0) C) :=
    ((Delta0Function.var 0).le (.const n)).imp
      ((mass_def hI (.const A) (.const a) (.var 0)).eq (.card hI (.var 0) (.const C)))
  apply hd.induction hI (by intro _; change mass A a 0 = cardMask 0 C; rw [mass_zero]; exact le_antisymm zero_le (cardMask_le hI ..)) _ n le_rfl
  intro x hx hxn
  change mass A a (x+1) = cardMask (x+1) C
  have hlt : x < n := add_one_le_iff.mp hxn
  change x ≤ n → mass A a x = cardMask x C at hx
  rw [mass_add hI, mass_one hI, cardMask_succ hI, hx hlt.le, hc x hlt]

theorem blocks_upper (hI : ModelsISigma 0 M ∅) (A a N B E k : M)
    (small : ∀ i < B, bitM E i = 0 → k * mass A (a+i*N) N ≤ N) :
    k * mass A a (B*N) ≤ B*N + k * cardMask B E * N := by
  have hd : Delta0Definable (fun v : Fin 1 → M ↦ v 0 ≤ B →
      k * mass A a (v 0*N) ≤ v 0*N + k * cardMask (v 0) E * N) := by
    apply ((Delta0Function.var 0).le (.const B)).imp
    let d := (Delta0Function.var (M:=M) (0 : Fin 1)).mul (.const N)
    exact ((Delta0Function.const k).mul (mass_def hI (.const A) (.const a) d)).le
      (d.add (((Delta0Function.const k).mul (.card hI (.var 0) (.const E))).mul (.const N)))
  apply hd.induction hI (by intro _; simp [mass_zero]) _ B le_rfl
  intro i hi hnext
  have ilt : i < B := add_one_le_iff.mp hnext
  have bound := hi ilt.le
  change k * mass A a (i*N) ≤ i*N + k * cardMask i E * N at bound
  change k * mass A a ((i+1)*N) ≤ (i+1)*N + k*cardMask (i+1) E*N
  rw [add_mul, one_mul, mass_add hI, mul_add, cardMask_succ hI]
  have extra : k * mass A (a+i*N) N ≤ N + k*bitM E i*N := by
    rcases bitM_eq_zero_or_one hI E i with h | h
    · simpa [h] using small i ilt h
    · rw [h,mul_one]
      exact (mul_le_mul_of_nonneg_left (mass_le hI ..) zero_le).trans le_add_self
  calc
    _ ≤ (i*N + k*cardMask i E*N) + (N + k*bitM E i*N) := add_le_add bound extra
    _ = _ := by ring

theorem concentrate_witnesses (hI : ModelsFirstOrderISigma 1 M) (hw : ModelsWPHP 2 M)
    {P : (Fin 2 → M) → Prop} (hd : SigmaDefinable 2 P) (B : M) (hB : 0 < B)
    (total : ∀ i < B, ∃ t, P ![i,t]) (k : ℕ) :
    ∃ W E : M, (k : M) * cardMask B E < B ∧
      ∀ i < B, bitM E i = 0 → ∃ t < W, P ![i,t] := by
  have h0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨R,hR,he⟩ := hd.exists_pi_matrix h0
  let fs : Fin 3 → (Fin 2 → M) → M := ![fun v ↦ v 0, fun v ↦ mUnpair1 (v 1), fun v ↦ mUnpair2 (v 1)]
  have hfs (i : Fin 3) : Delta0Function (fs i) := by
    fin_cases i
    · exact .var 0
    · exact .unpairLeft h0 (.var 1)
    · exact .unpairRight h0 (.var 1)
  obtain ⟨p,v,φ,hφ,hv⟩ := hR.comp fs hfs
  obtain ⟨A,hA,hcard,hbits⟩ := exists_full_mask h0 B
  let S : WitnessSystem 1 M := ⟨p,φ,hφ,v,B,A,hA⟩
  have rel (i z : M) : S.Rel i z ↔ R ![i,mUnpair1 z,mUnpair2 z] := by
    have e1 : Fin.append v ![i,z] = Fin.snoc (Fin.snoc v i) z := by
      have e : ![i,z] = Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) i) z := by ext j; fin_cases j <;> rfl
      rw [e,Fin.append_snoc,Fin.append_snoc,Fin.append_elim0]
      rfl
    have e2 : (fun j ↦ fs j ![i,z]) = ![i,mUnpair1 z,mUnpair2 z] := by ext j; fin_cases j <;> rfl
    have hr := hv ![i,z]
    change FOHolds φ (Fin.append v ![i,z]) ↔ R (fun j ↦ fs j ![i,z]) at hr
    rwa [e1,e2] at hr
  have ht : S.Total := by
    intro i hi
    obtain ⟨t,ht⟩ := total i hi.1
    obtain ⟨w,hw'⟩ := (he ![i,t]).mp ht
    refine ⟨mPair t w,(rel ..).mpr ?_⟩
    simpa [mUnpair1_mPair h0,mUnpair2_mPair h0,Matrix.Fin.snoc_vecCons,
      Matrix.Fin.snoc_vecEmpty] using hw'
  obtain ⟨W,E,hE,hsmall⟩ := ((wphp_iff_allTotalUnitHalf hI).mp hw).unit_concentration S ht
    (show 0 < cardMask B A by rwa [hcard]) k
  refine ⟨W,E,by simpa [S,hcard] using hsmall,?_⟩
  intro i hi hzero
  have hwit : ∃ z < W, S.Rel i z := by
    by_contra h
    exact zero_ne_one (hzero.symm.trans ((hE.2 i hi).mpr ⟨hbits i hi,h⟩))
  obtain ⟨z,hz,hr⟩ := hwit
  refine ⟨mUnpair1 z,(mUnpair1_le h0 z).trans_lt hz,(he _).mpr ⟨mUnpair2 z,?_⟩⟩
  simpa [Matrix.Fin.snoc_vecCons,Matrix.Fin.snoc_vecEmpty] using (rel i z).mp hr

end Pigeonhole_Principle.HalfMeasureTrees
