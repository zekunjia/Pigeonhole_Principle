module

public import Pigeonhole_Principle.OracleCollection
public import Pigeonhole_Principle.UniformBoundedDivision
public import Pigeonhole_Principle.DefinablePiecewise

@[expose] public section

namespace Pigeonhole_Principle.CodedOraclePath

open ExpArith

variable {M : Type*} [ExpArith M] {Z : Set M}

def IsPath (R : M → M → Prop) (K C N a b : M) : Prop :=
  C < exp2 (K * (N + 1)) ∧ seqAt K C 0 = a ∧ seqAt K C N = b ∧
    ∀ j < N, R (seqAt K C j) (seqAt K C (j + 1))

theorem IsPath.agree (hI0 : ModelsISigma 0 M ∅) {R : M → M → Prop}
    (hdet : ∀ x y z, R x y → R x z → y = z)
    {K C N L D N' a b c : M} (h : IsPath R K C N a b) (h' : IsPath R L D N' a c) :
    ∀ j : M, j ≤ N → j ≤ N' → seqAt K C j = seqAt L D j := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      v 0 ≤ N → v 0 ≤ N' → seqAt K C (v 0) = seqAt L D (v 0)) :=
    ((Delta0Function.var 0).le (.const N)).imp
      (((Delta0Function.var 0).le (.const N')).imp
        ((Delta0Function.seq hI0 (.const K) (.const C) (.var 0)).eq
          (.seq hI0 (.const L) (.const D) (.var 0))))
  apply hp.induction hI0
  · intro _ _
    exact h.2.1.trans h'.2.1.symm
  · intro j hj hjN hjN'
    have hjlt := add_one_le_iff.mp hjN
    have hjlt' := add_one_le_iff.mp hjN'
    change j ≤ N → j ≤ N' → seqAt K C j = seqAt L D j at hj
    have hstep := h.2.2.2 j hjlt
    rw [hj hjlt.le hjlt'.le] at hstep
    exact hdet _ _ _ hstep (h'.2.2.2 j hjlt')

theorem IsPath.constant_tail (hI0 : ModelsISigma 0 M ∅) {R : M → M → Prop}
    (hdet : ∀ x y z, R x y → R x z → y = z)
    {K C N a b n : M} (h : IsPath R K C N a b)
    (hloop : R (seqAt K C n) (seqAt K C n)) :
    ∀ j : M, n ≤ j → j ≤ N → seqAt K C j = seqAt K C n := by
  have hp : Delta0Definable (fun v : Fin 1 → M ↦
      n ≤ v 0 → v 0 ≤ N → seqAt K C (v 0) = seqAt K C n) :=
    ((Delta0Function.const n).le (.var 0)).imp
      (((Delta0Function.var 0).le (.const N)).imp
        ((Delta0Function.seq hI0 (.const K) (.const C) (.var 0)).eq
          (.const (seqAt K C n))))
  apply hp.induction hI0
  · intro hn0 _
    have hz : n = 0 := le_antisymm hn0 zero_le
    simp only [Matrix.cons_val_zero, hz]
  · intro j hj hnj hjN
    rcases lt_or_eq_of_le hnj with hlt | heq
    · have hnj' := lt_add_one_iff.mp hlt
      have hjN' := add_one_le_iff.mp hjN
      change n ≤ j → j ≤ N → seqAt K C j = seqAt K C n at hj
      have hstep := h.2.2.2 j hjN'
      rw [hj hnj' hjN'.le] at hstep
      exact hdet _ _ _ hstep hloop
    · rw [heq]

theorem IsPath.final_eq_of_le (hI0 : ModelsISigma 0 M ∅) {R : M → M → Prop}
    (hdet : ∀ x y z, R x y → R x z → y = z)
    {K C N L D N' a b c : M} (h : IsPath R K C N a b) (h' : IsPath R L D N' a c)
    (hle : N ≤ N') (hloop : R b b) : b = c := by
  have hprefix := h.agree hI0 hdet h' N le_rfl hle
  have he : seqAt L D N = b := hprefix.symm.trans h.2.2.1
  have hloop' : R (seqAt L D N) (seqAt L D N) := by simpa only [he] using hloop
  have htail := h'.constant_tail hI0 hdet hloop' N' hle le_rfl
  exact he.symm.trans (htail.symm.trans h'.2.2.1)

theorem IsPath.endpoints_eq (hI0 : ModelsISigma 0 M ∅) {R : M → M → Prop}
    (hdet : ∀ x y z, R x y → R x z → y = z)
    {K C N L D N' a b c : M} (h : IsPath R K C N a b) (h' : IsPath R L D N' a c)
    (hb : R b b) (hc : R c c) : b = c := by
  rcases le_total N N' with hle | hle
  · exact h.final_eq_of_le hI0 hdet h' hle hb
  · exact (h'.final_eq_of_le hI0 hdet h hle hc).symm

theorem exists_code (hI : ModelsOracleISigma 1 M Z) {F : M → M}
    (hF : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ F (v 0) = v 1)) (N : M) :
    ∃ K C : M, C < exp2 (K * (N + 1)) ∧
      ∀ j ≤ N, seqAt K C j = F j := by
  obtain ⟨K, hK⟩ := OracleSigmaDefinable.uniformBound
    (OracleArithDefinable.of_delta0 hF) hI (N + 1)
    (fun x _ ↦ ⟨F x, rfl⟩)
  obtain ⟨C, hC, hvalues⟩ := hF.exists_seq_code hI.zero K (N + 1) (by
    intro x hx
    obtain ⟨y, hy, hFy⟩ := hK x hx
    exact ⟨y, lt_trans hy (lt_exp2 K), hFy⟩)
  exact ⟨K, C, hC, fun j hj ↦ (hvalues j (lt_add_one_iff.mpr hj)).symm⟩

theorem exists_path (hI : ModelsOracleISigma 1 M Z) {F : M → M}
    (hF : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ F (v 0) = v 1))
    (R : M → M → Prop) (N : M) (hstep : ∀ j < N, R (F j) (F (j + 1))) :
    ∃ K C : M, IsPath R K C N (F 0) (F N) ∧
      ∀ j ≤ N, seqAt K C j = F j := by
  obtain ⟨K, C, hC, hvalues⟩ := exists_code hI hF N
  refine ⟨K, C, ⟨hC, hvalues 0 zero_le, hvalues N le_rfl, ?_⟩, hvalues⟩
  intro j hj
  rw [hvalues j hj.le, hvalues (j + 1) (add_one_le_iff.mpr hj)]
  exact hstep j hj

theorem IsPath.append (hI0 : ModelsISigma 0 M ∅) {R : M → M → Prop}
    {K C N L D N' a b c : M} (h : IsPath R K C N a b) (h' : IsPath R L D N' b c) :
    ∃ E : M, IsPath R (K + L) E (N + N') a c := by
  classical
  let F : M → M := fun j ↦ if j < N then seqAt K C j else seqAt L D (subM j N)
  have hsub : Delta0Function (fun v : Fin 1 → M ↦ subM (v 0) N) :=
    ((UniformBoundedFunction.subM (.var 0) (.var 1)).delta0 hI0).comp
      ![fun v : Fin 1 → M ↦ v 0, fun _ ↦ N]
      (by intro i; fin_cases i
          · exact .var 0
          · exact .const N)
  have hF : Delta0Function (fun v : Fin 1 → M ↦ F (v 0)) :=
    .ite ((Delta0Function.var 0).lt (.const N))
      (.seq hI0 (.const K) (.const C) (.var 0))
      (.seq hI0 (.const L) (.const D) hsub)
  have hleft (j : M) (hj : j ≤ N) : F j = seqAt K C j := by
    by_cases hj' : j < N
    · simp [F, hj']
    · have heq : j = N := le_antisymm hj (le_of_not_gt hj')
      rw [heq]
      simp only [F, lt_self_iff_false, ite_false, subM_self]
      exact h'.2.1.trans h.2.2.1.symm
  have hright (j : M) (hj : N ≤ j) : F j = seqAt L D (subM j N) := by
    simp only [F, not_lt_of_ge hj, ite_false]
  obtain ⟨E, hE, hvalues⟩ := hF.exists_seq_code hI0 (K + L) (N + N' + 1) (by
    intro j _
    dsimp only [F]
    split_ifs
    · exact lt_of_lt_of_le (seqAt_lt hI0 _ _ _) (exp2_mono le_self_add)
    · exact lt_of_lt_of_le (seqAt_lt hI0 _ _ _) (exp2_mono le_add_self))
  have hval (j : M) (hj : j ≤ N + N') : seqAt (K + L) E j = F j :=
    hvalues j (lt_add_one_iff.mpr hj)
  refine ⟨E, hE, (hval 0 zero_le).trans ((hleft 0 zero_le).trans h.2.1), ?_, ?_⟩
  · rw [hval (N + N') le_rfl, hright (N + N') le_self_add, add_subM_cancel_left]
    exact h'.2.2.1
  · intro j hj
    rw [hval j hj.le, hval (j + 1) (add_one_le_iff.mpr hj)]
    by_cases hjN : j < N
    · rw [hleft j hjN.le, hleft (j + 1) (add_one_le_iff.mpr hjN)]
      exact h.2.2.2 j hjN
    · have hNj : N ≤ j := le_of_not_gt hjN
      have hsucc : subM (j + 1) N = subM j N + 1 := by
        apply (subM_eq_iff (hNj.trans (le_add_of_nonneg_right zero_le))).mpr
        rw [← add_assoc, add_subM_cancel hNj]
      have hlt : subM j N < N' := by
        apply (add_lt_add_iff_left N).mp
        rwa [add_subM_cancel hNj]
      rw [hright j hNj, hright (j + 1) (hNj.trans (le_add_of_nonneg_right zero_le)), hsucc]
      exact h'.2.2.2 _ hlt

theorem IsPath.map (hI : ModelsOracleISigma 1 M Z) {R S : M → M → Prop}
    {K C N a b : M} (h : IsPath R K C N a b) {F : M → M}
    (hF : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ F (v 0) = v 1))
    (hstep : ∀ x y, R x y → S (F x) (F y)) :
    ∃ L D : M, IsPath S L D N (F a) (F b) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  have hseq : Delta0Function (fun v : Fin 2 → M ↦ seqAt K C (v 0)) :=
    .seq hI0 (.const K) (.const C) (.var 0)
  have hgraph : OracleDelta0Definable Z
      (fun v : Fin 2 → M ↦ F (seqAt K C (v 0)) = v 1) :=
    (hF.comp ![fun v : Fin 2 → M ↦ seqAt K C (v 0), fun v ↦ v 1]
      (by intro i; fin_cases i
          · exact hseq
          · exact .var 1)).congr (fun _ ↦ Iff.rfl)
  obtain ⟨L, D, hp, _⟩ := exists_path hI hgraph S N
    (fun j hj ↦ hstep _ _ (h.2.2.2 j hj))
  exact ⟨L, D, by simpa only [h.2.1, h.2.2.1] using hp⟩

noncomputable def interleave (F G : M → M) (j : M) : M := by
  classical
  exact if modM j 2 = 0 then F (divM j 2) else G (divM j 2)

theorem div_mod_even (j : M) : divM (2 * j) 2 = j ∧ modM (2 * j) 2 = 0 :=
  divM_eq_and_modM_eq (by ring) (by norm_num)

theorem div_mod_odd (j : M) : divM (2 * j + 1) 2 = j ∧ modM (2 * j + 1) 2 = 1 :=
  divM_eq_and_modM_eq rfl (by norm_num)

@[simp] theorem interleave_even (F G : M → M) (j : M) : interleave F G (2 * j) = F j := by
  simp only [interleave, (div_mod_even j).1, (div_mod_even j).2, ite_true]

@[simp] theorem interleave_odd (F G : M → M) (j : M) : interleave F G (2 * j + 1) = G j := by
  simp only [interleave, (div_mod_odd j).1, (div_mod_odd j).2, one_ne_zero, ite_false]

theorem interleave_definable (hI0 : ModelsISigma 0 M ∅) {F G : M → M}
    (hF : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ F (v 0) = v 1))
    (hG : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ G (v 0) = v 1)) :
    OracleDelta0Definable Z (fun v : Fin 2 → M ↦ interleave F G (v 0) = v 1) := by
  have hd : Delta0Function (fun v : Fin 2 → M ↦ divM (v 0) 2) :=
    ((UniformBoundedFunction.divM (.var 0) (.const 2)).delta0 hI0).congr
      (fun v ↦ by simp only [UniformBoundedFunction.eval_divM,
        UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_const, Nat.cast_ofNat])
  have hm : Delta0Function (fun v : Fin 2 → M ↦ modM (v 0) 2) :=
    ((UniformBoundedFunction.modM (.var 0) (.const 2)).delta0 hI0).congr
      (fun v ↦ by simp only [UniformBoundedFunction.eval_modM hI0,
        UniformBoundedFunction.eval_var, UniformBoundedFunction.eval_const, Nat.cast_ofNat])
  have hcond : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ modM (v 0) 2 = 0) :=
    .of_delta0 (hm.eq (.const 0))
  have hF' := hF.comp ![fun v : Fin 2 → M ↦ divM (v 0) 2, fun v ↦ v 1]
    (by intro i; fin_cases i
        · exact hd
        · exact .var 1)
  have hG' := hG.comp ![fun v : Fin 2 → M ↦ divM (v 0) 2, fun v ↦ v 1]
    (by intro i; fin_cases i
        · exact hd
        · exact .var 1)
  apply ((hcond.and hF').or (hcond.not.and hG')).congr
  intro v
  change ((modM (v 0) 2 = 0 ∧ F (divM (v 0) 2) = v 1) ∨
    (¬modM (v 0) 2 = 0 ∧ G (divM (v 0) 2) = v 1)) ↔ _
  by_cases h : modM (v 0) 2 = 0 <;> simp [interleave, h]

theorem interleave_steps (hI0 : ModelsISigma 0 M ∅) {F G : M → M}
    {R : M → M → Prop} {N : M}
    (hfirst : ∀ j < N, R (F j) (G j))
    (hsecond : ∀ j < N, R (G j) (F (j + 1))) :
    ∀ j < 2 * N, R (interleave F G j) (interleave F G (j + 1)) := by
  intro j hj
  have hdecomp := mul_divM_add_modM hI0 (a := j) (b := 2) (by norm_num)
  have hmod : modM j 2 ≤ 1 := lt_add_one_iff.mp
    (by simpa using (modM_lt hI0 (a := j) (b := 2) (by norm_num)))
  by_cases hz : modM j 2 = 0
  · have hjeq : j = 2 * divM j 2 := by simpa only [hz, add_zero] using hdecomp.symm
    have hdiv : divM j 2 < N := lt_of_mul_lt_mul_left
      (by simpa only [← hjeq] using hj : 2 * divM j 2 < 2 * N) zero_le
    rw [hjeq, interleave_even, interleave_odd]
    exact hfirst _ hdiv
  · have hone : modM j 2 = 1 := le_antisymm hmod
      (by simpa only [zero_add] using
        (add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm hz))))
    have hjeq : j = 2 * divM j 2 + 1 := by simpa only [hone] using hdecomp.symm
    have hsmall : 2 * divM j 2 ≤ j := le_self_add.trans_eq hjeq.symm
    have hdiv : divM j 2 < N := lt_of_mul_lt_mul_left (lt_of_le_of_lt hsmall hj) zero_le
    have hsucc : j + 1 = 2 * (divM j 2 + 1) := by
      calc
        j + 1 = (2 * divM j 2 + 1) + 1 := congrArg (fun z : M ↦ z + 1) hjeq
        _ = 2 * (divM j 2 + 1) := by ring
    have hleft : interleave F G j = G (divM j 2) :=
      (congrArg (interleave F G) hjeq).trans (interleave_odd F G _)
    have hright : interleave F G (j + 1) = F (divM j 2 + 1) :=
      (congrArg (interleave F G) hsucc).trans (interleave_even F G _)
    rw [hleft, hright]
    exact hsecond _ hdiv

theorem exists_interleaved_path (hI : ModelsOracleISigma 1 M Z) {F G : M → M}
    (hF : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ F (v 0) = v 1))
    (hG : OracleDelta0Definable Z (fun v : Fin 2 → M ↦ G (v 0) = v 1))
    {R : M → M → Prop} (N : M)
    (hfirst : ∀ j < N, R (F j) (G j))
    (hsecond : ∀ j < N, R (G j) (F (j + 1))) :
    ∃ K C : M, IsPath R K C (2 * N) (F 0) (F N) ∧
      (∀ j ≤ N, seqAt K C (2 * j) = F j) ∧
      (∀ j < N, seqAt K C (2 * j + 1) = G j) := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp
    (ModelsOracleISigma.firstOrder hI.zero)
  obtain ⟨K, C, hpath, hvalues⟩ := exists_path hI (interleave_definable hI0 hF hG)
    R (2 * N) (interleave_steps hI0 hfirst hsecond)
  have hzero : interleave F G 0 = F 0 := by
    simpa only [mul_zero] using interleave_even F G 0
  refine ⟨K, C, ?_, ?_, ?_⟩
  · simpa only [hzero, interleave_even] using hpath
  · intro j hj
    rw [hvalues (2 * j) (mul_le_mul_of_nonneg_left hj zero_le), interleave_even]
  · intro j hj
    have hb : 2 * j + 1 ≤ 2 * N := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hj) (show (0 : M) ≤ 2 from zero_le)
      calc
        2 * j + 1 ≤ 2 * (j + 1) := by
          rw [mul_add, mul_one]
          exact add_le_add_right (by norm_num : (1 : M) ≤ 2) _
        _ ≤ 2 * N := h
    rw [hvalues (2 * j + 1) hb, interleave_odd]

end Pigeonhole_Principle.CodedOraclePath
