module

public import Pigeonhole_Principle.OracleConcentration
public import Pigeonhole_Principle.OracleTreeLevelRows

@[expose] public section

namespace Pigeonhole_Principle.HalfMeasureTrees
open ExpArith BinaryString Pigeonhole_Principle.BinaryTree
variable {M : Type*} [ExpArith M] {Z : Set M}

theorem oracle0 (hi : ModelsOracleISigma 1 M Z) : ModelsISigma 0 M ∅ :=
  (modelsFirstOrderISigma_iff 0 M).mp (ModelsOracleISigma.firstOrder (ModelsOracleISigma.zero hi))

theorem regular_family {T : M → M → Prop} (hi : ModelsOracleISigma 1 M Z)
    (ht : OracleSigmaDefinable 1 Z (fun w : Fin 2 → M ↦ T (w 0) (w 1))) :
    OracleSigmaDefinable 2 Z (fun w : Fin 3 → M ↦ IsLevelMask (T (w 0)) (w 1) (w 2)) := by
  have h0 : ModelsISigma 0 M ∅ := oracle0 hi
  have mem : OracleSigmaDefinable 1 Z (fun v : Fin 4 → M ↦ T (v 0) (mk (v 1) (v 3))) :=
    ht.comp ![fun v ↦ v 0,fun v ↦ mk (v 1) (v 3)] (by intro i; fin_cases i
                                                      · exact .var 0
                                                      · exact .pair h0 (.var 1) (.var 3))
  have bit : OracleDelta0Definable Z (fun v : Fin 4 → M ↦ bitM (v 2) (v 3) = 1) :=
    .of_delta0 ((Delta0Function.bit h0 (.var 2) (.var 3)).eq (.const 1))
  have len : TermDefinable (fun v : Fin 3 → M ↦ exp2 (v 1)) := (TermDefinable.var 1).exp2
  have bound : Delta0Definable (fun v : Fin 3 → M ↦ v 2 < exp2 (exp2 (v 1))) :=
    (Delta0Function.var 2).lt (Delta0Function.var 1).exp2.exp2
  have forward := OracleSigmaDefinable.bounded_all (OracleArithDefinable.or mem (OracleArithDefinable.of_delta0 bit.not)) hi len
  have backward := OraclePiDefinable.bounded_all (OracleArithDefinable.or mem.not (OracleArithDefinable.of_delta0 bit)) len
  obtain ⟨p,a,φ,hφ,e⟩ := forward
  have up : OracleSigmaDefinable 2 Z _ := ⟨p,a,φ,isSigma_mono (by decide : 1 ≤ 2) hφ,e⟩
  refine ((OracleArithDefinable.and up backward.sigma_succ).and_delta0 (.of_delta0 bound)).congr (fun v ↦ ?_)
  change ((∀ j < exp2 (v 1), T (v 0) (mk (v 1) j) ∨ ¬ bitM (v 2) j = 1) ∧
    (∀ j < exp2 (v 1), ¬ T (v 0) (mk (v 1) j) ∨ bitM (v 2) j = 1)) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨f,g⟩,b⟩
    exact ⟨b,fun j hj ↦ ⟨fun h ↦ (f j hj).resolve_right (not_not.mpr h),fun h ↦ (g j hj).resolve_left (not_not.mpr h)⟩⟩
  · rintro ⟨b,g⟩
    classical
    exact ⟨⟨fun j hj ↦ or_iff_not_imp_right.mpr (by simpa using (g j hj).mp),
      fun j hj ↦ or_iff_not_imp_left.mpr (by simpa using (g j hj).mpr)⟩,b⟩

theorem regular_single {T : M → Prop} (hi : ModelsOracleISigma 1 M Z)
    (ht : OracleSigmaDefinable 1 Z (fun w : Fin 1 → M ↦ T (w 0))) (L : M) :
    ∃ A, IsLevelMask T L A := by
  obtain ⟨J,_,rows⟩ := exists_sigma_tree_level_rows hi (T := fun _ ↦ T) (ht.reindex (fun _ ↦ 1)) 1 L
  exact ⟨_,rows 0 zero_lt_one⟩

theorem oracle_thin {T : M → M → Prop} (hi : ModelsOracleISigma 1 M Z)
    (ht : OracleSigmaDefinable 1 Z (fun w : Fin 2 → M ↦ T (w 0) (w 1)))
    {f : (Fin 2 → M) → M} (l d : M) (hf : Delta0Function f) :
    OracleSigmaDefinable 2 Z (fun w : Fin 2 → M ↦ Thin (T (w 0)) l (f w) d (w 1)) := by
  have h0 : ModelsISigma 0 M ∅ := oracle0 hi
  let g : Fin 3 → (Fin 3 → M) → M := ![fun v ↦ v 0,fun v ↦ l+v 1,fun v ↦ v 2]
  have hg (j : Fin 3) : Delta0Function (g j) := by
    fin_cases j
    · exact .var 0
    · exact (Delta0Function.const l).add (.var 1)
    · exact .var 2
  have hd : Delta0Definable (fun v : Fin 3 → M ↦ d*mass (v 2) ((f (v ∘ Fin.castSucc))*exp2 (v 1)) (exp2 (v 1)) < exp2 (v 1)) :=
    ((Delta0Function.const d).mul (mass_def h0 (.var 2)
      ((hf.reindex Fin.castSucc).mul (Delta0Function.var 1).exp2) (Delta0Function.var 1).exp2)).lt (Delta0Function.var 1).exp2
  apply OracleArithDefinable.congr (OracleSigmaDefinable.ex (((regular_family hi ht).comp g hg).and_delta0 (.of_delta0 hd)))
  intro v
  apply exists_congr
  intro A
  simp only [g,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Fin.snoc_comp_castSucc]
  rfl

private theorem union_bound (h0 : ModelsISigma 0 M ∅) (B E Q : M) :
    ∃ U, cardMask B U ≤ cardMask B E + cardMask B Q ∧
      ∀ i < B, bitM U i = 0 → bitM E i = 0 ∧ bitM Q i = 0 := by
  let prop (X : M) := fun w : Fin 1 → M ↦ bitM X (w 0) = 1
  have hp (X : M) : Delta0Definable (prop X) := (Delta0Function.bit h0 (.const X) (.var 0)).eq (.const 1)
  obtain ⟨U,_,hu⟩ := ((hp E).or (hp Q)).exists_bitmask h0 B
  have eq (i : M) (hi : i<B) := hu i hi
  refine ⟨U,?_,?_⟩
  · apply IsInternalSum.mono h0 (F := fun x ↦ cardMask x U) (G := fun x ↦ cardMask x E + cardMask x Q)
      (.card h0 (.var 0) (.const U)) ((Delta0Function.card h0 (.var 0) (.const E)).add (.card h0 (.var 0) (.const Q)))
      (IsInternalSum.card h0 B U) ((IsInternalSum.card h0 B E).add (IsInternalSum.card h0 B Q)) ?_ B le_rfl
    intro i hi
    rcases bitM_eq_zero_or_one h0 U i with z|o
    · rw [z]; exact zero_le
    · rw [o]
      rcases (eq i hi).mp o with h|h
      · exact (show bitM E i = 1 from h).symm.le.trans le_self_add
      · exact (show bitM Q i = 1 from h).symm.le.trans le_add_self
  · intro i hi z
    have no : ¬ (bitM E i = 1 ∨ bitM Q i = 1) := fun h ↦ zero_ne_one (z.symm.trans ((eq i hi).mpr h))
    exact ⟨(bitM_eq_zero_or_one h0 _ _).resolve_right (fun h ↦ no (Or.inl h)),
           (bitM_eq_zero_or_one h0 _ _).resolve_right (fun h ↦ no (Or.inr h))⟩

theorem avoiding_extension (hi : ModelsOracleISigma 1 M Z) (hc : OracleConcentration Z)
    {T : M → Prop} (ht : IsTree T) (ds : OracleSigmaDefinable 1 Z (fun w : Fin 1 → M ↦ T (w 0)))
    (l x r Q : M) (hx : x < exp2 l) (d : ℕ) (parent : Dense T l x d)
    (smallQ : 2*(d:M)*cardMask (exp2 r) Q ≤ exp2 r) :
    ∃ j < exp2 r, bitM Q j = 0 ∧ Dense T (l+r) (x*exp2 r+j) (4*(d : M)) := by
  have h0 : ModelsISigma 0 M ∅ := oracle0 hi
  let B := exp2 r
  let k := 4*(d : M)
  let f := fun w : Fin 2 → M ↦ x*B + w 0
  have low := oracle_thin (T := fun _ ↦ T) hi (ds.reindex (fun _ ↦ 1)) (f := f) (l+r) k ((Delta0Function.const (x*B)).add (.var 0))
  have sel : OracleSigmaDefinable 2 Z (fun w : Fin 2 → M ↦ Thin T (l+r) (f w) k (w 1) ∨ bitM Q (w 0) = 1) :=
    OracleArithDefinable.or low (OracleArithDefinable.of_delta0 (.of_delta0 ((Delta0Function.bit h0 (.const Q) (.var 0)).eq (.const 1))))
  by_contra! no
  have total (j : M) (hj : j < B) : ∃ t, Thin T (l+r) (x*B+j) k t ∨ bitM Q j = 1 := by
    rcases bitM_eq_zero_or_one h0 Q j with z|o
    · have notdense := no j hj z
      simp only [Dense,not_forall] at notdense
      obtain ⟨t,A,ha,hs⟩ := notdense
      exact ⟨t,Or.inl ⟨A,ha,lt_of_not_ge hs⟩⟩
    · exact ⟨0,Or.inr o⟩
  obtain ⟨W,E,sparse,good⟩ := hc sel B (exp2_pos _) total (4*d)
  have smallE : k*cardMask B E < B := by simpa [k] using sparse
  obtain ⟨U,cardU,zeroU⟩ := union_bound h0 B E Q
  obtain ⟨A,hA⟩ := regular_single hi ds ((l+r)+W)
  let N := exp2 W
  let a := x*B*N
  have rows (j : M) (hj : j < B) (hz : bitM U j = 0) : k*mass A (a+j*N) N ≤ N := by
    obtain ⟨ez,qz⟩ := zeroU _ hj hz
    obtain ⟨t,ht',h⟩ := good j hj ez
    have thin := h.resolve_right (fun h' ↦ zero_ne_one (qz.symm.trans h'))
    have hj' : x*B+j < exp2 (l+r) := by
      rw [exp2_add]
      calc _ < x*B+B := add_lt_add_right hj _
           _ = (x+1)*B := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_iff.mpr hx) zero_le
    have h := thin_mono h0 ht hj' thin ht'.le hA
    simpa [a,N,add_mul] using h.le
  have whole := blocks_upper h0 A a N B U k rows
  have pos := parent (r+W) A (by simpa [add_assoc] using hA)
  rw [exp2_add] at pos
  change B*N ≤ (d:M)*mass A (x*(B*N)) (B*N) at pos
  have lowbound : 4*(B*N) ≤ k*mass A a (B*N) := by
    simpa [k,a,mul_assoc] using mul_le_mul_of_nonneg_left pos (zero_le (a := (4:M)))
  have scaledQ : k*cardMask B Q ≤ 2*B := by
    calc _ = 2*(2*(d:M)*cardMask B Q) := by dsimp [k]; ring
         _ ≤ 2*B := mul_le_mul_of_nonneg_left smallQ zero_le
  have ub : k*cardMask B U < B+2*B := calc
    _ ≤ k*(cardMask B E+cardMask B Q) := mul_le_mul_of_nonneg_left cardU zero_le
    _ = _ := mul_add ..
    _ < _ := add_lt_add_of_lt_of_le smallE scaledQ
  have contra : B*N+k*cardMask B U*N < 4*(B*N) := calc
    _ < B*N+(B+2*B)*N := add_lt_add_right (mul_lt_mul_of_pos_right ub (exp2_pos W)) _
    _ = _ := by ring
  exact (not_lt_of_ge lowbound) (whole.trans_lt contra)

end Pigeonhole_Principle.HalfMeasureTrees
