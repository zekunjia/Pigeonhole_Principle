module

public import Pigeonhole_Principle.GroundLocalFields
public import Pigeonhole_Principle.PackedRowTransfer
public import Pigeonhole_Principle.TupleCoding

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground
variable {M : Type*} [ExpArith M]

noncomputable def envTuple (m : ℕ) (e : M) : Fin m → M := fun i => rowAt e (i.val : M)

theorem exists_env (hI0 : ModelsISigma 0 M ∅) {m : ℕ} (v : Fin m → M) :
    ∃ e : M, envTuple m e = v := by
  let Q := (∑ i, v i) + 1
  have hv (i : Fin m) : v i < Q := (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt (ExpArith.lt_add_one _)
  obtain ⟨c,_,hc⟩ := exists_tuple_code hI0 Q v hv
  exact ⟨mPair Q c,funext fun i => (rowAt_pair hI0 Q c _).trans (hc i)⟩

theorem ext_iff (_hI0 : ModelsISigma 0 M ∅) (m : ℕ) (e w a : M) :
    Ext (m : M) e w a ↔ envTuple (m+1) w = Fin.snoc (envTuple m e) a := by
  constructor
  · rintro ⟨hl,ho⟩
    funext i
    cases i using Fin.lastCases with
    | last => exact (Fin.snoc_last ..) ▸ hl
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact ho _ (Nat.cast_lt.mpr i.isLt)
  · intro eqv
    constructor
    · simpa only [envTuple,Fin.val_last,Fin.snoc_last] using congrFun eqv (Fin.last m)
    · intro j hj
      obtain ⟨i,rfl⟩ := exists_fin_cast_of_lt_natCast m hj
      simpa only [envTuple,Fin.val_castSucc,Fin.snoc_castSucc] using congrFun eqv i.castSucc

noncomputable def suffix : {m : ℕ} → (Fin m → M) → Fin (m+1) → M
  | 0,_ => fun _ => lit 0
  | _m+1,v => Fin.cons (packedArgs v) (suffix (Fin.tail v))

theorem suffix_zero {m : ℕ} (v : Fin m → M) : suffix v 0 = packedArgs v := by
  cases m <;> rfl

theorem suffix_last {m : ℕ} (v : Fin m → M) : suffix v (Fin.last m) = lit 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Fin.cons (α := fun _ => M) (packedArgs v) (suffix (Fin.tail v)) (Fin.last m).succ = _
    rw [Fin.cons_succ]
    exact ih (Fin.tail v)

theorem suffix_step {m : ℕ} (v : Fin m → M) (i : Fin m) :
    suffix v i.castSucc = app 3 (v i) (suffix v i.succ) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      change packedArgs v = app 3 (v 0) (suffix (Fin.tail v) 0)
      rw [suffix_zero]; rfl
    | succ i => exact ih (Fin.tail v) i

theorem exists_pack (hI0 : ModelsISigma 0 M ∅) (m : ℕ) (e : M) :
    ∃ h, Pack (m : M) e (packedArgs (envTuple m e)) h := by
  obtain ⟨w,hw⟩ := exists_env hI0 (suffix (envTuple m e))
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · simpa only [envTuple,Fin.val_zero,Nat.cast_zero] using (congrFun hw 0).trans (suffix_zero _)
  · exact (congrFun hw (Fin.last m)).trans (suffix_last _)
  · intro j hj
    obtain ⟨i,rfl⟩ := exists_fin_cast_of_lt_natCast m hj
    exact (congrFun hw i.castSucc).trans ((suffix_step _ i).trans
      (congrArg (app 3 (envTuple m e i)) (by simpa only [envTuple,Fin.val_succ,Nat.cast_add,Nat.cast_one]
        using (congrFun hw i.succ).symm)))

theorem pack_eq (hI0 : ModelsISigma 0 M ∅) (m : ℕ) (e g w : M) (hc : Pack (m : M) e g w) :
    g = packedArgs (envTuple m e) := by
  obtain ⟨h,⟨h0,hl⟩,hh⟩ := exists_pack hI0 m e
  have allEq (i : Fin (m+1)) : rowAt w (i.val:M) = rowAt h (i.val:M) := by
    induction i using Fin.reverseInduction with
    | last => exact hc.1.2.trans hl.symm
    | cast j ih =>
      have hj : (j.val:M) < m := Nat.cast_lt.mpr j.isLt
      exact (hc.2 _ hj).trans ((congrArg (app 3 (rowAt e (j.val:M))) (by
        simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one] using ih)).trans (hh _ hj).symm)
  have hz : rowAt w 0 = rowAt h 0 := by simpa only [Fin.val_zero,Nat.cast_zero] using allEq 0
  exact hc.1.1.symm.trans (hz.trans h0)

end Pigeonhole_Principle.UniversalSequence.GroundAux
