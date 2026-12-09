module

public import Pigeonhole_Principle.FirstOrderDefinableFunctions
public import Pigeonhole_Principle.BinaryStringDefinability
public import Pigeonhole_Principle.BinaryStringPrefixes

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

open ExpArith
variable {M : Type*} [ExpArith M]

theorem definable_greedy_completion (hPA : ModelsFirstOrderPA M) (ok : M → M → Prop)
    (hd : FirstOrderDefinable (fun v : Fin 2 → M ↦ ok (v 0) (v 1)))
    (root : ok 0 0)
    (child : ∀ n s, ok n s → ok (n+1) (2*s) ∨ ok (n+1) (2*s+1))
    (parent : ∀ n u, ok (n+1) u → ∃ s, ok n s ∧ (u = 2*s ∨ u = 2*s+1)) :
    ∃ f : M → M, FirstOrderFunction (fun v : Fin 1 → M ↦ f (v 0)) ∧ f 0 = 0 ∧
      (∀ n, f n < exp2 n ∧ ok n (f n) ∧ ∀ s, ok n s → f n ≤ s) ∧
      (∀ n, (ok (n+1) (2*f n) → f (n+1) = 2*f n) ∧
        (¬ ok (n+1) (2*f n) → f (n+1) = 2*f n+1)) := by
  classical
  have hab : ∀ n, ∃ s : M, ok n s := by
    apply (hd.ex.congr (fun _ ↦ Iff.rfl)).induction hPA
    · exact ⟨0,root⟩
    · rintro n ⟨s,h⟩
      rcases child n s h with h | h
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
  have hleast (n : M) : ∃ s : M, ok n s ∧ ∀ b < s, ¬ ok n b := by
    have hf : FirstOrderDefinable (fun v : Fin 1 → M ↦ ok n (v 0)) :=
      hd.comp ![fun _ : Fin 1 → M ↦ n, fun v : Fin 1 → M ↦ v 0] (by
        intro j
        fin_cases j
        · exact FirstOrderFunction.const n
        · exact FirstOrderFunction.var 0)
    exact hf.exists_least hPA (hab n)
  choose f hf hsmall using hleast
  have least' (n s : M) (h : ok n s) : f n ≤ s :=
    le_of_not_gt (fun hl ↦ hsmall n _ hl h)
  have htest : FirstOrderDefinable (fun v : Fin 3 → M ↦ v 2 < v 1 → ¬ ok (v 0) (v 2)) :=
    (.of_delta0 ((Delta0Function.var 2).lt (.var 1)) : FirstOrderDefinable _).imp
      ((hd.reindex ![0,2]).not)
  have fdef : FirstOrderFunction (fun v : Fin 1 → M ↦ f (v 0)) :=
    (hd.and htest.all).congr (fun v ↦ by
      change (ok (v 0) (v 1) ∧ (∀ b < v 1, ¬ok (v 0) b)) ↔ f (v 0) = v 1
      constructor
      · rintro ⟨hc,hn⟩
        exact le_antisymm (least' _ _ hc) (le_of_not_gt (fun hl ↦ hn _ hl (hf _)))
      · rintro he
        rw [← he]
        exact ⟨hf _,hsmall _⟩)
  have hz : f 0 = 0 := le_antisymm (least' _ _ root) zero_le
  have interval (n : M) : 2*f n ≤ f (n+1) ∧ f (n+1) ≤ 2*f n+1 := by
    obtain ⟨s,hs,hb⟩ := parent n _ (hf (n+1))
    have hlo := mul_le_mul_of_nonneg_left (least' _ _ hs) (show (0:M) ≤ 2 from zero_le)
    constructor
    · rcases hb with h | h <;> rw [h]
      · exact hlo
      · exact hlo.trans le_self_add
    · rcases child n _ (hf n) with h | h
      · exact (least' _ _ h).trans le_self_add
      · exact least' _ _ h
  have bound : ∀ n, f n < exp2 n := by
    have hb : FirstOrderDefinable (fun v : Fin 1 → M ↦ f (v 0) < exp2 (v 0)) :=
      (FirstOrderDefinable.of_delta0 ((Delta0Function.var (0 : Fin 2)).lt (.var 1))).comp
        ![fun v : Fin 1 → M ↦ f (v 0), fun v : Fin 1 → M ↦ exp2 (v 0)] (by
          intro j
          fin_cases j
          · exact fdef
          · exact FirstOrderFunction.of_delta0 (.exp2 (.var 0)))
    apply hb.induction hPA
    · change f 0 < exp2 0
      rw [hz,exp2_zero]
      exact zero_lt_one
    · intro n hn
      have hlo : f n + 1 ≤ exp2 n := add_one_le_iff.mpr hn
      calc
        f (n+1) ≤ 2*f n+1 := (interval n).2
        _ < 2*(f n+1) := by
          rw [mul_add,mul_one]
          exact add_lt_add_right one_lt_two _
        _ ≤ 2*exp2 n := mul_le_mul_of_nonneg_left hlo zero_le
        _ = exp2 (n+1) := by rw [exp2_succ,two_mul]
  refine ⟨f,fdef,hz,fun n ↦ ⟨bound n,hf n,least' n⟩,?_⟩
  intro n
  constructor
  · intro h
    exact le_antisymm (least' _ _ h) (interval n).1
  · intro h
    have hne : 2*f n ≠ f (n+1) := fun he ↦ h (he ▸ hf _)
    exact le_antisymm (interval n).2 (add_one_le_iff.mpr (lt_of_le_of_ne (interval n).1 hne))

theorem exists_definable_decision_set (hPA : ModelsFirstOrderPA M) (ok : M → M → Prop)
    (hd : FirstOrderDefinable (fun v : Fin 2 → M ↦ ok (v 0) (v 1))) (root : ok 0 0)
    (child : ∀ n s, ok n s → ok (n+1) (2*s) ∨ ok (n+1) (2*s+1))
    (parent : ∀ n u, ok (n+1) u → ∃ s, ok n s ∧ (u = 2*s ∨ u = 2*s+1)) :
    ∃ X : Set M, FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X) ∧
      ∀ n, ∃ s < exp2 n, ok n s ∧ BinaryString.PrefixSet (BinaryString.mk n s) X := by
  classical
  obtain ⟨f,hf,_,good,choice⟩ := definable_greedy_completion hPA ok hd root child parent
  let hI0 : ModelsISigma 0 M ∅ := hPA.isSigma0
  let σ (n : M) := BinaryString.mk n (f n)
  have valid (n : M) : BinaryString.Valid (σ n) := BinaryString.valid_mk hI0 (good n).1
  have hσ : FirstOrderFunction (fun v : Fin 1 → M ↦ σ (v 0)) :=
    (FirstOrderFunction.of_delta0 (BinaryString.mk_definable hI0)).comp
      ![fun v : Fin 1 → M ↦ v 0,fun v : Fin 1 → M ↦ f (v 0)]
      (by intro j; fin_cases j; exact FirstOrderFunction.var 0; exact hf)
  have hstep (n : M) : BinaryString.Prefix (σ n) (σ (n+1)) := by
    apply (BinaryString.prefix_iff_restrict hI0).mpr
    have len (m : M) : BinaryString.length (σ m) = m := BinaryString.length_mk hI0 _ _
    refine ⟨valid _,by rw [len,len]; exact le_self_add,?_⟩
    have rem : subM (n+1) n = 1 := (subM_eq_iff le_self_add).mpr rfl
    have two : exp2 (1:M) = 2 := by simp
    have div : divM (f (n+1)) 2 = f n := by
      by_cases h : ok (n+1) (2*f n)
      · exact (divM_eq_and_modM_eq (r := (0:M)) (by simpa using (choice n).1 h) zero_lt_two).1
      · exact (divM_eq_and_modM_eq ((choice n).2 h) one_lt_two).1
    simp only [BinaryString.restrict,len,rem,two,σ,BinaryString.value_mk hI0,div]
  have chain (m n : M) (hmn : m ≤ n) : BinaryString.Prefix (σ m) (σ n) := by
    have pred : FirstOrderDefinable (fun v : Fin 1 → M ↦ BinaryString.Prefix (σ m) (σ (v 0))) :=
      (FirstOrderDefinable.of_delta0 (BinaryString.prefix_definable hI0)).comp
        ![fun _ : Fin 1 → M ↦ σ m,fun v : Fin 1 → M ↦ σ (v 0)]
        (by intro j; fin_cases j; exact FirstOrderFunction.const _; exact hσ)
    have test : FirstOrderDefinable (fun v : Fin 1 → M ↦ m ≤ v 0 → BinaryString.Prefix (σ m) (σ (v 0))) :=
      (FirstOrderDefinable.of_delta0 ((Delta0Function.const m).le (.var 0))).imp pred
    apply test.induction hPA ?_ ?_ n hmn
    · intro hl
      change m ≤ 0 at hl
      rw [le_antisymm hl zero_le]
      exact BinaryString.prefix_refl (valid _)
    · intro x ih hl
      by_cases h : m ≤ x
      · exact (ih h).trans (hstep x)
      · have he : m = x+1 := le_antisymm hl (add_one_le_iff.mpr (lt_of_not_ge h))
        rw [he]
        exact BinaryString.prefix_refl (valid _)
  let X : Set M := {x | BinaryString.bit (σ (x+1)) x = 1}
  have hs : FirstOrderFunction (fun v : Fin 1 → M ↦ σ (v 0+1)) :=
    hσ.comp ![fun v : Fin 1 → M ↦ v 0+1]
      (by intro j; fin_cases j; exact (FirstOrderFunction.var 0).add (.const 1))
  have hX : FirstOrderDefinable (fun v : Fin 1 → M ↦ v 0 ∈ X) :=
    (FirstOrderDefinable.of_delta0 ((BinaryString.bit_definable hI0).eq (.const 1))).comp
      ![fun v : Fin 1 → M ↦ σ (v 0+1),fun v : Fin 1 → M ↦ v 0]
      (by intro j; fin_cases j; exact hs; exact FirstOrderFunction.var 0)
  refine ⟨X,hX,fun n ↦ ⟨f n,(good n).1,(good n).2.1,valid _,?_⟩⟩
  intro x hx
  rw [BinaryString.length_mk hI0] at hx
  have he := (chain (x+1) n (add_one_le_iff.mpr hx)).2.2.2 x
    (by simpa only [σ,BinaryString.length_mk hI0] using ExpArith.lt_add_one x)
  exact iff_of_eq (congrArg (· = 1) he.symm)

end Pigeonhole_Principle.UniversalSequence
