module

public import Pigeonhole_Principle.ErdosRadoStems
public import Pigeonhole_Principle.GeneralRamsey

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def erdosRadoBound : ℕ → M → M → M
  | 0, a, _ => a
  | 1, a, k => k * subM a 1 + 1
  | r + 2, a, k =>
      let q := erdosRadoBound (r + 1) a k
      (q + 1) * powerM k (binomialM q ((r + 1 : ℕ) : M))

theorem erdosRadoBound_one (a k : M) : erdosRadoBound 1 a k = k * subM a 1 + 1 := rfl

theorem erdosRadoBound_step (r : ℕ) (a k : M) :
    erdosRadoBound (r + 2) a k =
      (erdosRadoBound (r + 1) a k + 1) *
        powerM k (binomialM (erdosRadoBound (r + 1) a k) ((r + 1 : ℕ) : M)) := rfl

theorem erdosRadoBound_delta0 (hI0 : ModelsISigma 0 M ∅) (r : ℕ) :
    Delta0Function (fun w : Fin 2 → M ↦ erdosRadoBound r (w 0) (w 1)) := by
  cases r with
  | zero => exact .var 0
  | succ r =>
    induction r with
    | zero => exact ((Delta0Function.var 1).mul ((Delta0Function.var 0).subM (.const 1))).add (.const 1)
    | succ r ih =>
      exact (ih.add (.const 1)).mul
        ((Delta0Function.var 1).powerM hI0 (ih.binomialM hI0 (.const ((r + 1 : ℕ) : M))))

theorem coded_ramsey_arity_one_exact (hI0 : ModelsISigma 0 M ∅)
    (F : (Fin 1 → M) → M) (hF : Delta0Function F) (a k : M)
    (ha : 1 ≤ a) (hcolor : ∀ v, F v < k) :
    ∃ i < k, ∃ c, CodedHomogeneousSequence 1 F (k * subM a 1 + 1) a c i := by
  let d := subM a 1
  let B := k * d + 1
  have hda : d + 1 = a := subM_add_cancel ha
  obtain ⟨z, _hz, hzs⟩ := hF.exists_seq_code hI0 k B
    (fun x _hx ↦ (hcolor ![x]).trans (lt_exp2 k))
  obtain ⟨i, hi, c, hc, hentry, hinc⟩ := coded_ramsey_singletons hI0 k z k d
    (fun x hx ↦ by rw [hzs x hx]; exact hcolor _)
  rw [hda] at hc hentry hinc
  refine ⟨i, hi, c, hc, fun j hj ↦ (hentry j hj).1, hinc, ?_⟩
  intro v _hv hvb
  have he := hentry (v 0) (hvb 0)
  have ht : (fun j ↦ seqAt B c (v j)) = ![seqAt B c (v 0)] := by
    ext j
    fin_cases j
    rfl
  rw [ht]
  exact (hzs _ he.1).symm.trans he.2

theorem coded_ramsey_erdosRado_succ (hI0 : ModelsISigma 0 M ∅) (r : ℕ) :
    ∀ (F : (Fin (r + 1) → M) → M), Delta0Function F →
      ∀ a k : M, 1 ≤ a → 0 < k → (∀ v, F v < k) →
        ∃ i < k, ∃ c,
          CodedHomogeneousSequence (r + 1) F (erdosRadoBound (r + 1) a k) a c i := by
  classical
  induction r with
  | zero =>
    intro F hF a k ha _hk hcolor
    exact coded_ramsey_arity_one_exact hI0 F hF a k ha hcolor
  | succ r ih =>
    intro F hF a k ha hk hcolor
    let N : (Fin ((r + 1) + 1) → M) → M := fun v ↦
      if StrictMono (fun j : Fin (r + 1) ↦ v j.castSucc) then F v else 0
    have hN : Delta0Function N := Delta0Function.ite
      (ErdosRado.delta0_strictMono (fun j : Fin (r + 1) ↦ Delta0Function.var j.castSucc))
      hF (.const 0)
    have hNzero : ∀ v, ¬ StrictMono (fun j : Fin (r + 1) ↦ v j.castSucc) → N v = 0 :=
      fun v hv ↦ ite_eq_right hv
    have hNcolor : ∀ v, N v < k := by
      intro v
      dsimp only [N]
      split_ifs
      · exact hcolor v
      · exact hk
    let q := erdosRadoBound (r + 1) a k
    let B := (q + 1) * powerM k (binomialM q ((r + 1 : ℕ) : M))
    obtain ⟨α, _hα, hgood⟩ := ErdosRado.exists_exact_goodStem hI0 hN hNzero q k hk hNcolor
    let G : (Fin (r + 1) → M) → M := fun v ↦
      N (Fin.snoc (fun j ↦ seqAt B α (v j)) (seqAt B α q))
    have hG : Delta0Function G := delta0_lowerColor hI0 hN B α q
    obtain ⟨i, hi, c, hhom⟩ := ih G hG a k ha hk (fun v ↦ hNcolor _)
    obtain ⟨e, he, heb, heinc, hehom⟩ := hgood.lift_homogeneous_sequence hI0 hhom
    refine ⟨i, hi, e, he, heb, heinc, ?_⟩
    intro v hv hvb
    have hpref : StrictMono (fun j : Fin (r + 1) ↦ seqAt B e (v j.castSucc)) :=
      fun j l hjl ↦ heinc _ _ (hv (Fin.castSucc_lt_castSucc_iff.mpr hjl)) (hvb _)
    have h := hehom v hv hvb
    change (if StrictMono (fun j : Fin (r + 1) ↦ seqAt B e (v j.castSucc)) then
      F (fun j ↦ seqAt B e (v j)) else 0) = i at h
    exact (ite_eq_left hpref).symm.trans h

theorem coded_ramsey_erdosRado (hI0 : ModelsISigma 0 M ∅) {r : ℕ} (hr : 0 < r)
    (F : (Fin r → M) → M) (hF : Delta0Function F) (a k : M)
    (hk : 0 < k) (hcolor : ∀ v, F v < k) :
    ∃ i < k, ∃ c, CodedHomogeneousSequence r F (erdosRadoBound r a k) a c i := by
  by_cases ha0 : a = 0
  · subst a
    refine ⟨0, hk, 0, exp2_pos _, ?_, ?_, ?_⟩
    · intro j hj
      exact (not_lt_of_ge zero_le hj).elim
    · intro _j _l _hjl hl
      exact (not_lt_of_ge zero_le hl).elim
    · intro v _hv hvb
      exact (not_lt_of_ge zero_le (hvb ⟨0, hr⟩)).elim
  have ha : (1 : M) ≤ a := by
    simpa only [zero_add] using add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm ha0))
  cases r with
  | zero => exact (Nat.lt_irrefl 0 hr).elim
  | succ r => exact coded_ramsey_erdosRado_succ hI0 r F hF a k ha hk hcolor

theorem coded_ramsey_erdosRado_in_mask (hI0 : ModelsISigma 0 M ∅) {r : ℕ} (hr : 0 < r)
    (F : (Fin r → M) → M) (hF : Delta0Function F) (B W a k : M)
    (hk : 0 < k) (hcolor : ∀ v, F v < k)
    (hsize : erdosRadoBound r a k ≤ cardMask B W) :
    ∃ i < k, ∃ d, CodedHomogeneousSequence r F B a d i ∧
      ∀ j < a, bitM W (seqAt B d j) = 1 := by
  let R := erdosRadoBound r a k
  obtain ⟨e, _he, hentry, hinc⟩ := exists_coded_enumeration hI0 B W R hsize
  let G : (Fin r → M) → M := fun v ↦ F (fun j ↦ seqAt B e (v j))
  have hG : Delta0Function G := hF.comp
    (fun j v ↦ seqAt B e (v j))
    (fun j ↦ Delta0Function.seq hI0 (.const B) (.const e) (.var j))
  obtain ⟨i, hi, c, _hc, hcb, hcinc, hchom⟩ :=
    coded_ramsey_erdosRado hI0 hr G hG a k hk (fun v ↦ hcolor _)
  obtain ⟨d, hd, hds⟩ := exists_composed_coded_sequence hI0 B e R c a
  refine ⟨i, hi, d, ⟨hd, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [hds j hj]
    exact (hentry _ (hcb j hj)).1
  · intro j l hjl hl
    rw [hds j (hjl.trans hl), hds l hl]
    exact hinc _ _ (hcinc j l hjl hl) (hcb l hl)
  · intro v hv hvb
    have ht : (fun j ↦ seqAt B d (v j)) =
        (fun j ↦ seqAt B e (seqAt R c (v j))) := funext (fun j ↦ hds (v j) (hvb j))
    rw [ht]
    exact hchom v hv hvb
  · intro j hj
    rw [hds j hj]
    exact (hentry _ (hcb j hj)).2.1

end Pigeonhole_Principle
