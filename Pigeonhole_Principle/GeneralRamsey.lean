module

public import Pigeonhole_Principle.Prehomogeneous
public import Pigeonhole_Principle.TupleCoding

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem delta0_lowerColor (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin (r + 1) → M) → M} (hF : Delta0Function F) (B α q : M) :
    Delta0Function (fun v : Fin r → M ↦
      F (Fin.snoc (fun j ↦ seqAt B α (v j)) (seqAt B α q))) := by
  let g : Fin (r + 1) → (Fin r → M) → M :=
    Fin.snoc (fun j ↦ fun v ↦ seqAt B α (v j)) (fun _ ↦ seqAt B α q)
  have hg : ∀ j, Delta0Function (g j) := by
    intro j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simpa only [g, Fin.snoc_last] using
        (Delta0Function.const (seqAt B α q) : Delta0Function (fun _ : Fin r → M ↦ seqAt B α q))
    · simpa only [g, Fin.snoc_castSucc] using
        Delta0Function.seqEntry hI0 (.const B) (.const α) (.var j)
  exact (hF.comp g hg).congr (fun v ↦ by
    congr 1
    ext j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j <;>
      simp only [g, Fin.snoc_last, Fin.snoc_castSucc])

theorem GoodStem.lift_homogeneous_sequence (hI0 : ModelsISigma 0 M ∅)
    {r : ℕ} {F : (Fin (r + 1) → M) → M} {B α q A a c i : M}
    (hgood : GoodStem r F B α (q + 1) A)
    (hhom : CodedHomogeneousSequence r
      (fun v ↦ F (Fin.snoc (fun j ↦ seqAt B α (v j)) (seqAt B α q))) q a c i) :
    ∃ e, CodedHomogeneousSequence (r + 1) F B a e i := by
  obtain ⟨_hc, hcBound, hcInc, hcHom⟩ := hhom
  obtain ⟨e, he, heq⟩ := exists_composed_coded_sequence hI0 B α q c a
  have hq : q < q + 1 := ExpArith.lt_add_one q
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro j hj
    rw [heq j hj]
    exact hgood.1 _ (lt_trans (hcBound j hj) hq)
  · intro j l hjl hl
    have hj : j < a := lt_trans hjl hl
    rw [heq j hj, heq l hl]
    exact hgood.2.1 _ (lt_trans (hcBound j hj) hq)
      _ (lt_trans (hcBound l hl) hq) (hcInc j l hjl hl)
  · intro v hv hvBound
    let w : Fin r → M := fun j ↦ v j.castSucc
    have hwMono : StrictMono w :=
      fun j l hjl ↦ hv (Fin.castSucc_lt_castSucc_iff.mpr hjl)
    have hwBound : ∀ j, w j < a := fun j ↦ hvBound j.castSucc
    have hlow := hcHom w hwMono hwBound
    have hstab := hgood.endHomogeneous
      (fun j ↦ seqAt q c (w j)) (fun j ↦ hcBound _ (hwBound j))
      (seqAt q c (v (Fin.last r))) (lt_trans (hcBound _ (hvBound _)) hq)
      (fun j ↦ hcInc _ _ (hv j.castSucc_lt_last) (hvBound _))
    have htuple : (fun j ↦ seqAt B e (v j)) =
        Fin.snoc (fun j ↦ seqAt B α (seqAt q c (w j)))
          (seqAt B α (seqAt q c (v (Fin.last r)))) := by
      ext j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa only [Fin.snoc_last] using heq (v (Fin.last r)) (hvBound _)
      · simpa only [Fin.snoc_castSucc, w] using heq (v j.castSucc) (hvBound _)
    rw [htuple]
    exact hstab.trans hlow

theorem coded_ramsey_arity_one (hI0 : ModelsISigma 0 M ∅)
    (F : (Fin 1 → M) → M) (hF : Delta0Function F) (a k : M)
    (hcolor : ∀ v, F v < k) :
    ∃ i < k, ∃ c, CodedHomogeneousSequence 1 F (k * a + 1) a c i := by
  let B := k * a + 1
  obtain ⟨r, _hr, hrow⟩ := hF.exists_seq_code hI0 k B
    (fun x _hx ↦ lt_trans (hcolor ![x]) (lt_exp2 k))
  have hrowBound : ∀ x < k * a + 1, seqAt k r x < k := by
    intro x hx
    rw [hrow x hx]
    exact hcolor ![x]
  obtain ⟨i, hi, c, _hc, hentry, hinc⟩ := coded_ramsey_singletons hI0 k r k a hrowBound
  refine ⟨i, hi, seqPrefix B c a, seqPrefix_lt hI0 B c a, ?_, ?_, ?_⟩
  · intro j hj
    rw [seqAt_seqPrefix hI0 hj]
    exact (hentry j (lt_trans hj (ExpArith.lt_add_one a))).1
  · intro j l hjl hl
    rw [seqAt_seqPrefix hI0 (lt_trans hjl hl), seqAt_seqPrefix hI0 hl]
    exact hinc j l hjl (lt_trans hl (ExpArith.lt_add_one a))
  · intro v _hv hvBound
    have hv0 := hvBound 0
    have he := hentry (v 0) (lt_trans hv0 (ExpArith.lt_add_one a))
    have htuple : (fun j ↦ seqAt B (seqPrefix B c a) (v j)) = ![seqAt B c (v 0)] := by
      ext j
      fin_cases j
      change seqAt B (seqPrefix B c a) (v 0) = seqAt B c (v 0)
      exact seqAt_seqPrefix hI0 hv0
    rw [htuple]
    exact (hrow _ he.1).symm.trans he.2

theorem coded_ramsey_general_succ (hI0 : ModelsISigma 0 M ∅) (r : ℕ) :
    ∀ (F : (Fin (r + 1) → M) → M), Delta0Function F →
      ∀ a k : M, 0 < k → (∀ v, F v < k) →
        ∃ i < k, ∃ c,
          CodedHomogeneousSequence (r + 1) F (ramseyBound (r + 1) a k) a c i := by
  induction r with
  | zero =>
      intro F hF a k _hk hcolor
      exact coded_ramsey_arity_one hI0 F hF a k hcolor
  | succ r ih =>
      intro F hF a k hk hcolor
      let q := ramseyBound (r + 1) a k
      let Q := q + 1
      let B := exp2 (profileExponent (r + 1) Q k * Q)
      obtain ⟨α, _hα, A, _hA, hgood⟩ :=
        exists_goodStem hI0 (Nat.succ_pos r) hF hcolor hk Q
      let G : (Fin (r + 1) → M) → M := fun v ↦
        F (Fin.snoc (fun j ↦ seqAt B α (v j)) (seqAt B α q))
      have hG : Delta0Function G := delta0_lowerColor hI0 hF B α q
      obtain ⟨i, hi, c, hhom⟩ := ih G hG a k hk (fun v ↦ hcolor _)
      obtain ⟨e, he⟩ := hgood.lift_homogeneous_sequence hI0 hhom
      exact ⟨i, hi, e, he⟩

theorem coded_ramsey_general (hI0 : ModelsISigma 0 M ∅) {r : ℕ} (hr : 0 < r)
    (F : (Fin r → M) → M) (hF : Delta0Function F) (a k : M)
    (hk : 0 < k) (hcolor : ∀ v, F v < k) :
    ∃ i < k, ∃ c, CodedHomogeneousSequence r F (ramseyBound r a k) a c i := by
  cases r with
  | zero => exact (Nat.lt_irrefl 0 hr).elim
  | succ r => exact coded_ramsey_general_succ hI0 r F hF a k hk hcolor

end Pigeonhole_Principle
