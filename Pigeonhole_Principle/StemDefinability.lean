module

public import Pigeonhole_Principle.Hypergraph
public import Pigeonhole_Principle.TupleCoding
public import Pigeonhole_Principle.FunctionTabulation

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem delta0_stemFuture (hI0 : ModelsISigma 0 M ∅) (B : M) {n r : ℕ}
    {α s A x : (Fin n → M) → M} {v : Fin r → (Fin n → M) → M}
    (hα : Delta0Function α) (hs : TermDefinable s) (hA : Delta0Function A)
    (hv : ∀ j, Delta0Function (v j)) (hx : Delta0Function x) :
    Delta0Definable (fun w ↦ StemFuture B (α w) (s w) (A w) (fun j ↦ v j w) (x w)) := by
  have hvt : Delta0Definable (fun w : Fin (n + 1) → M ↦
      ∀ j : Fin r, v j (fun i ↦ w i.castSucc) < w (Fin.last n)) :=
    Delta0Definable.fin_all (fun j ↦
      ((hv j).reindex Fin.castSucc).lt (.var (Fin.last n)))
  have hseq : Delta0Definable (fun w : Fin (n + 1) → M ↦
      seqAt B (α (fun i ↦ w i.castSucc)) (w (Fin.last n)) =
        x (fun i ↦ w i.castSucc)) :=
    (Delta0Function.seqEntry hI0 (.const B) (hα.reindex Fin.castSucc)
      (.var (Fin.last n))).eq (hx.reindex Fin.castSucc)
  have hmem : Delta0Definable (fun w : Fin n → M ↦ bitM (A w) (x w) = 1) :=
    (Delta0Function.bit hI0 hA hx).eq (.const 1)
  exact (((hvt.and hseq).bounded_ex hs).or hmem).congr (fun w ↦ by
    simp only [StemFuture, Fin.snoc_castSucc, Fin.snoc_last])

theorem delta0_goodStem (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin (r + 1) → M) → M} (hF : Delta0Function F) (B : M) :
    Delta0Definable (fun w : Fin 3 → M ↦ GoodStem r F B (w 0) (w 1) (w 2)) := by
  have hentry : Delta0Definable (fun w : Fin 4 → M ↦ seqAt B (w 0) (w 3) < B) :=
    (Delta0Function.seqEntry hI0 (.const B) (.var 0) (.var 3)).lt (.const B)
  have hbound : Delta0Definable (fun w : Fin 3 → M ↦
      ∀ j < w 1, seqAt B (w 0) j < B) :=
    (hentry.bounded_all (.var 1)).congr (fun _ ↦ Iff.rfl)
  have hincBody : Delta0Definable (fun w : Fin 5 → M ↦
      w 3 < w 4 → seqAt B (w 0) (w 3) < seqAt B (w 0) (w 4)) :=
    (Delta0Function.lt (.var 3) (.var 4)).imp
      ((Delta0Function.seqEntry hI0 (.const B) (.var 0) (.var 3)).lt
        (Delta0Function.seqEntry hI0 (.const B) (.var 0) (.var 4)))
  have hinc : Delta0Definable (fun w : Fin 3 → M ↦
      ∀ j < w 1, ∀ l < w 1, j < l → seqAt B (w 0) j < seqAt B (w 0) l) :=
    ((hincBody.bounded_all (.var 1)).bounded_all (.var 1)).congr (fun _ ↦ Iff.rfl)
  have haboveBody : Delta0Definable (fun w : Fin 5 → M ↦
      bitM (w 2) (w 4) = 1 → seqAt B (w 0) (w 3) < w 4) :=
    ((Delta0Function.bit hI0 (.var 2) (.var 4)).eq (.const 1)).imp
      ((Delta0Function.seqEntry hI0 (.const B) (.var 0) (.var 3)).lt (.var 4))
  have habove : Delta0Definable (fun w : Fin 3 → M ↦
      ∀ j < w 1, ∀ x < B, bitM (w 2) x = 1 → seqAt B (w 0) j < x) :=
    ((haboveBody.bounded_all (.const B)).bounded_all (.var 1)).congr (fun _ ↦ Iff.rfl)
  let ai : Fin ((3 + r) + 2) := (Fin.castAdd r (0 : Fin 3)).castSucc.castSucc
  let si : Fin ((3 + r) + 2) := (Fin.castAdd r (1 : Fin 3)).castSucc.castSucc
  let Ai : Fin ((3 + r) + 2) := (Fin.castAdd r (2 : Fin 3)).castSucc.castSucc
  let vi : Fin r → Fin ((3 + r) + 2) := fun j ↦ (Fin.natAdd 3 j).castSucc.castSucc
  let xi : Fin ((3 + r) + 2) := (Fin.last (3 + r)).castSucc
  let yi : Fin ((3 + r) + 2) := Fin.last ((3 + r) + 1)
  have hfutureX := delta0_stemFuture hI0 B
    (α := fun w : Fin ((3 + r) + 2) → M ↦ w ai)
    (s := fun w ↦ w si) (A := fun w ↦ w Ai)
    (v := fun j w ↦ w (vi j)) (x := fun w ↦ w xi)
    (.var ai) (.var si) (.var Ai) (fun j ↦ .var (vi j)) (.var xi)
  have hfutureY := delta0_stemFuture hI0 B
    (α := fun w : Fin ((3 + r) + 2) → M ↦ w ai)
    (s := fun w ↦ w si) (A := fun w ↦ w Ai)
    (v := fun j w ↦ w (vi j)) (x := fun w ↦ w yi)
    (.var ai) (.var si) (.var Ai) (fun j ↦ .var (vi j)) (.var yi)
  let fs : Fin r → (Fin ((3 + r) + 2) → M) → M :=
    fun j w ↦ seqAt B (w ai) (w (vi j))
  have hfs : ∀ j, Delta0Function (fs j) :=
    fun j ↦ Delta0Function.seqEntry hI0 (.const B) (.var ai) (.var (vi j))
  have hFX := hF.snoc_comp fs hfs (Delta0Function.var xi)
  have hFY := hF.snoc_comp fs hfs (Delta0Function.var yi)
  have hstableBody := hfutureX.imp (hfutureY.imp (hFX.eq hFY))
  have hstable : Delta0Definable (fun w : Fin 3 → M ↦
      ∀ v : Fin r → M, (∀ j, v j < w 1) →
        ∀ x < B, ∀ y < B,
          StemFuture B (w 0) (w 1) (w 2) v x →
          StemFuture B (w 0) (w 1) (w 2) v y →
          F (Fin.snoc (fun j ↦ seqAt B (w 0) (v j)) x) =
            F (Fin.snoc (fun j ↦ seqAt B (w 0) (v j)) y)) := by
    refine (((hstableBody.bounded_all (.const B)).bounded_all
      (.const B)).bounded_alls (.var 1)).congr (fun w ↦ ?_)
    simp only [ai, si, Ai, vi, xi, yi, fs, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.append_left, Fin.append_right]
  exact (hbound.and (hinc.and (habove.and hstable))).congr (fun _ ↦ Iff.rfl)

theorem delta0_stemExists (hI0 : ModelsISigma 0 M ∅) {r : ℕ}
    {F : (Fin (r + 1) → M) → M} (hF : Delta0Function F) (B Q k : M) :
    Delta0Definable (fun w : Fin 1 → M ↦ StemExists r F B Q k (w 0)) := by
  have hcode : Delta0Definable (fun w : Fin 4 → M ↦ w 2 < exp2 (B * w 0)) :=
    Delta0Function.lt (.var 2) (((Delta0Function.const B).mul (.var 0)).exp2)
  have hsize : Delta0Definable (fun w : Fin 4 → M ↦
      exp2 (profileExponent r Q k * w 1) ≤ cardMask B (w 3)) :=
    (((Delta0Function.const (profileExponent r Q k)).mul (.var 1)).exp2).le
      (Delta0Function.card hI0 (.const B) (.var 3))
  have hgood : Delta0Definable (fun w : Fin 4 → M ↦ GoodStem r F B (w 2) (w 0) (w 3)) :=
    (delta0_goodStem hI0 hF B).reindex ![2, 0, 3]
  have hex := ((hcode.and (hsize.and hgood)).bounded_ex (.const (exp2 B))).bounded_ex
    (TermDefinable.const (exp2 (B * Q)))
  have hsum : Delta0Definable (fun w : Fin 2 → M ↦ w 0 + w 1 = Q) :=
    ((Delta0Function.var 0).add (.var 1)).eq (.const Q)
  refine ((hsum.imp hex).bounded_all (TermDefinable.const (Q + 1))).congr (fun w ↦ ?_)
  change (∀ t < Q + 1, w 0 + t = Q →
    ∃ α < exp2 (B * Q), ∃ A < exp2 B,
      α < exp2 (B * w 0) ∧ exp2 (profileExponent r Q k * t) ≤ cardMask B A ∧
        GoodStem r F B α (w 0) A) ↔ _
  simp only [StemExists, lt_add_one_iff]

end Pigeonhole_Principle
