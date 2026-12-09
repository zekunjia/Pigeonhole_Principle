module

public import Pigeonhole_Principle.FullArithmeticRegularity
public import Pigeonhole_Principle.CodedUltrapowerRows

@[expose] public section

namespace Pigeonhole_Principle

universe u

variable {M : Type u} [ExpArith M]

def FirstOrderFunction {q : ℕ} (f : (Fin q → M) → M) : Prop :=
  FirstOrderDefinable (fun v : Fin (q + 1) → M ↦ f (Fin.init v) = v (Fin.last q))

namespace FirstOrderFunction

variable {q : ℕ} {f g : (Fin q → M) → M}

theorem of_delta0 (hf : Delta0Function f) : FirstOrderFunction f :=
  FirstOrderDefinable.of_delta0 hf.1

theorem congr (hf : FirstOrderFunction f) (h : ∀ v, f v = g v) :
    FirstOrderFunction g := FirstOrderDefinable.congr hf (fun v ↦ by rw [h])

theorem var (i : Fin q) : FirstOrderFunction (fun v : Fin q → M ↦ v i) :=
  of_delta0 (.var i)

theorem const (a : M) : FirstOrderFunction (fun _ : Fin q → M ↦ a) :=
  of_delta0 (.const a)

end FirstOrderFunction

namespace FirstOrderDefinable

variable {q r s : ℕ}

theorem fin_all {P : Fin r → (Fin q → M) → Prop}
    (hP : ∀ i, FirstOrderDefinable (P i)) :
    FirstOrderDefinable (fun v ↦ ∀ i, P i v) := by
  induction r with
  | zero => exact truth.congr (fun _ ↦ by simp)
  | succ r ih =>
    exact ((hP 0).and (ih (fun i ↦ hP i.succ))).congr
      (fun _ ↦ ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i,
        fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩)

theorem exs {P : (Fin (q + r) → M) → Prop} (hP : FirstOrderDefinable P) :
    FirstOrderDefinable (fun v : Fin q → M ↦ ∃ w : Fin r → M, P (Fin.append v w)) := by
  induction r with
  | zero =>
    exact hP.congr (fun v ↦ by
      constructor
      · intro h
        exact ⟨Fin.elim0, by simpa using h⟩
      · rintro ⟨w, h⟩
        have hw : w = Fin.elim0 := funext fun i ↦ i.elim0
        simpa [hw] using h)
  | succ r ih =>
    have h := ih hP.ex
    refine h.congr fun v ↦ ?_
    constructor
    · rintro ⟨w, y, hy⟩
      exact ⟨Fin.snoc w y, by simpa only [Fin.append_snoc] using hy⟩
    · rintro ⟨w, hw⟩
      exact ⟨Fin.init w, w (Fin.last r), by
        simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hw⟩

theorem comp {P : (Fin q → M) → Prop} (hP : FirstOrderDefinable P)
    (f : Fin q → (Fin r → M) → M) (hf : ∀ i, FirstOrderFunction (f i)) :
    FirstOrderDefinable (fun v ↦ P (fun i ↦ f i v)) := by
  have hgraphs (i : Fin q) : FirstOrderDefinable (fun v : Fin (r + q) → M ↦
      f i (fun j ↦ v (Fin.castAdd q j)) = v (Fin.natAdd r i)) := by
    exact (FirstOrderDefinable.reindex (hf i)
      (Fin.snoc (fun j : Fin r ↦ Fin.castAdd q j) (Fin.natAdd r i))).congr (fun v ↦ by
        simp only [Fin.comp_snoc, Fin.init_snoc, Fin.snoc_last]
        rfl)
  have h := ((hP.reindex (Fin.natAdd r)).and (fin_all hgraphs)).exs
  refine h.congr fun v ↦ ?_
  simp only [Fin.append_left, Fin.append_right]
  have henv (w : Fin q → M) : Fin.append v w ∘ Fin.natAdd r = w := by
    funext i
    simp
  constructor
  · rintro ⟨w, hw, heq⟩
    have heq' : (fun i ↦ f i v) = w := funext heq
    simpa only [henv, heq'] using hw
  · intro hv
    exact ⟨fun i ↦ f i v, by simpa only [henv] using hv, fun _ ↦ rfl⟩

end FirstOrderDefinable

namespace FirstOrderFunction

variable {q r : ℕ} {f g : (Fin q → M) → M}

theorem reindex (hf : FirstOrderFunction f) (ρ : Fin q → Fin r) :
    FirstOrderFunction (fun v ↦ f (v ∘ ρ)) := by
  exact (FirstOrderDefinable.reindex hf
    (Fin.snoc (fun j : Fin q ↦ (ρ j).castSucc) (Fin.last r))).congr (fun v ↦ by
      simp only [Fin.comp_snoc, Fin.init_snoc, Fin.snoc_last]
      rfl)

theorem comp (hf : FirstOrderFunction f) (g : Fin q → (Fin r → M) → M)
    (hg : ∀ i, FirstOrderFunction (g i)) :
    FirstOrderFunction (fun v ↦ f (fun i ↦ g i v)) := by
  exact (FirstOrderDefinable.comp hf
    (Fin.snoc (fun i : Fin q ↦ fun v : Fin (r + 1) → M ↦ g i (Fin.init v))
      (fun v ↦ v (Fin.last r))) (by
        intro j
        cases j using Fin.lastCases
        · simpa only [Fin.snoc_last] using (var (M := M) (Fin.last r))
        · rename_i i
          simpa only [Fin.snoc_castSucc] using ((hg i).reindex Fin.castSucc).congr
            (fun v ↦ congrArg (g i) (by ext j; rfl)))).congr (fun v ↦ by
          have heval : (fun j : Fin (q + 1) ↦
              (Fin.snoc (α := fun _ ↦ (Fin (r + 1) → M) → M)
                (fun i : Fin q ↦ fun w ↦ g i (Fin.init w))
                (fun w ↦ w (Fin.last r)) j) v) =
              Fin.snoc (fun i : Fin q ↦ g i (Fin.init v)) (v (Fin.last r)) := by
            ext j
            cases j using Fin.lastCases <;> simp
          rw [heval, Fin.init_snoc, Fin.snoc_last])

theorem add (hf : FirstOrderFunction f) (hg : FirstOrderFunction g) :
    FirstOrderFunction (fun v ↦ f v + g v) :=
  (of_delta0 (Delta0Function.add (.var 0) (.var 1))).comp ![f, g]
    (by intro i; fin_cases i; exact hf; exact hg)

theorem mul (hf : FirstOrderFunction f) (hg : FirstOrderFunction g) :
    FirstOrderFunction (fun v ↦ f v * g v) :=
  (of_delta0 (Delta0Function.mul (.var 0) (.var 1))).comp ![f, g]
    (by intro i; fin_cases i; exact hf; exact hg)

theorem exp2 (hf : FirstOrderFunction f) :
    FirstOrderFunction (fun v ↦ ExpArith.exp2 (f v)) :=
  (of_delta0 (Delta0Function.exp2 (.var 0))).comp ![f]
    (by intro i; fin_cases i; exact hf)

theorem subM (hf : FirstOrderFunction f) (hg : FirstOrderFunction g) :
    FirstOrderFunction (fun v ↦ ExpArith.subM (f v) (g v)) :=
  (of_delta0 (Delta0Function.subM (.var 0) (.var 1))).comp ![f, g]
    (by intro i; fin_cases i; exact hf; exact hg)

end FirstOrderFunction

end Pigeonhole_Principle
