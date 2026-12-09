module

public import Pigeonhole_Principle.CodedChoice
public import Pigeonhole_Principle.PairColor

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

namespace Delta0Function

theorem seq {n : ℕ} (hI0 : ModelsISigma 0 M ∅)
    {f g h : (Fin n → M) → M}
    (hf : Delta0Function f) (hg : Delta0Function g) (hh : Delta0Function h) :
    Delta0Function (fun v ↦ ExpArith.seqAt (f v) (g v) (h v)) :=
  ((seqAt hI0).comp ![f, g, h]
    (by intro i; fin_cases i <;> assumption)).congr (fun _ ↦ rfl)

theorem snoc_comp {r n : ℕ} {F : (Fin (r + 1) → M) → M}
    (hF : Delta0Function F) (g : Fin r → (Fin n → M) → M)
    (hg : ∀ j, Delta0Function (g j)) {z : (Fin n → M) → M}
    (hz : Delta0Function z) :
    Delta0Function (fun v ↦ F (Fin.snoc (fun j ↦ g j v) (z v))) := by
  have h := hF.comp (Fin.snoc g z) (by
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hz
    | cast j => simpa only [Fin.snoc_castSucc] using hg j)
  exact h.congr (fun v ↦ by
    congr 1
    ext j
    cases j using Fin.lastCases <;> simp)

theorem exists_tabulation {n : ℕ} {f : (Fin (n + 1) → M) → M}
    (hf : Delta0Function f) (hI0 : ModelsISigma 0 M ∅) (K a : M)
    (hbound : ∀ (v : Fin n → M) x, x < a → f (Fin.snoc v x) < ExpArith.exp2 K) :
    ∃ g : (Fin n → M) → M, Delta0Function g ∧
      (∀ v, g v < ExpArith.exp2 (K * a)) ∧
      ∀ (v : Fin n → M) x, x < a → ExpArith.seqAt K (g v) x = f (Fin.snoc v x) := by
  classical
  have hex (v : Fin n → M) : ∃ c < ExpArith.exp2 (K * a),
      ∀ x < a, ExpArith.seqAt K c x = f (Fin.snoc v x) := by
    have hv : Delta0Function (fun w : Fin 1 → M ↦ f (Fin.snoc v (w 0))) :=
      hf.snoc_comp (fun j _ ↦ v j) (fun j ↦ .const (v j)) (.var 0)
    exact hv.exists_seq_code hI0 K a (fun x hx ↦ hbound v x hx)
  choose g hgb hgs using hex
  have hf' : Delta0Function (fun w : Fin (n + 2) → M ↦
      f (Fin.snoc (fun j ↦ w j.castSucc.castSucc) (w (Fin.last (n + 1))))) :=
    hf.snoc_comp (fun j w ↦ w j.castSucc.castSucc)
      (fun j ↦ .var j.castSucc.castSucc) (.var (Fin.last (n + 1)))
  have heq : Delta0Definable (fun w : Fin (n + 2) → M ↦
      ExpArith.seqAt K (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) =
        f (Fin.snoc (fun j ↦ w j.castSucc.castSucc) (w (Fin.last (n + 1))))) :=
    (seq hI0 (.const K) (.var (Fin.last n).castSucc)
      (.var (Fin.last (n + 1)))).eq hf'
  have hall := heq.bounded_all (TermDefinable.const a)
  have hb : Delta0Definable (fun w : Fin (n + 1) → M ↦
      w (Fin.last n) < ExpArith.exp2 (K * a)) :=
    Delta0Function.lt (.var (Fin.last n)) (.const (ExpArith.exp2 (K * a)))
  have hgraph : Delta0Definable (fun w : Fin (n + 1) → M ↦
      g (fun j ↦ w j.castSucc) = w (Fin.last n)) := by
    refine (hb.and hall).congr (fun w ↦ ?_)
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · rintro ⟨hw, he⟩
      exact seqAt_ext hI0 (hgb _) hw
        (fun x hx ↦ (hgs _ x hx).trans (he x hx).symm)
    · intro he
      rw [← he]
      exact ⟨hgb _, hgs _⟩
  exact ⟨g, ⟨hgraph, (fun _ ↦ ExpArith.exp2 (K * a)), .const _, hgb⟩, hgb, hgs⟩

end Delta0Function

end Pigeonhole_Principle
