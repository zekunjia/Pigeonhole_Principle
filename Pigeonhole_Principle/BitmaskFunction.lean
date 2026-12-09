module

public import Pigeonhole_Principle.FunctionTabulation
public import Pigeonhole_Principle.InternalPigeonhole

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

theorem bitmask_ext (hI0 : ModelsISigma 0 M ∅) {a A C : M}
    (hA : A < exp2 a) (hC : C < exp2 a)
    (hbits : ∀ x < a, bitM A x = bitM C x) : A = C := by
  apply seqAt_ext hI0 (K := 1) (n := a)
    (by simpa only [one_mul] using hA) (by simpa only [one_mul] using hC)
  intro x hx
  simpa only [← bitM_eq_seqAt_one] using hbits x hx

namespace Delta0Definable

theorem exists_bitmask_function {n : ℕ} {P : (Fin (n + 1) → M) → Prop}
    (hP : Delta0Definable P) (hI0 : ModelsISigma 0 M ∅) (a : M) :
    ∃ g : (Fin n → M) → M, Delta0Function g ∧
      (∀ v, g v < exp2 a) ∧
      ∀ (v : Fin n → M) x, x < a → (bitM (g v) x = 1 ↔ P (Fin.snoc v x)) := by
  classical
  have hex (v : Fin n → M) : ∃ C < exp2 a,
      ∀ x < a, bitM C x = 1 ↔ P (Fin.snoc v x) := by
    obtain ⟨m, p, φ, hφ, hφiff⟩ := hP
    obtain ⟨C, hC, hbits⟩ := exists_bitmask_of_sigma0 hI0 φ hφ
      (Fin.append p v) Fin.elim0 (fun j ↦ Fin.elim0 j) a
    refine ⟨C, hC, fun x hx ↦ (hbits x hx).trans ?_⟩
    simpa only [Fin.append_snoc] using hφiff (Fin.snoc v x)
  choose g hgb hgs using hex
  let ρ : Fin (n + 1) → Fin (n + 2) :=
    Fin.snoc (fun j ↦ j.castSucc.castSucc) (Fin.last (n + 1))
  have hP' : Delta0Definable (fun w : Fin (n + 2) → M ↦
      P (Fin.snoc (fun j ↦ w j.castSucc.castSucc) (w (Fin.last (n + 1))))) := by
    refine (hP.reindex ρ).congr (fun w ↦ ?_)
    have hw : w ∘ ρ = Fin.snoc (fun j ↦ w j.castSucc.castSucc) (w (Fin.last (n + 1))) := by
      ext j
      cases j using Fin.lastCases <;> simp [ρ]
    rw [hw]
  have hBit : Delta0Definable (fun w : Fin (n + 2) → M ↦
      bitM (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) = 1) :=
    (Delta0Function.bit hI0 (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))).eq (.const 1)
  have hall := (hBit.iff hP').bounded_all (TermDefinable.const a)
  have hb : Delta0Definable (fun w : Fin (n + 1) → M ↦ w (Fin.last n) < exp2 a) :=
    (Delta0Function.var (Fin.last n)).lt (.const (exp2 a))
  have hgraph : Delta0Definable (fun w : Fin (n + 1) → M ↦
      g (fun j ↦ w j.castSucc) = w (Fin.last n)) := by
    refine (hb.and hall).congr (fun w ↦ ?_)
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · rintro ⟨hw, he⟩
      apply bitmask_ext hI0 (hgb _) hw
      intro x hx
      exact bitM_eq_of_one_iff hI0 _ _ x ((hgs _ x hx).trans (he x hx).symm)
    · intro he
      rw [← he]
      exact ⟨hgb _, hgs _⟩
  exact ⟨g, ⟨hgraph, (fun _ ↦ exp2 a), .const _, hgb⟩, hgb, hgs⟩

end Delta0Definable

end Pigeonhole_Principle
