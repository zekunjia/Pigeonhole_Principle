module

public import Pigeonhole_Principle.FunctionClosure
public import Pigeonhole_Principle.BoundedComprehension

@[expose] public section

namespace Pigeonhole_Principle

open ExpArith

variable {M : Type*} [ExpArith M]

omit [ExpArith M] in
theorem append_two {m : ℕ} (a : Fin m → M) (x y : M) :
    Fin.append a ![x, y] = Fin.snoc (Fin.snoc a x) y := by
  have h : ![x, y] = Fin.snoc ![x] y := by
    ext i
    fin_cases i <;> rfl
  rw [h, Fin.append_snoc, Fin.append_right_eq_snoc]
  rfl

namespace Delta0Definable

theorem exists_seq_code {R : (Fin 2 → M) → Prop}
    (hR : Delta0Definable R) (hI0 : ModelsISigma 0 M ∅) (K a : M)
    (htotal : ∀ x < a, ∃ y < exp2 K, R ![x, y]) :
    ∃ c < exp2 (K * a), ∀ x < a, R ![x, seqAt K c x] := by
  obtain ⟨m, v, φ, hφ, heq⟩ := hR
  have hev (x y : M) : φ.Holds (Fin.snoc (Fin.snoc v x) y) Fin.elim0 ↔ R ![x, y] := by
    simpa only [append_two] using heq ![x, y]
  obtain ⟨c, hc, hs⟩ := ExpArith.exists_seq_code_of_isigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ j.elim0) K a (fun x hx ↦ by
      obtain ⟨y, hy, hr⟩ := htotal x hx
      exact ⟨y, hy, (hev x y).mpr hr⟩)
  exact ⟨c, hc, fun x hx ↦ (hev x _).mp (hs x hx)⟩

theorem exists_bitmask {P : (Fin 1 → M) → Prop}
    (hP : Delta0Definable P) (hI0 : ModelsISigma 0 M ∅) (a : M) :
    ∃ A < exp2 a, ∀ x < a, bitM A x = 1 ↔ P ![x] := by
  obtain ⟨m, v, φ, hφ, heq⟩ := hP
  have hev (x : M) : φ.Holds (Fin.snoc v x) Fin.elim0 ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  obtain ⟨A, hA, hs⟩ := exists_bitmask_of_sigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ j.elim0) a
  exact ⟨A, hA, fun x hx ↦ (hs x hx).trans (hev x)⟩

theorem exists_least {P : (Fin 1 → M) → Prop}
    (hP : Delta0Definable P) (hI0 : ModelsISigma 0 M ∅)
    (hex : ∃ x : M, P ![x]) :
    ∃ x : M, P ![x] ∧ ∀ y < x, ¬ P ![y] := by
  obtain ⟨m, v, φ, hφ, heq⟩ := hP
  have hev (x : M) : φ.Holds (Fin.snoc v x) Fin.elim0 ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  obtain ⟨x, hx, hmin⟩ := exists_least_sigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ j.elim0) (by obtain ⟨x, hx⟩ := hex; exact ⟨x, (hev x).mpr hx⟩)
  exact ⟨x, (hev x).mp hx, fun y hy hp ↦ hmin y hy ((hev y).mpr hp)⟩

theorem exists_greatest {P : (Fin 1 → M) → Prop}
    (hP : Delta0Definable P) (hI0 : ModelsISigma 0 M ∅) (a : M)
    (hex : ∃ x < a, P ![x]) :
    ∃ x < a, P ![x] ∧ ∀ y < a, P ![y] → y ≤ x := by
  obtain ⟨m, v, φ, hφ, heq⟩ := hP
  have hev (x : M) : φ.Holds (Fin.snoc v x) Fin.elim0 ↔ P ![x] := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using heq ![x]
  obtain ⟨x, hxa, hx, hmax⟩ := exists_greatest_sigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ j.elim0) a (by
      obtain ⟨x, hxa, hx⟩ := hex
      exact ⟨x, hxa, (hev x).mpr hx⟩)
  refine ⟨x, hxa, (hev x).mp hx, fun y hya hy ↦ ?_⟩
  by_contra hlt
  exact hmax y hya (not_le.mp hlt) ((hev y).mpr hy)

end Delta0Definable

namespace Delta0Function

theorem exists_seq_code {f : (Fin 1 → M) → M}
    (hf : Delta0Function f) (hI0 : ModelsISigma 0 M ∅) (K a : M)
    (hbound : ∀ x < a, f ![x] < ExpArith.exp2 K) :
    ∃ c < ExpArith.exp2 (K * a), ∀ x < a, ExpArith.seqAt K c x = f ![x] := by
  have hgraph : Delta0Definable (fun v : Fin 2 → M ↦ f ![v 0] = v 1) :=
    hf.1.congr (fun v ↦ by
      have h : (fun i : Fin 1 ↦ v i.castSucc) = ![v 0] := by
        ext i
        fin_cases i
        rfl
      simp only [h]
      rfl)
  obtain ⟨c, hc, hs⟩ := Delta0Definable.exists_seq_code hgraph hI0 K a
    (fun x hx ↦ ⟨f ![x], hbound x hx, rfl⟩)
  exact ⟨c, hc, fun x hx ↦ (hs x hx).symm⟩

end Delta0Function

end Pigeonhole_Principle
