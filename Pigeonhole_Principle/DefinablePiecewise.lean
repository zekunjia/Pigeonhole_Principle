module

public import Pigeonhole_Principle.FunctionClosure

@[expose] public section

namespace Pigeonhole_Principle

variable {M : Type*} [ExpArith M]

namespace Delta0Function

theorem ite {n : ℕ} {P : (Fin n → M) → Prop} (hP : Delta0Definable P)
    {f g : (Fin n → M) → M} (hf : Delta0Function f) (hg : Delta0Function g)
    [DecidablePred P] : Delta0Function (fun v ↦ if P v then f v else g v) := by
  have hp := hP.reindex Fin.castSucc
  have hgraph := (hp.and hf.1).or (hp.not.and hg.1)
  refine ⟨hgraph.congr (fun v ↦ ?_), ?_⟩
  · by_cases h : P (fun j ↦ v j.castSucc) <;> simp [h, Function.comp_def]
  · obtain ⟨bf, hbf, hfbound⟩ := hf.2
    obtain ⟨bg, hbg, hgbound⟩ := hg.2
    refine ⟨fun v ↦ bf v + bg v, hbf.add hbg, fun v ↦ ?_⟩
    change (if P v then f v else g v) < bf v + bg v
    split_ifs
    · exact lt_of_lt_of_le (hfbound v) le_self_add
    · exact lt_of_lt_of_le (hgbound v) le_add_self

end Delta0Function

end Pigeonhole_Principle
