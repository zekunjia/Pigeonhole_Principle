module

public import Pigeonhole_Principle.PlacedModels

@[expose] public section

namespace Pigeonhole_Principle.CardinalPadding

open PlacedModels

universe u
variable {Ω M : Type u} [ExpArith M]

private theorem extend_labels {X Y : Type u} (f : X ↪ Ω) (e : X ↪ Y)
    (free : Y ↪ ((Set.range f)ᶜ : Set Ω)) :
    ∃ g : Y ↪ Ω, ∀ x, g (e x) = f x := by
  classical
  let g (y : Y) := if h : y ∈ Set.range e then f h.choose else (free y).val
  have old (x : X) : g (e x) = f x := by
    have h : e x ∈ Set.range e := ⟨x,rfl⟩
    simp only [g,dite_eq_left h]
    exact congrArg f (e.injective h.choose_spec)
  have fresh {y : Y} (hy : y ∉ Set.range e) : g y = (free y).val := dite_eq_right hy
  refine ⟨⟨g, ?_⟩,old⟩
  intro y z eq
  by_cases hy : y ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hy
    by_cases hz : z ∈ Set.range e
    · obtain ⟨b,rfl⟩ := hz
      rw [old,old] at eq
      exact congrArg e (f.injective eq)
    · rw [old,fresh hz] at eq
      exact ((free z).property ⟨a,eq⟩).elim
  · by_cases hz : z ∈ Set.range e
    · obtain ⟨b,rfl⟩ := hz
      rw [fresh hy,old] at eq
      exact ((free y).property ⟨b,eq.symm⟩).elim
    · exact free.injective (Subtype.ext ((fresh hy).symm.trans (eq.trans (fresh hz))))

private theorem room_step [Infinite Ω] (A : Placed Ω)
    (small : Cardinal.mk A.Model < Cardinal.mk Ω) :
    ∃ B : Placed Ω, A ≤ B ∧ Cardinal.mk B.Model = Cardinal.mk A.Model ∧
      ∃ (b : B.Model), ∀ a : A.Model, B.label b ≠ A.label a := by
  classical
  obtain ⟨N,arith,hN,e,c,he,initial,above,card,_⟩ :=
    MacDowellSpecker.exists_proper_elementary_end_extension A.pa
  let _ := arith
  have hr : Cardinal.mk (Set.range A.label) < Cardinal.mk Ω := by
    rw [Cardinal.mk_range_eq _ A.label.injective]; exact small
  have room : Cardinal.mk N ≤ Cardinal.mk ((Set.range A.label)ᶜ : Set Ω) := by
    rw [Cardinal.mk_compl_of_infinite _ hr,card]; exact small.le
  obtain ⟨free⟩ := (Cardinal.le_def _ _).mp room
  obtain ⟨g,hg⟩ := extend_labels A.label ⟨e,he.injective⟩ free
  let B : Placed Ω := ⟨N,arith,hN,g⟩
  refine ⟨B,⟨e,he,initial,hg⟩,card,c,fun a h ↦ ?_⟩
  exact (above a).ne (g.injective ((hg a).trans h.symm))

theorem exists_prescribed_cardinal_extension (hPA : ModelsFirstOrderPA M)
    (Ω : Type u) (big : Cardinal.mk M < Cardinal.mk Ω) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (e : M → N), IsFirstOrderElementary e ∧ ModelsFirstOrderPA N ∧
        (∀ a y, y ≤ e a → ∃ b, e b = y) ∧ Cardinal.mk N = Cardinal.mk Ω := by
  classical
  obtain ⟨label⟩ := (Cardinal.le_def _ _).mp big.le
  let _ : Infinite Ω := Infinite.of_injective _ label.injective
  let A : Placed Ω := ⟨M,inferInstance,hPA,label⟩
  obtain ⟨B,hAB,maximal⟩ := zorn_le_nonempty_Ici₀ A (by
    intro c _ lin C hC
    exact (Tower.upper (⟨c,lin,C,hC⟩ : Tower Ω))) A le_rfl
  obtain ⟨e,he,hi,_⟩ := hAB
  refine ⟨B.Model,B.arith,e,he,B.pa,hi, ?_⟩
  apply le_antisymm (Cardinal.mk_le_of_injective B.label.injective)
  apply le_of_not_gt
  intro small
  obtain ⟨C,hBC,_,c,fresh⟩ := room_step B small
  obtain ⟨f,_,_,hf⟩ := maximal hBC
  exact fresh (f c) (hf c).symm

theorem exists_larger_elementary_end_extension (hPA : ModelsFirstOrderPA M) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (e : M → N), IsFirstOrderElementary e ∧ ModelsFirstOrderPA N ∧
        (∀ a y, y ≤ e a → ∃ b, e b = y) ∧ Cardinal.mk M < Cardinal.mk N := by
  have big : Cardinal.mk M < Cardinal.mk (Set M) := by simpa only [Cardinal.mk_set] using Cardinal.cantor (Cardinal.mk M)
  obtain ⟨N,arith,e,he,hN,hi,card⟩ := exists_prescribed_cardinal_extension hPA (Set M) big
  exact ⟨N,arith,e,he,hN,hi,card ▸ big⟩

theorem exists_countably_cofinal_extension (hPA : ModelsFirstOrderPA M) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (e : M → N), IsFirstOrderElementary e ∧ ModelsFirstOrderPA N ∧
        (∀ a y, y ≤ e a → ∃ b, e b = y) ∧
        ∃ v : ℕ → N, ∀ a, ∃ n, a < v n := by
  classical
  let Ω := Set M
  have hbase : Cardinal.mk M < Cardinal.mk Ω := by
    simpa only [Ω,Cardinal.mk_set] using Cardinal.cantor (Cardinal.mk M)
  obtain ⟨label⟩ := (Cardinal.le_def _ _).mp hbase.le
  let _ : Infinite Ω := Infinite.of_injective _ label.injective
  let Small := {A : Placed Ω // Cardinal.mk A.Model < Cardinal.mk Ω}
  let base : Small := ⟨⟨M,inferInstance,hPA,label⟩,hbase⟩
  have step (a : Small) : ∃ b : Small, a.val ≤ b.val ∧
      ∃ c : b.val.Model, ∀ x, b.val.label c ≠ a.val.label x := by
    obtain ⟨B,le,card,fresh⟩ := room_step a.val a.property
    exact ⟨⟨B,card ▸ a.property⟩,le,fresh⟩
  choose nxt leStep witness fresh using step
  let s : ℕ → Small := Nat.rec base (fun _ a ↦ nxt a)
  let stage (n : ℕ) := (s n).val
  have hstep n : stage n ≤ stage (n+1) := leStep (s n)
  have mono : Monotone stage := monotone_nat_of_le_succ hstep
  let T : Tower Ω := {
    stages := Set.range stage
    linear := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
      exact (le_total i j).imp (fun h ↦ mono h) (fun h ↦ mono h)
    nonempty := ⟨stage 0,0,rfl⟩ }
  have mem (n : ℕ) : stage n ∈ T.stages := ⟨n,rfl⟩
  refine ⟨T.Union,T.arith,T.incl (mem 0),T.elementary (mem 0),T.pa,T.initial (mem 0),
    fun n ↦ T.incl (mem (n+1)) (witness (s n)), ?_⟩
  intro a
  obtain ⟨A,hA,x,rfl⟩ := T.represents a
  obtain ⟨n,rfl⟩ := hA
  obtain ⟨e,_,hi,hl⟩ := hstep n
  have hc : e x < witness (s n) := by
    apply lt_of_not_ge
    intro h
    obtain ⟨b,hb⟩ := hi x _ h
    exact fresh (s n) b ((congrArg (stage (n+1)).label hb).symm.trans (hl b))
  have he0 : IsSigmaElementary 0 (T.incl (mem (n+1))) :=
    IsFirstOrderElementary.sigma (T.elementary _) 0
  have heq : T.incl (mem (n+1)) (e x) = T.incl (mem n) x := Subtype.ext (hl x)
  exact ⟨n,heq ▸ (he0.lt_iff _ _).mp hc⟩

theorem exists_larger_countably_cofinal_end_extension (hPA : ModelsFirstOrderPA M) :
    ∃ (N : Type u) (arith : ExpArith N), let _ := arith
      ∃ (e : M → N), IsFirstOrderElementary e ∧ ModelsFirstOrderPA N ∧
        (∀ a y, y ≤ e a → ∃ b, e b = y) ∧ Cardinal.mk M < Cardinal.mk N ∧
        ∃ v : ℕ → N, ∀ a, ∃ n, a < v n := by
  obtain ⟨L,arith,e,he,hL,hi,large⟩ := exists_larger_elementary_end_extension hPA
  let _ := arith
  obtain ⟨N,arithN,f,hf,hN,hj,cof⟩ := exists_countably_cofinal_extension hL
  let _ := arithN
  refine ⟨N,arithN,f ∘ e,hf.comp he,hN,?_,large.trans_le (Cardinal.mk_le_of_injective hf.injective),cof⟩
  intro a y h
  obtain ⟨z,rfl⟩ := hj (e a) y h
  have hf0 : IsSigmaElementary 0 f := hf.sigma 0
  obtain ⟨b,hb⟩ := hi a z ((hf0.le_iff _ _).mpr h)
  exact ⟨b,congrArg f hb⟩

end Pigeonhole_Principle.CardinalPadding
