module

public import Pigeonhole_Principle.BoundedFormulaOracleUse
public import Pigeonhole_Principle.OracleEmptyInterpretation
public import Pigeonhole_Principle.OracleTuringTraces
public import Pigeonhole_Principle.BoundedComprehension

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence

open ExpArith

universe u
variable {M : Type u} [ExpArith M]

theorem substituteOracle {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0)
    (A : UniformBoundedPredicate.{u} 2) :
    ∃ ψ : FOFormula (m+1), ψ.IsSigma0 ∧ ∀ {M : Type u} [ExpArith M]
      (_hI0 : ModelsISigma 0 M ∅) (s : M) (v : Fin m → M),
      FOHolds ψ (Fin.cons s v) ↔ φ.Holds v (fun _ => {x | A.eval ![s,x]}) := by
  induction hφ with
  | falsum => exact ⟨.falsum,.falsum,fun _ _ _ => Iff.rfl⟩
  | eq t q =>
    refine ⟨.eq (t.rename Fin.succ) (q.rename Fin.succ),.eq _ _,?_⟩
    intro M _ hI0 s v
    simp [FOHolds,L2Term.eval_rename,Function.comp_def]
  | le t q =>
    refine ⟨.le (t.rename Fin.succ) (q.rename Fin.succ),.le _ _,?_⟩
    intro M _ hI0 s v
    simp [FOHolds,L2Term.eval_rename,Function.comp_def]
  | mem j t =>
    let F := A.comp ![.var 0, UniformBoundedFunction.term (t.rename Fin.succ)]
    refine ⟨F.formula,F.delta0,?_⟩
    intro M _ hI0 s v
    rw [F.holds_iff hI0, L2Formula.holds_mem]
    change A.eval (fun i => _) ↔ A.eval ![s,t.eval v]
    apply iff_of_eq
    apply congrArg A.eval
    ext i
    fin_cases i
    · rfl
    · simp [UniformBoundedFunction.term, L2Term.eval_rename, Function.comp_def]
  | imp _ _ hi hj =>
    obtain ⟨P,hP,eP⟩ := hi
    obtain ⟨Q,hQ,eQ⟩ := hj
    exact ⟨.imp P Q,.imp hP hQ,fun h s v => imp_congr (eP h s v) (eQ h s v)⟩
  | bdAllLe t _ ih =>
    obtain ⟨P,hP,eP⟩ := ih
    refine ⟨.bdAllLe (t.rename Fin.succ) P,.bdAllLe _ hP,?_⟩
    intro M _ hI0 s v
    simp only [FOHolds,L2Formula.holds_bdAllLe,L2Term.eval_rename,Function.comp_def,Fin.cons_succ]
    exact forall_congr' fun x => imp_congr_right fun _ => by
      rw [← Fin.cons_snoc_eq_snoc_cons]; exact eP hI0 s _
  | bdExLe t _ ih =>
    obtain ⟨P,hP,eP⟩ := ih
    refine ⟨.bdExLe (t.rename Fin.succ) P,.bdExLe _ hP,?_⟩
    intro M _ hI0 s v
    simp only [FOHolds,L2Formula.holds_bdExLe,L2Term.eval_rename,Function.comp_def,Fin.cons_succ]
    exact exists_congr fun x => and_congr_right fun _ => by
      rw [← Fin.cons_snoc_eq_snoc_cons]; exact eP hI0 s _

noncomputable def haltWitness : UniformBoundedPredicate.{u} 2 :=
  let H := OracleTuring.haltingPredicate.{u}
  (UniformBoundedPredicate.of_formula H.formula.eraseSets H.delta0.eraseSets).comp
    ![.var 0,.var 0,(UniformBoundedFunction.var 1).unpairLeft,
      (UniformBoundedFunction.var 1).unpairRight]

def jump (M : Type u) [ExpArith M] : Set M :=
  {x | ∃ y, OracleTuring.Computes ∅ x x y}

theorem haltWitness_iff (hI0 : ModelsISigma 0 M ∅) (x w : M) :
    haltWitness.eval ![x,w] ↔ OracleTuring.Halts ∅ x x (mUnpair1 w) (mUnpair2 w) := by
  change FOHolds OracleTuring.haltingPredicate.formula.eraseSets
    (fun i => _) ↔ _
  rw [L2Formula.holds_eraseSets]
  have hsets : (fun _ : Fin 1 => (∅ : Set M)) = ![∅] := by ext i; fin_cases i; rfl
  rw [hsets]
  exact (OracleTuring.haltingPredicate.holds_iff hI0 ∅ _).trans
    (OracleTuring.eval_haltingPredicate ∅ _)

theorem mem_jump_iff (hI0 : ModelsISigma 0 M ∅) (x : M) :
    x ∈ jump M ↔ ∃ w, haltWitness.eval ![x,w] := by
  constructor
  · rintro ⟨y,t,ht⟩
    exact ⟨mPair y t,(haltWitness_iff hI0 _ _).mpr (by
      simpa only [mUnpair1_mPair hI0,mUnpair2_mPair hI0] using ht)⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,_,(haltWitness_iff hI0 _ _).mp hw⟩

noncomputable def approximation (H : UniformBoundedPredicate.{u} 2) : UniformBoundedPredicate.{u} 2 :=
  (H.comp ![.var 1, .var 2]).exBound (.var 0)

theorem approximation_iff (H : UniformBoundedPredicate.{u} 2) (s x : M) :
    (approximation H).eval ![s,x] ↔ ∃ w < s, H.eval ![x,w] := by
  simp only [approximation,UniformBoundedPredicate.eval_exBound,
    UniformBoundedPredicate.eval_comp,UniformBoundedFunction.eval_var,Matrix.cons_val_zero]
  exact exists_congr fun w => and_congr_right fun _ => by
    apply iff_of_eq
    apply congrArg H.eval
    ext i; fin_cases i <;> simp

theorem approximation_stabilizes (H : UniformBoundedPredicate.{u} 2) (hI : ModelsFirstOrderISigma 1 M) (b : M) :
    ∃ a : M, ∀ s ≥ a, ∀ x < b, (∃ w, H.eval ![x,w]) ↔ (approximation H).eval ![s,x] := by
  have bI : ModelsISigma 1 M ∅ := (modelsFirstOrderISigma_iff 1 M).mp hI
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have hc : ModelsSPi 0 M ∅ := (modelsISigma_one_iff_modelsSPi_zero hI0).mp bI
  obtain ⟨a,ha⟩ := hc H.formula H.delta0 (Fin.elim0 : Fin 0 → M)
    (Fin.elim0 : Fin 0 → Set M) (fun i => i.elim0) b
  have hval (x w : M) :
      H.formula.Holds (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) x) w) Fin.elim0 ↔
      H.eval ![x,w] := by
    have hrel : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) x) w = ![x,w] := by
      ext i; fin_cases i <;> rfl
    rw [hrel]; exact H.holds_iff hI0 _
  refine ⟨a,fun s hs x hx => ?_⟩
  rw [approximation_iff]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,hv,hy⟩ := ha x hx ⟨w,(hval x w).mpr hw⟩
    exact ⟨v,hv.trans_le hs,(hval x v).mp hy⟩
  · rintro ⟨w,_,hw⟩; exact ⟨w,hw⟩

noncomputable abbrev stageMembership := approximation haltWitness.{u}

theorem stageMembership_iff (s x : M) :
    stageMembership.eval ![s,x] ↔ ∃ w < s, haltWitness.eval ![x,w] :=
  approximation_iff haltWitness s x

theorem jump_stabilizes_on_interval (hI : ModelsFirstOrderISigma 1 M) (b : M) :
    ∃ a : M, ∀ s ≥ a, ∀ x < b, x ∈ jump M ↔ stageMembership.eval ![s,x] := by
  obtain ⟨a,ha⟩ := approximation_stabilizes haltWitness hI b
  exact ⟨a,fun s hs x hx =>
    (mem_jump_iff ((modelsFirstOrderISigma_iff 0 M).mp hI.zero) x).trans (ha s hs x hx)⟩

theorem exists_sigmaTwo_oracle_formula {r : ℕ} (H : UniformBoundedPredicate.{u} 2)
    (P : UniformOraclePredicate.{u} r) :
    ∃ body : FOFormula r, body.IsSigma 2 ∧ ∀ {M : Type u} [ExpArith M]
      (_hI : ModelsFirstOrderISigma 1 M) (v : Fin r → M),
      FOHolds body v ↔ P.eval {x | ∃ z, H.eval ![x,z]} v := by
  obtain ⟨ψ,hψ,hψs⟩ := substituteOracle P.delta0 (approximation H)
  let ρ : Fin (r+1) → Fin (r+2) :=
    Fin.cons (α := fun _ => Fin (r+2)) (Fin.last (r+1)) (fun i : Fin r => i.castSucc.castSucc)
  let θ : FOFormula (r+2) := (.le (.var (Fin.last r).castSucc) (.var (Fin.last (r+1))) :
    FOFormula (r+2)).imp (ψ.renameVars ρ)
  have hθ : θ.IsSigma0 := .imp (.le _ _) (hψ.renameVars _)
  refine ⟨θ.all.ex,.ex_all_isSigma0 hθ,?_⟩
  intro M _ hI v
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  change θ.all.ex.Holds v (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_ex,L2Formula.holds_all]
  have approximation_clause (a s : M) :
      FOHolds θ (Fin.snoc (Fin.snoc v a) s) ↔
        (a ≤ s → P.eval {x | (approximation H).eval ![s,x]} v) := by
    simp only [θ,FOHolds,L2Formula.holds_imp,L2Formula.holds_le,L2Term.eval_var,L2Formula.holds_renameVars,
      Fin.snoc_castSucc,Fin.snoc_last]
    apply imp_congr_right
    intro _
    have hv : (Fin.snoc (Fin.snoc v a) s : Fin (r+2) → M) ∘ ρ = Fin.cons s v := by
      ext i; cases i using Fin.cases <;> simp [ρ]
    rw [hv]
    refine (hψs hI0 s v).trans ?_
    have hS : (fun _ : Fin 1 => {x : M | (approximation H).eval ![s,x]}) =
        ![{x : M | (approximation H).eval ![s,x]}] := by ext i; fin_cases i; rfl
    rw [hS]; exact P.holds_iff hI0 _ _
  obtain ⟨bound,hB⟩ := P.exists_oracleUse
  obtain ⟨a,ha⟩ := approximation_stabilizes H hI (bound.eval v)
  have correct (s : M) (hs : a ≤ s) : P.eval {x | ∃ z, H.eval ![x,z]} v ↔
      P.eval {x | (approximation H).eval ![s,x]} v := hB hI0 v _ _ (ha s hs)
  constructor
  · rintro ⟨b,hb⟩
    exact (correct (max a b) (le_max_left _ _)).mpr
      ((approximation_clause b _).mp (hb _) (le_max_right _ _))
  · intro yes
    exact ⟨a, fun s => (approximation_clause a s).mpr (fun h => (correct s h).mp yes)⟩

theorem exists_sigmaTwo_search_body (H : UniformBoundedPredicate.{u} 2)
    (P : UniformOraclePredicate.{u} 3) :
    ∃ body : FOFormula 2, body.IsSigma 2 ∧ ∀ {M : Type u} [ExpArith M]
      (_hI : ModelsFirstOrderISigma 1 M) (e q : M),
      FOHolds body ![e,q] ↔ ∃ w : M, P.eval {x | ∃ z, H.eval ![x,z]} ![e,q,w] := by
  obtain ⟨ψ,hψ,iffψ⟩ := exists_sigmaTwo_oracle_formula H P
  refine ⟨ψ.ex,hψ.ex,?_⟩
  intro M _ hI e q
  simp only [FOHolds,L2Formula.holds_ex]
  apply exists_congr
  intro w
  have hv : Fin.snoc ![e,q] w = ![e,q,w] := by ext i; fin_cases i <;> rfl
  rw [hv]; exact iffψ hI _

theorem eval_jump_iff_stable {r : ℕ} (P : UniformOraclePredicate.{u} r)
    (hI : ModelsFirstOrderISigma 1 M) (v : Fin r → M) :
    P.eval (jump M) v ↔ ∃ a : M, ∀ s ≥ a, P.eval {x | stageMembership.eval ![s,x]} v := by
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  obtain ⟨B,hB⟩ := P.exists_oracleUse
  obtain ⟨a,ha⟩ := jump_stabilizes_on_interval hI (B.eval v)
  have he (s : M) (hs : a ≤ s) :=
    hB hI0 v (jump M) {x | stageMembership.eval ![s,x]} (ha s hs)
  exact ⟨fun hp => ⟨a,fun s hs => (he s hs).mp hp⟩,fun ⟨c,hc⟩ =>
    (he (max a c) (le_max_left _ _)).mpr (hc _ (le_max_right _ _))⟩

theorem exists_jump_occurrence_formula (e : ℕ) :
    ∃ occ : FOFormula 1, occ.IsSigma 2 ∧
      ∀ (M : Type u) [ExpArith M] (_hI : ModelsFirstOrderISigma 1 M) (q : M),
        FOHolds occ ![q] ↔ OracleTuring.Computes (jump M) (e : M) q 1 := by
  let P : UniformOraclePredicate.{u} 2 :=
    OracleTuring.haltingPredicate.comp ![.const e,.var 0,.const 1,.var 1]
  obtain ⟨ψ,hψ,hψs⟩ := substituteOracle P.delta0 stageMembership
  let θ : FOFormula 4 := (.le (.var 2) (.var 3) : FOFormula 4).imp (ψ.renameVars ![3,0,1])
  have hθ : θ.IsSigma0 := .imp (.le _ _) (hψ.renameVars _)
  refine ⟨θ.all.ex.ex,(L2Formula.IsSigma.of_isPi ((L2Formula.IsPi.of_isSigma0 hθ).all)).ex.ex,?_⟩
  intro M _ hI q
  have hI0 : ModelsISigma 0 M ∅ := (modelsFirstOrderISigma_iff 0 M).mp hI.zero
  have stage (q t a s : M) :
      FOHolds θ (Fin.snoc (Fin.snoc (Fin.snoc ![q] t) a) s) ↔
        (a ≤ s → P.eval {x | stageMembership.eval ![s,x]} ![q,t]) := by
    simp only [θ,FOHolds,L2Formula.holds_imp,L2Formula.holds_le,L2Term.eval_var,
      L2Formula.holds_renameVars]
    change (a ≤ s → FOHolds ψ _ ) ↔ _
    apply imp_congr_right
    intro _
    have hv : (Fin.snoc (Fin.snoc (Fin.snoc ![q] t) a) s : Fin 4 → M) ∘ ![3,0,1] =
        Fin.cons s ![q,t] := by ext i; fin_cases i <;> rfl
    rw [hv]
    refine (hψs hI0 s ![q,t]).trans ?_
    have hS : (fun _ : Fin 1 => {x : M | stageMembership.eval ![s,x]}) =
        ![{x : M | stageMembership.eval ![s,x]}] := by ext i; fin_cases i; rfl
    rw [hS]
    exact P.holds_iff hI0 _ _
  change θ.all.ex.ex.Holds ![q] (emptySetAssignment M) ↔ _
  simp only [L2Formula.holds_ex,L2Formula.holds_all]
  change (∃ t a : M, ∀ s : M, FOHolds θ _) ↔ ∃ t : M, _
  apply exists_congr
  intro t
  simp_rw [stage]
  apply (eval_jump_iff_stable P hI ![q,t]).symm.trans
  simp only [P,UniformOraclePredicate.eval_comp]
  have he : (fun j => ((![UniformBoundedFunction.const e,.var 0,.const 1,.var 1] :
      Fin 4 → UniformBoundedFunction.{u} 2) j).eval ![q,t]) = ![(e : M),q,1,t] := by
    ext j; fin_cases j <;> simp
  rw [he]
  exact OracleTuring.eval_haltingPredicate (jump M) ![(e : M),q,1,t]

end Pigeonhole_Principle.UniversalSequence
