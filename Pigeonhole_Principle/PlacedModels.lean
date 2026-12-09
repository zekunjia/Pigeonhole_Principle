module

public import Pigeonhole_Principle.MacDowellSpecker
public import Pigeonhole_Principle.RawArithmeticModels
public import Mathlib.Order.Zorn

@[expose] public section

namespace Pigeonhole_Principle.PlacedModels

open ExpArith FirstOrderProof

universe u
variable {Ω : Type u}

structure Placed (Ω : Type u) where
  Model : Type u
  arith : ExpArith Model
  pa : @ModelsFirstOrderPA Model arith
  label : Model ↪ Ω

attribute [instance] Placed.arith

namespace Placed

instance : Preorder (Placed Ω) where
  le A B := ∃ e : A.Model → B.Model, IsFirstOrderElementary e ∧
    (∀ (a : A.Model) (y : B.Model), y ≤ e a → ∃ b, e b = y) ∧
    ∀ a, B.label (e a) = A.label a
  le_refl A := ⟨id, IsFirstOrderElementary.refl, fun _ y _ ↦ ⟨y,rfl⟩, fun _ ↦ rfl⟩
  le_trans := by
    rintro A B C ⟨e,he,hi,hl⟩ ⟨f,hf,hj,hm⟩
    refine ⟨f ∘ e,hf.comp he, ?_, fun a ↦ (hm _).trans (hl a)⟩
    intro a y hy
    obtain ⟨z,rfl⟩ := hj (e a) y hy
    have hf0 : IsSigmaElementary 0 f := hf.sigma 0
    obtain ⟨b,hb⟩ := hi a z ((hf0.le_iff _ _).mpr hy)
    exact ⟨b,congrArg f hb⟩

end Placed

structure Tower (Ω : Type u) where
  stages : Set (Placed Ω)
  linear : IsChain (· ≤ ·) stages
  nonempty : stages.Nonempty

namespace Tower

variable (T : Tower Ω)

def Union := {x : Ω // ∃ A ∈ T.stages, x ∈ Set.range A.label}

def incl {A : Placed Ω} (hA : A ∈ T.stages) (x : A.Model) : T.Union :=
  ⟨A.label x,A,hA,x,rfl⟩

theorem incl_injective {A : Placed Ω} (hA : A ∈ T.stages) : Function.Injective (T.incl hA) :=
  fun _ _ h ↦ A.label.injective (congrArg Subtype.val h)

private theorem comparable {A B : Placed Ω} (ha : A ∈ T.stages) (hb : B ∈ T.stages) :
    A ≤ B ∨ B ≤ A := by
  by_cases h : A = B
  · exact Or.inl (h ▸ le_refl _)
  · exact T.linear ha hb h

theorem represents (x : T.Union) : ∃ A, ∃ hA : A ∈ T.stages, ∃ a : A.Model, T.incl hA a = x := by
  obtain ⟨A,hA,a,ha⟩ := x.property
  exact ⟨A,hA,a,Subtype.ext ha⟩

private theorem compatible {A B : Placed Ω} (ha : A ∈ T.stages) (hb : B ∈ T.stages)
    (hle : A ≤ B) : ∃ e : A.Model → B.Model, IsFirstOrderElementary e ∧
        (∀ a y, y ≤ e a → ∃ b, e b = y) ∧ ∀ a, T.incl hb (e a) = T.incl ha a := by
  obtain ⟨e,he,hi,hl⟩ := hle
  exact ⟨e,he,hi,fun a ↦ Subtype.ext (hl a)⟩

theorem representsTuple : ∀ {m : ℕ} (v : Fin m → T.Union),
    ∃ A, ∃ ha : A ∈ T.stages, ∃ w : Fin m → A.Model, T.incl ha ∘ w = v
  | 0, v => by
    obtain ⟨A,ha⟩ := T.nonempty
    exact ⟨A,ha,Fin.elim0,funext (fun i ↦ i.elim0)⟩
  | m+1, v => by
    obtain ⟨A,ha,w,hw⟩ := representsTuple (Fin.init v)
    obtain ⟨B,hb,b,hb'⟩ := T.represents (v (Fin.last m))
    obtain le | le := T.comparable ha hb
    · obtain ⟨e,_,_,he⟩ := T.compatible ha hb le
      refine ⟨B,hb,Fin.snoc (e ∘ w) b, ?_⟩
      have h : T.incl hb ∘ (e ∘ w) = T.incl ha ∘ w := funext fun i ↦ he _
      rw [Fin.comp_snoc,h,hw,hb',Fin.snoc_init_self]
    · obtain ⟨f,_,_,hf⟩ := T.compatible hb ha le
      refine ⟨A,ha,Fin.snoc w (f b), ?_⟩
      rw [Fin.comp_snoc, hw, hf, hb', Fin.snoc_init_self]

noncomputable def liftFn {m : ℕ}
    (F : ∀ A : Placed Ω, (Fin m → A.Model) → A.Model) (v : Fin m → T.Union) : T.Union :=
  let h := (T.representsTuple v).choose_spec
  T.incl h.choose (F _ h.choose_spec.choose)

private theorem liftFn_on {m : ℕ} (F : ∀ A : Placed Ω, (Fin m → A.Model) → A.Model)
    (nat : ∀ (A B : Placed Ω) (e : A.Model → B.Model), IsFirstOrderElementary e →
      ∀ w : Fin m → A.Model, e (F A w) = F B (e ∘ w))
    {A : Placed Ω} (ha : A ∈ T.stages) (v : Fin m → A.Model) :
    T.liftFn F (T.incl ha ∘ v) = T.incl ha (F A v) := by
  let h := T.representsTuple (T.incl ha ∘ v)
  let B := h.choose
  let hb := h.choose_spec.choose
  let w := h.choose_spec.choose_spec.choose
  have heq : T.incl hb ∘ w = T.incl ha ∘ v := h.choose_spec.choose_spec.choose_spec
  change T.incl hb (F B w) = T.incl ha (F A v)
  obtain le | le := T.comparable ha hb
  · obtain ⟨e,he,_,hi⟩ := T.compatible ha hb le
    have hw : e ∘ v = w := funext (fun i ↦ T.incl_injective hb ((hi _).trans (congrFun heq i).symm))
    rw [← hw, ← nat A B e he, hi]
  · obtain ⟨f,hf,_,hi⟩ := T.compatible hb ha le
    have hw : f ∘ w = v := funext (fun i ↦ T.incl_injective ha ((hi _).trans (congrFun heq i)))
    rw [← hi (F B w), nat B A f hf, hw]

noncomputable def raw : RawArithmetic T.Union where
  zero := T.liftFn (fun _ (_ : Fin 0 → _) ↦ 0) Fin.elim0
  one := T.liftFn (fun _ (_ : Fin 0 → _) ↦ 1) Fin.elim0
  add x y := T.liftFn (fun _ (w : Fin 2 → _) ↦ w 0 + w 1) ![x,y]
  mul x y := T.liftFn (fun _ (w : Fin 2 → _) ↦ w 0 * w 1) ![x,y]
  exp2 x := T.liftFn (fun _ (w : Fin 1 → _) ↦ ExpArith.exp2 (w 0)) ![x]
  le x y := ∃ A, ∃ ha : A ∈ T.stages, ∃ a b : A.Model,
    T.incl ha a = x ∧ T.incl ha b = y ∧ a ≤ b

private theorem raw_le {A : Placed Ω} (ha : A ∈ T.stages) (x y : A.Model) :
    T.raw.le (T.incl ha x) (T.incl ha y) ↔ x ≤ y := by
  refine ⟨?_,fun h ↦ ⟨A,ha,x,y,rfl,rfl,h⟩⟩
  rintro ⟨B,hb,a,b,hax,hby,hab⟩
  obtain le | le := T.comparable ha hb
  · obtain ⟨e,he,_,hi⟩ := T.compatible ha hb le
    have he0 : IsSigmaElementary 0 e := he.sigma 0
    apply (he0.le_iff x y).mpr
    rwa [T.incl_injective hb ((hi _).trans hax.symm), T.incl_injective hb ((hi _).trans hby.symm)]
  · obtain ⟨f,hf,_,hi⟩ := T.compatible hb ha le
    have hf0 : IsSigmaElementary 0 f := hf.sigma 0
    rw [← T.incl_injective ha ((hi _).trans hax), ← T.incl_injective ha ((hi _).trans hby)]
    exact (hf0.le_iff _ _).mp hab

private theorem eval {A : Placed Ω} (ha : A ∈ T.stages) {m : ℕ} (t : L2Term m)
    (v : Fin m → A.Model) : T.raw.evalTerm (T.incl ha ∘ v) t = T.incl ha (t.eval v) := by
  have hnil : (Fin.elim0 : Fin 0 → T.Union) = T.incl ha ∘ (Fin.elim0 : Fin 0 → A.Model) :=
    funext fun i ↦ i.elim0
  have hpair (a b : A.Model) : ![T.incl ha a,T.incl ha b] = T.incl ha ∘ ![a,b] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hsingle (a : A.Model) : ![T.incl ha a] = T.incl ha ∘ ![a] :=
    funext fun i ↦ by fin_cases i; rfl
  induction t with
  | var _ => rfl
  | zero =>
    change T.liftFn (fun _ (_ : Fin 0 → _) ↦ 0) Fin.elim0 = T.incl ha 0
    rw [hnil]
    exact T.liftFn_on _ (fun _ _ _ he _ ↦ IsSigmaElementary.map_zero (he.sigma 0)) ha Fin.elim0
  | one =>
    change T.liftFn (fun _ (_ : Fin 0 → _) ↦ 1) Fin.elim0 = T.incl ha 1
    rw [hnil]
    exact T.liftFn_on _ (fun _ _ _ he _ ↦ IsSigmaElementary.map_one (he.sigma 0)) ha Fin.elim0
  | add s t ih jh =>
    simp only [RawArithmetic.evalTerm,L2Term.eval_add,ih,jh]
    change T.liftFn (fun _ (w : Fin 2 → _) ↦ w 0 + w 1) _ = _
    rw [hpair]
    exact T.liftFn_on _ (fun _ _ _ he w ↦ IsSigmaElementary.map_add (he.sigma 0) (w 0) (w 1)) ha ![s.eval v,t.eval v]
  | mul s t ih jh =>
    simp only [RawArithmetic.evalTerm,L2Term.eval_mul,ih,jh]
    change T.liftFn (fun _ (w : Fin 2 → _) ↦ w 0 * w 1) _ = _
    rw [hpair]
    exact T.liftFn_on _ (fun _ _ _ he w ↦ IsSigmaElementary.map_mul (he.sigma 0) (w 0) (w 1)) ha ![s.eval v,t.eval v]
  | exp2 t ih =>
    simp only [RawArithmetic.evalTerm,L2Term.eval_exp2,ih]
    change T.liftFn (fun _ (w : Fin 1 → _) ↦ ExpArith.exp2 (w 0)) _ = _
    rw [hsingle]
    exact T.liftFn_on _ (fun _ _ _ he w ↦ IsSigmaElementary.map_exp2 (he.sigma 0) (w 0)) ha ![t.eval v]

private theorem holds {m : ℕ} (φ : FOFormula m) :
    ∀ (A : Placed Ω) (ha : A ∈ T.stages) (v : Fin m → A.Model),
      FOHolds φ v ↔ T.raw.Holds φ (T.incl ha ∘ v) := by
  cases φ with
  | falsum => exact fun _ _ _ ↦ Iff.rfl
  | eq s t =>
    intro A ha v
    change s.eval v = t.eval v ↔ T.raw.evalTerm _ s = T.raw.evalTerm _ t
    rw [T.eval, T.eval, (T.incl_injective ha).eq_iff]
  | le s t =>
    intro A ha v
    change s.eval v ≤ t.eval v ↔ T.raw.le (T.raw.evalTerm _ s) (T.raw.evalTerm _ t)
    rw [T.eval, T.eval, T.raw_le]
  | mem i _ => exact i.elim0
  | imp φ ψ =>
    intro A ha v
    exact imp_congr (holds φ A ha v) (holds ψ A ha v)
  | all φ =>
    intro A ha v
    change (∀ x, FOHolds φ (Fin.snoc v x)) ↔ ∀ y, T.raw.Holds φ (Fin.snoc (T.incl ha ∘ v) y)
    constructor
    · intro h y
      obtain ⟨B,hb,b,rfl⟩ := T.represents y
      obtain le | le := T.comparable ha hb
      · obtain ⟨e,he,_,hi⟩ := T.compatible ha hb le
        have hn : FOHolds φ.all (e ∘ v) := (he φ.all v).mp h
        have hφ := (holds φ B hb (Fin.snoc (e ∘ v) b)).mp (hn b)
        rwa [Fin.comp_snoc, show T.incl hb ∘ (e ∘ v) = T.incl ha ∘ v from funext fun i ↦ hi _] at hφ
      · obtain ⟨f,_,_,hi⟩ := T.compatible hb ha le
        have hφ := (holds φ A ha (Fin.snoc v (f b))).mp (h (f b))
        rwa [Fin.comp_snoc, hi] at hφ
    · intro h a
      apply (holds φ A ha (Fin.snoc v a)).mpr
      simpa only [Fin.comp_snoc] using h (T.incl ha a)
termination_by sizeOf φ

theorem rawLaws : T.raw.Laws := by
  apply T.raw.laws_of_models
  intro φ hφ
  obtain ⟨A,ha⟩ := T.nonempty
  have h := (T.holds φ A ha Fin.elim0).mp (modelsExpArithmeticTheory A.Model φ hφ)
  convert h using 1

noncomputable instance arith : ExpArith T.Union := (rawLaws T).expArith

theorem elementary {A : Placed Ω} (ha : A ∈ T.stages) : IsFirstOrderElementary (T.incl ha) :=
  fun φ v ↦ (T.holds φ A ha v).trans (T.raw.holds_expArith T.rawLaws φ _).symm

theorem pa : ModelsFirstOrderPA T.Union := by
  intro m φ v hzero hstep a
  obtain ⟨A,ha,w,rfl⟩ := T.representsTuple v
  have h : FOHolds (inductionInstance φ) (T.incl ha ∘ w) :=
    (T.elementary ha (inductionInstance φ) w).mp ((holds_inductionInstance_iff φ w).mpr (A.pa φ w))
  exact (holds_inductionInstance_iff φ _).mp h hzero hstep a

theorem initial {A : Placed Ω} (ha : A ∈ T.stages) :
    ∀ a y, y ≤ T.incl ha a → ∃ b, T.incl ha b = y := by
  intro a y hy
  obtain ⟨D,hd,d,rfl⟩ := T.represents y
  obtain le | le := T.comparable ha hd
  · obtain ⟨e,_,hi,hval⟩ := T.compatible ha hd le
    have he : IsSigmaElementary 0 (T.incl hd) := IsFirstOrderElementary.sigma (T.elementary hd) 0
    have hle : d ≤ e a := (he.le_iff _ _).mpr (by rw [hval]; exact hy)
    obtain ⟨b,rfl⟩ := hi a d hle
    exact ⟨b,(hval _).symm⟩
  · obtain ⟨f,_,_,hval⟩ := T.compatible hd ha le
    exact ⟨f d,hval _⟩

theorem upper : ∃ B : Placed Ω, ∀ A ∈ T.stages, A ≤ B := by
  let B : Placed Ω := ⟨T.Union,T.arith,T.pa,⟨Subtype.val,Subtype.val_injective⟩⟩
  exact ⟨B, fun A ha ↦ ⟨T.incl ha,T.elementary ha,T.initial ha,fun _ ↦ rfl⟩⟩

end Tower
end Pigeonhole_Principle.PlacedModels
