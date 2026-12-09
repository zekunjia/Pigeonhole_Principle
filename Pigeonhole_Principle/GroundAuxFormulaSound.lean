module

public import Pigeonhole_Principle.GroundAuxSource
public import Pigeonhole_Principle.GroundLocalTuples
public import Pigeonhole_Principle.GroundSourceDefinability

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground GroundCode

universe u
variable {M : Type u} [ExpArith M]

structure FormulaRules (k : M) (X : Set M) : Prop where
  bot (m e : M) :
    formIntro X k m (GroundCode.formNode m 0 0) True (¬ TF X (GroundCode.formNode m 0 0) e)
  equ (m x y e a b : M) :
    formIntro X k m (GroundCode.formNode m 1 (mPair x y)) (GT X m x ∧ GT X m y) ((VT X m x e a ∧ VT X m y e b) → (TF X (GroundCode.formNode m 1 (mPair x y)) e ↔ atom 0 a b ∈ X))
  ord (m x y e a b : M) :
    formIntro X k m (GroundCode.formNode m 2 (mPair x y)) (GT X m x ∧ GT X m y) ((VT X m x e a ∧ VT X m y e b) → (TF X (GroundCode.formNode m 2 (mPair x y)) e ↔ atom 1 a b ∈ X))
  imp (m x y e : M) :
    formIntro X k m (GroundCode.formNode m 3 (mPair x y)) (GF X m x ∧ GF X m y) ((GF X m x ∧ GF X m y) → (TF X (GroundCode.formNode m 3 (mPair x y)) e ↔ (TF X x e → TF X y e)))
  all (m x e w g h : M) :
    formIntro X k m (GroundCode.formNode m 4 x) (GF X (m+1) x) (((GF X (m+1) x ∧ Pack m e g h) ∧ Ext m e w (cw x g)) → (TF X (GroundCode.formNode m 4 x) e ↔ TF X x w))
  inst (m x e w t g h arg : M) :
    (((((m+1<k ∧ x<k) ∧ GF X (m+1) x) ∧ Pack m e g h) ∧ Ext m e w (cw x g)) ∧ Ext m e t arg) → TF X x w → TF X x t
  ind (m x e a b w t g h arg : M) :
    (((((((m+1<k ∧ x<k) ∧ GF X (m+1) x) ∧ Pack m e g h) ∧ Ext m e a (lit 0)) ∧ Ext m e t arg) ∧ Ext m e w (pw x g)) ∧ Ext m e b (app 0 (pw x g) (lit 1))) → (TF X x a ∧ ¬ TF X x t) → (TF X x w ∧ ¬ TF X x b)

section

variable (h₀ : ModelsISigma 0 M ∅) (X : Set M) {K : ℕ}

include h₀

private theorem term_from {p : ℕ} {r : M} (h : GT (source X K) (p:M) r) :
    ∃ t : L2Term p, r = (termKey t : M) := by
  obtain ⟨n,t,_,_,hm,ht⟩ := (source_GT h₀ X K _ _).mp h
  obtain rfl : p = n := Nat.cast_injective hm
  exact ⟨t,ht⟩

private theorem val_from {p : ℕ} {r e g : M} (h : VT (source X K) (p:M) r e g) :
    ∃ t : L2Term p, r = (termKey t : M) ∧ groundTerm (envTuple p e) t = g := by
  obtain ⟨n,t,_,_,hm,ht,hg⟩ := (source_VT h₀ X K _ _ _ _).mp h
  obtain rfl : p = n := Nat.cast_injective hm
  exact ⟨t,ht,hg⟩

private theorem form_from {p : ℕ} {r : M} (h : GF (source X K) (p:M) r) :
    ∃ φ : FOFormula p, p < K ∧ formulaKey φ < K ∧ r = (formulaKey φ : M) := by
  obtain ⟨n,φ,hp,hk,hm,he⟩ := (source_GF h₀ X K _ _).mp h
  obtain rfl : p = n := Nat.cast_injective hm
  exact ⟨φ,hp,hk,he⟩

private theorem introduce {p : ℕ} (φ : FOFormula p) (hp : p < K) {r : M}
    (hr : r = (formulaKey φ : M)) (hk : r < (K:M)) : GF (source X K) (p:M) r :=
  (source_GF h₀ X K _ _).mpr ⟨p,φ,hp,Nat.cast_lt.mp (hr ▸ hk),rfl,hr⟩

private theorem truth_at {p : ℕ} (φ : FOFormula p) (hp : p < K) {r : M}
    (hr : r = (formulaKey φ : M)) (hk : r < (K:M)) (e : M) :
    TF (source X K) r e ↔ sat X (canonicalCounter formulaKey) φ (envTuple p e) := by
  rw [source_TF h₀ X K]
  constructor
  · rintro ⟨n,ψ,_,_,hs,yes⟩
    have hkey : formulaKey ψ = formulaKey φ := Nat.cast_injective (hs.symm.trans hr)
    have htype := congrArg arity hkey
    simp only [arity_formulaKey] at htype
    obtain rfl : n = p := htype
    obtain rfl : ψ = φ := formulaKey_injective hkey
    exact yes
  · intro yes
    exact ⟨p,φ,hp,Nat.cast_lt.mp (hr ▸ hk),hr,yes⟩

end

private theorem code_bot (p : ℕ) : GroundCode.formNode (p:M) 0 0 = (formulaKey (.falsum : FOFormula p) : M) := by
  simp [formulaKey,natCast_formNode]
private theorem code_eq {p : ℕ} (a b : L2Term p) : GroundCode.formNode (p:M) 1 (mPair (termKey a:M) (termKey b:M)) =
    (formulaKey (.eq a b : FOFormula p) : M) := by simp [formulaKey,natCast_formNode,natCast_pair]
private theorem code_le {p : ℕ} (a b : L2Term p) : GroundCode.formNode (p:M) 2 (mPair (termKey a:M) (termKey b:M)) =
    (formulaKey (.le a b : FOFormula p) : M) := by simp [formulaKey,natCast_formNode,natCast_pair]
private theorem code_imp {p : ℕ} (a b : FOFormula p) : GroundCode.formNode (p:M) 3 (mPair (formulaKey a:M) (formulaKey b:M)) =
    (formulaKey (a.imp b) : M) := by simp [formulaKey,natCast_formNode,natCast_pair]
private theorem code_all {p : ℕ} (a : FOFormula (p+1)) : GroundCode.formNode (p:M) 4 (formulaKey a:M) =
    (formulaKey a.all : M) := by simp [formulaKey,natCast_formNode]

private theorem positive_eq {p : ℕ} (φ : FOFormula (p+1)) (v : Fin p → M) :
    cw (formulaKey φ : M) (packedArgs v) = canonicalCounter formulaKey φ v := by simp [cw,canonicalCounter]
private theorem pred_eq {p : ℕ} (φ : FOFormula (p+1)) (v : Fin p → M) :
    pw (formulaKey φ : M) (packedArgs v) = inductionPredecessor formulaKey φ v := by simp [pw,inductionPredecessor]

theorem fragment_formula_rules (hPA : ModelsFirstOrderPA M) {L : ℕ} (D : Fragment hPA L GroundCode.decode)
    (K : ℕ) (hKL : K ≤ L) : FormulaRules (K:M) (source D.assignment K) := by
  let X := D.assignment
  change FormulaRules (K:M) (source X K)
  have h₀ : ModelsISigma 0 M ∅ := hPA.isSigma0
  constructor
  · intro m e ⟨hm,hc⟩
    obtain ⟨p,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    let φ : FOFormula p.val := .falsum
    refine ⟨fun _ ↦ introduce h₀ X φ p.isLt (code_bot _) hc,?_⟩
    rw [truth_at h₀ X φ p.isLt (code_bot _) hc,show φ = .falsum from rfl,sat]
    exact not_false
  · intro m x y e a b ⟨hm,hc⟩
    obtain ⟨p,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨s,rfl⟩ := term_from h₀ X hx
      obtain ⟨t,rfl⟩ := term_from h₀ X hy
      exact introduce h₀ X (.eq s t) p.isLt (code_eq s t) hc
    · rintro ⟨hx,hy⟩
      obtain ⟨s,rfl,rfl⟩ := val_from h₀ X hx
      obtain ⟨t,rfl,rfl⟩ := val_from h₀ X hy
      rw [truth_at h₀ X (.eq s t) p.isLt (code_eq s t) hc,sat,source_zero h₀ X K]
  · intro m x y e a b ⟨hm,hc⟩
    obtain ⟨p,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨s,rfl⟩ := term_from h₀ X hx
      obtain ⟨t,rfl⟩ := term_from h₀ X hy
      exact introduce h₀ X (.le s t) p.isLt (code_le s t) hc
    · rintro ⟨hx,hy⟩
      obtain ⟨s,rfl,rfl⟩ := val_from h₀ X hx
      obtain ⟨t,rfl,rfl⟩ := val_from h₀ X hy
      rw [truth_at h₀ X (.le s t) p.isLt (code_le s t) hc,sat,source_one h₀ X K]
  · intro m x y e ⟨hm,hc⟩
    obtain ⟨p,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    constructor <;> rintro ⟨hx,hy⟩ <;> obtain ⟨φ,_,hφ,rfl⟩ := form_from h₀ X hx <;>
      obtain ⟨ψ,_,hψ,rfl⟩ := form_from h₀ X hy
    · exact introduce h₀ X (φ.imp ψ) p.isLt (code_imp φ ψ) hc
    · rw [truth_at h₀ X (φ.imp ψ) p.isLt (code_imp φ ψ) hc,sat,
        truth_at h₀ X φ p.isLt rfl (Nat.cast_lt.mpr hφ),truth_at h₀ X ψ p.isLt rfl (Nat.cast_lt.mpr hψ)]
  · intro m x e w g h ⟨hm,hc⟩
    obtain ⟨p,rfl⟩ := exists_fin_cast_of_lt_natCast K hm
    constructor
    · intro good
      rw [← Nat.cast_add_one] at good
      obtain ⟨φ,_,_,rfl⟩ := form_from h₀ X good
      exact introduce h₀ X φ.all p.isLt (code_all φ) hc
    · rintro ⟨⟨good,hpack⟩,ext⟩
      rw [← Nat.cast_add_one] at good
      obtain ⟨φ,hp,hφ,rfl⟩ := form_from h₀ X good
      obtain rfl := pack_eq h₀ _ _ _ _ hpack
      rw [truth_at h₀ X φ.all p.isLt (code_all φ) hc,truth_at h₀ X φ hp rfl (Nat.cast_lt.mpr hφ),sat,
        (ext_iff h₀ _ _ _ _).mp ext,positive_eq]
  · intro m x e w t g h arg facts
    obtain ⟨⟨⟨⟨⟨hm,_⟩,good⟩,hp⟩,hw⟩,ht⟩ := facts
    obtain ⟨p,rfl⟩ := exists_fin_cast_of_lt_natCast K ((ExpArith.lt_add_one _).trans hm)
    rw [← Nat.cast_add_one] at good
    obtain ⟨φ,har,hφ,rfl⟩ := form_from h₀ X good
    obtain rfl := pack_eq h₀ _ _ _ _ hp
    rw [truth_at h₀ X φ har rfl (Nat.cast_lt.mpr hφ),truth_at h₀ X φ har rfl (Nat.cast_lt.mpr hφ),
      (ext_iff h₀ _ _ _ _).mp hw,(ext_iff h₀ _ _ _ _).mp ht,positive_eq]
    exact D.instantiate formulaKey decode_formulaKey φ (hφ.trans_le hKL) (supported_of_key φ (hφ.trans_le hKL)) _ _
  · intro m x e a b w t g h arg facts
    obtain ⟨⟨⟨⟨⟨⟨⟨hm,_⟩,good⟩,hp⟩,ha⟩,ht⟩,hw⟩,hb⟩ := facts
    obtain ⟨p,rfl⟩ := exists_fin_cast_of_lt_natCast K ((ExpArith.lt_add_one _).trans hm)
    rw [← Nat.cast_add_one] at good
    obtain ⟨φ,har,hφ,rfl⟩ := form_from h₀ X good
    obtain rfl := pack_eq h₀ _ _ _ _ hp
    simp_rw [truth_at h₀ X φ har rfl (Nat.cast_lt.mpr hφ)]
    rw [(ext_iff h₀ _ _ _ _).mp ha,(ext_iff h₀ _ _ _ _).mp ht,(ext_iff h₀ _ _ _ _).mp hw,
      (ext_iff h₀ _ _ _ _).mp hb,pred_eq]
    rintro ⟨hz,hn⟩
    exact D.induction_failure formulaKey decode_formulaKey φ (hφ.trans_le hKL) (supported_of_key φ (hφ.trans_le hKL)) _ _ hz hn

end Pigeonhole_Principle.UniversalSequence.GroundAux
