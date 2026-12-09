module

public import Pigeonhole_Principle.GroundLocalTuples

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.GroundAux

open ExpArith Ground GroundCode

universe u
variable {M : Type u} [ExpArith M]

theorem cast_ground_node (tag d : ℕ) :
    ((GroundCode.node tag d : ℕ) : M) = GroundCode.node (tag : M) (d : M) := by
  simp [GroundCode.node,natCast_pair]

theorem cast_ground_form (m tag d : ℕ) :
    ((GroundCode.formNode m tag d : ℕ) : M) = GroundCode.formNode (m : M) (tag : M) (d : M) := by
  simp [GroundCode.formNode,cast_ground_node,natCast_pair]

structure Required (X : Set M) : Prop where
  instantiate {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) (t : M) :
    sat X (canonicalCounter formulaKey) ψ (Fin.snoc v (canonicalCounter formulaKey ψ v)) →
      sat X (canonicalCounter formulaKey) ψ (Fin.snoc v t)
  predecessor {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) (t : M) :
    sat X (canonicalCounter formulaKey) ψ (Fin.snoc v (lit 0)) →
      ¬sat X (canonicalCounter formulaKey) ψ (Fin.snoc v t) →
      sat X (canonicalCounter formulaKey) ψ (Fin.snoc v (inductionPredecessor formulaKey ψ v)) ∧
      ¬sat X (canonicalCounter formulaKey) ψ
        (Fin.snoc v (app 0 (inductionPredecessor formulaKey ψ v) (lit 1)))

variable {X : Set M} {k : M}

private theorem standardTerm {m c : ℕ} {e g : M} {A B : Prop} (nonstandard : ∀ n : ℕ, (n:M) < k)
    (intro : termIntro X k (m:M) (c:M) e g A B) (ha : A) (hb : B) :
    GT X (m:M) (c:M) ∧ VT X (m:M) (c:M) e g := by
  have h := intro ⟨nonstandard m,nonstandard c⟩
  exact ⟨h.1 ha,h.2 hb⟩

theorem Rules.term_realized (L : Rules k X) (high : ∀ n : ℕ, (n:M)<k)
    {m : ℕ} (t : L2Term m) (v : Fin m → M) (e : M) (env : ∀ i : Fin m, rowAt e (i.val : M) = v i) :
    GT X (m:M) (termKey t : M) ∧ VT X (m:M) (termKey t : M) e (groundTerm v t) := by
  induction t with
  | var i =>
    have hi : (i.val : M) < (m:M) := natCast_strictMono i.isLt
    apply standardTerm high _ hi hi
    simpa only [termKey,cast_ground_node,Nat.cast_zero,groundTerm,env] using L.var (m:M) (i.val:M) e
  | zero =>
    apply standardTerm high _ trivial trivial
    simpa only [termKey,cast_ground_node,Nat.cast_zero,Nat.cast_one,groundTerm] using L.zero (m:M) e
  | one =>
    apply standardTerm high _ trivial trivial
    simpa only [termKey,cast_ground_node,Nat.cast_zero,Nat.cast_ofNat,groundTerm] using L.one (m:M) e
  | add s t is it =>
    apply standardTerm high _ (And.intro is.1 it.1) (And.intro is.2 it.2)
    simpa only [termKey,cast_ground_node,natCast_pair,Nat.cast_ofNat,groundTerm]
      using L.add (m:M) (termKey s:M) (termKey t:M) e (groundTerm v s) (groundTerm v t)
  | mul s t is it =>
    apply standardTerm high _ (And.intro is.1 it.1) (And.intro is.2 it.2)
    simpa only [termKey,cast_ground_node,natCast_pair,Nat.cast_ofNat,groundTerm]
      using L.mul (m:M) (termKey s:M) (termKey t:M) e (groundTerm v s) (groundTerm v t)
  | exp2 t it =>
    apply standardTerm high _ it.1 it.2
    simpa only [termKey,cast_ground_node,Nat.cast_ofNat,groundTerm]
      using L.exp (m:M) (termKey t:M) e (groundTerm v t)

private theorem cw_counter {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) :
    cw (formulaKey ψ:M) (packedArgs v) = canonicalCounter formulaKey ψ v := by
  simp [cw,canonicalCounter]

private theorem pw_pred {m : ℕ} (ψ : FOFormula (m+1)) (v : Fin m → M) :
    pw (formulaKey ψ:M) (packedArgs v) = inductionPredecessor formulaKey ψ v := by
  simp [pw,inductionPredecessor]

private theorem extend_tuple (hI0 : ModelsISigma 0 M ∅) (m : ℕ) (e a : M) :
    ∃ t, Ext (m:M) e t a ∧ envTuple (m+1) t = Fin.snoc (envTuple m e) a := by
  obtain ⟨t,ht⟩ := exists_env hI0 (Fin.snoc (envTuple m e) a)
  exact ⟨t,(ext_iff hI0 m e t a).mpr ht,ht⟩

variable (L : Rules k X) (hI0 : ModelsISigma 0 M ∅) (high : ∀ n : ℕ, (n:M)<k)

include L hI0 high

theorem Rules.form_realized : {m : ℕ} → (ψ : FOFormula m) → (e : M) →
    GF X (m:M) (formulaKey ψ:M) ∧
    (TF X (formulaKey ψ:M) e ↔ sat X (canonicalCounter formulaKey) ψ (envTuple m e))
  | m,.falsum,e => by
    have h := L.bot (m:M) e
    have h' := h ⟨high m,by simpa only [cast_ground_form,Nat.cast_zero] using high (GroundCode.formNode m 0 0)⟩
    simpa only [formulaKey,cast_ground_form,Nat.cast_zero,sat,iff_false] using And.intro (h'.1 trivial) h'.2
  | m,.eq s t,e => by
    have hs := L.term_realized high s (envTuple m e) e (fun _ => rfl)
    have ht := L.term_realized high t (envTuple m e) e (fun _ => rfl)
    have h := L.equ (m:M) (termKey s:M) (termKey t:M) e (groundTerm (envTuple m e) s) (groundTerm (envTuple m e) t)
       ⟨high m,by simpa only [cast_ground_form,Nat.cast_one,natCast_pair] using high (GroundCode.formNode m 1 (mPair (termKey s) (termKey t)))⟩
    simpa only [formulaKey,cast_ground_form,Nat.cast_one,natCast_pair,sat] using
      And.intro (h.1 ⟨hs.1,ht.1⟩) (h.2 ⟨hs.2,ht.2⟩)
  | m,.le s t,e => by
    have hs := L.term_realized high s (envTuple m e) e (fun _ => rfl)
    have ht := L.term_realized high t (envTuple m e) e (fun _ => rfl)
    have h := L.ord (m:M) (termKey s:M) (termKey t:M) e (groundTerm (envTuple m e) s) (groundTerm (envTuple m e) t)
       ⟨high m,by simpa only [cast_ground_form,Nat.cast_ofNat,natCast_pair] using high (GroundCode.formNode m 2 (mPair (termKey s) (termKey t)))⟩
    simpa only [formulaKey,cast_ground_form,Nat.cast_ofNat,natCast_pair,sat] using
      And.intro (h.1 ⟨hs.1,ht.1⟩) (h.2 ⟨hs.2,ht.2⟩)
  | _,.mem i _,_ => i.elim0
  | m,.imp φ ψ,e => by
    have hφ := form_realized φ e
    have hψ := form_realized ψ e
    have h := L.imp (m:M) (formulaKey φ:M) (formulaKey ψ:M) e
       ⟨high m,by simpa only [cast_ground_form,Nat.cast_ofNat,natCast_pair] using high (GroundCode.formNode m 3 (mPair (formulaKey φ) (formulaKey ψ)))⟩
    simpa only [formulaKey,cast_ground_form,Nat.cast_ofNat,natCast_pair,sat] using
      And.intro (h.1 ⟨hφ.1,hψ.1⟩) ((h.2 ⟨hφ.1,hψ.1⟩).trans (imp_congr hφ.2 hψ.2))
  | m,.all ψ,e => by
    let g := packedArgs (envTuple m e)
    obtain ⟨r,hr⟩ := exists_pack hI0 m e
    obtain ⟨t,ht,het⟩ := extend_tuple hI0 m e (cw (formulaKey ψ:M) g)
    have hψ := form_realized ψ t
    have good : GF X ((m:M)+1) (formulaKey ψ:M) := by simpa only [Nat.cast_succ] using hψ.1
    have h := L.all (m:M) (formulaKey ψ:M) e t g r
       ⟨high m,by simpa only [cast_ground_form,Nat.cast_ofNat] using high (GroundCode.formNode m 4 (formulaKey ψ))⟩
    have sub := (h.2 ⟨⟨good,hr⟩,ht⟩).trans hψ.2
    rw [het] at sub
    simpa only [formulaKey,cast_ground_form,Nat.cast_ofNat,sat,g,cw_counter] using And.intro (h.1 good) sub

theorem Rules.required : Required X := by
  constructor
  · intro m ψ v t
    obtain ⟨e,rfl⟩ := exists_env hI0 v
    let g := packedArgs (envTuple m e)
    obtain ⟨h,hp⟩ := exists_pack hI0 m e
    obtain ⟨w,hw,ew⟩ := extend_tuple hI0 m e (cw (formulaKey ψ:M) g)
    obtain ⟨p,ht,et⟩ := extend_tuple hI0 m e t
    have W := L.form_realized hI0 high ψ w
    have T := L.form_realized hI0 high ψ p
    have good : GF X ((m:M)+1) (formulaKey ψ:M) := by simpa only [Nat.cast_succ] using W.1
    have bound : (m:M)+1 < k := by simpa only [Nat.cast_succ] using high (m+1)
    have hi := L.inst (m:M) (formulaKey ψ:M) e w p g h t
      ⟨⟨⟨⟨⟨bound,high _⟩,good⟩,hp⟩,hw⟩,ht⟩
    rw [ew] at W
    rw [et] at T
    simpa only [g,cw_counter] using (fun z => T.2.mp (hi (W.2.mpr z)))
  · intro m ψ v t
    obtain ⟨e,rfl⟩ := exists_env hI0 v
    let g := packedArgs (envTuple m e)
    let P := pw (formulaKey ψ:M) g
    obtain ⟨h,hp⟩ := exists_pack hI0 m e
    obtain ⟨z,hz,ez⟩ := extend_tuple hI0 m e (lit 0)
    obtain ⟨t',ht,et⟩ := extend_tuple hI0 m e t
    obtain ⟨w,hw,ew⟩ := extend_tuple hI0 m e P
    obtain ⟨s,hs,es⟩ := extend_tuple hI0 m e (app 0 P (lit 1))
    have Z := L.form_realized hI0 high ψ z
    have T := L.form_realized hI0 high ψ t'
    have W := L.form_realized hI0 high ψ w
    have S := L.form_realized hI0 high ψ s
    have good : GF X ((m:M)+1) (formulaKey ψ:M) := by simpa only [Nat.cast_succ] using W.1
    have bound : (m:M)+1 < k := by simpa only [Nat.cast_succ] using high (m+1)
    have hi := L.ind (m:M) (formulaKey ψ:M) e z s w t' g h t
      ⟨⟨⟨⟨⟨⟨⟨bound,high _⟩,good⟩,hp⟩,hz⟩,ht⟩,hw⟩,hs⟩
    rw [ez] at Z
    rw [et] at T
    rw [ew] at W
    rw [es] at S
    intro hzero hneg
    have q := hi ⟨Z.2.mpr hzero,fun x => hneg (T.2.mp x)⟩
    simpa only [P,g,pw_pred] using And.intro (W.2.mp q.1) (fun x => q.2 (S.2.mpr x))

end Pigeonhole_Principle.UniversalSequence.GroundAux
