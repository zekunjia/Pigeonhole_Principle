module

public import Pigeonhole_Principle.SeparatorTagTransfer
public import Pigeonhole_Principle.CardinalPadding

@[expose] public section

namespace Pigeonhole_Principle.SeparatorDiagonal

open ExpArith Randomness

universe u
variable {M N : Type u} [ExpArith M] [ExpArith N]

def Diagonal {n : ℕ} (rows : Fin (n+1) → RowCodes M) (j x a : M) : Prop :=
  ∃ i : Fin (n+1), j = (rows i).scale ∧ Edge ((rows i).mask (n-i.val)) x a

theorem diagonal_map {n k : ℕ} {e : M → N} (he : IsSigmaElementary k e) (hend : InitialImage e)
    (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅)
    (rows : Fin (n+1) → RowCodes M) (j x a : N) :
    Image₃ e (Diagonal rows) j x a ↔ Diagonal (fun i ↦ (rows i).map he hend hM hN) j x a := by
  constructor
  · rintro ⟨j',x',a',rfl,rfl,rfl,i,hi,h⟩
    exact ⟨i,congrArg e hi,(edge_map he hM hN ..).mpr h⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨x',a',hx,ha,hedge⟩ := (edge_in_image he hend hM hN ..).mp h
    exact ⟨_,x',a',hi.symm,hx,ha,i,rfl,hedge⟩

private theorem append_diagonal {n : ℕ} (hM : ModelsISigma 0 M ∅) (s : CodedList M)
    (rows : Fin (n+1) → RowCodes M) (z : M) :
    ∃ t : CodedList M, s.Prefix t ∧ ∀ j x a, t.Occurs (tag z j x a) ↔
        s.Occurs (tag z j x a) ∨ Diagonal rows j x a := by
  let blocks (i : Fin (n+1)) := ((rows i).scale,(rows i).mask (n-i.val))
  obtain ⟨t,ht,mem⟩ := append_graph_masks hM s z (List.ofFn blocks)
  refine ⟨t,ht,fun j x a ↦ (mem j x a).trans (or_congr_right ?_)⟩
  constructor
  · rintro ⟨b,hb,hj,h⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨i,hj,h⟩
  · rintro ⟨i,hj,h⟩
    exact ⟨blocks i,List.mem_ofFn.mpr ⟨i,rfl⟩,hj,h⟩

private theorem transport_step {k n : ℕ} {e : M → N} (he : IsSigmaElementary k e)
    (hend : InitialImage e) (hM : ModelsISigma 0 M ∅) (hN : ModelsISigma 0 N ∅)
    {B : Type u} (f : B → M) (old : B → B → B → Prop) (rows : Fin (n+1) → RowCodes M)
    (Q : M → M → M → Prop) (R : N → N → N → Prop)
    (known : ∀ j x a, Q j x a ↔ Image₃ f old j x a ∨ Diagonal rows j x a)
    (moved : ∀ j x a, R j x a ↔ Image₃ e Q j x a) (j x a : N) :
    R j x a ↔ Image₃ (e ∘ f) old j x a ∨ Diagonal (fun i ↦ (rows i).map he hend hM hN) j x a := by
  have eqQ : Q = fun j x a ↦ Image₃ f old j x a ∨ Diagonal rows j x a :=
    funext (fun j ↦ funext (fun x ↦ funext (fun a ↦ propext (known j x a))))
  rw [moved,eqQ,image_or,image_comp,diagonal_map he hend hM hN]

theorem exists_frame_step {occ : FOFormula 1} (hOcc : UniversalSequenceProperty.{u} occ)
    {n : ℕ} (F : Frame.{u} n) : ∃ G : Frame (n+1), Nonempty (FrameStep occ F G) := by
  classical
  obtain ⟨v,hv⟩ := F.cofinal
  obtain ⟨L,algL,extL⟩ := CodedIntervalExtension.exists_coded_interval_extension F.pa v hv
  let _ : ExpArith L := algL
  obtain ⟨hL,e,j,fullE,endE,above,_,_,⟨cover⟩⟩ := extL
  have hE : IsSigmaElementary 1 e := fullE.sigma 1
  let old (b u v : F.Carrier) := FOHolds occ ![tag F.z b u v]
  let oldRows (i : Fin n) := (F.rows i).map hE endE (ModelsFirstOrderPA.isSigma0 F.pa) hL.isSigma0
  let rowL : Fin (n+1) → RowCodes L := Fin.snoc oldRows (RowCodes.fromCover cover)
  obtain ⟨sF,enumF,_⟩ := hOcc _ F.pa
  obtain ⟨sL,enumL,next⟩ := hOcc L hL
  obtain ⟨t,hprefix,app⟩ := append_diagonal hL.isSigma0 sL rowL (e F.z)
  have localList (b x a : L) : t.Occurs (tag (e F.z) b x a) ↔ Image₃ e old b x a ∨ Diagonal rowL b x a := by
    rw [app,←enumL,elementary_tags fullE endE (ModelsFirstOrderPA.isSigma0 F.pa) hL.isSigma0 occ sF enumF]
  obtain ⟨P,algP,extP⟩ := next t hprefix
  let _ : ExpArith P := algP
  obtain ⟨hP,f,hf,endF,enumP⟩ := extP
  let rowP i := (rowL i).map hf endF hL.isSigma0 hP.isSigma0
  let zP := f (e F.z)
  have localP (b x a : P) : FOHolds occ ![tag zP b x a] ↔
      Image₃ (f ∘ e) old b x a ∨ Diagonal rowP b x a := by
    apply transport_step hf endF hL.isSigma0 hP.isSigma0 e old rowL
      (fun j x a ↦ t.Occurs (tag (e F.z) j x a)) _ localList _ b x a
    intro i u w
    exact (enumP _).trans ((t.occurs_map hf endF hL.isSigma0 hP.isSigma0 _).trans
      (tagged_image hf endF hL.isSigma0 hP.isSigma0 _ _ _ _ _))
  obtain ⟨A,algA,extA⟩ := CardinalPadding.exists_larger_countably_cofinal_end_extension hP
  let _ : ExpArith A := algA
  obtain ⟨g,fullG,hA,endG,large,cof⟩ := extA
  have hg : IsSigmaElementary 1 g := fullG.sigma 1
  let rowA i := (rowP i).map hg endG hP.isSigma0 hA.isSigma0
  let G : Frame (n+1) := ⟨A,hA,cof,g zP,rowA⟩
  have composite : InitialImage (g ∘ f ∘ e) := InitialImage.comp endG
    (InitialImage.comp endF endE (fun x y ↦ (hf.le_iff x y).mpr)) (fun x y ↦ (hg.le_iff x y).mpr)
  refine ⟨G,⟨g ∘ f ∘ e, hg.comp (hf.comp hE),composite,?_,rfl,?_,?_,?_,?_⟩⟩
  · exact (Cardinal.mk_le_of_injective (hf.injective.comp hE.injective)).trans_lt large
  · intro i
    change g (f (rowL i.castSucc).scale) = _
    simp only [rowL,Fin.snoc_castSucc]; rfl
  · intro i k
    change g (f ((rowL i.castSucc).mask k)) = _
    simp only [rowL,Fin.snoc_castSucc]; rfl
  · intro x
    change g (f (e x)) < g (f (rowL (Fin.last n)).scale)
    rw [show rowL (Fin.last n) = RowCodes.fromCover cover by apply Fin.snoc_last]
    exact (hg.lt_iff ..).mp ((hf.lt_iff ..).mp (above x))
  · intro b x a
    exact transport_step hg endG hP.isSigma0 hA.isSigma0 (f ∘ e) old rowP _ _ localP
      (elementary_tags fullG endG hP.isSigma0 hA.isSigma0 occ (t.map f) enumP zP) b x a

end Pigeonhole_Principle.SeparatorDiagonal
