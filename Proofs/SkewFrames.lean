module
public import SkewSplit
public import SkewPlane

@[expose] public section
namespace Flandrin
open Module
open scoped RealInnerProductSpace
noncomputable section
universe u
structure SkewFrame {E:Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A:E→ₗ[ℝ]E) (d:ℕ) where
  q : Fin d→E
  p : Fin d→E
  rate : Fin d→ℝ
  positive : ∀i,0<rate i
  qq : ∀i j,⟪q i,q j⟫=if i=j then 1 else 0
  pp : ∀i j,⟪p i,p j⟫=if i=j then 1 else 0
  qp : ∀i j,⟪q i,p j⟫=0
  Aq : ∀i,A (q i)=rate i•p i
  Ap : ∀i,A (p i)=(-rate i)•q i
theorem skew_frames (d:ℕ) {E:Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd:finrank ℝ E=2*d) (A:E→ₗ[ℝ]E) (h:∀u v,⟪A u,v⟫= -⟪u,A v⟫) (hi:Function.Injective A) :
    Nonempty (SkewFrame A d) := by
  induction d generalizing E with
  | zero =>
    refine ⟨⟨Fin.elim0,Fin.elim0,Fin.elim0,?_,?_,?_,?_,?_,?_⟩⟩ <;> intro i <;> exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨q,p,r,hr,hq,hp,hqp,he,hf⟩:=skew_plane A h hi (by omega)
    let K:=LinearMap.ker (planeCoords q p)
    let B:K→ₗ[ℝ]K := A.restrict (planeKer_inv A h q p r he hf)
    have hk : finrank ℝ K=2*d := by have h':=planeKer_rank q p hq hp hqp; change 2+finrank ℝ K=_ at h'; omega
    obtain ⟨t⟩:=ih (E:=K) hk B (fun u v=>h u v) (fun u v e=>Subtype.ext (hi (congrArg Subtype.val e)))
    have hq0 (v:K): ⟪q,(v:E)⟫=0 := congrArg Prod.fst v.property
    have hp0 (v:K): ⟪p,(v:E)⟫=0 := congrArg Prod.snd v.property
    let u:Fin d→E := fun i=>t.q i
    let v:Fin d→E := fun i=>t.p i
    refine ⟨⟨Fin.cons q u,Fin.cons p v,Fin.cons r t.rate,
      Fin.cases hr t.positive,cons_gram q u hq (fun i=>hq0 _) t.qq,
      cons_gram p v hp (fun i=>hp0 _) t.pp,cons_orth q p u v hqp (fun i=>hq0 _) (fun i=>hp0 _) t.qp,
      Fin.cases he (fun i=>?_),Fin.cases hf (fun i=>?_)⟩⟩
    · exact congrArg Subtype.val (t.Aq i)
    · exact congrArg Subtype.val (t.Ap i)
#print axioms skew_frames
end
end Flandrin
