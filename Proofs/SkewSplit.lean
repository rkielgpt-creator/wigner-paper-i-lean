module
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Module
open scoped RealInnerProductSpace
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def planeCoords (q p:E) : E→ₗ[ℝ](ℝ×ℝ) := (innerSL ℝ q).toLinearMap.prod (innerSL ℝ p).toLinearMap
theorem planeCoords_surj (q p:E) (hq:‖q‖=1) (hp:‖p‖=1) (hqp:⟪q,p⟫=0) :
    Function.Surjective (planeCoords q p) := by
  rintro ⟨u,v⟩; use u•q+v•p
  have hpq : ⟪p,q⟫=0 := (real_inner_comm _ _).trans hqp
  apply Prod.ext
  · change ⟪q,u•q+v•p⟫=u; simp [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hq,hqp]
  · change ⟪p,u•q+v•p⟫=v; simp [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp,hpq]
theorem planeKer_rank (q p:E) (hq:‖q‖=1) (hp:‖p‖=1) (hqp:⟪q,p⟫=0) :
    2+finrank ℝ (LinearMap.ker (planeCoords q p))=finrank ℝ E := by
  have ht:=(planeCoords q p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (planeCoords_surj q p hq hp hqp)] at ht
  simpa [Module.finrank_prod] using ht
theorem planeKer_inv (A:E→ₗ[ℝ]E) (h:∀u v,⟪A u,v⟫= -⟪u,A v⟫) (q p:E) (r:ℝ)
    (he:A q=r•p) (hf:A p=(-r)•q) (y:E) (hy:y∈LinearMap.ker (planeCoords q p)) :
    A y∈LinearMap.ker (planeCoords q p) := by
  change (⟪q,y⟫,⟪p,y⟫)=(0,0) at hy
  have hq:=congrArg Prod.fst hy; have hp:=congrArg Prod.snd hy
  change ⟪q,y⟫=0 at hq; change ⟪p,y⟫=0 at hp
  have hu:=h q y; have hv:=h p y
  rw [he,real_inner_smul_left,hp,mul_zero] at hu
  rw [hf,real_inner_smul_left,hq,mul_zero] at hv
  change (⟪q,A y⟫,⟪p,A y⟫)=(0,0)
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
theorem cons_gram {d:ℕ} (q:E) (u:Fin d→E) (hq:‖q‖=1) (ho:∀i,⟪q,u i⟫=0)
    (hu:∀i j,⟪u i,u j⟫=if i=j then 1 else 0) :
    ∀i j,⟪Fin.cons (α:=fun _:Fin (d+1)=>E) q u i,Fin.cons (α:=fun _:Fin (d+1)=>E) q u j⟫=if i=j then 1 else 0 := by
  intro i j; refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · simp [real_inner_self_eq_norm_sq,hq]
  · simp [ho,(Fin.succ_ne_zero j).symm]
  · simp [real_inner_comm q (u i),ho]
  · simp [hu]
theorem cons_orth {d:ℕ} (q p:E) (u v:Fin d→E) (hqp:⟪q,p⟫=0)
    (h0:∀i,⟪q,v i⟫=0) (h1:∀i,⟪p,u i⟫=0) (hu:∀i j,⟪u i,v j⟫=0) :
    ∀i j,⟪Fin.cons (α:=fun _:Fin (d+1)=>E) q u i,Fin.cons (α:=fun _:Fin (d+1)=>E) p v j⟫=0 := by
  intro i j; refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · simp [hqp]
  · simp [h0]
  · simp [real_inner_comm p (u i),h1]
  · simp [hu]
#print axioms planeKer_inv
#print axioms planeKer_rank
end
end Flandrin
