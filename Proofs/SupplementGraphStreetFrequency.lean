module
public import SupplementGraphStreetControl

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator Real

variable {d : ℕ}

open WignerPaperISteinStreet

def changeFrequency (c : ℝ) : Aug →ₗ[ℝ] Aug where
  toFun X := (X.1,c⁻¹ • X.2)
  map_add' X Y := by simp [smul_add]
  map_smul' r X := by
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    exact Prod.ext rfl (smul_comm _ _ _)

theorem frequency_bracket (c : ℝ) (X Y : Aug) :
    changeFrequency c (augBracket X Y) = augBracket (changeFrequency c X) (changeFrequency c Y) := by
  simp [changeFrequency,augBracket]

theorem augBracket_scale (r s : ℝ) (X Y : Aug) :
    augBracket (r • X) (s • Y) = (r*s) • augBracket X Y := by
  rw [augBracket_smul]
  have he : augBracket (r • X) Y = r • augBracket X Y := by
    simp [augBracket,bracket,smul_sub]
  rw [he,smul_smul,mul_comm]

def scaleSurface (F : ℝ → ℝ → M) (c x y : ℝ) := F (c*x) (c*y)

theorem RadialControl.scale {F : ℝ → ℝ → M} (h : RadialControl F) {c : ℝ} (hc : c ≠ 0) :
    RadialControl (scaleSurface F c) := by
  let f := fun x : ℝ => c*x
  let g := fun p : ℝ × ℝ => (f p.1,f p.2)
  have hf (x : ℝ) : AnalyticAt ℝ f x := analyticAt_const.mul analyticAt_id
  have hg (z : ℝ × ℝ) : AnalyticAt ℝ g z :=
    (analyticAt_const (v := c)).smul analyticAt_id
  refine ⟨by simp [scaleSurface,h.identity], fun _ _ => h.det _ _,
    fun z => (h.analytic _).comp (hg z),?_⟩
  obtain ⟨X,Y,U,V,a,b,α,β,γ,ha,hα,hW⟩ := h.radial
  let R := changeFrequency c
  refine ⟨c • R X,c • R Y,c^3 • R U,c^3 • R V,a ∘ f,b ∘ f,α ∘ g,β ∘ g,γ ∘ g,
    fun t => ⟨(ha _).1.comp (hf t),(ha _).2.comp (hf t)⟩,
    fun p => ⟨(hα _).1.comp (hg p),(hα _).2.1.comp (hg p),(hα _).2.2.comp (hg p)⟩,?_⟩
  intro x y
  have h₁ := congrArg (changeFrequency c) (hW (c*x) (c*y))
  have h₂ (A : M) : changeFrequency c (A,(c*x,c*y)) = (A,(x,y)) := by
    change (A,(c⁻¹*(c*x),c⁻¹*(c*y))) = _
    rw [inv_mul_cancel_left₀ hc,inv_mul_cancel_left₀ hc]
  rw [h₂] at h₁
  have he : (fun t : ℝ => scaleSurface F c (t*x) (t*y)) =
      fun t => F (t*(c*x)) (t*(c*y)) := by
    funext t
    unfold scaleSurface
    congr 1 <;> ring
  rw [he,scaleSurface,h₁]
  simp only [map_add,map_smul,frequency_bracket,R,augBracket_scale,smul_smul,
    Function.comp_apply,g,f]
  module

#print axioms RadialControl.scale
end Flandrin.Graph
