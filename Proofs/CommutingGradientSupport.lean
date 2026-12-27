module
public import CommutingTangents
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section
namespace Flandrin
open Set Finset
noncomputable section
def orthantGrad {d:ℕ}(F:(Fin d→ℝ)→ℝ)(y:Fin d→ℝ)(i:Fin d):ℝ:=
 (fderiv ℝ F y) (Pi.single i 1)
theorem orthant_tangent_separates_on_ray {d:ℕ}(F:(Fin d→ℝ)→ℝ)(g:(Fin d→ℝ)→Fin d→ℝ)
 (hf:∀x:Fin d→ℝ,(∀i,0≤x i)→ContinuousOn (fun s:ℝ=>F (s • x)) (Set.Icc (0:ℝ) 1))(R:ℝ)(h0:F 0<R)
 (hgp:∀y,(∀i,0≤y i)→F y=R→0<cutDot (g y) y)
 (x:Fin d→ℝ)(hx:∀i,0≤x i)(hfx:R<F x):
 ∃y:Fin d→ℝ,(∀i,0≤y i)∧ F y=R∧cutDot (g y) y<cutDot (g y) x:=by
 let h:ℝ→ℝ:=fun s=>F (s • x)
 have hc:ContinuousOn h (Set.Icc (0:ℝ) 1):=hf x hx
 have h0':h 0<R:=by simpa [h] using h0
 have h1':R<h 1:=by simpa [h] using hfx
 obtain ⟨s,hs,he⟩:=intermediate_value_Ico (show (0:ℝ)≤1 by norm_num) hc (show R∈Set.Ico (h 0) (h 1) from ⟨h0'.le,h1'⟩)
 let y:=s • x
 have hy:∀i,0≤y i:=fun i=>mul_nonneg hs.1 (hx i)
 change F y=R at he
 refine ⟨y,hy,he,?_⟩
 have hpos:=hgp y hy he
 have eq:cutDot (g y) y=s*cutDot (g y) x:=cutDot_smul _ _ _
 have hp:0<cutDot (g y) x:=by
  by_contra! hc
  linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hc]
 rw [eq];exact mul_lt_of_lt_one_left hp hs.2

theorem orthantGrad_apply {d:ℕ}(F:(Fin d→ℝ)→ℝ)(y v:Fin d→ℝ):
 (fderiv ℝ F y) v=cutDot (orthantGrad F y) v:=by
 classical
 have h: v=∑i,v i • Pi.single i (1:ℝ):=by
  ext j;rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ hi;simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · simp
 calc (fderiv ℝ F y) v=(fderiv ℝ F y) (∑i,v i • Pi.single i (1:ℝ)):=congrArg _ h
      _=cutDot (orthantGrad F y) v:=by rw [map_sum];simp only [map_smul,smul_eq_mul,orthantGrad,cutDot];ac_rfl
theorem cutDot_sub {d:ℕ}(a x y:Fin d→ℝ):cutDot a (x-y)=cutDot a x-cutDot a y:=by
  unfold cutDot;simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
/-- For a convex scalar restriction, its derivative at the boundary
genuinely produces a supporting rate vector, including along orthant faces. -/
theorem line_tangent_support {d:ℕ}(F:(Fin d→ℝ)→ℝ)(x y:Fin d→ℝ)
 (hy:DifferentiableAt ℝ F y)
 (hc:ConvexOn ℝ (Icc (0:ℝ) 1) (fun s:ℝ=>F (y+s • (x-y)))):
 F y+cutDot (orthantGrad F y) (x-y)≤F x:=by
 let G:=fun s:ℝ=>F (y+s • (x-y))
 have he:HasDerivAt (fun s:ℝ=>y+s • (x-y)) (x-y) 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const (x-y)).const_add y
 have hf:HasDerivAt G ((fderiv ℝ F y) (x-y)) 0:=by
  have H:HasFDerivAt F (fderiv ℝ F y) (y+(0:ℝ) • (x-y)):=by simpa using hy.hasFDerivAt
  exact H.comp_hasDerivAt 0 he
 have h1:((fderiv ℝ F y) (x-y))≤slope G 0 1:=
  hc.le_slope_of_hasDerivWithinAt (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by simp) (show (1:ℝ)∈Set.Icc (0:ℝ) 1 by simp) zero_lt_one hf.hasDerivWithinAt
 rw [slope_def_field] at h1
 have ha:G 0=F y:=by simp [G]
 have hb:G 1=F x:=by simp [G,add_comm]
 rw [ha,hb,sub_zero,div_one,orthantGrad_apply] at h1
 linarith
#print axioms orthant_tangent_separates_on_ray
#print axioms orthantGrad_apply
#print axioms line_tangent_support
end
end Flandrin