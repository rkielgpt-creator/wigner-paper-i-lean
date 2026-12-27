module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Set Finset
open scoped BigOperators
noncomputable section
def cutDot {d:ℕ}(a x:Fin d→ℝ):ℝ:=∑i,a i*x i
theorem cutDot_smul {d:ℕ}(a x:Fin d→ℝ)(c:ℝ):cutDot a (c • x)=c*cutDot a x:=by
 simp only [cutDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum];apply sum_congr rfl;intro i _;ring
theorem cutDot_smul_left {d:ℕ}(a x:Fin d→ℝ)(c:ℝ):cutDot (c • a) x=c*cutDot a x:=by
 simp only [cutDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum];apply sum_congr rfl;intro i _;ring
/-- A positive level of a continuous energy with supporting tangent planes is
the relative intersection of those planes. We work only in the positive
orthant, where actual phase-plane squared radii live. -/
theorem orthant_tangent_separates {d:ℕ}(F:(Fin d→ℝ)→ℝ)(g:(Fin d→ℝ)→Fin d→ℝ)
 (hf:Continuous F)(R:ℝ)(h0:F 0<R)
 (hgp:∀y,(∀i,0≤y i)→F y=R→0<cutDot (g y) y)
 (x:Fin d→ℝ)(hx:∀i,0≤x i)(hfx:R<F x):
 ∃y:Fin d→ℝ,(∀i,0≤y i)∧ F y=R∧cutDot (g y) y<cutDot (g y) x:=by
 let h:ℝ→ℝ:=fun s=>F (s • x)
 have hc:Continuous h:=hf.comp (continuous_id.smul continuous_const)
 have h0':h 0<R:=by simpa [h] using h0
 have h1':R<h 1:=by simpa [h] using hfx
 obtain ⟨s,hs,he⟩:=intermediate_value_Ico (show (0:ℝ)≤1 by norm_num) hc.continuousOn (show R∈Ico (h 0) (h 1) from ⟨h0'.le,h1'⟩)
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
/-- Common threshold normalization. Each positive supporting tangent gives
a near-isotropic ellipsoid with the SAME right side R. -/
theorem normalized_tangent_bound {d:ℕ}(a y:Fin d→ℝ)(R ε:ℝ)(hr:0<R)(he:0≤ε)(hε:ε≤1/4)
 (ha:∀i,1-ε≤a i∧a i≤1+ε)
 (hw:(1-ε)*R≤cutDot a y∧cutDot a y≤(1+ε)*R):
 (∀i,1-3*ε≤((R/cutDot a y)•a) i∧((R/cutDot a y)•a) i≤1+3*ε)∧
 (∀x,cutDot ((R/cutDot a y)•a) x≤R ↔ cutDot a x≤cutDot a y):=by
 let w:=cutDot a y
 have hwpos:0<w:=lt_of_lt_of_le (mul_pos (by linarith:0<1-ε) hr) hw.1
 constructor
 · intro i;change 1-3*ε≤R/w*a i∧R/w*a i≤1+3*ε
   rw [div_mul_eq_mul_div,le_div_iff₀ hwpos,div_le_iff₀ hwpos]
   constructor
   · calc (1-3*ε)*w ≤ (1-3*ε)*((1+ε)*R):=mul_le_mul_of_nonneg_left hw.2 (by linarith)
          _ ≤ (1-ε)*R:=by rw [←mul_assoc];apply mul_le_mul_of_nonneg_right _ hr.le;nlinarith [sq_nonneg ε]
          _ ≤ R*a i:=by rw [mul_comm R];exact mul_le_mul_of_nonneg_right (ha i).1 hr.le
   · calc R*a i ≤ (1+ε)*R:=by rw [mul_comm R];exact mul_le_mul_of_nonneg_right (ha i).2 hr.le
          _ ≤ (1+3*ε)*((1-ε)*R):=by
             rw [←mul_assoc];apply mul_le_mul_of_nonneg_right _ hr.le;nlinarith [mul_nonneg he (show 0≤1-3*ε by linarith)]
          _ ≤ (1+3*ε)*w:=mul_le_mul_of_nonneg_left hw.1 (by linarith)
 · intro x;rw [cutDot_smul_left,div_mul_eq_mul_div,div_le_iff₀ hwpos,mul_le_mul_iff_right₀ hr]
#print axioms orthant_tangent_separates
#print axioms normalized_tangent_bound
end
end Flandrin