module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Real Filter
open scoped Topology
noncomputable section
/-- Honest logarithmic perturbation curvature identity, local in the
denominator. The three jets supplied below are literal derivatives. -/
theorem logPerturbed_second {F P F₁ F₂ P₁ P₂:ℝ→ℝ}(E a t:ℝ)(he:E≠0)
 (hF:∀u,HasDerivAt F (F₁ u) u)(hF1:HasDerivAt F₁ (F₂ t) t)
 (hP:∀u,HasDerivAt P (P₁ u) u)(hP1:HasDerivAt P₁ (P₂ t) t)
 (hn:1+(a/E)*P t≠0):
 let L:=1+(a/E)*P t
 deriv (deriv (fun u=>F u-E*log (1+(a/E)*P u))) t=
 F₂ t-a*P₂ t/L+(a^2/E)*(P₁ t)^2/L^2:=by
 let D:=fun u=>1+(a/E)*P u
 have Hd(u:ℝ):HasDerivAt D ((a/E)*P₁ u) u:=((hP u).const_mul (a/E)).const_add 1
 have Hfirst(u:ℝ)(h:D u≠0):
  HasDerivAt (fun x=>F x-E*log (D x)) (F₁ u-a*P₁ u/D u) u:=by
  convert (hF u).sub (((Hd u).log h).const_mul E) using 1
  field_simp <;> ring
 have ev:∀ᶠ u in 𝓝 t,D u≠0:=(Hd t).continuousAt.eventually_ne hn
 have eq:deriv (fun x=>F x-E*log (D x))=ᶠ[𝓝 t] fun u=>F₁ u-a*P₁ u/D u:=by
  filter_upwards [ev] with u hu;exact (Hfirst u hu).deriv
 change deriv (deriv (fun x=>F x-E*log (D x))) t=_
 rw [eq.deriv_eq]
 have H:= (hF1.sub ((hP1.const_mul a).div (Hd t) hn)).deriv
 change deriv (fun u=>F₁ u-a*P₁ u/D u) t= _ at H
 rw [H];change _=F₂ t-a*P₂ t/D t+(a^2/E)*(P₁ t)^2/(D t)^2
 have hDt:D t≠0:=hn
 field_simp [hDt,he] <;> ring
theorem logCurvature_lower {A P P₁ E a L:ℝ}(hE:0<E)(ha:0≤a)(hL:1/2≤L)
 (H:2*a*|P|≤A):
 0≤ A-a*P/L+(a^2/E)*P₁^2/L^2:=by
 have hp:0<L:=by linarith
 have h1:a*P/L≤2*a*|P|:=by
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self P) ha,
   mul_nonneg (mul_nonneg ha (abs_nonneg P)) (sub_nonneg.mpr hL)]
 have hj:0≤(a^2/E)*P₁^2/L^2:=by positivity
 linarith
#print axioms logPerturbed_second
#print axioms logCurvature_lower
end
end Flandrin