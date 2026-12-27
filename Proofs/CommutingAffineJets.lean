module
public import CommutingProductJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace Flandrin
open Real
noncomputable section
/-- Product bounds on a line whose coefficient vector has Euclidean norm one:
a change of affine parameter preserves the jet cost when |v|≤1. -/
theorem Jet2Bound.comp_affine {f:ℝ→ℝ}{K:ℝ}(H:Jet2Bound f K)(x v:ℝ)(hv:|v|≤1):
 Jet2Bound (fun s:ℝ=>f (x+s*v)) K:=by
 have hK:0≤K:=(abs_nonneg _).trans (H.zer 0)
 have aff(s:ℝ):HasDerivAt (fun t:ℝ=>x+t*v) v s:=by simpa using ((hasDerivAt_id s).mul_const v).const_add x
 have d(s:ℝ):HasDerivAt (fun t:ℝ=>f (x+t*v)) (deriv f (x+s*v)*v) s:=(H.diff _).hasDerivAt.comp s (aff s)
 have d1(s:ℝ):HasDerivAt (fun t:ℝ=>deriv f (x+t*v)*v) ((deriv (deriv f) (x+s*v)*v)*v) s:=
  ((H.diff1 _).hasDerivAt.comp s (aff s)).mul_const v
 have D:deriv (fun t:ℝ=>f (x+t*v))=(fun t=>deriv f (x+t*v)*v):=funext fun s=>(d s).deriv
 refine ⟨fun s=>(d s).differentiableAt,?_,fun s=>H.zer _,?_,?_⟩
 · rw [D];exact fun s=>(d1 s).differentiableAt
 · intro s;rw [D];simp only [abs_mul];exact (mul_le_mul (H.one _) hv (abs_nonneg _) hK).trans_eq (mul_one K)
 · intro s;rw [D,(d1 s).deriv,abs_mul,abs_mul]
   exact (mul_le_mul ((mul_le_mul (H.two _) hv (abs_nonneg _) hK).trans_eq (mul_one K)) hv (abs_nonneg _) hK).trans_eq (mul_one K)
#print axioms Jet2Bound.comp_affine
end
end Flandrin