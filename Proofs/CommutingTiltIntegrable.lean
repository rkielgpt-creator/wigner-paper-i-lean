module
public import CommutingProductJets
public import CommutingTiltBaseline

@[expose] public section
namespace Flandrin
open Real Set MeasureTheory
noncomputable section
theorem signed_base_integrable (n:ℕ){s:ℝ}(hs:0≤s)(b:ℝ):
 Integrable (fun t=>logBaseWeight s b t*radial n 1 t) posAxis:=by
 have H:Integrable ((fun t=> (1+b)*(exp (-(s*t))*radial n 1 t))-
                   fun t=>b*(exp (-((2*s)*t))*radial n 1 t)) posAxis:=
  ((radial_tilt_integrable n hs).const_mul _).sub ((radial_tilt_integrable n (show 0≤2*s by positivity)).const_mul _)
 convert H using 1
 funext t;dsimp [logBaseWeight];ring
theorem signed_weighted_integrable (n:ℕ){s:ℝ}(hs:0≤s)(b:ℝ)(g:ℝ→ℝ){K:ℝ}(H:Jet2Bound g K):
 Integrable (fun t=>(logBaseWeight s b t*g t)*radial n 1 t) posAxis:=by
 let f:=fun t=>logBaseWeight s b t*radial n 1 t
 have hf:Integrable f posAxis:=signed_base_integrable n hs b
 have hi:Integrable (fun t=>g t*f t) posAxis:=by
  apply (hf.norm.const_mul K).mono' (H.diff.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  apply Filter.Eventually.of_forall;intro t;change |g t*f t|≤K*|f t|;rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (H.zer t) (abs_nonneg _)
 convert hi using 1
 funext t;dsimp [f];ring
theorem moment_power_gain {d:ℕ}{b a E c U V L:ℝ}(hb:0≤b)(ha:0≤a)(hE:0<E)(hc:0<c)
 (hU:|U|≤1+2*b)(hV:c*sqrt E≤V)
 (hL:L< -(1+2*b)^d+(a/E)*(c*sqrt E)^d):
 L<U^d+(a/E)*V^d:=by
 have hU0: 0≤1+2*b:=by positivity
 have A:|U^d|≤(1+2*b)^d:=by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg U) hU _
 have A':-(1+2*b)^d≤U^d:=(abs_le.mp A).1
 have V0:0≤c*sqrt E:=by positivity
 have B:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ V0 hV d) (div_nonneg ha hE.le)
 exact hL.trans_le (add_le_add A' B)
#print axioms signed_base_integrable
#print axioms signed_weighted_integrable
#print axioms moment_power_gain
end
end Flandrin