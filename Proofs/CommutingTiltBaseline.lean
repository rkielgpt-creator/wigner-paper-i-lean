module
public import Mode

@[expose] public section
namespace Flandrin
open MeasureTheory Real Set
noncomputable section
def logBaseWeight (s b t:ℝ):ℝ:=(1+b)*exp (-(s*t))-b*exp (-((2*s)*t))
def logBasePotential (E b t:ℝ):ℝ:=t-E*log (1+b*(1-exp (-(t/E))))
theorem logBaseWeight_lower {s b t:ℝ}(hs:0≤s)(hb:0≤b)(ht:0≤t):exp (-(s*t))≤logBaseWeight s b t:=by
 have H:exp (-((2*s)*t))≤exp (-(s*t)):=exp_le_exp.mpr (by nlinarith [mul_nonneg hs ht])
 unfold logBaseWeight;nlinarith [mul_nonneg hb (sub_nonneg.mpr H)]
theorem logBaseWeight_positivity {s b t:ℝ}(hs:0≤s)(hb:0≤b)(ht:0≤t):0<logBaseWeight s b t:=(exp_pos _).trans_le (logBaseWeight_lower hs hb ht)
theorem logBase_identity {E b t:ℝ}(he:0<E)(hb:0≤b)(ht:0≤t):
 exp (-(logBasePotential E b t/E))=logBaseWeight E⁻¹ b t:=by
 let z:=exp (-(t/E))
 have hz:z≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht he.le))
 have hA:0<1+b*(1-z):=by nlinarith [mul_nonneg hb (sub_nonneg.mpr hz)]
 rw [show -(logBasePotential E b t/E)=-(t/E)+log (1+b*(1-z)) by unfold logBasePotential;dsimp only [z];field_simp;ring,exp_add,exp_log hA]
 have h1:-(E⁻¹*t)=-(t/E):=by ring
 have h2:-((2*E⁻¹)*t)=-(t/E)+-(t/E):=by ring
 unfold logBaseWeight;rw [h1,h2,exp_add];dsimp [z];ring
theorem radial_tilt_integrable (n:ℕ){s:ℝ}(hs:0≤s):
 Integrable (fun t=>exp (-(s*t))*radial n 1 t) posAxis:=by
 have H:=radial_axis_integrable n 1 zero_lt_one
 apply H.norm.mono' ((by fun_prop:Measurable (fun t:ℝ=>exp (-(s*t)))).aestronglyMeasurable.mul H.aestronglyMeasurable)
 filter_upwards [show ∀ᵐ t ∂posAxis,0<t from ae_restrict_mem measurableSet_Ioi] with t ht
 change |exp (-(s*t))*radial n 1 t|≤|radial n 1 t|
 rw [abs_mul,abs_of_pos (exp_pos _)];exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs ht.le)))
theorem radial_tilt_bound (n:ℕ){s:ℝ}(hs:0≤s):
 |∫t,exp (-(s*t))*radial n 1 t ∂posAxis|≤1:=by
 rw [show (∫t,exp (-(s*t))*radial n 1 t ∂posAxis)=_ from laplace_radial n 1 s zero_lt_one (by linarith),abs_mul,abs_pow]
 have h: |(1-s)/(1+s)|≤1:=by
  rw [abs_div,abs_of_pos (by linarith:0<1+s),div_le_one (by linarith),abs_le];constructor<;>linarith
 have h1:|1/(1+s)|≤1:=by rw [abs_of_nonneg (by positivity),div_le_one (by linarith)];linarith
 exact (mul_le_mul h1 (pow_le_one₀ (abs_nonneg _) h) (by positivity) zero_le_one).trans_eq (one_mul 1)
theorem tilt_baseline_bound (n:ℕ){s b:ℝ}(hs:0≤s)(hb:0≤b):
 |∫t,logBaseWeight s b t*radial n 1 t ∂posAxis|≤1+2*b:=by
 have he:(fun t=>logBaseWeight s b t*radial n 1 t)=(fun t=>(1+b)*(exp (-(s*t))*radial n 1 t))-fun t=>b*(exp (-((2*s)*t))*radial n 1 t):=by
  funext t;dsimp [logBaseWeight];ring
 rw [he,integral_sub' ((radial_tilt_integrable n hs).const_mul _) ((radial_tilt_integrable n (show 0≤2*s by positivity)).const_mul _),integral_const_mul,integral_const_mul]
 apply (abs_sub _ _).trans
 rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤1+b by linarith),abs_of_nonneg hb]
 nlinarith [mul_le_mul_of_nonneg_left (radial_tilt_bound n hs) (show 0≤1+b by linarith),mul_le_mul_of_nonneg_left (radial_tilt_bound n (show 0≤2*s by positivity)) hb]
#print axioms logBase_identity
#print axioms tilt_baseline_bound
end
end Flandrin