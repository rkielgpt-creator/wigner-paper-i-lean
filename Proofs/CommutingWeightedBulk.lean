module
public import CommutingBulkMass
public import CommutingTiltBaseline
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
namespace Flandrin
open Set MeasureTheory Real
noncomputable section
def signedBulk (n:ℕ)(t:ℝ):ℝ:=Real.sqrt (2*(n:ℝ)+1)*bulkCut (t/(2*n+1))*radial n 1 t
theorem radial_square_lag (n:ℕ)(t:ℝ):(radial n 1 t)^2=squareLagMass n (2*t):=by
 unfold radial squareLagMass
 simp only [mul_one,one_mul]
 have hs:((-1:ℝ)^n)^2=1:=by rw [sq,←mul_pow];simp
 rw [mul_pow,mul_pow,hs,one_mul,sq (Real.exp (-t)),←Real.exp_add]
 rw [show -t+-t=-(2*t) by ring];ring
theorem actual_bulk_integral (n:ℕ)(hn:1≤n):
 1/100<∫t,bulkCut (t/(2*n+1))*(radial n 1 t)^2 ∂posAxis:=by
 let E:=2*(n:ℝ)+1
 let f:=fun u:ℝ=>bulkCut (u/(2*E))*squareLagMass n u
 have h(t:ℝ):bulkCut (t/E)*(radial n 1 t)^2=f (2*t):=by
  unfold f;rw [radial_square_lag,show 2*t/(2*E)=t/E by ring]
 change 1/100<(∫t:ℝ in Ioi 0,bulkCut (t/E)*(radial n 1 t)^2)
 simp_rw [h];rw [integral_comp_mul_left_Ioi f 0 (by norm_num:0<(2:ℝ)),mul_zero]
 change 1/100<(2:ℝ)⁻¹*(∫u:ℝ in Ioi 0,f u)
 have H:1/50<(∫u:ℝ in Ioi 0,f u):=bulk_squared_mass n hn
 linarith
theorem bulk_local {E t:ℝ}(hE:0<E)(hn:bulkCut (t/E)≠0):t/E∈Icc (1/20:ℝ) (19/20):=by
 have H:t/E∈Function.support (bulkCut:ℝ→ℝ):=hn
 rw [bulkCut.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at H
 change -(9/20)<t/E-1/2∧t/E-1/2<9/20 at H
 constructor<;>linarith [H.1,H.2]
theorem weighted_bulk_positive (n:ℕ)(hn:1≤n){b:ℝ}(hb:0≤b)
 (hV:Integrable (fun t=>logBaseWeight (2*(n:ℝ)+1)⁻¹ b t*signedBulk n t*radial n 1 t) posAxis):
 Real.exp (-1)*Real.sqrt (2*(n:ℝ)+1)/100<
 ∫t,logBaseWeight (2*(n:ℝ)+1)⁻¹ b t*signedBulk n t*radial n 1 t ∂posAxis:=by
 let E:=2*(n:ℝ)+1
 have hp:0<E:=by dsimp [E];positivity
 let f:=fun t:ℝ=>bulkCut (t/E)*(radial n 1 t)^2
 have hI:1/100<∫t,f t ∂posAxis:=actual_bulk_integral n hn
 have hf:Integrable f posAxis:=Integrable.of_integral_ne_zero ((by linarith:0<∫t,f t ∂posAxis).ne')
 have L:(∫t,(Real.exp (-1)*Real.sqrt E)*f t ∂posAxis)≤
  ∫t,logBaseWeight E⁻¹ b t*signedBulk n t*radial n 1 t ∂posAxis:=by
  apply integral_mono_ae (hf.const_mul _) hV
  filter_upwards [show ∀ᵐ t ∂posAxis,0<t from ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases hc:bulkCut (t/E)=0
  · change Real.exp (-1)*Real.sqrt E*(bulkCut (t/E)*(radial n 1 t)^2)≤logBaseWeight E⁻¹ b t*(Real.sqrt E*bulkCut (t/E)*radial n 1 t)*radial n 1 t
    simp [hc]
  · have he:Real.exp (-1)≤logBaseWeight E⁻¹ b t:=
     (Real.exp_le_exp.mpr (by have H: t/E≤19/20:=(bulk_local hp hc).2;rw [mul_comm,←div_eq_mul_inv];linarith)).trans
      (logBaseWeight_lower (inv_nonneg.mpr hp.le) hb ht.le)
    have H:=mul_le_mul_of_nonneg_right he (show 0≤Real.sqrt E*(bulkCut (t/E)*(radial n 1 t)^2) from mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg bulkCut.nonneg (sq_nonneg _)))
    change Real.exp (-1)*Real.sqrt E*(bulkCut (t/E)*(radial n 1 t)^2)≤logBaseWeight E⁻¹ b t*(Real.sqrt E*bulkCut (t/E)*radial n 1 t)*radial n 1 t
    linear_combination H
 rw [integral_const_mul] at L
 change Real.exp (-1)*Real.sqrt E/100<_
 calc _=(Real.exp (-1)*Real.sqrt E)*(1/100):=by ring
      _ < (Real.exp (-1)*Real.sqrt E)*(∫t,f t ∂posAxis):=mul_lt_mul_of_pos_left hI (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hp))
      _ ≤ _:=L
#print axioms actual_bulk_integral
#print axioms weighted_bulk_positive
end
end Flandrin