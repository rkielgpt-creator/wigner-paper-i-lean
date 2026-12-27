module
public import Cascade
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace Flandrin
open MeasureTheory
noncomputable section
/-- Integrating-factor characterization of the actual causal all-pass pole.
A new exponential mode at the just-inserted pole cancels automatically in the
differential equation; the value at time zero is fixed, not guessed. -/
theorem poleStep_of_ode (a : ℝ) (f g f' g' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : g 0 = -f 0) (hD : ∀ t, g' t+a*g t=a*f t-f' t) (t : ℝ) :
    poleStep a f t = g t := by
  let H (u:ℝ) := Real.exp (a*u)*(f u+g u)
  have hd (u:ℝ) : HasDerivAt H (2*a*(Real.exp (a*u)*f u)) u := by
    have e : HasDerivAt (fun v:ℝ => Real.exp (a*v)) (Real.exp (a*u)*a) u := by
      simpa using (((hasDerivAt_id u).const_mul a).exp)
    have hh := e.mul ((hf u).add (hg u))
    convert! hh using 1
    simp only [Pi.add_apply]
    linear_combination -(Real.exp (a*u))*hD u
  have hfC : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hJ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun x _ => hd x)
    (show IntervalIntegrable (fun u => 2*a*(Real.exp (a*u)*f u)) volume 0 t by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_const_mul] at hJ
  simp only [H,mul_zero,Real.exp_zero,h0,add_neg_cancel,one_mul,sub_zero] at hJ
  unfold poleStep
  have he (u:ℝ) : Real.exp (-(a*(t-u)))*f u =
      Real.exp (-(a*t))*(Real.exp (a*u)*f u) := by
    rw [←mul_assoc,← Real.exp_add]; congr 2; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  have hOne : Real.exp (-(a*t))*Real.exp (a*t) = 1 := by rw [←Real.exp_add]; simp
  linear_combination Real.exp (-(a*t))*hJ+(f t+g t)*hOne
#print axioms poleStep_of_ode
end
end Flandrin
