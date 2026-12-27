module
public import Cascade
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace Flandrin
open MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
theorem poleStep_zero_derivative (a : ℝ) (f : ℝ → ℝ) (d : ℝ)
    (hc : Continuous f) (hd : HasDerivAt f d 0) :
    HasDerivAt (poleStep a f) (-d+2*a*f 0) 0 := by
  let F (v:ℝ) := Real.exp (a*v)*f v
  have hC : Continuous F := by unfold F; fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0)
    (hC.intervalIntegrable 0 0) hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have hE := (((hasDerivAt_id (0:ℝ)).const_mul a).neg).exp
  have H := hd.neg.add ((hE.mul hI).const_mul (2*a))
  have he (t:ℝ) : poleStep a f t = -f t+2*a*(Real.exp (-(a*t)) * ∫ v in (0:ℝ)..t,F v) := by
    unfold poleStep F
    have hh (v:ℝ) : Real.exp (-(a*(t-v)))*f v = Real.exp (-(a*t))*(Real.exp (a*v)*f v) := by
      rw [←mul_assoc,←Real.exp_add]; congr 2; ring
    simp_rw [hh,intervalIntegral.integral_const_mul]
  rw [funext he]
  convert! H using 1
  simp [F]
theorem cascade_zero (n : ℕ) (a : Fin n → ℝ) : cascade n a 0 = (-1:ℝ)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cascade_rec_succ,poleStep,ih,pow_succ]
theorem cascade_zero_derivative (n : ℕ) (a : Fin n → ℝ) :
    HasDerivAt (cascade n a) (-2*(-1:ℝ)^n*∑ i,a i) 0 := by
  induction n with
  | zero => simpa [cascade] using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | succ n ih =>
    have hc : Continuous (cascade n (a ∘ Fin.succ)) := (cascade_continuous n).comp (continuous_const.prodMk continuous_id)
    have h := poleStep_zero_derivative (a 0) _ _ hc (ih (a ∘ Fin.succ))
    convert! h using 1
    rw [cascade_zero,Fin.sum_univ_succ,pow_succ]
    simp only [Function.comp_apply]
    ring
/-- Strict interior response on a positive neighborhood of zero for every
nonempty cascade of positive rates, with no distinctness assumption. -/
theorem cascade_strict_near_origin {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i,0<a i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), |cascade (n+1) a t| < 1 := by
  let f (t:ℝ) := cascade (n+1) a t
  have h := cascade_zero_derivative (n+1) a
  have hd : HasDerivAt (fun t => 1-f t*f t) (4*∑ i,a i) 0 := by
    convert! (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (h.mul h) using 1
    rw [cascade_zero]
    have he : (-1:ℝ)^(n+1)*(-1)^(n+1)=1 := by rw [←mul_pow]; norm_num
    linear_combination -(4*∑ i,a i)*he
  have h0 : 1-f 0*f 0=0 := by
    dsimp [f]; rw [cascade_zero,←mul_pow]; norm_num
  have hp : (0:ℝ) < 4*∑ i,a i := mul_pos (by norm_num) (Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty)
  have H := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t => 1-f t*f t) (x₀:=0) (hd.deriv.symm ▸ hp) h0
  filter_upwards [nhdsWithin_le_nhds H,self_mem_nhdsWithin] with t ht (ht':0<t)
  have hx : 0 < 1-f t*f t := sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr ht')))
  exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
#print axioms cascade_zero_derivative
#print axioms cascade_strict_near_origin
end
end Flandrin
