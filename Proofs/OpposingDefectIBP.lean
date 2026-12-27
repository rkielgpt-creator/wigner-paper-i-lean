module
public import OpposingDefectJets
public import OpposingLowRadialLift

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

variable {s : Params} {β δ μ C D U W g : ℝ}

def density (ρ U : ℝ) := ρ / scale ρ U

theorem density_nonneg (hr : 0 < s.rho) (U : ℝ) : 0 ≤ density s.rho U :=
  div_nonneg hr.le (scale_pos hr U).le

theorem decay (hr : 0 < s.rho) (hl : 0 < s.lambda) (hC : 0 ≤ C) (U : ℝ) :
    s.lambda*s.rho*(C/(s.lambda*scale s.rho U)^4) ≤ C/s.M^3*density s.rho U := by
  have hs := scale_pos hr U
  have hm : 0 < s.M := mul_pos hl (pow_pos hr _)
  have h₀ : s.M ≤ s.lambda*scale s.rho U :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hl.le
  have ht := pow_le_pow_left₀ hm.le h₀ 3
  calc
    _ = C / (s.lambda*scale s.rho U)^3 * density s.rho U := by
      unfold density
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC
      (pow_pos hm _) ht) (density_nonneg hr _)

def cost (C D : ℝ) := C*(D*2^4)^4*(3-1/4)

theorem cost_nonneg (hC : 0 ≤ C) (_hD : 0 ≤ D) : 0 ≤ cost C D :=
  mul_nonneg (by positivity) (by norm_num)

theorem z_ibp (hb : Band β δ μ) (hv : Valid δ (withG s g))
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    {F : VAmplitude} (hF : ContDiff ℝ ∞ F)
    (h₀ : ∀ z ∉ zs, F ((W,z,U),g) = 0)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hjet : ∀ z ∈ times, ∀ n ≤ 4, ‖iteratedDeriv n (fun t => F ((W,t,U),g)) z‖ ≤ C)
    (hi : Wide.UniformInverse 4 D times
      (fun z => slope β (location (withG s g) U W,z))) :
    ‖nonresGKernelDot β s F g U W‖ ≤ cost C D/s.M^3*density s.rho U := by
  let A (z : ℝ) := F ((W,z,U),g)
  let θ (z : ℝ) := s.lambda*(withG s g).phase β z W U
  have hr : 0 < s.rho := hv.radial
  have hl : 0 < s.lambda := zero_lt_one.trans_le hv.lambda
  have hs := mul_pos hl (scale_pos hr U)
  have hA : ContDiff ℝ ∞ A := hF.comp (by fun_prop)
  have hθ (z : ℝ) (hz : z ∈ times) : HasDerivAt θ
      (s.lambda*scale s.rho U*slope β (location (withG s g) U W,z)) z :=
    phase_deriv hb hv hz U W
  have he := hi.ibp hD hC hs.ne' (by norm_num : (1/4:ℝ) ≤ 3) (Subset.rfl)
    (show IsClosed zs from isClosed_Icc) (by norm_num [zs]) (by norm_num [zs])
    h₀ hA hθ hjet
  rw [abs_of_pos hs] at he
  have hsub : zs ⊆ times := Icc_subset_Icc (by norm_num) (by norm_num)
  have hf : (∫ z in (1/2:ℝ)..2, nonresIntegrandDot β s F ((W,z,U),g)) =
      ∫ z in times, A z * wave (θ z) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f:=fun z => A z * wave (θ z))
      (show MeasurableSet times from measurableSet_Icc) hsub
      (fun z hz => mul_eq_zero_of_left (h₀ z hz.2) _),zs,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 2)]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hz
    exact congrArg (fun y => A z * wave y) (lowNonres_author_phase_eq_dot hb hv (hsub hz) hU hW)
  rw [nonresGKernelDot,hf,norm_mul,Complex.norm_of_nonneg (mul_pos hl hr).le]
  exact (mul_le_mul_of_nonneg_left he (mul_pos hl hr).le).trans
    (decay hr hl (cost_nonneg hC hD) U)

#print axioms decay
#print axioms z_ibp

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
