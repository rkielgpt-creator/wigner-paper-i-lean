module
public import WignerEndpointWeightedTailDot
public import CarrierParts
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Lemma 3.7, finite modulation primitive with the manuscript's exact
phase and the entire vertical fibre outside D. The upper cutoff is
M/4 rather than infinity, justified by WeightedTailDot. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set
open scoped Classical

def endpointPhaseDot (Δ t : ℝ) : ℂ :=
  Complex.exp (-(Δ:ℂ)*Complex.I*(t:ℂ))

def endpointKernelDot (σ Δ t : ℝ) : ℂ :=
  (Real.exp (-(σ^2)*t^2):ℂ)*endpointPhaseDot Δ t

theorem endpointPhase_norm_dot (Δ t : ℝ) : ‖endpointPhaseDot Δ t‖=1 := by
  rw [endpointPhaseDot,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem endpointKernel_norm_dot (σ Δ t : ℝ) :
    ‖endpointKernelDot σ Δ t‖=Real.exp (-(σ^2)*t^2) := by
  rw [endpointKernelDot,norm_mul,endpointPhase_norm_dot,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem endpointKernel_integrable_dot {σ : ℝ} (hσ : 0<σ) (Δ : ℝ) :
    Integrable (endpointKernelDot σ Δ) := by
  apply (integrable_exp_neg_mul_sq (sq_pos_of_pos hσ)).mono'
  · unfold endpointKernelDot endpointPhaseDot
    fun_prop
  · exact ae_of_all _ fun t => (endpointKernel_norm_dot σ Δ t).le

def endpointCDFDot (σ Δ y : ℝ) : ℂ := ∫ t in Iic y, endpointKernelDot σ Δ t

theorem endpointCDF_deriv_dot {σ : ℝ} (hσ : 0<σ) (Δ x : ℝ) :
    HasDerivAt (endpointCDFDot σ Δ) (endpointKernelDot σ Δ x) x := by
  let w := endpointKernelDot σ Δ
  have hi : Integrable w := endpointKernel_integrable_dot hσ Δ
  have hc : Continuous w := by unfold w endpointKernelDot endpointPhaseDot; fun_prop
  have he : endpointCDFDot σ Δ = fun t =>
      (∫ p in (0:ℝ)..t,w p)+∫ p in Iic 0,w p := by
    funext t
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (hi.integrableOn (s:=Iic 0)) (hi.integrableOn (s:=Iic t)))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

theorem endpointPhase_deriv_dot (Δ l : ℝ) :
    HasDerivAt (endpointPhaseDot Δ)
      (-(Δ:ℂ)*Complex.I*endpointPhaseDot Δ l) l := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 l := by
    simpa using (hasDerivAt_id' l).ofReal_comp
  unfold endpointPhaseDot
  convert (h.const_mul (-(Δ:ℂ)*Complex.I)).cexp using 1; ring

theorem endpointPhase_add_dot (Δ x y : ℝ) :
    endpointPhaseDot Δ (x+y)=endpointPhaseDot Δ x*endpointPhaseDot Δ y := by
  unfold endpointPhaseDot
  rw [← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

/-- On D the fibre is below f(q); off D it is the entire momentum axis.
The shift has been made explicit before differentiation. -/
def endpointModulatedGDot (D : Set ℝ) (f : ℝ → ℝ) (σ Δ l q : ℝ) : ℂ :=
  (σ:ℂ)*endpointPhaseDot Δ l*
    (if q∈D then endpointCDFDot σ Δ (f q-l)
     else ∫ t,endpointKernelDot σ Δ t)

def endpointModulatedSourceDot (D : Set ℝ) (f : ℝ → ℝ)
    (σ Δ l q : ℝ) : ℂ :=
  D.indicator (fun q => (σ:ℂ)*
    (Real.exp (-(σ^2)*(l-f q)^2):ℂ)*endpointPhaseDot Δ (f q)) q

theorem endpointModulatedG_deriv_dot {D : Set ℝ} {f : ℝ → ℝ}
    {σ : ℝ} (hσ : 0<σ) (Δ l q : ℝ) :
    HasDerivAt (fun t => endpointModulatedGDot D f σ Δ t q)
      (-(Δ:ℂ)*Complex.I*endpointModulatedGDot D f σ Δ l q -
        endpointModulatedSourceDot D f σ Δ l q) l := by
  have hp := (endpointPhase_deriv_dot Δ l).const_mul (σ:ℂ)
  by_cases hq : q∈D
  · simp only [endpointModulatedGDot,endpointModulatedSourceDot,ite_eq_left hq,Set.indicator_of_mem hq]
    have hC := (endpointCDF_deriv_dot hσ Δ (f q-l)).scomp l
      ((hasDerivAt_id' l).const_sub (f q))
    have hPhase :
        endpointPhaseDot Δ l*endpointPhaseDot Δ (f q-l)=endpointPhaseDot Δ (f q) := by
      rw [← endpointPhase_add_dot]
      congr 1
      ring
    have hC' : HasDerivAt (fun t => endpointCDFDot σ Δ (f q-t))
        (-endpointKernelDot σ Δ (f q-l)) l := by
      simpa [Function.comp_def] using hC
    convert hp.mul hC' using 1
    simp only [endpointKernelDot]
    rw [← neg_sq (l-f q),neg_sub]
    rw [← hPhase]
    ring
  · simp only [endpointModulatedGDot,endpointModulatedSourceDot,ite_eq_right hq,Set.indicator_of_notMem hq,sub_zero]
    convert hp.mul_const (∫ t, endpointKernelDot σ Δ t) using 1; ring

theorem endpointModulatedG_measurable_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) {σ : ℝ} (hσ : 0<σ) (Δ : ℝ) :
    Measurable (fun p : ℝ × ℝ => endpointModulatedGDot D f σ Δ p.1 p.2) := by
  have hc : Continuous (endpointCDFDot σ Δ) :=
    continuous_iff_continuousAt.mpr fun t => (endpointCDF_deriv_dot hσ Δ t).continuousAt
  have hp : Continuous (endpointPhaseDot Δ) := by unfold endpointPhaseDot; fun_prop
  unfold endpointModulatedGDot
  apply (measurable_const.mul (hp.measurable.comp measurable_fst)).mul
  exact (hc.measurable.comp ((hf.comp measurable_snd).sub measurable_fst)).piecewise
    (hD.preimage measurable_snd) measurable_const

theorem endpointModulatedG_bound_dot {D : Set ℝ} {f : ℝ → ℝ} {σ : ℝ}
    (hσ : 0<σ) (Δ l q : ℝ) :
    ‖endpointModulatedGDot D f σ Δ l q‖≤√π := by
  let g := fun t : ℝ => Real.exp (-(σ^2)*t^2)
  have hi : Integrable g := integrable_exp_neg_mul_sq (sq_pos_of_pos hσ)
  have hn : ∀ᵐ t, 0≤g t := ae_of_all _ fun t => (Real.exp_pos _).le
  have hFull : σ*(∫ t,g t)=√π := by
    unfold g
    rw [integral_gaussian,sqrt_div pi_pos.le,sqrt_sq hσ.le,mul_div_cancel₀ _ hσ.ne']
  have hAll : ‖∫ t,endpointKernelDot σ Δ t‖≤∫ t,g t :=
    norm_integral_le_of_norm_le hi (ae_of_all _ fun t =>
      (endpointKernel_norm_dot σ Δ t).le)
  have hTrunc (y : ℝ) : ‖endpointCDFDot σ Δ y‖≤∫ t,g t := by
    unfold endpointCDFDot
    exact (norm_integral_le_of_norm_le (hi.integrableOn (s:=Iic y))
      (ae_of_all _ fun t => (endpointKernel_norm_dot σ Δ t).le)).trans
      (setIntegral_le_integral hi hn)
  rw [endpointModulatedGDot,norm_mul,norm_mul,endpointPhase_norm_dot,mul_one,
    Complex.norm_real,Real.norm_of_nonneg hσ.le,← hFull]
  by_cases hq : q∈D
  · rw [ite_eq_left hq]
    exact mul_le_mul_of_nonneg_left (hTrunc _) hσ.le
  · rw [ite_eq_right hq]
    exact mul_le_mul_of_nonneg_left hAll hσ.le

#print axioms endpointKernel_integrable_dot
#print axioms endpointCDF_deriv_dot
#print axioms endpointPhase_deriv_dot
#print axioms endpointModulatedG_deriv_dot
#print axioms endpointModulatedG_measurable_dot
#print axioms endpointModulatedG_bound_dot
end Wigner.NegativeCorrection
