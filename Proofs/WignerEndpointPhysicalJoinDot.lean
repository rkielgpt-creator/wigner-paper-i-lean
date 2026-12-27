module
public import WignerEndpointPhysicalCrossDot
public import WignerEndpointWeightedDecayDot

@[expose] public section

/-! Exact physical-to-analytic normalization in the finite endpoint proof.
For σ²=1/M, Gaussian transform = sqrt(π) times the actual proper-region
cross Wigner form. No assumption on f outside its domain is used. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Wigner.Oval Wigner.Fock
open scoped Classical ComplexConjugate SchwartzMap

theorem endpointPrimitive_fiber_dot (D : Set ℝ) (f : ℝ → ℝ)
    (σ Δ l q : ℝ) :
    endpointModulatedGDot D f σ Δ l q =
      (σ:ℂ)*(∫ p in endpointFiberDot D f q,
        (exp (-(σ^2)*(p-l)^2):ℂ)*endpointPhaseDot Δ p) := by
  let w := endpointKernelDot σ Δ
  have he (p : ℝ) : endpointPhaseDot Δ l*w (p-l) =
      (exp (-(σ^2)*(p-l)^2):ℂ)*endpointPhaseDot Δ p := by
    unfold w endpointKernelDot
    rw [← mul_left_comm,← endpointPhase_add_dot]
    congr 2
    ring
  by_cases hq : q∈D
  · simp only [endpointModulatedGDot,endpointFiberDot,hq,ite_true,endpointCDFDot]
    rw [integral_Iic_eq_integral_Iio,mul_assoc]
    congr 1
    change endpointPhaseDot Δ l * (∫ t in Iio (f q-l),w t) = _
    rw [← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Iio,← integral_const_mul,
      ← integral_sub_right_eq_self
        (fun t => endpointPhaseDot Δ l*((Iio (f q-l)).indicator w) t) l]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    by_cases hp : p<f q
    · have hp' : p-l<f q-l := by linarith
      simp only [Set.indicator, Set.mem_Iio, hp, hp', ite_true]
      exact he p
    · have hp' : ¬ p-l<f q-l := by linarith
      simp [Set.indicator, hp, hp']
  · simp only [endpointModulatedGDot,endpointFiberDot,hq,ite_false,Measure.restrict_univ,mul_assoc]
    congr 1
    rw [← integral_const_mul,← integral_sub_right_eq_self (fun t => endpointPhaseDot Δ l*w t) l]
    exact integral_congr_ae (ae_of_all _ he)

set_option maxHeartbeats 1600000 in
theorem endpointPrimitive_physical_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) {M σ : ℝ}
    (hM : 0<M) (hσ : 0<σ) (hs : σ^2=1/M) (x l Δ : ℝ) :
    gaussianH (endpointModulatedGDot D f σ Δ l) M x =
      (√π:ℂ)*(∫ z in endpointProperRegionDot D f,
        wignerLp 1 (centeredCarrier σ (x+Δ/2) (σ^2*(l+M)))
          (centeredCarrier σ (x-Δ/2) (σ^2*(l-M))) z) := by
  rw [endpointPhysicalCrossPair_dot hD hf hσ]
  unfold gaussianH
  have hfactor : (√(M/π):ℝ)*σ = (√π)⁻¹ := by
    have hh : √M*σ=1 := by
      apply (sq_eq_sq₀ (by positivity : 0≤√M*σ) (by norm_num : 0≤(1:ℝ))).mp
      rw [mul_pow,sq_sqrt hM.le,hs,one_pow]
      field_simp
    rw [sqrt_div hM.le,mul_comm,div_eq_mul_inv,mul_left_comm σ,← mul_assoc,hh,one_mul]
  have hπ : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hMc : (M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hp : (√π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [endpointPrimitive_fiber_dot,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  unfold endpointCrossDensityDot
  have he : Complex.exp (-(M:ℂ)*(((q:ℂ)-(x:ℂ))^2-
      2*Complex.I*((q:ℂ)-(x:ℂ))))*
      (exp (-(σ^2)*(p-l)^2):ℂ) =
      (exp (-((q-x)^2/σ^2)-σ^2*(p-l)^2):ℂ)*
        Complex.exp (2*Complex.I*(M:ℂ)*(q-x:ℝ)) := by
    rw [Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    have hsc : (σ:ℂ)^2=1/(M:ℂ) := by exact_mod_cast hs
    rw [hsc]
    field_simp
    ring
  have hc : (√(M/π):ℂ)*(σ:ℂ)=(√π:ℂ)*(π:ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul]
    have h' : (√π:ℝ)⁻¹=√π*π⁻¹ := by
      have hs' := sq_sqrt pi_pos.le
      have hp' := sqrt_pos.mpr pi_pos
      have hπ' := pi_pos
      field_simp <;> nlinarith
    rw [hfactor,h',Complex.ofReal_mul,Complex.ofReal_inv]
  calc
    _ = ((√(M/π):ℂ)*(σ:ℂ))*
        (Complex.exp (-(M:ℂ)*(((q:ℂ)-(x:ℂ))^2-2*Complex.I*((q:ℂ)-(x:ℂ))))*
          (exp (-(σ^2)*(p-l)^2):ℂ))*endpointPhaseDot Δ p := by ring
    _ = _ := by rw [hc,he]; ring

/-- The literal proper-region cross pairing decay is exactly the premise
of the analytic contradiction, with the actual σ and phase normalization. -/
theorem endpointPhysical_no_decay_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r A B c C : ℝ} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hm : Measurable f) (hκ : 0<κ) (hκ' : κ≤1/8)
    (hA : 0≤A) (hB : 0≤B) (hr : 0<r)
    (hleft : ∀ y,y<a → y∉D) (hright : Ioo a (a+r)⊆D)
    (hLower : ∀ y∈D,-B-A*|y-a|≤f y)
    (hc : κ/4<c) (hC : 0≤C)
    (hdec : ∀ᶠ M : ℝ in atTop,∀ x : ℝ, |x-a|≤r/4 → ∀ l, |l|≤M/4 →
      ‖∫ z in endpointProperRegionDot D f,
        wignerLp 1 (centeredCarrier (endpointWidthDot M) (x+Δ/2)
          ((endpointWidthDot M)^2*(l+M)))
          (centeredCarrier (endpointWidthDot M) (x-Δ/2)
          ((endpointWidthDot M)^2*(l-M))) z‖ ≤ C*exp (-c*M)) : False := by
  apply endpointPrimitive_no_decay_dot (Δ:=Δ) hD hf hm hκ hκ' hA hB hr hleft hright
    hLower hc (C:=√π*C) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),hdec] with M hM hdecM
  intro x hx l hl
  rw [endpointPrimitive_physical_dot hD.measurableSet hm hM (endpointWidth_pos_dot hM)
    (endpointWidth_sq_dot hM),norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg π)]
  exact (mul_le_mul_of_nonneg_left (hdecM x hx l hl) (sqrt_nonneg π)).trans_eq (by ring)

#print axioms endpointPrimitive_fiber_dot
#print axioms endpointPrimitive_physical_dot
#print axioms endpointPhysical_no_decay_dot
end Wigner.NegativeCorrection
