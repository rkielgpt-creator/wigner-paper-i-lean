module
public import WignerEndpointPhysicalCrossDot
public import CarrierDiagonal

@[expose] public section

/-! Actual complement-region Gaussian mass and tail bounds. The same
absolute Gaussian majorant as the author's CarrierDiagonal works even
when fibres outside D are the whole real line. The tail proof explicitly
requires a positive horizontal distance to the complement of D. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set Filter Wigner.Oval Wigner.Fock

private theorem endpointShiftedMassDot {u : ℝ} (hu : 0 < u) (x : ℝ) :
    (∫ t : ℝ, exp (-(u^2)*(t-x)^2)) = √π/u := by
  rw [integral_sub_right_eq_self (fun t : ℝ => exp (-(u^2)*t^2)) x,
    integral_gaussian,sqrt_div pi_pos.le,sqrt_sq hu.le]

/-- A Gaussian majorant for the integral, with arbitrary gain D in the exponent
and both reciprocal widths rescaled by s. -/
theorem endpointFiberGaussian_majorant_dot {D₀ : Set ℝ} {f : ℝ → ℝ} {F : ℝ → ℝ → ℂ}
    {σ x l s D : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (hF : ∀ q p : ℝ, p∈endpointFiberDot D₀ f q → ‖F q p‖ ≤ π⁻¹ *
      exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2))
    (hD : ∀ q p : ℝ, p∈endpointFiberDot D₀ f q → D ≤ (1 - s^2)*((q-x)^2/σ^2 + σ^2*(p-l)^2)) :
    ‖∫ q : ℝ, ∫ p in endpointFiberDot D₀ f q, F q p‖ ≤ exp (-D)/s^2 := by
  have hu := div_pos hs hσ
  have hv := mul_pos hs hσ
  have hp := sqrt_pos.mpr pi_pos
  let K := π⁻¹ * exp (-D)
  have hk : 0 < K := by unfold K; positivity
  have hq := ((integrable_exp_neg_mul_sq (pow_pos hu 2)).comp_sub_right x).const_mul
    (K * (√π/(s*σ)))
  refine (norm_integral_le_of_norm_le hq ?_).trans_eq ?_
  · filter_upwards with q
    let C := K * exp (-((s/σ)^2)*(q-x)^2)
    have hc : 0 < C := by unfold C; positivity
    have hi := ((integrable_exp_neg_mul_sq (pow_pos hv 2)).comp_sub_right l).const_mul C
    change ‖∫ p in endpointFiberDot D₀ f q, F q p‖ ≤ K * (√π/(s*σ)) * exp (-((s/σ)^2)*(q-x)^2)
    calc
      _ ≤ ∫ p in endpointFiberDot D₀ f q, C * exp (-((s*σ)^2)*(p-l)^2) := by
        apply norm_integral_le_of_norm_le hi.integrableOn
        filter_upwards [ae_restrict_mem (endpointFiber_measurable_dot D₀ f q)] with p h
        apply (hF q p h).trans
        unfold C K
        rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pi_pos.le)
        rw [exp_le_exp,div_pow,mul_pow]
        have he := hD q p h
        simp only [div_eq_mul_inv] at he ⊢
        linarith only [he]
      _ ≤ ∫ p : ℝ, C * exp (-((s*σ)^2)*(p-l)^2) :=
        setIntegral_le_integral hi (ae_of_all _ fun _ => mul_nonneg hc.le (exp_pos _).le)
      _ = _ := by rw [integral_const_mul,endpointShiftedMassDot hv]; unfold C; ring
  · change (∫ q : ℝ, K * (√π/(s*σ)) * exp (-((s/σ)^2)*(q-x)^2)) = _
    rw [integral_const_mul,endpointShiftedMassDot hu]
    unfold K
    have hpi := pi_pos
    field_simp
    rw [sq_sqrt pi_pos.le]


theorem endpointFiberGaussian_le_one_dot {D : Set ℝ} {f : ℝ → ℝ} {σ : ℝ}
    (hσ : 0<σ) (M x l Δ : ℝ) :
    ‖∫ q : ℝ,∫ p in endpointFiberDot D f q,endpointCrossDensityDot σ M x l Δ q p‖≤1 := by
  simpa using endpointFiberGaussian_majorant_dot (D₀:=D) (f:=f)
    (F:=endpointCrossDensityDot σ M x l Δ) (D:=0) hσ zero_lt_one
    (fun q p _ => (endpointCrossDensity_norm_dot σ M x l Δ q p).le) (by simp)

theorem endpointFiberGaussian_tail_dot {D : Set ℝ} {f : ℝ → ℝ}
    {σ M h x l : ℝ} (hσ : 0<σ) (hM : 0<M) (hs : σ^2=1/M)
    (hh : 0<h) (hl : M/4≤l)
    (hf : ∀ q,|q-x|≤h → q∈D ∧ f q≤M/8)
    (n Δ : ℝ) :
    ‖∫ q : ℝ,∫ p in endpointFiberDot D f q,
        endpointCrossDensityDot σ n x l Δ q p‖≤
      4*exp (-(min (h^2) (1/64))/2*M) := by
  let d := min (h^2) (1/64:ℝ)
  have hd : 0≤d := by unfold d; positivity
  have hE (q p : ℝ) (hp : p∈endpointFiberDot D f q) :
      d*M≤(q-x)^2/σ^2+σ^2*(p-l)^2 := by
    by_cases hq : |q-x|≤h
    · obtain ⟨hD,hf'⟩ := hf q hq
      have hp' : p<f q := by simpa [endpointFiberDot,hD] using hp
      have ht : M/8≤l-p := by linarith
      have hpow := pow_le_pow_left₀ (by positivity : 0≤M/8) ht 2
      have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg σ)
      have hr : M/64≤σ^2*(p-l)^2 := by
        rw [hs] at hmul ⊢
        have hh' : (1/M)*(M/8)^2=M/64 := by field_simp <;> ring
        rw [hh',← neg_sub p l,neg_sq] at hmul
        exact hmul
      apply le_add_of_nonneg_of_le (by positivity)
      exact (mul_le_mul_of_nonneg_right (min_le_right (h^2) (1/64:ℝ)) hM.le).trans
        (by linarith)
    · have hpow := pow_le_pow_left₀ hh.le (le_of_lt (lt_of_not_ge hq)) 2
      rw [sq_abs] at hpow
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [hs,one_div,div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right ((min_le_left (h^2) (1/64:ℝ)).trans hpow) hM.le
  have hpay (q p : ℝ) (hp : p∈endpointFiberDot D f q) :
      d/2*M≤(1-(1/2:ℝ)^2)*((q-x)^2/σ^2+σ^2*(p-l)^2) := by
    linarith only [hE q p hp,mul_nonneg hd hM.le]
  refine (endpointFiberGaussian_majorant_dot (D₀:=D) (f:=f)
    (F:=endpointCrossDensityDot σ n x l Δ) (D:=d/2*M) hσ (by norm_num : 0<(1/2:ℝ))
    (fun q p _ => (endpointCrossDensity_norm_dot σ n x l Δ q p).le) hpay).trans_eq ?_
  change exp (-(d/2*M))/(1/2:ℝ)^2 = 4*exp (-d/2*M)
  rw [neg_div,neg_mul]
  ring

#print axioms endpointFiberGaussian_majorant_dot
#print axioms endpointFiberGaussian_le_one_dot
#print axioms endpointFiberGaussian_tail_dot
end Wigner.NegativeCorrection
