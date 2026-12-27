module
public import WignerEndpointLocalContradictionDot
public import CarrierMoment

@[expose] public section

/-!
Paper I Lemma 3.7, weighted recovery near a finite endpoint.
The manuscript integrates the modulated derivative from -M/4 to
infinity. We use the finite interval [-M/4,M/4]: when the height is
at most M/8 the shifted Gaussian center is inside both edges with a
margin; when it is larger the exponential of the height already pays
the omitted upper tail. This gives the same local limiting density
without an improper integration-by-parts argument. The cutoff is not
an assumption that f is bounded above near the endpoint.
Source-only proof candidate.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology

def endpointGaussianWindowDot (σ M b : ℝ) : ℝ :=
  (σ/√π) * ∫ l in Ioc (-(M/4)) (M/4), exp (-(σ^2)*(l-b)^2)

theorem endpointGaussianWindow_full_dot {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    (σ/√π) * (∫ l : ℝ, exp (-(σ^2)*(l-b)^2)) = 1 := by
  rw [integral_sub_right_eq_self (fun l : ℝ => exp (-(σ^2)*l^2)) b,
    integral_gaussian,sqrt_div pi_pos.le,sqrt_sq hσ.le]
  have hp := sqrt_pos.mpr pi_pos
  field_simp

theorem endpointGaussianWindow_continuous_dot (σ M : ℝ) :
    Continuous (endpointGaussianWindowDot σ M) := by
  let g := fun b l : ℝ => exp (-(σ^2)*(l-b)^2)
  have hc : Continuous g.uncurry := by unfold g Function.uncurry; fun_prop
  have hh := continuous_parametric_integral_of_continuous (μ:=volume) hc
    (isCompact_Icc (a:=-(M/4)) (b:=M/4))
  unfold endpointGaussianWindowDot
  simp_rw [← integral_Icc_eq_integral_Ioc]
  exact continuous_const.mul hh

theorem endpointGaussianWindow_unit_dot {σ : ℝ} (hσ : 0 < σ) (M b : ℝ) :
    0 ≤ endpointGaussianWindowDot σ M b ∧ endpointGaussianWindowDot σ M b ≤ 1 := by
  let g := fun l : ℝ => exp (-(σ^2)*(l-b)^2)
  have hi : Integrable g := (integrable_exp_neg_mul_sq (sq_pos_of_pos hσ)).comp_sub_right b
  have hgn : ∀ᵐ l, 0 ≤ g l := ae_of_all _ fun _ => (exp_pos _).le
  have hs : 0 ≤ σ/√π := by positivity
  change 0 ≤ (σ/√π)*(∫ l in Ioc (-(M/4)) (M/4),g l) ∧
    (σ/√π)*(∫ l in Ioc (-(M/4)) (M/4),g l) ≤ 1
  refine ⟨mul_nonneg hs (setIntegral_nonneg measurableSet_Ioc fun _ _ => (exp_pos _).le),?_⟩
  exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi hgn) hs).trans_eq
    (endpointGaussianWindow_full_dot hσ b)

/-- At the two finite cutoff edges the omitted mass is exponentially
small when the center stays within the central M/8. -/
theorem endpointGaussianWindow_tail_dot {σ M b : ℝ} (hσ : 0 < σ)
    (hM : 0 < M) (hb : |b| ≤ M/8) :
    |endpointGaussianWindowDot σ M b-1| ≤ √2*exp (-(σ^2*M^2)/128) := by
  let S := Ioc (-(M/4)) (M/4)
  let g := fun l : ℝ => exp (-(σ^2)*(l-b)^2)
  let E := exp (-(σ^2*M^2)/128)
  let c := σ^2/2
  have hc : 0 < c := by unfold c; positivity
  have hi : Integrable g := (integrable_exp_neg_mul_sq (sq_pos_of_pos hσ)).comp_sub_right b
  have hj : Integrable (fun l : ℝ => E*exp (-c*(l-b)^2)) :=
    ((integrable_exp_neg_mul_sq hc).comp_sub_right b).const_mul _
  have hp (l : ℝ) (hl : l ∈ Sᶜ) :
      ‖g l‖ ≤ E*exp (-c*(l-b)^2) := by
    have hl' : M/4 ≤ |l| := by
      by_contra! h
      exact hl ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
    have ht : |l| ≤ |l-b|+|b| := by
      simpa only [sub_add_cancel] using abs_add_le (l-b) b
    have hd : M/8 ≤ |l-b| := by linarith only [ht,hl',hb]
    have hd2 := pow_le_pow_left₀ (show 0 ≤ M/8 by positivity) hd 2
    rw [sq_abs] at hd2
    have he := mul_le_mul_of_nonneg_left hd2 (sq_nonneg σ)
    unfold g E c
    rw [Real.norm_of_nonneg (exp_pos _).le,← exp_add]
    exact exp_le_exp.mpr (by nlinarith only [he])
  have htail : ‖∫ l in Sᶜ,g l‖ ≤ ∫ l : ℝ,E*exp (-c*(l-b)^2) := by
    refine le_trans ?_ (setIntegral_le_integral (s:=Sᶜ) hj
      (ae_of_all _ fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le))
    apply norm_integral_le_of_norm_le hj.integrableOn
    filter_upwards [ae_restrict_mem (show MeasurableSet Sᶜ from measurableSet_Ioc.compl)]
      with l hl using hp l hl
  have hsplit : (∫ l in S,g l)+(∫ l in Sᶜ,g l)=∫ l,g l :=
    integral_add_compl measurableSet_Ioc hi
  have hh : 1-endpointGaussianWindowDot σ M b =
      (σ/√π)*(∫ l in Sᶜ,g l) := by
    have hf : (σ/√π)*(∫ l,g l)=1 := endpointGaussianWindow_full_dot hσ b
    change 1-(σ/√π)*(∫ l in S,g l)=_
    rw [← hsplit,mul_add] at hf
    linarith only [hf]
  have hu := (endpointGaussianWindow_unit_dot hσ M b).2
  rw [abs_of_nonpos (sub_nonpos.mpr hu),neg_sub,hh]
  have hn : 0 ≤ ∫ l in Sᶜ,g l :=
    setIntegral_nonneg measurableSet_Ioc.compl fun _ _ => (exp_pos _).le
  rw [Real.norm_of_nonneg hn,integral_const_mul,
    integral_sub_right_eq_self (fun l : ℝ => exp (-c*l^2)) b, integral_gaussian] at htail
  refine (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ σ/√π)).trans_eq ?_
  have hnorm : σ/√π*√(π/c)=√2 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,div_pow,sq_sqrt pi_pos.le,sq_sqrt (by positivity),sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    unfold c
    field_simp
  rw [mul_left_comm,hnorm] ; ring

/-- Weighted moment after completing the square in the finite modulation
window. Its factor equals the unnormalized complex exponential times a
real Gaussian probability that lies between zero and one. -/
def endpointWeightedMomentDot (D : Set ℝ) (f : ℝ → ℝ) (κ Δ σ M : ℝ) : ℝ → ℂ :=
  fun q => endpointDensityRawDot D f κ Δ q *
    (endpointGaussianWindowDot σ M (f q-κ*M/2):ℂ)

theorem endpointWeightedMoment_measurable_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) (κ Δ σ M : ℝ) :
    Measurable (endpointWeightedMomentDot D f κ Δ σ M) := by
  unfold endpointWeightedMomentDot
  exact (endpointDensityRaw_measurable_dot hD hf κ Δ).mul
    (Complex.continuous_ofReal.measurable.comp
      ((endpointGaussianWindow_continuous_dot σ M).measurable.comp (hf.sub measurable_const)))

theorem endpointWeightedMoment_norm_le_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ σ M : ℝ} (hσ : 0 < σ) (q : ℝ) :
    ‖endpointWeightedMomentDot D f κ Δ σ M q‖ ≤ ‖endpointDensityRawDot D f κ Δ q‖ := by
  obtain ⟨hn,hu⟩ := endpointGaussianWindow_unit_dot hσ M (f q-κ*M/2)
  rw [endpointWeightedMomentDot,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

set_option linter.unusedVariables false in
/-- Uniform near-endpoint error, with no upper bound on the height.
The large positive height case is paid by the exponential factor even
if its shifted normal center lies beyond the finite upper cutoff. -/
theorem endpointWeightedMoment_near_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ σ M a r A B : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/8)
    (hσ : 0 < σ) (hM : 0 < M) (hs : σ^2=1/M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (hlarge : 16*(B+A*r) ≤ M)
    (hLower : ∀ y ∈ D, -B-A*|y-a| ≤ f y)
    {q : ℝ} (hq : |q-a| ≤ r) :
    ‖endpointWeightedMomentDot D f κ Δ σ M q-endpointDensityDot D f κ Δ a r q‖ ≤
      (√2*exp (κ*(B+A*r))+1)*exp (-min (1/128) (κ/8)*M) := by
  clear hB hr
  have hqI : q ∈ Icc (a-r) (a+r) := by
    have h := abs_le.mp hq
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [endpointDensityDot,Set.indicator_of_mem hqI]
  by_cases hqD : q ∈ D
  · let b := f q-κ*M/2
    let d := min (1/128:ℝ) (κ/8)
    let C := √2*exp (κ*(B+A*r))
    have hbL : -(B+A*r) ≤ f q := by
      have hq' := mul_le_mul_of_nonneg_left hq hA
      linarith only [hLower q hqD,hq']
    have hfactor : ‖endpointDensityRawDot D f κ Δ q‖ ≤ exp (κ*(B+A*r)) := by
      rw [endpointDensityRaw_norm_dot hqD]
      exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hbL hκ.le])
    have hnorm : ‖endpointWeightedMomentDot D f κ Δ σ M q-endpointDensityRawDot D f κ Δ q‖ =
        ‖endpointDensityRawDot D f κ Δ q‖*|endpointGaussianWindowDot σ M b-1| := by
      have he : endpointWeightedMomentDot D f κ Δ σ M q-endpointDensityRawDot D f κ Δ q =
          endpointDensityRawDot D f κ Δ q*((endpointGaussianWindowDot σ M b:ℂ)-1) := by
        unfold endpointWeightedMomentDot b
        ring
      rw [he,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm]
    by_cases hsmall : f q ≤ M/8
    · have hκM := mul_le_mul_of_nonneg_right hκ' hM.le
      have hbl : -M/8 ≤ b := by unfold b; linarith only [hbL,hlarge,hκM]
      have hbu : b ≤ M/8 := by unfold b; nlinarith only [hsmall,mul_nonneg hκ.le hM.le]
      have hb : |b| ≤ M/8 := abs_le.mpr ⟨by linarith only [hbl],hbu⟩
      have htail := endpointGaussianWindow_tail_dot hσ hM hb
      have hh : σ^2*M^2=M := by rw [hs]; field_simp
      rw [hh] at htail
      have he : exp (-M/128) ≤ exp (-d*M) := by
        apply exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (1/128:ℝ) (κ/8)) hM.le]
      calc
        _ ≤ exp (κ*(B+A*r))*(√2*exp (-M/128)) :=
          mul_le_mul hfactor htail (abs_nonneg _) (exp_pos _).le
        _ ≤ exp (κ*(B+A*r))*(√2*exp (-d*M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)) (exp_pos _).le
        _ = C*exp (-d*M) := by unfold C;ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le
    · obtain ⟨hn,hu⟩ := endpointGaussianWindow_unit_dot hσ M b
      have hu' : |endpointGaussianWindowDot σ M b-1| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hu)]
        linarith
      have hf' : ‖endpointDensityRawDot D f κ Δ q‖ ≤ exp (-(κ/8)*M) := by
        rw [endpointDensityRaw_norm_dot hqD]
        exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hκ.le])
      have he : exp (-(κ/8)*M) ≤ exp (-d*M) := by
        apply exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (1/128:ℝ) (κ/8)) hM.le]
      calc
        _ ≤ exp (-(κ/8)*M)*1 := mul_le_mul hf' hu' (abs_nonneg _) (exp_pos _).le
        _ ≤ exp (-d*M) := by simpa only [mul_one] using he
        _ ≤ _ := by
          apply le_mul_of_one_le_left (exp_pos _).le
          exact le_add_of_nonneg_left (by positivity)
  · simp [endpointWeightedMomentDot,endpointDensityRawDot,hqD] ; positivity

set_option maxHeartbeats 1000000 in
/-- Outside the fixed positional cutoff the weighted moment is bounded by
the supporting-line exponential. This is the bound used in the global
Gaussian tail estimate, not an artificial compact-support assumption
on the moving weighted moment. -/
theorem endpointWeightedMoment_far_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ σ M a r A B : ℝ} (hκ : 0 ≤ κ) (hσ : 0 < σ)
    (hLower : ∀ y ∈ D, -B-A*|y-a| ≤ f y)
    {q : ℝ} (hq : r < |q-a|) :
    ‖endpointWeightedMomentDot D f κ Δ σ M q-endpointDensityDot D f κ Δ a r q‖ ≤
      exp (κ*B)*exp ((κ*A)*|q-a|) := by
  have hn : q ∉ Icc (a-r) (a+r) := by
    intro h
    exact (not_le_of_gt hq) (abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
  simp only [endpointDensityDot,Set.indicator_of_notMem hn,sub_zero]
  exact (endpointWeightedMoment_norm_le_dot hσ q).trans
    (endpointDensityRaw_growth_dot hκ hLower q)

#print axioms endpointGaussianWindow_full_dot
#print axioms endpointGaussianWindow_continuous_dot
#print axioms endpointGaussianWindow_unit_dot
#print axioms endpointGaussianWindow_tail_dot
#print axioms endpointWeightedMoment_measurable_dot
#print axioms endpointWeightedMoment_norm_le_dot
#print axioms endpointWeightedMoment_near_dot
#print axioms endpointWeightedMoment_far_dot
end Wigner.NegativeCorrection
