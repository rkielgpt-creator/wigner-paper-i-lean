module
public import WignerEndpointWeightedPrimitiveDot
public import WignerEndpointWeightedContradictionDot
public import CarrierPartsBound

@[expose] public section

/-! Exact finite-window weighted integration by parts and its Gaussian
transform. All endpoint terms and the full fibres off D are retained. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology

def endpointWeightDot (κ M l : ℝ) : ℝ :=
  Real.exp (-(κ^2)*M/4-κ*l)

def endpointWeightedGDot (D : Set ℝ) (f : ℝ → ℝ) (κ M σ Δ l q : ℝ) : ℂ :=
  (endpointWeightDot κ M l:ℂ)*endpointModulatedGDot D f σ Δ l q

theorem endpointWeight_deriv_dot (κ M l : ℝ) :
    HasDerivAt (endpointWeightDot κ M) (-κ*endpointWeightDot κ M l) l := by
  unfold endpointWeightDot
  convert ((((hasDerivAt_id' l).const_mul κ).const_sub (-(κ^2)*M/4)).exp) using 1; ring

theorem endpointWeightedG_deriv_dot {D : Set ℝ} {f : ℝ → ℝ}
    {σ : ℝ} (hσ : 0<σ) (κ M Δ l q : ℝ) :
    HasDerivAt (fun t => endpointWeightedGDot D f κ M σ Δ t q)
      (-((κ:ℂ)+Complex.I*(Δ:ℂ))*endpointWeightedGDot D f κ M σ Δ l q -
        (endpointWeightDot κ M l:ℂ)*endpointModulatedSourceDot D f σ Δ l q) l := by
  unfold endpointWeightedGDot
  convert ((endpointWeight_deriv_dot κ M l).ofReal_comp).mul
    (endpointModulatedG_deriv_dot hσ Δ l q) using 1
  push_cast
  ring

theorem endpointWeight_bound_dot {κ M l : ℝ} (hκ : 0≤κ) (hM : 0≤M)
    (hl : |l|≤M/4) : endpointWeightDot κ M l≤Real.exp (κ*M/4) := by
  unfold endpointWeightDot
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hκ
  nlinarith [mul_nonneg (sq_nonneg κ) hM]

theorem endpointWeightedG_measurable_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) {σ : ℝ} (hσ : 0<σ)
    (κ M Δ : ℝ) :
    Measurable (fun p : ℝ × ℝ => endpointWeightedGDot D f κ M σ Δ p.1 p.2) := by
  have h : Continuous (fun l : ℝ => (endpointWeightDot κ M l:ℂ)) := by
    unfold endpointWeightDot
    fun_prop
  exact (h.measurable.comp measurable_fst).mul (endpointModulatedG_measurable_dot hD hf hσ Δ)

theorem endpointWeightedG_bound_dot {D : Set ℝ} {f : ℝ → ℝ} {σ κ M l : ℝ}
    (hσ : 0<σ) (hκ : 0≤κ) (hM : 0≤M) (hl : |l|≤M/4) (Δ q : ℝ) :
    ‖endpointWeightedGDot D f κ M σ Δ l q‖≤Real.exp (κ*M/4)*√π := by
  rw [endpointWeightedGDot,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤endpointWeightDot κ M l from (Real.exp_pos _).le)]
  exact mul_le_mul (endpointWeight_bound_dot hκ hM hl)
    (endpointModulatedG_bound_dot hσ Δ l q) (norm_nonneg _) (Real.exp_pos _).le

theorem endpointSquareCompletion_dot {σ M : ℝ} (hM : 0<M) (hs : σ^2=1/M)
    (κ l y : ℝ) :
    -(κ^2)*M/4-κ*l-(σ^2)*(l-y)^2 =
      -κ*y-(σ^2)*(l-(y-κ*M/2))^2 := by
  rw [hs]
  field_simp [hM.ne']
  ring

/-- The weighted derivative term is the exact finite Gaussian moment.
This holds also at q outside D, where the source is zero. -/
theorem endpointWeightedSource_integral_dot {D : Set ℝ} {f : ℝ → ℝ}
    {σ M : ℝ} (hM : 0<M) (hs : σ^2=1/M) (κ Δ q : ℝ) :
    (∫ l in Ioc (-(M/4)) (M/4),
      (endpointWeightDot κ M l:ℂ)*endpointModulatedSourceDot D f σ Δ l q) =
      (√π:ℂ)*endpointWeightedMomentDot D f κ Δ σ M q := by
  by_cases hq : q∈D
  · have hstep (l : ℝ) :
        (endpointWeightDot κ M l:ℂ)*endpointModulatedSourceDot D f σ Δ l q =
        ((σ:ℂ)*endpointDensityRawDot D f κ Δ q)*
          (Real.exp (-(σ^2)*(l-(f q-κ*M/2))^2):ℂ) := by
      simp only [endpointWeightDot,endpointModulatedSourceDot,
        endpointDensityRawDot,Set.indicator_of_mem hq,endpointPhaseDot]
      have ha : (Real.exp (-(κ^2)*M/4-κ*l):ℂ)*
          (Real.exp (-(σ^2)*(l-f q)^2):ℂ) =
          (Real.exp (-κ*f q):ℂ)*
            (Real.exp (-(σ^2)*(l-(f q-κ*M/2))^2):ℂ) := by
        rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add]
        congr 2
        have he := endpointSquareCompletion_dot hM hs κ l (f q)
        linarith only [he]
      have hb : Complex.exp (-((κ:ℂ)+Complex.I*(Δ:ℂ))*(f q:ℂ)) =
          (Real.exp (-κ*f q):ℂ)*
             Complex.exp (-(Δ:ℂ)*Complex.I*(f q:ℂ)) := by
        rw [Complex.ofReal_exp,← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hb]
      calc
        _ = (σ:ℂ)*((Real.exp (-(κ^2)*M/4-κ*l):ℂ)*
              (Real.exp (-(σ^2)*(l-f q)^2):ℂ))*
              Complex.exp (-(Δ:ℂ)*Complex.I*(f q:ℂ)) := by ring
        _ = _ := by rw [ha]; ring
    simp_rw [hstep,integral_const_mul,integral_complex_ofReal]
    let J := ∫ l in Ioc (-(M/4)) (M/4), exp (-(σ^2)*(l-(f q-κ*M/2))^2)
    change ((σ:ℂ)*endpointDensityRawDot D f κ Δ q)*(J:ℂ) =
      (√π:ℂ)*(endpointDensityRawDot D f κ Δ q*((σ/√π*J:ℝ):ℂ))
    push_cast
    have hp : (√π:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr pi_pos).ne'
    field_simp [hp]
  · simp [endpointModulatedSourceDot,endpointWeightedMomentDot,endpointDensityRawDot,hq]

theorem endpointWeightedParts_point_dot {D : Set ℝ} {f : ℝ → ℝ}
    {σ M : ℝ} (hσ : 0<σ) (hM : 0<M) (hs : σ^2=1/M) (κ Δ q : ℝ) :
    (√π:ℂ)*endpointWeightedMomentDot D f κ Δ σ M q =
      endpointWeightedGDot D f κ M σ Δ (-(M/4)) q -
      endpointWeightedGDot D f κ M σ Δ (M/4) q -
      ((κ:ℂ)+Complex.I*(Δ:ℂ))*
        (∫ l in Ioc (-(M/4)) (M/4),endpointWeightedGDot D f κ M σ Δ l q) := by
  let G := fun l => endpointWeightedGDot D f κ M σ Δ l q
  let H := fun l => (endpointWeightDot κ M l:ℂ)*endpointModulatedSourceDot D f σ Δ l q
  let b := -((κ:ℂ)+Complex.I*(Δ:ℂ))
  have hg : Continuous G := continuous_iff_continuousAt.mpr fun l =>
    (endpointWeightedG_deriv_dot hσ κ M Δ l q).continuousAt
  have hh : Continuous H := by
    unfold H endpointWeightDot endpointModulatedSourceDot
    by_cases hq : q∈D
    · simp only [Set.indicator_of_mem hq]
      fun_prop
    · simp only [Set.indicator_of_notMem hq,mul_zero]
      exact continuous_const
  have hb : Continuous (fun l => b*G l) := continuous_const.mul hg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=-(M/4)) (b:=M/4)
    (f:=G) (f':=fun l => b*G l-H l)
    (fun l _ => endpointWeightedG_deriv_dot hσ κ M Δ l q)
    ((hb.sub hh).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hb.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith : -(M/4)≤M/4),
    intervalIntegral.integral_of_le (by linarith : -(M/4)≤M/4)] at h
  change b*(∫ l in Ioc (-(M/4)) (M/4),G l) -
    (∫ l in Ioc (-(M/4)) (M/4),H l) = G (M/4)-G (-(M/4)) at h
  rw [show (∫ l in Ioc (-(M/4)) (M/4),H l) =
      (√π:ℂ)*endpointWeightedMomentDot D f κ Δ σ M q from
    endpointWeightedSource_integral_dot hM hs κ Δ q] at h
  change _ = G (-(M/4))-G (M/4) - ((κ:ℂ)+Complex.I*(Δ:ℂ))*(∫ l in Ioc (-(M/4)) (M/4),G l)
  unfold b at h
  linear_combination -h

#print axioms endpointWeight_deriv_dot
#print axioms endpointWeight_bound_dot
#print axioms endpointWeightedG_deriv_dot
#print axioms endpointSquareCompletion_dot
#print axioms endpointWeightedSource_integral_dot
#print axioms endpointWeightedParts_point_dot
end Wigner.NegativeCorrection
