module
public import WignerOpposingSeparatedActualBandKernelDot

@[expose] public section

/-! Actual finite-measure Fubini converting the radial operator
pairing to the energy test integral in the manuscript's order.
The entire integrand is absolutely integrable on the finite boxes,
but the oscillatory estimate is applied only after this equality. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Wigner.PaperOneTrapasso Set Real Complex MeasureTheory SchwartzMap
open scoped SchwartzMap ComplexConjugate

theorem separatedFiniteMeasure_integrable_of_bound_dot {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F : α→ℂ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ x,‖F x‖≤M) :
    Integrable F μ := (integrable_const M).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hM)

/-- The exact reordering of finite theta, g, z, U, V integrations.
The kernel's ordered energy pair is (V,U), and the radial theorem
uses (U,V). No Jacobian is introduced by exchanging product factors. -/
theorem separatedFiniteBand_fubini_dot
    (μθ μg μz μe : Measure ℝ)
    [IsFiniteMeasure μθ] [IsFiniteMeasure μg] [IsFiniteMeasure μz] [IsFiniteMeasure μe]
    (F : (ℝ×ℝ×ℝ)→(ℝ×ℝ)→ℂ)
    (hF : Measurable (Function.uncurry F)) {M : ℝ} (hM : ∀ t p,‖F t p‖≤M) :
    (∫ p,∫ t,F t p ∂μθ.prod (μg.prod μz) ∂μe.prod μe) =
      ∫ θ,∫ g,∫ w,F (θ,g,w.1) (w.2.2,w.2.1)
        ∂μz.prod (μe.prod μe) ∂μg ∂μθ := by
  let ν := μθ.prod (μg.prod μz)
  let μ := μe.prod μe
  have hI : Integrable (Function.uncurry F) (ν.prod μ) :=
    separatedFiniteMeasure_integrable_of_bound_dot hF (fun x=>hM x.1 x.2)
  change (∫ p,∫ t,F t p ∂ν ∂μ) = _
  rw [←integral_integral_swap hI]
  have hIt : Integrable (fun t => ∫ p,F t p ∂μ) (μθ.prod (μg.prod μz)) :=
    hI.integral_prod_left
  change (∫ t,∫ p,F t p ∂μ ∂(μθ.prod (μg.prod μz))) = _
  rw [integral_prod _ hIt]
  apply integral_congr_ae
  filter_upwards with θ
  have hθp : Measurable (fun x : (ℝ×ℝ)×(ℝ×ℝ) => F (θ,x.1) x.2) :=
    hF.comp (by fun_prop : Measurable (fun x : (ℝ×ℝ)×(ℝ×ℝ) => ((θ,x.1),x.2)))
  have hθI : Integrable (fun x : (ℝ×ℝ)×(ℝ×ℝ) => F (θ,x.1) x.2)
      ((μg.prod μz).prod μ) :=
    separatedFiniteMeasure_integrable_of_bound_dot hθp (fun x=>hM (θ,x.1) x.2)
  have hθI' : Integrable (fun x : ℝ×ℝ => ∫ p,F (θ,x) p ∂μ) (μg.prod μz) :=
    hθI.integral_prod_left
  rw [integral_prod _ hθI']
  apply integral_congr_ae
  filter_upwards with g
  have hgM : Measurable (fun x : ℝ×(ℝ×ℝ) => F (θ,g,x.1) (x.2.2,x.2.1)) :=
    hF.comp (by fun_prop : Measurable (fun x : ℝ×(ℝ×ℝ) => ((θ,g,x.1),(x.2.2,x.2.1))))
  have hgI : Integrable (fun x : ℝ×(ℝ×ℝ) => F (θ,g,x.1) (x.2.2,x.2.1))
      (μz.prod μ) :=
    separatedFiniteMeasure_integrable_of_bound_dot hgM (fun x=>hM (θ,g,x.1) (x.2.2,x.2.1))
  rw [integral_prod _ hgI]
  apply integral_congr_ae
  filter_upwards with z
  exact (integral_prod_swap (fun p : ℝ×ℝ=>F (θ,g,z) p)).symm

theorem separatedSchwartz_pointwise_bounded_dot (f : 𝓢(ℝ,ℂ)) :
    ∃ M : ℝ,0≤M ∧ ∀ x,‖f x‖≤M := by
  obtain ⟨M,hM,h⟩ := f.decay 0 0
  exact ⟨M,hM.le,by simpa using h⟩

/-- The actual finite-kernel operator pair is exactly the normalized
physical band pairing from the proven g-IBP calculation. -/
theorem separatedBandKernel_pair_eq_dot {B H : SeparatedAmplitudeChartDot→ℂ}
    (hB : Continuous B) (hH : Continuous H) (high : Bool) (b q R η k n G l u W : ℝ) (j : ℕ)
    {K : Set SeparatedAmplitudeChartDot} (hK : IsCompact K) (h0 : ∀ p∉K,B p=0)
    (f v : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ→ℂ)) :
    schurPairDot volume volume (separatedBandKernelDot B H high b q R η k n G l u W j) f v =
      separatedPhysicalBandPairDot B H high b q R η k n G l u W j f (separatedConjugateSchwartzDot v hv) := by
  let S := separatedEnergyIntervalDot W
  let μe : Measure ℝ := volume.restrict S
  let μθ : Measure ℝ := volume.restrict (Icc 0 (2*Real.pi))
  let μg : Measure ℝ := volume.restrict (Ioc (-G) G)
  let μz : Measure ℝ := volume.restrict (Icc l u)
  let ν := μθ.prod (μg.prod μz)
  let c := ((((R*q)*separatedBandWeightDot high q j:ℝ):ℂ))
  let A := separatedBandKernelBodyDot B H b q R η k n
  let F (t : ℝ×ℝ×ℝ) (p : ℝ×ℝ) := A t p*(f p.2*conj (v p.1))
  let : IsFiniteMeasure μe := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μθ := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  let : IsFiniteMeasure μg := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let : IsFiniteMeasure μz := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hFM : Measurable (Function.uncurry F) :=
    (separatedBandKernelBody_measurable_dot hB hH b q R η k n).mul
      ((f.continuous.measurable.comp (by fun_prop)).mul
        (Complex.continuous_conj.measurable.comp (v.continuous.measurable.comp (by fun_prop))))
  obtain ⟨M,hM,hCap⟩ := separatedBandKernelBody_bounded_dot hB hH b q R η k n hK h0
  obtain ⟨Mf,hMf,hf⟩ := separatedSchwartz_pointwise_bounded_dot f
  obtain ⟨Mv,hMv,hv'⟩ := separatedSchwartz_pointwise_bounded_dot v
  have hBound (t : ℝ×ℝ×ℝ) (p : ℝ×ℝ) : ‖F t p‖≤M*(Mf*Mv) := by
    unfold F
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (hCap t p) (mul_le_mul (hf _) (hv' _) (norm_nonneg _) hMf)
      (by positivity) hM
  have hFub := separatedFiniteBand_fubini_dot μθ μg μz μe F hFM hBound
  unfold schurPairDot separatedPhysicalBandPairDot
  calc
    _ = ∫ p,(S ×ˢ S).indicator
        (fun p=>conj (v p.1)*(c*(∫ t,A t p ∂ν))*f p.2) p ∂(volume:Measure ℝ).prod volume := by
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p∈S ×ˢ S <;> simp [separatedBandKernelDot,S,c,A,ν,
        μθ,μg,μz,separatedBandParameterMeasureDot,Set.indicator_of_mem,Set.indicator_of_notMem,hp]
    _ = ∫ p,conj (v p.1)*(c*(∫ t,A t p ∂ν))*f p.2 ∂μe.prod μe := by
      rw [integral_indicator (show MeasurableSet (S ×ˢ S) from measurableSet_Ioo.prod measurableSet_Ioo)]
      unfold μe
      rw [Measure.prod_restrict]
    _ = c*(∫ p,∫ t,F t p ∂ν ∂μe.prod μe) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      unfold F
      rw [integral_mul_const]
      ring
    _ = _ := by
      rw [hFub]
      rfl

#print axioms separatedFiniteMeasure_integrable_of_bound_dot
#print axioms separatedFiniteBand_fubini_dot
#print axioms separatedSchwartz_pointwise_bounded_dot
#print axioms separatedBandKernel_pair_eq_dot

end Wigner.Opposing.Tube
