module
public import WignerOpposingSeparatedFiniteOperatorDensityDot

@[expose] public section

/-! The actual bounded operator on radial L², with its literal
kernel given by the integrated physical band. A crude finite-box
bound constructs the map; the sharp unequal-energy norm is obtained
only by the IBP/Fourier/Plancherel estimate on dense interior tests. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Wigner.PaperOneTrapasso Set Real Complex MeasureTheory SchwartzMap
open scoped SchwartzMap ComplexConjugate

def separatedBandParameterMeasureDot (G l u : ℝ) : Measure (ℝ×ℝ×ℝ) :=
  (volume.restrict (Icc 0 (2*Real.pi))).prod
    ((volume.restrict (Ioc (-G) G)).prod (volume.restrict (Icc l u)))

def separatedBandKernelBodyDot (B H : SeparatedAmplitudeChartDot→ℂ)
    (b q R η k n : ℝ) (t : ℝ×ℝ×ℝ) (p : ℝ×ℝ) : ℂ :=
  let w : ℝ×ℝ×ℝ := (t.2.2,p.2,p.1)
  let P := separatedPhysicalEnergyPointDot q R η k t.2.1 t.1 w
  B P*Complex.exp (((q^2:ℝ):ℂ)*H P)*
    Flandrin.OpposingCutoff.wave (separatedPhysicalEnergyPhaseDot b q R η n t.1 t.2.1 w)

theorem separatedBandKernelBody_measurable_dot {B H : SeparatedAmplitudeChartDot→ℂ}
    (hB : Continuous B) (hH : Continuous H) (b q R η k n : ℝ) :
    Measurable (fun tp : (ℝ×ℝ×ℝ)×(ℝ×ℝ) =>
      separatedBandKernelBodyDot B H b q R η k n tp.1 tp.2) := by
  let P (tp : (ℝ×ℝ×ℝ)×(ℝ×ℝ)) := separatedPhysicalEnergyPointDot q R η k
    tp.1.2.1 tp.1.1 (tp.1.2.2,tp.2.2,tp.2.1)
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [P,separatedPhysicalEnergyPointDot,separatedPhysicalChartPointDot] <;> fun_prop
  have hPh : Measurable (fun tp : (ℝ×ℝ×ℝ)×(ℝ×ℝ) =>
      separatedPhysicalEnergyPhaseDot b q R η n tp.1.1 tp.1.2.1 (tp.1.2.2,tp.2.2,tp.2.1)) := by
    unfold separatedPhysicalEnergyPhaseDot separatedRootPhaseDot angularPhaseInGamma
      angularT
    fun_prop
  exact ((hB.comp hP).measurable.mul ((continuous_const.mul (hH.comp hP)).cexp).measurable).mul
    (Flandrin.OpposingCutoff.wave_continuous.measurable.comp hPh)

theorem separatedBandKernelBody_bounded_dot {B H : SeparatedAmplitudeChartDot→ℂ}
    (hB : Continuous B) (hH : Continuous H) (b q R η k n : ℝ)
    {K : Set SeparatedAmplitudeChartDot} (hK : IsCompact K) (h0 : ∀ p∉K,B p=0) :
    ∃ M : ℝ,0≤M ∧ ∀ t p,‖separatedBandKernelBodyDot B H b q R η k n t p‖≤M := by
  let F (p : SeparatedAmplitudeChartDot) := ‖B p*Complex.exp (((q^2:ℝ):ℂ)*H p)‖
  have hF : Continuous F := (hB.mul (continuous_const.mul hH).cexp).norm
  obtain ⟨M,hM⟩ := hK.bddAbove_image hF.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro t p
  let w : ℝ×ℝ×ℝ := (t.2.2,p.2,p.1)
  let P := separatedPhysicalEnergyPointDot q R η k t.2.1 t.1 w
  by_cases hp : P∈K
  · have h := (hM (mem_image_of_mem F hp)).trans (le_max_left M 0)
    unfold separatedBandKernelBodyDot
    rw [norm_mul,show ‖Flandrin.OpposingCutoff.wave
        (separatedPhysicalEnergyPhaseDot b q R η n t.1 t.2.1 w)‖=1 from
      Complex.norm_exp_ofReal_mul_I _,mul_one]
    exact h
  · simp [separatedBandKernelBodyDot,P,w,h0 _ hp]

def separatedBandKernelDot (B H : SeparatedAmplitudeChartDot→ℂ)
    (high : Bool) (b q R η k n G l u W : ℝ) (j : ℕ) (p : ℝ×ℝ) : ℂ :=
  (separatedEnergyIntervalDot W ×ˢ separatedEnergyIntervalDot W).indicator
    (fun p => ((((R*q)*separatedBandWeightDot high q j:ℝ):ℂ))*
      ∫ t,separatedBandKernelBodyDot B H b q R η k n t p
        ∂separatedBandParameterMeasureDot G l u) p

theorem separatedBandKernel_measurable_dot {B H : SeparatedAmplitudeChartDot→ℂ}
    (hB : Continuous B) (hH : Continuous H) (high : Bool) (b q R η k n G l u W : ℝ) (j : ℕ) :
    Measurable (separatedBandKernelDot B H high b q R η k n G l u W j) := by
  let : SFinite (separatedBandParameterMeasureDot G l u) := by
    unfold separatedBandParameterMeasureDot
    infer_instance
  have h := separatedBandKernelBody_measurable_dot hB hH b q R η k n
  have h' : Measurable (fun p : ℝ×ℝ => ∫ t,separatedBandKernelBodyDot B H b q R η k n t p
      ∂separatedBandParameterMeasureDot G l u) :=
    h.stronglyMeasurable.integral_prod_left'.measurable
  exact (measurable_const.mul h').indicator (measurableSet_Ioo.prod measurableSet_Ioo)

theorem separatedBandKernel_bounded_dot {B H : SeparatedAmplitudeChartDot→ℂ}
    (hB : Continuous B) (hH : Continuous H) (high : Bool) (b q R η k n G l u W : ℝ) (j : ℕ)
    {K : Set SeparatedAmplitudeChartDot} (hK : IsCompact K) (h0 : ∀ p∉K,B p=0) :
    ∃ M : ℝ,0≤M ∧ ∀ p,‖separatedBandKernelDot B H high b q R η k n G l u W j p‖≤M := by
  obtain ⟨M,hM,hCap⟩ := separatedBandKernelBody_bounded_dot hB hH b q R η k n hK h0
  let ν := separatedBandParameterMeasureDot G l u
  let : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) (2*Real.pi))) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioc (-G) G)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Icc l u)) := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  let : IsFiniteMeasure ν := by unfold ν separatedBandParameterMeasureDot; infer_instance
  let c := ((((R*q)*separatedBandWeightDot high q j:ℝ):ℂ))
  refine ⟨‖c‖*M*ν.real univ,by positivity,?_⟩
  intro p
  by_cases hp : p∈separatedEnergyIntervalDot W ×ˢ separatedEnergyIntervalDot W
  · rw [separatedBandKernelDot,Set.indicator_of_mem hp,norm_mul]
    calc
      _ ≤ ‖c‖*(M*ν.real univ) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun t=>hCap t p))) (norm_nonneg _)
      _ = _ := by ring
  · simp [separatedBandKernelDot,Set.indicator_of_notMem hp,show 0≤‖c‖*M*ν.real univ by positivity]

/-- This is the actual finite-kernel data in output/input order
(V,U), with no additional assumption on its norm. -/
def separatedBandFiniteKernelDot {B H : SeparatedAmplitudeChartDot→ℂ}
    (hB : Continuous B) (hH : Continuous H) (high : Bool) (b q R η k n G l u W : ℝ) (j : ℕ)
    {K : Set SeparatedAmplitudeChartDot} (hK : IsCompact K) (h0 : ∀ p∉K,B p=0) :
    FiniteRectKernelDot where
  K := separatedBandKernelDot B H high b q R η k n G l u W j
  output := separatedEnergyIntervalDot W
  input := separatedEnergyIntervalDot W
  outputMeasurable := measurableSet_Ioo
  inputMeasurable := measurableSet_Ioo
  outputFinite := measure_Ioo_lt_top.ne
  inputFinite := measure_Ioo_lt_top.ne
  measurable := separatedBandKernel_measurable_dot hB hH high b q R η k n G l u W j
  M := (separatedBandKernel_bounded_dot hB hH high b q R η k n G l u W j hK h0).choose
  Mnonneg := (separatedBandKernel_bounded_dot hB hH high b q R η k n G l u W j hK h0).choose_spec.1
  cap := (separatedBandKernel_bounded_dot hB hH high b q R η k n G l u W j hK h0).choose_spec.2
  support := fun p hp => by
    apply Set.indicator_of_notMem
    change ¬(p.1∈separatedEnergyIntervalDot W ∧ p.2∈separatedEnergyIntervalDot W)
    exact not_and_or.mpr hp

/-- Explicit compactly supported conjugate Schwartz function. The
radial Fourier proof uses bilinear tests; the operator uses the
ordinary Hermitian pairing with the conjugate output test. -/
def separatedConjugateSchwartzDot (f : 𝓢(ℝ,ℂ)) (h : HasCompactSupport (f:ℝ→ℂ)) : 𝓢(ℝ,ℂ) :=
  (show HasCompactSupport (fun x=>conj (f x)) from by
    exact h.comp_left (map_zero _)).toSchwartzMap
    (Complex.conjCLE.contDiff.comp f.smooth')

theorem separatedConjugateSchwartz_support_dot (f : 𝓢(ℝ,ℂ)) (h : HasCompactSupport (f:ℝ→ℂ)) :
    HasCompactSupport (separatedConjugateSchwartzDot f h:ℝ→ℂ) ∧
      tsupport (separatedConjugateSchwartzDot f h:ℝ→ℂ)=tsupport (f:ℝ→ℂ) := by
  have heq : Function.support (separatedConjugateSchwartzDot f h:ℝ→ℂ) = Function.support (f:ℝ→ℂ) := by
    ext x
    change (conj (f x)≠0)↔f x≠0
    simp
  have ht : tsupport (separatedConjugateSchwartzDot f h:ℝ→ℂ)=tsupport (f:ℝ→ℂ) :=
    congrArg closure heq
  refine ⟨?_,ht⟩
  change IsCompact (tsupport (separatedConjugateSchwartzDot f h:ℝ→ℂ))
  rw [ht]
  exact h

#print axioms separatedBandKernelBody_measurable_dot
#print axioms separatedBandKernelBody_bounded_dot
#print axioms separatedBandKernel_measurable_dot
#print axioms separatedBandKernel_bounded_dot
#print axioms separatedConjugateSchwartz_support_dot

end Wigner.Opposing.Tube
