module
public import CauchyRepresentation
public import ShearClock

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Real Finset
noncomputable section
/-- Cauchy mixture on any integrable signed/complex weight. Nonnegativity will
  be used only after specializing the resulting transform to squeezed packets. -/
theorem cauchy_mix {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SigmaFinite μ] {a:ℝ} (ha:0<a)
  (T:Ω→ℝ) (hT:Measurable T) (W:Ω→ℂ) (hW:Integrable W μ) :
  (∫x,(Real.exp (-a*|T x|):ℂ)*W x ∂μ) =
  ∫v,(cauchyFreq a v:ℂ)*(∫x,Complex.exp (↑(2*Real.pi*(T x*v))*I)*W x ∂μ) := by
  let V (v:ℝ) (x:Ω) := Complex.exp (↑(2*Real.pi*(T x*v))*I)
  have hV (v:ℝ) (x:Ω) : ‖V v x‖=1 := by unfold V; rw [Complex.norm_exp];simp
  have hm : AEStronglyMeasurable (fun z:ℝ×Ω=> (cauchyFreq a z.1:ℂ)*V z.1 z.2*W z.2) (volume.prod μ) := by
    apply AEStronglyMeasurable.mul _ hW.aestronglyMeasurable.comp_snd
    apply Measurable.aestronglyMeasurable
    unfold cauchyFreq V;fun_prop
  have hi : Integrable (Function.uncurry fun v x=> (cauchyFreq a v:ℂ)*V v x*W x) (volume.prod μ) := by
    apply ((cauchyFreq_int ha).mul_prod hW.norm).mono' hm
    filter_upwards with z; simp only [Function.uncurry_apply_pair,norm_mul,hV,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cauchyFreq_pos ha z.1)] <;> rfl
  have he (x:Ω) : (Real.exp (-a*|T x|):ℂ)*W x =
      ∫v:ℝ,(cauchyFreq a v:ℂ)*V v x*W x := by
    rw [cauchy_representation ha,integral_mul_const]
    congr 1;apply integral_congr_ae;filter_upwards with v
    change _=(cauchyFreq a v:ℂ)*Complex.exp _;ring
  simp_rw [he]
  rw [←integral_integral_swap hi]
  apply integral_congr_ae;filter_upwards with v
  rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x;ring
#print axioms cauchy_mix
end
end Flandrin