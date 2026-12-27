module
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Tactic.GCongr

@[expose] public section


/-! Actual bounded continuous-kernel L² operators on a compact
probability space, including the exact kernel-composition theorem.
Columns are Bochner-integrated as continuous functions, so the
operator has an actual continuous integral representative. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace Wigner.Opposing.Tube
open MeasureTheory
open scoped ENNReal NNReal

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
variable (μ : Measure S) [IsProbabilityMeasure μ]

abbrev Kernel (S : Type*) [TopologicalSpace S] := C(S × S, ℂ)
abbrev AngularL2 := Lp ℂ 2 μ

theorem probability_L2_integral_norm (f : AngularL2 μ) :
    (∫ y, ‖f y‖ ∂μ)≤‖f‖ := by
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ←eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞)≤2))

theorem kernelColumn_norm (K : Kernel S) (y : S) : ‖K.curry y‖≤‖K‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  exact ContinuousMap.norm_coe_le_norm K (y,x)

theorem kernelIntegrand_integrable (K : Kernel S) (f : AngularL2 μ) :
    Integrable (fun y => f y • K.curry y) μ := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  apply ((hf.norm).mul_const ‖K‖).mono'
    ((Lp.aestronglyMeasurable f).smul K.curry.continuous.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun y => by
    change ‖f y • K.curry y‖≤‖f y‖*‖K‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (kernelColumn_norm K y) (norm_nonneg _))

def kernelToC (K : Kernel S) (f : AngularL2 μ) : C(S,ℂ) :=
  ∫ y, f y • K.curry y ∂μ

theorem kernelToC_bound (K : Kernel S) (f : AngularL2 μ) :
    ‖kernelToC μ K f‖≤‖K‖*‖f‖ := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  calc
    _ ≤ ∫ y, ‖f y‖*‖K‖ ∂μ := norm_integral_le_of_norm_le
      ((hf.norm).mul_const _) (Filter.Eventually.of_forall (fun y => by
        change ‖f y • K.curry y‖≤‖f y‖*‖K‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (kernelColumn_norm K y) (norm_nonneg _)))
    _ = (∫ y,‖f y‖ ∂μ)*‖K‖ := integral_mul_const _ _
    _ ≤ ‖f‖*‖K‖ := mul_le_mul_of_nonneg_right (probability_L2_integral_norm μ f) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem kernelToC_apply (K : Kernel S) (f : AngularL2 μ) (x : S) :
    kernelToC μ K f x=∫ y, f y*K (y,x) ∂μ := by
  unfold kernelToC
  have h := (ContinuousMap.evalCLM ℂ x).integral_comp_comm
    (kernelIntegrand_integrable μ K f)
  simpa [ContinuousMap.evalCLM_apply,smul_eq_mul] using h.symm

def kernelToCCLM (K : Kernel S) : AngularL2 μ →L[ℂ] C(S,ℂ) :=
  ({ toFun := kernelToC μ K
     map_add' := fun f g => by
       unfold kernelToC
       rw [←integral_add (kernelIntegrand_integrable μ K f) (kernelIntegrand_integrable μ K g)]
       apply integral_congr_ae
       filter_upwards [Lp.coeFn_add f g] with y hy
       rw [hy]
       exact add_smul _ _ _
     map_smul' := fun c f => by
       unfold kernelToC
       rw [←integral_smul]
       apply integral_congr_ae
       filter_upwards [Lp.coeFn_smul c f] with y hy
       rw [hy]
       exact mul_smul _ _ _ } : AngularL2 μ →ₗ[ℂ] C(S,ℂ)).mkContinuous ‖K‖
    (kernelToC_bound μ K)

def angularKernelOp (K : Kernel S) : AngularL2 μ→L[ℂ]AngularL2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp (kernelToCCLM μ K)

theorem angularKernelOp_apply (K : Kernel S) (f : AngularL2 μ) :
    angularKernelOp μ K f=ContinuousMap.toLp 2 μ ℂ (kernelToC μ K f) := rfl

theorem angularKernelOp_norm (K : Kernel S) : ‖angularKernelOp μ K‖≤‖K‖ := by
  have hto : ‖(ContinuousMap.toLp 2 μ ℂ : C(S,ℂ)→L[ℂ]AngularL2 μ)‖≤1 := by
    simpa [measureUnivNNReal,measure_univ] using
      (ContinuousMap.toLp_norm_le (E:=ℂ) (p:=2) (𝕜:=ℂ) μ)
  have hk : ‖kernelToCCLM μ K‖≤‖K‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (kernelToC_bound μ K)
  calc
    _ ≤ ‖(ContinuousMap.toLp 2 μ ℂ : C(S,ℂ)→L[ℂ]AngularL2 μ)‖*‖kernelToCCLM μ K‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*‖K‖ := mul_le_mul hto hk (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem angularKernelOp_ae (K : Kernel S) (f : AngularL2 μ) :
    angularKernelOp μ K f=ᵐ[μ] fun x => ∫ y, f y*K (y,x) ∂μ := by
  rw [angularKernelOp_apply]
  exact (ContinuousMap.coeFn_toLp μ (kernelToC μ K f)).trans
    (Filter.Eventually.of_forall (kernelToC_apply μ K f))

theorem angularKernelOp_add (K L : Kernel S) :
    angularKernelOp μ (K+L)=angularKernelOp μ K+angularKernelOp μ L := by
  apply ContinuousLinearMap.ext
  intro f
  change angularKernelOp μ (K+L) f=angularKernelOp μ K f+angularKernelOp μ L f
  simp only [angularKernelOp_apply,←map_add]
  apply congrArg (ContinuousMap.toLp 2 μ ℂ)
  unfold kernelToC
  rw [←integral_add (kernelIntegrand_integrable μ K f) (kernelIntegrand_integrable μ L f)]
  apply integral_congr_ae
  filter_upwards with y
  ext x
  simp [smul_add]

theorem angularKernelOp_smul (a : ℂ) (K : Kernel S) :
    angularKernelOp μ (a • K)=a • angularKernelOp μ K := by
  apply ContinuousLinearMap.ext
  intro f
  change angularKernelOp μ (a • K) f=a • angularKernelOp μ K f
  simp only [angularKernelOp_apply,←map_smul]
  apply congrArg (ContinuousMap.toLp 2 μ ℂ)
  unfold kernelToC
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  ext x
  simp [smul_smul,mul_comm]

theorem angularKernelOp_zero : angularKernelOp μ (0:Kernel S)=0 := by
  ext f : 1
  rw [angularKernelOp_apply]
  have he : kernelToC μ (0:Kernel S) f=0 := by
    ext x
    rw [kernelToC_apply]
    simp
  simp [he]

/-- The exact actual continuous kernel operator product, with the
order of input/output variables retained. -/
theorem angularKernelOp_comp (K L H : Kernel S)
    (hc : ∀ y x : S, (∫ z,L (y,z)*K (z,x) ∂μ)=H (y,x)) :
    (angularKernelOp μ K).comp (angularKernelOp μ L)=angularKernelOp μ H := by
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply,angularKernelOp_apply]
  congr 1
  ext x
  rw [kernelToC_apply,kernelToC_apply]
  have hiF : Integrable (fun p : S×S => f p.2*L (p.2,p.1)*K (p.1,x)) (μ.prod μ) := by
    have hf := (Lp.memLp f).integrable (by norm_num)
    have hbase : Integrable (fun p : S×S => (‖L‖*‖K‖)*‖f p.2‖) (μ.prod μ) :=
      (integrable_const (μ:=μ) (‖L‖*‖K‖)).mul_prod hf.norm
    apply hbase.mono'
    · exact ((Lp.aestronglyMeasurable f).comp_snd.mul
        (L.continuous.comp continuous_swap).aestronglyMeasurable).mul
        (K.continuous.comp (continuous_fst.prodMk continuous_const)).aestronglyMeasurable
    · filter_upwards with p
      simp only [norm_mul]
      calc
        ‖f p.2‖*‖L (p.2,p.1)‖*‖K (p.1,x)‖≤
            ‖f p.2‖*‖L‖*‖K‖ := by
          gcongr <;> apply ContinuousMap.norm_coe_le_norm
        _ = (‖L‖*‖K‖)*‖f p.2‖ := by ring
  calc
    (∫ z,(ContinuousMap.toLp 2 μ ℂ (kernelToC μ L f)) z*K (z,x) ∂μ)=
        ∫ z,kernelToC μ L f z*K (z,x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (kernelToC μ L f)] with z hz
      change (ContinuousMap.toLp 2 μ ℂ (kernelToC μ L f) : Lp ℂ 2 μ) z=kernelToC μ L f z at hz
      exact congrArg (fun a:ℂ=>a*K (z,x)) hz
    _ = ∫ z,∫ y,f y*L (y,z)*K (z,x) ∂μ ∂μ := by
      congr 1
      funext z
      rw [kernelToC_apply,integral_mul_const]
    _ = ∫ y,∫ z,f y*L (y,z)*K (z,x) ∂μ ∂μ :=
      integral_integral_swap hiF
    _ = ∫ y,f y*H (y,x) ∂μ := by
      congr 1
      funext y
      simp_rw [mul_assoc,integral_const_mul,hc]

#print axioms angularKernelOp_norm
#print axioms angularKernelOp_comp

end Wigner.Opposing.Tube
