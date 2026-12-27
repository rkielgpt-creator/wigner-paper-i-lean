module
public import WignerOpposingTubeKernelOpDot
public import WignerOpposingTubeZonalProjectionDot
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section


/-! True L² zonal projections, not merely scalar convolution:
actual continuous kernels yield bounded linear maps, self-adjoint
under conjugate symmetry, and satisfy the orthogonal idempotent
law on the full L² probability space. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

theorem angularKernelOp_inner_symm (K : C(S×S,ℂ))
    (hs : ∀ x y : S, conj (K (x,y))=K (y,x))
    (f g : AngularL2 μ) :
    ⟪angularKernelOp μ K f,g⟫_ℂ=⟪f,angularKernelOp μ K g⟫_ℂ := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hg := (Lp.memLp g).integrable (by norm_num)
  let A := fun p : S×S => g p.1*(conj (f p.2)*conj (K (p.2,p.1)))
  have hbase : Integrable (fun p : S×S => ‖g p.1‖*(‖f p.2‖*‖K‖))
      (μ.prod μ) := hg.norm.mul_prod (hf.norm.mul_const _)
  have hA : Integrable A (μ.prod μ) := by
    apply hbase.mono'
    · exact (Lp.aestronglyMeasurable g).comp_fst.mul
        ((((Complex.continuous_conj).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f).comp_snd)).mul
          ((Complex.continuous_conj.comp (K.continuous.comp continuous_swap)).aestronglyMeasurable))
    · exact Filter.Eventually.of_forall (fun p => by
        unfold A
        simp only [norm_mul,Complex.norm_conj]
        gcongr
        exact ContinuousMap.norm_coe_le_norm K _)
  rw [L2.inner_def,L2.inner_def]
  simp only [RCLike.inner_apply]
  calc
    (∫ x,g x*conj ((angularKernelOp μ K f) x) ∂μ)=
        ∫ x,g x*conj (∫ y,f y*K (y,x) ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [angularKernelOp_ae μ K f] with x hx
      simp [hx]
    _ = ∫ x,∫ y,A (x,y) ∂μ ∂μ := by
      congr 1
      funext x
      rw [←integral_conj,←integral_const_mul]
      simp [A]
    _ = ∫ y,∫ x,A (x,y) ∂μ ∂μ := integral_integral_swap hA
    _ = ∫ y,(∫ x,g x*K (x,y) ∂μ)*conj (f y) ∂μ := by
      congr 1
      funext y
      rw [←integral_mul_const]
      congr 1
      funext x
      unfold A
      rw [hs]
      ring
    _ = ∫ y,(angularKernelOp μ K g) y*conj (f y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [angularKernelOp_ae μ K g] with y hy
      simp [hy]

abbrev TubeAngularL2 := AngularL2 tubeSphereProb

def angularZonalKernel (n : ℕ) : C(TubeSphere×TubeSphere,ℂ) :=
  ⟨fun xy => (zonalProjectionKernel n xy.1 xy.2:ℂ),by
    unfold zonalProjectionKernel
    exact Complex.continuous_ofReal.comp (continuous_const.mul
      ((zonalU_continuous n).comp (continuous_inner.comp
        (continuous_subtype_val.comp continuous_fst |>.prodMk
          (continuous_subtype_val.comp continuous_snd)))))⟩

def angularZonalProj (n : ℕ) : TubeAngularL2→L[ℂ]TubeAngularL2 :=
  angularKernelOp tubeSphereProb (angularZonalKernel n)

theorem angularZonalProj_inner (n : ℕ) (f g : TubeAngularL2) :
    ⟪angularZonalProj n f,g⟫_ℂ=⟪f,angularZonalProj n g⟫_ℂ := by
  apply angularKernelOp_inner_symm
  intro x y
  change conj (zonalProjectionKernel n x y:ℂ)=(zonalProjectionKernel n y x:ℂ)
  rw [Complex.conj_ofReal,zonalProjectionKernel_symm]

theorem angularZonalProj_comp (m n : ℕ) :
    (angularZonalProj m).comp (angularZonalProj n)=
      if m=n then angularZonalProj n else 0 := by
  unfold angularZonalProj
  by_cases hm:m=n
  · subst m
    rw [if_pos rfl]
    apply angularKernelOp_comp
    intro y x
    change (∫ z,(zonalProjectionKernel n y z:ℂ)*(zonalProjectionKernel n z x:ℂ)
        ∂tubeSphereProb)=(zonalProjectionKernel n y x:ℂ)
    simp_rw [←Complex.ofReal_mul]
    rw [integral_complex_ofReal,zonalProjectionKernel_comp,if_pos rfl]
  · rw [if_neg hm,←angularKernelOp_zero tubeSphereProb]
    apply angularKernelOp_comp
    intro y x
    change (∫ z,(zonalProjectionKernel n y z:ℂ)*(zonalProjectionKernel m z x:ℂ)
        ∂tubeSphereProb)=0
    simp_rw [←Complex.ofReal_mul]
    rw [integral_complex_ofReal,zonalProjectionKernel_comp,if_neg (Ne.symm hm)]
    simp

theorem angularZonalProj_idempotent (n : ℕ) (f : TubeAngularL2) :
    angularZonalProj n (angularZonalProj n f)=angularZonalProj n f := by
  have h := congrArg (fun A : TubeAngularL2→L[ℂ]TubeAngularL2=>A f)
    (angularZonalProj_comp n n)
  simpa using h

theorem angularZonalProj_orthogonal {m n : ℕ} (hne:m≠n) (f g : TubeAngularL2) :
    ⟪angularZonalProj m f,angularZonalProj n g⟫_ℂ=0 := by
  rw [angularZonalProj_inner]
  have h := congrArg (fun A : TubeAngularL2→L[ℂ]TubeAngularL2=>A g)
    (angularZonalProj_comp m n)
  have hzero : angularZonalProj m (angularZonalProj n g)=0 := by simpa [hne] using h
  rw [hzero,inner_zero_right]

theorem angularZonalProj_inner_self (n : ℕ) (f : TubeAngularL2) :
    ⟪angularZonalProj n f, f⟫_ℂ=(‖angularZonalProj n f‖^2:ℂ) := by
  calc
    _ = ⟪angularZonalProj n (angularZonalProj n f),f⟫_ℂ := by rw [angularZonalProj_idempotent]
    _ = ⟪angularZonalProj n f,angularZonalProj n f⟫_ℂ := angularZonalProj_inner n _ _
    _ = _ := inner_self_eq_norm_sq_to_K _

def angularZonalColumn (n : ℕ) (x : TubeSphere) : TubeAngularL2 :=
  ContinuousMap.toLp 2 tubeSphereProb ℂ ((angularZonalKernel n).curry x)

theorem angularZonalColumn_fixed (n : ℕ) (x : TubeSphere) :
    angularZonalProj n (angularZonalColumn n x)=angularZonalColumn n x := by
  unfold angularZonalProj angularZonalColumn
  rw [angularKernelOp_apply]
  congr 1
  ext y
  rw [kernelToC_apply]
  have he : (∫ z,(ContinuousMap.toLp 2 tubeSphereProb ℂ ((angularZonalKernel n).curry x)) z*
      angularZonalKernel n (z,y) ∂tubeSphereProb)=
    ∫ z,(zonalProjectionKernel n x z:ℂ)*(zonalProjectionKernel n z y:ℂ) ∂tubeSphereProb := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) tubeSphereProb ((angularZonalKernel n).curry x)] with z hz
    rw [hz]
    rfl
  rw [he]
  simp_rw [←Complex.ofReal_mul]
  rw [integral_complex_ofReal,zonalProjectionKernel_comp,if_pos rfl]
  rfl

theorem angularZonalColumn_norm_sq (n : ℕ) (x : TubeSphere) :
    ‖angularZonalColumn n x‖^2=(n+1:ℝ)^2 := by
  have h : ⟪angularZonalColumn n x,angularZonalColumn n x⟫_ℂ=((n+1:ℝ)^2:ℂ) := by
    unfold angularZonalColumn
    rw [ContinuousMap.inner_toLp]
    change (∫ z,(zonalProjectionKernel n x z:ℂ)*conj (zonalProjectionKernel n x z:ℂ)
        ∂tubeSphereProb)=_
    simp_rw [Complex.conj_ofReal,←Complex.ofReal_mul]
    have he (z : TubeSphere) : zonalProjectionKernel n x z*zonalProjectionKernel n x z=
        zonalProjectionKernel n x z*zonalProjectionKernel n z x :=
      congrArg (fun a => zonalProjectionKernel n x z*a) (zonalProjectionKernel_symm n x z)
    simp_rw [he]
    rw [integral_complex_ofReal,zonalProjectionKernel_comp,if_pos rfl,zonalProjectionKernel_diag]
    push_cast <;> ring
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  calc
    ((‖angularZonalColumn n x‖^2:ℝ):ℂ)=((‖angularZonalColumn n x‖:ℝ):ℂ)^2 :=
      Complex.ofReal_pow _ _
    _=(((n+1:ℝ):ℂ))^2 := h
    _=(((n+1:ℝ)^2:ℝ):ℂ) := (Complex.ofReal_pow _ _).symm

theorem angularZonalColumn_nonzero (n : ℕ) (x : TubeSphere) :
    angularZonalColumn n x≠0 := by
  intro h
  have hh := angularZonalColumn_norm_sq n x
  rw [h,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at hh
  have hp : 0<(n+1:ℝ)^2 := by positivity
  linarith

#print axioms angularKernelOp_inner_symm
#print axioms angularZonalProj_comp
#print axioms angularZonalProj_orthogonal
#print axioms angularZonalColumn_fixed
#print axioms angularZonalColumn_nonzero

end Wigner.Opposing.Tube
