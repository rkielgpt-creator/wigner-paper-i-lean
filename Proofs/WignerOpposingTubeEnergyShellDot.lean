module
public import WignerOpposingTubeEnergyPolarMeasureDot
public import WignerOpposingTubeAngularStrongResolutionDot

@[expose] public section

/-! Exact physical shell restriction and radial wave norm. The scalar
energy interval is equipped with actual restricted Lebesgue measure,
not normalized by its length. The angular probability measure
contributes the factor π√u. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Metric
open scoped BigOperators ComplexInnerProductSpace ENNReal

def tubeEnergyShell (a b:ℝ):Set TubeE4 := {x| ‖x‖^2∈Icc a b}

theorem tubeEnergyShell_closed (a b:ℝ):IsClosed (tubeEnergyShell a b):=
  isClosed_Icc.preimage (continuous_norm.pow 2)

theorem tubeEnergyShell_compact {a b:ℝ} (hb:0≤b):IsCompact (tubeEnergyShell a b):=by
  apply (isCompact_closedBall (0:TubeE4) (Real.sqrt b)).of_isClosed_subset
    (tubeEnergyShell_closed a b)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  have h:‖x‖^2≤b:=hx.2
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  simpa [Real.sq_sqrt hb] using h

abbrev TubeEnergyInterval (a b:ℝ):=Icc a b

def tubeEnergyMeasure (a b:ℝ):Measure (TubeEnergyInterval a b):=
  (volume:Measure ℝ).comap Subtype.val

instance tubeEnergyMeasure_finite (a b:ℝ):IsFiniteMeasure (tubeEnergyMeasure a b):=by
  constructor
  unfold tubeEnergyMeasure
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply]
  rw [image_univ,Subtype.range_val]
  exact measure_Icc_lt_top

/-- Shell energy change for an arbitrary Bochner integrable restriction.
The positive lower endpoint is the high/intermediate equal-energy
region in the original proof. -/
theorem tube_shell_energy_integral {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b:ℝ} (ha:0<a) (f:TubeE4→F) (hf:IntegrableOn f (tubeEnergyShell a b)):
    (∫ x in tubeEnergyShell a b,f x)=
      ∫ ω:TubeSphere,∫ u:TubeEnergyInterval a b,
        (Real.pi^2*(u:ℝ)) • f (Real.sqrt (u:ℝ) • (ω:TubeE4))
        ∂tubeEnergyMeasure a b ∂tubeSphereProb:=by
  let S:=tubeEnergyShell a b
  have hS:MeasurableSet S:=(tubeEnergyShell_closed a b).measurableSet
  have hFi:Integrable (S.indicator f):=hf.integrable_indicator hS
  rw [←integral_indicator hS,tubeE4_energy_polar_integral _ hFi]
  apply integral_congr_ae
  filter_upwards with ω
  let g:=fun u:ℝ=>(Real.pi^2*u) • f (Real.sqrt u • (ω:TubeE4))
  have hnorm:‖(ω:TubeE4)‖=1:=mem_sphere_zero_iff_norm.mp ω.property
  have he (u:ℝ) (hu:u∈Ioi 0):
      ‖Real.sqrt u • (ω:TubeE4)‖^2=u:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hnorm,mul_one,
      Real.sq_sqrt (mem_Ioi.mp hu).le]
  have hfun:(∫ u in Ioi (0:ℝ),(Real.pi^2*u) • (S.indicator f) (Real.sqrt u • (ω:TubeE4)))=
      ∫ u in Ioi (0:ℝ),(Icc a b).indicator g u:=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hm:(Real.sqrt u • (ω:TubeE4))∈S ↔ u∈Icc a b:=by
      change ‖Real.sqrt u • (ω:TubeE4)‖^2∈Icc a b ↔ _
      rw [he u hu]
    by_cases hr:u∈Icc a b
    · simp [g,hr,hm.mpr hr]
    · simp [g,hr,show (Real.sqrt u • (ω:TubeE4))∉S from fun h=>hr (hm.mp h)]
  rw [hfun,setIntegral_indicator measurableSet_Icc]
  have hInt:Ioi (0:ℝ)∩Icc a b=Icc a b:=by
    apply inter_eq_right.mpr
    intro u hu
    exact ha.trans_le hu.1
  rw [hInt]
  exact (integral_subtype_comap measurableSet_Icc g).symm

def tubeEnergyWaveCM {a b:ℝ} (f:TubeE4→ℂ) (hf:Continuous f):
    C(TubeEnergyInterval a b×TubeSphere,ℂ):=
  ⟨fun p=>((Real.pi*Real.sqrt (p.1:ℝ):ℝ):ℂ)*
      f (Real.sqrt (p.1:ℝ) • (p.2:TubeE4)),by fun_prop⟩

def tubeEnergyAngularWave {a b:ℝ} (f:TubeE4→ℂ) (hf:Continuous f):
    C(TubeEnergyInterval a b,TubeAngularL2):=
  ⟨fun u=>ContinuousMap.toLp 2 tubeSphereProb ℂ ((tubeEnergyWaveCM f hf).curry u),
    (ContinuousMap.toLp 2 tubeSphereProb ℂ).continuous.comp (tubeEnergyWaveCM f hf).curry.continuous⟩

/-- Actual equality of the original shell norm square and the radial
Hilbert-slice norm square. Both radial and angular measures are the
ones used in the physical formula (6.6). -/
theorem tubeEnergyAngularWave_norm_sq {a b:ℝ} (ha:0<a)
    (f:TubeE4→ℂ) (hf:Continuous f)
    (hfi:IntegrableOn (fun x=>‖f x‖^2) (tubeEnergyShell a b)):
    (∫ x in tubeEnergyShell a b,‖f x‖^2)=
      ∫ u:TubeEnergyInterval a b,‖tubeEnergyAngularWave f hf u‖^2 ∂tubeEnergyMeasure a b := by
  let E:=TubeEnergyInterval a b
  let G:=tubeEnergyWaveCM (a:=a) (b:=b) f hf
  rw [tube_shell_energy_integral ha _ hfi]
  have he(u:E)(ω:TubeSphere):
      Real.pi^2*(u:ℝ)*‖f (Real.sqrt (u:ℝ) • (ω:TubeE4))‖^2=‖G (u,ω)‖^2:=by
    have hu:0≤(u:ℝ):=ha.le.trans u.property.1
    change _=‖((Real.pi*Real.sqrt (u:ℝ):ℝ):ℂ)*f (Real.sqrt (u:ℝ) • (ω:TubeE4))‖^2
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hu]
  simp_rw [smul_eq_mul,he]
  have hG:Integrable (fun p:E×TubeSphere=>‖G p‖^2)
      ((tubeEnergyMeasure a b).prod tubeSphereProb):=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [←integral_integral_swap (f:=fun u ω=>‖G (u,ω)‖^2) hG]
  apply integral_congr_ae
  filter_upwards with u
  exact (tubeContinuous_toLp_norm_sq (G.curry u)).symm

#print axioms tubeEnergyShell_compact
#print axioms tubeEnergyMeasure_finite
#print axioms tube_shell_energy_integral
#print axioms tubeEnergyAngularWave_norm_sq
end Wigner.Opposing.Tube
