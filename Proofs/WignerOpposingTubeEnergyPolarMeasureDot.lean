module
public import WignerOpposingTubeAngularRadialNormalizationDot

@[expose] public section

noncomputable section
namespace Wigner.Opposing.Tube
open Real Complex MeasureTheory Set
open scoped BigOperators ComplexInnerProductSpace ENNReal

/-- Actual polar change of variables for every integrable vector-valued
physical function, using the checked normalized sphere measure. -/
theorem tubeE4_energy_polar_integral {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:TubeE4→F) (hf:Integrable f) :
    (∫ x:TubeE4,f x) =
      ∫ ω:TubeSphere,(∫ u:ℝ in Ioi (0:ℝ),(Real.pi^2*u) • f (Real.sqrt u • (ω:TubeE4)))
        ∂tubeSphereProb := by
  let P:=homeomorphUnitSphereProd TubeE4
  let J:=Measure.volumeIoiPow 3
  let G:TubeSphere×Ioi (0:ℝ)→F:=fun p=>f ((P.symm p:({0}ᶜ:Set TubeE4)):TubeE4)
  have hm:MeasurePreserving P ((volume:Measure TubeE4).comap Subtype.val)
      (tubeSphereArea.prod J):=by
    simpa [P,J,tubeSphereArea,tubeE4_finrank] using
      (volume:Measure TubeE4).measurePreserving_homeomorphUnitSphereProd
  have hfsub:Integrable (fun x:({0}ᶜ:Set TubeE4)=>f (x:TubeE4))
      ((volume:Measure TubeE4).comap Subtype.val):=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:TubeE4)).compl).mp hf.integrableOn
  have hG:Integrable G (tubeSphereArea.prod J):=by
    apply (hm.integrable_comp_emb (Homeomorph.measurableEmbedding P)).mp
    simpa [G,Function.comp_def] using hfsub
  have hp (p:TubeSphere×Ioi (0:ℝ)):G p=f ((p.2:ℝ) • (p.1:TubeE4)):=by
    simp [G,P]
  have hr (ω:TubeSphere):
      (∫ r:Ioi (0:ℝ),f ((r:ℝ) • (ω:TubeE4)) ∂J)=
        (1/2:ℝ) • (∫ u in Ioi (0:ℝ),u • f (Real.sqrt u • (ω:TubeE4))) := by
    let g:=fun u:ℝ=>f (Real.sqrt u • (ω:TubeE4))
    have hj:=radial_energy_jacobian g
    have he:(∫ r:Ioi (0:ℝ),f ((r:ℝ) • (ω:TubeE4)) ∂J)=
      ∫ r in Ioi (0:ℝ),r^3 • g (r^2):=by
      simp only [J,Measure.volumeIoiPow,ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const _).real_toNNReal),
        integral_subtype_comap measurableSet_Ioi (fun r:ℝ => (r^3).toNNReal • f (r • (ω:TubeE4)))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr0:0≤r:=(mem_Ioi.mp hr).le
      change (r^3).toNNReal • f (r • (ω:TubeE4)) = r^3 • g (r^2)
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr0 3)]
      simp [g,Real.sqrt_sq hr0]
    rw [he,hj]
  calc
    (∫ x:TubeE4,f x)=∫ x:({0}ᶜ:Set TubeE4),f (x:TubeE4)
        ∂((volume:Measure TubeE4).comap Subtype.val):=by
      rw [integral_subtype_comap (measurableSet_singleton (0:TubeE4)).compl,
        restrict_compl_singleton]
    _ = ∫ p,G p ∂tubeSphereArea.prod J:=by
      simpa [G,Function.comp_def] using
        hm.integral_comp (Homeomorph.measurableEmbedding P) G
    _ = ∫ ω:TubeSphere,∫ r:Ioi (0:ℝ),G (ω,r) ∂J ∂tubeSphereArea:=
      integral_prod G hG
    _ = ∫ ω:TubeSphere,(1/2:ℝ) • (∫ u in Ioi (0:ℝ),u • f (Real.sqrt u • (ω:TubeE4)))
        ∂tubeSphereArea:=by simp_rw [hp,hr]
    _ = ∫ ω:TubeSphere,(∫ u:ℝ in Ioi (0:ℝ),(Real.pi^2*u) • f (Real.sqrt u • (ω:TubeE4)))
          ∂tubeSphereProb:=by
      rw [sphere_area_probability_measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
      simp_rw [←integral_smul,smul_smul]
      simp_rw [show ∀u:ℝ,2*Real.pi^2*(1/2*u)=Real.pi^2*u by intro u; ring]

/-- Exact norm-square identity for polar energy representation of an
actual square-integrable wavefunction. No formal unitary factor is
presupposed; the factor π√u is obtained from the measure change. -/
theorem tubeE4_energy_wave_norm_sq (f:TubeE4→ℂ)
    (hf:Integrable (fun x=>‖f x‖^2)):
    (∫ x,‖f x‖^2)=
      ∫ ω:TubeSphere,(∫ u:ℝ in Ioi (0:ℝ),
        ‖((Real.pi*Real.sqrt u:ℝ):ℂ)*f (Real.sqrt u • (ω:TubeE4))‖^2) ∂tubeSphereProb:=by
  rw [tubeE4_energy_polar_integral _ hf]
  apply integral_congr_ae
  filter_upwards with ω
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu0:0≤u:=(mem_Ioi.mp hu).le
  change (Real.pi^2*u) • ‖f (Real.sqrt u • (ω:TubeE4))‖^2 =
    ‖((Real.pi*Real.sqrt u:ℝ):ℂ)*f (Real.sqrt u • (ω:TubeE4))‖^2
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hu0,
    smul_eq_mul]

#print axioms tubeE4_energy_polar_integral
#print axioms tubeE4_energy_wave_norm_sq
end Wigner.Opposing.Tube
