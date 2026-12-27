module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! S³ disk-marginal proof through homogeneous moments, rather than
unformalized angular harmonics or an assumed coordinate law. The
ambient space is the actual Euclidean four-space as L²(C×C). -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Wigner.Opposing.Tube

open MeasureTheory Metric Set Real WithLp
open scoped ENNReal NNReal

abbrev TubeE4 := WithLp 2 (ℂ × ℂ)

/-- Polar factorization for positive homogeneous degree k functions.
The actual Haar-to-sphere isometry and measure density provide the
radial Jacobian. This is useful for both Gaussian and ball moments. -/
theorem homogeneous_polar_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (k : ℕ) (f : E→ℝ) (g : ℝ→ℝ)
    (hHom : ∀ (r : ℝ), 0<r → ∀ x : E, f (r • x)=r^k*f x) :
    (∫ x, f x*g ‖x‖ ∂μ) =
      (∫ x : sphere (0:E) 1, f (x:E) ∂μ.toSphere) *
        (∫ r in Ioi (0:ℝ), r^(Module.finrank ℝ E-1+k)*g r) := by
  let P := homeomorphUnitSphereProd E
  let S := sphere (0:E) 1
  let J := Measure.volumeIoiPow (Module.finrank ℝ E-1)
  have hp (p : S×Ioi (0:ℝ)) :
      f ((P.symm p:E)) * g ‖(P.symm p:E)‖ =
        f (p.1:E)*((p.2:ℝ)^k*g p.2) := by
    rw [show ((P.symm p : ({0}ᶜ : Set E)):E)=(p.2:ℝ) • (p.1:E) by
      simp [P]]
    have hn : ‖(p.1:E)‖=1 := mem_sphere_zero_iff_norm.mp p.1.property
    rw [hHom _ p.2.property _,norm_smul,Real.norm_eq_abs,abs_of_pos p.2.property,hn,mul_one]
    ring
  calc
    (∫ x, f x*g ‖x‖ ∂μ)=
        ∫ x : ({0}ᶜ : Set E), f (x:E)*g ‖(x:E)‖ ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton (0:E)).compl (fun x:E=>f x*g ‖x‖),
        restrict_compl_singleton]
    _ = ∫ p : S×Ioi (0:ℝ), f ((P.symm p:E))*g ‖(P.symm p:E)‖ ∂μ.toSphere.prod J := by
      simpa [P,S,J] using μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) (fun p : S×Ioi (0:ℝ) =>
          f ((P.symm p:E))*g ‖(P.symm p:E)‖)
    _ = ∫ p : S×Ioi (0:ℝ), f (p.1:E)*((p.2:ℝ)^k*g p.2) ∂μ.toSphere.prod J := by
      exact integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = (∫ x : S, f (x:E) ∂μ.toSphere) *
        (∫ r : Ioi (0:ℝ), (r:ℝ)^k*g r ∂J) :=
      integral_prod_mul (μ:=μ.toSphere) (ν:=J) (fun x:S=>f (x:E)) (fun r:Ioi (0:ℝ)=>(r:ℝ)^k*g r)
    _ = _ := by
      congr 1
      unfold J Measure.volumeIoiPow
      simp only [ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (by fun_prop),
        integral_subtype_comap (measurableSet_Ioi (a:=(0:ℝ))) (fun r:ℝ => Real.toNNReal (r^(Module.finrank ℝ E-1)) • (r^k*g r))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change Real.toNNReal (r^(Module.finrank ℝ E-1)) • (r^k*g r)=r^(Module.finrank ℝ E-1+k)*g r
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hr).le _),smul_eq_mul,pow_add]
      ring

def gaussianRadialMoment (k : ℕ) : ℝ :=
  ∫ r in Ioi (0:ℝ), r^k*Real.exp (-r^2)

theorem gaussianRadialMoment_exact (k : ℕ) :
    gaussianRadialMoment k=(1/2)*Real.Gamma ((k+1:ℝ)/2) := by
  unfold gaussianRadialMoment
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p:=2) (q:=(k:ℝ)) (b:=1) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)
  simpa [Real.rpow_natCast] using h

theorem gaussianRadialMoment_pos (k : ℕ) : 0<gaussianRadialMoment k := by
  rw [gaussianRadialMoment_exact]
  positivity

theorem gaussianRadialMoment_step (k : ℕ) :
    gaussianRadialMoment (k+3)=((k+2:ℝ)/2)*gaussianRadialMoment (k+1) := by
  rw [gaussianRadialMoment_exact,gaussianRadialMoment_exact]
  push_cast
  rw [show ((k:ℝ)+3+1)/2=((k:ℝ)+1+1)/2+1 by ring,
    Real.Gamma_add_one (by positivity : ((k:ℝ)+1+1)/2≠0)]
  ring

theorem tubeE4_finrank : Module.finrank ℝ TubeE4=4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq,Module.finrank_prod]
  norm_num [Complex.finrank_real_complex]

theorem complex_gaussian_mass :
    (∫ z : ℂ, Real.exp (-‖z‖^2))=Real.pi := by
  have h := Complex.integral_exp_neg_rpow (p:=2) (by norm_num)
  have h2 : Real.Gamma (1+1)=1 := by simpa using Real.Gamma_nat_eq_factorial 1
  simpa [Real.rpow_natCast,h2] using h

theorem complex_homogeneous_ball (k : ℕ) (f : ℂ→ℝ)
    (hHom : ∀ (r : ℝ), 0<r → ∀ x : ℂ, f (r • x)=r^k*f x) :
    (∫ x in ball (0:ℂ) 1,f x) =
      (∫ x : sphere (0:ℂ) 1,f (x:ℂ) ∂(volume : Measure ℂ).toSphere)/(k+2:ℝ) := by
  let g := (Iio (1:ℝ)).indicator (fun _ : ℝ => (1:ℝ))
  have h := homogeneous_polar_integral (volume : Measure ℂ) k f g hHom
  rw [Complex.finrank_real_complex,show 2-1+k=k+1 by omega] at h
  change (∫ x : ℂ,f x*g ‖x‖)=
    (∫ x : sphere (0:ℂ) 1,f (x:ℂ) ∂(volume : Measure ℂ).toSphere)*
      (∫ r in Ioi (0:ℝ), r^(k+1)*g r) at h
  have hleft : (fun x : ℂ => f x*g ‖x‖)=(ball (0:ℂ) 1).indicator f := by
    funext x
    unfold g
    by_cases hx : ‖x‖<1
    · simp [hx,mem_ball,norm_sub_rev]
    · simp [hx,mem_ball,norm_sub_rev]
  rw [hleft,MeasureTheory.integral_indicator measurableSet_ball] at h
  have hrad : (∫ r in Ioi (0:ℝ), r^(k+1)*g r)=1/(k+2:ℝ) := by
    have he : (fun r : ℝ => r^(k+1)*g r)=(Iio (1:ℝ)).indicator (fun r : ℝ => r^(k+1)) := by
      funext r
      unfold g
      by_cases hr:r<1 <;> simp [hr]
    rw [he,MeasureTheory.setIntegral_indicator measurableSet_Iio]
    rw [show Ioi (0:ℝ)∩Iio 1=Ioo 0 1 by ext r; simp [and_comm]]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      integral_pow]
    norm_num <;> ring
  rw [hrad] at h
  simpa [div_eq_mul_inv,one_div] using h

/-- Exact (unnormalized) S³ projection-to-disk identity for every
continuous positive homogeneous component. The value is 2π
times the actual planar Lebesgue disk integral. -/
theorem sphere4_disk_homogeneous (k : ℕ) (f : ℂ→ℝ)
    (hHom : ∀ (r : ℝ), 0<r → ∀ x : ℂ, f (r • x)=r^k*f x) :
    (∫ x : sphere (0:TubeE4) 1,f (x:TubeE4).fst ∂(volume : Measure TubeE4).toSphere)=
      2*Real.pi*(∫ z in ball (0:ℂ) 1,f z) := by
  let F := fun x : TubeE4 => f x.fst
  let G := fun r : ℝ => Real.exp (-r^2)
  have hFH : ∀ (r : ℝ), 0<r → ∀ x : TubeE4,F (r • x)=r^k*F x := by
    intro r hr x
    change f (r • x.fst)=_
    exact hHom r hr _
  have h4 := homogeneous_polar_integral (volume : Measure TubeE4) k F G hFH
  rw [tubeE4_finrank,show 4-1+k=k+3 by omega] at h4
  have h2 := homogeneous_polar_integral (volume : Measure ℂ) k f G hHom
  rw [Complex.finrank_real_complex,show 2-1+k=k+1 by omega] at h2
  change (∫ x : TubeE4,F x*G ‖x‖)=_ at h4
  change (∫ x : ℂ,f x*G ‖x‖)=_ at h2
  have hprod :
      (∫ x : TubeE4,F x*G ‖x‖)=
        (∫ z : ℂ,f z*G ‖z‖)*(∫ w : ℂ,G ‖w‖) := by
    calc
      _ = ∫ p : ℂ × ℂ, (f p.1*G ‖p.1‖)*G ‖p.2‖ := by
        have hmp := (WithLp.volume_preserving_ofLp (U:=ℂ) (V:=ℂ)).integral_comp
          (MeasurableEquiv.toLp 2 (ℂ × ℂ)).symm.measurableEmbedding
          (fun p : ℂ × ℂ => (f p.1*G ‖p.1‖)*G ‖p.2‖)
        rw [←hmp]
        apply integral_congr_ae
        filter_upwards with x
        unfold F G
        change f x.fst*Real.exp (-‖x‖^2)=
          (f x.fst*Real.exp (-‖x.fst‖^2))*Real.exp (-‖x.snd‖^2)
        rw [WithLp.prod_norm_sq_eq_of_L2,neg_add,Real.exp_add]
        ring
      _ = _ := by
        rw [Measure.volume_eq_prod]
        exact integral_prod_mul (μ:=(volume:Measure ℂ)) (ν:=(volume:Measure ℂ))
          (fun z:ℂ=>f z*G ‖z‖) (fun w:ℂ=>G ‖w‖)
  rw [show (∫ w : ℂ,G ‖w‖)=Real.pi by exact complex_gaussian_mass,h2] at hprod
  rw [h4] at hprod
  have hh :
      (∫ x : sphere (0:TubeE4) 1,F (x:TubeE4) ∂(volume : Measure TubeE4).toSphere)*
        gaussianRadialMoment (k+3)=
        (∫ x : sphere (0:ℂ) 1,f (x:ℂ) ∂(volume : Measure ℂ).toSphere)*
        gaussianRadialMoment (k+1)*Real.pi := by
    exact hprod
  rw [gaussianRadialMoment_step] at hh
  rw [complex_homogeneous_ball k f hHom]
  have hn : 0<gaussianRadialMoment (k+1) := gaussianRadialMoment_pos _
  have hcancel :
      (∫ x : sphere (0:TubeE4) 1,F (x:TubeE4) ∂(volume : Measure TubeE4).toSphere)*
        ((k+2:ℝ)/2)=
      (∫ x : sphere (0:ℂ) 1,f (x:ℂ) ∂(volume : Measure ℂ).toSphere)*Real.pi := by
    apply mul_right_cancel₀ hn.ne'
    linear_combination (norm:=ring) hh
  change (∫ x : sphere (0:TubeE4) 1,F (x:TubeE4) ∂(volume : Measure TubeE4).toSphere)=_
  have hk : (k+2:ℝ)≠0 := by positivity
  rw [←mul_div_assoc]
  apply (eq_div_iff hk).2
  linear_combination (norm:=ring) 2*hcancel

#print axioms homogeneous_polar_integral
#print axioms gaussianRadialMoment_step
#print axioms complex_homogeneous_ball
#print axioms sphere4_disk_homogeneous

end Wigner.Opposing.Tube
