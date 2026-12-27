module
public import WignerOpposingSeparatedBandPairDot
public import WignerOpposingSeparatedLiteralAmplitudeDot
public import WignerOpposingSeparatedPhysicalIBPDot
public import WignerOpposingSeparatedZSlopesDot

@[expose] public section

/-! Assemble actual post-g-IBP rectangular jets with the true
Fourier/Plancherel band pairing. The constant is uniform in all
fixed detuning/angular chart parameters, not dependent on a Fourier
mode or on frequency scales. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set MeasureTheory SchwartzMap
open scoped SchwartzMap ContDiff

def separatedPhysicalChartPointDot (r a σ k z η g ν X Y θ : ℝ) :
    SeparatedAmplitudeChartDot :=
  ![r,a,σ,k,z,η,g,ν,X,Y,θ]

theorem separatedPhysicalChart_z_smooth_dot (r a σ k η g ν X Y θ : ℝ) :
    ContDiff ℝ ∞ (fun z => separatedPhysicalChartPointDot r a σ k z η g ν X Y θ) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [separatedPhysicalChartPointDot] <;> fun_prop

/-- Fixed signed-root rectangle: actual energy coordinate U gives
X=sqrt U, and the Fourier series factors are still functions of U. -/
theorem separatedPhysicalChart_rectangle_energy_dot {W : ℝ} (hW : 0<W)
    (r a σ k z η g ν θ U V : ℝ) :
    separatedRectangleChartDot (separatedPhysicalChartPointDot r a σ k z η g ν (-W) (-W) θ)
      (separatedXVectorDot W) (separatedYVectorDot W)
      (separatedRootCoordinateDot W U) (separatedRootCoordinateDot W V) =
    separatedPhysicalChartPointDot r a σ k z η g ν (Real.sqrt U) (Real.sqrt V) θ := by
  funext i
  simp only [separatedRectangleChartDot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;>
    simp [separatedPhysicalChartPointDot,separatedXVectorDot,separatedYVectorDot,
      separatedRootCoordinateDot] <;> field_simp [hW.ne'] <;> ring

def separatedPostPhysicalRectangleDot (r H B : SeparatedAmplitudeChartDot→ℂ)
    (Q μ : ℝ) (N : ℕ) (W r₀ a σ k η g ν θ : ℝ) (z x y : ℝ) : ℂ :=
  separatedRectangleMixedDot (separatedPostAngularDot r H B separatedAngularExponentDot
    Q μ separatedGVectorDot N)
      (separatedPhysicalChartPointDot r₀ a σ k z η g ν (-W) (-W) θ)
      (separatedXVectorDot W) (separatedYVectorDot W) 0 0 x y

theorem separatedPostPhysicalRectangle_smooth_dot {r H B : SeparatedAmplitudeChartDot→ℂ}
    (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B)
    (Q μ : ℝ) (N : ℕ) (W r₀ a σ k η g ν θ : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ×ℝ×ℝ =>
      separatedPostPhysicalRectangleDot r H B Q μ N W r₀ a σ k η g ν θ q.1 q.2.1 q.2.2) := by
  have hP := separatedPhysicalChart_z_smooth_dot r₀ a σ k η g ν (-W) (-W) θ
  have hChart : ContDiff ℝ ∞ (fun q : ℝ×ℝ×ℝ =>
    separatedRectangleChartDot
      (separatedPhysicalChartPointDot r₀ a σ k q.1 η g ν (-W) (-W) θ)
      (separatedXVectorDot W) (separatedYVectorDot W) q.2.1 q.2.2) := by
    unfold separatedRectangleChartDot
    have h1 := hP.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ×ℝ×ℝ→ℝ))
    have h2 : ContDiff ℝ ∞ (fun q : ℝ×ℝ×ℝ => q.2.1 • separatedXVectorDot W) := by fun_prop
    have h3 : ContDiff ℝ ∞ (fun q : ℝ×ℝ×ℝ => q.2.2 • separatedYVectorDot W) := by fun_prop
    exact (h1.add h2).add h3
  exact (separatedPostAngular_smooth_dot hr hH hB separatedAngularExponent_smooth_dot
    Q μ separatedGVectorDot N).comp hChart

theorem separatedPostPhysicalRectangle_energy_dot {W : ℝ} (hW : 0<W)
    (r H B : SeparatedAmplitudeChartDot→ℂ) (Q μ : ℝ) (N : ℕ)
    (r₀ a σ k η g ν θ z U V : ℝ) :
    separatedPostPhysicalRectangleDot r H B Q μ N W r₀ a σ k η g ν θ z
      (separatedRootCoordinateDot W U) (separatedRootCoordinateDot W V) =
      separatedPostAngularDot r H B separatedAngularExponentDot Q μ separatedGVectorDot N
        (separatedPhysicalChartPointDot r₀ a σ k z η g ν (Real.sqrt U) (Real.sqrt V) θ) := by
  unfold separatedPostPhysicalRectangleDot separatedRectangleMixedDot
  simp only [separatedDirectionalPowDot]
  rw [separatedPhysicalChart_rectangle_energy_dot hW]
  rfl

def separatedTemporalWaveDot (lam n θ z : ℝ) : ℂ :=
  Complex.exp (((lam*z-n*θ:ℝ):ℂ)*Complex.I)

theorem separatedTemporalWave_norm_dot (lam n θ z : ℝ) : ‖separatedTemporalWaveDot lam n θ z‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem separatedTemporalWave_continuous_dot (lam n θ : ℝ) :
    Continuous (separatedTemporalWaveDot lam n θ) := by
  unfold separatedTemporalWaveDot
  fun_prop

/-- Uniform actual fixed-(g,theta) estimate after extraction of the
mu^-N factor. The actual cutoff/weight family B and complex Gaussian
H are those of separatedLiteralAmplitude_global_dot. The remaining
z derivative lower-bound inputs are provided by the actual
intermediate/high coefficient chart lemmas. -/
theorem separatedFixedDetuningAngle_pair_bound_dot
    {r H B : SeparatedAmplitudeChartDot→ℂ} (hr : ContDiff ℝ ∞ r)
    (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B)
    {M b z₀ g₀ E ρ W : ℝ} (hW : M<W) (hW0 : 0<W) (hE : 0<E)
    (hHneg : ∀ p∈separatedCompactChartDot M b z₀ g₀ E ρ,(H p).re≤ -E/8)
    (hSupp : ∀ p∉separatedCompactChartDot M b z₀ g₀ E ρ,B p=0) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ Q μ,0≤Q → 0≤μ →
      ∀ r₀ a₀ σ k η g ν θ n, ∀ lam m l u β γ : ℝ, 0<lam → 0<m →
      ∀ a da c dc : ℝ→ℝ,
        (∀ z∈Icc l u,HasDerivAt a (da z) z) →
        (∀ z∈Icc l u,HasDerivAt c (dc z) z) →
        Continuous a → Continuous c →
        (∀ z∈Icc l u,m≤da z) → (∀ z∈Icc l u,m≤dc z) →
        ∀ f v : 𝓢(ℝ,ℂ), HasCompactSupport (f:ℝ→ℂ) →
          HasCompactSupport (v:ℝ→ℂ) →
          tsupport (f:ℝ→ℂ)⊆Ioo 0 (W^2) → tsupport (v:ℝ→ℂ)⊆Ioo 0 (W^2) →
      ‖(lam:ℂ)*(∫ q,
        separatedBandPairIntegrandDot
          (separatedPostPhysicalRectangleDot r H B Q μ N W r₀ a₀ σ k η g ν θ)
          (separatedTemporalWaveDot lam n θ) a c lam W β γ f v q
          ∂((volume.restrict (Icc l u)).prod (volume.prod volume)))‖ ≤
        (2*Real.pi/m)*(C*(1+μ)^4)*
        (∑' s : ℤ×ℤ,separatedFourierWeightDot s.1*separatedFourierWeightDot s.2)*
        Real.sqrt (∫ U,‖f U‖^2)*Real.sqrt (∫ V,‖v V‖^2) := by
  let K := separatedCompactChartDot M b z₀ g₀ E ρ
  have hK : IsCompact K := separatedCompactChart_compact_dot M b z₀ g₀ E ρ
  have hKc : IsClosed K := hK.isClosed
  obtain ⟨C,hC,hMain⟩ := separatedPostAngular_rectangle_fourier_dot
    hr hH hB separatedAngularExponent_smooth_dot (by positivity : 0<E/8)
    K K hK hKc (fun p hp => by simpa only [neg_div] using hHneg p hp)
    (fun p _ => separatedAngularExponent_re_dot p) hSupp
    separatedGVectorDot (separatedXVectorDot W) (separatedYVectorDot W) N
  refine ⟨C,hC,?_⟩
  intro Q μ hQ hμ r₀ a₀ σ k η g ν θ n lam m l u β γ hlam hm a da c dc ha hc hAc hBc haD hcD
    f v fC vC fS vS
  let F := separatedPostPhysicalRectangleDot r H B Q μ N W r₀ a₀ σ k η g ν θ
  let coef (s : ℤ×ℤ) (z : ℝ) := separatedDoubleCoeffDot (F z) s.1 s.2
  have hF := separatedPostPhysicalRectangle_smooth_dot hr hH hB Q μ N W r₀ a₀ σ k η g ν θ
  have hCoefC (s : ℤ×ℤ) : Continuous (coef s) :=
    (separatedDoubleCoeff_smooth_param_dot s.1 s.2 _ hF).continuous
  have hFourier (z : ℝ) :
      (∀ s,‖coef s z‖≤C*(1+μ)^4*
        (separatedFourierWeightDot s.1*separatedFourierWeightDot s.2)) ∧
      ∀ x∈Ioc (0:ℝ) 1,∀ y∈Ioc (0:ℝ) 1,
        HasSum (fun s : ℤ×ℤ => coef s z*separatedUnitModeDot s.1 x*separatedUnitModeDot s.2 y)
          (F z x y) := by
    let p := separatedPhysicalChartPointDot r₀ a₀ σ k z η g ν (-W) (-W) θ
    have hX (y : ℝ) :
        separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) 0 y∉K ∧
        separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) 1 y∉K :=
      separatedRectangleX_face_guard_dot hW hW0.le p (by rfl) y
    have hY (x : ℝ) :
        separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) x 0∉K ∧
        separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) x 1∉K :=
      separatedRectangleY_face_guard_dot hW hW0.le p (by rfl) x
    have hh := hMain Q μ hQ hμ p (fun _ _ _ _ h => h) hX hY
    exact ⟨fun s => hh.1 s.1 s.2,hh.2⟩
  exact separatedBandFourier_pair_bound_dot hlam hm hW0 (by positivity : 0≤C*(1+μ)^4)
    F coef (separatedTemporalWaveDot lam n θ) a da c dc β γ f v fC vC fS vS
    (separatedTemporalWave_continuous_dot _ _ _) (fun z _ => separatedTemporalWave_norm_dot _ _ _ _)
    ha hc hAc hBc haD hcD hCoefC (fun s z _ => (hFourier z).1 s)
    (fun z _ => (hFourier z).2)

#print axioms separatedPhysicalChart_z_smooth_dot
#print axioms separatedPhysicalChart_rectangle_energy_dot
#print axioms separatedPostPhysicalRectangle_smooth_dot
#print axioms separatedPostPhysicalRectangle_energy_dot
#print axioms separatedTemporalWave_norm_dot
#print axioms separatedTemporalWave_continuous_dot
#print axioms separatedFixedDetuningAngle_pair_bound_dot

end Wigner.Opposing.Tube
