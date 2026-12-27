module
public import OpposingExteriorChart

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Exterior
open MeasureTheory Set Filter
open scoped ComplexConjugate SchwartzMap ContDiff

/-- The fully weighted, fixed-g scalar, prior to the probability-sphere
factor π. The physical Jacobian and the wave in tubeWeight occur once. -/
def kernel (e L R q η l u : ℝ) (j ℓ : ℕ) (χ χz : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (g U V : ℝ) : ℂ :=
  ∫ z in Icc l u, ∫ θ in Icc (0:ℝ) (2*Real.pi),
    retainedBandValue e L j χ retainedCut χz retainedShell (retainedEnergyRoot E)
      q R η (↑(ℓ+1:ℕ)) (fun _ => 1) (fun _ => 1) (θ,g,z,U,V)

theorem kernel_zero {g : ℝ} (hg : retainedShell g = 0)
    (e L R q η l u : ℝ) (j ℓ : ℕ) (χ χz : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (U V : ℝ) :
    kernel e L R q η l u j ℓ χ χz E g U V = 0 := by
  simp [kernel,retainedBandValue,separatedOriginalPhysicalIntegrandDot,
    separatedOriginalPhysicalCutoffDot,hg]

theorem original_kernel {e L R q η l u W : ℝ}
    (he : 0 < e) (hR : 0 < R) (hq : 0 < q) (hl : 0 < l)
    (hη : 0 < η) (hs : 2*η ≤ q*l/4)
    (j ℓ : ℕ) {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E)
    {v f : ℝ → ℂ} (hv : Continuous v) (hf : Continuous f) :
    retainedOriginalModePair e L j ℓ χ retainedCut χz retainedShell E R q η l u W v f =
      (Real.pi:ℂ) * ∫ g in Ioc (-2:ℝ) 2,
        ∫ p, kernel e L R q η l u j ℓ χ χz E g p.1 p.2 * (v p.1*f p.2)
          ∂retainedUVMeasure W := by
  have hs' : η*2 ≤ q*l/4 := by rwa [mul_comm η]
  have hroot : Continuous (retainedEnergyRoot E) :=
    hE.comp (by fun_prop : Continuous (fun p : SeparatedAmplitudeChartDot => ((p 8)^2,(p 9)^2)))
  have hI := retainedBand_integrable (L:=L) (u:=u) (W:=W) j (↑(ℓ+1:ℕ)) he hq hR hη hl hs'
    hχ retained_cut_smooth.continuous hz retained_shell_smooth.continuous hroot hv hf
  have hgs (g : ℝ) (hg : 2 < |g|) : retainedShell g = 0 :=
    by_contra fun h => hg.not_ge (retained_shell_support _ h).2
  rw [retained_original_mode_pair_eq j ℓ he hq hR hη hl hs' hχ retained_cut_smooth.continuous
    hz retained_shell_smooth.continuous hgs hE hv hf,retainedEnergy_panel_pair_eq,
    retainedBand_pair_eq hI,fixed_g_fubini hI]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro g _
  apply integral_congr_ae
  filter_upwards with p
  rw [kernel,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  dsimp only
  rw [← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  simp only [retainedBandValue,separatedOriginalPhysicalIntegrandDot,mul_one]

end Wigner.Opposing.Tube.Exterior
