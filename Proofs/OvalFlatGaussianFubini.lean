module
public import OvalFlatGaussianWaves
public import OvalFlatGaussianContourKernel
public import OvalFlatGaussianPair

@[expose] public section

/-! Fubini and the physical subgraph identity for Gaussian carriers. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Filter Set Topology Wigner.Fock

/-- For the strict subgraph the exact vertical substitution is p = f(x+v) − s
with s positive. The horizontal coordinate is q = x+v. -/
theorem integral_subgraph_coordinates {W : ℂ → ℂ} (hW : Integrable W)
    {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    (∫ z in {z : ℂ | z.im < f z.re}, W z) =
    ∫ v : ℝ, ∫ s in Ioi (0:ℝ), W (Complex.mk (x+v) (f (x+v)-s)) := by
  let S := {z : ℂ | z.im < f z.re}
  have hm : MeasurableSet S := measurableSet_lt Complex.continuous_im.measurable
    (hf.comp Complex.continuous_re.measurable)
  let g := S.indicator W
  have hg : Integrable g := hW.indicator hm
  have mp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hi : Integrable (fun p : ℝ × ℝ => g (Complex.mk p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [Function.comp_def,Complex.measurableEquivRealProd_symm_apply] using
      mp.integrable_comp_of_integrable hg
  rw [← integral_indicator hm]
  change (∫ z : ℂ, g z) = _
  rw [← mp.integral_comp' g,Measure.volume_eq_prod]
  simp only [Complex.measurableEquivRealProd_symm_apply]
  change (∫ p : ℝ × ℝ, g (Complex.mk p.1 p.2) ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  rw [← integral_add_left_eq_self _ x]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change (∫ p : ℝ, g (Complex.mk (x+v) p)) = _
  dsimp only
  rw [← integral_sub_left_eq_self _ volume (f (x+v)),← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have he : Complex.mk (x+v) (f (x+v)-s) ∈ S ↔ s ∈ Ioi (0:ℝ) := by
    simp [S]
  simp only [g,Set.indicator,he]

theorem flatGaussianWave_subgraph_integral {σ : ℝ} (hσ : 0 < σ)
    (k : ℕ) (A x l d : ℝ) :
    (∫ z in {z : ℂ | z.im < A*z.re^k},
      wignerLp 1 (flatGaussianWave (σ^2) (pow_pos hσ _) x (l+d))
        (flatGaussianWave (σ^2) (pow_pos hσ _) x (l-d)) z) =
      ((2*(π:ℂ))⁻¹ * (2*(√(π*σ^2):ℂ)) * Complex.exp (-((l:ℂ)^2+(d:ℂ)^2)/(σ:ℂ)^2)) *
        ∫ v : ℝ, flatGaussianPair (fun z => (A:ℂ)*((x:ℂ)+z)^k) l d σ v := by
  rw [integral_subgraph_coordinates (f := fun q => A*q^k)
    (integrable_flatGaussianWave_wigner hσ x (l+d) (l-d)) (by fun_prop) x]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  unfold flatGaussianPair flatJ
  dsimp only
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [flatGaussianWave_wigner]
  dsimp only
  rw [flatGaussian_wigner_contour hσ]
  push_cast
  exact mul_assoc _ _ _

#print axioms integral_subgraph_coordinates
#print axioms flatGaussianWave_subgraph_integral
end Wigner.Oval
