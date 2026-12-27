module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! Actual radial Fourier-Plancherel factor of supplement §6.6.
The physical frequency convention is exp(-i lambda a(z) U); no
unjustified change to exp(-2πi lambda a(z) U). The two factors are
literal Schwartz Fourier integrals and cancel the scalar lambda. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set MeasureTheory SchwartzMap Real
open scoped SchwartzMap FourierTransform

/-- The literal physical transform, with its required imaginary unit. -/
def separatedPhysicalRadialTransformDot (lam : ℝ) (a : ℝ → ℝ)
    (f : 𝓢(ℝ,ℂ)) (z : ℝ) : ℂ :=
  ∫ U : ℝ, Complex.exp (((-(lam*a z*U):ℝ):ℂ)*Complex.I)*f U

theorem separatedRadial_fourier_eq_dot (lam : ℝ) (a : ℝ → ℝ)
    (f : 𝓢(ℝ,ℂ)) (z : ℝ) :
    separatedPhysicalRadialTransformDot lam a f z=𝓕 f (lam*a z/(2*Real.pi)) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  unfold separatedPhysicalRadialTransformDot
  apply integral_congr_ae
  filter_upwards with U
  rw [smul_eq_mul]
  have heq : -(lam*a z*U) = -2*Real.pi*U*(lam*a z/(2*Real.pi)) := by
    field_simp [Real.pi_ne_zero]
  rw [heq]

theorem separatedRadial_continuousOn_dot (lam : ℝ) (a : ℝ → ℝ) (f : 𝓢(ℝ,ℂ))
    (s : Set ℝ) (ha : ContinuousOn a s) :
    ContinuousOn (separatedPhysicalRadialTransformDot lam a f) s := by
  have h : ContinuousOn (fun z => (𝓕 f) (lam*a z/(2*Real.pi))) s :=
    (𝓕 f).continuous.comp_continuousOn
      ((continuousOn_const.mul ha).div_const (2*Real.pi))
  exact h.congr (fun z _ => separatedRadial_fourier_eq_dot lam a f z)

theorem separatedRadial_plancherel_pullback_dot {lam m l r : ℝ}
    (hlam : 0 < lam) (hm : 0 < m) (a d : ℝ → ℝ)
    (hd : ∀ z ∈ Icc l r, HasDerivAt a (d z) z)
    (hmD : ∀ z ∈ Icc l r, m ≤ d z) (f : 𝓢(ℝ,ℂ)) :
    (∫ z in Icc l r, ‖separatedPhysicalRadialTransformDot lam a f z‖^2) ≤
      (2*Real.pi/(lam*m))*(∫ U,‖f U‖^2) := by
  let s := Icc l r
  let k : ℝ := lam/(2*Real.pi)
  have hk : 0 < k := by unfold k; positivity
  let A (z : ℝ) := k*a z
  let D (z : ℝ) := k*d z
  let F (ξ : ℝ) := ‖𝓕 f ξ‖^2
  have hA (z : ℝ) (hz : z ∈ s) : HasDerivAt A (D z) z :=
    (hd z hz).const_mul k
  have hAc : ContinuousOn A s := fun z hz =>
    (hA z hz).continuousAt.continuousWithinAt
  have hD (z : ℝ) (hz : z ∈ s) : k*m ≤ D z :=
    mul_le_mul_of_nonneg_left (hmD z hz) hk.le
  have hD0 (z : ℝ) (hz : z ∈ s) : 0 < D z :=
    (mul_pos hk hm).trans_le (hD z hz)
  have hMono : StrictMonoOn A s :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc l r) hAc
      (fun z hz => (hA z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => hD0 z (interior_subset hz))
  have hAi : InjOn A s := hMono.injOn
  have hAs (z : ℝ) (hz : z ∈ s) : HasDerivWithinAt A (D z) s z :=
    (hA z hz).hasDerivWithinAt
  have hF : Integrable F volume := by
    exact ((𝓕 f).memLp 2 (by norm_num) volume).integrable_norm_pow (by norm_num)
  have hFc : Continuous F := (𝓕 f).continuous.norm.pow 2
  have hFI : IntegrableOn (fun z => F (A z)) s :=
    (hFc.comp_continuousOn hAc).integrableOn_compact isCompact_Icc
  have hDI := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s:=s) (f:=A) (f':=D) measurableSet_Icc hAs hAi F).mp hF.integrableOn
  have hJ := integral_image_eq_integral_abs_deriv_smul (s:=s) (f:=A) (f':=D)
    measurableSet_Icc hAs hAi F
  have hleft :
      (k*m)*(∫ z in s, F (A z)) ≤ ∫ ξ, F ξ := by
    calc
      _ = ∫ z in s, (k*m)*F (A z) := by rw [integral_const_mul]
      _ ≤ ∫ z in s, |D z| • F (A z) := by
        apply integral_mono_ae (hFI.const_mul (k*m)) hDI
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        rw [abs_of_pos (hD0 z hz),smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hD z hz) (sq_nonneg _)
      _ = ∫ ξ in A '' s,F ξ := hJ.symm
      _ ≤ ∫ ξ, F ξ :=
        integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) hF
  have hR : ∀ z, separatedPhysicalRadialTransformDot lam a f z=𝓕 f (A z) := by
    intro z
    rw [separatedRadial_fourier_eq_dot]
    unfold A k
    congr 1
    ring
  have hI : (∫ ξ,F ξ)=(∫ U,‖f U‖^2) := SchwartzMap.integral_norm_sq_fourier f
  simp only [hR] 
  change (∫ z in s, F (A z)) ≤ _
  calc
    _ ≤ (∫ ξ,F ξ)/(k*m) := (le_div_iff₀ (mul_pos hk hm)).mpr (by
      simpa only [mul_comm] using hleft)
    _ = _ := by rw [hI]; unfold k; field_simp [Real.pi_ne_zero,hlam.ne',hm.ne']

theorem separatedRadial_pair_lambda_cancel_dot {lam m l r C : ℝ}
    (hlam : 0 < lam) (hm : 0 < m) (hC : 0 ≤ C)
    (a da c dc : ℝ → ℝ)
    (ha : ∀ z ∈ Icc l r, HasDerivAt a (da z) z)
    (hc : ∀ z ∈ Icc l r, HasDerivAt c (dc z) z)
    (haD : ∀ z ∈ Icc l r, m ≤ da z) (hcD : ∀ z ∈ Icc l r, m ≤ dc z)
    (f v : 𝓢(ℝ,ℂ)) (H : ℝ → ℂ) (hH : ContinuousOn H (Icc l r))
    (hHC : ∀ z ∈ Icc l r, ‖H z‖ ≤ C) :
    ‖(lam:ℂ)*(∫ z in Icc l r, H z*
      separatedPhysicalRadialTransformDot lam a f z*
      separatedPhysicalRadialTransformDot lam c v z)‖ ≤
      (2*Real.pi/m)*C*Real.sqrt (∫ U,‖f U‖^2)*Real.sqrt (∫ V,‖v V‖^2) := by
  let s := Icc l r
  let μ : Measure ℝ := volume.restrict s
  let A := separatedPhysicalRadialTransformDot lam a f
  let B := separatedPhysicalRadialTransformDot lam c v
  let u : ℝ → ℝ := fun z => ‖A z‖
  let w : ℝ → ℝ := fun z => ‖B z‖
  have hAc : ContinuousOn A s := separatedRadial_continuousOn_dot lam a f s
    (fun z hz => (ha z hz).continuousAt.continuousWithinAt)
  have hBc : ContinuousOn B s := separatedRadial_continuousOn_dot lam c v s
    (fun z hz => (hc z hz).continuousAt.continuousWithinAt)
  have huI : Integrable (fun z => u z^2) μ := (hAc.norm.pow 2).integrableOn_compact isCompact_Icc
  have hwI : Integrable (fun z => w z^2) μ := (hBc.norm.pow 2).integrableOn_compact isCompact_Icc
  have huM : AEStronglyMeasurable u μ := hAc.norm.aestronglyMeasurable measurableSet_Icc
  have hwM : AEStronglyMeasurable w μ := hBc.norm.aestronglyMeasurable measurableSet_Icc
  have huL : MemLp u 2 μ := (memLp_two_iff_integrable_sq huM).2 huI
  have hwL : MemLp w 2 μ := (memLp_two_iff_integrable_sq hwM).2 hwI
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ:=μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun z => norm_nonneg (A z))
    (Filter.Eventually.of_forall fun z => norm_nonneg (B z))
    (by simpa only [ENNReal.ofReal_ofNat] using huL)
    (by simpa only [ENNReal.ofReal_ofNat] using hwL)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hCS
  have hAi := separatedRadial_plancherel_pullback_dot hlam hm a da ha haD f
  have hBi := separatedRadial_plancherel_pullback_dot hlam hm c dc hc hcD v
  have hBound : ‖∫ z,H z*A z*B z ∂μ‖ ≤
      C*Real.sqrt (∫ z,u z^2 ∂μ)*Real.sqrt (∫ z,w z^2 ∂μ) := by
    apply (norm_integral_le_integral_norm _).trans
    have hF : Integrable (fun z => ‖H z*A z*B z‖) μ :=
      ((hH.mul hAc).mul hBc).norm.integrableOn_compact isCompact_Icc
    calc
      _ ≤ ∫ z,C*(u z*w z) ∂μ := by
        apply integral_mono_ae hF ((huL.integrable_mul hwL).const_mul C)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        simp only [norm_mul,u,w]
        change ‖H z‖*‖A z‖*‖B z‖ ≤ C*(‖A z‖*‖B z‖)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hHC z hz)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C*(∫ z,u z*w z ∂μ) := integral_const_mul _ _
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hCS hC]
  let M := 2*Real.pi/(lam*m)
  have hM : 0 ≤ M := by unfold M; positivity
  have hS₁ := Real.sqrt_le_sqrt hAi
  have hS₂ := Real.sqrt_le_sqrt hBi
  change Real.sqrt (∫ z,u z^2 ∂μ) ≤ Real.sqrt (M*(∫ U,‖f U‖^2)) at hS₁
  change Real.sqrt (∫ z,w z^2 ∂μ) ≤ Real.sqrt (M*(∫ V,‖v V‖^2)) at hS₂
  rw [Real.sqrt_mul hM] at hS₁ hS₂
  have hP := mul_le_mul hS₁ hS₂ (Real.sqrt_nonneg _) (by positivity)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlam]
  change lam*‖∫ z,H z*A z*B z ∂μ‖ ≤ _
  calc
    _ ≤ lam*(C*Real.sqrt (∫ z,u z^2 ∂μ)*Real.sqrt (∫ z,w z^2 ∂μ)) :=
      mul_le_mul_of_nonneg_left hBound hlam.le
    _ = lam*C*(Real.sqrt (∫ z,u z^2 ∂μ)*Real.sqrt (∫ z,w z^2 ∂μ)) := by ring
    _ ≤ lam*C*((Real.sqrt M*Real.sqrt (∫ U,‖f U‖^2))*
      (Real.sqrt M*Real.sqrt (∫ V,‖v V‖^2))) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = lam*M*C*Real.sqrt (∫ U,‖f U‖^2)*Real.sqrt (∫ V,‖v V‖^2) := by
      calc
        _ = lam*(Real.sqrt M)^2*C*Real.sqrt (∫ U,‖f U‖^2)*
          Real.sqrt (∫ V,‖v V‖^2) := by ring
        _ = _ := by rw [Real.sq_sqrt hM]
    _ = _ := by unfold M; field_simp [hlam.ne',hm.ne']

#print axioms separatedRadial_fourier_eq_dot
#print axioms separatedRadial_continuousOn_dot
#print axioms separatedRadial_plancherel_pullback_dot
#print axioms separatedRadial_pair_lambda_cancel_dot

end Wigner.Opposing.Tube
