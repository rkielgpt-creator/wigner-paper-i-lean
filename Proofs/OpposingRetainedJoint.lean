module
public import OpposingRetainedSelected

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped ComplexConjugate Pointwise

abbrev RetainedJointPoint := ℝ × ℝ × ℝ × ℝ

def retainedJointMeasure (q l u : ℝ) : Measure RetainedJointPoint :=
  let μ := volume.restrict (Ioi (0:ℝ))
  (volume.restrict (Icc (q*l) (q*u))).prod (μ.prod (μ.prod μ))

def retainedJointEntry (e L R q η : ℝ) (j ℓ : ℕ) (χ χz : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (v f : ℝ → ℂ) (p : RetainedJointPoint) : ℂ :=
  retainedOriginalModeValue e L j ℓ χ retainedCut χz retainedShell E R q η
    p.1 p.2.1 (fun u => conj (v u)) f p.2.2

private theorem retained_joint_freq_ne {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    frequency σ τ ≠ 0 := by
  intro h
  exact hσ.ne' (by simpa [frequency] using congrArg Complex.re h)

theorem retained_joint_gaussian {σ : ℝ} (hσ : 0 < σ) (b K : ℝ) (ℓ : ℕ) :
    Continuous (fun p : RetainedJointPoint =>
      retainedRadialGaussian b σ p.1 p.2.1 K p.2.2.1 p.2.2.2 ℓ) := by
  have hF : Continuous (fun x : RetainedJointPoint => frequency σ x.1) := by
    unfold frequency
    fun_prop
  have hi := hF.inv₀ (fun p => retained_joint_freq_ne hσ p.1)
  have hA : Continuous (fun x : RetainedJointPoint => coeffA b (frequency σ x.1) x.2.1) := by
    unfold coeffA uMinus
    exact (hF.div_const _).add (Continuous.mul (by fun_prop) hi)
  have hB : Continuous (fun x : RetainedJointPoint => coeffB b (frequency σ x.1) x.2.1) := by
    unfold coeffB uPlus
    exact (hF.div_const _).add (Continuous.mul (by fun_prop) hi)
  have hC : Continuous (fun x : RetainedJointPoint => coeffC b (frequency σ x.1) x.2.1) := by
    unfold coeffC uPlus uMinus
    exact (hF.neg.div_const _).add (Continuous.mul (by fun_prop) hi)
  have hℓ := retained_eigenvalue_continuous ℓ
  dsimp only [retainedRadialGaussian]
  fun_prop

theorem retained_joint_continuous {e L R q η : ℝ} (he : 0 < e) (hR : 0 < R)
    (j ℓ : ℕ) {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E) {v f : ℝ → ℂ} (hv : Continuous v) (hf : Continuous f)
    {s : Set RetainedJointPoint} (hs : ∀ p ∈ s, 0 < p.1) :
    ContinuousOn (retainedJointEntry e L R q η j ℓ χ χz E v f) s := by
  have hb : 0 < shearB e := by unfold shearB; positivity
  have hσ := one_div_pos.mpr hR
  have hP : Continuous (fun p : RetainedJointPoint => (p.1,p.2.1)) := by fun_prop
  have hW := (globalTubeWeight_continuous he hσ R j).comp hP
  have hI : Continuous (fun p : RetainedJointPoint =>
      ((4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency (1/R) p.1)^2)⁻¹) := by
    refine Continuous.inv₀ (by unfold frequency; fun_prop) ?_
    intro p
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hb.ne')) (retained_joint_freq_ne hσ _))
  have hγ : ContinuousOn (fun p : RetainedJointPoint => gamma (shearB e) p.1 p.2.1) s := by
    unfold gamma
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun p hp => (show 0 < 2*shearB e*p.1 by have := hs p hp; positivity).ne')
  have hc := retained_cut_smooth.continuous
  have hshell := retained_shell_smooth.continuous
  have hm : ContinuousOn (fun p : RetainedJointPoint =>
      retainedOriginalMask e L χ retainedCut χz retainedShell E R q η p.1 p.2.1 p.2.2) s := by
    unfold retainedOriginalMask center
    fun_prop
  exact ((((Complex.continuous_ofReal.comp_continuousOn hm).mul hW.continuousOn).mul
    hI.continuousOn).mul (retained_joint_gaussian hσ (shearB e) (R*q^2) ℓ).continuousOn).mul
      (by fun_prop)

#print axioms retained_joint_gaussian
#print axioms retained_joint_continuous
end Wigner.Opposing.Tube
