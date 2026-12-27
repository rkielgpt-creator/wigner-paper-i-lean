module
public import WignerOpposingSeparatedRadialPlancherelDot
public import WignerOpposingSeparatedFourierOneDot
public import WignerOpposingSeparatedFourierTwoDot
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Actual radial multipliers after the fixed-root Fourier expansion.
They are unit-modulus functions of the original energy variable U,
not a change of radial measure to d√U. For tests compactly supported
in positive energy the modulated function is again Schwartz. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Real Complex MeasureTheory SchwartzMap
open scoped SchwartzMap ContDiff Topology

def separatedRootCoordinateDot (W U : ℝ) : ℝ := (Real.sqrt U+W)/(2*W)

theorem separatedRootCoordinate_mem_dot {W U : ℝ} (hW : 0<W) (_hU : 0≤U)
    (hUW : U≤W^2) : separatedRootCoordinateDot W U∈Ioc (0:ℝ) 1 := by
  have hs : Real.sqrt U≤W := by
    have hh := Real.sqrt_le_sqrt hUW
    rwa [Real.sqrt_sq hW.le] at hh
  unfold separatedRootCoordinateDot
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0<2*W)).mpr
    linarith

theorem separatedUnitMode_formula_dot (n : ℤ) (x : ℝ) :
    separatedUnitModeDot n x =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x:ℂ)) := by
  unfold separatedUnitModeDot
  rw [AddCircle.fourier_coe_apply]
  simp

theorem separatedUnitMode_smooth_dot (n : ℤ) :
    ContDiff ℝ ∞ (separatedUnitModeDot n) := by
  have h : separatedUnitModeDot n = fun x : ℝ =>
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x:ℂ)) :=
    funext (separatedUnitMode_formula_dot n)
  rw [h]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)))).cexp

def separatedRadialMultiplierDot (W β : ℝ) (n : ℤ) (U : ℝ) : ℂ :=
  Complex.exp (((β*U:ℝ):ℂ)*Complex.I)*
    separatedUnitModeDot n (separatedRootCoordinateDot W U)

theorem separatedRadialMultiplier_norm_dot (W β : ℝ) (n : ℤ) (U : ℝ) :
    ‖separatedRadialMultiplierDot W β n U‖=1 := by
  unfold separatedRadialMultiplierDot
  rw [norm_mul,separatedUnitMode_norm_dot,mul_one]
  exact Complex.norm_exp_ofReal_mul_I _

theorem separatedRadialMultiplier_continuous_dot (W β : ℝ) (n : ℤ) :
    Continuous (separatedRadialMultiplierDot W β n) := by
  have h : Continuous (separatedRootCoordinateDot W) := by
    unfold separatedRootCoordinateDot; fun_prop
  have hw : Continuous (fun U : ℝ => Complex.exp (((β*U:ℝ):ℂ)*Complex.I)) := by fun_prop
  exact hw.mul ((separatedUnitMode_continuous_dot n).comp h)

theorem separatedRadialMultiplier_smoothOn_dot (W β : ℝ) (n : ℤ) :
    ContDiffOn ℝ ∞ (separatedRadialMultiplierDot W β n) (Ioi (0:ℝ)) := by
  have hs : ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)) :=
    contDiffOn_id.sqrt (fun _ h => ne_of_gt h)
  have h : ContDiffOn ℝ ∞ (separatedRootCoordinateDot W) (Ioi (0:ℝ)) :=
    (hs.add contDiffOn_const).div_const _
  have hw : ContDiff ℝ ∞ (fun U : ℝ => Complex.exp (((β*U:ℝ):ℂ)*Complex.I)) :=
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun U : ℝ => β*U))).mul contDiff_const).cexp
  exact hw.contDiffOn.mul ((separatedUnitMode_smooth_dot n).comp_contDiffOn h)

/-- The actual multiplier times a positive-compact energy test is
globally smooth; we never differentiate sqrt through the zero axis. -/
theorem separatedRadialModulated_smooth_dot (W β : ℝ) (n : ℤ) (f : 𝓢(ℝ,ℂ))
    (hf : tsupport (f:ℝ→ℂ)⊆Ioi (0:ℝ)) :
    ContDiff ℝ ∞ (fun U => separatedRadialMultiplierDot W β n U*f U) := by
  apply contDiff_iff_contDiffAt.mpr
  intro U
  by_cases hU : 0<U
  · exact ((separatedRadialMultiplier_smoothOn_dot W β n).contDiffAt
      (Ioi_mem_nhds hU)).mul (f.smooth ⊤).contDiffAt
  · have hU' : U ∉ tsupport (f:ℝ→ℂ) := fun h => hU (hf h)
    have he : (fun V => separatedRadialMultiplierDot W β n V*f V) =ᶠ[𝓝 U]
        (fun _ => (0:ℂ)) := by
      filter_upwards [(isClosed_tsupport (f:ℝ→ℂ)).isOpen_compl.mem_nhds hU'] with V hV
      have hz : f V=0 := image_eq_zero_of_notMem_tsupport hV
      rw [hz,mul_zero]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0:ℂ)) U).congr_of_eventuallyEq he

def separatedModulatedSchwartzDot (W β : ℝ) (n : ℤ) (f : 𝓢(ℝ,ℂ))
    (hC : HasCompactSupport (f:ℝ→ℂ)) (hf : tsupport (f:ℝ→ℂ)⊆Ioi (0:ℝ)) : 𝓢(ℝ,ℂ) :=
  (hC.mul_left (f:=separatedRadialMultiplierDot W β n)).toSchwartzMap
    (separatedRadialModulated_smooth_dot W β n f hf)

theorem separatedModulatedSchwartz_apply_dot (W β : ℝ) (n : ℤ) (f : 𝓢(ℝ,ℂ))
    (hC : HasCompactSupport (f:ℝ→ℂ)) (hf : tsupport (f:ℝ→ℂ)⊆Ioi (0:ℝ)) (U : ℝ) :
    separatedModulatedSchwartzDot W β n f hC hf U =
      separatedRadialMultiplierDot W β n U*f U := rfl

theorem separatedModulatedSchwartz_energy_dot (W β : ℝ) (n : ℤ) (f : 𝓢(ℝ,ℂ))
    (hC : HasCompactSupport (f:ℝ→ℂ)) (hf : tsupport (f:ℝ→ℂ)⊆Ioi (0:ℝ)) :
    (∫ U,‖separatedModulatedSchwartzDot W β n f hC hf U‖^2) =
      ∫ U,‖f U‖^2 := by
  apply integral_congr_ae
  filter_upwards with U
  rw [separatedModulatedSchwartz_apply_dot,norm_mul,separatedRadialMultiplier_norm_dot,one_mul]

/-- One actual Fourier coefficient term, with both pure radial phases
and root modes included in the tests: the same λ cancellation and
physical input energy norm hold, independent of the Fourier indices. -/
theorem separatedModulatedRadial_pair_bound_dot {lam m l r C : ℝ}
    (hLam : 0 < lam) (hm : 0 < m) (hC : 0 ≤ C)
    (a da c dc : ℝ→ℝ)
    (ha : ∀ z∈Icc l r,HasDerivAt a (da z) z)
    (hc : ∀ z∈Icc l r,HasDerivAt c (dc z) z)
    (haD : ∀ z∈Icc l r,m≤da z) (hcD : ∀ z∈Icc l r,m≤dc z)
    (f v : 𝓢(ℝ,ℂ)) (fC : HasCompactSupport (f:ℝ→ℂ)) (vC : HasCompactSupport (v:ℝ→ℂ))
    (fS : tsupport (f:ℝ→ℂ)⊆Ioi (0:ℝ)) (vS : tsupport (v:ℝ→ℂ)⊆Ioi (0:ℝ))
    (W β γ : ℝ) (i j : ℤ) (H : ℝ→ℂ) (hH : ContinuousOn H (Icc l r))
    (hHC : ∀ z∈Icc l r,‖H z‖≤C) :
    ‖(lam:ℂ)*(∫ z in Icc l r,H z*
      separatedPhysicalRadialTransformDot lam a
        (separatedModulatedSchwartzDot W β i f fC fS) z*
      separatedPhysicalRadialTransformDot lam c
        (separatedModulatedSchwartzDot W γ j v vC vS) z)‖ ≤
      (2*Real.pi/m)*C*Real.sqrt (∫ U,‖f U‖^2)*Real.sqrt (∫ V,‖v V‖^2) := by
  have h := separatedRadial_pair_lambda_cancel_dot hLam hm hC a da c dc ha hc haD hcD
    (separatedModulatedSchwartzDot W β i f fC fS)
    (separatedModulatedSchwartzDot W γ j v vC vS) H hH hHC
  simpa only [separatedModulatedSchwartz_energy_dot] using h

section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Actual compact coefficient integral preserves smooth dependence on
parameters, with the genuine torus character included. -/
theorem separatedUnitCoeff_smooth_param_dot (n : ℤ) (F : D×ℝ→ℂ)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : D => separatedUnitCoeffDot (fun x => F (p,x)) n) := by
  let G (p : D) (x : ℝ) := separatedUnitModeDot (-n) x*F (p,x)
  have hG : ContDiff ℝ ∞ G.uncurry :=
    ((separatedUnitMode_smooth_dot _).comp contDiff_snd).mul hF
  have hI := hG.parametric_integral (μ:=volume)
    (k:=Icc (0:ℝ) 1) (s₀:=Ioc (0:ℝ) 1)
    isCompact_Icc Ioc_subset_Icc_self (by simp)
  have heq : (fun p : D => separatedUnitCoeffDot (fun x => F (p,x)) n) =
      fun p => ∫ x in Ioc (0:ℝ) 1,G p x := by
    funext p
    rw [separatedUnitCoeff_integral_dot,intervalIntegral.integral_of_le zero_le_one]
  rwa [heq]

theorem separatedDoubleCoeff_smooth_param_dot (m n : ℤ) (F : D×ℝ×ℝ→ℂ)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : D => separatedDoubleCoeffDot (fun x y => F (p,x,y)) m n) := by
  let F1 (q : (D×ℝ)×ℝ) := F (q.1.1,q.2,q.1.2)
  have h1 : ContDiff ℝ ∞ F1 := by
    have hP : ContDiff ℝ ∞ (fun q : (D×ℝ)×ℝ => (q.1.1,q.2,q.1.2)) := by fun_prop
    exact hF.comp hP
  have hC := separatedUnitCoeff_smooth_param_dot m F1 h1
  exact separatedUnitCoeff_smooth_param_dot n _ hC

end

#print axioms separatedRootCoordinate_mem_dot
#print axioms separatedUnitMode_formula_dot
#print axioms separatedUnitMode_smooth_dot
#print axioms separatedRadialMultiplier_norm_dot
#print axioms separatedRadialMultiplier_continuous_dot
#print axioms separatedRadialMultiplier_smoothOn_dot
#print axioms separatedRadialModulated_smooth_dot
#print axioms separatedModulatedSchwartz_apply_dot
#print axioms separatedModulatedSchwartz_energy_dot
#print axioms separatedModulatedRadial_pair_bound_dot
#print axioms separatedUnitCoeff_smooth_param_dot
#print axioms separatedDoubleCoeff_smooth_param_dot

end Wigner.Opposing.Tube
