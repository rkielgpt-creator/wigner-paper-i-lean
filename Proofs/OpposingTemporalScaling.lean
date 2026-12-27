module
public import OpposingTemporalStationary

@[expose] public section

/-!
The exact centered expression for the angular transform of the temporal
kernel. The translation can be any point. In particular no critical point
is required for the change of variables or the first operator estimate.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff

def box (c d z₀ z₁ : ℝ) : Set Plane := Icc z₀ z₁ ×ˢ Icc c d
def affine (r : ℝ) (y z : Plane) := y + r⁻¹ • z
def phi (Θ : ℝ → ℝ → ℝ → ℝ) (x w : ℝ) (z : Plane) := Θ z.1 w z.2 - x*z.2
def entry (H : ℝ → ℝ → ℝ → ℂ) (w : ℝ) (z : Plane) := H z.1 w z.2
def scaledPhase (L : ℝ) (y : Plane) (ψ : ℝ) (P : Plane → ℝ) (z : Plane) :=
  L * (P (affine (√L) y z) - ψ)
def scaledAmp (L : ℝ) (y : Plane) (A : Scalar) : Scalar := A ∘ affine (√L) y
def centered (L : ℝ) (y : Plane) (ψ : ℝ) (P : Plane → ℝ) (A : Scalar) : ℂ :=
  ∫ z, wave (scaledPhase L y ψ P z) * scaledAmp L y A z

variable {c d z₀ z₁ L ρ x w : ℝ} {y : Plane}
    {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ} {A : Scalar}

theorem affine_integral (hL : 0 ≤ L) (y : Plane) (F : Scalar) :
    (∫ z, F (affine (√L) y z)) = (L:ℂ) * ∫ z, F z := by
  let : (volume : Measure Plane).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hd : Module.finrank ℝ Plane = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  have h := Measure.integral_comp_inv_smul (volume : Measure Plane) (fun z => F (y+z)) (√L)
  rw [hd,Real.sq_sqrt hL,abs_of_nonneg hL,integral_add_left_eq_self,Complex.real_smul] at h
  exact h

theorem box.compact (c d z₀ z₁ : ℝ) : IsCompact (box c d z₀ z₁) :=
  isCompact_Icc.prod isCompact_Icc

theorem box_integral (hcd : c ≤ d) (hz : z₀ ≤ z₁)
    (hc : Continuous A) (ht : Function.support A ⊆ box c d z₀ z₁) :
    (∫ z, A z) = ∫ z in z₀..z₁, ∫ t in c..d, A (z,t) := by
  have hi : IntegrableOn A (Icc z₀ z₁ ×ˢ Icc c d) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact (box.compact _ _ _ _)
  have hzero (z : Plane) (hz : z ∉ Icc z₀ z₁ ×ˢ Icc c d) : A z = 0 := by
    by_contra h
    exact hz (ht h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,Measure.volume_eq_prod,
    setIntegral_prod A hi]
  simp only [intervalIntegral.integral_of_le hcd,intervalIntegral.integral_of_le hz,
    integral_Icc_eq_integral_Ioc]

theorem centered_identity (hL : 0 ≤ L) (y : Plane) (ψ : ℝ)
    (P : Plane → ℝ) (A : Scalar) :
    centered L y ψ P A * wave (L*ψ) = (L:ℂ) * ∫ z, A z * wave (L*P z) := by
  rw [centered,← integral_mul_const,← affine_integral hL y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [mul_right_comm,← wave_add,scaledPhase,← mul_add,sub_add_cancel,mul_comm]
  rfl

theorem transformed_identity (hL : 0 ≤ L) (hcd : c ≤ d) (hz : z₀ ≤ z₁)
    (hP : Continuous (phi Θ x w)) (hA : Continuous (entry H w))
    (ht : Function.support (entry H w) ⊆ box c d z₀ z₁) (y : Plane) (ψ : ℝ) :
    transformed c d z₀ z₁ L ρ Θ H x w =
      (↑(√L*ρ):ℂ) * centered L y ψ (phi Θ x w) (entry H w) * wave (L*ψ) := by
  let F : Scalar := fun z => entry H w z * wave (L*phi Θ x w z)
  have hf : Continuous F := hA.mul (wave_continuous.comp (continuous_const.mul hP))
  have htf : Function.support F ⊆ box c d z₀ z₁ :=
    (Function.support_mul_subset_left _ _).trans ht
  rw [mul_assoc,centered_identity hL,box_integral hcd hz hf htf,transformed,← mul_assoc,
    ← Complex.ofReal_mul,show √L*ρ*L = √L*L*ρ by ring]
  rfl

theorem affine_continuous (r : ℝ) (y : Plane) : Continuous (affine r y) :=
  by unfold affine; fun_prop

theorem affine_compact {r : ℝ} (hr : 0 < r) (y : Plane) {T : Set Plane} (hT : IsCompact T) :
    IsCompact (affine r y ⁻¹' T) := by
  let e : Plane ≃ₜ Plane :=
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).trans (Homeomorph.addLeft y)
  exact e.isCompact_preimage.mpr hT

theorem scaled_support (hL : 0 < L) {T : Set Plane} (hT : IsCompact T)
    (hA : Function.support A ⊆ T) (y : Plane) :
    HasCompactSupport (scaledAmp L y A) ∧
      tsupport (scaledAmp L y A) ⊆ affine (√L) y ⁻¹' T := by
  have ht := affine_compact (Real.sqrt_pos.mpr hL) y hT
  have hs : Function.support (scaledAmp L y A) ⊆ affine (√L) y ⁻¹' T := fun _ h => hA h
  exact ⟨HasCompactSupport.of_support_subset_isCompact ht hs,ht.isClosed.closure_subset_iff.mpr hs⟩

end Flandrin.OpposingTemporal.Stationary
