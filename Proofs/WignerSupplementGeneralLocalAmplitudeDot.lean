module
public import WignerSupplementGeneralLiteralEndpointsDot
public import WignerSupplementGeneralLineOrbitDot

@[expose] public section

/-! Local smooth amplitudes, as well as globally smooth amplitudes,
are permitted. The cutoff is selected before the derivative budget,
the finite mask and its modulations. This is only a local extension
step; it does not add an analytic scalar-Radon theorem. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin.Graph MeasureTheory Set Filter Metric
open scoped ContDiff Topology

theorem paperLocalAmplitude_extend_dot (A : ℝ × ℝ → ℂ) (R : ℝ) (hR : 0 < R)
    (hA : ContDiffOn ℝ ∞ A (Metric.ball (0:ℝ × ℝ) R)) :
    ∃ B : ℝ × ℝ → ℂ, ContDiff ℝ ∞ B ∧
      ∀ p : ℝ × ℝ, |p.1| ≤ R/2 → |p.2| ≤ R/2 → B p = A p := by
  let χ : ContDiffBump (0:ℝ × ℝ) := ⟨R/2,3*R/4,by positivity,by linarith⟩
  let B := fun p : ℝ × ℝ => (χ p:ℂ)*A p
  have hχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (χ p:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hSmooth : ContDiff ℝ ∞ B := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ Metric.ball (0:ℝ × ℝ) R
    · exact hχ.contDiffAt.mul ((hA p hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp))
    · have hp' : p ∈ (Metric.closedBall (0:ℝ × ℝ) (3*R/4))ᶜ := by
        intro h
        exact hp (Metric.closedBall_subset_ball (by linarith) h)
      have he : (fun _ : ℝ × ℝ => (0:ℂ)) =ᶠ[𝓝 p] B := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp'] with z hz
        have hχz : χ z = 0 := by
          by_contra hn
          have h : z ∈ Function.support (χ : ℝ × ℝ → ℝ) := hn
          rw [χ.support_eq] at h
          exact hz (Metric.ball_subset_closedBall h)
        simp [B,hχz]
      exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq he.symm
  refine ⟨B,hSmooth,?_⟩
  intro p hx hy
  have hχ₁ : χ p = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hx hy)
  simp [B,hχ₁]

/-- Compact-parametric one-axis amplitude need only be continuous
on the uniform local interval. The full analytic theorem supplies
the scalar estimate and the uniform local interval; no artificial
global amplitude regularity is needed for the actual integral. -/
theorem generalLineProfile_integrable_local_dot (r R : ℝ) (hr : 0 < r) (hrR : 2*r ≤ R)
    (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ) {J : ℕ → ℝ}
    (hψ : ∀ j ∈ s, PaperDyadicBumpDot J (ψ j))
    (a : ℝ) (A : ℝ → ℂ) (hA : ContinuousOn A (Icc (-R) R)) :
    Integrable (generalLineProfileDot r s ψ a A) volume := by
  let B := fun t : ℝ => A (localClipDot R t)
  have hR : 0 ≤ R := (by positivity : 0 ≤ 2*r).trans hrR
  have hB : Continuous B := continuousOn_univ.mp
    (hA.comp (localClip_continuous_dot R).continuousOn
      (fun t _ => localClip_mem_dot hR t))
  have hEq : generalLineProfileDot r s ψ a B = generalLineProfileDot r s ψ a A := by
    funext t
    by_cases ht : |t| ≤ 2*r
    · have he : B t = A t := by
        unfold B
        rw [localClip_eq_dot (abs_le.mp (ht.trans hrR))]
      simp only [generalLineProfileDot,he]
    · have hBz : generalLineProfileDot r s ψ a B t = 0 := by
        by_contra hn
        exact ht (generalLineProfile_support_dot r hr s ψ hψ a B hn)
      have hAz : generalLineProfileDot r s ψ a A t = 0 := by
        by_contra hn
        exact ht (generalLineProfile_support_dot r hr s ψ hψ a A hn)
      rw [hBz,hAz]
  rw [←hEq]
  exact generalLineProfile_integrable_dot r hr s ψ hψ a B hB

#print axioms paperLocalAmplitude_extend_dot
#print axioms generalLineProfile_integrable_local_dot
end Wigner.SupplementPV

namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set Matrix
open scoped ContDiff Matrix.Norms.Operator

/-- The amplitude may be defined and smooth merely on an open
neighborhood of the origin. The actual original kernel sees only
that neighborhood. -/
theorem general_physical_original_local_amplitude_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hScalar : GeneralSymplecticProductScalarPrincipleDot d)
    (A : ℝ × ℝ → ℂ) (R : ℝ) (hR : 0 < R)
    (hA : ContDiffOn ℝ ∞ A (Metric.ball (0:ℝ × ℝ) R)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          (∀ u, Integrable (fun p : ℝ × ℝ =>
            paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) volume ∧
            F u = ∫ p : ℝ × ℝ,
              paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) ∧
          ‖F‖ ≤ M := by
  obtain ⟨B,hB,hEq⟩ := paperLocalAmplitude_extend_dot A R hR hA
  obtain ⟨r₁,hr₁,h⟩ := general_physical_original_from_scalar_principle_dot hd hp hq hScalar
  refine ⟨min r₁ (R/4),by positivity,?_⟩
  intro J
  obtain ⟨M,hM,h'⟩ := h J B hB
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b
  obtain ⟨F,hF,hFnorm⟩ := h' r hr (hrr.trans (min_le_left _ _)) s ψ χ hψ hχ a b
  refine ⟨F,?_,hFnorm⟩
  intro u
  have he (p : ℝ × ℝ) :
      paperOriginalArrayKernelDot s r a b ψ χ p • (B p • localPhysical P Q p u) =
      paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u) := by
    by_cases hz : paperOriginalArrayKernelDot s r a b ψ χ p = 0
    · simp [hz]
    obtain ⟨h1,h2⟩ := paperOriginalArrayKernel_support_dot s r a b (paperDyadicBudgetDot J)
      hr ψ χ (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump) hz
    have hrR := hrr.trans (min_le_right r₁ (R/4))
    rw [hEq p (by linarith) (by linarith)]
  exact ⟨(hF u).1.congr (Filter.Eventually.of_forall he),
    (hF u).2.trans (integral_congr_ae (Filter.Eventually.of_forall he))⟩

#print axioms general_physical_original_local_amplitude_dot
end Flandrin.Graph
