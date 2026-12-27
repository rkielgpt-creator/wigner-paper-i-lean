module
public import WignerSupplementGeneralOrderedSchurDot
public import WignerSupplementLocalFourierAmplitudeDot

@[expose] public section

/-! A fixed arbitrary smooth amplitude is inserted by the same
checked Fourier L¹ theorem, with a compact cutoff equal to one on
all actual dyadic supports. No profile dependence or character
frequency enters its Schwartz extension. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin Flandrin.Graph MeasureTheory Set
open scoped ContDiff SchwartzMap FourierTransform ComplexInnerProductSpace Topology

theorem paperSmoothAmplitude_schwartz_dot (r₀ : ℝ) (hr₀ : 0 < r₀)
    (A : ℝ × ℝ → ℂ) (hA : ContDiff ℝ ∞ A) :
    ∃ μ : 𝓢(LocalFourierPlaneDot,ℂ),
      ∀ p : ℝ × ℝ, |p.1| ≤ 2*r₀ → |p.2| ≤ 2*r₀ →
        μ (WithLp.toLp 2 p) = A p := by
  let χ : ContDiffBump (0:LocalFourierPlaneDot) :=
    ⟨4*r₀,5*r₀,by positivity,by linarith⟩
  have hf : ContDiff ℝ ∞ (fun z : LocalFourierPlaneDot => (WithLp.ofLp z).1) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).contDiff
  have hg : ContDiff ℝ ∞ (fun z : LocalFourierPlaneDot => (WithLp.ofLp z).2) :=
    (WithLp.sndL 2 ℝ ℝ ℝ).contDiff
  have hA' : ContDiff ℝ ∞ (fun z : LocalFourierPlaneDot => A (WithLp.ofLp z)) :=
    hA.comp (hf.prodMk hg)
  have hχ : ContDiff ℝ ∞ (fun z : LocalFourierPlaneDot => (χ z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hcs : HasCompactSupport (fun z : LocalFourierPlaneDot => (χ z : ℂ)) := by
    change HasCompactSupport (Complex.ofRealCLM ∘ (χ : LocalFourierPlaneDot → ℝ))
    exact χ.hasCompactSupport.comp_left rfl
  let f := fun z : LocalFourierPlaneDot => (χ z : ℂ)*A (WithLp.ofLp z)
  have hfc : HasCompactSupport f := hcs.mul_right
  have hfs : ContDiff ℝ ∞ f := hχ.mul hA'
  let μ := hfc.toSchwartzMap hfs
  refine ⟨μ,?_⟩
  intro p hx hy
  have hn := localFourierPlane_square_norm_dot (R:=8*r₀) (by positivity)
    (show |p.1| ≤ 8*r₀/4 by linarith) (show |p.2| ≤ 8*r₀/4 by linarith)
  have hχ₁ : χ (WithLp.toLp 2 p) = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖(WithLp.toLp 2 p : LocalFourierPlaneDot)‖ ≤ 4*r₀
    linarith)
  change (χ (WithLp.toLp 2 p):ℂ)*A p = A p
  rw [hχ₁,Complex.ofReal_one,one_mul]

#print axioms paperSmoothAmplitude_schwartz_dot
end Wigner.SupplementPV

namespace Flandrin.Graph
open Wigner.SupplementPV Flandrin.InverseCutoff Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator ComplexInnerProductSpace ContDiff SchwartzMap Topology

theorem general_ordered_physical_weighted_bound_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hscalar : GeneralSpScalarInputDot P Q) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ (a b : ℝ) (v u : PhysicalH d),
        ‖paperArrayCoefficientDot (absoluteOrderedMaskDot s) r a b
          (ψ ∘ gapIndex) (χ ∘ gapIndex)
          (fun p => A p * ⟪v,localPhysical P Q p u⟫)‖ ≤ M*‖v‖*‖u‖ := by
  obtain ⟨r₀,U,hr₀,hU,hPair,hBound⟩ :=
    general_ordered_physical_mask_norm_dot hd hp hq hscalar
  refine ⟨r₀,hr₀,?_⟩
  intro J A hA
  obtain ⟨B,hB,hNorm⟩ := hBound J
  obtain ⟨μ,hμ⟩ := paperSmoothAmplitude_schwartz_dot r₀ hr₀ A hA
  let D := ∫ ξ, ‖localFourierDensityDot μ ξ‖
  have hD : 0 ≤ D := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨D*B,mul_nonneg hD hB,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b v u
  let Pbudget := paperDyadicBudgetDot J
  have hψ' : ∀ p ∈ s, LocalBump (ψ p) Pbudget := fun p hp => (hψ p hp).localBump
  have hχ' : ∀ p ∈ s, LocalBump (χ p) Pbudget := fun p hp => (hχ p hp).localBump
  have hNorm' : ∀ a b : ℝ, ‖finiteLocalMaskCLMDot U s ψ χ Pbudget a b r hU hψ' hχ'‖ ≤ B :=
    fun a b => hNorm r hr hrr s ψ χ hψ hχ a b
  have hFourier := finiteLocalMaskSchwartzAmplitude_bound_dot U s ψ χ Pbudget r B hB hU
    hψ' hχ' hNorm' μ a b v u
  let F := fun p : ℝ × ℝ => A p * ⟪v,U p.1 p.2 u⟫
  let f := fun p : ℝ × ℝ => A p * ⟪v,localPhysical P Q p u⟫
  have hFc : Continuous F := hA.continuous.mul (continuous_const.inner (hU u))
  have he (p : ℝ × ℝ) (hx : |p.1| ≤ 2*r) (hy : |p.2| ≤ 2*r) : F p = f p := by
    dsimp [F,f]
    rw [hPair p (by linarith) (by linarith)]
    rfl
  have hPack := paperOrderedMaskCoeff_eq_local_array_dot s ψ χ F f Pbudget a b r hr hψ' hχ' hFc he
  have hAmp :
      (∫ z : MaskPoint s, μ (WithLp.toLp 2 (maskArgs r z.1 z.2)) *
        (maskKernel s ψ χ a b r z * ⟪v,U (maskArgs r z.1 z.2).1 (maskArgs r z.1 z.2).2 u⟫)
        ∂maskMeasure s) =
      ∫ z : MaskPoint s, maskKernel s ψ χ a b r z * F (maskArgs r z.1 z.2) ∂maskMeasure s := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : maskKernel s ψ χ a b r z = 0
    · simp [hz]
    have hsmall := maskArgs_small hr z.1
      (maskWeight_support (hψ' z.1 z.1.2) (hχ' z.1 z.1.2) a b r hz)
    rw [hμ _ (by linarith [hsmall.1]) (by linarith [hsmall.2])]
    dsimp only [F]
    ring
  rw [hAmp,hPack] at hFourier
  exact hFourier.trans_eq (by dsimp [D]; ring)

#print axioms general_ordered_physical_weighted_bound_dot
end Flandrin.Graph
