module
public import OpposingWideOperator
public import OpposingRetainedAssembly
public import OpposingLowActualMask

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped Real ComplexConjugate ComplexInnerProductSpace

/-- The physical kernel in both normalized Cartesian variables, before
the Jacobian factor from the two unitary dilations. -/
def exteriorKernel (e M q : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ)
    (X Y : Four) (p : ℝ × ℝ) : ℂ :=
  lowWeight e M j χ m p *
    gaussianKernel (shearB e) (Wigner.Opposing.Tube.frequency (1/M) p.1) p.2 (cartX M X) (cartY M q Y)

/-- It suffices to estimate the actual scalar integral, on the
complement of the two windows. No estimate is required on their union. -/
def ExteriorKernelBounds (e L l c s a R T : ℝ) (j : ℕ) (χ : ℝ → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (M q : ℝ), 1 ≤ M → 0 < q → q ≤ 4*l → 1 ≤ M*q →
    ∀ X Y : Four, exteriorMask s a R T Y X ≠ 0 →
    ‖∫ p, exteriorKernel e M q j χ
      (actualShell e M (1/2) l L c (fun τ => retainedCut (τ/l)) q) X Y p‖ ≤
      D/(M*q)^3 * wideDecay X * wideDecay Y

theorem exterior_kernel_measurable {e M : ℝ} (he : 0 < e) (hM : 0 < M)
    (q : ℝ) (j : ℕ) {χ : ℝ → ℝ} (hχ : Continuous χ) {m : ℝ × ℝ → ℂ} (hm : Measurable m) :
    Measurable (fun z : (ℝ × ℝ) × Four × Four =>
      exteriorKernel e M q j χ m z.2.2 z.2.1 z.1) := by
  have hT := (globalTubeWeight_continuous he (one_div_pos.mpr hM) M j).measurable
  have hG : Measurable (fun z : (ℝ × ℝ) × Four × Four =>
      gaussianKernel (shearB e) (Wigner.Opposing.Tube.frequency (1/M) z.1.1) z.1.2
        (cartX M z.2.2) (cartY M q z.2.1)) := by
    unfold gaussianKernel exponent coeffA coeffB coeffC squareNorm scalarProd
      uMinus uPlus cartX cartY coord Wigner.Opposing.Tube.frequency
    fun_prop
  exact (((hm.comp measurable_fst).mul (Complex.measurable_ofReal.comp
    ((hχ.comp (tubeCoordinate_continuous e)).measurable.comp measurable_fst))).mul
      (hT.comp measurable_fst)).mul hG

#print axioms exterior_kernel_measurable
end Flandrin.OpposingShell
