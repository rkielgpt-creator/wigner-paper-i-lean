module
public import OpposingSmallScalerTest
public import OpposingSmallSymbol

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open FixedCount Complex MeasureTheory Filter FourierTransform Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}

/-- The frequency-side identification is exactly the spatial dilation.
The proof first compares the two Fourier integrals, then uses unitarity
to identify their positive normalization constants. -/
theorem scaler_position (hR : 0 < R) (f : PhysicalH d) :
    scaler d hR f = positionScaler d hR f := by
  let e : 𝓢(Xspace d,ℂ) →L[ℝ] PhysicalH d := SchwartzMap.toLpCLM ℝ ℂ 2 volume
  have hd : DenseRange e := by
    unfold e
    apply SchwartzMap.denseRange_toLpCLM
    norm_num
  have hs : range e ⊆ {v : PhysicalH d | scaler d hR v = positionScaler d hR v} := by
    rintro _ ⟨g,rfl⟩
    exact scaler_schwartz hR g
  exact closure_minimal hs
    (isClosed_eq (scaler d hR).continuous (positionScaler d hR).continuous) (hd f)

theorem scaler_ae (hR : 0 < R) (f : PhysicalH d) :
    ∀ᵐ x ∂volume, scaler d hR f x =
      (Real.sqrt (jacSpace (scalePosition d hR)):ℂ) * f ((√R) • x.ofLp) := by
  rw [scaler_position]
  exact positionScaler_ae hR f

theorem normalized_physical_shell (d : ℕ) (hR : 0 < R) (hq : 0 < q)
    (ε : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Shell (R*q) (shellInner ε a) (normalized (positionScaler d hR)
      (transform d ε ((annularMask a b).physical d (q*√R)).position)) := by
  have h : scaler d hR = positionScaler d hR := by
    ext f : 1
    exact scaler_position hR f
  rw [← h]
  exact normalized_annular_shell _ hR hq ε ha b

#print axioms scaler_position
#print axioms scaler_ae
#print axioms normalized_physical_shell
end Flandrin.OpposingCutoff.Small
