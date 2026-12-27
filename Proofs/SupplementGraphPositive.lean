module
public import SupplementGraphAxis

@[expose] public section

/-! # Exact Weyl formula on every positive quadratic axis -/
noncomputable section
namespace Flandrin.Graph
open Complex FixedCount FixedCount.Oscillator MeasureTheory Wigner.SupplementPV
open scoped ComplexInnerProductSpace Matrix

variable {d : ℕ} {Q : Matrix (JIx d) (JIx d) ℝ}

def chirp (Q : Matrix (JIx d) (JIx d) ℝ) (t : ℝ) (x : PhaseX d) : ℂ :=
  exp (↑(-t * qdot Q (splitP d x) (splitP d x)) * I)

def Frame.axis (f : Frame Q) (t : ℝ) : Lift d :=
  (f.unitary.trans (supplementAxisUnitaryDot (fun i => -f.rates i*t))).trans f.unitary.symm

def Frame.factor (f : Frame Q) (t : ℝ) :=
  ∏ i, Real.sqrt (1 + (f.rates i*t)^2)

theorem Frame.factor_pos (f : Frame Q) (t : ℝ) : 0 < f.factor t :=
  Finset.prod_pos fun i _ => by positivity

theorem Frame.chirp_pullback (f : Frame Q) (t : ℝ) (x : PhaseX d) :
    chirp Q t (sympP (frameMat f.data) f.symplectic x) =
      radialSymbol (fun i => -f.rates i*t) x := by
  rw [chirp,sympP_apply,LinearEquiv.apply_symm_apply,f.pullback,radialSymbol,
    quadraticWindow,Finset.mul_sum]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  change -t * (f.rates i * ((x i).1 ^ 2 + (x i).2 ^ 2)) = _
  ring

theorem Frame.axis_pair (f : Frame Q) (t : ℝ) {F G : PhysicalH d}
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    (f.factor t:ℂ) * (∫ x, chirp Q t x * wignerPhase F G x ∂phaseVolume d) =
      ⟪G,f.axis t F⟫ := by
  have he : (f.factor t:ℂ) = supplementAxisNormScalarDot (fun i => -f.rates i*t) := by
    simp [factor,supplementAxisNormScalarDot,neg_mul]
  have hcov (x : PhaseX d) :
      wignerPhase F G (sympP (frameMat f.data) f.symplectic x) =
        wignerPhase (f.unitary F) (f.unitary G) x :=
    (f.covariance F G (splitP d x)).symm
  have hm := sympP_preserving (frameMat f.data) f.symplectic
  have hi : MeasurableEmbedding (sympP (frameMat f.data) f.symplectic) :=
    (sympP _ f.symplectic).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [he,←hm.integral_comp hi]
  simp_rw [f.chirp_pullback,hcov]
  rw [radial_unitary _ (f.schwartz hF) (f.schwartz hG)]
  change ⟪f.unitary G,supplementAxisUnitaryDot (fun i => -f.rates i*t) (f.unitary F)⟫ =
    ⟪G,f.unitary.symm (supplementAxisUnitaryDot (fun i => -f.rates i*t) (f.unitary F))⟫
  rw [←f.unitary.inner_map_map G,f.unitary.apply_symm_apply]

theorem Frame.axis_mode (f : Frame Q) (t : ℝ) (k : Fin d → ℕ) :
    f.axis t (f.unitary.symm (physicalHermite k)) =
      exp (-((∑ i, (((2*k i+1:ℕ):ℂ)*(Real.arctan (f.rates i*t):ℂ)))*I)) •
        f.unitary.symm (physicalHermite k) := by
  change f.unitary.symm (supplementAxisUnitaryDot (fun i => -f.rates i*t)
    (f.unitary (f.unitary.symm (physicalHermite k)))) = _
  rw [f.unitary.apply_symm_apply,supplementNegativeAxisUnitary_hermite_dot,map_smul]

#print axioms Frame.axis_pair
#print axioms Frame.axis_mode
end Flandrin.Graph
