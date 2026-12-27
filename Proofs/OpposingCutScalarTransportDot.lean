module
public import PaperOneScalarCommonBoundDot
public import PaperOneCanonicalParabolaScalar
public import OpposingCutConvexDot
public import OpposingGlobalAssemblyDot
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Tactic

@[expose] public section

/-! Dimension-one global transport, distinct from the graph estimate.
The scalar/Fin1 measure and Wigner identities are reused verbatim
from the existing canonical-parabola bridge. This extends them to
all opposing cuts, not their parabolic special case; the actual
paperCutOperator has exactly the scalar representative's operator
norm. The genuine uniform scalar convex bound remains an explicit
input, to be proved by the planar graph team. No j=3 caustic argument. -/
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Complex Set Filter
open Flandrin.InverseCutoff Wigner.PaperOneScalarCommon
open scoped SchwartzMap ComplexInnerProductSpace ComplexConjugate

/-- The inverse of the existing measure-preserving scalar evaluation. -/
theorem scalarQuadEval_symm_mp_dot :
    MeasurePreserving scalarQuadEvalDot.symm (volume : Measure ℝ)
      (volume : Measure (Fin 1 → ℝ)) :=
  MeasurePreserving.symm scalarQuadEvalDot scalarQuadEval_mp_dot

/-- The actual scalar-domain lift, on all L² vectors. -/
def scalarQuadIsometryDot : ScalarWaveDot →ₗᵢ[ℂ] PhysicalH 1 :=
  Lp.compMeasurePreservingₗᵢ ℂ scalarQuadEvalDot scalarQuadEval_mp_dot

theorem scalarQuadIsometry_surjective_dot : Function.Surjective scalarQuadIsometryDot := by
  intro F
  refine ⟨Lp.compMeasurePreserving scalarQuadEvalDot.symm scalarQuadEval_symm_mp_dot F,?_⟩
  change Lp.compMeasurePreserving scalarQuadEvalDot scalarQuadEval_mp_dot
    (Lp.compMeasurePreserving scalarQuadEvalDot.symm scalarQuadEval_symm_mp_dot F) = F
  have h := Lp.compMeasurePreserving_comp_apply F scalarQuadEval_symm_mp_dot scalarQuadEval_mp_dot
  rw [← h]
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving F _).trans ?_
  filter_upwards with t
  simp

def scalarQuadIsoDot : ScalarWaveDot ≃ₗᵢ[ℂ] PhysicalH 1 :=
  LinearIsometryEquiv.ofSurjective scalarQuadIsometryDot scalarQuadIsometry_surjective_dot

theorem scalarQuadIso_apply_schwartz_dot (u : 𝓢(ℝ,ℂ)) :
    scalarQuadIsoDot (u.toLp 2 (volume : Measure ℝ)) = scalarQuadLiftDot u := rfl

theorem scalarSchwartz_dense_dot :
    DenseRange (fun u : 𝓢(ℝ,ℂ) => u.toLp 2 (volume : Measure ℝ)) := by
  exact
    (SchwartzMap.denseRange_toLpCLM (E:=ℝ) (F:=ℂ) (μ:=(volume : Measure ℝ))
      (p:=2) (by norm_num))

theorem scalarQuadLift_dense_dot : DenseRange scalarQuadLiftDot := by
  have h := scalarQuadIsoDot.surjective.denseRange.comp scalarSchwartz_dense_dot
    scalarQuadIsoDot.continuous
  simpa only [Function.comp_def,scalarQuadIso_apply_schwartz_dot] using h

/-- The same existing phase measurable equivalence is real linear. -/
def scalarQuadPhaseLinearDot : PhaseX 1 →ₗ[ℝ] ℂ :=
  Complex.equivRealProdLm.symm.toLinearMap.comp (LinearMap.proj (R:=ℝ) (0 : Fin 1))

theorem scalarQuadPhaseLinear_apply_dot (x : PhaseX 1) :
    scalarQuadPhaseLinearDot x = scalarQuadPhaseDot x := rfl

def scalarOpposingRegionDot (ε R : ℝ) : Set ℂ :=
  scalarQuadPhaseDot '' paperCut (d:=1) ε R

theorem scalarOpposingRegion_preimage_dot (ε R : ℝ) :
    scalarQuadPhaseDot ⁻¹' scalarOpposingRegionDot ε R =
      paperCut (d:=1) ε R :=
  Set.preimage_image_eq _ scalarQuadPhaseDot.injective

theorem scalarOpposingRegion_convex_dot (ε : ℝ) {R : ℝ} (hR : 0≤R) :
    Convex ℝ (scalarOpposingRegionDot ε R) := by
  have h := (paperCut_convex (d:=1) ε hR).linear_image scalarQuadPhaseLinearDot
  have he : (scalarQuadPhaseLinearDot : PhaseX 1 → ℂ) = scalarQuadPhaseDot :=
    funext scalarQuadPhaseLinear_apply_dot
  rw [he] at h
  exact h

/-- Common literal scalar expression equals the actual Fin1 physical
Wigner pair on Schwartz lifts, all phases. -/
theorem scalarQuadLift_wigner_common_dot (u v : 𝓢(ℝ,ℂ)) (x : PhaseX 1) :
    wignerPhase (scalarQuadLiftDot u) (scalarQuadLiftDot v) x =
      scalarAngularWignerDot u v (scalarQuadPhaseDot x) := by
  rw [scalarQuadLift_wigner_dot,quadWigner1_angular_formula_dot] <;> rfl

/-- Exact Lebesgue change of variables for the actual opposing cut,
with no dimension-one measure or Fourier normalization factor. -/
theorem scalarOpposing_integral_dot (ε R : ℝ) (u v : 𝓢(ℝ,ℂ)) :
    (∫ z in scalarOpposingRegionDot ε R, scalarAngularWignerDot u v z) =
      ∫ x in paperCut (d:=1) ε R,
        wignerPhase (scalarQuadLiftDot u) (scalarQuadLiftDot v) x ∂phaseVolume 1 := by
  have h := scalarQuadPhase_mp_dot.setIntegral_preimage_emb
    scalarQuadPhaseDot.measurableEmbedding (scalarAngularWignerDot u v)
    (scalarOpposingRegionDot ε R)
  rw [← h,scalarOpposingRegion_preimage_dot]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (scalarQuadLift_wigner_common_dot u v x).symm

/-- The exact finite-volume physical operator has the all-L² pairing.
This uses the existing finite-representative theorem and its checked
uniqueness, not an additional global L¹ assumption on arbitrary waves. -/
theorem paperCutOperator_all_pair_dot {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0<R)
    (F G : PhysicalH d) :
    (∫ x in paperCut (d:=d) ε R, wignerPhase F G x ∂phaseVolume d) =
      ⟪G,paperCutOperator ε hR F⟫ := by
  haveI : IsFiniteMeasure ((phaseVolume d).restrict (paperCut (d:=d) ε R)) :=
    common_shear_finite ε R hR.le
  obtain ⟨A,hA,hpair⟩ := finite_physical_cut_operator (paperCut (d:=d) ε R)
  have hEq : paperCutOperator (d:=d) ε hR = A :=
    representsCut_unique (paperCutOperator_represents ε hR) (fun F G _ => hpair F G)
  simpa only [hEq] using hpair F G

theorem paperCutOperator_selfadjoint_dot {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0<R) :
    IsSelfAdjoint (paperCutOperator (d:=d) ε hR) :=
  representsCut_selfadjoint (paperCutOperator_represents ε hR)

/-- Conjugate the actual physical operator by the true L² isometric
equivalence, not an abstract existence statement for a representative. -/
def scalarOpposingOperatorDot (ε : ℝ) {R : ℝ} (hR : 0<R) :
    ScalarWaveDot →L[ℂ] ScalarWaveDot :=
  scalarQuadIsoDot.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((paperCutOperator (d:=1) ε hR).comp
      scalarQuadIsoDot.toContinuousLinearEquiv.toContinuousLinearMap)

theorem scalarOpposingOperator_lift_dot (ε : ℝ) {R : ℝ} (hR : 0<R) (f : ScalarWaveDot) :
    scalarQuadIsoDot (scalarOpposingOperatorDot ε hR f) =
      paperCutOperator (d:=1) ε hR (scalarQuadIsoDot f) := by
  change scalarQuadIsoDot (scalarQuadIsoDot.symm
    (paperCutOperator (d:=1) ε hR (scalarQuadIsoDot f))) = _
  exact scalarQuadIsoDot.apply_symm_apply _

/-- There is no loss in transferring the operator norm. -/
theorem scalarOpposingOperator_norm_dot (ε : ℝ) {R : ℝ} (hR : 0<R) :
    ‖scalarOpposingOperatorDot ε hR‖ = ‖paperCutOperator (d:=1) ε hR‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    have h := (paperCutOperator (d:=1) ε hR).le_opNorm (scalarQuadIsoDot f)
    simpa only [← scalarOpposingOperator_lift_dot ε hR f,
      LinearIsometryEquiv.norm_map] using h
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro F
    obtain ⟨f,rfl⟩ := scalarQuadIsoDot.surjective F
    have h := (scalarOpposingOperatorDot ε hR).le_opNorm f
    rw [← scalarOpposingOperator_lift_dot ε hR f]
    simpa only [LinearIsometryEquiv.norm_map] using h

theorem scalarOpposingOperator_pair_dot (ε : ℝ) {R : ℝ} (hR : 0<R)
    (u v : 𝓢(ℝ,ℂ)) :
    (∫ z in scalarOpposingRegionDot ε R, scalarAngularWignerDot u v z) =
      ⟪v.toLp 2 (volume : Measure ℝ),
        scalarOpposingOperatorDot ε hR (u.toLp 2 (volume : Measure ℝ))⟫ := by
  rw [scalarOpposing_integral_dot,paperCutOperator_all_pair_dot ε hR]
  rw [← scalarQuadIso_apply_schwartz_dot u,← scalarQuadIso_apply_schwartz_dot v,
      ← scalarOpposingOperator_lift_dot ε hR,LinearIsometryEquiv.inner_map_map]

/-- Any bounded planar representative of the same actual scalar
pairings is precisely the conjugated physical operator. Therefore
the equality of operator norms is not tied to a representation choice. -/
theorem scalarOpposingOperator_unique_dot (ε : ℝ) {R : ℝ} (hR : 0<R)
    (A : ScalarWaveDot →L[ℂ] ScalarWaveDot)
    (hA : ∀ u v : 𝓢(ℝ,ℂ),
      (∫ z in scalarOpposingRegionDot ε R, scalarAngularWignerDot u v z) =
        ⟪v.toLp 2 (volume : Measure ℝ),A (u.toLp 2 (volume : Measure ℝ))⟫) :
    A = scalarOpposingOperatorDot ε hR := by
  apply ContinuousLinearMap.ext
  intro f
  refine scalarSchwartz_dense_dot.induction_on f (isClosed_eq A.continuous
    (scalarOpposingOperatorDot ε hR).continuous) ?_
  intro u
  apply ext_inner_left ℂ
  intro g
  refine scalarSchwartz_dense_dot.induction_on g
    (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) ?_
  intro v
  rw [← hA u v,scalarOpposingOperator_pair_dot ε hR]

/-- A diagonal bound on a genuine dense family of scalar Schwartz
lifts controls the exact physical norm with the SAME constant, by the
self-adjoint Rayleigh formula. This is not merely a coarse existence
statement. -/
theorem paperCutOperator_norm_le_from_scalar_diagonal_dot (ε : ℝ) {R C : ℝ}
    (hR : 0<R) (hC : 0≤C)
    (hQ : ∀ u : 𝓢(ℝ,ℂ),
      ‖∫ z in scalarOpposingRegionDot ε R, scalarAngularWignerDot u u z‖ ≤
        C*‖u.toLp 2 (volume : Measure ℝ)‖^2) :
    ‖paperCutOperator (d:=1) ε hR‖ ≤ C := by
  let A := paperCutOperator (d:=1) ε hR
  have htest (u : 𝓢(ℝ,ℂ)) :
      ‖⟪scalarQuadLiftDot u,A (scalarQuadLiftDot u)⟫‖ ≤ C*‖scalarQuadLiftDot u‖^2 := by
    rw [show A = paperCutOperator (d:=1) ε hR from rfl,
      ← paperCutOperator_all_pair_dot ε hR,
      ← scalarOpposing_integral_dot,scalarQuadLift_norm_dot]
    exact hQ u
  have hc : IsClosed {f : PhysicalH 1 | ‖⟪f,A f⟫‖ ≤ C*‖f‖^2} :=
    isClosed_le (continuous_id.inner A.continuous).norm
      (continuous_const.mul (continuous_norm.pow 2))
  have hall (f : PhysicalH 1) : ‖⟪f,A f⟫‖ ≤ C*‖f‖^2 :=
    scalarQuadLift_dense_dot.induction_on f hc htest
  have hSA : IsSelfAdjoint A := paperCutOperator_selfadjoint_dot ε hR
  change ‖A‖ ≤ C
  rw [A.norm_eq_iSup_rayleighQuotient
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA)]
  apply ciSup_le
  intro f
  by_cases hf : f=0
  · simpa [hf] using hC
  have hp : 0<‖f‖^2 := pow_pos (norm_pos_iff.mpr hf) 2
  rw [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ ‖⟪A f,f⟫‖ := Complex.abs_re_le_norm _
    _ = ‖conj ⟪f,A f⟫‖ := congrArg norm (inner_conj_symm (A f) f).symm
    _ = ‖⟪f,A f⟫‖ := Complex.norm_conj _
    _ ≤ _ := hall f

/-- Dimension one of Supplement Theorem 4.1 from the separately
proved, uniform, actual scalar convex Wigner bound. The same C works
for every R and ε. No j=3 case or region-dependent C is fabricated. -/
theorem oneDimensionalOpposingUniform_from_scalar_convex_dot
    (h : UniformScalarConvexDiagonalBoundDot) (ε : ℝ) :
    OneDimensionalOpposingUniform ε := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro R hR
  exact paperCutOperator_norm_le_from_scalar_diagonal_dot ε hR hC
    (h (scalarOpposingRegionDot ε R) (scalarOpposingRegion_convex_dot ε hR.le))

#print axioms scalarQuadIsoDot
#print axioms scalarQuadLift_dense_dot
#print axioms scalarOpposingRegion_convex_dot
#print axioms scalarOpposing_integral_dot
#print axioms scalarOpposingOperator_norm_dot
#print axioms scalarOpposingOperator_pair_dot
#print axioms scalarOpposingOperator_unique_dot
#print axioms paperCutOperator_norm_le_from_scalar_diagonal_dot
#print axioms oneDimensionalOpposingUniform_from_scalar_convex_dot
end Flandrin.OpposingGlobal
