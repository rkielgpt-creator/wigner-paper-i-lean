module
public import WignerSupplementOneAxisAmplitudeArrayDot
public import WignerSupplementOneAxisSphereBoundaryDot
public import SupplementGraphLineConclusion

@[expose] public section

/-! # Literal ActualLineEstimate for the opposing one-axis curve

This is the author's exact specialized consumer, not the generic
LocalStreetLine principle. Every finite lineArray is controlled
in the actual additive Haar M×ℝ representation, with actual
lineAmplitude; the pointwise raw StreetEstimate follows from
the shared raw L² identity and genuine support/mass hypotheses.
The only parameter assumption is e≠0, supplied by the paper's
positive opposing shear. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet Wigner.SupplementPV
  MeasureTheory Set Filter Metric Complex
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet Topology ENNReal InnerProductSpace ComplexConjugate BigOperators

section RawLine
variable (e a:ℝ) (ha:0≤a)
  (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
    IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
  (u:sphere (0:ℝ×ℝ) 1)

def lineRawRightMap (t:ℝ) (x:LineAmbient) : LineAmbient :=
  lineModeProduct x (lineActualCurveUnit e a ha hreg u t).1

theorem lineRawRightMap_preserves_dot (t:ℝ) :
    MeasurePreserving (lineRawRightMap e a ha hreg u t) lineAmbientMeasure lineAmbientMeasure :=
  lineAmbientRight_preserves_dot (lineActualCurveUnit e a ha hreg u t)

theorem lineRawRightMap_measurable_dot :
    Measurable (fun z:ℝ×LineAmbient=>lineRawRightMap e a ha hreg u z.1 z.2) := by
  have hC := (lineActualCurveUnit_continuous_dot e a ha hreg).comp'
    (show Continuous (fun t:ℝ => (u,t)) from by fun_prop)
  have hG:=continuous_subtypeVal.comp' (hC.comp' (continuous_fst : Continuous (@Prod.fst ℝ LineAmbient)))
  exact (show Continuous (fun z:ℝ×LineAmbient=>lineRawRightMap e a ha hreg u z.1 z.2) by
    unfold lineRawRightMap lineModeProduct
    fun_prop).measurable

theorem lineRawRightAction_exact_dot (t:ℝ) :
    rawRightActionDot lineAmbientMeasure (lineRawRightMap e a ha hreg u)
      (lineRawRightMap_preserves_dot e a ha hreg u) t=
      lineAmbientRightCLM (lineActualCurveUnit e a ha hreg u t) := rfl

theorem lineRawRightAction_strong_dot (w:LineAmbientH) :
    AEStronglyMeasurable (fun t:ℝ=>rawRightActionDot lineAmbientMeasure
      (lineRawRightMap e a ha hreg u) (lineRawRightMap_preserves_dot e a ha hreg u) t w) volume := by
  simp_rw [lineRawRightAction_exact_dot]
  have hi := (lineActualCurveUnit_continuous_dot e a ha hreg).comp'
    (show Continuous (fun t:ℝ => (u,t)) from by fun_prop)
  have hc := (lineAmbientRightCLM_continuous_dot w).comp' hi
  exact hc.aestronglyMeasurable

def lineRawCLM (K:ℝ→ℂ) (hK:Integrable K volume) : LineAmbientH→L[ℂ]LineAmbientH :=
  integratedKernelDot (rawRightKernelDot lineAmbientMeasure volume K hK
    (lineRawRightMap e a ha hreg u) (lineRawRightMap_preserves_dot e a ha hreg u)
    (lineRawRightAction_strong_dot e a ha hreg u))

theorem lineRawCLM_inner_dot (K:ℝ→ℂ) (hK:Integrable K volume) (v w:LineAmbientH) :
    ⟪v,lineRawCLM e a ha hreg u K hK w⟫_ℂ=
      ∫ t,K t*⟪v,lineAmbientRightCLM (lineActualCurveUnit e a ha hreg u t) w⟫_ℂ := by
  unfold lineRawCLM
  rw [integratedKernel_inner_dot]
  simp [rawRightKernelDot,lineRawRightAction_exact_dot]

theorem lineRawCLM_norm_dot (K:ℝ→ℂ) (hK:Integrable K volume) :
    ‖lineRawCLM e a ha hreg u K hK‖≤∫ t,‖K t‖ :=
  integratedKernel_norm_bound_dot _

theorem lineRawCLM_add_smul_dot (c:ℂ) (K R:ℝ→ℂ) (hK:Integrable K volume)
    (hR:Integrable R volume) :
    lineRawCLM e a ha hreg u (fun t=>c*K t+R t) ((hK.const_mul c).add hR)=
      c • lineRawCLM e a ha hreg u K hK + lineRawCLM e a ha hreg u R hR := by
  apply ContinuousLinearMap.ext
  intro w
  change _ = c • (lineRawCLM e a ha hreg u K hK w) + lineRawCLM e a ha hreg u R hR w
  have hVec (F:ℝ→ℂ) (hF: Integrable F volume) :=
    vectorKernelIntegrable_dot (rawRightKernelDot lineAmbientMeasure volume F hF
      (lineRawRightMap e a ha hreg u) (lineRawRightMap_preserves_dot e a ha hreg u)
      (lineRawRightAction_strong_dot e a ha hreg u)) w
  simp only [lineRawCLM,integratedKernel_apply_dot,rawRightKernelDot,lineRawRightAction_exact_dot,
    add_smul,mul_smul]
  rw [integral_add,integral_smul]
  · exact Integrable.smul c (hVec K hK)
  · exact hVec R hR

theorem lineRawAtom_eq_normalized_dot (ha':0<a) {δ:ℝ} (hδ:0<δ)
    {J:ℕ→ℝ} {ψ:ℝ→ℂ} (hψ:StreetBump a J ψ) :
    lineRawCLM e a ha hreg u (linePhysicalAtom δ ψ) (linePhysicalAtom_integrable_dot ha' hδ hψ)=
      lineAtomOp e a ha hreg u (a*δ) (lineNormalizedBump a ψ)
        ((lineNormalizedBump_smooth_dot hψ).continuous.integrable_of_hasCompactSupport
          (lineNormalizedBump_hasCompactSupport_dot ha' hψ)) false := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [lineRawCLM_inner_dot,lineAtomOp,integratedKernel_inner_dot]
  exact lineAtom_rescale_dot ha' hδ ψ
    (fun t=>⟪v,lineAmbientRightCLM (lineActualCurveUnit e a ha hreg u t) w⟫_ℂ)

theorem lineRawArray_eq_sum_dot (ha':0<a) {J:ℕ→ℝ} (m n:ℕ)
    (ψ:ℕ→ℝ→ℂ) (hψ:∀ j,StreetBump a J (ψ j)) :
    lineRawCLM e a ha hreg u (lineArray m n ψ) (lineArray_integrable_dot ha' m n ψ hψ)=
      ∑ j:Fin n,lineAtomOp e a ha hreg u (lineDyadicScale a m j)
        (lineNormalizedBump a (ψ j))
        ((lineNormalizedBump_smooth_dot (hψ j)).continuous.integrable_of_hasCompactSupport
          (lineNormalizedBump_hasCompactSupport_dot ha' (hψ j))) false := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [lineRawCLM_inner_dot]
  simp [inner_sum]
  simp_rw [lineArray_eq_atom_dot,Finset.sum_mul]
  have hI(j:ℕ)(hj:j∈Finset.range n):
      Integrable (fun t=>linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t*
        ⟪v,lineAmbientRightCLM (lineActualCurveUnit e a ha hreg u t) w⟫_ℂ) volume := by
    let K:=rawRightKernelDot lineAmbientMeasure volume (linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j))
      (linePhysicalAtom_integrable_dot ha' (by positivity) (hψ j)) (lineRawRightMap e a ha hreg u)
      (lineRawRightMap_preserves_dot e a ha hreg u) (lineRawRightAction_strong_dot e a ha hreg u)
    simpa [K,rawRightKernelDot,inner_smul_right,lineRawRightAction_exact_dot] using
      (innerSL ℂ v).integrable_comp (vectorKernelIntegrable_dot K w)
  rw [integral_finsetSum _ hI,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [←lineRawCLM_inner_dot]
  unfold lineDyadicScale
  rw [lineRawAtom_eq_normalized_dot e a ha hreg u ha' (by positivity) (hψ j)]
  exact linePhysicalAtom_integrable_dot ha' (by positivity) (hψ j)

end RawLine

/-- The exact one-axis consumer stated by the author. This is not
an assertion of the full two-variable Radon theorem. -/
theorem actualLineEstimate_nonzero_dot (d:ℕ) (e:ℝ) (he:e≠0) :
    ActualLineEstimate d e := by
  obtain ⟨a₀,ha₀,hreg,hU⟩:=lineActualArray_all_modes_dot e he
  obtain ⟨r,C,hr,hC,hamp⟩:=lineAmplitude_remainder_uniform_dot d e
  let a:=min a₀ r
  have ha:0<a:=lt_min ha₀ hr
  refine ⟨a,1,1,ha,one_pos,one_pos,?_⟩
  intro J
  obtain ⟨B,hB,hArray⟩:=hU J
  let L:=‖lineAmplitudeZeroDot‖*B+2*C*a*lineBumpJetBound a J
  have hL:0≤L:=by
    dsimp [L]
    exact add_nonneg (mul_nonneg (norm_nonneg _) hB)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) ha.le)
        ((by norm_num : (0:ℝ)≤1).trans (lineBumpJetBound_pos_dot a J)))
  refine ⟨L,?_⟩
  intro u hu m n ψ hψ
  let U:sphere (0:ℝ×ℝ) 1:=⟨u,hu⟩
  have hψ₀(j:ℕ):StreetBump a₀ J (ψ j):=lineBump_enlarge_support_dot (min_le_left _ _) (hψ j)
  let K₀:=lineArray m n ψ
  let R:=fun t=>(lineAmplitude d e u t-lineAmplitudeZeroDot)*K₀ t
  let K:=fun t=>lineAmplitude d e u t*K₀ t
  have hK₀:Integrable K₀ volume:=lineArray_integrable_dot ha m n ψ hψ
  have hKm:Measurable K:=(lineAmplitude_measurable_dot d e u).mul (lineArray_measurable_dot m n ψ hψ)
  obtain ⟨hR,hRbound⟩:=lineAmplitude_residual_L1_dot d e ha hC (min_le_right _ _) u
    (hamp u hu) m n ψ hψ
  have hKR:K=fun t=>lineAmplitudeZeroDot*K₀ t+R t:=by funext t;unfold K R;ring
  have hK:Integrable K volume:=by rw [hKR];exact (hK₀.const_mul lineAmplitudeZeroDot).add hR
  have h0:‖lineRawCLM e a₀ ha₀.le hreg U K₀ hK₀‖≤B:=by
    rw [lineRawArray_eq_sum_dot e a₀ ha₀.le hreg U ha₀ m n ψ hψ₀]
    exact hArray U m n ψ hψ₀
  have hRawBound:‖lineRawCLM e a₀ ha₀.le hreg U K hK‖≤L:=by
    simp only [hKR]
    rw [lineRawCLM_add_smul_dot e a₀ ha₀.le hreg U lineAmplitudeZeroDot K₀ R hK₀ hR]
    calc
      _≤‖lineAmplitudeZeroDot • lineRawCLM e a₀ ha₀.le hreg U K₀ hK₀‖+
          ‖lineRawCLM e a₀ ha₀.le hreg U R hR‖:=norm_add_le _ _
      _≤‖lineAmplitudeZeroDot‖*B+2*C*a*lineBumpJetBound a J:=by
        rw [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))
          ((lineRawCLM_norm_dot e a₀ ha₀.le hreg U R hR).trans hRbound)
  let T:=lineRawRightMap e a₀ ha₀.le hreg U
  let G:=fun t (x:LineAmbient)=>(x.1*modeLift e u t,x.2+t)
  have hTG:∀ t,K t≠0→∀ x,T t x=G t x:=by
    intro t ht x
    have hKne:K₀ t≠0:=right_ne_zero_of_mul ht
    have ht':|t|<a/2:=lt_of_not_ge (fun h=>hKne (lineArray_support_dot ha m n ψ hψ h))
    have hsmall:|t|≤a₀:=by linarith [min_le_left a₀ r,ha.le]
    unfold T lineRawRightMap G
    rw [lineActualCurveUnit_literal_dot e a₀ ha₀.le hreg U hsmall]
    rfl
  have hEq(F:LineAmbient→ℂ):
      rawRightShiftDot volume K T F=streetShift volume (modeLift e u) id K F := by
    apply (rawRightShift_congr_on_weight_dot (ν:=(volume:Measure ℝ)) (F:=F) hTG).trans
    rfl
  intro F hFm hSupp hMass
  let S:=closedBall (1:M) 1 ×ˢ closedBall (0:ℝ) 2
  let O:=closedBall (1:M) 1 ×ˢ closedBall (0:ℝ) 1
  have hS:MeasurableSet S:=(matrix_window_meas _).prod measurableSet_closedBall
  have hsm:lineAmbientMeasure S<∞:=by
    unfold S
    change ((Measure.addHaar:Measure M).prod (volume:Measure ℝ))
      (closedBall (1:M) 1 ×ˢ closedBall (0:ℝ) 2)<∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (matrix_window_finite _).lt_top
      (isCompact_closedBall _ _).measure_lt_top
  have hSupp':Function.support F⊆S:=by simpa [S] using hSupp
  have hIn:rawL2MassDot (lineAmbientMeasure.restrict S) F≠∞:=by
    simpa [rawL2MassDot,localL2MassDot,lineAmbientMeasure,S,Measure.prod_restrict] using hMass
  have hBound:=rawRightShift_window_bound_dot lineAmbientMeasure volume hKm hK T
    (lineRawRightMap_measurable_dot e a₀ ha₀.le hreg U)
    (lineRawRightMap_preserves_dot e a₀ ha₀.le hreg U)
    (lineRawRightAction_strong_dot e a₀ ha₀.le hreg U) hL hRawBound hFm
    (o:=O) hS hsm hSupp' hIn
  rw [hEq F] at hBound
  simpa [rawL2MassDot,localL2MassDot,lineAmbientMeasure,S,O,Measure.prod_restrict] using hBound

theorem actualScalarOddLine_nonzero_dot (d:ℕ) (ε:ℝ) (flip:Bool)
    (he:signedShear flip ε≠0) : ScalarOddLine d ε flip :=
  ActualLineEstimate.odd d ε flip (actualLineEstimate_nonzero_dot d (signedShear flip ε) he)

end Wigner.SupplementLine
#print axioms Wigner.SupplementLine.lineRawArray_eq_sum_dot
#print axioms Wigner.SupplementLine.actualLineEstimate_nonzero_dot
#print axioms Wigner.SupplementLine.actualScalarOddLine_nonzero_dot
end
