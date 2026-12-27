module
public import WignerSteinStreetAuthorNormalizedRawDot

@[expose] public section
/-! Literal author consumer for positive opposing-shear parameter.
The author uses symmetric e at (2πx,2πy), while the normalized tangent
analysis uses independent dyadic x,y and a central coordinate scaling
(2π)⁻¹. The test bump is exactly the author's Jacobian-normalized
shrinkBump. The final bound is the original raw StreetEstimate on the
actual product measure and windows, for every injected finite array. -/
noncomputable section
namespace Flandrin.Graph.MatrixStreet
set_option synthInstance.maxSize 8192
open WignerPaperISteinStreet Wigner.SupplementPV MeasureTheory Matrix Complex Set
open scoped ComplexConjugate Flandrin.Graph.MatrixStreet Matrix Matrix.Norms.Operator ENNReal ContDiff Real BigOperators

def normalizedStreetJetBoundDot (σ : ℝ) (J : ℕ→ℝ) : ℝ :=
  max 1 (max (σ⁻¹*|J 0|) ((σ⁻¹)^2*|J 1|))

theorem normalizedStreetJetBound_ge_one_dot (σ : ℝ) (J : ℕ→ℝ) :
    1≤normalizedStreetJetBoundDot σ J := le_max_left _ _

/-- Exact author normalized bump and its first two seminorms. Cancellation
is unchanged by the genuine Lebesgue change of variables. -/
theorem streetBump_to_actualProfile_dot {r σ : ℝ} (hr : 0<r) (hσ : 0<σ)
    {J : ℕ→ℝ} {ψ : ℝ→ℂ} (h : StreetBump (2*r/σ) J ψ) :
    ScalarCancellationProfileDot r (normalizedStreetJetBoundDot σ J) (shrinkBump σ ψ) := by
  have hu : ContDiff ℝ ∞ (fun x : ℝ=>ψ (σ⁻¹*x)) :=
    h.smooth.comp (by fun_prop)
  refine ⟨(contDiff_const (c:=σ⁻¹)).smul hu,?_,?_,?_,?_⟩
  · intro t ht
    have he : (2*r/σ)/2≤|σ⁻¹*t| := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hσ)]
      calc
        _=σ⁻¹*r := by field_simp [hσ.ne']
        _≤_ := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hσ.le)
    rw [shrinkBump,h.support _ he,smul_zero]
  · change (∫ t : ℝ,σ⁻¹ • ψ (σ⁻¹ • t))=0
    rw [integral_smul,Measure.integral_comp_smul,h.cancel,smul_zero,smul_zero]
  · intro t
    have hh:=h.jets 0 (σ⁻¹*t)
    rw [iteratedDeriv_zero] at hh
    rw [shrinkBump,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
    apply (mul_le_mul_of_nonneg_left (hh.trans (le_abs_self _)) (inv_nonneg.mpr hσ.le)).trans
    exact (le_max_left _ _).trans (le_max_right _ _)
  · intro t
    have hd : ContDiff ℝ 1 (fun x : ℝ=>ψ (σ⁻¹*x)) := hu.of_le (by simp)
    have hψ : ContDiff ℝ 1 ψ := h.smooth.of_le (by simp)
    rw [←iteratedDeriv_one]
    change ‖iteratedDeriv 1 (σ⁻¹ • fun x=>ψ (σ⁻¹*x)) t‖≤_
    rw [iteratedDeriv_const_smul hd.contDiffAt,iteratedDeriv_comp_const_smul hψ,
      norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity),←mul_assoc,←pow_succ']
    exact (mul_le_mul_of_nonneg_left ((h.jets 1 _).trans (le_abs_self _))
      (sq_nonneg _)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The actual scalar profile weight after the common 2π change of
coordinate. The two Jacobian factors match the author's streetScale. -/
theorem normalizedStreet_kernel_scale_dot (s : Finset MaskIndex) {σ : ℝ}
    (hσ : 0<σ) (ψ χ : MaskIndex→ℝ→ℂ) (p : MaskPoint s) :
    arrayKernel s (shrinkBump σ ∘ ψ) (shrinkBump σ ∘ χ) (streetScale s σ p) =
      (σ⁻¹*σ⁻¹) • arrayKernel s ψ χ p := by
  simp only [arrayKernel,streetScale,Prod.map_fst,id_eq,Prod.map_snd,Function.comp_apply,
    shrinkBump,←mul_assoc,inv_mul_cancel₀ hσ.ne',one_mul,Complex.real_smul,ofReal_mul]
  ring

/-- Genuine matrix and central displacements after scaling the
parameters. In particular the central displacement has no spurious
factor 2π. -/
theorem normalizedStreet_action_scale_dot (s : Finset MaskIndex)
    (ι : MaskIndex→MaskIndex) (e : ℝ) (p : MaskPoint s) (X : Aug) :
    actualNormalizedMaskActionDot s ι (2*π)⁻¹ e (streetScale s (2*π) p) X =
      (X.1*modeMatrix e (arrayMap s ι p),X.2+arrayMap s ι p) := by
  have hσ : (2*π:ℝ)≠0 := by positivity
  let d := actualDyadicScaleDot (ι p.1).1
  let h := actualDyadicScaleDot (ι p.1).2
  have hX : d*((2*π)*p.2.1)=(2*π)*(d*p.2.1) := by ring
  have hY : h*((2*π)*p.2.2)=(2*π)*(h*p.2.2) := by ring
  change (X.1*symmetric e (d*((2*π)*p.2.1)) (h*((2*π)*p.2.2)),
    X.2+(2*π)⁻¹ • (d*((2*π)*p.2.1),h*((2*π)*p.2.2))) =
    (X.1*symmetric e ((2*π)*(d*p.2.1)) ((2*π)*(h*p.2.2)),
      X.2+(d*p.2.1,h*p.2.2))
  rw [hX,hY]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp [smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hσ]

/-- Raw pointwise equality is proved using the author's exact
street_scale_integral, not a presumed interchange of evaluation and
a Hilbert Bochner integral. -/
theorem normalizedStreet_raw_equals_literal_dot (s : Finset MaskIndex)
    (ι : MaskIndex→MaskIndex) (e : ℝ) (ψ χ : MaskIndex→ℝ→ℂ) (F : Aug→ℂ) :
    rawRightShiftDot (maskMeasure s)
      (arrayKernel s (shrinkBump (2*π) ∘ ψ) (shrinkBump (2*π) ∘ χ))
      (actualNormalizedMaskActionDot s ι (2*π)⁻¹ e) F =
    streetShift (maskMeasure s) (modeMatrix e ∘ arrayMap s ι) (arrayMap s ι)
      (arrayKernel s ψ χ) F := by
  funext X
  let σ : ℝ:=2*π
  have hσ : 0<σ := by dsimp [σ]; positivity
  let G := fun p : MaskPoint s=>
    arrayKernel s (shrinkBump σ ∘ ψ) (shrinkBump σ ∘ χ) p *
      F (actualNormalizedMaskActionDot s ι σ⁻¹ e p X)
  change (∫ p,G p ∂maskMeasure s)=
    ∫ p,arrayKernel s ψ χ p*F (X.1*modeMatrix e (arrayMap s ι p),X.2+arrayMap s ι p)
      ∂maskMeasure s
  apply smul_right_injective ℂ (show σ⁻¹*σ⁻¹≠0 by positivity)
  dsimp only
  rw [←street_scale_integral s hσ G,←integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [G,σ]
  rw [normalizedStreet_kernel_scale_dot s hσ ψ χ p,
    normalizedStreet_action_scale_dot s ι e p X,smul_mul_assoc]

/-- The exact author ActualModeEstimate specialized to the actual
opposing rank-one shear at positive parameter. All approximation,
determinant, finite-type smoothing, pair norm, summability and raw
measure-localization steps are proof dependencies, not assumptions.
No generic LocalStreetRadon or IndividualRadon premise. -/
theorem actualModeEstimate_positive_dot (e : ℝ) (he : 0<e) :
    ActualModeEstimate e := by
  obtain ⟨r,hr,hr1,hMask⟩:=actualDyadicMask_operator_bound_dot e he
  let σ : ℝ:=2*π
  have hσ : 0<σ := by dsimp [σ]; positivity
  let a := 2*r/σ
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨a,1,1,ha,one_pos,one_pos,?_⟩
  intro J
  let A := normalizedStreetJetBoundDot σ J
  have hA : 1≤A := normalizedStreetJetBound_ge_one_dot σ J
  obtain ⟨L,hL,hOp⟩:=hMask A hA
  refine ⟨L,?_⟩
  intro s ι hι ψ χ hψ hχ
  let ψ' := shrinkBump σ ∘ ψ
  let χ' := shrinkBump σ ∘ χ
  have hψ' (p : MaskIndex) (hp : p∈s) : ScalarCancellationProfileDot r A (ψ' p) :=
    streetBump_to_actualProfile_dot hr hσ (hψ p hp)
  have hχ' (p : MaskIndex) (hp : p∈s) : ScalarCancellationProfileDot r A (χ' p) :=
    streetBump_to_actualProfile_dot hr hσ (hχ p hp)
  have hBound : ‖∑ i : ↥s,actualDyadicAtomDot (hψ' i i.2) (hχ' i i.2) σ⁻¹ e (ι i)‖≤L :=
    hOp (↥s) (fun i=>ι i.1) (hι.comp Subtype.val_injective)
      (fun i=>ψ' i.1) (fun i=>χ' i.1) (fun i=>hψ' i i.2) (fun i=>hχ' i i.2) σ⁻¹
  intro F hFm hSupp hMass
  let t : Set Aug := Metric.closedBall (1:M) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) (2*1)
  let o : Set Aug := Metric.closedBall (1:M) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) 1
  have ht : MeasurableSet t := (matrix_window_meas 1).prod measurableSet_closedBall
  have htfin : ambientMeasureDot t<⊤ := by
    change ((Measure.addHaar : Measure M).prod (volume : Measure (ℝ×ℝ)))
      (Metric.closedBall (1:M) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) (2*1))<⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (matrix_window_finite 1).lt_top
      (isCompact_closedBall (0:ℝ×ℝ) (2*1)).measure_ne_top.lt_top
  have hMass' : rawL2MassDot (ambientMeasureDot.restrict t) F≠⊤ := by
    change Wigner.SupplementPV.localL2MassDot (ambientMeasureDot.restrict t) F≠⊤
    change Wigner.SupplementPV.localL2MassDot
      (((Measure.addHaar : Measure M).prod (volume : Measure (ℝ×ℝ))).restrict
        (Metric.closedBall (1:M) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) (2*1))) F≠⊤
    rw [←Measure.prod_restrict]
    exact hMass
  have hRaw := actualNormalizedRawMask_window_dot s ι σ⁻¹ e ψ' χ' hψ' hχ' hL hBound
    hFm ht htfin hSupp hMass' (o:=o)
  have hEq := normalizedStreet_raw_equals_literal_dot s ι e ψ χ F
  change Wigner.SupplementPV.localL2MassDot (ambientMeasureDot.restrict o)
      (rawRightShiftDot (maskMeasure s) (arrayKernel s ψ' χ')
        (actualNormalizedMaskActionDot s ι σ⁻¹ e) F)≤
    ENNReal.ofReal (L^2)*Wigner.SupplementPV.localL2MassDot (ambientMeasureDot.restrict t) F at hRaw
  rw [hEq] at hRaw
  change Wigner.SupplementPV.localL2MassDot
    (((Measure.addHaar : Measure M).prod (volume : Measure (ℝ×ℝ))).restrict
      (Metric.closedBall (1:M) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) 1))
    (streetShift (maskMeasure s) (modeMatrix e ∘ arrayMap s ι) (arrayMap s ι)
      (arrayKernel s ψ χ) F)≤
    ENNReal.ofReal (L^2)*Wigner.SupplementPV.localL2MassDot
      (((Measure.addHaar : Measure M).prod (volume : Measure (ℝ×ℝ))).restrict
        (Metric.closedBall (1:M) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) (2*1))) F at hRaw
  simp only [←Measure.prod_restrict] at hRaw
  exact hRaw

/-- Both actual opposing axis orders for every number of signal modes,
using the author's exact previously established rank-one transfer.
The scalar proof above is the positive nondegenerate shear case;
the author handles the negative axis order by the same mode input. -/
theorem actualOpposing_profiles_from_scalar_dot (e : ℝ) (he : 0<e) (d : ℕ) :
    SpProfileInput (shearAxis d e) (shearAxis d (-e)) ∧
    SpProfileInput (shearAxis d (-e)) (shearAxis d e) :=
  (actualModeEstimate_positive_dot e he).profiles d

#print axioms streetBump_to_actualProfile_dot
#print axioms normalizedStreet_kernel_scale_dot
#print axioms normalizedStreet_action_scale_dot
#print axioms normalizedStreet_raw_equals_literal_dot
#print axioms actualModeEstimate_positive_dot
#print axioms actualOpposing_profiles_from_scalar_dot
end Flandrin.Graph.MatrixStreet
