module
public import WignerSteinStreetActualOutsideFineCancellationDot

@[expose] public section
/-! Integrate the other seven independent real coordinates of the
reserved outside block, after cancelling its first fine coordinate.
The inner eighty factors remain untouched. All eight reserved
profile factors are the actual factors of γj* γk γk* γj. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
attribute [local instance] realPlaneHaar
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators ENNReal ComplexConjugate

abbrev ReservedOtherParamDot := (Fin 3 → ℝ×ℝ) × ℝ

local instance reserveOtherHaar : Measure.IsAddHaarMeasure (volume : Measure ReservedOtherParamDot) := by
  unfold ReservedOtherParamDot
  rw [Measure.volume_eq_prod]
  infer_instance

def reservePairWeightDot (ψ χ : ℝ→ℂ) (z : ℝ×ℝ) : ℂ :=
  ψ z.1 * χ z.2

theorem reservePairWeight_continuous_dot {ψ χ : ℝ→ℂ}
    (hψ : Continuous ψ) (hχ : Continuous χ) :
    Continuous (reservePairWeightDot ψ χ) :=
  (hψ.comp continuous_fst).mul (hχ.comp continuous_snd)

theorem reservePairWeight_bound_dot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (hA : 1≤A) (z : ℝ×ℝ) : ‖reservePairWeightDot ψ χ z‖≤A^2 := by
  rw [reservePairWeightDot,norm_mul,pow_two]
  exact mul_le_mul (hψ.norm_bound _) (hχ.norm_bound _) (norm_nonneg _) (by linarith)

def reserveOtherAmplitudeDot (axis : Bool) (ψj χj ψk χk : ℝ→ℂ)
    (z : ReservedOtherParamDot) : ℂ :=
  conj ((if axis then ψj else χj) z.2) *
    reservePairWeightDot ψk χk (z.1 0) *
    conj (reservePairWeightDot ψk χk (z.1 1)) *
    reservePairWeightDot ψj χj (z.1 2)

theorem reserveOtherAmplitude_continuous_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
    (axis : Bool) : Continuous (reserveOtherAmplitudeDot axis ψj χj ψk χk) := by
  have h0 : Continuous (fun z : ReservedOtherParamDot =>
      conj ((if axis then ψj else χj) z.2)) := by
    cases axis
    · exact Complex.conjCLE.continuous.comp (hχj.smooth.continuous.comp continuous_snd)
    · exact Complex.conjCLE.continuous.comp (hψj.smooth.continuous.comp continuous_snd)
  have h1 := (reservePairWeight_continuous_dot hψk.smooth.continuous
    hχk.smooth.continuous).comp ((continuous_apply 0).comp
      (continuous_fst : Continuous (Prod.fst : ReservedOtherParamDot→(Fin 3→ℝ×ℝ))))
  have h2 := Complex.conjCLE.continuous.comp
    ((reservePairWeight_continuous_dot hψk.smooth.continuous hχk.smooth.continuous).comp
      ((continuous_apply 1).comp
        (continuous_fst : Continuous (Prod.fst : ReservedOtherParamDot→(Fin 3→ℝ×ℝ)))))
  have h3 := (reservePairWeight_continuous_dot hψj.smooth.continuous
    hχj.smooth.continuous).comp ((continuous_apply 2).comp
      (continuous_fst : Continuous (Prod.fst : ReservedOtherParamDot→(Fin 3→ℝ×ℝ))))
  exact ((h0.mul h1).mul h2).mul h3

theorem reserveOtherAmplitude_support_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
    (axis : Bool) :
    tsupport (reserveOtherAmplitudeDot axis ψj χj ψk χk)⊆Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  simp only [norm_prod_le_iff,pi_norm_le_iff_of_nonempty,Real.norm_eq_abs]
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · constructor
      · by_contra! h
        exact hz (by simp [reserveOtherAmplitudeDot,reservePairWeightDot,hψk.vanish (z.1 0).1 h.le])
      · by_contra! h
        exact hz (by simp [reserveOtherAmplitudeDot,reservePairWeightDot,hχk.vanish (z.1 0).2 h.le])
    · constructor
      · by_contra! h
        exact hz (by simp [reserveOtherAmplitudeDot,reservePairWeightDot,hψk.vanish (z.1 1).1 h.le])
      · by_contra! h
        exact hz (by simp [reserveOtherAmplitudeDot,reservePairWeightDot,hχk.vanish (z.1 1).2 h.le])
    · constructor
      · by_contra! h
        exact hz (by simp [reserveOtherAmplitudeDot,reservePairWeightDot,hψj.vanish (z.1 2).1 h.le])
      · by_contra! h
        exact hz (by simp [reserveOtherAmplitudeDot,reservePairWeightDot,hχj.vanish (z.1 2).2 h.le])
  · by_contra! h
    cases axis
    · exact hz (by simp [reserveOtherAmplitudeDot,hχj.vanish _ h.le])
    · exact hz (by simp [reserveOtherAmplitudeDot,hψj.vanish _ h.le])

theorem reserveOtherAmplitude_bound_dot {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
    (hA : 1≤A) (axis : Bool) (z : ReservedOtherParamDot) :
    ‖reserveOtherAmplitudeDot axis ψj χj ψk χk z‖≤A^7 := by
  have h0 : ‖conj ((if axis then ψj else χj) z.2)‖≤A := by
    cases axis
    · simpa using hχj.norm_bound z.2
    · simpa using hψj.norm_bound z.2
  have h1 := reservePairWeight_bound_dot hψk hχk hA (z.1 0)
  have h2 : ‖conj (reservePairWeightDot ψk χk (z.1 1))‖≤A^2 := by
    simpa using reservePairWeight_bound_dot hψk hχk hA (z.1 1)
  have h3 := reservePairWeight_bound_dot hψj hχj hA (z.1 2)
  unfold reserveOtherAmplitudeDot
  simp only [norm_mul]
  calc
    _≤A*A^2*A^2*A^2 := by gcongr
    _=A^7 := by ring

/-- Actual integral over the seven remaining coordinates of the reserved
block, already arranged to put the fine coordinate innermost (and the
untouched eighty factor integral inside that). -/
def reserveWordCoefficientDot (axis : Bool) (e dj hj dk hk : ℝ)
    (ψj χj ψk χk : ℝ→ℂ) (f : Aug→ℂ) : ℂ :=
  ∫ z : ReservedOtherParamDot,
    reserveOtherAmplitudeDot axis ψj χj ψk χk z *
      outsideFineCoefficientDot axis e dj hj dk hk ψj χj ψk χk f z.1 z.2

/-- Bound the entire 84-factor smoothing coefficient using actual
compact absolute integration after the single true cancellation.
The finite volume is only that of a fixed seven-dimensional parameter
cube and depends on neither scales, frame, nor the test function. -/
theorem reserveWordCoefficient_bound_dot (e : ℝ) :
    ∃ r lam₀ K : ℝ, 0<r ∧ r≤1 ∧ 0<lam₀ ∧ lam₀≤1 ∧ 1≤K ∧
      ∀ dj hj dk hk : ℝ,
      dj∈Set.Ioc (0:ℝ) 1 → hj∈Set.Ioc (0:ℝ) 1 →
      dk∈Set.Ioc (0:ℝ) 1 → hk∈Set.Ioc (0:ℝ) 1 →
      ∀ pick : Fin 5→GI, IsMaxFrame e (max dj dk) (max hj hk) pick →
      (frameMatrix e (max dj dk) (max hj hk) pick).det≠0 →
      ∀ axis : Bool, ∀ ψj χj ψk χk : ℝ→ℂ, ∀ A : ℝ, 1≤A →
      ScalarCancellationProfileDot r A ψj → ScalarCancellationProfileDot r A χj →
      ScalarCancellationProfileDot r A ψk → ScalarCancellationProfileDot r A χk →
      ∀ (f : Aug→ℂ) M lam, 0≤M → 0<lam → lam≤lam₀ →
      reserveFineRatioDot axis (max dj dk) (max hj hk) dj hj≤lam^41 →
      ContDiff ℝ 1 f → (∀ G,‖f G‖≤M) →
      ‖reserveWordCoefficientDot axis e dj hj dk hk ψj χj ψk χk f‖≤
        K*(160*A^161)*(2*r*A)*A^7*
          (volume (Metric.closedBall (0:ReservedOtherParamDot) r)).toReal * M*lam := by
  obtain ⟨r,lam₀,K,hr,hr1,hlam,hlam1,hK,h⟩ := outsideFineCoefficient_bound_dot e
  refine ⟨r,lam₀,K,hr,hr1,hlam,hlam1,hK,?_⟩
  intro dj hj dk hk hdj hhj hdk hhk pick hp hn axis ψj χj ψk χk A hA
    hψj hχj hψk hχk f M lam hM hlamp hlamb hRatio hf hfB
  let a := reserveOtherAmplitudeDot axis ψj χj ψk χk
  let B := K*(160*A^161)*M*lam*(2*r*A)
  have hB : 0≤B := by positivity
  have hac : Continuous a := reserveOtherAmplitude_continuous_dot hψj hχj hψk hχk axis
  have hs := reserveOtherAmplitude_support_dot hψj hχj hψk hχk axis
  have hsa : HasCompactSupport a :=
    (isCompact_closedBall (0:ReservedOtherParamDot) r).of_isClosed_subset (isClosed_tsupport _) hs
  have hmass := compact_amplitude_mass_dot (isCompact_closedBall (0:ReservedOtherParamDot) r)
    measurableSet_closedBall hac hs (pow_nonneg (by linarith : 0≤A) 7)
    (fun z _=>reserveOtherAmplitude_bound_dot hψj hχj hψk hχk hA axis z)
  have hI : Integrable (fun z : ReservedOtherParamDot => B*‖a z‖) volume :=
    (hac.norm.integrable_of_hasCompactSupport hsa.norm).const_mul B
  unfold reserveWordCoefficientDot
  calc
    _≤∫ z : ReservedOtherParamDot,B*‖a z‖ := by
      apply norm_integral_le_of_norm_le hI
      filter_upwards with z
      change ‖a z * _‖ ≤ B*‖a z‖
      rw [norm_mul,mul_comm B]
      by_cases hz : z∈Metric.closedBall (0:ReservedOtherParamDot) r
      · have hb : ‖z‖≤r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
        have hOther : |z.2|≤1 := by
          rw [←Real.norm_eq_abs]
          exact (norm_snd_le z).trans (hb.trans hr1)
        have hP(i:Fin 3) : |(z.1 i).1|≤1 ∧ |(z.1 i).2|≤1 := by
          have hpi : ‖z.1 i‖≤1 := (norm_le_pi_norm _ _).trans
            ((norm_fst_le z).trans (hb.trans hr1))
          exact ⟨by rw [←Real.norm_eq_abs]; exact (norm_fst_le _).trans hpi,
            by rw [←Real.norm_eq_abs]; exact (norm_snd_le _).trans hpi⟩
        exact mul_le_mul_of_nonneg_left
          (h dj hj dk hk hdj hhj hdk hhk pick hp hn axis z.2 hOther z.1 hP
            ψj χj ψk χk A hA hψj hχj hψk hχk f M lam hM hlamp hlamb hRatio hf hfB)
          (norm_nonneg _)
      · have ha0 : a z=0 :=
          image_eq_zero_of_notMem_tsupport (fun he=>hz (hs he))
        simp [ha0]
    _=B*(∫ z : ReservedOtherParamDot,‖a z‖) := integral_const_mul B _
    _≤B*(A^7*(volume (Metric.closedBall (0:ReservedOtherParamDot) r)).toReal) :=
      mul_le_mul_of_nonneg_left hmass hB
    _=_ := by dsimp [B]; ring

#print axioms reserveOtherAmplitude_support_dot
#print axioms reserveOtherAmplitude_bound_dot
#print axioms reserveWordCoefficient_bound_dot
end WignerPaperISteinStreet
