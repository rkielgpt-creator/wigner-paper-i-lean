module
public import OvalRealCriterion

@[expose] public section

/-! Article Lemma 7.3. Both conclusions for a common triple of positive
constants on the closed collar of the actual body, with the exterior
penalty inside the coherent integral. -/

noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior

private theorem exterior_integral {h M : ℝ} (hh : 0 < h)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hb : ∀ p, |j p| ≤ M)
    {S : Set ℂ} (hS : MeasurableSet S) (A : ℝ) (f : WaveSpace) :
    (∫ z, ((meanRidge j z).re - A * S.indicator (fun _ => (1:ℝ)) z) *
      ‖coherentV hh f z‖^2 ∂coherentMeasure h) =
    (∫ z, (meanRidge j z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
      A * ∫ z in S, ‖coherentV hh f z‖^2 ∂coherentMeasure h := by
  let F := fun z => ‖coherentV hh f z‖^2
  have hi : Integrable F (coherentMeasure h) := by
    simpa only [F, ENNReal.toReal_ofNat, Real.rpow_two] using
      (coherentV_memLp hh f).integrable_norm_rpow (by norm_num) (by norm_num)
  have hmean : Integrable (fun z => (meanRidge j z).re * F z) (coherentMeasure h) := by
    refine hi.bdd_mul (c := M) (Complex.continuous_re.measurable.comp
      (meanRidge_measurable hj)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (meanRidge_bound hb z)
  rw [← integral_indicator hS, ← integral_const_mul, ← integral_sub hmean
    ((hi.indicator hS).const_mul A)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ S <;> simp [hz, sub_mul, F]

variable {K : Set ℂ}
section
variable {ρ R δ ε : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ : ℝ → ℝ}

/-- For all sufficiently small h the same c,C control the operator norm,
the supremum of the coherent error on the closed collar and the global
lower bound for every wave. -/
theorem oval_segment_localization
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hρ : 0 < ρ) (hδ : 3*ρ ≤ δ)
    (charts : SegmentJointCharts K (3*ρ) l u G)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hone : ∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1)
    (hcut : ∀ v, 3*ρ ≤ v → χ v = 0) (hs : ContDiff ℝ 2 χ) :
    let j := ovalFamilyGamma K l u G χ
    let hj := ovalGamma_segment_measurable hk hint charts hcut hs.continuous.measurable
    let hb := ovalGamma_segment_bound hc hp hδ hχ hcut
    let S := {z | infDist z K ≤ ρ}
    ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h < h₀ →
        ‖ovalError hh hj hb‖ ≤ C*h ∧
        (⨆ z : S, ‖ovalError hh hj hb (coherentState hh z.val)‖) ≤ C * exp (-c / h) ∧
        ∀ f : WaveSpace,
          (∫ z, ((meanRidge j z).re - C*h * Sᶜ.indicator (fun _ => (1:ℝ)) z) *
            ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
            C * exp (-c/h) * ‖f‖^2 ≤ (inner ℂ f (ovalCorrection hh hj hb f)).re := by
  intro j hj hb S
  have hS := closed_oval_collar_compact hk (hint.mono interior_subset) ρ
  obtain ⟨y,hy⟩ := hint.mono interior_subset
  have : Nonempty S := ⟨⟨y, (infDist_zero_of_mem hy).le.trans hρ.le⟩⟩
  let M := segmentInteriorBound R δ ε
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb (0,0))
  let A := 2*M + M*√2
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨B,hB,hop⟩ := ovalGamma_segment_error_norm hc hp hρ hδ hχ hone hcut hs hj
  obtain ⟨D,F,hD,hF,hglobal⟩ :=
    ovalGamma_segment_globalerror hk hconv hint hc hp hper hρ hδ charts hχ hone hcut hs
  let C := 1 + A + B + D + F
  have hC : 0 < C := by unfold C; positivity
  refine ⟨ρ^2/512, C, ρ^2/64, by positivity, hC, by positivity, ?_⟩
  intro h hh hsmall
  refine ⟨(hop h hh).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) hh.le), ?_, ?_⟩
  · apply ciSup_le
    intro z
    refine (ovalGamma_segment_column hh hk hconv hint hc hp hper hρ hδ charts hχ hone hcut
      hs.continuous.measurable hsmall.le z.property).trans ?_
    apply mul_le_mul (show A ≤ C by unfold C; linarith) _ (exp_pos _).le hC.le
    rw [exp_le_exp]
    field_simp
    nlinarith [sq_nonneg ρ]
  · intro f
    rw [exterior_integral hh hj hb hS.measurableSet.compl]
    refine le_trans ?_ (hglobal h hh hsmall.le f)
    apply sub_le_sub
    · apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show D ≤ C by unfold C; linarith) hh.le) (integral_nonneg fun z => sq_nonneg _)
    · rw [show -(ρ^2/(512*h)) = -(ρ^2/512)/h by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show F ≤ C by unfold C; linarith) (exp_pos _).le) (sq_nonneg _)

#print axioms oval_segment_localization
end

/-- The estimate for the symbol j, with the coherent error written as a
difference of two explicit operators. -/
def CoherentCollarEstimate (K : Set ℂ) (ρ : ℝ) (j : ℝ × ℝ → ℝ) : Prop :=
  let S := {z | infDist z K ≤ ρ}
  ∃ (M : ℝ) (hj : Measurable j) (hb : ∀ p, |j p| ≤ M),
    ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h < h₀ →
      let E := ovalCorrection hh hj hb -
        coherentToeplitz hh (meanRidge_measurable hj) (meanRidge_bound hb)
      ‖E‖ ≤ C*h ∧
      (⨆ z : S, ‖E (coherentState hh z.val)‖) ≤ C * exp (-c / h) ∧
      ∀ f : WaveSpace,
        (∫ z, ((meanRidge j z).re - C*h * Sᶜ.indicator (fun _ => (1:ℝ)) z) *
          ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
          C * exp (-c/h) * ‖f‖^2 ≤ (inner ℂ f (ovalCorrection hh hj hb f)).re

/-- The chart data in the preceding estimate are automatic for an analytic
oval. Every sufficiently small positive collar and every admissible twice
continuously differentiable cutoff work. Here E is G minus the coherent
Toeplitz operator with the actual averaged symbol. -/
theorem real_analytic_oval_localization
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (harc : RealAnalyticFrontier K) :
    let l := projectionLower K
    let u := projectionUpper K
    let G := physicalChartFactor (normalizedPhysicalFactor K l u) l u
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ χ : ℝ → ℝ, (∀ v, χ v ∈ Icc (0:ℝ) 1) →
        (∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1) → (∀ v, 3*ρ ≤ v → χ v = 0) → ContDiff ℝ 2 χ →
      let j := ovalFamilyGamma K l u G χ
      CoherentCollarEstimate K ρ j := by
  intro l u G
  obtain ⟨R,δ,ε,hδ,hc,hp,charts,hper,_⟩ :=
    regular_oval_segments hk (harc.strictConvex hconv hint) hint harc.complex_arcs
  refine ⟨δ/3, by positivity, ?_⟩
  intro ρ hρ hsmall χ hχ hone hcut hs j
  unfold CoherentCollarEstimate
  intro S
  have h3 : 3*ρ ≤ δ := by linarith
  refine ⟨segmentInteriorBound R δ ε,
    ovalGamma_segment_measurable hk hint (charts.mono h3) hcut hs.continuous.measurable,
    ovalGamma_segment_bound hc hp h3 hχ hcut, ?_⟩
  obtain ⟨c,C,h₀,hc₁,hC,hh₀,H⟩ :=
    oval_segment_localization hk hconv hint hc hp hper hρ h3 (charts.mono h3) hχ hone hcut hs
  refine ⟨c,C,h₀,hc₁,hC,hh₀,?_⟩
  intro h hh hs₀ E
  have Hh := H h hh hs₀
  rw [ovalError, trimmedOp_eq_coherentMean] at Hh
  exact Hh

#print axioms real_analytic_oval_localization

/-- A concrete smooth cutoff for every sufficiently narrow collar. -/
theorem real_analytic_oval_localization_smooth
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (harc : RealAnalyticFrontier K) :
    let l := projectionLower K
    let u := projectionUpper K
    let G := physicalChartFactor (normalizedPhysicalFactor K l u) l u
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      CoherentCollarEstimate K ρ (ovalFamilyGamma K l u G
        (fun v => Real.smoothTransition ((3*ρ-v)/ρ))) := by
  intro l u G
  obtain ⟨ρ₀,h₀,H⟩ := real_analytic_oval_localization hk hconv hint harc
  refine ⟨ρ₀,h₀,?_⟩
  intro ρ hρ hsmall
  refine H ρ hρ hsmall (fun v => Real.smoothTransition ((3*ρ-v)/ρ))
    (fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩) ?_ ?_ ?_
  · intro v hv
    exact smoothTransition.one_of_one_le ((one_le_div hρ).mpr (by linarith [hv.2]))
  · intro v hv
    exact smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hρ.le)
  · exact (smoothTransition.contDiff (n := 2)).comp
      ((contDiff_const.sub contDiff_id).div_const ρ)

#print axioms real_analytic_oval_localization_smooth
end Wigner.Oval
