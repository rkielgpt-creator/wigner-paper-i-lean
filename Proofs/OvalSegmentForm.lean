module
public import OvalCoherentCharge
public import OvalSegmentSplit

@[expose] public section

/-! Absorb the two exponential losses in the physical quadratic form.
The upper estimate retains one quarter of the exterior coherent mass. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior
open scoped SchwartzMap ComplexConjugate

variable {K S : Set ℂ} {h ρ M : ℝ}

theorem coherentCut_diagonal (hh : 0 < h) (hS : MeasurableSet S) (f : WaveSpace) :
    (inner ℂ f (coherentCut hh hS f)).re = ∫ z in S, ‖coherentV hh f z‖^2 ∂coherentMeasure h := by
  rw [coherentCut_inner]
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]

private theorem extend_with_exterior (hh : 0 < h) (hS : MeasurableSet S)
    (T : WaveSpace →L[ℂ] WaveSpace)
    (ht : ∀ f : 𝓢(ℝ, ℂ), let u := f.toLp 2 (volume : Measure ℝ)
      (inner ℂ u (T u)).re + 1/4 * (∫ z in S, ‖coherentV hh u z‖^2 ∂coherentMeasure h) ≤
        M * ‖u‖^2) (f : WaveSpace) :
    (inner ℂ f (T f)).re + 1/4 * (∫ z in S, ‖coherentV hh f z‖^2 ∂coherentMeasure h) ≤
      M * ‖f‖^2 := by
  obtain ⟨s,hs⟩ := schwartz_sequence f
  have hc (A : WaveSpace →L[ℂ] WaveSpace) := (hs.inner (𝕜 := ℂ)
    ((A.continuous.tendsto f).comp hs)).re
  rw [← coherentCut_diagonal hh hS]
  refine le_of_tendsto_of_tendsto ((hc T).add ((hc (coherentCut hh hS)).const_mul (1/4:ℝ)))
    ((hs.norm.pow 2).const_mul M) (Eventually.of_forall ?_)
  intro n
  have hn := ht (s n)
  dsimp only at hn
  rw [← coherentCut_diagonal hh hS] at hn
  exact hn

private theorem absorb_losses {X Y U V P Q A B c d C : ℝ}
    (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hc : C*h ≤ 1/4)
    (hex : 1/2 * Q ≤ U + A * exp (-c/h) * P + V)
    (hcor : V - C*h * Q - B * exp (-d/h) * P ≤ Y)
    (hsplit : P - X = U + Y) :
    X + 1/4 * Q ≤ (1 + (A+B) * exp (-(min c d)/h)) * P := by
  have he (r : ℝ) (hr : min c d ≤ r) : exp (-r/h) ≤ exp (-(min c d)/h) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) hh.le)
  have he₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he _ (min_le_left _ _)) hA) hP
  have he₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he _ (min_le_right _ _)) hB) hP
  linarith only [hex,hcor,hsplit,mul_le_mul_of_nonneg_right hc hQ,he₁,he₂]

variable {R δ ε r m D : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ : ℝ → ℝ}

/-- The physical form estimate from the exact split on Schwartz waves and
projection-local charts. The singular quadratures are used only on Schwartz tests. -/
theorem oval_segment_form_cutoff
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hr : 0 < r) (hrδ : r ≤ δ)
    (charts : SegmentJointCharts K r l u G)
    (hm : 0 < m) (hD : 0 < D) (hw : ∀ t, D ≤ u t - l t)
    (hf : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → m ≤ (G t y).re)
    (hρ : 0 < ρ) (hsmall : ρ ≤ ovalCollarRadius m D (segmentInteriorBound R δ ε) r)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hone : ∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1)
    (hcut : ∀ v, 3*ρ ≤ v → χ v = 0) (hs : ContDiff ℝ 2 χ) :
    ∃ A c h₀ : ℝ, 0 < A ∧ 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ h₀ → ∀ f : WaveSpace,
      (inner ℂ f (localization hh hk f)).re +
        1/4 * (∫ z in {z | infDist z K ≤ ρ}ᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) ≤
        (1 + A * exp (-c/h)) * ‖f‖^2 := by
  have h3 : 3*ρ ≤ r := by
    obtain ⟨_,_,h₀⟩ := hc 0
    linarith [(ovalCollarRadius_spec hm hD h₀.interiorBound_nonneg hr).2.1]
  obtain ⟨C,B,hC,hB,hcorr⟩ := ovalGamma_segment_globalerror hk hconv hint hc hp hper hρ
    (h3.trans hrδ) (charts.mono h3) hχ hone hcut hs
  let ψ := fun x : ℝ => Real.smoothTransition (x-1)
  have hψ (x : ℝ) : ψ x ∈ Icc (0:ℝ) 1 := ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have hz (x : ℝ) (hx : x ≤ 1) : ψ x = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have h1 (x : ℝ) (hx : 2 ≤ x) : ψ x = 1 := smoothTransition.one_of_one_le (by linarith)
  have hsψ : ContDiff ℝ 1 ψ := (smoothTransition.contDiff (n := 1)).comp
    (contDiff_id.sub contDiff_const)
  obtain ⟨A,c,hA,hc',hex⟩ := oval_segment_coherent_charge hk hconv hint hc hp hper hr hrδ
    charts hm hD hw hf hρ hsmall hχ hone hcut (hs.of_le (by norm_num)) hψ hz h1 hsψ
  refine ⟨A+B,min c (ρ^2/512),min (ρ^2/64) ((1/4)/(C+1)), by positivity,
    by positivity,by positivity,?_⟩
  intro h hh hsmall' f
  have hCh : C*h ≤ 1/4 := by
    have hv := (le_div_iff₀ (show 0 < C+1 by positivity)).mp (le_min_iff.mp hsmall').2
    linarith
  have hS : MeasurableSet {z | infDist z K ≤ ρ} :=
    (isClosed_le (continuous_infDist_pt K) continuous_const).measurableSet
  refine extend_with_exterior hh hS.compl _ ?_ f
  intro g
  let v := g.toLp 2 (volume : Measure ℝ)
  have hj := ovalGamma_segment_measurable hk hint (charts.mono h3) hcut hs.continuous.measurable
  have hb := ovalGamma_segment_bound hc hp (h3.trans hrδ) hχ hcut
  obtain ⟨hi,ht,heq⟩ := oval_segment_split hk hc hp (hone 0 ⟨le_rfl,by positivity⟩) hj hb hh g
  have hcor := hcorr h hh (le_min_iff.mp hsmall').1 v
  rw [show -(ρ^2/(512*h)) = -(ρ^2/512)/h by ring] at hcor
  exact absorb_losses hh hA.le hB (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    hCh (hex h hh v hi ht) hcor heq

#print axioms coherentCut_diagonal
#print axioms oval_segment_form_cutoff

/-- Choose both cutoffs and the common collar from the chart data. The angular
tube and the per-direction chart discs can have different radii. -/
theorem oval_segment_form
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hr : 0 < r)
    (charts : SegmentJointCharts K r l u G)
    (hm : 0 < m) (hD : 0 < D) (hw : ∀ t, D ≤ u t - l t)
    (hf : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → m ≤ (G t y).re) :
    ∃ ρ A c h₀ : ℝ, 0 < ρ ∧ 0 < A ∧ 0 < c ∧ 0 < h₀ ∧
    ∀ h : ℝ, ∀ hh : 0 < h, h ≤ h₀ → ∀ f : WaveSpace,
      (inner ℂ f (localization hh hk f)).re +
        1/4 * (∫ z in {z | infDist z K ≤ ρ}ᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) ≤
        (1 + A * exp (-c/h)) * ‖f‖^2 := by
  obtain ⟨_,_,h₀⟩ := hc 0
  have hr' := lt_min hr h₀.width
  let ρ := ovalCollarRadius m D (segmentInteriorBound R δ ε) (min r δ)
  have hρ : 0 < ρ := (ovalCollarRadius_spec hm hD h₀.interiorBound_nonneg hr').1
  let χ := fun v : ℝ => Real.smoothTransition ((3*ρ-v)/ρ)
  have hχ (v : ℝ) : χ v ∈ Icc (0:ℝ) 1 := ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have hone (v : ℝ) (hv : v ∈ Icc (0:ℝ) (2*ρ)) : χ v = 1 :=
    smoothTransition.one_of_one_le ((one_le_div hρ).mpr (by linarith [hv.2]))
  have hcut (v : ℝ) (hv : 3*ρ ≤ v) : χ v = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hρ.le)
  have hs : ContDiff ℝ 2 χ := (smoothTransition.contDiff (n := 2)).comp
    ((contDiff_const.sub contDiff_id).div_const ρ)
  obtain ⟨A,c,h₁,hA,hc',hh₁,he⟩ := oval_segment_form_cutoff hk hconv hint hc hp hper hr'
    (min_le_right _ _) (charts.mono (min_le_left _ _)) hm hD hw hf hρ le_rfl hχ hone hcut hs
  exact ⟨ρ,A,c,h₁,hρ,hA,hc',hh₁,he⟩

#print axioms oval_segment_form
end Wigner.Oval
