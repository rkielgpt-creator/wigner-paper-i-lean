module
public import RidgeOperator
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-! Paper I Theorem 3.1, canonical vertical strip.  The actual ridge
operator is multiplication by the position indicator at angle zero.
A nonzero L² indicator of a finite subinterval is its eigenvector of
eigenvalue one.  The exact physical Schwartz representation follows
from the existing Wigner ridge identity, not from a formal symbol-only
replacement.  A positive-length interval, half-line or whole line
contains such a finite closed subinterval. -/

noncomputable section
namespace Wigner.PaperOne.SpectralEdge
open Real MeasureTheory Filter Topology Set
open Wigner.Fock
open scoped SchwartzMap ComplexConjugate ENNReal

def stripRegion (J : Set ℝ) : Set ℂ := {z : ℂ | z.re ∈ J}

def stripSymbol (J : Set ℝ) : ℝ → ℂ := J.indicator (fun _ => 1)

theorem stripSymbol_measurable {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable (stripSymbol J) :=
  measurable_const.indicator hJ

theorem stripSymbol_bound (J : Set ℝ) (q : ℝ) : ‖stripSymbol J q‖ ≤ 1 := by
  by_cases h : q ∈ J <;> simp [stripSymbol,h]

/-- The particular bounded physical operator prescribed by the Wigner
Schwartz form of a canonical strip. -/
def canonicalStripOperator {J : Set ℝ} (hJ : MeasurableSet J) :
    WaveSpace →L[ℂ] WaveSpace :=
  ridgeOperator (stripSymbol_measurable hJ) (stripSymbol_bound J) one_pos 0

theorem canonicalStrip_pairing {J : Set ℝ} (hJ : MeasurableSet J)
    (u v : 𝓢(ℝ, ℂ)) :
    inner ℂ (v.toLp 2) (canonicalStripOperator hJ (u.toLp 2)) =
      ∫ z in stripRegion J, wignerLp 1 (u.toLp 2) (v.toLp 2) z := by
  have hm : MeasurableSet (stripRegion J) :=
    Complex.continuous_re.measurable hJ
  unfold canonicalStripOperator
  rw [ridgeOperator_plane, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with z
  simp only [lineProjection, cos_zero, sin_zero, mul_one, mul_zero, add_zero]
  by_cases hz : z.re ∈ J
  · have hz' : z ∈ stripRegion J := hz
    simp [stripSymbol, hz, hz', wignerLp_schwartz]
  · have hz' : z ∉ stripRegion J := hz
    simp [stripSymbol, hz, hz']

theorem canonicalStrip_norm_le {J : Set ℝ} (hJ : MeasurableSet J) :
    ‖canonicalStripOperator hJ‖ ≤ 1 :=
  ridgeOperator_norm (stripSymbol_measurable hJ) (stripSymbol_bound J) one_pos 0

/-- The finite non-null subinterval provides a genuine nonzero wave
fixed by the position multiplier. -/
theorem canonicalStrip_eigen_one {J : Set ℝ} (hJ : MeasurableSet J)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ J) :
    ∃ v : WaveSpace, v ≠ 0 ∧ canonicalStripOperator hJ v = v := by
  have hf : (volume : Measure ℝ) (Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  let v : WaveSpace := indicatorConstLp 2 measurableSet_Icc hf (1 : ℂ)
  have hvnorm : 0 < ‖v‖ := by
    unfold v
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.volume_real_Icc_of_le hab.le]
    have hpos : 0 < b-a := sub_pos.mpr hab
    rw [norm_one, one_mul]
    exact Real.rpow_pos_of_pos hpos _
  refine ⟨v, norm_pos_iff.mp hvnorm, ?_⟩
  have hv : ⇑v =ᵐ[volume] (Icc a b).indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn
  have hrot (g : WaveSpace) : oscillatorRotation (h := 1) one_pos 0 g = g :=
    rotated_zero one_pos g
  apply ext_inner_left ℂ
  intro g
  unfold canonicalStripOperator
  rw [ridgeOperator_inner, hrot, hrot, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with q hq
  rw [RCLike.inner_apply,hq]
  by_cases hx : q ∈ Icc a b
  · simp [stripSymbol,hx,hsub hx]
  · simp [stripSymbol,hx]

theorem canonicalStrip_spectral_edge_one {J : Set ℝ} (hJ : MeasurableSet J)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ J) :
    (∀ v : WaveSpace, (inner ℂ v (canonicalStripOperator hJ v)).re ≤ ‖v‖^2) ∧
      sSup (spectrum ℝ (canonicalStripOperator hJ)) = 1 ∧
      (1 : ℝ) ∈ spectrum ℝ (canonicalStripOperator hJ) := by
  let A := canonicalStripOperator hJ
  have hn : ‖A‖ ≤ 1 := canonicalStrip_norm_le hJ
  obtain ⟨v,hv,he⟩ := canonicalStrip_eigen_one hJ hab hsub
  have he' : A v = v := he
  have h1 : (1 : ℝ) ∈ spectrum ℝ A := by
    apply spectrum.mem_iff.mpr
    intro hu
    have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    apply hv
    apply hi
    change ((algebraMap ℝ (WaveSpace →L[ℂ] WaveSpace) 1 - A) v) =
      ((algebraMap ℝ (WaveSpace →L[ℂ] WaveSpace) 1 - A) 0)
    simp [he']
  have hl : 1 ≤ sSup (spectrum ℝ A) :=
    le_csSup (spectrum.isCompact ℝ A).bddAbove h1
  have hu : sSup (spectrum ℝ A) ≤ 1 := by
    apply csSup_le ⟨1,h1⟩
    intro r hr
    exact (le_abs_self r).trans (by
      simpa only [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hr).trans hn)
  refine ⟨?_,le_antisymm hu hl,h1⟩
  intro f
  change (inner ℂ f (A f)).re ≤ _
  calc
    _ ≤ ‖inner ℂ f (A f)‖ := Complex.re_le_norm _
    _ ≤ ‖f‖ * ‖A f‖ := norm_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖A‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖f‖ * (1 * ‖f‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

/-- A bounded operator representing the literal strip Schwartz form is
the above canonical multiplier, by the existing uniqueness theorem. -/
theorem actual_strip_spectral_edge_one {J : Set ℝ} (hJ : MeasurableSet J)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ J)
    (A : WaveSpace →L[ℂ] WaveSpace)
    (hA : ∀ u v : 𝓢(ℝ, ℂ), inner ℂ (v.toLp 2) (A (u.toLp 2)) =
      ∫ z in stripRegion J, wignerLp 1 (u.toLp 2) (v.toLp 2) z) :
    (∀ v : WaveSpace, (inner ℂ v (A v)).re ≤ ‖v‖^2) ∧
      sSup (spectrum ℝ A) = 1 ∧ (1 : ℝ) ∈ spectrum ℝ A := by
  have hEq : A = canonicalStripOperator hJ := by
    unfold canonicalStripOperator
    apply ridgeOperator_unique
    intro u v
    exact (hA u v).trans ((canonicalStrip_pairing hJ u v).symm.trans
      (ridgeOperator_plane (stripSymbol_measurable hJ) (stripSymbol_bound J) one_pos 0 u v))
  rw [hEq]
  exact canonicalStrip_spectral_edge_one hJ hab hsub

#print axioms stripSymbol_measurable
#print axioms stripSymbol_bound
#print axioms canonicalStrip_pairing
#print axioms canonicalStrip_norm_le
#print axioms canonicalStrip_eigen_one
#print axioms canonicalStrip_spectral_edge_one
#print axioms actual_strip_spectral_edge_one
end Wigner.PaperOne.SpectralEdge
