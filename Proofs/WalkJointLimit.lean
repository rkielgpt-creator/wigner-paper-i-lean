module
public import WalkInvariant
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section

/-!
# Continuity of finite geometric tests under weak convergence

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 157-161 at da01ca20. Weak convergence of the uniform laws
passes to all independent samples, then to squared endpoint distance and
signed area. Clamping the first coordinate at zero extends the rational
integrand continuously, with norm at most one, to the whole plane.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology

/-- A uniform point of a normalized body as a probability measure. -/
def uniformPointProb {K : Set ℂ} (hK : volume K = ENNReal.ofReal π) : ProbabilityMeasure ℂ :=
  ⟨uniformPoint K, uniformPoint_prob hK⟩

/-- The joint geometric law of the walk as a probability measure. -/
def walkLawProb {K : Set ℂ} (hK : volume K = ENNReal.ofReal π) (k : ℕ) :
    ProbabilityMeasure (ℝ × ℝ) :=
  ⟨walkLaw K k, walkLaw_prob hK k⟩

private def jointSampleProb (k : ℕ) (μ : ProbabilityMeasure ℂ) :
    ProbabilityMeasure (ℂ × (Fin k → ℂ)) :=
  μ.prod (ProbabilityMeasure.pi (α := fun _ : Fin k => ℂ) fun _ => μ)

private theorem continuous_jointSampleProb (k : ℕ) : Continuous (jointSampleProb k) := by
  have hc : Continuous (fun μ : ProbabilityMeasure ℂ => fun _ : Fin k => μ) :=
    continuous_pi fun _ => continuous_id
  have hp := (ProbabilityMeasure.continuous_pi (α := fun _ : Fin k => ℂ)).comp hc
  exact ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk hp)

/-- Clamp the first coordinate outside the support of the walk. -/
private def clippedWalkValue (k : ℕ) (z : ℝ × ℝ) :=
  walkValue k (max 0 z.1) z.2

private lemma phase_bound (z : ℝ × ℝ) :
    1 ≤ ‖1 + phase (max 0 z.1) z.2‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simpa only [Complex.add_re, Complex.one_re, phase_re, le_add_iff_nonneg_right] using
    le_max_left 0 z.1

private lemma clippedWalkValue_bound (k : ℕ) (z : ℝ × ℝ) :
    ‖clippedWalkValue k z‖ ≤ 1 := by
  rw [clippedWalkValue, walkValue, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_inv, norm_pow]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (phase_bound z))

private lemma continuous_clippedWalkValue (k : ℕ) : Continuous (clippedWalkValue k) := by
  have hc : Continuous (fun z : ℝ × ℝ => 1 + phase (max 0 z.1) z.2) := by
    unfold phase
    fun_prop
  have hn (z : ℝ × ℝ) : 1 + phase (max 0 z.1) z.2 ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (phase_bound z))
  exact Complex.continuous_re.comp ((hc.pow (k+1)).inv₀ fun z => pow_ne_zero _ (hn z))

private theorem walkCoeff_clipped (K : Set ℂ) (k : ℕ) :
    walkCoeff K k = ∫ z, clippedWalkValue k z ∂walkLaw K k := by
  apply integral_congr_ae
  filter_upwards [walkLaw_pos K k] with z hz
  rw [clippedWalkValue, max_eq_right hz]

variable {ι : Type*} {l : Filter ι} {K : ι → Set ℂ} {L : Set ℂ}
  (hK : ∀ i, volume (K i) = ENNReal.ofReal π) (hL : volume L = ENNReal.ofReal π)
  (hw : Tendsto (fun i => uniformPointProb (hK i)) l (𝓝 (uniformPointProb hL)))

include hw

theorem tendsto_walkLaw_of_uniformPointProb (k : ℕ) :
    Tendsto (fun i => walkLawProb (hK i) k) l (𝓝 (walkLawProb hL k)) := by
  have hj := ((continuous_jointSampleProb k).tendsto _).comp hw
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hj (continuous_geometry k)

theorem tendsto_walkCoeff_of_uniformPointProb (k : ℕ) :
    Tendsto (fun i => walkCoeff (K i) k) l (𝓝 (walkCoeff L k)) := by
  simp_rw [walkCoeff_clipped]
  have ht := ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le 1
    (continuous_clippedWalkValue k) (clippedWalkValue_bound k)
    (tendsto_walkLaw_of_uniformPointProb hK hL hw k)
  exact ht

theorem tendsto_geometricTest_of_uniformPointProb (n : ℕ) :
    Tendsto (fun i => geometricTest (walkLaw (K i)) n) l
      (𝓝 (geometricTest (walkLaw L) n)) := by
  unfold geometricTest
  exact tendsto_finsetSum _ fun k _ =>
    tendsto_const_nhds.mul (tendsto_walkCoeff_of_uniformPointProb hK hL hw k)

#print axioms tendsto_walkLaw_of_uniformPointProb
#print axioms tendsto_walkCoeff_of_uniformPointProb
#print axioms tendsto_geometricTest_of_uniformPointProb
end Wigner.Walk
