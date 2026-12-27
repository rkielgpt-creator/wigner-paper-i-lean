module
public import EntireCarrier
public import ProbeSchwartz

@[expose] public section

/-!
# Schwartz representatives of the centered carrier tests

OUR-ADAPTATION for Ryan Kielhorn's Wigner project, `unbounded.tex` lines
129-143 and 282-305. We use the formal team's `Flandrin.packetSchwartz`,
the representative argument in `WalkHermite`, and Account 5's
`OvalFlatGaussianWaves` with its centered modulation convention.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Wigner.Oval
open scoped SchwartzMap

/-- Expand the translated Gaussian and its modulation in the packet basis
of quadratic exponents. The positive quadratic coefficient controls decay. -/
private theorem flatGaussianWave_schwartz {h : ℝ} (hh : 0 < h) (x m : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), f.toLp 2 (volume : Measure ℝ) = flatGaussianWave h hh x m := by
  let b : ℂ := ((x : ℂ) + m * Complex.I) / h
  let c : ℂ := -(x : ℂ)^2 / (2 * (h : ℂ)) - m * x * Complex.I / h
  let f := Flandrin.packetSchwartz (1/(2*h)) (by positivity) b c
  have hf (q : ℝ) : f q = flatGaussian h x m q := by
    change Flandrin.packetGaussian (1/(2*h)) b c q = _
    unfold Flandrin.packetGaussian flatGaussian b c
    congr 1
    push_cast
    ring
  refine ⟨f, Lp.ext ?_⟩
  refine (f.coeFn_toLp (p := 2) (by norm_num) volume).trans ?_
  rw [funext hf]
  exact (flatGaussian_memLp hh x m).coeFn_toLp.symm

/-- The physical carrier has a Schwartz representative for every width,
including the zero extension at nonpositive widths. -/
theorem centeredCarrier_schwartz (σ x m : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), f.toLp 2 (volume : Measure ℝ) = centeredCarrier σ x m := by
  unfold centeredCarrier
  split
  · rename_i hσ
    obtain ⟨f, hf⟩ := flatGaussianWave_schwartz (pow_pos hσ 2) x m
    refine ⟨(↑((√(√(π * σ^2)))⁻¹) : ℂ) • f, ?_⟩
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.toLpCLM_apply, hf]
  · exact ⟨0, map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ))⟩

#print axioms centeredCarrier_schwartz

end Wigner.NegativeCorrection
