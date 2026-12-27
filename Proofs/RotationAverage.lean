module
public import HermiteRotation

@[expose] public section

/-!
# The phase-averaged squared norm of a bounded observation

First integrate finite sums using the unit-circle projection. Uniform
partial-sum bounds then justify passage to arbitrary complex L² vectors.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem monomial_average (v w : E) (i j : ℕ) :
    circleAverage (fun z => inner ℂ (conj z^i • v) (conj z^j • w)) 0 1 =
      if i = j then inner ℂ v w else 0 := by
  have he : (fun z : ℂ => inner ℂ (conj z^i • v) (conj z^j • w)) =
      fun z => conj z^j * (inner ℂ v w * z^i) := by
    funext z
    rw [inner_smul_left, inner_smul_right, map_pow, starRingEnd_self_apply]
    ring
  rw [he]
  change project j (fun z => inner ℂ v w * z^i) = _
  rw [project_mul, project_coeff (by fun_prop), coeff, iteratedDeriv_fun_pow_zero]
  by_cases hij : i = j
  · subst i
    simp [show (j.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero j]
  · simp [hij, Ne.symm hij]

theorem finite_phase_average (v : ℕ → E) (s : Finset ℕ) :
    circleAverage (fun z => ‖∑ i ∈ s, conj z^i • v i‖^2) 0 1 =
      ∑ i ∈ s, ‖v i‖^2 := by
  let W := fun z : ℂ => ∑ i ∈ s, conj z^i • v i
  let A := fun (i j : ℕ) (z : ℂ) => inner ℂ (conj z^i • v i) (conj z^j • v j)
  have hc (i j : ℕ) : Continuous (A i j) := by
    unfold A
    fun_prop
  have hi : Continuous (fun z => ‖W z‖^2) := by unfold W; fun_prop
  have he : (Complex.ofRealCLM ∘ fun z => ‖W z‖^2) = fun z => ∑ i ∈ s, ∑ j ∈ s, A i j z := by
    funext z
    change (↑(‖W z‖^2):ℂ) = _
    rw [Complex.ofReal_pow, show (‖W z‖:ℂ)^2 = inner ℂ (W z) (W z) from
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (W z)).symm]
    unfold W
    rw [sum_inner]
    simp only [inner_sum, A]
  apply Complex.ofReal_injective
  change Complex.ofRealCLM (circleAverage (fun z => ‖W z‖^2) 0 1) = _
  rw [← Complex.ofRealCLM.circleAverage_comp_comm (hi.continuousOn.circleIntegrable zero_le_one),
    he, Complex.ofReal_sum]
  rw [circleAverage_fun_sum]
  · apply Finset.sum_congr rfl
    intro i hi'
    rw [circleAverage_fun_sum (fun j _ => (hc i j).continuousOn.circleIntegrable zero_le_one)]
    simp only [A, monomial_average, Finset.sum_ite_eq, hi', ite_true, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v i)
  · intro i _
    exact (continuous_finsetSum s (fun j _ => hc i j)).continuousOn.circleIntegrable zero_le_one


def partialPhase {h : ℝ} (hh : 0 < h) (f : WaveSpace) (N : ℕ) (z : ℂ) : WaveSpace :=
  ∑ i ∈ Finset.range N, (conj z ^ i * inner ℂ (hermiteLp hh i) f) • hermiteLp hh i

theorem partial_average {h : ℝ} (hh : 0 < h) (f : WaveSpace)
    (A : WaveSpace →L[ℂ] E) (N : ℕ) :
    circleAverage (fun z => ‖A (partialPhase hh f N z)‖^2) 0 1 =
      ∑ i ∈ Finset.range N, ‖inner ℂ (hermiteLp hh i) f‖^2 * ‖A (hermiteLp hh i)‖^2 := by
  have H := finite_phase_average
    (fun i => inner ℂ (hermiteLp hh i) f • A (hermiteLp hh i)) (Finset.range N)
  simpa only [partialPhase, map_sum, map_smul, smul_smul, norm_smul, mul_pow] using H

theorem observation_average {h : ℝ} (hh : 0 < h) (f : WaveSpace)
    (A : WaveSpace →L[ℂ] E) :
    HasSum (fun i => ‖inner ℂ (hermiteLp hh i) f‖^2 * ‖A (hermiteLp hh i)‖^2)
      ((2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, ‖A (oscillatorRotation hh t f)‖^2) := by
  let P := fun (N : ℕ) (t : ℝ) => partialPhase hh f N (circleMap 0 1 t)
  let F := fun N t => ‖A (P N t)‖^2
  let G := fun t => ‖A (oscillatorRotation hh t f)‖^2
  let μ := volume.restrict (Ioc (0:ℝ) (2*π))
  have hc (N : ℕ) : Continuous (F N) := by
    unfold F P partialPhase
    have hcircle := continuous_circleMap (0:ℂ) 1
    fun_prop
  have hb (N : ℕ) (t : ℝ) : ‖F N t‖ ≤ (‖A‖*‖f‖)^2 := by
    have H : ‖P N t‖ ≤ ‖f‖ := phaseWave_partial_bound hh f (by simp) (Finset.range N)
    rw [show F N t = ‖A (P N t)‖^2 by rfl, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _))) 2
  have ht (t : ℝ) : Tendsto (fun N => F N t) atTop (𝓝 (G t)) := by
    have he : G t = ‖A (phaseWave hh f (circleMap 0 1 t))‖^2 := by
      change ‖A (rotated hh t f)‖^2 = _
      rw [rotated, map_smul, norm_smul, oscillatorPhase_unit, one_mul]
    rw [he]
    have H := (phaseWave_sum hh f (show ‖circleMap 0 1 t‖ = 1 by simp)).tendsto_sum_nat
    exact (A.continuous.continuousAt.tendsto.comp H).norm.pow 2
  have hi : Integrable (fun _ : ℝ => (‖A‖*‖f‖)^2) μ := integrableOn_const measure_Ioc_lt_top.ne
  have H := (tendsto_integral_of_dominated_convergence (F := F) (f := G) _
    (fun N => (hc N).aestronglyMeasurable) hi
    (fun N => Eventually.of_forall (hb N)) (Eventually.of_forall ht)).const_mul ((2*π)⁻¹)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _]
  simp_rw [← partial_average hh f A, circleAverage, intervalIntegral.integral_of_le two_pi_pos.le,
    smul_eq_mul]
  exact H

#print axioms finite_phase_average
#print axioms observation_average
end Wigner.Fock
