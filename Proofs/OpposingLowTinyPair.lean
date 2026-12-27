module
public import OpposingLowTinyMajor

@[expose] public section

/-! A direct bound for the retained scalar pairing, uniform in the
angular order, on a short interval of the physical input energy. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingShell (Data)
open Flandrin.OpposingCutoff Flandrin.OpposingCutoff.Small
open scoped Real ComplexConjugate
variable {M A q T τ b : ℝ}

theorem tinyMask_outer (hM : 0 < M) (hT : 0 < T) (q s : ℝ) {U V : ℝ}
    (h : (2*T)^2*M < U) :
    retainedEnergyMask (annularMask s T) (diskMask T) (√M) (q*√M) (U,V) = 0 := by
  have hx : 0 ≤ U := (by positivity : 0 ≤ (2*T)^2*M).trans h.le
  have hsq : 2*T ≤ (√M)⁻¹ * √U := by
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (Real.le_sqrt (by positivity) hx).mpr (by rw [mul_pow,Real.sq_sqrt hM.le]; exact h.le)
  have hz := annularMask_outer s hT hsq
  rw [mul_pow,Real.sq_sqrt hx] at hz
  rw [retainedEnergyMask,hz,Complex.ofReal_zero,zero_mul]

theorem tinyPrefactor (hb : 1 ≤ b) (M : ℝ) (hq : 0 < q)
    (hz : τ/q ∈ Icc (1/4:ℝ) 3) :
    ‖((4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/M) τ)^2)⁻¹‖ ≤ (q^2)⁻¹ := by
  have h := kernelFactor_bound hb M hq hz
  rw [kernelFactor,norm_mul,norm_inv,norm_wave,inv_one,mul_one,mul_div_cancel₀ _ hq.ne',
    zpow_neg,show (2:ℤ) = ((2:ℕ):ℤ) by rfl,zpow_natCast] at h
  exact h

theorem tiny_scalar_pair (hb : 1 ≤ b) (hM : 0 < M) (hT : 0 < T) (hq : 0 < q)
    (hz : τ/q ∈ Icc (1/4:ℝ) 3) (hA : 0 ≤ A) (s t : ℝ) (ℓ : ℕ) (v f : Data ℝ)
    (hf : ∀ᵐ V ∂volume, A < V → f V = 0) :
    ‖retainedScalarPair b (1/M) τ t 1
      (retainedEnergyMask (annularMask s T) (diskMask T) (√M) (q*√M)) ℓ
      (retainedRescale 1 v) (retainedRescale 1 f)‖ ≤
      ((q^2)⁻¹ * Real.pi^2 * (A * ‖f‖)) * ((2*T)^2*M * ‖v‖) := by
  let B := (2*T)^2*M
  have hB : 0 ≤ B := by unfold B; positivity
  simp only [retainedScalarPair,retainedRescale,Real.sqrt_one,Complex.ofReal_one,one_mul]
  refine tinyMajor_pair hB (by positivity) v (ae_of_all _ ?_)
  intro U hU
  rw [mul_right_comm _ (A * ‖f‖)]
  have hu := tinyMajor_nonneg B v U
  refine tinyMajor_pair hA (by positivity) f ?_
  filter_upwards [hf] with V hv hV
  have hv' := tinyMajor_nonneg A f V
  by_cases hx : B < U
  · simp only [tinyMask_outer hM hT q s hx,zero_mul,norm_zero]
    positivity
  by_cases hy : A < V
  · simp only [hv hy,mul_zero,norm_zero]
    positivity
  have h₁ := tinyMajor_le v ⟨hU.le,not_lt.mp hx⟩
  have h₂ := tinyMajor_le f ⟨hV.le,not_lt.mp hy⟩
  simp only [norm_mul,RCLike.norm_conj]
  have hp := retainedEnergyMask_bound (annularMask s T) (diskMask T) (√M) (q*√M) (U,V)
  have ha := (mul_le_of_le_one_left (norm_nonneg _) hp).trans (tinyPrefactor hb M hq hz)
  calc
    _ ≤ ((q^2)⁻¹ * (Real.pi^2 * √U * √V)) * (‖v U‖ * ‖f V‖) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ha (retained_radial_contraction (zero_lt_one.trans_le hb)
          (by positivity) τ t hU.le hV.le ℓ) (norm_nonneg _) (by positivity)) (by positivity)
    _ = (q^2)⁻¹*Real.pi^2 * ((√U * ‖v U‖) * (√V * ‖f V‖)) := by ring
    _ ≤ _ := by
      rw [mul_assoc _ (tinyMajor B v U)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) hu) (by positivity)

end Wigner.Opposing.Tube
