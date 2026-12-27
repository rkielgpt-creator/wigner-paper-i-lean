module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! Actual inverse-generator integration by parts in the proof of (5.3).
The domain of the generator is explicit: no globally bounded generator
or inverse on the whole Hilbert space is presumed.  For the application
the differential, common domain and energy-band inverse estimates must
be supplied by the metaplectic/Williamson theory. -/

open MeasureTheory Set
open scoped InnerProductSpace Interval

namespace Wigner.SupplementPV

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The unbounded symmetric generator needs to act only on its common
linear domain.  Its inverse is evaluated at the fixed test vector. -/
theorem generator_move_to_inverse_vector_dot
    (D : Submodule ℂ H) (B : D →ₗ[ℂ] H)
    (hB : ∀ z u : D, ⟪(z:H), B u⟫_ℂ = ⟪B z, (u:H)⟫_ℂ)
    (c : ℝ) (u z : D) (v du : H)
    (hz : B z = v) (hu : du = (Complex.I*(c:ℂ)) • B u) :
    ⟪(z:H), du⟫_ℂ = (Complex.I*(c:ℂ))*⟪v, (u:H)⟫_ℂ := by
  rw [hu, inner_smul_right, hB z u, hz]

/-- On the fixed h,k shifts, the differentiated matrix coefficient is
integrated with its actual inverse-generator test vector, not an inverse
operator bound on the evolving high-energy state. -/
theorem inverse_generator_IBP_dot
    (u du z dz : ℝ → H) (v : H) (ψ dψ : ℝ → ℂ) (c : ℝ)
    (hu : ∀ t, HasDerivAt u (du t) t)
    (hz : ∀ t, HasDerivAt z (dz t) t)
    (hψ : ∀ t, HasDerivAt ψ (dψ t) t)
    (_hdu : Continuous du) (hdz : Continuous dz) (hdψ : Continuous dψ)
    (hmove : ∀ t, ⟪z t, du t⟫_ℂ = (Complex.I*(c:ℂ))*⟪v,u t⟫_ℂ)
    (hleft : ψ (-4) = 0) (hright : ψ 4 = 0) :
    (Complex.I*(c:ℂ)) * (∫ t in (-4:ℝ)..4, ψ t * ⟪v,u t⟫_ℂ)
      = -(∫ t in (-4:ℝ)..4, dψ t * ⟪z t,u t⟫_ℂ + ψ t * ⟪dz t,u t⟫_ℂ) := by
  let F : ℝ → ℂ := fun t => ψ t * ⟪z t,u t⟫_ℂ
  let A : ℝ → ℂ := fun t => ψ t * ⟪v,u t⟫_ℂ
  let R : ℝ → ℂ := fun t => dψ t * ⟪z t,u t⟫_ℂ + ψ t * ⟪dz t,u t⟫_ℂ
  let q : ℂ := Complex.I*(c:ℂ)
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  have hAc : Continuous A :=
    hψc.mul (continuous_const.inner huc)
  have hRc : Continuous R :=
    (hdψ.mul (hzc.inner huc)).add (hψc.mul (hdz.inner huc))
  have hderiv (t : ℝ) : HasDerivAt F (q*A t+R t) t := by
    convert (hψ t).mul ((hz t).inner ℂ (hu t)) using 1
    dsimp [q,A,R]
    rw [hmove t]
    ring
  have hFTC : (∫ t in (-4:ℝ)..4, q*A t+R t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t)
      (((hAc.const_mul q).add hRc).intervalIntegrable _ _)]
    simp [F,hleft,hright]
  rw [intervalIntegral.integral_add ((hAc.const_mul q).intervalIntegrable _ _)
    (hRc.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hFTC
  change q*(∫ t in (-4:ℝ)..4, A t) = -(∫ t in (-4:ℝ)..4, R t)
  exact eq_neg_of_add_eq_zero_left hFTC

/-- Precise quantitative IBP bound at a nonzero shift product.  The two
inverse-vector assumptions are the actual estimates supplied by (5.2)
on a unit input energy-band vector. -/
theorem inverse_generator_IBP_bound_dot
    (u du z dz : ℝ → H) (v : H) (ψ dψ : ℝ → ℂ) (c N K P P' : ℝ)
    (hc : c ≠ 0) (hN : 0 < N) (hK : 0 ≤ K) (hP : 0 ≤ P) (hP' : 0 ≤ P')
    (hu : ∀ t, HasDerivAt u (du t) t)
    (hz : ∀ t, HasDerivAt z (dz t) t)
    (hψ : ∀ t, HasDerivAt ψ (dψ t) t)
    (hdu : Continuous du) (hdz : Continuous dz) (hdψ : Continuous dψ)
    (hmove : ∀ t, ⟪z t, du t⟫_ℂ = (Complex.I*(c:ℂ))*⟪v,u t⟫_ℂ)
    (hleft : ψ (-4) = 0) (hright : ψ 4 = 0)
    (hunit : ∀ t, ‖u t‖ ≤ 1)
    (hzN : ∀ t, ‖z t‖ ≤ K/N) (hdzN : ∀ t, ‖dz t‖ ≤ K/N)
    (hψP : ∀ t, ‖ψ t‖ ≤ P) (hdψP : ∀ t, ‖dψ t‖ ≤ P') :
    ‖∫ t in (-4:ℝ)..4, ψ t * ⟪v,u t⟫_ℂ‖ ≤ 8*(P+P')*K/(N*|c|) := by
  have hrec := inverse_generator_IBP_dot u du z dz v ψ dψ c hu hz hψ hdu hdz hdψ
    hmove hleft hright
  let R : ℝ → ℂ := fun t => dψ t * ⟪z t,u t⟫_ℂ + ψ t * ⟪dz t,u t⟫_ℂ
  have hKN : 0 ≤ K/N := div_nonneg hK hN.le
  have hzU (t : ℝ) : ‖⟪z t,u t⟫_ℂ‖ ≤ K/N := calc
    _ ≤ ‖z t‖*‖u t‖ := norm_inner_le_norm _ _
    _ ≤ (K/N)*1 := mul_le_mul (hzN t) (hunit t) (norm_nonneg _) hKN
    _ = _ := mul_one _
  have hdzU (t : ℝ) : ‖⟪dz t,u t⟫_ℂ‖ ≤ K/N := calc
    _ ≤ ‖dz t‖*‖u t‖ := norm_inner_le_norm _ _
    _ ≤ (K/N)*1 := mul_le_mul (hdzN t) (hunit t) (norm_nonneg _) hKN
    _ = _ := mul_one _
  have hR (t : ℝ) : ‖R t‖ ≤ (P+P')*(K/N) := by
    dsimp [R]
    calc
      _ ≤ ‖dψ t * ⟪z t,u t⟫_ℂ‖+‖ψ t * ⟪dz t,u t⟫_ℂ‖ := norm_add_le _ _
      _ ≤ P'*(K/N)+P*(K/N) := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul (hdψP t) (hzU t) (norm_nonneg _) hP')
          (mul_le_mul (hψP t) (hdzU t) (norm_nonneg _) hP)
      _ = _ := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-4:ℝ)) (b := (4:ℝ)) (f := R) (fun t _ => hR t)
  norm_num at hbound
  have hnorm := congrArg norm hrec
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, norm_neg] at hnorm
  change |c| * ‖∫ t in (-4:ℝ)..4, ψ t * ⟪v,u t⟫_ℂ‖ = ‖∫ t in (-4:ℝ)..4, R t‖ at hnorm
  have hcp : 0 < |c| := abs_pos.mpr hc
  calc
    _ ≤ ((P+P')*(K/N)*8)/|c| := (le_div_iff₀ hcp).mpr (by
      rw [mul_comm, hnorm]
      exact hbound)
    _ = _ := by field_simp [ne_of_gt hN, ne_of_gt hcp]

/-- The trivial matrix element bound together with the nonzero-shift
IBP estimate gives the literal van der Corput minimum. -/
theorem inverse_generator_trivial_bound_dot
    (u : ℝ → H) (v : H) (ψ : ℝ → ℂ) (P : ℝ)
    (hunit : ∀ t, ‖u t‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hψ : ∀ t, ‖ψ t‖ ≤ P) :
    ‖∫ t in (-4:ℝ)..4, ψ t * ⟪v,u t⟫_ℂ‖ ≤ 8*P := by
  have hP : 0 ≤ P := (norm_nonneg (ψ 0)).trans (hψ 0)
  have h (t : ℝ) : ‖ψ t * ⟪v,u t⟫_ℂ‖ ≤ P := by
    rw [norm_mul]
    calc
      _ ≤ ‖ψ t‖ * (‖v‖*‖u t‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ P*(1*1) := mul_le_mul (hψ t)
        (mul_le_mul hv (hunit t) (norm_nonneg _) (by norm_num)) (by positivity) hP
      _ = _ := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-4:ℝ)) (b := (4:ℝ)) (f := fun t => ψ t * ⟪v,u t⟫_ℂ) (fun t _ => h t)
  convert hbound using 1
  rw [show (4:ℝ)-(-4)=8 by norm_num, abs_of_nonneg (by norm_num)]
  ring

#print axioms generator_move_to_inverse_vector_dot
#print axioms inverse_generator_IBP_dot
#print axioms inverse_generator_IBP_bound_dot
#print axioms inverse_generator_trivial_bound_dot

end Wigner.SupplementPV

