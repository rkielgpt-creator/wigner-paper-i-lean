module
public import LocalShiftBump

@[expose] public section

/-! Local integration by parts. The evolution needs a differential
only in the fixed window, and the two inverse-vector estimates are
needed only for shifts in the oscillatory range. -/

noncomputable section
namespace Wigner.SupplementPV
open Set MeasureTheory
open scoped InnerProductSpace Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : H} {u : ℝ → H} {c N K P : ℝ} {ψ : ℝ → ℂ}

/-- Control of the fixed input vector by the inverse of the moving
generator, after shifting the generator across the inner product. -/
def InverseOnWindow (u : ℝ → H) (v : H) (c N K : ℝ) : Prop :=
  ∃ z dz : ℝ → H, ContinuousOn dz (Icc (-4) 4) ∧
    ∀ t ∈ Icc (-4:ℝ) 4, HasDerivAt z (dz t) t ∧ ‖z t‖ ≤ K/N ∧ ‖dz t‖ ≤ K/N ∧
      ∃ du : H, HasDerivAt u du t ∧ ⟪z t,du⟫_ℂ = (Complex.I*(c:ℂ))*⟪v,u t⟫_ℂ

theorem LocalBump.inverse_bound (hb : LocalBump ψ P) (hu : Continuous u)
    (hunit : ∀ t, ‖u t‖ ≤ 1) (hN : 0 < N) (hK : 0 ≤ K)
    (hc : c ≠ 0) (h : InverseOnWindow u v c N K) :
    ‖∫ t, ψ t * ⟪v,u t⟫_ℂ‖ ≤ 16*P*K/(N*|c|) := by
  obtain ⟨dψ,hψ,hdψ,hdP⟩ := hb.smooth
  obtain ⟨z,dz,hcD,hw⟩ := h
  let q : ℂ := Complex.I*(c:ℂ)
  let A : ℝ → ℂ := fun t => ψ t * ⟪v,u t⟫_ℂ
  let F : ℝ → ℂ := fun t => ψ t * ⟪z t,u t⟫_ℂ
  let R : ℝ → ℂ := fun t => dψ t * ⟪z t,u t⟫_ℂ + ψ t * ⟪dz t,u t⟫_ℂ
  have he : [[(-4:ℝ),4]] = Icc (-4) 4 := uIcc_of_le (by norm_num)
  have hzc : ContinuousOn z (Icc (-4) 4) :=
    fun t ht => (hw t ht).1.continuousAt.continuousWithinAt
  have hAc : Continuous A := hb.cont.mul (continuous_const.inner hu)
  have hRc : ContinuousOn R [[(-4:ℝ),4]] := by
    rw [he]
    exact (hdψ.continuousOn.mul (hzc.inner hu.continuousOn)).add
      (hb.cont.continuousOn.mul (hcD.inner hu.continuousOn))
  have hd (t : ℝ) (ht : t ∈ [[(-4:ℝ),4]]) : HasDerivAt F (q*A t+R t) t := by
    rw [he] at ht
    obtain ⟨hz,_,_,du,hdu,hm⟩ := hw t ht
    convert (hψ t).mul (hz.inner ℂ hdu) using 1
    dsimp [q,A,R]
    rw [hm]
    ring
  have hFTC : (∫ t in (-4:ℝ)..4, q*A t+R t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hAc.const_mul q).continuousOn.add hRc).intervalIntegrable)]
    simp [F,hb.support (-4) (by norm_num),hb.support 4 (by norm_num)]
  rw [intervalIntegral.integral_add ((hAc.const_mul q).intervalIntegrable _ _)
    hRc.intervalIntegrable,intervalIntegral.integral_const_mul] at hFTC
  have hrec := congrArg norm (eq_neg_of_add_eq_zero_left hFTC)
  simp only [q,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,norm_neg] at hrec
  have hKN := div_nonneg hK hN.le
  have haux (t : ℝ) (a : H) (ha : ‖a‖ ≤ K/N) (b : ℂ) (hb' : ‖b‖ ≤ P) :
      ‖b * ⟪a,u t⟫_ℂ‖ ≤ P*(K/N) := by
    rw [norm_mul]
    apply mul_le_mul hb' _ (norm_nonneg _) hb.nonneg
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul ha (hunit t)
      (norm_nonneg _) hKN).trans_eq (mul_one _))
  have hR (t : ℝ) (ht : t ∈ Ι (-4:ℝ) 4) : ‖R t‖ ≤ 2*P*(K/N) := by
    have ht' := uIoc_subset_uIcc ht
    rw [he] at ht'
    obtain ⟨_,hz,hdz,_⟩ := hw t ht'
    exact (norm_add_le _ _).trans ((add_le_add
      (haux t _ hz _ (hdP t)) (haux t _ hdz _ (hb.bound t))).trans_eq (by ring))
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hR
  norm_num at hbound
  have hcp := abs_pos.mpr hc
  rw [hb.coeff_window]
  calc
    _ ≤ (2*P*(K/N)*8)/|c| := (le_div_iff₀ hcp).mpr (by
      rw [mul_comm]
      exact hrec.trans_le hbound)
    _ = _ := by field_simp; ring

theorem LocalBump.majorant (hb : LocalBump ψ P) (hu : Continuous u)
    (hunit : ∀ t, ‖u t‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hN : 0 < N) (hK : 0 ≤ K)
    (h : 1 < N*|c| → InverseOnWindow u v c N K) :
    ‖∫ t, ψ t * ⟪v,u t⟫_ℂ‖ ≤ (8*P+16*P*K) * vanDerCorputMajorantDot (N*|c|) := by
  have hP := hb.nonneg
  unfold vanDerCorputMajorantDot
  rcases le_or_gt (N*|c|) 1 with hl | hl
  · rw [max_eq_left hl,inv_one,mul_one,hb.coeff_window]
    exact (inverse_generator_trivial_bound_dot u v ψ P hunit hv hb.bound).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [max_eq_right hl.le,← div_eq_mul_inv]
    have hc : c ≠ 0 := fun he => by norm_num [he] at hl
    exact (hb.inverse_bound hu hunit hN hK hc (h hl)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

#print axioms LocalBump.inverse_bound
#print axioms LocalBump.majorant
end Wigner.SupplementPV
