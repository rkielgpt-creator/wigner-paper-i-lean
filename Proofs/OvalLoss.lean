module
public import OvalAngle
public import SegmentMass

@[expose] public section

/-! The exterior endpoint loss for an actual compact convex projection.
A quarter-turn estimate independent of the direction and exterior point. -/
noncomputable section
namespace Wigner.Fock
open Real Set MeasureTheory

theorem oval_loss {K : Set ℂ} {z : ℂ} {θ σ ρ η A B : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hρ : 0 < ρ) (hθ : ρ ≤ ovalGap K z θ) (hσ : σ = 1 ∨ σ = -1)
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hf : Measurable f) (hp : ∀ t, 0 ≤ f t)
    (hs : ∀ t, 0 < f t → t ∈ Icc 0 (π/2) ∧
      let u := ovalGap K z (θ + σ*t)
      0 < u ∧ u < 2*η ∧ f t ≤ A + B * (√u)⁻¹) :
    Integrable f ∧ (∫ t, f t) ≤
      (π*η/ρ)*A + B * (√(2*ρ/π))⁻¹ * (4 * √(π*η/ρ)) := by
  let u := fun t => ovalGap K z (θ + σ*t)
  let R := ovalAngleEnd u
  let d := π*η/ρ
  let c := 2*ρ/π
  let C := B * (√c)⁻¹
  let I := Ioc (R-d) R
  let g := I.indicator (fun t => A + C * (√|t-R|)⁻¹)
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hcd : c*d = 2*η := by unfold c d; field_simp
  have hn : ∀ᵐ t : ℝ, t ≠ R := by simp [ae_iff, measure_singleton]
  have hle : f ≤ᵐ[volume] g := by
    filter_upwards [hn] with t ht
    change f t ≤ I.indicator (fun t => A + C * (√|t-R|)⁻¹) t
    rcases (hp t).eq_or_lt with he | he
    · rw [← he]
      exact indicator_nonneg (fun _ _ => by positivity) _
    obtain ⟨hi, hu, hsmall, hf'⟩ := hs t he
    have htR : t < R := lt_of_le_of_ne (le_ovalAngleEnd (u := u) hi hu) ht
    have hx : c * (R-t) ≤ u t := ovalGap_angle_lower hK hne hρ hθ hσ hi.1 hu
    have hi' : t ∈ I := by
      refine ⟨?_, htR.le⟩
      have : R-t < d := lt_of_mul_lt_mul_left (hx.trans_lt (hsmall.trans_eq hcd.symm)) hc.le
      linarith
    rw [indicator_of_mem hi', abs_of_neg (sub_neg.mpr htR), neg_sub]
    have hi'' := inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc (sub_pos.mpr htR)))
      (Real.sqrt_le_sqrt hx)
    rw [Real.sqrt_mul hc.le, mul_inv] at hi''
    apply hf'.trans
    unfold C
    rw [mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi'' hB)
  have hf₀ : Integrable (fun _ : ℝ => A) (volume.restrict I) := by
    unfold I
    exact integrable_const _
  have hi := (intervalIntegrable_inv_sqrt_abs_sub R (R-d) R).1
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr
    (hf₀.add (hi.const_mul C))
  have hfi := hg.mono' hf.aestronglyMeasurable (by
    filter_upwards [hle] with t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg (hp t)])
  refine ⟨hfi, (integral_mono_ae hfi hg hle).trans ?_⟩
  have hr : R-d ≤ R := sub_le_self _ hd.le
  have hb := integral_inv_sqrt_abs_sub_le R hr
  rw [intervalIntegral.integral_of_le hr, sub_sub_cancel] at hb
  unfold g I
  rw [integral_indicator measurableSet_Ioc, integral_add hf₀ (hi.const_mul C),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_sub_cancel, max_eq_left hd.le,
    integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hC)

#print axioms oval_loss
end Wigner.Fock
