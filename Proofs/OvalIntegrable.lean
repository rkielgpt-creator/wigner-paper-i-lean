module
public import OvalCharge

@[expose] public section

/-! Integrability of the angular density and of its measurable cutoff. -/
noncomputable section
namespace Wigner.Fock
open Real Set MeasureTheory intervalIntegral

variable {K : Set ℂ} {z : ℂ} {ρ η A B : ℝ} {α χ : ℝ → ℝ}

theorem oval_density_intervalIntegrable
    (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : Measurable α) (hp : ∀ t, 0 ≤ α t) (hper : Function.Periodic α (2*π))
    (hs : ∀ t, 0 < ovalExcess K z t →
      α t ≤ A + B * (√(ovalExcess K z t))⁻¹)
    (hin : ∀ t, ovalExcess K z t = 0 → α t = 0) (a b : ℝ) :
    IntervalIntegrable α volume a b := by
  have hb (t u : ℝ) (hu : 0 < u) (h : u ≤ ovalExcess K z t) :
      α t ≤ A + B * (√u)⁻¹ := by
    apply (hs t (hu.trans_le h)).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt h)) hB)
  let β := fun t => α (t-π)
  have hβ : Function.Periodic β (2*π) := by
    intro t
    unfold β
    rw [add_sub_right_comm, hper _]
  have hd : (0:ℝ) < 1/2 := by norm_num
  have il := (capPart_bound hK hne hconv hρ hz hd hA hB ha hp hper
    (fun t h _ => hb t _ h (le_max_of_le_right (le_max_left _ _)))).1 a b
  have iβ := (capPart_bound hK hne hconv hρ hz hd hA hB
    (ha.comp (by fun_prop : Measurable (fun t : ℝ => t-π))) (fun t => hp _) hβ
    (fun t h _ => hb (t-π) _ h (by
      unfold ovalExcess
      rw [sub_add_cancel]
      exact le_max_of_le_right (le_max_right _ _)))).1 (a+π) (b+π)
  let l := capPart K z (1/2) α
  let r := fun t => capPart K z (1/2) β (t+π)
  have ir : IntervalIntegrable r volume a b := by
    simpa only [r, β, Function.comp_def, add_sub_cancel_right] using iβ.comp_add_right π
  have iC : IntervalIntegrable (fun _ => A + B) volume a b := intervalIntegrable_const
  refine ((iC.add il).add ir).mono_fun' ha.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  change ‖α t‖ ≤ A + B + l t + r t
  rw [Real.norm_eq_abs, abs_of_nonneg (hp t)]
  have hl : 0 ≤ l t := by unfold l capPart; split <;> [exact hp t; exact le_rfl]
  have hr : 0 ≤ r t := by
    unfold r capPart
    split <;> [exact hp _; exact le_rfl]
  by_cases h : 1 ≤ ovalExcess K z t
  · have hfar : α t ≤ A + B := by simpa using hb t 1 one_pos h
    exact (hfar.trans (le_add_of_nonneg_right hl)).trans (le_add_of_nonneg_right hr)
  have hsml : ovalExcess K z t < 2*(1/2) := by linarith
  by_cases hx : 0 < ovalGap K z t
  · have he : l t = α t := ite_eq_left ⟨hx,lt_of_le_of_lt
      (le_max_of_le_right (le_max_left _ _)) hsml⟩
    linarith
  by_cases hy : 0 < ovalGap K z (t+π)
  · have he : r t = α t := by
      unfold r capPart
      rw [ite_eq_left ⟨hy,lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hsml⟩]
      simp [β]
    linarith
  rw [hin t (max_eq_left (max_le (le_of_not_gt hx) (le_of_not_gt hy)))]
  exact add_nonneg (add_nonneg (add_nonneg hA hB) hl) hr

theorem ovalTrim_intervalIntegrable (hK : IsCompact K) (z : ℂ) (η : ℝ)
    (ha : Measurable α) (hp : ∀ t, 0 ≤ α t)
    (hm : Measurable χ) (hc : ∀ u, χ u ∈ Icc (0:ℝ) 1)
    {a b : ℝ} (hi : IntervalIntegrable α volume a b) :
    IntervalIntegrable (ovalTrim K z η α χ) volume a b := by
  have hg := ovalGap_continuous hK z
  have he : Continuous (ovalExcess K z) :=
    continuous_const.max (hg.max (hg.comp (continuous_id.add continuous_const)))
  have ht : Measurable (ovalTrim K z η α χ) :=
    (hm.comp (he.measurable.div_const η)).mul (ha.sub measurable_const)
  have iC : IntervalIntegrable (fun _ => (1:ℝ)/4) volume a b := intervalIntegrable_const
  refine (hi.add iC).mono_fun' ht.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have h := hc (ovalExcess K z t / η)
  change ‖ovalTrim K z η α χ t‖ ≤ α t + 1/4
  rw [ovalTrim, norm_mul, Real.norm_eq_abs, abs_of_nonneg h.1]
  apply (mul_le_of_le_one_left (norm_nonneg _) h.2).trans
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hp t),
    abs_of_nonneg (show (0:ℝ) ≤ 1/4 by norm_num)] using norm_sub_le (α t) ((1:ℝ)/4)

theorem oval_charge_of_measurable
    (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K)
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsmall : 4 * ovalBudget ρ η A B ≤ π/2)
    (ha : Measurable α) (hp : ∀ t, 0 ≤ α t) (hper : Function.Periodic α (2*π))
    (hs : ∀ t, 0 < ovalExcess K z t →
      α t ≤ A + B * (√(ovalExcess K z t))⁻¹)
    (hin : ∀ t, ovalExcess K z t = 0 → α t = 0)
    (hm : Measurable χ) (hc : ∀ u, χ u ∈ Icc (0:ℝ) 1) (hc' : ∀ u, 2 ≤ u → χ u = 1)
    {b : ℝ} (hrad : (∫ t in (0:ℝ)..2*π, α t)/(2*π) + b = 1) :
    (∫ t in (0:ℝ)..2*π, ovalTrim K z η α χ t)/(2*π) + b ≥ 1/2 := by
  have hi := oval_density_intervalIntegrable hK hne hconv hρ hz hA hB ha hp hper hs hin 0 (2*π)
  have hj := ovalTrim_intervalIntegrable hK z η ha hp hm hc hi
  exact oval_charge hK hne hconv hρ hz hη hA hB hsmall ha hp hper hs hin hc hc' hi hj hrad

#print axioms oval_charge_of_measurable
end Wigner.Fock
