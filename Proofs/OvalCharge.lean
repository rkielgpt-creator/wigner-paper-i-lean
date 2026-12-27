module
public import OvalPeriod

@[expose] public section

/-! Upper and lower projection losses and the full angular charge inequality. -/
noncomputable section
namespace Wigner.Fock
open Real Set MeasureTheory intervalIntegral

variable {K : Set ℂ} {z : ℂ} {ρ η A B : ℝ}

theorem ovalGap_continuous (hK : IsCompact K) (z : ℂ) :
    Continuous (ovalGap K z) := by
  have h := hK.continuous_sSup (f := lineProjection) (by
    change Continuous (fun p : ℝ × ℂ => lineProjection p.1 p.2)
    unfold lineProjection
    fun_prop)
  exact Continuous.sub (by unfold lineProjection; fun_prop :
    Continuous (fun t => lineProjection t z)) h

theorem ovalGap_periodic (K : Set ℂ) (z : ℂ) :
    Function.Periodic (ovalGap K z) (2*π) := by
  intro t
  have h : lineProjection (t + 2*π) = lineProjection t := by
    funext w
    simp [lineProjection, cos_add_two_pi, sin_add_two_pi]
  simp only [ovalGap,h]

def ovalExcess (K : Set ℂ) (z : ℂ) (t : ℝ) : ℝ :=
  max 0 (max (ovalGap K z t) (ovalGap K z (t+π)))

def capPart (K : Set ℂ) (z : ℂ) (η : ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < ovalGap K z t ∧ ovalGap K z t < 2*η then α t else 0

theorem capPart_bound (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K)
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {α : ℝ → ℝ} (ha : Measurable α) (hp : ∀ t, 0 ≤ α t)
    (hper : Function.Periodic α (2*π))
    (hs : ∀ t, 0 < ovalGap K z t → ovalGap K z t < 2*η →
      α t ≤ A + B * (√(ovalGap K z t))⁻¹) :
    (∀ a b, IntervalIntegrable (capPart K z η α) volume a b) ∧
    ∀ a : ℝ, (∫ t in a..a+2*π, capPart K z η α t) ≤ 2 * ovalBudget ρ η A B := by
  apply oval_period hK hne hconv hρ hz hη hA hB
  · have hg := (ovalGap_continuous hK z).measurable
    exact Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hg).inter
      (measurableSet_lt hg (measurable_const (a := 2*η)))) ha measurable_const
  · intro t
    unfold capPart
    split
    · exact hp t
    · exact le_rfl
  · intro t
    simp only [capPart, ovalGap_periodic K z t, hper t]
  · intro t ht
    unfold capPart at ht ⊢
    split <;> rename_i h
    · exact ⟨h.1,h.2,hs t h.1 h.2⟩
    · simp [h] at ht

def ovalTrim (K : Set ℂ) (z : ℂ) (η : ℝ) (α χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  χ (ovalExcess K z t / η) * (α t - 1/4)

theorem oval_charge (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K)
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsmall : 4 * ovalBudget ρ η A B ≤ π/2)
    {α χ : ℝ → ℝ} (ha : Measurable α) (hp : ∀ t, 0 ≤ α t)
    (hper : Function.Periodic α (2*π))
    (hs : ∀ t, 0 < ovalExcess K z t →
      α t ≤ A + B * (√(ovalExcess K z t))⁻¹)
    (hin : ∀ t, ovalExcess K z t = 0 → α t = 0)
    (hc : ∀ u, χ u ∈ Icc (0:ℝ) 1) (hc' : ∀ u, 2 ≤ u → χ u = 1)
    (hi : IntervalIntegrable α volume 0 (2*π))
    (hj : IntervalIntegrable (ovalTrim K z η α χ) volume 0 (2*π))
    {b : ℝ} (hrad : (∫ t in (0:ℝ)..2*π, α t)/(2*π) + b = 1) :
    (∫ t in (0:ℝ)..2*π, ovalTrim K z η α χ t)/(2*π) + b ≥ 1/2 := by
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
  obtain ⟨h1,g1⟩ := capPart_bound hK hne hconv hρ hz hη hA hB ha hp hper
    (fun t h _ => hb t _ h (le_max_of_le_right (le_max_left _ _)))
  obtain ⟨h2,g2⟩ := capPart_bound hK hne hconv hρ hz hη hA hB
    (ha.comp (by fun_prop : Measurable (fun t : ℝ => t-π))) (fun t => hp _) hβ
    (fun t h _ => hb (t-π) _ h (by
      unfold ovalExcess
      rw [sub_add_cancel]
      exact le_max_of_le_right (le_max_right _ _)))
  let l := capPart K z η α
  let r := fun t => capPart K z η β (t+π)
  have ir : IntervalIntegrable r volume 0 (2*π) := by
    simpa [r,β,Function.comp_def] using (h2 π (2*π+π)).comp_add_right π
  have gr : (∫ t in (0:ℝ)..2*π, r t) ≤ 2 * ovalBudget ρ η A B := by
    unfold r
    rw [integral_comp_add_right, zero_add, add_comm (2*π)]
    exact g2 π
  have il := h1 0 (2*π)
  have gl : (∫ t in (0:ℝ)..2*π, l t) ≤ 2 * ovalBudget ρ η A B := by
    simpa only [zero_add] using g1 0
  have aux (t : ℝ) : α t - ovalTrim K z η α χ t ≤ 1/4 + l t + r t := by
    have hl : 0 ≤ l t := by unfold l capPart; split <;> [exact hp t; exact le_rfl]
    have hr : 0 ≤ r t := by
      simp only [r, capPart, β, add_sub_cancel_right]
      split <;> [exact hp t; exact le_rfl]
    unfold ovalTrim
    by_cases h : 2*η ≤ ovalExcess K z t
    · rw [hc' _ ((le_div_iff₀ hη).mpr h)]
      linarith
    have hle : α t ≤ l t + r t := by
      unfold ovalExcess at h
      have hu := (le_max_left (ovalGap K z t) (ovalGap K z (t+π))).trans
        (le_max_right (0:ℝ) _)
      have hv := (le_max_right (ovalGap K z t) (ovalGap K z (t+π))).trans
        (le_max_right (0:ℝ) _)
      by_cases hx : 0 < ovalGap K z t
      · have he : l t = α t := ite_eq_left ⟨hx,hu.trans_lt (lt_of_not_ge h)⟩
        linarith
      by_cases hy : 0 < ovalGap K z (t+π)
      · have he : r t = α t := by
          unfold r capPart
          rw [ite_eq_left ⟨hy,hv.trans_lt (lt_of_not_ge h)⟩]
          simp [β]
        linarith
      rw [hin t (max_eq_left (max_le (le_of_not_gt hx) (le_of_not_gt hy)))]
      exact add_nonneg hl hr
    have hh := hc (ovalExcess K z t / η)
    linarith [mul_nonneg hh.1 (hp t),hh.2]
  have h0 : 0 < 2*π := by positivity
  have hconst : IntervalIntegrable (fun _ => (1:ℝ)/4) volume 0 (2*π) :=
    intervalIntegrable_const
  have he := intervalIntegral.integral_mono h0.le (hi.sub hj) ((hconst.add il).add ir) aux
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_add (hconst.add il) ir,
    intervalIntegral.integral_add hconst il, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at he
  have hdiv : ((∫ t in (0:ℝ)..2*π, α t) -
      (∫ t in (0:ℝ)..2*π, ovalTrim K z η α χ t))/(2*π) ≤ 1/2 := by
    apply (div_le_iff₀ h0).mpr
    unfold l at gl
    linarith
  rw [sub_div] at hdiv
  linarith

#print axioms oval_charge
end Wigner.Fock
