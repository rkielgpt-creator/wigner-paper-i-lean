module
public import OvalLoss
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
namespace Wigner.Fock
open Real Set MeasureTheory intervalIntegral

def ovalBudget (ρ η A B : ℝ) : ℝ :=
  (π*η/ρ)*A + B * (√(2*ρ/π))⁻¹ * (4 * √(π*η/ρ))

variable {K : Set ℂ} {z : ℂ} {ρ η A B : ℝ}

def OvalCap (K : Set ℂ) (z : ℂ) (η A B : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t, 0 < f t →
    let u := ovalGap K z t
    0 < u ∧ u < 2*η ∧ f t ≤ A + B * (√u)⁻¹

theorem oval_period (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K)
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hf : Measurable f) (hp : ∀ t, 0 ≤ f t)
    (hper : Function.Periodic f (2*π)) (hs : OvalCap K z η A B f) :
    (∀ a b, IntervalIntegrable f volume a b) ∧
    ∀ a : ℝ, (∫ t in a..a+2*π, f t) ≤ 2 * ovalBudget ρ η A B := by
  obtain ⟨θ,hθ,he⟩ := exists_ovalGap_normal hK hne hconv hρ hz
  have hπ := Real.pi_pos
  have h0 : 0 ≤ π/2 := by positivity
  have quarter (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      IntervalIntegrable (fun t => f (θ + σ*t)) volume 0 (π/2) ∧
      (∫ t in (0:ℝ)..π/2, f (θ + σ*t)) ≤ ovalBudget ρ η A B := by
    let g := fun t => f (θ + σ*t)
    have mg : Measurable g := hf.comp (by fun_prop : Measurable (fun t => θ + σ*t))
    obtain ⟨hi,hb⟩ := oval_loss hK hne hρ hθ hσ hη hA hB
      (mg.indicator (measurableSet_Ioc (a := (0:ℝ)) (b := π/2)))
      (indicator_nonneg (fun t _ => hp _)) (by
        intro t ht
        by_cases h : t ∈ Ioc 0 (π/2)
        · rw [indicator_of_mem h] at ht ⊢
          exact ⟨⟨h.1.le,h.2⟩,hs _ ht⟩
        · simp [h] at ht)
    rw [MeasureTheory.integral_indicator measurableSet_Ioc] at hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0, integral_of_le h0]
    exact ⟨(integrable_indicator_iff measurableSet_Ioc).mp hi,hb⟩
  have hr := quarter 1 (.inl rfl)
  have hl := quarter (-1) (.inr rfl)
  simp only [one_mul, integral_comp_add_left, add_zero] at hr
  simp only [neg_one_mul, ← sub_eq_add_neg, integral_comp_sub_left, sub_zero] at hl
  have ir : IntervalIntegrable f volume θ (θ+π/2) := by
    apply (IntervalIntegrable.comp_add_left_iff (c := θ)).mp
    simpa using hr.1
  have il : IntervalIntegrable f volume (θ-π/2) θ := by
    apply (IntervalIntegrable.comp_sub_left_iff θ).mp
    simpa using hl.1.symm
  have ho : θ + π/2 ≤ θ - π/2 + 2*π := by linarith
  have eq : EqOn (fun _ => (0:ℝ)) f (Icc (θ+π/2) (θ-π/2+2*π)) := by
    intro t ht
    apply le_antisymm (hp t)
    by_contra! h
    have ht' := (hs t h).1
    rw [show t = θ+(t-θ) by ring] at ht'
    exact (not_lt_of_ge (Real.cos_nonpos_of_pi_div_two_le_of_le
      (show π/2 ≤ t-θ by linarith [ht.1]) (by linarith [ht.2]))) (he _ ht')
  have io : IntervalIntegrable f volume (θ+π/2) (θ-π/2+2*π) := by
    apply IntervalIntegrable.congr _ (intervalIntegrable_const (c := (0:ℝ)))
    rw [uIoc_of_le ho]
    exact eq.mono Ioc_subset_Icc_self
  refine ⟨hper.intervalIntegrable (by positivity) ((il.trans ir).trans io), ?_⟩
  intro a
  rw [hper.intervalIntegral_add_eq a (θ-π/2),
    ← integral_add_adjacent_intervals (il.trans ir) io,
    ← integral_add_adjacent_intervals il ir,
    ← integral_congr (show EqOn (fun _ => (0:ℝ)) f (uIcc (θ+π/2) (θ-π/2+2*π)) by
      rw [uIcc_of_le ho]; exact eq), intervalIntegral.integral_const, smul_zero, add_zero]
  linarith [hl.2,hr.2]

#print axioms oval_period
end Wigner.Fock
