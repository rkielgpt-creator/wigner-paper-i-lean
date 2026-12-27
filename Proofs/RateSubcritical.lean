module
public import RateAmplify
public import RatePerturb
public import RateBudget
public import CriticalSharpness

@[expose] public section

/-!
Sharpness of the strip rate below the critical width and at the
endpoint. The subcritical profiles have the form of a disk plus one
even cosine. We obtain one such profile for each sufficiently large R.
-/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Fock Wigner.Fock.Rate Wigner.Strip
variable {s g : ℝ}

theorem eventual_subcritical_examples (hs : 0 < s) (hc : s < critical)
    (hg : Rate.gamma s < g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ P : StripProfile s True True,
      Differentiable ℂ P.F ∧ dist P diskProfile < ε ∧ exp (-g * R^2) < P.excess hs R := by
  obtain ⟨g',t,p,d,B,hg'0,hg',ht,hp,hd,hB,hind⟩ := subcritical_indices hs hc hg
  obtain ⟨C,hC,hbudget⟩ := mask_budget hp hd
  obtain ⟨δ,hδ,hpert⟩ := disk_perturbation hs
  filter_upwards [eventually_ge_atTop (1:ℝ),hind,
    perturbHeight_small hs hd (lt_min hε hδ),amplified_response ht hs hd hB hC g']
    with R hR hi hsmall hamp
  have hR0 := zero_lt_one.trans_le hR
  obtain ⟨j,m,hjm,heven,hm,_,hdiag,he,he'⟩ := hi
  obtain ⟨β,b,hb,h⟩ := hamp j m hjm hm he he'
  have hsize := hsmall (m-j)
  rw [←hb] at hsize
  obtain ⟨hbε,hbδ⟩ := lt_min_iff.mp hsize.2
  obtain ⟨Q,hQ,hdist,hr,h0⟩ := hpert R hR0 (m-j) heven β b hbδ.le
  refine ⟨Q,hQ,hdist.trans_lt hbε,?_⟩
  let X := Q.physicalMask hs hR0
  have hx (θ : ℝ) : |X.r θ - R| ≤ 1/R := by
    unfold X
    rw [hr]
    dsimp only
    rw [add_sub_cancel_left,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg b) (abs_cos_le_one _)).trans hsize.1
  by_contra! hcontra
  have hEx : X.error ≤ exp (-g'*R^2) := hcontra.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg'.le) (sq_nonneg R)))
  have hu := hbudget X j m R g' hjm h0 hR hg'0 hx hdiag hEx
  rw [mask_coefficient hjm.le X.compact X.radial] at hu
  unfold X at hu
  rw [hr] at hu
  exact h.not_ge hu

theorem subcritical_examples (hs : 0 < s) (hc : s < critical) : StrictRateExamples hs := by
  intro g hg ε hε M
  obtain ⟨R,hR,P,hP,hD,h⟩ := ((eventually_gt_atTop M).and
    (eventual_subcritical_examples hs hc hg hε)).exists
  exact ⟨P,R,hP,hD,hR,h⟩

theorem strict_examples (hs : 0 < s) (hc : s ≤ critical) : StrictRateExamples hs := by
  rcases hc.eq_or_lt with rfl | h
  · exact critical_examples
  · exact subcritical_examples hs h

/-- The same sequence exhibits failure for every exponent at least Γ(s). -/
theorem sharp_sequence (hs : 0 < s) (hc : s ≤ critical) :
    ∃ (P : ℕ → StripProfile s True True) (R : ℕ → ℝ),
      (∀ n, Differentiable ℂ (P n).F ∧ 1 ≤ R n) ∧
      Tendsto P atTop (𝓝 diskProfile) ∧ Tendsto R atTop atTop ∧
      ∀ g, Rate.gamma s ≤ g →
        Tendsto (fun n => (P n).excess hs (R n) / exp (-g * R n ^ 2)) atTop atTop :=
  endpoint_sequence hs hc (strict_examples hs hc)

/-- The upper estimate fails at and above the optimal exponent even on
the centrally symmetric, entire, positively curved subclass. -/
theorem sharp_no_uniform_rate (hs : 0 < s) (hc : s ≤ critical)
    (hg : Rate.gamma s ≤ g) :
    ¬ ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ P : StripProfile s True True,
      Differentiable ℂ P.F → dist P diskProfile < ε → ∀ R : ℝ, 1 ≤ R →
      P.excess hs R ≤ C * exp (-g * R^2) :=
  no_uniform_rate_at_or_above hs hc (strict_examples hs hc) hg

#print axioms eventual_subcritical_examples
#print axioms subcritical_examples
#print axioms strict_examples
#print axioms sharp_sequence
#print axioms sharp_no_uniform_rate
end Wigner.Oval.StripProfile
