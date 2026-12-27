module
public import WignerEndpointGaussianTailDot

@[expose] public section

/-!
OUR-ADAPTATION, Paper I Lemma 3.7 (pp.18--20). The local density is
literally zero off the open domain, and is the nonzero complex
exponential of its real height immediately inside the domain. This
module makes the last analytic contradiction explicit, with the
original Lemma 3.3(ii) from CarrierLocal. The decay estimate remains a
hypothesis to be discharged by the finite weighted-moment and restricted
Schwartz packet proof, not a new assumption in the final paper theorem.
Source only, awaiting native Lean 4.37.1.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology

/-- The density in the endpoint proof, before localization. The exponent
has the sign of the physical separated-center cross Wigner pairing. -/
def endpointDensityRawDot (D : Set ℝ) (f : ℝ → ℝ) (κ Δ : ℝ) : ℝ → ℂ :=
  D.indicator (fun y => Complex.exp (-((κ:ℂ)+Complex.I*(Δ:ℂ))*(f y:ℂ)))

/-- The cutoff in the position variable is exactly the closed symmetric
interval around the finite endpoint, not a smoothed or nonzero left tail. -/
def endpointDensityDot (D : Set ℝ) (f : ℝ → ℝ) (κ Δ a r : ℝ) : ℝ → ℂ :=
  (Icc (a-r) (a+r)).indicator (endpointDensityRawDot D f κ Δ)

theorem endpointDensityRaw_norm_dot {D : Set ℝ} {f : ℝ → ℝ} {κ Δ q : ℝ}
    (hq : q ∈ D) : ‖endpointDensityRawDot D f κ Δ q‖ = exp (-κ*f q) := by
  rw [endpointDensityRawDot,Set.indicator_of_mem hq,Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  ring

theorem endpointDensity_norm_dot {D : Set ℝ} {f : ℝ → ℝ} {κ Δ a r q : ℝ}
    (hq : q ∈ D) (hq' : q ∈ Icc (a-r) (a+r)) :
    ‖endpointDensityDot D f κ Δ a r q‖ = exp (-κ*f q) := by
  rw [endpointDensityDot,Set.indicator_of_mem hq',endpointDensityRaw_norm_dot hq]

/-- Measurability uses the actual domain indicator and an everywhere
measurable representative of the height. The representative is irrelevant
off D, where the density and weighted moment vanish. -/
theorem endpointDensityRaw_measurable_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) (κ Δ : ℝ) :
    Measurable (endpointDensityRawDot D f κ Δ) := by
  unfold endpointDensityRawDot
  have hfc : Measurable (fun y => (f y:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hf
  exact (Complex.continuous_exp.measurable.comp (measurable_const.mul hfc)).indicator hD

theorem endpointDensity_measurable_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) (κ Δ a r : ℝ) :
    Measurable (endpointDensityDot D f κ Δ a r) := by
  exact (endpointDensityRaw_measurable_dot hD hf κ Δ).indicator measurableSet_Icc

theorem endpointDensity_compact_dot (D : Set ℝ) (f : ℝ → ℝ) (κ Δ a r : ℝ) :
    HasCompactSupport (endpointDensityDot D f κ Δ a r) := by
  have hs : Function.support (endpointDensityDot D f κ Δ a r) ⊆ Icc (a-r) (a+r) := by
    intro y hy
    by_contra h
    exact hy (by simp [endpointDensityDot,h])
  change IsCompact (closure (Function.support (endpointDensityDot D f κ Δ a r)))
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)

/-- A supporting-line lower bound suffices even if f diverges to +∞
at its finite left endpoint. No boundedness of f near that endpoint
is assumed. -/
theorem endpointDensityRaw_growth_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a A B : ℝ} (hκ : 0 ≤ κ)
    (hLower : ∀ y ∈ D, -B-A*|y-a| ≤ f y) :
    ∀ y, ‖endpointDensityRawDot D f κ Δ y‖ ≤ exp (κ*B)*exp ((κ*A)*|y-a|) := by
  intro y
  by_cases hy : y ∈ D
  · rw [endpointDensityRaw_norm_dot hy,← exp_add]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hLower y hy) hκ]
  · simp [endpointDensityRawDot,hy,le_of_lt (mul_pos (exp_pos _) (exp_pos _))]

theorem endpointDensity_bound_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r A B : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hLower : ∀ y ∈ D, -B-A*|y-a| ≤ f y) :
    ∀ y, ‖endpointDensityDot D f κ Δ a r y‖ ≤ exp (κ*B+(κ*A)*r) := by
  intro y
  by_cases hy : y ∈ Icc (a-r) (a+r)
  · rw [endpointDensityDot,Set.indicator_of_mem hy]
    refine (endpointDensityRaw_growth_dot (Δ:=Δ) hκ hLower y).trans ?_
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hh : |y-a| ≤ r := by
      rw [abs_le]
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left hh (mul_nonneg hκ hA)) _
  · simp [endpointDensityDot,hy,(exp_pos _).le]

theorem endpointDensity_zero_left_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r : ℝ} (hleft : ∀ y, y < a → y ∉ D) :
    ∀ y, y < a → endpointDensityDot D f κ Δ a r y=0 := by
  intro y hy
  have hn := hleft y hy
  unfold endpointDensityDot endpointDensityRawDot
  simp [hn]

/-- At every interior point strictly inside the positional cutoff the
density is continuous and nonzero. In particular the possible
discontinuity exactly at the endpoint is not used by the proof. -/
theorem endpointDensity_continuousAt_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r q : ℝ} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hq : q ∈ D) (hq' : q ∈ Ioo (a-r) (a+r)) :
    ContinuousAt (endpointDensityDot D f κ Δ a r) q := by
  let g : ℝ → ℂ := fun y => Complex.exp (-((κ:ℂ)+Complex.I*(Δ:ℂ))*(f y:ℂ))
  have hfq : ContinuousAt f q := (hf q hq).continuousAt (hD.mem_nhds hq)
  have hg : ContinuousAt g q := by
    unfold g
    exact Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hfq))
  have he : g =ᶠ[𝓝 q] endpointDensityDot D f κ Δ a r := by
    filter_upwards [hD.mem_nhds hq, isOpen_Ioo.mem_nhds hq'] with y hy hz
    simp [g,endpointDensityDot,endpointDensityRawDot,hy,hz.1.le,hz.2.le]
  exact hg.congr_of_eventuallyEq he.symm

theorem endpointDensity_ne_zero_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r q : ℝ} (hq : q ∈ D) (hq' : q ∈ Icc (a-r) (a+r)) :
    endpointDensityDot D f κ Δ a r q≠0 := by
  rw [endpointDensityDot,Set.indicator_of_mem hq',endpointDensityRawDot,Set.indicator_of_mem hq]
  exact Complex.exp_ne_zero _

/-- The final analytic contradiction in Lemma 3.7: if the cutoff
density of a proper open domain decayed exponentially under the
positive-sign Gaussian transform near its finite left endpoint, the
one-sided continuation theorem would force a nonzero interior value to
vanish. Only continuity immediately inside D and a supporting lower
bound are used. No entire extension and no convex bounded-operator
theorem are assumed here. -/
theorem endpointDensity_no_decay_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r A B c C : ℝ} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hm : Measurable f) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hr : 0 < r)
    (hleft : ∀ y, y < a → y ∉ D) (hright : Ioo a (a+r) ⊆ D)
    (hLower : ∀ y ∈ D, -B-A*|y-a| ≤ f y) (hc : 0 < c)
    (hdec : ∀ᶠ M : ℝ in atTop, ∀ x : ℝ, |x-a| ≤ r/4 →
      ‖gaussianH (endpointDensityDot D f κ Δ a r) M x‖ ≤ C*exp (-c*M)) :
    False := by
  obtain ⟨ρ,hρ,hρr,H⟩ := gaussian_local_continuation (r:=r/4) (by positivity) hc
  have hρr' : ρ < r/4 := (lt_min_iff.mp hρr).2
  let x := a+ρ/2
  have hx : a < x := by unfold x; linarith
  have hx' : x < a+ρ := by unfold x; linarith
  have hxI : x ∈ Ioo (a-r) (a+r) := by
    constructor <;> unfold x <;> linarith
  have hxD : x ∈ D := hright ⟨hx,hxI.2⟩
  have hj := H (h:=endpointDensityDot D f κ Δ a r)
    (x₀:=a) (endpointDensity_measurable_dot hD.measurableSet hm κ Δ a r)
    (endpointDensity_bound_dot hκ hA hLower) (endpointDensity_compact_dot D f κ Δ a r) hdec
  have hzero : endpointDensityDot D f κ Δ a r x=0 :=
    hj.2 (fun y _ hy => endpointDensity_zero_left_dot (κ:=κ) (Δ:=Δ) (r:=r) hleft y hy)
      x hx hx' (endpointDensity_continuousAt_dot hD hf hxD hxI)
  exact endpointDensity_ne_zero_dot hxD ⟨hxI.1.le,hxI.2.le⟩ hzero

#print axioms endpointDensityRaw_norm_dot
#print axioms endpointDensity_norm_dot
#print axioms endpointDensityRaw_measurable_dot
#print axioms endpointDensity_measurable_dot
#print axioms endpointDensity_compact_dot
#print axioms endpointDensityRaw_growth_dot
#print axioms endpointDensity_bound_dot
#print axioms endpointDensity_zero_left_dot
#print axioms endpointDensity_continuousAt_dot
#print axioms endpointDensity_ne_zero_dot
#print axioms endpointDensity_no_decay_dot
end Wigner.NegativeCorrection
