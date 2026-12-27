module
public import WignerEndpointWeightedTailDot

@[expose] public section

/-!
Paper I, Lemma 3.7. Once the weighted finite modulation moment has
exponential Gaussian decay on the narrow real interval, the precise
near/far comparisons give the impossible one-sided density decay.
This is the analytic endpoint implication; the physical packet and
weighted integration-by-parts proof is a separate preceding lemma.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology

def endpointWidthDot (M : ℝ) : ℝ := √(1/M)

theorem endpointWidth_pos_dot {M : ℝ} (hM : 0 < M) :
    0 < endpointWidthDot M := by
  unfold endpointWidthDot
  positivity

theorem endpointWidth_sq_dot {M : ℝ} (hM : 0 < M) :
    (endpointWidthDot M)^2=1/M := by
  unfold endpointWidthDot
  exact sq_sqrt (by positivity)

theorem endpointWeighted_no_decay_dot {D : Set ℝ} {f : ℝ → ℝ}
    {κ Δ a r A B c C : ℝ} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hm : Measurable f) (hκ : 0 < κ) (hκ' : κ ≤ 1/8)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (hleft : ∀ y, y < a → y ∉ D) (hright : Ioo a (a+r) ⊆ D)
    (hLower : ∀ y ∈ D, -B-A*|y-a| ≤ f y) (hc : 0 < c) (hC : 0 ≤ C)
    (hdec : ∀ᶠ M : ℝ in atTop, ∀ x : ℝ, |x-a| ≤ r/4 →
      ‖gaussianH (endpointWeightedMomentDot D f κ Δ (endpointWidthDot M) M) M x‖ ≤
        C*exp (-c*M)) :
    False := by
  let h := endpointDensityDot D f κ Δ a r
  let g := fun M => endpointWeightedMomentDot D f κ Δ (endpointWidthDot M) M
  let K := exp (κ*B)
  let L := κ*A
  let E := √2*exp (κ*(B+A*r))+1
  let d := min (1/128:ℝ) (κ/8)
  have hK : 0 ≤ K := by unfold K; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hd : 0 < d := by unfold d; positivity
  have hhm : Measurable h := endpointDensity_measurable_dot hD.measurableSet hm κ Δ a r
  have hraw : ∀ y, ‖endpointDensityRawDot D f κ Δ y‖ ≤ K*exp (L*|y-a|) :=
    endpointDensityRaw_growth_dot hκ.le hLower
  have hh : ∀ y, ‖h y‖ ≤ K*exp (L*|y-a|) := by
    intro y
    by_cases hy : y ∈ Icc (a-r) (a+r)
    · simpa [h,endpointDensityDot,hy] using hraw y
    · simp [h,endpointDensityDot,hy] ; positivity
  have hgm : ∀ᶠ M : ℝ in atTop, ∀ x : ℝ, |x-a| ≤ r/4 →
      Integrable (fun y => gaussianFactor M (x:ℂ) y*g M y) ∧
      Integrable (fun y => gaussianFactor M (x:ℂ) y*h y) ∧
      ‖gaussianH (g M) M x‖ ≤ C*exp (-c*M) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hdec] with M hM hdM
    intro x hx
    have hp : 0 < M := by linarith
    have hσ := endpointWidth_pos_dot hp
    have hmM : Measurable (g M) :=
      endpointWeightedMoment_measurable_dot hD.measurableSet hm κ Δ (endpointWidthDot M) M
    have hg : ∀ y, ‖g M y‖ ≤ K*exp (L*|y-a|) := fun y =>
      (endpointWeightedMoment_norm_le_dot hσ y).trans (hraw y)
    exact ⟨endpointGaussian_growth_integrable_dot hM hL hK hmM.aestronglyMeasurable hg,
      endpointGaussian_growth_integrable_dot hM hL hK hhm.aestronglyMeasurable hh,
      hdM x hx⟩
  have hnear : ∀ᶠ M : ℝ in atTop, ∀ y, |y-a| ≤ r →
      ‖g M y-h y‖ ≤ E*exp (-d*M) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*(B+A*r))] with M hM hlarge
    intro y hy
    have hp : 0 < M := by linarith
    exact endpointWeightedMoment_near_dot hκ hκ' (endpointWidth_pos_dot hp) hp
      (endpointWidth_sq_dot hp) hA hB hr hlarge hLower hy
  have hfar : ∀ᶠ M : ℝ in atTop, ∀ y, r < |y-a| →
      ‖g M y-h y‖ ≤ K*exp (L*|y-a|) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with M hM
    intro y hy
    have hp : 0 < M := by linarith
    exact endpointWeightedMoment_far_dot hκ.le (endpointWidth_pos_dot hp) hLower hy
  obtain ⟨γ,K',hγ,hnew⟩ := endpointGaussian_decay_transfer_dot hr hL hK hC hE hc hd hgm hnear hfar
  exact endpointDensity_no_decay_dot hD hf hm hκ.le hA hr hleft hright hLower hγ hnew

#print axioms endpointWidth_pos_dot
#print axioms endpointWidth_sq_dot
#print axioms endpointWeighted_no_decay_dot
end Wigner.NegativeCorrection
