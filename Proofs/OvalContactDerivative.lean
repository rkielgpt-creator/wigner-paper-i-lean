module
public import OvalConvexCoordinates
public import OvalAngularCoordinateDerivative

@[expose] public section

/-! The physical contact, its normalized mask and one pair of holomorphic
coordinates with all interior derivative limits on a common arc. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Metric MeasureTheory Wigner.Fock
open scoped NNReal Pointwise

/-- Start with the physical progression and a prescribed frontier point.
The same witnesses give the normalized excess estimate and both derivative
limits. The normalized contact is at angle π on the moment curve. -/
theorem exists_contact_angular_derivative_data {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hInt : (interior K).Nonempty)
    {b c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√((n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ)))
    {P : ℂ} (hP : P ∈ frontier K) :
    ∃ (w : ℂ) (t s d : ℝ) (p : ℕ) (r : ℝ → ℝ),
      0 < s ∧ 0 < d ∧ 0 < p ∧ affinePhase w t s (-(d:ℂ)) = P ∧
      HasRadialMask (affinePhase w t s ⁻¹' K) r ∧ Continuous r ∧ r π = d ∧
      let q := fun u => (p:ℝ)*r u^2
      let v := radialMomentCurve q
      (p:ℝ)*d^2 = 1 ∧ q π = 1 ∧ v π = -1 ∧ (∀ u, 4/5 ≤ q u) ∧
      ∃ (hM : IsCompact (affinePhase w t s ⁻¹' K)) (L : ℝ≥0),
      |b/(p:ℝ)| ≤ 1/2 ∧ LipschitzWith L q ∧ (∀ᵐ u, DifferentiableAt ℝ q u) ∧
      (∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
        (hM.smul (√((p:ℝ)*((k:ℝ)+b/(p:ℝ))))) ≤ C*exp (-(3/4:ℝ)*(k:ℝ))) ∧
      ∃ S A : ℂ → ℂ, S (-1) = 1 ∧ A (-1) = ↑π ∧
        (∀ᶠ z in 𝓝 (-1:ℂ), z ∈ angularInterior q →
          AnalyticAt ℂ S z ∧ AnalyticAt ℂ A z ∧ deriv A z ≠ 0) ∧
        (∀ᶠ u in 𝓝 π, ContDiffAt ℝ 1 q u ∧ ContDiffAt ℝ 1 r u ∧
          ContinuousAt S (v u) ∧ ContinuousAt A (v u) ∧
          S (v u) = ↑(q u) ∧ A (v u) = ↑u ∧ deriv v u ≠ 0 ∧
          Tendsto (deriv S) (𝓝[angularInterior q] (v u)) (𝓝 (↑(deriv q u) / deriv v u)) ∧
          Tendsto (deriv A) (𝓝[angularInterior q] (v u)) (𝓝 (deriv v u)⁻¹)) := by
  obtain ⟨w,t,s,d,p,r,hs,hd,hp,hAt,hr,hcr,hrπ,hpd,hqπ,hvπ,hlo,hM,L,hρ,hL,hdq,hE',_⟩ :=
    exists_contact_angular_data hK hConv hInt hc hC hE hP
  let q := fun u => (p:ℝ)*r u^2
  let v := radialMomentCurve q
  have hcv : Convex ℝ (affinePhase w t s ⁻¹' K) := affinePhase_preimage_convex hConv w t s
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hlow (u) : 3/4 ≤ q u := (by norm_num : (3/4:ℝ) ≤ 4/5).trans (hlo u)
  have ha : exp (-(critical-(1-(3/4))/2)) < ‖v π‖ := by
    rw [show v π = -1 from hvπ,norm_neg,norm_one]
    apply Real.exp_lt_one_iff.mpr
    unfold critical
    have h := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    norm_num at h
    linarith
  obtain ⟨S,A,hi,hb⟩ := hr.convex_derivative_coordinates hM hcv hp' hρ
    (by norm_num : (1/2:ℝ) < 3/4) hlow hC hE' ha
  have hreg := hr.convex_contDiffAt hM hcv hp' hρ
    (by norm_num : (0:ℝ) < 3/4) hlow hC hE' ha
  obtain ⟨_,_,hS,hA,_⟩ := hb.self_of_nhds
  refine ⟨w,t,s,d,p,r,hs,hd,hp,hAt,hr,hcr,hrπ,hpd,hqπ,hvπ,hlo,hM,L,hρ,hL,hdq,hE',
    S,A,?_,?_,?_,?_⟩
  · simpa only [hvπ,hqπ,Complex.ofReal_one] using hS
  · simpa only [hvπ] using hA
  · simpa only [hvπ] using hi
  · filter_upwards [hreg.1.eventually (by simp),hreg.2.eventually (by simp),hb] with u hu hu' hu''
    exact ⟨hu,hu',hu''⟩

#print axioms exists_contact_angular_derivative_data
end Wigner.Oval
end
