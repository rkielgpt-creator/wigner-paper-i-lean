module
public import OvalAngularLocalInverse
public import OvalAngularInverseTrace
public import OvalAngularPolar
public import OvalContactDerivative

@[expose] public section

/-! Combining the actual interior derivatives, upper-side inverse and
reflection to obtain real analyticity of the radius at a physical contact. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock
open scoped NNReal Pointwise

variable {s : ℝ → ℝ} {S A : ℂ → ℂ} {a : ℝ}

/-- A profile with the proved interior coordinates is real analytic at
the chosen angle. No inverse branch is assumed. -/
theorem angular_profile_analyticAt (hs : 0 < s a) (hc : ContDiffAt ℝ 1 s a)
    (hi : ∀ᶠ z in 𝓝 (radialMomentCurve s a), z ∈ angularInterior s →
      AnalyticAt ℂ S z ∧ AnalyticAt ℂ A z ∧ deriv A z ≠ 0)
    (hb : ∀ᶠ t in 𝓝 a,
      let v := radialMomentCurve s
      ContinuousAt S (v t) ∧ ContinuousAt A (v t) ∧
      S (v t) = ↑(s t) ∧ A (v t) = ↑t ∧ deriv v t ≠ 0 ∧
      Tendsto (deriv S) (𝓝[angularInterior s] (v t)) (𝓝 (↑(deriv s t) / deriv v t)) ∧
      Tendsto (deriv A) (𝓝[angularInterior s] (v t)) (𝓝 (deriv v t)⁻¹)) :
    AnalyticAt ℝ s a := by
  obtain ⟨B,hB,hBI,hBt⟩ := angular_local_inverse (A := A) hs hc
    (hi.mono (fun _ h hz => (h hz).2.1)) (hb.mono (fun _ h => ⟨h.2.1,h.2.2.2.1⟩))
    hb.self_of_nhds.2.2.2.2.2.2
  exact angular_inverse_trace_analyticAt hi hb hB hBI hBt

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ l D : ℝ}

/-- On every angular arc above the strict threshold the convex radial
profile and the radius are real analytic. -/
theorem HasRadialMask.convex_profile_analyticAt (hr : HasRadialMask K r)
    (hK : IsCompact K) (hc : Convex ℝ K) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2)
    (hl : 1/2 < l) (hs : ∀ t, l ≤ κ*r t^2) (hD : 0 ≤ D)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ D*exp (-l*k))
    (ha : exp (-(critical-(1-l)/2)) < ‖radialMomentCurve (fun t => κ*r t^2) a‖) :
    AnalyticAt ℝ (fun t => κ*r t^2) a ∧ AnalyticAt ℝ r a := by
  have hl0 := lt_trans (by norm_num : (0:ℝ) < 1/2) hl
  have hs0 := hl0.trans_le (hs a)
  have hpos : 0 < r a := by
    apply lt_of_le_of_ne (hr.1 a)
    intro h
    rw [← h] at hs0
    simp at hs0
  have hreg := (hr.convex_contDiffAt hK hc hκ hρ hl0 hs hD hE ha).1
  obtain ⟨S,A,hi,hb⟩ := hr.convex_derivative_coordinates hK hc hκ hρ hl hs hD hE ha
  have han := angular_profile_analyticAt (s := fun t => κ*r t^2) (a := a) hs0 hreg hi hb
  exact ⟨han,angular_radius_analyticAt hκ hr.1 hpos han⟩

/-- For every physical frontier point, the actual excess estimate
produces a recentered affine chart with an analytic radial germ at π. -/
theorem exists_contact_analytic_radius (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) {b c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√((n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ)))
    {P : ℂ} (hP : P ∈ frontier K) :
    ∃ (w : ℂ) (t s d : ℝ) (r : ℝ → ℝ),
      0 < s ∧ 0 < d ∧ affinePhase w t s (-(d:ℂ)) = P ∧
      HasRadialMask (affinePhase w t s ⁻¹' K) r ∧ r π = d ∧ AnalyticAt ℝ r π := by
  obtain ⟨w,t,s,d,p,r,hs,hd,hp,hAt,hr,_,hrπ,_,hqπ,hvπ,_,_,_,_,_,_,_,
    S,A,_,_,hi,hb⟩ := exists_contact_angular_derivative_data hK hConv hInt hc hC hE hP
  let q := fun u => (p:ℝ)*r u^2
  have hq : 0 < q π := by rw [show q π = 1 from hqπ]; exact zero_lt_one
  have hi' : ∀ᶠ z in 𝓝 (radialMomentCurve q π), z ∈ angularInterior q →
      AnalyticAt ℂ S z ∧ AnalyticAt ℂ A z ∧ deriv A z ≠ 0 := by
    rw [show radialMomentCurve q π = -1 from hvπ]
    exact hi
  have han := angular_profile_analyticAt hq hb.self_of_nhds.1 hi' (hb.mono (fun _ h => h.2.2))
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  exact ⟨w,t,s,d,r,hs,hd,hAt,hr,hrπ,angular_radius_analyticAt hp' hr.1 (by rwa [hrπ]) han⟩

#print axioms angular_profile_analyticAt
#print axioms HasRadialMask.convex_profile_analyticAt
#print axioms exists_contact_analytic_radius
end Wigner.Oval
end
