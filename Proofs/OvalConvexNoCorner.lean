module
public import OvalConvexTraces
public import OvalAngularNoCorner

@[expose] public section

/-! Continuous slopes of the squared profile on every angular arc above the threshold.
Compactness, convexity and the profile lower bound discharge all regularity inputs. -/

noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock
open scoped NNReal Pointwise

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ l D θ : ℝ}

/-- The radial function in the mask is the Lipschitz function supplied by convexity.
The profile is Lipschitz and differentiable almost everywhere. -/
theorem HasRadialMask.convex_profile_regular (hr : HasRadialMask K r) (hk : IsCompact K)
    (hc : Convex ℝ K) (hi : K ∈ 𝓝 (0:ℂ)) (hκ : 0 < κ) :
    Continuous r ∧ ∃ L : ℝ≥0, LipschitzWith L (fun t => κ*r t^2) ∧
      ∀ᵐ t, DifferentiableAt ℝ (fun u => κ*r u^2) t := by
  obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.mp hi
  obtain ⟨b,hb,hB⟩ := hk.isBounded.subset_closedBall_lt 0 0
  obtain ⟨R,hR,hbnd,M,hM⟩ := convexMask_exists_lipschitz_radial hk hc ha hb hA hB
  have he : R = r := funext fun t =>
    (hR.eq_inv_gauge hk hc hi t).trans (hr.eq_inv_gauge hk hc hi t).symm
  subst R
  let s := fun t => κ*r t^2
  let L : ℝ≥0 := ⟨κ*(2*b)*M,by positivity⟩
  have hL : LipschitzWith L s := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    have he : s x-s y = κ*((r x-r y)*(r x+r y)) := by dsimp [s]; ring
    have hsum := add_nonneg (hr.1 x) (hr.1 y)
    have hd := hM.dist_le_mul x y
    rw [Real.dist_eq] at hd
    rw [Real.dist_eq,he,abs_mul,abs_mul,abs_of_pos hκ,abs_of_nonneg hsum]
    change _ ≤ (κ*(2*b)*(M:ℝ))*dist x y
    have hbound : r x+r y ≤ 2*b := by linarith [(hbnd x).2,(hbnd y).2]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hd hbound hsum (by positivity)) hκ.le).trans_eq (by ring)
  refine ⟨hM.continuous,L,hL,?_⟩
  let g := fun u => (L:ℝ)*u+s u
  have hg : Monotone g := by
    intro x y hxy
    have h := hL.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    dsimp [g]
    nlinarith [le_trans (le_abs_self (s x-s y)) h]
  filter_upwards [hg.ae_differentiableAt] with t ht
  have hh : DifferentiableAt ℝ (fun x : ℝ => (L:ℝ)*x) t := by fun_prop
  convert ht.sub hh using 1
  funext x
  simp [g,s]

/-- The no-corner theorem for the original compact convex mask. -/
theorem HasRadialMask.convex_no_corner (hr : HasRadialMask K r) (hk : IsCompact K)
    (hc : Convex ℝ K) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 < l)
    (hs : ∀ t, l ≤ κ*r t^2) (hD : 0 ≤ D)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hk.smul (√(κ*(k+ρ)))) ≤ D*exp (-l*k))
    (hγ : exp (-(critical-(1-l)/2)) < ‖radialMomentCurve (fun t => κ*r t^2) θ‖) :
    let s := fun t => κ*r t^2
    let m := fun t => derivWithin s (Ioi t) t
    m θ = derivWithin s (Iio θ) θ ∧ HasDerivAt s (m θ) θ ∧ ContinuousAt m θ := by
  have hi := hr.nhds_zero_of_lower hk hκ hl hs
  obtain ⟨hcont,L,hL,hd⟩ := hr.convex_profile_regular hk hc hi hκ
  obtain ⟨ha,hb,hta,htb⟩ := hr.convex_profile_traces hk hc hi κ θ
  exact hr.angular_no_corner hk hcont hκ hρ hl hs hD hE hL hd hγ ha hb hta htb

private theorem contDiffAt_profile_of_slopes {s m : ℝ → ℝ} {θ c : ℝ}
    (hc : Continuous s) (hγ : c < ‖radialMomentCurve s θ‖)
    (hd : ∀ t, c < ‖radialMomentCurve s t‖ → HasDerivAt s (m t) t ∧ ContinuousAt m t) :
    ContDiffAt ℝ 1 s θ := by
  let U := {t | c < ‖radialMomentCurve s t‖}
  have hv : Continuous (radialMomentCurve s) := by
    unfold radialMomentCurve
    fun_prop
  have hu : U ∈ 𝓝 θ := (isOpen_lt continuous_const hv.norm).mem_nhds hγ
  have hm : ContinuousOn m U := fun t ht => (hd t ht).2.continuousWithinAt
  let T : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  exact contDiffAt_one_iff.mpr ⟨T ∘ m,U,hu,T.continuous.comp_continuousOn hm,
    fun t ht => (hd t ht).1.hasFDerivAt⟩

private theorem radius_contDiff_of_profile {r : ℝ → ℝ} {κ θ : ℝ} (hr : ∀ t, 0 ≤ r t)
    (hκ : 0 < κ) (hs : 0 < κ*r θ^2) (hd : ContDiffAt ℝ 1 (fun t => κ*r t^2) θ) :
    ContDiffAt ℝ 1 r θ := by
  have he : (fun t => √(κ*r t^2/κ)) = r := by
    funext t
    rw [mul_div_cancel_left₀ _ hκ.ne',Real.sqrt_sq (hr t)]
  rw [← he]
  exact (hd.div_const κ).sqrt (div_pos hs hκ).ne'

/-- The squared profile and the radius are continuously differentiable near any
angle satisfying the strict threshold, with no smoothness assumption on the mask. -/
theorem HasRadialMask.convex_contDiffAt (hr : HasRadialMask K r) (hk : IsCompact K)
    (hc : Convex ℝ K) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 < l)
    (hs : ∀ t, l ≤ κ*r t^2) (hD : 0 ≤ D)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hk.smul (√(κ*(k+ρ)))) ≤ D*exp (-l*k))
    (hγ : exp (-(critical-(1-l)/2)) < ‖radialMomentCurve (fun t => κ*r t^2) θ‖) :
    ContDiffAt ℝ 1 (fun t => κ*r t^2) θ ∧ ContDiffAt ℝ 1 r θ := by
  have hi := hr.nhds_zero_of_lower hk hκ hl hs
  obtain ⟨_,L,hL,_⟩ := hr.convex_profile_regular hk hc hi hκ
  have h := contDiffAt_profile_of_slopes
    (m := fun t => derivWithin (fun u => κ*r u^2) (Ioi t) t) hL.continuous hγ
    (fun _ ht => (hr.convex_no_corner hk hc hκ hρ hl hs hD hE ht).2)
  exact ⟨h,radius_contDiff_of_profile hr.1 hκ (hl.trans_le (hs θ)) h⟩

#print axioms HasRadialMask.convex_profile_regular
#print axioms HasRadialMask.convex_no_corner
#print axioms HasRadialMask.convex_contDiffAt
end Wigner.Oval
end
