module
public import OvalContactParameters
public import OvalAngularCoordinates

@[expose] public section

/-! One-sided holomorphic coordinates at convex contacts. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Metric MeasureTheory Wigner.Fock
open scoped NNReal

private theorem scaled_square_regular {r : ℝ → ℝ} {K : ℝ≥0} (hr : LipschitzWith K r)
    {b κ : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (h : ∀ u, r u ∈ Icc 0 b) :
    ∃ L : ℝ≥0, LipschitzWith L (fun u => κ*r u^2) ∧
      ∀ᵐ u, DifferentiableAt ℝ (fun t => κ*r t^2) u := by
  let s := fun u => κ*r u^2
  let L : ℝ≥0 := ⟨κ*(2*b)*K,by positivity⟩
  have hL : LipschitzWith L s := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    have he : s x-s y = κ*((r x-r y)*(r x+r y)) := by dsimp [s]; ring
    have hsum : 0 ≤ r x+r y := add_nonneg (h x).1 (h y).1
    have hr' := hr.dist_le_mul x y
    rw [Real.dist_eq] at hr'
    rw [Real.dist_eq,he,abs_mul,abs_mul,abs_of_pos hκ,abs_of_nonneg hsum]
    change _ ≤ (κ*(2*b)*(K:ℝ))*dist x y
    have hbound : r x+r y ≤ 2*b := by linarith [(h x).2,(h y).2]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hr' hbound hsum (by positivity)) hκ.le).trans_eq (by ring)
  refine ⟨L,hL,?_⟩
  let g := fun u => (L:ℝ)*u+s u
  have hg : Monotone g := by
    intro x y hxy
    have h' := hL.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)] at h'
    dsimp [g]
    nlinarith [le_trans (le_abs_self (s x-s y)) h']
  filter_upwards [hg.ae_differentiableAt] with u hu
  have hh : DifferentiableAt ℝ (fun v : ℝ => (L:ℝ)*v) u := by fun_prop
  convert hu.sub hh using 1
  funext v
  simp [g,s]

/-- Normalized contact with the same witnesses for its physical progression,
radial regularity, and one-sided holomorphic coordinates. -/
theorem exists_contact_angular_data {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hInt : (interior K).Nonempty)
    {b c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√((n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ)))
    {P : ℂ} (hP : P ∈ frontier K) :
    ∃ (w : ℂ) (t s d : ℝ) (p : ℕ) (r : ℝ → ℝ),
      0 < s ∧ 0 < d ∧ 0 < p ∧ affinePhase w t s (-(d:ℂ)) = P ∧
      HasRadialMask (affinePhase w t s ⁻¹' K) r ∧ Continuous r ∧ r π = d ∧
      let q := fun u => (p:ℝ)*r u^2
      (p:ℝ)*d^2 = 1 ∧ q π = 1 ∧ radialMomentCurve q π = -1 ∧ (∀ u, 4/5 ≤ q u) ∧
      ∃ (hM : IsCompact (affinePhase w t s ⁻¹' K)) (L : ℝ≥0),
      |b/(p:ℝ)| ≤ 1/2 ∧ LipschitzWith L q ∧ (∀ᵐ u, DifferentiableAt ℝ q u) ∧
      (∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
        (hM.smul (√((p:ℝ)*((k:ℝ)+b/(p:ℝ))))) ≤ C*exp (-(3/4:ℝ)*(k:ℝ))) ∧
      ∃ F A : ℂ → ℂ,
        (∀ᶠ z in 𝓝 (-1:ℂ), z ∈ angularInterior q →
          AnalyticAt ℂ F z ∧ AnalyticAt ℂ A z) ∧
        (∀ᶠ u in 𝓝 π, ContinuousAt F (radialMomentCurve q u) ∧
          ContinuousAt A (radialMomentCurve q u) ∧
          F (radialMomentCurve q u) = ↑(q u) ∧ A (radialMomentCurve q u) = ↑u) := by
  obtain ⟨t,s,l,hs,hl,h0,hn,hL,hplus,hminus⟩ := exists_contact_triangle hK hInt hP
  obtain ⟨p,hp,hb,hcp,hd,hdl,hpd⟩ := exists_contact_index (b := b) hl hc
  let d := (√(p:ℝ))⁻¹
  change 0 < d at hd
  change (d^2)⁻¹ = (p:ℝ) at hpd
  let w := affinePhase P t s (d:ℂ)
  let H := affinePhase P t s ⁻¹' K
  let M := affinePhase w t s ⁻¹' K
  have he (z : ℂ) : affinePhase w t s z = affinePhase P t s ((d:ℂ)+z) := by
    have hS : phaseSqueeze s ((d:ℂ)+z) = phaseSqueeze s (d:ℂ) + phaseSqueeze s z := by
      apply Complex.ext <;> simp [phaseSqueeze,mul_add]
    dsimp [w,affinePhase]
    rw [hS,map_add,add_assoc]
  have hAt : affinePhase w t s (-(d:ℂ)) = P := by
    rw [he,add_neg_cancel]
    have hZ : phaseSqueeze s 0 = 0 := by apply Complex.ext <;> simp [phaseSqueeze]
    simp [affinePhase,hZ]
  have hM : IsCompact M := affinePhase_preimage_compact hK hs w t
  have hHConv : Convex ℝ H := affinePhase_preimage_convex hConv P t s
  have hMConv : Convex ℝ M := affinePhase_preimage_convex hConv w t s
  obtain ⟨hi,hray⟩ := normalizedContact_disk_and_ray hHConv hd hdl h0 hn hL hplus hminus
  have hi' : ball (0:ℂ) (2*d/√5) ⊆ M := by
    intro z hz
    change affinePhase w t s z ∈ K
    rw [he]
    exact hi hz
  obtain ⟨B,hB,ho⟩ := hM.isBounded.subset_closedBall_lt 0 0
  have ha : 0 < 2*d/√5 := by positivity
  obtain ⟨r,hr,hbounds,L,hLip⟩ := convexMask_exists_lipschitz_radial hM hMConv ha hB hi' ho
  have hcut (x : ℝ) (hx : 0 < x) : circleMap 0 x π ∈ M ↔ x ≤ d := by
    change affinePhase w t s (circleMap 0 x π) ∈ K ↔ _
    rw [he,show circleMap 0 x π = -(x:ℂ) by simp [circleMap,Complex.exp_mul_I]]
    exact hray x hx
  have hrπ : r π = d := le_antisymm
    ((hcut _ (ha.trans_le (hbounds π).1)).1
      ((hr.2 π (r π) (ha.trans_le (hbounds π).1)).2 le_rfl))
    ((hr.2 π d hd).1 ((hcut d hd).2 le_rfl))
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hsπ : (p:ℝ)*r π^2 = 1 := by rw [hrπ,← hpd,inv_mul_cancel₀ (pow_ne_zero _ hd.ne')]
  have hslo (u : ℝ) : 4/5 ≤ (p:ℝ)*r u^2 := by
    have heq : (p:ℝ)*(2*d/√5)^2 = 4/5 := by
      rw [← hpd,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
      calc
        _ = ((d^2)⁻¹*d^2)*(4/5) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hd.ne'),one_mul]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (hbounds u).1 2) hp'.le
  have hρ : |b/(p:ℝ)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    linarith
  have hRate : (3/4:ℝ) ≤ c*(p:ℝ) := (by norm_num : (3/4:ℝ) ≤ 1).trans hcp
  have hE' := localizationExcess_affine_subsequence hK hs w hp hb hRate hC hE (t := t)
  obtain ⟨J,hJ,hdiff⟩ := scaled_square_regular hLip hp' hB.le
    (fun u => ⟨ha.le.trans (hbounds u).1,(hbounds u).2⟩)
  obtain ⟨F,A,hFA,hVal⟩ := hr.angular_coordinates hM hLip.continuous hp' hρ
    (by norm_num : (1/2:ℝ) < 3/4) (fun u => (by norm_num : (3/4:ℝ) ≤ 4/5).trans (hslo u))
    hC hE' hJ hdiff hsπ
  have hz : radialMomentCurve (fun u => (p:ℝ)*r u^2) π = -1 := by
    simp [radialMomentCurve,hsπ,Complex.exp_mul_I]
  have hpNorm : (p:ℝ)*d^2 = 1 := by simpa only [hrπ] using hsπ
  refine ⟨w,t,s,d,p,r,hs,hd,hp,hAt,hr,hLip.continuous,hrπ,hpNorm,hsπ,hz,hslo,
    hM,J,hρ,hJ,hdiff,hE',F,A,?_,hVal⟩
  simpa only [hz] using hFA

#print axioms exists_contact_angular_data

theorem exists_contact_angular_coordinates {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hInt : (interior K).Nonempty)
    {b c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√((n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ)))
    {P : ℂ} (hP : P ∈ frontier K) :
    ∃ (w : ℂ) (t s d : ℝ) (p : ℕ) (r : ℝ → ℝ),
      0 < s ∧ 0 < d ∧ 0 < p ∧ affinePhase w t s (-(d:ℂ)) = P ∧
      HasRadialMask (affinePhase w t s ⁻¹' K) r ∧ Continuous r ∧ r π = d ∧
      let q := fun u => (p:ℝ)*r u^2
      (∀ u, 4/5 ≤ q u) ∧
      ∃ F A : ℂ → ℂ,
        (∀ᶠ z in 𝓝 (-1:ℂ), z ∈ angularInterior q →
          AnalyticAt ℂ F z ∧ AnalyticAt ℂ A z) ∧
        (∀ᶠ u in 𝓝 π, ContinuousAt F (radialMomentCurve q u) ∧
          ContinuousAt A (radialMomentCurve q u) ∧
          F (radialMomentCurve q u) = ↑(q u) ∧ A (radialMomentCurve q u) = ↑u) := by
  obtain ⟨w,t,s,d,p,r,hs,hd,hp,hAt,hr,hcR,hrπ,_,_,_,hslo,_,_,_,_,_,_,h⟩ :=
    exists_contact_angular_data hK hConv hInt hc hC hE hP
  exact ⟨w,t,s,d,p,r,hs,hd,hp,hAt,hr,hcR,hrπ,hslo,h⟩

#print axioms exists_contact_angular_coordinates
end Wigner.Oval
