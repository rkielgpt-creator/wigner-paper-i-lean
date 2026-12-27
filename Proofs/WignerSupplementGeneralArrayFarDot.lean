module
public import WignerSupplementGeneralDyadicScalarInputDot
public import WignerSupplementSeparatedAuthorBumpsDot

@[expose] public section

/-! The separated physical far-coefficient argument for arbitrary
pair-indexed (not merely coordinate-indexed) dyadic bump arrays.
A single-box bound is the already checked FTC argument; the
two scalar cancellation majorants are independent of the other
scale index and hence still sum on any finite mask. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin MeasureTheory Set Complex
open scoped ComplexInnerProductSpace BigOperators

def paperModulatedBumpDot (ψ : ℝ → ℂ) (a δ : ℝ) (t : ℝ) : ℂ :=
  ψ t * shiftCharacterDot (a*δ) t

theorem paperModulatedBump_data_dot {ψ : ℝ → ℂ} {A : ℝ}
    (h : CancellingBump ψ A) (a r : ℝ) (i : ℕ) :
    ContinuousOn (paperModulatedBumpDot ψ a (scale r i)) separatedBumpIntervalDot ∧
      (∀ t, t ∉ separatedBumpIntervalDot → paperModulatedBumpDot ψ a (scale r i) t = 0) ∧
      axisMomentDot separatedBumpMeasureDot (paperModulatedBumpDot ψ a (scale r i)) ≤ 8*A ∧
      axisScalarFactorDot separatedBumpMeasureDot (paperModulatedBumpDot ψ a (scale r i)) ≤
        8*A*scaleMajor (a*scale r i) := by
  have hh : ∀ j : ℕ, CancellingBump ((fun _ : ℕ => ψ) j) A := fun _ => h
  have hcont := separatedAuthorBump_continuous_dot hh a r i
  have hsupport := separatedAuthorBump_support_dot hh a r i
  have hm := separatedAuthorBumpMoment_dot hh a r i
  refine ⟨hcont,hsupport,hm,?_⟩
  change axisScalarFactorDot separatedBumpMeasureDot (separatedAuthorBumpDot (fun _ : ℕ => ψ) a r i) ≤ _
  rw [separatedBumpScalar_full_integral_dot _ hsupport]
  exact h.estimate (a*scale r i)

/-- The literal one-box bound in terms of the same three coordinate
derivatives as the checked independent-family far estimate. -/
theorem paperSingleC2Box_bound_dot (f : ℝ × ℝ → ℂ) (a b : ℝ → ℂ)
    {R D δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hδR : 2*δ ≤ R) (hηR : 2*η ≤ R)
    (hzero : f 0 = 0)
    (ha : ContinuousOn a separatedBumpIntervalDot)
    (hb : ContinuousOn b separatedBumpIntervalDot)
    (hC : ∀ p ∈ separatedLocalSquareDot R, ContDiffAt ℝ 2 f p)
    (hbound : ∀ p ∈ separatedLocalSquareDot R, ∀ α : Fin 4, ‖coherentDerivativeDot α f p‖ ≤ D) :
    ‖separatedScaledBoxDot (fun x y => f (x,y)) a b δ η‖ ≤
      D*δ*η*axisMomentDot separatedBumpMeasureDot a*axisMomentDot separatedBumpMeasureDot b +
      D*δ*axisMomentDot separatedBumpMeasureDot a*axisScalarFactorDot separatedBumpMeasureDot b +
      D*η*axisMomentDot separatedBumpMeasureDot b*axisScalarFactorDot separatedBumpMeasureDot a := by
  let F:ℝ→ℝ→ℂ:=fun x y=>f (x,y)
  let Dx:ℝ→ℝ→ℂ:=fun x y=>coherentPartialDot axisXDot f (x,y)
  let Dy:ℝ→ℝ→ℂ:=fun x y=>coherentPartialDot axisYDot f (x,y)
  let Dxy:ℝ→ℝ→ℂ:=fun x y=>coherentPartialDot axisYDot (coherentPartialDot axisXDot f) (x,y)
  have hc (x y:ℝ) (hx:|x|≤R) (hy:|y|≤R) : ContDiffAt ℝ 2 f (x,y) :=
    hC (x,y) ⟨abs_le.mp hx,abs_le.mp hy⟩
  have hFc : ContinuousOn (fun p:ℝ×ℝ=>F p.1 p.2) (separatedLocalSquareDot R) := by
    intro p hp
    exact (hC p hp).continuousAt.continuousWithinAt
  have hDx (x y:ℝ) (hx:|x|≤R) (hy:|y|≤R) :
      HasDerivAt (fun u=>F u y) (Dx x y) x :=
    scalarCoordinateX_hasDerivAt_dot f x y ((hc x y hx hy).differentiableAt (by norm_num))
  have hDy (x y:ℝ) (hx:|x|≤R) (hy:|y|≤R) :
      HasDerivAt (fun v=>F x v) (Dy x y) y :=
    scalarCoordinateY_hasDerivAt_dot f x y ((hc x y hx hy).differentiableAt (by norm_num))
  have hDxy (x y:ℝ) (hx:|x|≤R) (hy:|y|≤R) :
      HasDerivAt (fun v=>Dx x v) (Dxy x y) y :=
    scalarCoordinateY_hasDerivAt_dot (coherentPartialDot axisXDot f) x y
      ((scalarPartial_contDiffAt_dot f axisXDot (x,y) (hc x y hx hy)).differentiableAt (by norm_num))
  have hcDx (y:ℝ) (hy:|y|≤R) : ContinuousOn (fun x=>Dx x y) (Icc (-R) R) := by
    intro x hx
    have hh:=scalarPartial_contDiffAt_dot f axisXDot (x,y) (hc x y (abs_le.mpr hx) hy)
    exact (hh.continuousAt.comp (f:=fun u : ℝ => (u,y)) (show ContinuousAt (fun u:ℝ=>(u,y)) x by fun_prop)).continuousWithinAt
  have hcDy (x:ℝ) (hx:|x|≤R) : ContinuousOn (fun y=>Dy x y) (Icc (-R) R) := by
    intro y hy
    have hh:=scalarPartial_contDiffAt_dot f axisYDot (x,y) (hc x y hx (abs_le.mpr hy))
    exact (hh.continuousAt.comp (show ContinuousAt (fun v:ℝ=>(x,v)) y by fun_prop)).continuousWithinAt
  have hcDxy (x:ℝ) (hx:|x|≤R) : ContinuousOn (fun y=>Dxy x y) (Icc (-R) R) := by
    intro y hy
    have hh:=scalarMixed_continuousAt_dot f (x,y) (hc x y hx (abs_le.mpr hy))
    exact (hh.comp (show ContinuousAt (fun v:ℝ=>(x,v)) y by fun_prop)).continuousWithinAt
  have hbx (x y:ℝ) (hx:|x|≤R) (hy:|y|≤R) : ‖Dx x y‖≤D := by
    simpa [Dx,coherentDerivativeDot] using hbound (x,y) ⟨abs_le.mp hx,abs_le.mp hy⟩ (1:Fin 4)
  have hby (x y:ℝ) (hx:|x|≤R) (hy:|y|≤R) : ‖Dy x y‖≤D := by
    simpa [Dy,coherentDerivativeDot] using hbound (x,y) ⟨abs_le.mp hx,abs_le.mp hy⟩ (2:Fin 4)
  have hbxy (x y:ℝ) (hx:|x|≤R) (hy:|y|≤R) : ‖Dxy x y‖≤D := by
    simpa [Dxy,coherentDerivativeDot] using hbound (x,y) ⟨abs_le.mp hx,abs_le.mp hy⟩ (3:Fin 4)
  exact separatedScaledBox_bound_dot F Dx Dy Dxy a b hδ hη hδR hηR hzero ha hb
    hFc hDx hDy hDxy hcDx hcDy hcDxy hbx hby hbxy

/-- The arithmetic mask argument works with a majorant for each
selected pair, even if the actual two profiles depend on both
indices. No hypothesis is needed on unselected pairs. -/
theorem paperPairArray_sum_bound_dot (s : Finset (ℕ × ℕ)) (T : ℕ × ℕ → ℂ)
    (D Mx My Sx Sy : ℝ) (X Y K L : ℕ → ℝ)
    (hD : 0 ≤ D) (hX : ∀ j, 0 ≤ X j) (hY : ∀ j, 0 ≤ Y j)
    (hK : ∀ j, 0 ≤ K j) (hL : ∀ j, 0 ≤ L j)
    (hMX : ∀ t : Finset ℕ, (∑ j ∈ t, X j) ≤ Mx)
    (hMY : ∀ t : Finset ℕ, (∑ j ∈ t, Y j) ≤ My)
    (hSX : ∀ t : Finset ℕ, (∑ j ∈ t, K j) ≤ Sx)
    (hSY : ∀ t : Finset ℕ, (∑ j ∈ t, L j) ≤ Sy)
    (hT : ∀ p ∈ s, ‖T p‖ ≤ D*(X p.1*Y p.2+X p.1*L p.2+K p.1*Y p.2)) :
    ‖∑ p ∈ s, T p‖ ≤ D*(Mx*My+Mx*Sy+Sx*My) := by
  have hxy := finite_mask_prod_le_dot s X Y Mx My hX hY hMX hMY
  have hxl := finite_mask_prod_le_dot s X L Mx Sy hX hL hMX hSY
  have hky := finite_mask_prod_le_dot s K Y Sx My hK hY hSX hMY
  calc
    _ ≤ ∑ p ∈ s, ‖T p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ s, D*(X p.1*Y p.2+X p.1*L p.2+K p.1*Y p.2) :=
      Finset.sum_le_sum hT
    _ = D*((∑ p ∈ s, X p.1*Y p.2)+(∑ p ∈ s, X p.1*L p.2)+(∑ p ∈ s, K p.1*Y p.2)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hxy hxl) hky) hD

/-- The modulus in each coordinate is formed with its *absolute*
dyadic index, and the pair can have its own two profiles. -/
def paperArrayCoefficientDot (s : Finset (ℕ × ℕ)) (r a b : ℝ)
    (ψ χ : ℕ × ℕ → ℝ → ℂ) (f : ℝ × ℝ → ℂ) : ℂ :=
  ∑ p ∈ s, separatedScaledBoxDot (fun x y => f (x,y))
    (paperModulatedBumpDot (ψ p) a (scale r p.1))
    (paperModulatedBumpDot (χ p) b (scale r p.2))
    (separatedDyadicScaleDot r p.1) (separatedDyadicScaleDot r p.2)

theorem paperArrayCoefficient_bound_dot
    (s : Finset (ℕ × ℕ)) (ψ χ : ℕ × ℕ → ℝ → ℂ) (f : ℝ × ℝ → ℂ)
    (R r a b A D : ℝ) (hr : 0 ≤ r) (hrR : 2*r ≤ R) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hψ : ∀ p ∈ s, CancellingBump (ψ p) A)
    (hχ : ∀ p ∈ s, CancellingBump (χ p) A)
    (hzero : f 0 = 0)
    (hC : ∀ p ∈ separatedLocalSquareDot R, ContDiffAt ℝ 2 f p)
    (hbound : ∀ p ∈ separatedLocalSquareDot R, ∀ α : Fin 4, ‖coherentDerivativeDot α f p‖ ≤ D) :
    ‖paperArrayCoefficientDot s r a b ψ χ f‖ ≤
      D*separatedIntegratedCostDot r (8*A) (8*A) (48*A) (48*A) := by
  let X := fun j : ℕ => separatedDyadicScaleDot r j*(8*A)
  let K := fun j : ℕ => 8*A*scaleMajor (a*scale r j)
  let L := fun j : ℕ => 8*A*scaleMajor (b*scale r j)
  have hX (j : ℕ) : 0 ≤ X j :=
    mul_nonneg (separatedDyadicScale_nonneg_dot hr j) (by positivity)
  have hK (j : ℕ) : 0 ≤ K j := by dsimp [K,scaleMajor]; positivity
  have hL (j : ℕ) : 0 ≤ L j := by dsimp [L,scaleMajor]; positivity
  have hSX (t : Finset ℕ) : (∑ j ∈ t, X j) ≤ 2*r*(8*A) := by
    dsimp [X]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (separatedDyadicScale_sum_dot hr t) (by positivity)
  have hSK (t : Finset ℕ) : (∑ j ∈ t, K j) ≤ 48*A := by
    dsimp [K]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (scaleMajor_sum t a r) (by positivity : 0 ≤ 8*A)).trans_eq (by ring)
  have hSL (t : Finset ℕ) : (∑ j ∈ t, L j) ≤ 48*A := by
    dsimp [L]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (scaleMajor_sum t b r) (by positivity : 0 ≤ 8*A)).trans_eq (by ring)
  unfold paperArrayCoefficientDot separatedIntegratedCostDot
  apply paperPairArray_sum_bound_dot s _ D (2*r*(8*A)) (2*r*(8*A)) (48*A) (48*A)
    X X K L hD hX hX hK hL hSX hSX hSK hSL
  intro p hp
  let x := paperModulatedBumpDot (ψ p) a (scale r p.1)
  let y := paperModulatedBumpDot (χ p) b (scale r p.2)
  let δ := separatedDyadicScaleDot r p.1
  let η := separatedDyadicScaleDot r p.2
  have hδ : 0 ≤ δ := separatedDyadicScale_nonneg_dot hr p.1
  have hη : 0 ≤ η := separatedDyadicScale_nonneg_dot hr p.2
  have hδR : 2*δ ≤ R :=
    (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr p.1) (by norm_num)).trans hrR
  have hηR : 2*η ≤ R :=
    (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr p.2) (by norm_num)).trans hrR
  obtain ⟨hxc,_,hxm,hxk⟩ := paperModulatedBump_data_dot (hψ p hp) a r p.1
  obtain ⟨hyc,_,hym,hyl⟩ := paperModulatedBump_data_dot (hχ p hp) b r p.2
  let mx := axisMomentDot separatedBumpMeasureDot x
  let my := axisMomentDot separatedBumpMeasureDot y
  let kx := axisScalarFactorDot separatedBumpMeasureDot x
  let ky := axisScalarFactorDot separatedBumpMeasureDot y
  have hmx : δ*mx ≤ X p.1 := mul_le_mul_of_nonneg_left hxm hδ
  have hmy : η*my ≤ X p.2 := mul_le_mul_of_nonneg_left hym hη
  have hmx0 : 0 ≤ δ*mx := mul_nonneg hδ (axisMoment_nonneg_dot _ _)
  have hmy0 : 0 ≤ η*my := mul_nonneg hη (axisMoment_nonneg_dot _ _)
  have hkx0 : 0 ≤ kx := axisScalarFactor_nonneg_dot _ _
  have hky0 : 0 ≤ ky := axisScalarFactor_nonneg_dot _ _
  change ‖separatedScaledBoxDot (fun x y => f (x,y)) x y δ η‖ ≤ _
  calc
    _ ≤ D*δ*η*mx*my + D*δ*mx*ky + D*η*my*kx :=
      paperSingleC2Box_bound_dot f x y hδ hη hδR hηR hzero hxc hyc hC hbound
    _ = D*((δ*mx)*(η*my)+(δ*mx)*ky+kx*(η*my)) := by ring
    _ ≤ D*(X p.1*X p.2+X p.1*L p.2+K p.1*X p.2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul hmx hmy hmy0 (hX _))
          (mul_le_mul hmx hyl hky0 (hX _)))
          (mul_le_mul hxk hmy hmy0 (hK _))) hD

#print axioms paperModulatedBump_data_dot
#print axioms paperSingleC2Box_bound_dot
#print axioms paperPairArray_sum_bound_dot
#print axioms paperArrayCoefficient_bound_dot
end Wigner.SupplementPV
