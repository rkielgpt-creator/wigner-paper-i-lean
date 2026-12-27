module
public import WignerSupplementSeparatedCompactBoxDot
public import WignerSupplementCoherentDerivativeEnvelopeDot
public import OffEnergyBands
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section
/-! The scalar far matrix coefficient exactly matching
Flandrin.Graph.BandSchurData.far. This joins genuine C² physical
coherent-kernel derivatives to the finite-mask integrated bound;
the author owns the separate scalar bump Fourier cancellation
and final OffEnergyBound physical Schur theorem. -/
open Complex MeasureTheory Matrix Set
open scoped Matrix BigOperators ComplexInnerProductSpace
noncomputable section
namespace Wigner.SupplementPV
open Flandrin

theorem scalarCoordinateX_hasDerivAt_dot (f:ℝ×ℝ→ℂ) (x y:ℝ)
    (h:DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun u:ℝ=>f (u,y)) (coherentPartialDot axisXDot f (x,y)) x := by
  have hl : HasDerivAt (fun u:ℝ=>(u,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  simpa only [coherentPartialDot,axisXDot,Function.comp_apply] using!
    h.hasFDerivAt.comp_hasDerivAt x hl

theorem scalarCoordinateY_hasDerivAt_dot (f:ℝ×ℝ→ℂ) (x y:ℝ)
    (h:DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun v:ℝ=>f (x,v)) (coherentPartialDot axisYDot f (x,y)) y := by
  have hl : HasDerivAt (fun v:ℝ=>(x,v)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  simpa only [coherentPartialDot,axisYDot,Function.comp_apply] using!
    h.hasFDerivAt.comp_hasDerivAt y hl

theorem scalarPartial_contDiffAt_dot (f:ℝ×ℝ→ℂ) (v p:ℝ×ℝ)
    (h:ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (coherentPartialDot v f) p := by
  exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp p
    (h.fderiv_right (m:=1) (by norm_num))

theorem scalarMixed_continuousAt_dot (f:ℝ×ℝ→ℂ) (p:ℝ×ℝ) (h:ContDiffAt ℝ 2 f p) :
    ContinuousAt (coherentPartialDot axisYDot (coherentPartialDot axisXDot f)) p := by
  have hdx:=scalarPartial_contDiffAt_dot f axisXDot p h
  exact (ContinuousLinearMap.apply ℝ ℂ axisYDot).continuous.continuousAt.comp
    (hdx.continuousAt_fderiv (by norm_num))

theorem separatedDyadicScale_le_dot {r:ℝ} (hr:0≤r) (j:ℕ) :
    separatedDyadicScaleDot r j≤r := by
  unfold separatedDyadicScaleDot
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (n:=j) (by norm_num : (0:ℝ)≤1/2) (by norm_num)) hr

theorem separatedBumpMoment_le_mass_dot (a:ℝ→ℂ) (ha:ContinuousOn a separatedBumpIntervalDot) :
    axisMomentDot separatedBumpMeasureDot a≤2*(∫ u,‖a u‖ ∂separatedBumpMeasureDot) := by
  have hM:=separatedBumpMoment_integrable_dot a ha
  have hA:Integrable (fun u=>‖a u‖) separatedBumpMeasureDot:=(separatedBump_integrable_dot a ha).norm
  have hi:=hA.const_mul (2:ℝ)
  have hh:∀ᵐ u∂separatedBumpMeasureDot,|u| * ‖a u‖≤2*‖a u‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) separatedBumpInterval_measurable_dot] with u hu
    exact mul_le_mul_of_nonneg_right (separatedBump_abs_dot hu) (norm_nonneg _)
  calc
    _ ≤ ∫ u,2*‖a u‖ ∂separatedBumpMeasureDot := integral_mono_ae hM hi hh
    _ = _ := by rw [integral_const_mul]

def separatedFiniteCoefficientDot (s:Finset (ℕ×ℕ)) (r:ℝ) (a b:ℕ→ℝ→ℂ)
    (f:ℝ×ℝ→ℂ) : ℂ :=
  ∑ p∈s,separatedScaledBoxDot (fun x y=>f (x,y)) (a p.1) (b p.2)
    (separatedDyadicScaleDot r p.1) (separatedDyadicScaleDot r p.2)

def separatedIntegratedCostDot (r Bx By Sx Sy:ℝ) : ℝ :=
  (2*r*Bx)*(2*r*By)+(2*r*Bx)*Sy+Sx*(2*r*By)

theorem separatedIntegratedCost_nonneg_dot {r Bx By Sx Sy:ℝ}
    (hr:0≤r) (hBx:0≤Bx) (hBy:0≤By) (hSx:0≤Sx) (hSy:0≤Sy) :
    0≤separatedIntegratedCostDot r Bx By Sx Sy := by
  unfold separatedIntegratedCostDot
  positivity

/-- Actual integrated scalar coefficient estimate from the three
literal coordinate derivatives of the physical coefficient. All
local continuity and FTC inputs are discharged by its C² property,
not restated as independent assumptions. -/
theorem separatedFiniteCoefficient_bound_dot (s:Finset (ℕ×ℕ)) (a b:ℕ→ℝ→ℂ)
    (f:ℝ×ℝ→ℂ) (R r Bx By Sx Sy D:ℝ) (hr:0≤r) (hrR:2*r≤R)
    (hBx:0≤Bx) (hBy:0≤By) (hD:0≤D)
    (hzero:f 0=0)
    (ha:∀ j,ContinuousOn (a j) separatedBumpIntervalDot)
    (hb:∀ k,ContinuousOn (b k) separatedBumpIntervalDot)
    (hAx:∀ j,axisMomentDot separatedBumpMeasureDot (a j)≤Bx)
    (hAy:∀ j,axisMomentDot separatedBumpMeasureDot (b j)≤By)
    (hSx:∀ t:Finset ℕ,(∑ j∈t,axisScalarFactorDot separatedBumpMeasureDot (a j))≤Sx)
    (hSy:∀ t:Finset ℕ,(∑ j∈t,axisScalarFactorDot separatedBumpMeasureDot (b j))≤Sy)
    (hC:∀ p∈separatedLocalSquareDot R,ContDiffAt ℝ 2 f p)
    (hbound:∀ p∈separatedLocalSquareDot R,∀ α:Fin 4,‖coherentDerivativeDot α f p‖≤D) :
    ‖separatedFiniteCoefficientDot s r a b f‖≤D*separatedIntegratedCostDot r Bx By Sx Sy := by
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
  unfold separatedFiniteCoefficientDot separatedIntegratedCostDot
  apply separatedDyadic_integrated_bound_dot separatedBumpMeasureDot separatedBumpMeasureDot
    s (fun j k => separatedScaledBoxDot F (a j) (b k) (separatedDyadicScaleDot r j) (separatedDyadicScaleDot r k)) a b r Bx By Sx Sy D hr hBx hBy hD hAx hAy hSx hSy
  intro j k
  have hj:=separatedDyadicScale_nonneg_dot hr j
  have hk:=separatedDyadicScale_nonneg_dot hr k
  have hjR:2*separatedDyadicScaleDot r j≤R :=
    (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr j) (by norm_num)).trans hrR
  have hkR:2*separatedDyadicScaleDot r k≤R :=
    (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr k) (by norm_num)).trans hrR
  exact separatedScaledBox_bound_dot F Dx Dy Dxy (a j) (b k) hj hk hjR hkR hzero (ha j) (hb k)
    hFc hDx hDy hDxy hcDx hcDy hcDxy hbx hby hbxy

/-- The exact author's physical bands are disjoint whenever their
energy ratio is at least eight. In particular the identity kernel
has zero coefficient on such a block. -/
theorem separatedBand_origin_zero_dot {d:ℕ} (i j:ℕ) (v u:PhysicalH d)
    (hv:Flandrin.Graph.Band ((2:ℝ)^i) v) (hu:Flandrin.Graph.Band ((2:ℝ)^j) u)
    (hsep:8*min ((2:ℝ)^i) ((2:ℝ)^j)≤max ((2:ℝ)^i) ((2:ℝ)^j)) :
    ⟪v,u⟫=0 := by
  have hn:i≠j:=by
    intro h
    subst j
    simp only [min_self,max_self] at hsep
    have hp:0<(2:ℝ)^i:=by positivity
    linarith
  exact Flandrin.Graph.Band.orthogonal hv hu hn

/-- The exact far field required by author's BandSchurData, with the
only outstanding physical inputs being the actual pointwise weighted
Hermite coefficient estimate and the actual finite operator's pairing
with its finite rescaled boxes. The scalar oscillatory sum is consumed
from the Cauchy seat. No final Schur sum is duplicated. -/
theorem separatedBand_far_from_actual_coeff_dot {d:ℕ}
    (U:(ℝ×ℝ)→(PhysicalH d→L[ℂ]PhysicalH d)) (T:PhysicalH d→L[ℂ]PhysicalH d)
    (s:Finset (ℕ×ℕ)) (a b:ℕ→ℝ→ℂ) (R r Bx By Sx Sy C c:ℝ)
    (hr:0≤r) (hrR:2*r≤R) (hBx:0≤Bx) (hBy:0≤By) (hC:0≤C) (hc:0<c)
    (hU₀:U 0=ContinuousLinearMap.id ℂ (PhysicalH d))
    (ha:∀ j,ContinuousOn (a j) separatedBumpIntervalDot)
    (hb:∀ k,ContinuousOn (b k) separatedBumpIntervalDot)
    (hAx:∀ j,axisMomentDot separatedBumpMeasureDot (a j)≤Bx)
    (hAy:∀ j,axisMomentDot separatedBumpMeasureDot (b j)≤By)
    (hSx:∀ t:Finset ℕ,(∑ j∈t,axisScalarFactorDot separatedBumpMeasureDot (a j))≤Sx)
    (hSy:∀ t:Finset ℕ,(∑ j∈t,axisScalarFactorDot separatedBumpMeasureDot (b j))≤Sy)
    (hphysical:∀ v u:PhysicalH d,⟪v,T u⟫=
      separatedFiniteCoefficientDot s r a b (fun p=>⟪v,U p u⟫))
    (hC2:∀ i j (v u:PhysicalH d),Flandrin.Graph.Band ((2:ℝ)^i) v→
      Flandrin.Graph.Band ((2:ℝ)^j) u→
      8*min ((2:ℝ)^i) ((2:ℝ)^j)≤max ((2:ℝ)^i) ((2:ℝ)^j)→
      ∀ p∈separatedLocalSquareDot R,ContDiffAt ℝ 2 (fun q=>⟪v,U q u⟫) p)
    (hpoint:∀ i j (v u:PhysicalH d),Flandrin.Graph.Band ((2:ℝ)^i) v→
      Flandrin.Graph.Band ((2:ℝ)^j) u→
      8*min ((2:ℝ)^i) ((2:ℝ)^j)≤max ((2:ℝ)^i) ((2:ℝ)^j)→
      ∀ p∈separatedLocalSquareDot R,∀ α:Fin 4,
        ‖coherentDerivativeDot α (fun q=>⟪v,U q u⟫) p‖≤
      C*Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j))*(‖v‖*‖u‖)) :
    0≤C*separatedIntegratedCostDot r Bx By Sx Sy ∧ 0<c ∧
    ∀ (i j:ℕ) (v u:PhysicalH d),Flandrin.Graph.Band ((2:ℝ)^i) v→
      Flandrin.Graph.Band ((2:ℝ)^j) u→
      8*min ((2:ℝ)^i) ((2:ℝ)^j)≤max ((2:ℝ)^i) ((2:ℝ)^j)→
      ‖⟪v,T u⟫‖≤(C*separatedIntegratedCostDot r Bx By Sx Sy)*
        Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j))*(‖v‖*‖u‖) := by
  have hsx:0≤Sx:=by simpa using hSx ∅
  have hsy:0≤Sy:=by simpa using hSy ∅
  have hcst:=separatedIntegratedCost_nonneg_dot hr hBx hBy hsx hsy
  refine ⟨mul_nonneg hC hcst,hc,?_⟩
  intro i j v u hv hu hsep
  let D:=C*Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j))*(‖v‖*‖u‖)
  have hD:0≤D:=by dsimp [D];positivity
  have hzero:⟪v,U 0 u⟫=0:=by
    rw [hU₀,ContinuousLinearMap.id_apply]
    exact separatedBand_origin_zero_dot i j v u hv hu hsep
  rw [hphysical v u]
  calc
    _ ≤ D*separatedIntegratedCostDot r Bx By Sx Sy :=
      separatedFiniteCoefficient_bound_dot s a b (fun p=>⟪v,U p u⟫) R r Bx By Sx Sy D
        hr hrR hBx hBy hD hzero ha hb hAx hAy hSx hSy (hC2 i j v u hv hu hsep) (hpoint i j v u hv hu hsep)
    _ = _ := by dsimp [D];ring

#print axioms scalarCoordinateX_hasDerivAt_dot
#print axioms scalarCoordinateY_hasDerivAt_dot
#print axioms scalarPartial_contDiffAt_dot
#print axioms scalarMixed_continuousAt_dot
#print axioms separatedDyadicScale_le_dot
#print axioms separatedBumpMoment_le_mass_dot
#print axioms separatedIntegratedCost_nonneg_dot
#print axioms separatedFiniteCoefficient_bound_dot
#print axioms separatedBand_origin_zero_dot
#print axioms separatedBand_far_from_actual_coeff_dot
end Wigner.SupplementPV

