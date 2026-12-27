module
public import WignerSupplementSeparatedVectorCoeffDot
public import ShearVacuumScaleSum

@[expose] public section
/-! Connects the actual author-checked arbitrary scale-dependent
cancelling bumps to the separated physical far coefficient. The
scalar oscillatory cancellation theorem is imported verbatim,
not re-proved. Exact author scale, character and support conventions
are preserved; the constants 8P (first moment) and 48P (scalar sum)
are explicit. This is the far field, not a duplicate Schur bound. -/
open Complex MeasureTheory Set
open scoped BigOperators Matrix ComplexInnerProductSpace
noncomputable section
namespace Wigner.SupplementPV
open Flandrin

theorem separatedDyadicScale_author_eq_dot (r:ℝ) (j:ℕ) :
    separatedDyadicScaleDot r j=scale r j := by
  induction j with
  | zero => simp [separatedDyadicScaleDot,scale]
  | succ j ih =>
    have hstep : scale r (j+1)=scale r j/2 := by
      rw [scale,scale,pow_succ]
      ring
    rw [hstep,←ih]
    unfold separatedDyadicScaleDot
    rw [pow_succ]
    ring

def separatedAuthorBumpDot (ψ:ℕ→ℝ→ℂ) (μ r:ℝ) (j:ℕ) (u:ℝ) :=
  ψ j u * shiftCharacterDot (μ*scale r j) u

theorem separatedAuthorBump_continuous_dot {ψ:ℕ→ℝ→ℂ} {P:ℝ}
    (h:∀ j,CancellingBump (ψ j) P) (μ r:ℝ) (j:ℕ) :
    ContinuousOn (separatedAuthorBumpDot ψ μ r j) separatedBumpIntervalDot :=
  ((h j).smooth.continuous.mul (continuous_iff_continuousAt.mpr fun t=>
    (char_hasDeriv (μ*scale r j) t).continuousAt)).continuousOn

theorem separatedAuthorBump_support_dot {ψ:ℕ→ℝ→ℂ} {P:ℝ}
    (h:∀ j,CancellingBump (ψ j) P) (μ r:ℝ) (j:ℕ) :
    ∀ u,u∉separatedBumpIntervalDot→separatedAuthorBumpDot ψ μ r j u=0 := by
  intro u hu
  unfold separatedAuthorBumpDot
  rw [(h j).support u hu,zero_mul]

theorem separatedAuthorBump_norm_dot (ψ:ℕ→ℝ→ℂ) (μ r:ℝ) (j:ℕ) (u:ℝ) :
    ‖separatedAuthorBumpDot ψ μ r j u‖=‖ψ j u‖ := by
  rw [separatedAuthorBumpDot,norm_mul,shiftCharacter_norm_dot,mul_one]

/-- Direct actual first moment, distinct from Fourier cancellation.
The support is contained in the interval of length four and |u|≤2. -/
theorem separatedAuthorBumpMoment_dot {ψ:ℕ→ℝ→ℂ} {P:ℝ}
    (h:∀ j,CancellingBump (ψ j) P) (μ r:ℝ) (j:ℕ) :
    axisMomentDot separatedBumpMeasureDot (separatedAuthorBumpDot ψ μ r j)≤8*P := by
  have ha:=separatedAuthorBump_continuous_dot h μ r j
  have hi := separatedBumpMoment_integrable_dot _ ha
  have hconst : Integrable (fun _:ℝ=>2*P) separatedBumpMeasureDot :=
    integrableOn_const measure_Icc_lt_top.ne
  have hh:∀ᵐ u∂separatedBumpMeasureDot,|u| * ‖separatedAuthorBumpDot ψ μ r j u‖≤2*P := by
    filter_upwards [ae_restrict_mem (μ:=volume) separatedBumpInterval_measurable_dot] with u hu
    rw [separatedAuthorBump_norm_dot]
    exact mul_le_mul (separatedBump_abs_dot hu) ((h j).bound u) (norm_nonneg _) (by positivity)
  have hmass : separatedBumpMeasureDot.real Set.univ=4 := by
    rw [Measure.real,separatedBumpMeasureDot,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    unfold separatedBumpIntervalDot
    rw [Real.volume_Icc]
    norm_num
  calc
    _ ≤ ∫ _:ℝ,2*P ∂separatedBumpMeasureDot := integral_mono_ae hi hconst hh
    _ = _ := by rw [integral_const,hmass,smul_eq_mul];ring

/-- The exact imported checked oscillatory bound for arbitrary finite
masks, using the restricted support-to-full integral identity. -/
theorem separatedAuthorBumpScalar_sum_dot {ψ:ℕ→ℝ→ℂ} {P:ℝ}
    (h:∀ j,CancellingBump (ψ j) P) (μ r:ℝ) (s:Finset ℕ) :
    (∑ j∈s,axisScalarFactorDot separatedBumpMeasureDot
      (separatedAuthorBumpDot ψ μ r j))≤48*P := by
  calc
    _ = ∑ j∈s,‖bumpIntegral (ψ j) (μ*scale r j)‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [separatedBumpScalar_full_integral_dot _ (separatedAuthorBump_support_dot h μ r j)]
      rfl
    _ ≤ _ := cancelling_scale_sum (h 0).nonneg s (fun j _=>h j) μ r

/-- Final exact far-field adapter using the author's actual cancelling
bumps. The output type is exactly the author's BandSchurData.far
(with constant C times the uniform cut-off cost), so their checked
OffEnergyBound theorem consumes it unchanged. The only remaining
analytic inputs are the actual U coefficient derivatives from the
weighted Hermite seat and the actual finite operator's vector
integral representation on the rescaled dyadic squares. -/
theorem separatedBand_far_author_bumps_dot {d:ℕ}
    (U:(ℝ×ℝ)→(PhysicalH d→L[ℂ]PhysicalH d)) (T:PhysicalH d→L[ℂ]PhysicalH d)
    (s:Finset (ℕ×ℕ)) (ψ φ:ℕ→ℝ→ℂ) (Px Py μ ν R r C c:ℝ)
    (hr:0≤r) (hrR:2*r≤R) (hC:0≤C) (hc:0<c)
    (hψ:∀ j,CancellingBump (ψ j) Px) (hφ:∀ k,CancellingBump (φ k) Py)
    (hU₀:U 0=ContinuousLinearMap.id ℂ (PhysicalH d))
    (hStrong:∀ u:PhysicalH d,ContinuousOn (fun p:ℝ×ℝ=>U p u) (separatedLocalSquareDot R))
    (hT:∀ u,T u=separatedPhysicalVectorIntegralDot U s r
      (separatedAuthorBumpDot ψ μ r) (separatedAuthorBumpDot φ ν r) u)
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
    let K:=C*separatedIntegratedCostDot r (8*Px) (8*Py) (48*Px) (48*Py)
    0≤K ∧ 0<c ∧ ∀ (i j:ℕ) (v u:PhysicalH d),Flandrin.Graph.Band ((2:ℝ)^i) v→
      Flandrin.Graph.Band ((2:ℝ)^j) u→
      8*min ((2:ℝ)^i) ((2:ℝ)^j)≤max ((2:ℝ)^i) ((2:ℝ)^j)→
      ‖⟪v,T u⟫‖≤K*Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j))*(‖v‖*‖u‖) := by
  dsimp only
  have hx:0≤Px:=(hψ 0).nonneg
  have hy:0≤Py:=(hφ 0).nonneg
  have ha:=separatedAuthorBump_continuous_dot hψ μ r
  have hb:=separatedAuthorBump_continuous_dot hφ ν r
  exact separatedBand_far_from_actual_coeff_dot U T s
    (separatedAuthorBumpDot ψ μ r) (separatedAuthorBumpDot φ ν r)
    R r (8*Px) (8*Py) (48*Px) (48*Py) C c hr hrR (by positivity) (by positivity) hC hc hU₀
    ha hb (separatedAuthorBumpMoment_dot hψ μ r) (separatedAuthorBumpMoment_dot hφ ν r)
    (separatedAuthorBumpScalar_sum_dot hψ μ r) (separatedAuthorBumpScalar_sum_dot hφ ν r)
    (separatedFiniteOperator_pairing_dot U T s R r
      (separatedAuthorBumpDot ψ μ r) (separatedAuthorBumpDot φ ν r) hr hrR ha hb hStrong hT)
    hC2 hpoint

#print axioms separatedDyadicScale_author_eq_dot
#print axioms separatedAuthorBump_continuous_dot
#print axioms separatedAuthorBump_support_dot
#print axioms separatedAuthorBump_norm_dot
#print axioms separatedAuthorBumpMoment_dot
#print axioms separatedAuthorBumpScalar_sum_dot
#print axioms separatedBand_far_author_bumps_dot
end Wigner.SupplementPV

