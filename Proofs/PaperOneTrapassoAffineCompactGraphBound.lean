module
public import PaperOneTrapassoActualMidpointGauge
public import PaperOneTrapassoFixedHilbertL2Extension
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Actual zero-curvature compactly supported truncated graph pairing

The zero-curvature case is not assigned a stopping scale. The signed
midpoint remainder is literally zero by the verified curvature formula.
The actual graph kernel is then conjugated by its unit-modulus physical
gauge, and on compactly supported tests the fixed finite upper cutoff
is automatic. This is exactly the fixed-cut Hilbert pairing, whose
sharp L² estimate requires neither a variable cutoff nor a sign of
curvature. The result is independent of the compact interval, ε and
the affine graph coefficients. This uses the separate
fixed-Hilbert L² extension.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory
open scoped ComplexConjugate Interval

theorem curvature_zero_of_no_positive_dot (κ : ℝ→ℝ)
    (hκ0 : ∀ t,0≤κ t) (hNo : ¬ ∃ t,0<κ t) : ∀ t,κ t=0 := by
  intro t
  exact le_antisymm (le_of_not_gt (fun h => hNo ⟨t,h⟩)) (hκ0 t)

/-- Identically zero second derivative gives an actual affine height,
not just an assumed affine normal form. -/
theorem zeroCurvature_height_affine_dot (γ γ' κ : ℝ→ℝ)
    (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκzero : ∀ t,κ t=0) : ∀ t,γ t=γ' 0*t+γ 0 := by
  have hPrime (t : ℝ) : γ' t=γ' 0 :=
    is_const_of_deriv_eq_zero (fun x => (hγ' x).differentiableAt)
      (fun x => (hγ' x).deriv.trans (hκzero x)) t 0
  let G : ℝ→ℝ := fun t => γ t-γ' 0*t
  have hD (t : ℝ) : HasDerivAt G 0 t := by
    have hL : HasDerivAt (fun x : ℝ => γ' 0*x) (γ' 0) t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (γ' 0)
    change HasDerivAt (fun t => γ t-γ' 0*t) 0 t
    simpa only [hPrime t,sub_self] using (hγ t).fun_sub hL
  intro t
  have he := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv) t 0
  change γ t-γ' 0*t=γ 0-γ' 0*0 at he
  linarith

/-- Use the exact signed identity, valid in both orientations x,y, to
erase the physical phase when κ is identically zero. -/
theorem physicalMidpointPhase_zero_curvature_dot (F γ γ' κ : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t)
    (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκzero : ∀ t,κ t=0) (x y : ℝ) :
    physicalMidpointPhaseErrorDot F γ (x,y)=0 := by
  unfold physicalMidpointPhaseErrorDot
  rw [midpoint_remainder_formula_dot F γ γ' κ x y hF hγ hγ' hκ]
  simp [hκzero]

/-- The verified physical gauge sends the same supported u,v to the
actual fixed-cut convolution pair. No upper cutoff was imposed on the
original physical graph kernel; its appearance here is exact because
on both supports |x-y|≤B-A<H, and outside the product both sides vanish. -/
theorem zeroCurvature_compact_weighted_cut_eq_dot (F γ γ' κ : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t)
    (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκzero : ∀ t,κ t=0)
    {A B ε H : ℝ} (hH : B-A<H)
    (u v : ℝ→ℂ) (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0)
    (x y : ℝ) :
    conj (v x)*physicalGraphKernelDot (fun m => 2*Real.pi*γ m) ε x y*u y =
      conj (midpointGaugedTestDot F v x)*fixedHilbertKernelDot ε H (x-y)*
        midpointGaugedTestDot F u y := by
  classical
  rw [physical_graph_gauge_pair_dot F γ ε x y u v,
    physicalMidpointPhase_zero_curvature_dot F γ γ' κ hF hγ hγ' hκ hκzero x y]
  by_cases hx : x∈Icc A B
  · by_cases hy : y∈Icc A B
    · have hSep : |x-y|≤B-A := abs_le.mpr
        ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
      have hUpper : |x-y|<H := hSep.trans_lt hH
      have hk : (if ε < |x-y| then shortGaugedValueDot 0 (x-y) else 0) =
          fixedHilbertKernelDot ε H (x-y) := by
        unfold fixedHilbertKernelDot fixedHilbertSupportDot
        by_cases hlo : ε < |x-y|
        · have hh : x-y∈({t : ℝ | ε < |t| ∧ |t|<H}:Set ℝ) := ⟨hlo,hUpper⟩
          rw [if_pos hlo,Set.indicator_of_mem hh]
          simp [shortGaugedValueDot]
        · have hh : x-y∉({t : ℝ | ε < |t| ∧ |t|<H}:Set ℝ) :=
            fun h => hlo h.1
          rw [if_neg hlo,Set.indicator_of_notMem hh]
      rw [hk]
    · simp [midpointGaugedTestDot,huS y hy]
  · simp [midpointGaugedTestDot,hvS x hx]

/-- The actual compactly supported truncated physical graph pairing
in the zero-curvature case. The uniform factor is precisely that of
one genuine fixed-cut Hilbert operator. Its product-space integrability
comes from the same integrable fixed kernel and L² tests, not an
unproved Fubini premise. -/
theorem physicalGraph_compact_zero_curvature_bound_dot
    (F γ γ' κ : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t) (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκzero : ∀ t,κ t=0)
    {ε : ℝ} (hε : 0<ε) {A B : ℝ} (hAB : A≤B)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*physicalGraphKernelDot
      (fun m=>2*Real.pi*γ m) ε z.1 z.2*u z.2) ((volume : Measure ℝ).prod volume) ∧
    ‖schurPairDot volume volume (fun z=>physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2) u v‖≤
      (6/Real.pi)*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  let H := B-A+ε+1
  have hH : B-A<H := by dsimp [H]; linarith
  have hEH : ε≤H := by dsimp [H]; linarith
  let U := midpointGaugedTestDot F u
  let V := midpointGaugedTestDot F v
  have hFM : Measurable F :=
    (continuous_iff_continuousAt.2 fun t => (hF t).continuousAt).measurable
  have hUM : Measurable U := midpoint_gauged_test_measurable_dot F hFM u huM
  have hVM : Measurable V := midpoint_gauged_test_measurable_dot F hFM v hvM
  have hU : MemLp U 2 volume := hu.congr_norm hUM.aestronglyMeasurable
    (ae_of_all _ fun x => (midpoint_gauged_test_norm_dot F u x).symm)
  have hV : MemLp V 2 volume := hv.congr_norm hVM.aestronglyMeasurable
    (ae_of_all _ fun x => (midpoint_gauged_test_norm_dot F v x).symm)
  have hWeighted (z : ℝ×ℝ) :
      conj (v z.1)*physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2*u z.2 =
        conj (V z.1)*fixedHilbertKernelDot ε H (z.1-z.2)*U z.2 :=
    zeroCurvature_compact_weighted_cut_eq_dot F γ γ' κ hF hγ hγ' hκ hκzero
      hH u v huS hvS z.1 z.2
  have hI := (convolution_schur_bound_dot (fixedHilbertKernelDot ε H) U V
    (fixedHilbertKernel_measurable_dot ε H) (fixedHilbertKernel_integrable_dot hε)
    hUM hVM hU hV).1
  refine ⟨hI.congr (Filter.Eventually.of_forall fun z => (hWeighted z).symm),?_⟩
  have hPair :
      schurPairDot volume volume
        (fun z=>physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2) u v =
        fixedHilbertPairDot ε H U V := by
    rw [fixedHilbertPair_as_schur_dot hε U V hUM hVM hU hV]
    unfold convolutionSchurPairDot schurPairDot
    exact integral_congr_ae (Filter.Eventually.of_forall hWeighted)
  rw [hPair]
  have h := fixedHilbertPair_actual_L2_bound_dot hε hEH U V hUM hVM hU hV
  rw [← l2_energy_toLp_dot hV,← l2_energy_toLp_dot hU] at h
  simpa only [U,V,midpoint_gauged_test_norm_dot] using h

#print axioms curvature_zero_of_no_positive_dot
#print axioms zeroCurvature_height_affine_dot
#print axioms physicalMidpointPhase_zero_curvature_dot
#print axioms zeroCurvature_compact_weighted_cut_eq_dot
#print axioms physicalGraph_compact_zero_curvature_bound_dot
end Wigner.PaperOneTrapasso
