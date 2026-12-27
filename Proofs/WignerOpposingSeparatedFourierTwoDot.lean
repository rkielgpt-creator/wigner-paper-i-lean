module
public import WignerOpposingSeparatedFourierOneDot

@[expose] public section

/-! The actual product coefficient expansion on a fixed rectangle.
The two-by-two mixed derivatives are the four derivative cost in §6.6.
Differentiation under the compact coefficient integral is proved using
Mathlib's dominated parametric integral theorem. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set MeasureTheory Filter Real
open scoped Interval Topology

theorem separatedUnitCoeff_param_derivative_dot (n : ℤ) (F G : ℝ → ℝ → ℂ)
    (hF : Continuous (fun p : ℝ×ℝ => F p.1 p.2))
    (hG : Continuous (fun p : ℝ×ℝ => G p.1 p.2))
    (hD : ∀ x y, HasDerivAt (F x) (G x y) y) (y : ℝ) :
    HasDerivAt (fun t => separatedUnitCoeffDot (fun x => F x t) n)
      (separatedUnitCoeffDot (fun x => G x y) n) y := by
  let I := Ioc (0:ℝ) 1
  let μ : Measure ℝ := volume.restrict I
  let V (t x : ℝ) := separatedUnitModeDot (-n) x*F x t
  let W (t x : ℝ) := separatedUnitModeDot (-n) x*G x t
  have hV (t : ℝ) : Continuous (V t) :=
    (separatedUnitMode_continuous_dot _).mul
      (hF.comp (continuous_id.prodMk continuous_const))
  have hW (t : ℝ) : Continuous (W t) :=
    (separatedUnitMode_continuous_dot _).mul
      (hG.comp (continuous_id.prodMk continuous_const))
  have hVI : Integrable (V y) μ :=
    ((hV y).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hD' (x t : ℝ) : HasDerivAt (fun v => V v x) (W t x) t :=
    (hD x t).const_mul _
  let K : Set (ℝ×ℝ) := Icc (0:ℝ) 1 ×ˢ Metric.closedBall y 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hBound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball y 1, ‖W t x‖ ≤ |C| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
    unfold W
    rw [norm_mul,separatedUnitMode_norm_dot,one_mul]
    exact (hC (x,t) ⟨Ioc_subset_Icc_self hx,Metric.ball_subset_closedBall ht⟩).trans
      (le_abs_self C)
  have hConst : Integrable (fun _ : ℝ => |C|) μ := by
    exact integrableOn_const (by simp [I] : volume I ≠ ⊤)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=V) (F':=W) (x₀:=y) (s:=Metric.ball y 1)
    (bound:=fun _ => |C|) (Metric.ball_mem_nhds _ zero_lt_one)
    (Filter.Eventually.of_forall fun t => (hV t).aestronglyMeasurable) hVI
    (hW y).aestronglyMeasurable hBound hConst
    (Filter.Eventually.of_forall fun x t _ => hD' x t)
  have hEq (t : ℝ) : separatedUnitCoeffDot (fun x => F x t) n =
      ∫ x,V t x ∂μ := by
    rw [separatedUnitCoeff_integral_dot,intervalIntegral.integral_of_le zero_le_one]
  have hEq' : separatedUnitCoeffDot (fun x => G x y) n = ∫ x,W y x ∂μ := by
    rw [separatedUnitCoeff_integral_dot,intervalIntegral.integral_of_le zero_le_one]
  simp only [hEq,hEq']
  exact hh.2

def separatedDoubleCoeffDot (F : ℝ→ℝ→ℂ) (m n : ℤ) : ℂ :=
  separatedUnitCoeffDot (fun y => separatedUnitCoeffDot (fun x => F x y) m) n

/-- All mixed derivatives used here are explicit slice derivatives of
the same function, with periodic-compatible values at both faces of
the fixed enlarged rectangle. Actual compact interior support implies
these face conditions (including the needed first derivative). -/
structure SeparatedRectangleJetsDot where
  J : ℕ → ℕ → ℝ → ℝ → ℂ
  continuous_J : ∀ i≤2, ∀ j≤2, Continuous (fun p : ℝ×ℝ => J i j p.1 p.2)
  dx_J : ∀ i<2, ∀ j≤2, ∀ x y, HasDerivAt (fun u => J i j u y) (J (i+1) j x y) x
  dy_J : ∀ i≤2, ∀ j<2, ∀ x y, HasDerivAt (J i j x) (J i (j+1) x y) y
  x_face : ∀ i<2, ∀ j≤2, ∀ y, J i j 1 y=J i j 0 y
  y_face : ∀ i≤2, ∀ j<2, ∀ x, J i j x 1=J i j x 0

def separatedRectangleJetBoundDot (T : SeparatedRectangleJetsDot) (C : ℝ) : Prop :=
  ∀ i≤2, ∀ j≤2, ∀ x∈Icc (0:ℝ) 1, ∀ y∈Icc (0:ℝ) 1, ‖T.J i j x y‖ ≤ C

def separatedFirstCoeffDot (T : SeparatedRectangleJetsDot) (j : ℕ) (m : ℤ) (y : ℝ) : ℂ :=
  separatedUnitCoeffDot (fun x => T.J 0 j x y) m

theorem separatedFirstCoeff_bound_dot (T : SeparatedRectangleJetsDot) {C : ℝ}
    (hB : separatedRectangleJetBoundDot T C) {j : ℕ} (hj : j≤2)
    (m : ℤ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ‖separatedFirstCoeffDot T j m y‖ ≤ C*separatedFourierWeightDot m := by
  have h1 : Continuous (fun x => T.J 1 j x y) :=
    (T.continuous_J 1 (by norm_num) j hj).comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous (fun x => T.J 2 j x y) :=
    (T.continuous_J 2 (by norm_num) j hj).comp (continuous_id.prodMk continuous_const)
  exact separatedUnitCoeff_decay_dot
    (fun x hx => hB 0 (by norm_num) j hj x hx y hy)
    (fun x hx => hB 2 (by norm_num) j hj x hx y hy)
    (fun x _ => T.dx_J 0 (by norm_num) j hj x y)
    (fun x _ => by simpa using T.dx_J 1 (by norm_num) j hj x y)
    (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)
    (T.x_face 0 (by norm_num) j hj y) (T.x_face 1 (by norm_num) j hj y) m

theorem separatedFirstCoeff_derivative_dot (T : SeparatedRectangleJetsDot)
    {j : ℕ} (hj : j<2) (m : ℤ) (y : ℝ) :
    HasDerivAt (separatedFirstCoeffDot T j m) (separatedFirstCoeffDot T (j+1) m y) y :=
  separatedUnitCoeff_param_derivative_dot m (T.J 0 j) (T.J 0 (j+1))
    (T.continuous_J 0 (by norm_num) j (by omega))
    (T.continuous_J 0 (by norm_num) (j+1) (by omega))
    (T.dy_J 0 (by norm_num) j hj) y

theorem separatedFirstCoeff_face_dot (T : SeparatedRectangleJetsDot) {j : ℕ}
    (hj : j<2) (m : ℤ) :
    separatedFirstCoeffDot T j m 1=separatedFirstCoeffDot T j m 0 := by
  unfold separatedFirstCoeffDot
  congr 1
  funext x
  exact T.y_face 0 (by norm_num) j hj x

theorem separatedFirstCoeff_continuous_dot (T : SeparatedRectangleJetsDot)
    {j : ℕ} (hj : j≤2) (m : ℤ) :
    Continuous (separatedFirstCoeffDot T j m) := by
  -- Compact dominated integral of the actual continuous two-variable jet.
  let G (y x : ℝ) := separatedUnitModeDot (-m) x*T.J 0 j x y
  have hG : Continuous (fun p : ℝ×ℝ => G p.1 p.2) :=
    ((separatedUnitMode_continuous_dot _).comp continuous_snd).mul
      ((T.continuous_J 0 (by norm_num) j hj).comp (continuous_snd.prodMk continuous_fst))
  have hcont : Continuous (fun y => ∫ x in Ioc (0:ℝ) 1,G y x) := by
    -- Continuous on the compact coefficient interval, local uniform
    -- domination in the parameter is obtained from compactness.
    apply continuous_iff_continuousAt.mpr
    intro y
    let K : Set (ℝ×ℝ) := Metric.closedBall y 1 ×ˢ Icc (0:ℝ) 1
    have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
    let μ : Measure ℝ := volume.restrict (Ioc 0 1)
    have hMeas (t : ℝ) : AEStronglyMeasurable (G t) μ :=
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hBo : ∀ᶠ t in 𝓝 y, ∀ᵐ x ∂μ, ‖G t x‖ ≤ |C| := by
      filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hC (t,x) ⟨Metric.ball_subset_closedBall ht,Ioc_subset_Icc_self hx⟩).trans (le_abs_self C)
    have hInt : Integrable (fun _ : ℝ => |C|) μ := by
      exact integrableOn_const (by simp : volume (Ioc (0:ℝ) 1)≠⊤)
    have hT : ∀ᵐ x ∂μ, Tendsto (fun t => G t x) (𝓝 y) (𝓝 (G y x)) :=
      Filter.Eventually.of_forall fun x =>
        (hG.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => |C|)
      (Filter.Eventually.of_forall hMeas) hBo hInt hT
  have hEq : separatedFirstCoeffDot T j m =
      fun y => ∫ x in Ioc (0:ℝ) 1,G y x := by
    funext y
    unfold separatedFirstCoeffDot
    rw [separatedUnitCoeff_integral_dot,intervalIntegral.integral_of_le zero_le_one]
  rwa [hEq]

theorem separatedDoubleCoeff_decay_dot (T : SeparatedRectangleJetsDot) {C : ℝ}
    (hB : separatedRectangleJetBoundDot T C) (m n : ℤ) :
    ‖separatedDoubleCoeffDot (T.J 0 0) m n‖ ≤
      C*(separatedFourierWeightDot m*separatedFourierWeightDot n) := by
  have h := separatedUnitCoeff_decay_dot
    (fun y hy => separatedFirstCoeff_bound_dot T hB (j:=0) (by norm_num) m hy)
    (fun y hy => separatedFirstCoeff_bound_dot T hB (j:=2) (by norm_num) m hy)
    (fun y _ => separatedFirstCoeff_derivative_dot T (j:=0) (by norm_num) m y)
    (fun y _ => separatedFirstCoeff_derivative_dot T (j:=1) (by norm_num) m y)
    ((separatedFirstCoeff_continuous_dot T (j:=1) (by norm_num) m).intervalIntegrable 0 1)
    ((separatedFirstCoeff_continuous_dot T (j:=2) (by norm_num) m).intervalIntegrable 0 1)
    (separatedFirstCoeff_face_dot T (j:=0) (by norm_num) m)
    (separatedFirstCoeff_face_dot T (j:=1) (by norm_num) m) n
  simpa only [separatedFirstCoeffDot,separatedDoubleCoeffDot,mul_assoc] using h

/-- Absolute double series and literal pointwise value of the original
amplitude, not an assumed separable approximation. -/
theorem separatedDoubleCoeff_expansion_dot (T : SeparatedRectangleJetsDot) {C : ℝ}
    (_hC : 0 ≤ C) (hB : separatedRectangleJetBoundDot T C)
    {x y : ℝ} (hx : x∈Ioc (0:ℝ) 1) (hy : y∈Ioc (0:ℝ) 1) :
    HasSum (fun p : ℤ×ℤ => separatedDoubleCoeffDot (T.J 0 0) p.1 p.2*
      separatedUnitModeDot p.1 x*separatedUnitModeDot p.2 y) (T.J 0 0 x y) := by
  have hW := separatedFourierWeight_product_summable_dot.mul_left C
  let v (p : ℤ×ℤ) := separatedDoubleCoeffDot (T.J 0 0) p.1 p.2*
    separatedUnitModeDot p.1 x*separatedUnitModeDot p.2 y
  have hvB (p : ℤ×ℤ) : ‖v p‖ ≤
      C*(separatedFourierWeightDot p.1*separatedFourierWeightDot p.2) := by
    unfold v
    simp only [norm_mul,separatedUnitMode_norm_dot,mul_one]
    exact separatedDoubleCoeff_decay_dot T hB p.1 p.2
  have hv : Summable v := hW.of_norm_bounded hvB
  have hFirstS : Summable (fun m => ‖separatedFirstCoeffDot T 0 m y‖) :=
    (separatedFourierWeight_summable_dot.mul_left C).of_nonneg_of_le
      (fun _ => norm_nonneg _)
      (fun m => separatedFirstCoeff_bound_dot T hB (j:=0) (by norm_num) m
        (Ioc_subset_Icc_self hy))
  have hFirstC : Continuous (fun x => T.J 0 0 x y) :=
    (T.continuous_J 0 (by norm_num) 0 (by norm_num)).comp (continuous_id.prodMk continuous_const)
  have hFirst := separatedUnitCoeff_expansion_dot hFirstC.continuousOn
    (T.x_face 0 (by norm_num) 0 (by norm_num) y).symm hFirstS hx
  have hInner (m : ℤ) :
      HasSum (fun n => v (m,n))
        (separatedFirstCoeffDot T 0 m y*separatedUnitModeDot m x) := by
    have hS : Summable (fun n => ‖separatedDoubleCoeffDot (T.J 0 0) m n‖) :=
      (separatedFourierWeight_summable_dot.mul_left
        (C*separatedFourierWeightDot m)).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by simpa only [mul_assoc] using separatedDoubleCoeff_decay_dot T hB m n)
    have hh := separatedUnitCoeff_expansion_dot
      (separatedFirstCoeff_continuous_dot T (j:=0) (by norm_num) m).continuousOn
      (separatedFirstCoeff_face_dot T (j:=0) (by norm_num) m).symm hS hy
    have hh' := hh.mul_right (separatedUnitModeDot m x)
    convert hh' using 1
    funext n
    unfold v separatedDoubleCoeffDot separatedFirstCoeffDot
    ring
  have heq : (∑' p,v p)=T.J 0 0 x y := calc
    _ = ∑' m,∑' n,v (m,n) := hv.tsum_prod
    _ = ∑' m,separatedFirstCoeffDot T 0 m y*separatedUnitModeDot m x :=
      tsum_congr (fun m => (hInner m).tsum_eq)
    _ = _ := hFirst.tsum_eq
  exact heq ▸ hv.hasSum

#print axioms separatedUnitCoeff_param_derivative_dot
#print axioms separatedFirstCoeff_bound_dot
#print axioms separatedFirstCoeff_derivative_dot
#print axioms separatedFirstCoeff_face_dot
#print axioms separatedFirstCoeff_continuous_dot
#print axioms separatedDoubleCoeff_decay_dot
#print axioms separatedDoubleCoeff_expansion_dot

end Wigner.Opposing.Tube
