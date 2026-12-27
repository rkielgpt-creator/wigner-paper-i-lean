module
public import WignerSupplementGeneralAbsoluteMaskDot

@[expose] public section

set_option maxHeartbeats 400000
/-! The actual finite dyadic integral in the physical Hilbert space.
For each finite mask we construct the bounded operator, rather than
postulate its existence. The uniform norm is the preceding literal
coefficient bound, with no assumption of energy-band density beyond
the already checked BandSchurData argument. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set Matrix
open scoped ComplexInnerProductSpace Matrix.Norms.Operator ContDiff BigOperators

def paperPhysicalArrayVectorDot {d : ℕ} (P Q : Mat d) (s : Finset MaskIndex)
    (r a b : ℝ) (ψ χ : MaskIndex → ℝ → ℂ) (A : ℝ × ℝ → ℂ)
    (u : PhysicalH d) : PhysicalH d :=
  ∑ p ∈ s, separatedScaledBoxDot
    (fun x y => A (x,y) • localPhysical P Q (x,y) u)
    (paperModulatedBumpDot (ψ p) a (scale r p.1))
    (paperModulatedBumpDot (χ p) b (scale r p.2))
    (separatedDyadicScaleDot r p.1) (separatedDyadicScaleDot r p.2)

theorem paperPhysicalArray_box_integrable_dot {d : ℕ} (P Q : Mat d)
    (r a b R A₀ : ℝ) (hr : 0 ≤ r) (hrR : 2*r ≤ R)
    (ψ χ : MaskIndex → ℝ → ℂ) (A : ℝ × ℝ → ℂ) (hA : Continuous A)
    (hStrong : ∀ u : PhysicalH d,
      ContinuousOn (fun p => localPhysical P Q p u) (separatedLocalSquareDot R))
    (p : MaskIndex) (hψ : CancellingBump (ψ p) A₀)
    (hχ : CancellingBump (χ p) A₀) (u : PhysicalH d) :
    Integrable (fun z : ℝ × ℝ =>
      (paperModulatedBumpDot (ψ p) a (scale r p.1) z.1 *
       paperModulatedBumpDot (χ p) b (scale r p.2) z.2) •
      (A (separatedDyadicScaleDot r p.1*z.1,separatedDyadicScaleDot r p.2*z.2) •
       localPhysical P Q (separatedDyadicScaleDot r p.1*z.1,separatedDyadicScaleDot r p.2*z.2) u))
      (separatedBumpMeasureDot.prod separatedBumpMeasureDot) := by
  exact separatedScaledBox_integrable_dot
    (fun x y => A (x,y) • localPhysical P Q (x,y) u)
    (paperModulatedBumpDot (ψ p) a (scale r p.1))
    (paperModulatedBumpDot (χ p) b (scale r p.2))
    (separatedDyadicScale_nonneg_dot hr p.1) (separatedDyadicScale_nonneg_dot hr p.2)
    ((mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr p.1) (by norm_num)).trans hrR)
    ((mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr p.2) (by norm_num)).trans hrR)
    (paperModulatedBump_data_dot hψ a r p.1).1
    (paperModulatedBump_data_dot hχ b r p.2).1 (hA.continuousOn.smul (hStrong u))

private theorem physicalBox_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ × ℝ → H) (A : ℝ × ℝ → ℂ) (v : H)
    (f g : ℝ → ℂ) (t w : ℝ)
    (hi : Integrable (fun z : ℝ × ℝ =>
      (f z.1 * g z.2) • (A (t*z.1,w*z.2) • U (t*z.1,w*z.2)))
      (separatedBumpMeasureDot.prod separatedBumpMeasureDot)) :
    ⟪v,separatedScaledBoxDot (fun x y => A (x,y) • U (x,y)) f g t w⟫ =
      separatedScaledBoxDot (fun x y => A (x,y) * ⟪v,U (x,y)⟫) f g t w := by
  change (innerSL ℂ v) (separatedScaledBoxDot _ _ _ _ _) = _
  rw [separatedScaledBox_clm_dot _ _ _ _ _ (innerSL ℂ v) hi]
  simp only [innerSL_apply_apply,inner_smul_right]

theorem paperPhysicalArrayVector_pair_dot {d : ℕ} (P Q : Mat d)
    (s : Finset MaskIndex) (r a b R A₀ : ℝ) (hr : 0 ≤ r) (hrR : 2*r ≤ R)
    (ψ χ : MaskIndex → ℝ → ℂ) (A : ℝ × ℝ → ℂ) (hA : Continuous A)
    (hStrong : ∀ u : PhysicalH d,
      ContinuousOn (fun p => localPhysical P Q p u) (separatedLocalSquareDot R))
    (hψ : ∀ p ∈ s, CancellingBump (ψ p) A₀)
    (hχ : ∀ p ∈ s, CancellingBump (χ p) A₀)
    (v u : PhysicalH d) :
    ⟪v,paperPhysicalArrayVectorDot P Q s r a b ψ χ A u⟫ =
      paperArrayCoefficientDot s r a b ψ χ (fun p => A p * ⟪v,localPhysical P Q p u⟫) := by
  unfold paperPhysicalArrayVectorDot paperArrayCoefficientDot
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact physicalBox_pair (fun z => localPhysical P Q z u) A v
    (paperModulatedBumpDot (ψ p) a (scale r p.1))
    (paperModulatedBumpDot (χ p) b (scale r p.2))
    (separatedDyadicScaleDot r p.1) (separatedDyadicScaleDot r p.2)
    (paperPhysicalArray_box_integrable_dot P Q r a b R A₀ hr hrR ψ χ A hA hStrong
      p (hψ p hp) (hχ p hp) u)

theorem paperPhysicalArrayVector_add_dot {d : ℕ} (P Q : Mat d)
    (s : Finset MaskIndex) (r a b R A₀ : ℝ) (hr : 0 ≤ r) (hrR : 2*r ≤ R)
    (ψ χ : MaskIndex → ℝ → ℂ) (A : ℝ × ℝ → ℂ) (hA : Continuous A)
    (hStrong : ∀ u : PhysicalH d,
      ContinuousOn (fun p => localPhysical P Q p u) (separatedLocalSquareDot R))
    (hψ : ∀ p ∈ s, CancellingBump (ψ p) A₀)
    (hχ : ∀ p ∈ s, CancellingBump (χ p) A₀)
    (u v : PhysicalH d) :
    paperPhysicalArrayVectorDot P Q s r a b ψ χ A (u+v) =
      paperPhysicalArrayVectorDot P Q s r a b ψ χ A u +
      paperPhysicalArrayVectorDot P Q s r a b ψ χ A v := by
  unfold paperPhysicalArrayVectorDot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hu := paperPhysicalArray_box_integrable_dot P Q r a b R A₀ hr hrR ψ χ A hA hStrong
    p (hψ p hp) (hχ p hp) u
  have hv := paperPhysicalArray_box_integrable_dot P Q r a b R A₀ hr hrR ψ χ A hA hStrong
    p (hψ p hp) (hχ p hp) v
  unfold separatedScaledBoxDot separatedWeightedBoxDot
  simp only [map_add,smul_add]
  exact integral_add hu hv

theorem paperPhysicalArrayVector_smul_dot {d : ℕ} (P Q : Mat d)
    (s : Finset MaskIndex) (r a b : ℝ)
    (ψ χ : MaskIndex → ℝ → ℂ) (A : ℝ × ℝ → ℂ)
    (z : ℂ) (u : PhysicalH d) :
    paperPhysicalArrayVectorDot P Q s r a b ψ χ A (z • u) =
      z • paperPhysicalArrayVectorDot P Q s r a b ψ χ A u := by
  unfold paperPhysicalArrayVectorDot
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  unfold separatedScaledBoxDot separatedWeightedBoxDot
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [map_smul,smul_smul]
  congr 1
  ring

/-- Exact conditional general form of Supplement Lemma 5.2.
The operator equals the actual vector integral with the manuscript's
normalized dyadic pieces on every input vector. No restriction to
Schwartz vectors, opposing shears, normalized Cauchy or rectangular
masks remains. The two general scalar input estimates are hypotheses,
not asserted results of the present source. -/
theorem general_physical_dyadic_operator_bound_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hpq : GeneralSpScalarInputDot P Q) (hqp : GeneralSpScalarInputDot Q P) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          (∀ u, F u = paperPhysicalArrayVectorDot P Q s r a b ψ χ A u) ∧ ‖F‖ ≤ M := by
  obtain ⟨r₁,hr₁,hPair⟩ := general_physical_weighted_pair_bound_dot hd hp hq hpq hqp
  obtain ⟨R,hR,hStrong⟩ := localPhysical_cont hd hp.isHermitian.isSymm hq.isHermitian.isSymm
  refine ⟨min r₁ (R/2),by positivity,?_⟩
  intro J A hA
  let A₀ := paperDyadicBudgetDot J
  obtain ⟨M,hM,h⟩ := hPair J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b
  have hr₁' : r ≤ r₁ := hrr.trans (min_le_left _ _)
  have hrR : 2*r ≤ R := by linarith [hrr.trans (min_le_right r₁ (R/2))]
  have hψ' : ∀ p ∈ s, CancellingBump (ψ p) A₀ := fun p hp => (hψ p hp).cancellingBump
  have hχ' : ∀ p ∈ s, CancellingBump (χ p) A₀ := fun p hp => (hχ p hp).cancellingBump
  let V := paperPhysicalArrayVectorDot P Q s r a b ψ χ A
  have hVPair (v u : PhysicalH d) : ‖⟪v,V u⟫‖ ≤ M*‖v‖*‖u‖ := by
    rw [show ⟪v,V u⟫ = paperArrayCoefficientDot s r a b ψ χ
      (fun p => A p * ⟪v,localPhysical P Q p u⟫) from
      paperPhysicalArrayVector_pair_dot P Q s r a b R A₀ hr.le hrR ψ χ A hA.continuous
        hStrong hψ' hχ' v u]
    exact h r hr hr₁' s ψ χ hψ hχ a b v u
  have hV (u : PhysicalH d) : ‖V u‖ ≤ M*‖u‖ := by
    by_cases hz : V u = 0
    · rw [hz,norm_zero]
      positivity
    have hn := (norm_pos_iff.mpr hz).ne'
    let v : PhysicalH d := ((‖V u‖:ℂ)⁻¹) • V u
    have hv : ‖v‖ = 1 := by
      unfold v
      rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ hn]
    have he : ‖⟪v,V u⟫‖ = ‖V u‖ := by
      unfold v
      rw [inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,Complex.norm_conj,norm_inv,
        norm_pow,Complex.norm_real,norm_norm,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq,
        inv_mul_cancel_left₀ hn]
    simpa only [hv,he,mul_one] using hVPair v u
  let F : PhysicalH d →L[ℂ] PhysicalH d :=
    (show PhysicalH d →ₗ[ℂ] PhysicalH d from
      { toFun := V
        map_add' := paperPhysicalArrayVector_add_dot P Q s r a b R A₀ hr.le hrR ψ χ A hA.continuous
          hStrong hψ' hχ'
        map_smul' := paperPhysicalArrayVector_smul_dot P Q s r a b ψ χ A }).mkContinuous M hV
  refine ⟨F,fun u => rfl,?_⟩
  exact ContinuousLinearMap.opNorm_le_bound F hM hV

#print axioms paperPhysicalArray_box_integrable_dot
#print axioms paperPhysicalArrayVector_pair_dot
#print axioms paperPhysicalArrayVector_add_dot
#print axioms paperPhysicalArrayVector_smul_dot
#print axioms general_physical_dyadic_operator_bound_dot
end Flandrin.Graph
