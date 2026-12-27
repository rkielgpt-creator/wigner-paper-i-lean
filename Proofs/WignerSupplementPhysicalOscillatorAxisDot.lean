module
public import FixedHermiteMultiplier
public import WignerSupplementOscillatorAxisDot

@[expose] public section

/-! Physical axis normalized chirp, using the author's exact original
Hermite multiplier formulas, not a new basis or a scalar-only
surrogate. The original packet/Bargmann range is proved onto via all
actual physical Hermite vectors before asserting unitarity.
Scope: diagonal oscillator axes only; general Cayley curve, uniform
Williamson frame and common graph-domain ladder proof still outstanding.
Author exact immutable source pin c63831ab3d84bcd7bb7abfa0b02e99dd9fdd9986,
FixedHermiteMultiplier blob d0f08ea75075b80d15b3c96e9e6931f7355dce0c. -/

open Complex MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Flandrin.FixedCount.Oscillator
open Wigner.SupplementPV

/-- All monomial coordinate vectors have actual physical preimages.
The complete physical L² isometry has closed range; finite coordinate
sums converge in l². -/
theorem supplement_bargmann_surjective_dot (d : ℕ) :
    Function.Surjective (bargmann d) := by
  intro f
  have hclosed : IsClosed (Set.range (bargmann d)) :=
    (bargmann d).isometry.isClosedEmbedding.isClosed_range
  have hsum : HasSum (fun k : Fin d→ℕ => lp.single 2 k (f k)) f :=
    lp.hasSum_single ENNReal.ofNat_ne_top f
  apply hclosed.mem_of_tendsto hsum
  exact Filter.Eventually.of_forall fun s => by
    refine ⟨∑ k ∈ s, (f k) • physicalHermite k,?_⟩
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul,bargmann_hermite,← lp.single_smul]
    simp

def supplementBargmannEquivDot (d : ℕ) : PhysicalH d ≃ₗᵢ[ℂ] FockH d :=
  LinearIsometryEquiv.ofSurjective (bargmann d) (supplement_bargmann_surjective_dot d)

variable {d : ℕ}

def supplementAxisNormScalarDot (s : Fin d → ℝ) : ℂ :=
  ∏ i, (Real.sqrt (1+(s i)^2):ℂ)

def supplementAxisNormalizedOpDot (s : Fin d → ℝ) : PhysicalH d →L[ℂ] PhysicalH d :=
  supplementAxisNormScalarDot s • operator s

def supplementAxisPhaseDot (s : Fin d → ℝ) (k : Fin d → ℕ) : ℂ :=
  Complex.exp ((∑ i, (((2*k i+1:ℕ):ℂ)*(Real.arctan (s i):ℂ)))*Complex.I)

/-- Exact normalization of all d actual Hermite multipliers. -/
theorem supplementAxisCoeff_phase_dot (s : Fin d → ℝ) (k : Fin d→ℕ) :
    supplementAxisNormScalarDot s * eigen s k = supplementAxisPhaseDot s k := by
  unfold supplementAxisNormScalarDot eigen supplementAxisPhaseDot
  rw [← Finset.prod_mul_distrib,Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [coeff_cayley]
  simpa only [normalizedOscillatorCoeffDot,cayley,mul_assoc] using
    normalizedOscillatorCoeff_exp_dot (k i) (s i)

theorem supplementAxisPhase_norm_dot (s : Fin d→ℝ) (k : Fin d→ℕ) :
    ‖supplementAxisPhaseDot s k‖ = 1 := by
  unfold supplementAxisPhaseDot
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- The physical operator on a literal physical Hermite vector, with
the exact paper positive determinant normalization. -/
theorem supplementAxisNormalizedOp_hermite_dot (s : Fin d → ℝ) (k : Fin d→ℕ) :
    supplementAxisNormalizedOpDot s (physicalHermite k) =
      supplementAxisPhaseDot s k • physicalHermite k := by
  unfold supplementAxisNormalizedOpDot
  change supplementAxisNormScalarDot s • operator s (physicalHermite k) = _
  rw [hermite_multiplier,smul_smul]
  change (supplementAxisNormScalarDot s*eigen s k) • physicalHermite k = _
  rw [supplementAxisCoeff_phase_dot]

/-- Actual action in Bargmann coordinates on every physical vector,
derived from the proved surjectivity, not a density assumption. -/
theorem supplementAxisNormalizedOp_coord_dot (s : Fin d→ℝ) (v : PhysicalH d) (k : Fin d→ℕ) :
    bargmann d (supplementAxisNormalizedOpDot s v) k =
      supplementAxisPhaseDot s k * (bargmann d v k) := by
  obtain ⟨w,hw⟩ := supplement_bargmann_surjective_dot d (diagonalOp s (bargmann d v))
  have hop : operator s v = w := lift_action s v w hw.symm
  unfold supplementAxisNormalizedOpDot
  change bargmann d (supplementAxisNormScalarDot s • operator s v) k = _
  rw [hop,map_smul,hw]
  change supplementAxisNormScalarDot s*(eigen s k*(bargmann d v k)) = _
  rw [← mul_assoc,supplementAxisCoeff_phase_dot]

theorem supplementAxisNormalizedOp_norm_dot (s : Fin d→ℝ) (v : PhysicalH d) :
    ‖supplementAxisNormalizedOpDot s v‖ = ‖v‖ := by
  rw [← (bargmann d).norm_map (supplementAxisNormalizedOpDot s v),← (bargmann d).norm_map v]
  have he (k : Fin d→ℕ) : ‖bargmann d (supplementAxisNormalizedOpDot s v) k‖ =
      ‖bargmann d v k‖ := by
    rw [supplementAxisNormalizedOp_coord_dot,norm_mul,supplementAxisPhase_norm_dot,one_mul]
  exact le_antisymm (lp.norm_mono (by norm_num) (fun k => (he k).le))
    (lp.norm_mono (by norm_num) (fun k => (he k).ge))

theorem supplementAxisNormalizedOp_surjective_dot (s : Fin d→ℝ) :
    Function.Surjective (supplementAxisNormalizedOpDot s) := by
  intro w
  let f : FockH d :=
    ⟨fun k => (supplementAxisPhaseDot s k)⁻¹ * bargmann d w k,
      (bargmann d w).memℓp.mono' (fun k => by
        rw [norm_mul,norm_inv,supplementAxisPhase_norm_dot,inv_one,one_mul])⟩
  obtain ⟨v,hv⟩ := supplement_bargmann_surjective_dot d f
  refine ⟨v,(bargmann d).injective ?_⟩
  ext k
  rw [supplementAxisNormalizedOp_coord_dot,hv]
  change supplementAxisPhaseDot s k * ((supplementAxisPhaseDot s k)⁻¹ * bargmann d w k) = _
  have hn : supplementAxisPhaseDot s k ≠ 0 := by
    intro h
    have hh := supplementAxisPhase_norm_dot s k
    simp [h] at hh
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- The actual normalized axis operator is a unitary equivalence, not
merely a bounded compression. -/
def supplementAxisUnitaryDot (s : Fin d→ℝ) : PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d :=
  LinearIsometryEquiv.ofSurjective
    { (supplementAxisNormalizedOpDot s).toLinearMap with
      norm_map' := supplementAxisNormalizedOp_norm_dot s }
    (supplementAxisNormalizedOp_surjective_dot s)

theorem supplementAxisUnitary_apply_dot (s : Fin d→ℝ) (v : PhysicalH d) :
    supplementAxisUnitaryDot s v = supplementAxisNormalizedOpDot s v := rfl

/-- Actual negative phase on a diagonal oscillator and the exact
operator eigenvalue; this is the source needed at the y=0 axis. -/
theorem supplementNegativeAxisUnitary_hermite_dot
    (a : Fin d→ℝ) (x : ℝ) (k : Fin d→ℕ) :
    supplementAxisUnitaryDot (fun i => -a i*x) (physicalHermite k) =
      Complex.exp (-((∑ i, (((2*k i+1:ℕ):ℂ)*(Real.arctan (a i*x):ℂ)))*Complex.I)) •
        physicalHermite k := by
  rw [supplementAxisUnitary_apply_dot,supplementAxisNormalizedOp_hermite_dot]
  congr 1
  unfold supplementAxisPhaseDot
  congr 1
  simp only [neg_mul,Real.arctan_neg,Complex.ofReal_neg,mul_neg,Finset.sum_neg_distrib]

#print axioms supplement_bargmann_surjective_dot
#print axioms supplementAxisCoeff_phase_dot
#print axioms supplementAxisPhase_norm_dot
#print axioms supplementAxisNormalizedOp_hermite_dot
#print axioms supplementAxisNormalizedOp_coord_dot
#print axioms supplementAxisNormalizedOp_norm_dot
#print axioms supplementAxisNormalizedOp_surjective_dot
#print axioms supplementAxisUnitary_apply_dot
#print axioms supplementNegativeAxisUnitary_hermite_dot

end Flandrin.FixedCount.Oscillator
end

