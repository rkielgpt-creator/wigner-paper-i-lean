module
public import FixedPhaseIntegral
public import Compress
public import HermiteActual

@[expose] public section

/-! The oscillator multiplier on the physical Hermite system. -/
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open Complex MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate ComplexInnerProductSpace

theorem coeff_cayley (k : ℕ) (s : ℝ) :
    coeff k s = (1-s*I)⁻¹ * (cayley s)^k := by
  rw [coeff,cayley,div_pow,pow_succ,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem coeff_norm_le (k : ℕ) (s : ℝ) : ‖coeff k s‖ ≤ 1 := by
  have a : ‖1+s*I‖ = ‖1-s*I‖ := by
    rw [← Complex.norm_conj (1+s*I)]
    simp [sub_eq_add_neg]
  have b : 1 ≤ ‖1-s*I‖ := by
    simpa using (Complex.re_le_norm (1-s*I))
  rw [coeff,norm_div,norm_pow,norm_pow,a,pow_succ]
  exact div_le_one_of_le₀ (le_mul_of_one_le_right (by positivity) b) (by positivity)

variable {d : ℕ}
def eigen (s : Fin d → ℝ) (k : Fin d → ℕ) := ∏ i, coeff (k i) (s i)

theorem eigen_le (s : Fin d → ℝ) (k : Fin d → ℕ) : ‖eigen s k‖ ≤ 1 := by
  rw [eigen,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => coeff_norm_le _ _)

theorem coord_le (s : Fin d → ℝ) (x : FockH d) (k : Fin d → ℕ) :
    ‖eigen s k * x k‖ ≤ ‖x k‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (eigen_le s k)

def diagonalLinear (s : Fin d → ℝ) : FockH d →ₗ[ℂ] FockH d where
  toFun x := ⟨fun k => eigen s k * x k, x.memℓp.mono' (coord_le s x)⟩
  map_add' x y := by ext k; exact mul_add (eigen s k) (x k) (y k)
  map_smul' a x := by ext k; exact mul_left_comm (eigen s k) a (x k)

theorem diagonal_bound (s : Fin d → ℝ) (x : FockH d) : ‖diagonalLinear s x‖ ≤ ‖x‖ :=
  lp.norm_mono (by norm_num) (coord_le s x)

def diagonalOp (s : Fin d → ℝ) : FockH d →L[ℂ] FockH d :=
  (diagonalLinear s).mkContinuous 1 (fun x => by rw [one_mul]; exact diagonal_bound s x)

def operator (s : Fin d → ℝ) : PhysicalH d →L[ℂ] PhysicalH d :=
  let T := (bargmann d).toContinuousLinearMap
  (adjoint T).comp ((diagonalOp s).comp T)

theorem operator_bound (s : Fin d → ℝ) : ‖operator s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (adjoint_isometry_contraction (bargmann d) _).trans
    ((diagonal_bound s (bargmann d x)).trans_eq ((bargmann d).norm_map x))

theorem lift_action (s : Fin d → ℝ) (x y : PhysicalH d)
    (h : diagonalOp s (bargmann d x) = bargmann d y) : operator s x = y := by
  let T := (bargmann d).toContinuousLinearMap
  have ht := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).mp (bargmann d).norm_map
  change adjoint T (diagonalOp s (bargmann d x)) = y
  rw [h]
  exact DFunLike.congr_fun ht y

theorem hermite_multiplier (s : Fin d → ℝ) (k : Fin d → ℕ) :
    operator s (physicalHermite k) = (∏ i, coeff (k i) (s i)) • physicalHermite k := by
  apply lift_action
  rw [map_smul,bargmann_hermite]
  ext j
  change eigen s j * (lp.single 2 k (1:ℂ) : FockH d) j = eigen s k * (lp.single 2 k (1:ℂ) : FockH d) j
  by_cases h : j = k
  · rw [h]
  · rw [lp.single_apply_ne _ _ _ h,mul_zero,mul_zero]

theorem rotate_coeff (s : Fin d → ℝ) (z : Fin d → ℂ) (k : Fin d → ℕ) :
    eigen s k * gammaCoeff z k = packetScalar s * gammaCoeff (rotate s z) k := by
  unfold eigen packetScalar gammaCoeff rotate
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [coeff_cayley,mul_pow]
  ring

theorem packet_action (s : Fin d → ℝ) (z : Fin d → ℂ) :
    operator s (packetLp z) = packetScalar s • packetLp (rotate s z) := by
  apply lift_action
  rw [map_smul,bargmann_packet,bargmann_packet]
  ext k
  let c : ℂ := Real.sqrt (gramMass d)
  change eigen s k * (c * gammaCoeff z k) = packetScalar s * (c * gammaCoeff (rotate s z) k)
  rw [mul_left_comm,rotate_coeff,mul_left_comm]

theorem physical_multiplier (s : Fin d → ℝ) (z w : Fin d → ℂ) :
    (∫ x, Complex.exp (↑(quadraticWindow s x) * I) *
      wignerPhase (packetLp z) (packetLp w) x ∂phaseVolume d) =
      ⟪packetLp w, operator s (packetLp z)⟫ := by
  rw [packet_action,oscillator_packet]

#print axioms operator_bound
#print axioms hermite_multiplier
#print axioms packet_action
#print axioms physical_multiplier
end Flandrin.FixedCount.Oscillator
