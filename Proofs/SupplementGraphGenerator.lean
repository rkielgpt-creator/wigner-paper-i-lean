module
public import SupplementGraphDeterminant

@[expose] public section

/-! # Differential of the physical axis unitary on Hermite modes -/

noncomputable section
namespace Flandrin.Graph
open Complex Wigner.SupplementPV
open scoped ComplexInnerProductSpace

variable {d : ℕ} {Q : Matrix (JIx d) (JIx d) ℝ}

def modeAngle (a : Fin d → ℝ) (k : Fin d → ℕ) (t : ℝ) :=
  energy (fun i => -Real.arctan (a i*t)) k

def generator (a : Fin d → ℝ) (k : Fin d → ℕ) (t : ℝ) :=
  energy (fun i => oscillatorLieCoeffDot (a i) t) k

theorem angle_derivative (a : Fin d → ℝ) (k : Fin d → ℕ) (t : ℝ) :
    HasDerivAt (modeAngle a k) (generator a k t) t := by
  unfold modeAngle generator energy
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  have hu := ((Real.hasDerivAt_arctan (a i*t)).comp t ((hasDerivAt_id t).const_mul (a i))).neg
  convert hu using 1
  · rfl
  · unfold oscillatorLieCoeffDot
    ring

theorem generator_curvature (a : Fin d → ℝ) (k : Fin d → ℕ) :
    HasDerivAt (deriv (generator a k)) (energy (fun i => 2 * a i ^ 3) k) 0 := by
  have hd (t : ℝ) : HasDerivAt (generator a k)
      (energy (fun i => deriv (oscillatorLieCoeffDot (a i)) t) k) t := by
    unfold generator energy
    apply HasDerivAt.fun_sum
    intro i _
    exact ((oscillatorLieCoeff_derivative_dot (a i) t).differentiableAt.hasDerivAt).const_mul _
  rw [show deriv (generator a k) =
    (fun t => energy (fun i => deriv (oscillatorLieCoeffDot (a i)) t) k)
    from funext fun t => (hd t).deriv]
  exact HasDerivAt.fun_sum fun i _ => (oscillatorLieCoeff_second_at_zero_dot (a i)).const_mul _

theorem Frame.generator_pos (f : Frame Q) (hd : 0 < d) (k : Fin d → ℕ) :
    0 < deriv (deriv (generator f.rates k)) 0 := by
  rw [(generator_curvature _ _).deriv,energy]
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  have h : 0 < f.rates i := inv_pos.mpr (f.data.pos i)
  positivity

theorem Frame.mode_formula (f : Frame Q) (k : Fin d → ℕ) (t : ℝ) :
    f.axis t (f.unitary.symm (physicalHermite k)) =
    exp (↑(modeAngle f.rates k t)*I) • f.unitary.symm (physicalHermite k) := by
  rw [f.axis_mode]
  unfold modeAngle energy
  push_cast
  simp only [mul_neg,Finset.sum_neg_distrib,neg_mul]

theorem Frame.axis_derivative (f : Frame Q) (k : Fin d → ℕ) (t : ℝ) :
    HasDerivAt (fun u => f.axis u (f.unitary.symm (physicalHermite k)))
      ((I * ↑(generator f.rates k t)) • f.axis t (f.unitary.symm (physicalHermite k))) t := by
  simp_rw [f.mode_formula]
  have h := ((angle_derivative f.rates k t).ofReal_comp.mul_const I).cexp
  rw [smul_smul]
  convert h.smul_const (f.unitary.symm (physicalHermite k)) using 1
  congr 1
  ring

#print axioms Frame.generator_pos
#print axioms Frame.axis_derivative
end Flandrin.Graph
