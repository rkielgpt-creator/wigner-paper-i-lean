module
public import CompareEstimate
public import SupplementGraphCayley
public import SupplementGraphFlow

@[expose] public section

/-! The local matrix logarithm of a symplectic matrix is Hamiltonian.
Exponentiating every real multiple gives a symplectic path. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace Matrix
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {A : Mat d}

def symplecticDual (A : Mat d) := Matrix.J (Fin d) ℝ * Aᵀ * (Matrix.J (Fin d) ℝ)⁻¹

theorem symplecticDual_eq (A : Mat d) :
    symplecticDual A = (-Matrix.J (Fin d) ℝ) * Aᵀ * Matrix.J (Fin d) ℝ := by
  rw [symplecticDual,Matrix.J_inv,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul]

theorem symplecticDual_inv (h : A ∈ Matrix.symplecticGroup (Fin d) ℝ) :
    symplecticDual A = A⁻¹ := by
  rw [symplecticDual_eq,SymplecticGroup.inv_eq_symplectic_inv A h]

theorem symplecticDual_exp (A : Mat d) :
    exp (symplecticDual A) = symplecticDual (exp A) := by
  unfold symplecticDual
  rw [Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_J _ _)),
    Matrix.exp_transpose]

theorem localLog_hamiltonian (d : ℕ) :
    ∀ᶠ A : Mat d in 𝓝 1, A ∈ Matrix.symplecticGroup (Fin d) ℝ →
      symplecticDual (localLog A) = -localLog A := by
  have h₀ : Tendsto (@localLog d) (𝓝 1) (𝓝 0) := by
    simpa only [localLog_one] using! (localLog_diff d).continuousAt.tendsto
  have hd : Continuous (@symplecticDual d) := by
    unfold symplecticDual
    fun_prop
  have h₁ : Tendsto (@symplecticDual d) (𝓝 0) (𝓝 0) := by
    simpa [symplecticDual] using! hd.tendsto 0
  have h₂ : Tendsto (fun x : Mat d => -localLog x) (𝓝 1) (𝓝 0) := by
    simpa only [neg_zero] using! h₀.neg
  filter_upwards [(h₁.comp h₀).eventually (localLog_exp d),h₂.eventually (localLog_exp d),
    exp_localLog d] with A hA hB he
  intro hs
  change localLog (exp (symplecticDual (localLog A))) = symplecticDual (localLog A) at hA
  rw [←hA,symplecticDual_exp,he,symplecticDual_inv hs]
  rw [Matrix.exp_neg,he] at hB
  exact hB

theorem Hamiltonian_symm (h : symplecticDual A = -A) : (paperJ d * A).IsSymm := by
  rw [symplecticDual_eq,Matrix.neg_mul,Matrix.neg_mul,neg_inj] at h
  unfold Matrix.IsSymm
  rw [paperJ_eq,Matrix.transpose_mul,Matrix.transpose_neg,Matrix.J_transpose,neg_neg]
  symm
  calc
    _ = (-Matrix.J (Fin d) ℝ) * (Matrix.J (Fin d) ℝ * Aᵀ * Matrix.J (Fin d) ℝ) :=
      congrArg _ h.symm
    _ = _ := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.neg_mul,
      Matrix.J_squared,neg_neg,Matrix.one_mul]

theorem symplectic_of_dual (hu : IsUnit A) (h : symplecticDual A = A⁻¹) :
    A ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  have he := A.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [←h,symplecticDual,←Matrix.mul_assoc,←Matrix.mul_assoc] at he
  have hh := congrArg (fun M => M * Matrix.J (Fin d) ℝ) he
  rw [SymplecticGroup.mem_iff]
  simpa only [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_J _ _),
    Matrix.mul_one,Matrix.one_mul] using! hh

theorem symplectic_exp_mul (h : symplecticDual A = -A) (t : ℝ) :
    exp (t • A) ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  apply symplectic_of_dual (Matrix.isUnit_exp _)
  have hs : symplecticDual (t • A) = -(t • A) := by
    have ht : symplecticDual (t • A) = t • symplecticDual A := by
      rw [symplecticDual,symplecticDual,Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul]
    rw [ht,h,smul_neg]
  rw [←symplecticDual_exp,hs,Matrix.exp_neg]

#print axioms localLog_hamiltonian
#print axioms Hamiltonian_symm
#print axioms symplectic_exp_mul
end Flandrin.Graph
