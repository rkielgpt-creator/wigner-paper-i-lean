module
public import CompareSymplectic

@[expose] public section

/-! A finite-dimensional symplectic path joining the comparison and
target surfaces. Its body velocity is the relative logarithm. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace Matrix
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {P Q : Mat d}

theorem mix_symmetric (hP : P.IsSymm) (hQ : Q.IsSymm) (x y : ℝ) :
    (mix P Q x y).IsSymm := by
  simp [mix,Matrix.IsSymm,Matrix.transpose_smul,hP.eq,hQ.eq]

theorem coeffC_symplectic (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ), coeffC P Q p.1 p.2 ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  have ht : Continuous (fun p : ℝ × ℝ => 1 - paperJ d * mix P Q p.1 p.2) := by
    unfold mix
    fun_prop
  have hu : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), IsUnit (1 - paperJ d * mix P Q p.1 p.2) :=
    (ht.tendsto 0).eventually (Units.isOpen.eventually_mem
      (show IsUnit (1 - paperJ d * mix P Q 0 0) by simp [mix]))
  filter_upwards [hu] with p hp
  exact cayley_symplectic (mix_symmetric hP hQ _ _) ((Matrix.isUnit_iff_isUnit_det _).mp hp)

theorem halfCayley_symplectic (hQ : Q.IsSymm) :
    ∀ᶠ y in 𝓝 0, halfCayley Q y ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  have ht : Tendsto (fun y => coeffC Q Q y 0) (𝓝 0) (𝓝 1) := by
    simpa only [coeffC_zero] using! (coeffC_jet Q Q).first.continuousAt.tendsto
  have hy : Tendsto (fun y : ℝ => (y,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  filter_upwards [ht.eventually (localLog_hamiltonian d),
    hy.eventually (coeffC_symplectic hQ hQ)] with y he hs
  exact symplectic_exp_mul (he hs) _

theorem comparisonC_symplectic (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ), comparisonC P Q p.1 p.2 ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  have hx : Tendsto (fun p : ℝ × ℝ => (p.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_const).tendsto 0
  have hy : Tendsto Prod.snd (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_snd.tendsto 0
  filter_upwards [hx.eventually (coeffC_symplectic hP hQ),hy.eventually
    (halfCayley_symplectic hQ)] with p hc hh
  exact mul_mem (mul_mem hh hc) hh

theorem comparisonLog_hamiltonian (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ),
      symplecticDual (comparisonLog P Q p.1 p.2) = -comparisonLog P Q p.1 p.2 := by
  have ht : Tendsto (Function.uncurry (relativeC P Q)) (𝓝 0) (𝓝 1) := by
    have h := (relativeC_smooth P Q).continuousAt.tendsto
    rw [show Function.uncurry (relativeC P Q) 0 = 1 from relativeC_zero P Q] at h
    exact h
  filter_upwards [ht.eventually (localLog_hamiltonian d),
    coeffC_symplectic hP hQ,comparisonC_symplectic hP hQ,comparisonLog_eq P Q]
    with p hh hc ha he
  change comparisonLog P Q p.1 p.2 = relativeLog P Q p.1 p.2 at he
  rw [he]
  exact hh (mul_mem (inv_sympl ha) hc)

def comparisonMotion (P Q : Mat d) (x y t : ℝ) :=
  comparisonC P Q x y * exp (t • comparisonLog P Q x y)

theorem comparisonMotion_deriv (P Q : Mat d) (x y t : ℝ) :
    HasDerivAt (comparisonMotion P Q x y)
      (comparisonMotion P Q x y t * comparisonLog P Q x y) t := by
  unfold comparisonMotion
  rw [Matrix.mul_assoc]
  exact (hasDerivAt_exp_smul_const _ _).const_mul _

theorem comparisonMotion_path (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ),
      comparisonMotion P Q p.1 p.2 0 = comparisonC P Q p.1 p.2 ∧
      comparisonMotion P Q p.1 p.2 1 = coeffC P Q p.1 p.2 ∧
      (paperJ d * comparisonLog P Q p.1 p.2).IsSymm ∧
      ∀ t : ℝ, comparisonMotion P Q p.1 p.2 t ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  filter_upwards [comparisonC_symplectic hP hQ,comparisonLog_hamiltonian hP hQ,
    comparisonLog_eq P Q,relativeLog_exp P Q] with p hc hh he hx
  change comparisonLog P Q p.1 p.2 = relativeLog P Q p.1 p.2 at he
  refine ⟨?_,?_,Hamiltonian_symm hh,fun t => mul_mem hc (symplectic_exp_mul hh t)⟩
  · rw [comparisonMotion,zero_smul,exp_zero,Matrix.mul_one]
  · rw [comparisonMotion,one_smul,he,hx]

#print axioms comparisonC_symplectic
#print axioms comparisonLog_hamiltonian
#print axioms comparisonMotion_path
#print axioms comparisonMotion_deriv
end Flandrin.Graph
