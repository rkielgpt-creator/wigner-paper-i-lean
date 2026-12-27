module
public import WignerOpposingTubeZonalL2Dot

@[expose] public section


/-! Exact finite diagonal norm on actual spherical Hilbert projections.
No angular-degree multiplicity factor appears. This is the finite
operator norm step used before the exponential kernel limit. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped InnerProductSpace ComplexConjugate BigOperators

theorem angular_orthogonal_sum_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {s : Finset ℕ} {v : ℕ→E}
    (horth : ∀ i∈s,∀ j∈s, i≠j → ⟪v i,v j⟫_ℂ=0) :
    ‖∑ i∈s,v i‖^2=∑ i∈s,‖v i‖^2 := by
  classical
  have h : ⟪∑ i∈s,v i,∑ j∈s,v j⟫_ℂ= ∑ i∈s,⟪v i,v i⟫_ℂ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem i hi (fun j hj hji => horth i hi j hj (Ne.symm hji))
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem angularZonalProj_sum_sq (s : Finset ℕ) (f : TubeAngularL2) :
    ‖∑ n∈s,angularZonalProj n f‖^2=∑ n∈s,‖angularZonalProj n f‖^2 :=
  angular_orthogonal_sum_sq (fun i _ j _ hij=>angularZonalProj_orthogonal hij f f)

theorem angularZonalProj_bessel (s : Finset ℕ) (f : TubeAngularL2) :
    ∑ n∈s,‖angularZonalProj n f‖^2≤‖f‖^2 := by
  let v := ∑ n∈s,angularZonalProj n f
  have hh : ⟪v,f⟫_ℂ=((‖v‖^2:ℝ):ℂ) := by
    unfold v
    rw [sum_inner]
    have hterm (n:ℕ) : ⟪angularZonalProj n f,f⟫_ℂ=
        ((‖angularZonalProj n f‖^2:ℝ):ℂ) :=
      (angularZonalProj_inner_self n f).trans (Complex.ofReal_pow _ _).symm
    simp_rw [hterm,←Complex.ofReal_sum,←angularZonalProj_sum_sq]
  have hn := norm_inner_le_norm (𝕜:=ℂ) v f
  rw [hh,Complex.norm_of_nonneg (sq_nonneg _)] at hn
  have hv : ‖v‖≤‖f‖ := by
    by_cases hz : ‖v‖=0
    · rw [hz]; exact norm_nonneg _
    · have hp := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hz)
      apply le_of_mul_le_mul_left _ hp
      simpa [pow_two] using hn
  rw [←angularZonalProj_sum_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

theorem angularZonalProj_weighted_sum_sq (s : Finset ℕ) (a : ℕ→ℂ)
    (f : TubeAngularL2) :
    ‖∑ n∈s,a n • angularZonalProj n f‖^2=
      ∑ n∈s,‖a n‖^2*‖angularZonalProj n f‖^2 := by
  rw [angular_orthogonal_sum_sq]
  · simp [norm_smul,mul_pow]
  · intro i hi j hj hij
    rw [inner_smul_left,inner_smul_right,angularZonalProj_orthogonal hij]
    simp

def angularFiniteDiagonal (s : Finset ℕ) (a : ℕ→ℂ) :
    TubeAngularL2→L[ℂ]TubeAngularL2 :=
  ∑ n∈s,a n • angularZonalProj n

theorem angularFiniteDiagonal_apply (s:Finset ℕ) (a:ℕ→ℂ) (f:TubeAngularL2) :
    angularFiniteDiagonal s a f=∑ n∈s,a n • angularZonalProj n f := by
  unfold angularFiniteDiagonal
  change (ContinuousLinearMap.apply ℂ TubeAngularL2 f)
      (∑ n∈s,a n • angularZonalProj n)=_
  rw [map_sum]
  simp only [map_smul,ContinuousLinearMap.apply_apply]

theorem angularFiniteDiagonal_norm_upper (s : Finset ℕ) (a : ℕ→ℂ)
    {M : ℝ} (hM : 0≤M) (ha : ∀ n∈s,‖a n‖≤M) :
    ‖angularFiniteDiagonal s a‖≤M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [angularFiniteDiagonal_apply]
  rw [angularZonalProj_weighted_sum_sq,mul_pow]
  calc
    _ ≤ ∑ n∈s,M^2*‖angularZonalProj n f‖^2 :=
      Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2) (sq_nonneg _))
    _ = M^2*(∑ n∈s,‖angularZonalProj n f‖^2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (angularZonalProj_bessel s f) (sq_nonneg _)

theorem angularFiniteDiagonal_on_column (s : Finset ℕ) (a : ℕ→ℂ)
    {j : ℕ} (hj:j∈s) (x : TubeSphere) :
    angularFiniteDiagonal s a (angularZonalColumn j x)=a j • angularZonalColumn j x := by
  rw [angularFiniteDiagonal_apply]
  rw [Finset.sum_eq_single_of_mem j hj]
  · rw [angularZonalColumn_fixed]
  · intro i hi hne
    have h := congrArg (fun A : TubeAngularL2→L[ℂ]TubeAngularL2=>A (angularZonalColumn j x))
      (angularZonalProj_comp i j)
    have hz : angularZonalProj i (angularZonalColumn j x)=0 := by
      simpa [hne,angularZonalColumn_fixed] using h
    rw [hz,smul_zero]

theorem angularFiniteDiagonal_norm_lower (s : Finset ℕ) (a : ℕ→ℂ)
    {j : ℕ} (hj:j∈s) :
    ‖a j‖≤‖angularFiniteDiagonal s a‖ := by
  let x : TubeSphere := ⟨tubeE0,mem_sphere_zero_iff_norm.mpr tubeE0_norm⟩
  have h := (angularFiniteDiagonal s a).le_opNorm (angularZonalColumn j x)
  rw [angularFiniteDiagonal_on_column s a hj,norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr (angularZonalColumn_nonzero j x))

/-- Literal least uniform bound of every finite angular diagonal,
with no dimension/multiplicity multiplier. -/
theorem angularFiniteDiagonal_norm_iff (s : Finset ℕ) (a : ℕ→ℂ) {M : ℝ} (hM:0≤M) :
    ‖angularFiniteDiagonal s a‖≤M ↔ ∀ n∈s,‖a n‖≤M := by
  constructor
  · intro h n hn
    exact (angularFiniteDiagonal_norm_lower s a hn).trans h
  · exact angularFiniteDiagonal_norm_upper s a hM

#print axioms angularZonalProj_bessel
#print axioms angularZonalProj_weighted_sum_sq
#print axioms angularFiniteDiagonal_norm_iff

end Wigner.Opposing.Tube
