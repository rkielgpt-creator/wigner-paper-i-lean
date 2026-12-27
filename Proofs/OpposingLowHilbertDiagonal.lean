module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! Bounded diagonal operators on orthogonal Hilbert subspaces.
The extension vanishes on the orthogonal complement. No completeness
hypothesis on the list of subspaces is needed. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

variable {ι H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {V : ι → H →ₗᵢ[ℂ] E} {D : ι → H →L[ℂ] H} {C : ℝ}

def modeCoeff (V : ι → H →ₗᵢ[ℂ] E) (x : E) (i : ι) :=
  adjoint (V i).toContinuousLinearMap x

theorem modeCoeff_self (V : ι → H →ₗᵢ[ℂ] E) (i : ι) (x : H) :
    modeCoeff V (V i x) i = x :=
  congrArg (fun T : H →L[ℂ] H => T x) (V i).adjoint_comp_self

theorem modeCoeff_other (hV : OrthogonalFamily ℂ (fun _ => H) V) {i j : ι} (hij : i ≠ j)
    (x : H) : modeCoeff V (V i x) j = 0 := by
  apply ext_inner_right ℂ
  intro y
  rw [modeCoeff,adjoint_inner_left,inner_zero_left]
  exact hV hij x y

theorem modeCoeff_bessel (hV : OrthogonalFamily ℂ (fun _ => H) V) (x : E) (I : Finset ι) :
    ‖∑ i ∈ I, V i (modeCoeff V x i)‖ ≤ ‖x‖ := by
  let y := ∑ i ∈ I, V i (modeCoeff V x i)
  have h : ⟪x,y⟫_ℂ = (‖y‖:ℂ)^2 := by
    unfold y
    rw [inner_sum,← Complex.ofReal_pow,hV.norm_sum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow]
    exact (adjoint_inner_left (V i).toContinuousLinearMap (modeCoeff V x i) x).symm.trans
      (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (modeCoeff V x i))
  have hb := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [h,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hb
  change ‖y‖ ≤ ‖x‖
  by_cases hz : y = 0
  · rw [hz,norm_zero]; exact norm_nonneg _
  exact le_of_mul_le_mul_right (by rwa [← pow_two]) (norm_pos_iff.mpr hz)

theorem modeCoeff_diagonal_sq (hV : OrthogonalFamily ℂ (fun _ => H) V)
    (hD : ∀ i, ‖D i‖ ≤ C) (x : E) (I : Finset ι) :
    ∑ i ∈ I, ‖D i (modeCoeff V x i)‖^2 ≤ (C * ‖x‖)^2 := by
  calc
    _ ≤ ∑ i ∈ I, (C * ‖modeCoeff V x i‖)^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((D i).le_of_opNorm_le (hD i) _) _
    _ = C^2 * ‖∑ i ∈ I, V i (modeCoeff V x i)‖^2 := by
      simp only [mul_pow,hV.norm_sum,Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (modeCoeff_bessel hV x I) _) (sq_nonneg _)

theorem modeCoeff_diagonal (hV : OrthogonalFamily ℂ (fun _ => H) V) (hC : 0 ≤ C)
    (hD : ∀ i, ‖D i‖ ≤ C) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ C ∧
      (∀ x, HasSum (fun i => V i (D i (modeCoeff V x i))) (T x)) ∧
      (∀ i x, T (V i x) = V i (D i x)) := by
  let F (x : E) (i : ι) := V i (D i (modeCoeff V x i))
  have hs (x : E) : Summable (F x) :=
    (hV.summable_iff_norm_sq_summable (fun i => D i (modeCoeff V x i))).mpr
      (summable_of_sum_le (fun _ => sq_nonneg _) (modeCoeff_diagonal_sq hV hD x))
  let L : E →ₗ[ℂ] E := {
    toFun := fun x => ∑' i, F x i
    map_add' := fun x y => by
      rw [← (hs x).tsum_add (hs y)]
      simp only [F,modeCoeff,map_add]
    map_smul' := fun c x => by
      simp only [RingHom.id_apply,← (hs x).tsum_const_smul c]
      simp only [F,modeCoeff,map_smul] }
  have hb (x : E) : ‖L x‖ ≤ C*‖x‖ := by
    apply le_of_tendsto (hs x).hasSum.norm
    apply Eventually.of_forall
    intro I
    apply le_of_sq_le_sq _ (by positivity)
    exact (hV.norm_sum (fun i => D i (modeCoeff V x i)) I).trans_le
      (modeCoeff_diagonal_sq hV hD x I)
  refine ⟨L.mkContinuous C hb,opNorm_le_bound _ hC hb,fun x => (hs x).hasSum,?_⟩
  intro i x
  have hz : ∀ j, j ≠ i → F (V i x) j = 0 := by
    intro j h
    simp only [F,modeCoeff_other hV h.symm,map_zero]
  exact ((hs (V i x)).hasSum.unique (hasSum_single i hz)).trans (by simp [F,modeCoeff_self])

end Flandrin.OpposingTemporal.Stationary.Low
