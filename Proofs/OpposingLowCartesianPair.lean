module
public import OpposingLowRetainedExpansion
public import OpposingRetainedTensorInner

@[expose] public section

/-! Comparing actual physical low blocks with families of scalar
energy operators in the same Cartesian coordinate convention. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four scaler normalized_apply retainedBlock LowMask)
open scoped InnerProductSpace Topology Real

variable {e M q d K : ℝ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}
variable {A : ℕ → Operator ℝ} {H : Operator Four}

theorem cartesian_tensor_inner (h g : TubeAngularL2) (v f : Data ℝ)
    (hv : ∀ᵐ u ∂volume, u ≤ 0 → v u = 0) :
    ⟪cartesianLift h v,cartesianLift g f⟫_ℂ = ⟪v,f⟫_ℂ * ⟪h,g⟫_ℂ := by
  rw [← retained_tensor_inner h g v f hv,retained_physical_tensor_transfer,
    retained_physical_tensor_transfer,LinearIsometry.inner_map_map]

theorem CartesianBlock.pair (hH : CartesianBlock A H) (v f : Data Four) :
    HasSum (fun i : HarmonicLabel => ⟪radialCoeff v i,A (i.1+1) (radialCoeff f i)⟫_ℂ)
      ⟪v,H f⟫_ℂ := by
  classical
  have hs := (cartesian_expansion v).inner (𝕜:=ℂ) (hH.expansion f)
  apply hs.congr'
  apply Eventually.of_forall
  intro I
  simp only [inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sum_inner,Finset.sum_eq_single_of_mem i hi]
  · have hv : ∀ᵐ u ∂volume, u ≤ 0 → radialCoeff v i u = 0 :=
      positiveEnergy_ae (modeCoeff harmonicCopy v i)
    rw [cartesian_tensor_inner _ _ _ _ hv,inner_self_eq_norm_sq_to_K,
      harmonicVector_orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow,mul_one]
  · intro k _ hki
    exact cartesianLift_orthogonal (harmonicVector_orthonormal.inner_eq_zero hki) _ _

theorem CartesianBlock.sum {ι : Type*} (I : Finset ι) {P : ι → ℕ → Operator ℝ}
    {T : ι → Operator Four} (h : ∀ i ∈ I, CartesianBlock (P i) (T i)) :
    CartesianBlock (fun l => ∑ i ∈ I, P i l) (∑ i ∈ I, T i) := by
  apply CartesianBlock.of_action
  intro l g f
  rw [op_sum_apply,op_sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).action l g f

theorem physical_low_pair (hm : LowMask (paperB e) q d m)
    (he : 0 < e) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1) (hd : d ≤ 1)
    (hK : 0 < K) (hχ : Continuous χ) (s T : ℝ) (j : ℕ) (v f : Data Four) :
    HasSum (fun i : HarmonicLabel => retainedLowPair e M q s T K j χ m i.1
      (radialCoeff v i) (radialCoeff f i))
      ⟪v,physicalCoordinates (retainedBlock s T M q
        (block 4 e (one_div_pos.mpr hM) M j χ m)) f⟫_ℂ := by
  let U := scaler 4 one_pos
  have h := retained_low_expansion hm he hM hq hq' hd hK hχ s T j (U.symm v) (U.symm f)
  simp only [retainedCoeff,U,LinearIsometryEquiv.apply_symm_apply] at h
  rw [physicalCoordinates,normalized_apply,← U.symm.inner_map_map]
  simpa only [U,LinearIsometryEquiv.symm_apply_apply] using h

end Flandrin.OpposingTemporal.Stationary.Low
