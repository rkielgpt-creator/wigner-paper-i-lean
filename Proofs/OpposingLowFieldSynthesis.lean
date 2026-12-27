module
public import OpposingLowLiftOrthogonal

@[expose] public section

/-! The q-shell argument on an arbitrary finite orthogonal family of
angular functions. Orthogonality is used before the Fourier cutoff,
so the left multiplier need not preserve the angular subspaces. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set MeasureTheory Wigner.Opposing.Tube Flandrin.OpposingShell
open OpposingCutoff.Small ContinuousLinearMap
open scoped InnerProductSpace

variable {ι : Type*}
variable {I : Finset ι} {G : ι → TubeAngularL2} {f : ι → Data ℝ}
variable {a b p S M D : ℝ} {w : ℕ}

def PositiveInput (I : Finset ι) (f : ι → Data ℝ) :=
  ∀ l ∈ I, ∀ᵐ u ∂volume, u ≤ 0 → f l u = 0

theorem cartesianLift_positive (g : TubeAngularL2) (x : Data ℝ)
    (hx : ∀ᵐ u ∂volume, u ≤ 0 → x u = 0) : ‖cartesianLift g x‖^2 = ‖g‖^2*‖x‖^2 := by
  rw [cartesianLift_sq,space_sq x]
  apply congrArg (‖g‖^2 * ·)
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hx] with u hu
  by_cases h : u ∈ Ioi (0:ℝ)
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h,hu (not_lt.mp h),norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem single_field_square (J : Finset ℤ) (g : TubeAngularL2) (x : Data ℝ)
    (hx : ∀ᵐ u ∂volume, u ≤ 0 → x u = 0)
    {P A : ℤ → Operator ℝ} {W : ℝ} (hp : Bessel P W)
    (hn : ∀ i ∈ J, ‖A i‖ ≤ M)
    (hi : ∀ i ∈ J, (A i).comp (P i) = A i) :
    ∑ i ∈ J, ‖cartesianLift g (A i x)‖^2 ≤
      (M*W)^2*‖cartesianLift g x‖^2 := by
  calc
    _ ≤ ∑ i ∈ J, ((‖g‖*M)*‖P i x‖)^2 := Finset.sum_le_sum fun i h => by
      have he : A i (P i x) = A i x := congrArg (fun T : Operator ℝ => T x) (hi i h)
      have hb := (A i).le_of_opNorm_le (hn i h) (P i x)
      rw [he] at hb
      rw [mul_assoc]
      exact pow_le_pow_left₀ (norm_nonneg _) (((cartesianLift g).le_of_opNorm_le
        (cartesianLift_norm g) _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) _
    _ = (‖g‖*M)^2 * ∑ i ∈ J, ‖P i x‖^2 := by simp only [mul_pow,Finset.mul_sum]
    _ ≤ (‖g‖*M)^2 * (W*‖x‖)^2 := mul_le_mul_of_nonneg_left (hp.square J x) (sq_nonneg _)
    _ = _ := by rw [cartesianLift_positive g x hx]; ring

theorem OrthogonalFactors.field_synthesis (hg : OrthogonalFactors I G)
    (hf : PositiveInput I f) (J : Finset ℤ) (ha : 0 < a) (hS : 0 < S)
    (hp : 1 < p) (hw : b ≤ a*p^w) {A : ℤ → ι → Operator ℝ}
    {B : ℤ → Operator Four} (hb : Bessel (fun i => adjoint (B i)) D)
    (hM : 0 ≤ M) (hn : ∀ i ∈ J, ∀ l, ‖A i l‖ ≤ M)
    (hi : ∀ i ∈ J, ∀ l, (A i l).comp (posOp (energyWindow a b (S*p^i))) = A i l) :
    ‖∑ i ∈ J, B i (liftedField I G (fun l => A i l (f l)))‖ ≤
      D*M*overlapFactor w*‖liftedField I G f‖ := by
  let P := fun i : ℤ => posOp (energyWindow a b (S*p^i))
  have he : Bessel P (overlapFactor w) :=
    (energyWindow_overlap ha hS hp hw).analysis (LinearIsometryEquiv.refl ℂ (Data ℝ))
  let V i := liftedField I G (fun l => A i l (f l))
  have hs : ∑ i ∈ J, ‖V i‖^2 ≤ (M*overlapFactor w*‖liftedField I G f‖)^2 := by
    simp only [V,hg.lifted_sq,mul_pow]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hu := single_field_square J (G l) (f l) (hf l hl) he
      (A:=fun i => A i l) (M:=M) (fun i h => hn i h l) (fun i h => hi i h l)
    rwa [mul_pow] at hu
  have hr := (Real.sqrt_le_sqrt hs).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg hM he.nonneg) (norm_nonneg _)))
  refine (synthesis hb J V).trans ?_
  exact (mul_le_mul_of_nonneg_left hr hb.nonneg).trans_eq (by ring)

end Flandrin.OpposingTemporal.Stationary.Low
