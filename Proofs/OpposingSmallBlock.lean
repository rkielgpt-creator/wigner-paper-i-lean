module
public import OpposingSmallColumn

@[expose] public section

/-! The small-output estimate of §6.9 for the Cartesian kernel
integrated over temporal parameters of finite measure. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter Real Set Metric
open scoped SchwartzMap ComplexInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {T B : Space V →L[ℂ] Space V} {L r R s A C J : ℝ} {n : ℕ}
  {b : OrthonormalBasis ι ℝ V}

/-- Weak kernel formula in Cartesian coordinates. The prefactor
includes the Jacobians and the scalar density in the temporal variables. -/
def Represents (ν : Measure Ω) (z a c γ : Ω → ℝ) (E : Ω → ℂ)
    (H : Ω → V → 𝓢(V,ℂ)) (L R : ℝ) (B : Space V →L[ℂ] Space V) : Prop :=
  ∀ f g : Space V, ⟪g,B f⟫ =
    ∫ t, E t * (∫ y in closedBall 0 R, f y *
      ⟪g,column (z t) (a t) (c t) (γ t) L y (H t y)⟫) ∂ν

variable {z a c γ : Ω → ℝ} {E : Ω → ℂ} {H : Ω → V → 𝓢(V,ℂ)}

theorem pairing_op_bound (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ f g : Space V, ‖⟪g,B f⟫‖ ≤ ‖g‖ * (D * ‖f‖)) : ‖B‖ ≤ D := by
  refine B.opNorm_le_bound hD (fun f => ?_)
  by_cases hz : B f = 0
  · rw [hz,norm_zero]
    positivity
  have hh := h f (B f)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),sq] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hz)

theorem Represents.shell_bound (h : Represents ν z a c γ E H L R B)
    (hT : Shell L r T) (hr : 0 < r) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (ha : ∀ t, |a t| ≤ A) (he : ∀ t, ‖E t‖ ≤ C * L^2)
    (hx : ∀ t y, ‖y‖ ≤ R → ∀ x ∈ tsupport (H t y : V → ℂ), ‖x‖ ≤ s)
    (hg : ∀ t, 2 * |a t| * s + |γ t| * R < π*r)
    (hj : ∀ t y, ‖y‖ ≤ R → jet b n (H t y) ≤ J) :
    ‖T.comp B‖ ≤ (C * cost b A n (low V hr) * J * windowNorm V R * ν.real univ) *
      (L^2 * L^(-(n:ℤ))) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hK := cost_nonneg b hA n (low V hr)
  have hW := windowNorm_nonneg (V := V) R
  have hv : 0 ≤ ν.real univ := measureReal_nonneg
  let D := cost b A n (low V hr) * L^(-(n:ℤ)) * J
  have hd : 0 ≤ D := by unfold D; positivity
  apply pairing_op_bound _ (by positivity)
  intro f g
  rw [ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left,h]
  refine (norm_integral_le_of_norm_le_const (C := C*L^2 *
    ((‖g‖ * D) * (windowNorm V R * ‖f‖))) (ae_of_all _ fun t => ?_)).trans ?_
  · rw [norm_mul]
    refine mul_le_mul (he t) ?_ (norm_nonneg _) (by positivity)
    refine pair_column_bound f g T
      (fun y => column (z t) (a t) (c t) (γ t) L y (H t y)) hd ?_
    intro y hy
    exact (hT.column_bound hr hL b (ha t) n (H t y) (hx t y hy) hy (hg t) (z t) (c t)).trans
      (mul_le_mul_of_nonneg_left (hj t y hy) (by positivity))
  · unfold D
    exact le_of_eq (by ring)

#print axioms Represents.shell_bound
end Flandrin.OpposingCutoff.Small
