module
public import OpposingWidePair

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingGlobal Flandrin.OpposingCutoff.Small
open scoped Real ComplexInnerProductSpace

theorem wide_pair_bound {A : PhysOp 4} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f g : PhysicalH 4, ‖⟪g,A f⟫‖ ≤ ‖g‖ * (C * ‖f‖)) : ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC (fun f => ?_)
  by_cases hz : A f = 0
  · rw [hz,norm_zero]
    positivity
  have hh := h f (A f)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),sq] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hz)

/-- The physical dilation contributes the exact factor (Rq)^2.
The order-three scalar bound therefore suffices for localization. -/
theorem wide_localization_of_kernel {e L l c δ : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (he : 0 < e) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0)
    (hk : WideKernelBounds e L l c j χ) : WideLocalization e L l c j χ := by
  obtain ⟨a,b,D,m,ha,hb',hD,hK⟩ := hk
  refine ⟨a,b,D*wideDecayNorm^2,m,ha,hb',by positivity,?_⟩
  intro R q K hR hq hq' hK' hlarge H P
  have hK₀ : 0 < K := lt_of_lt_of_le (by positivity) hK'
  have hR₀ := zero_lt_one.trans_le hR
  have hi : Integrable (retainedAction e R hR j χ) volume :=
    weightedPhysicalTube_integrable_four (R:=R) χ he (inv_pos.mpr hR₀)
      (inv_le_one_of_one_le₀ hR) hδ hj hχ hb hz
  obtain ⟨⟨E,_,hraw⟩,hpost⟩ := hK R q K hR hq hq' hK' hlarge
  apply wide_pair_bound (by positivity)
  intro f g
  have he' := wide_operator_pair (L:=L) (l:=l) (c:=c) (K:=K) hR hq hi a (b*(1+K)) f g
  have hs := wide_kernel_hs he hR₀ hl hc hsmall hq hK₀ hχ ha (by positivity)
    hraw hpost (inputScale hR₀ hq f) (scaler 4 hR₀ g)
  unfold H P
  rw [he',norm_mul,norm_pow,Complex.norm_of_nonneg (mul_pos hR₀ hq).le]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  field_simp

#print axioms wide_pair_bound
#print axioms wide_localization_of_kernel
end Wigner.Opposing.Tube
