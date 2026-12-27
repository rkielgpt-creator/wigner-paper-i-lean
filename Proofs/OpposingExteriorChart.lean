module
public import OpposingRowSplit

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Exterior
open MeasureTheory Set Filter
open scoped ComplexConjugate SchwartzMap ContDiff

/-- The test supports supply the energy box. The multiplier may be
nonzero arbitrarily near the axes and arbitrarily far out. -/
theorem radial_box {e L R q η l u : ℝ}
    (he : 0 < e) (hR : 0 < R) (hq : 0 < q) (hl : 0 < l)
    (j ℓ : ℕ) {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz)
    (hχs : HasCompactSupport χ) {E : ℝ × ℝ → ℝ} (hE : Continuous E)
    (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ)) :
    ∃ W : ℝ, radialBand e L R q η l u j ℓ χ χz E v f =
      retainedOriginalModePair e L j ℓ χ retainedCut χz retainedShell E R q η l u W
        (fun x => conj (retainedRescale (R*q^2) v x)) (retainedRescale (R*q^2) f) := by
  let K := R*q^2
  have hK : 0 < K := by unfold K; positivity
  let V := retainedRescale K v
  let F := retainedRescale K f
  have hV : Continuous V := (retainedRescaledTest hK v hv).continuous
  have hF : Continuous F := (retainedRescaledTest hK f hf).continuous
  have hVs : HasCompactSupport V := retained_rescale_compact hK hv
  have hFs : HasCompactSupport F := retained_rescale_compact hK hf
  obtain ⟨A,hA⟩ := (hVs.union hFs).bddAbove
  let W := Real.sqrt (|A|+1)
  have hW : A < W^2 := by
    rw [show W = Real.sqrt (|A|+1) from rfl,Real.sq_sqrt (by positivity)]
    linarith [le_abs_self A]
  refine ⟨W,?_⟩
  have hI := retained_joint_integrable (L:=L) (η:=η) (u:=u)
    he hR (mul_pos hq hl) j ℓ hχ hz hχs hE hV hF hVs hFs
  unfold radialBand
  rw [retained_joint_fubini hI]
  unfold retainedOriginalModePair
  apply setIntegral_congr_fun measurableSet_Icc
  intro τ _
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  let J := retainedOriginalModeValue e L j ℓ χ retainedCut χz retainedShell E
      R q η τ t (fun x => conj (V x)) F
  have hm : Continuous (retainedOriginalMask e L χ retainedCut χz retainedShell E
      R q η τ t) := by
    unfold retainedOriginalMask
    fun_prop
  have hg := retained_gaussian_continuous (shearB e) (1/R) τ t K ℓ
  have hJ : Continuous J := by
    unfold J retainedOriginalModeValue
    have ht : Continuous (fun p : ℝ×ℝ => conj (V p.1)*F p.2) :=
      (Complex.continuous_conj.comp (hV.comp continuous_fst)).mul (hF.comp continuous_snd)
    exact ((((Complex.continuous_ofReal.comp hm).mul continuous_const).mul
      continuous_const).mul hg).mul ht
  change (∫ U in Ioi (0:ℝ), ∫ Y in Ioi (0:ℝ), J (U,Y)) =
    ∫ p, J p ∂retainedUVMeasure W
  apply retained_uv_box hJ
  intro x y _ _ h
  have hvx : V x ≠ 0 := by
    intro hz
    exact h (by simp [J,retainedOriginalModeValue,hz])
  have hfy : F y ≠ 0 := by
    intro hz
    exact h (by simp [J,retainedOriginalModeValue,hz])
  exact ⟨(hA (Or.inl (subset_closure hvx))).trans_lt hW,
    (hA (Or.inr (subset_closure hfy))).trans_lt hW⟩

/-- Exchange the angular and time integrals with both energy
variables, retaining their signed detuning parameter. -/
theorem fixed_g_fubini {G l u W : ℝ} {F : RetainedBandPoint → ℂ}
    (h : Integrable F (retainedBandMeasure G l u W)) :
    (∫ x, F x ∂retainedBandMeasure G l u W) =
      ∫ g in Ioc (-G) G, ∫ p, (∫ z in Icc l u, ∫ θ in Icc (0:ℝ) (2*Real.pi),
        F (θ,g,z,p)) ∂retainedUVMeasure W := by
  let μθ := (volume : Measure ℝ).restrict (Icc 0 (2*Real.pi))
  let μg := (volume : Measure ℝ).restrict (Ioc (-G) G)
  let μz := (volume : Measure ℝ).restrict (Icc l u)
  let μp := retainedUVMeasure W
  let : SFinite μθ := by unfold μθ; infer_instance
  let : SFinite μg := by unfold μg; infer_instance
  let : SFinite μz := by unfold μz; infer_instance
  let : SFinite μp := by unfold μp retainedUVMeasure; infer_instance
  let A (x : ℝ × ℝ × ℝ × ℝ) := ∫ θ, F (θ,x) ∂μθ
  change Integrable F (μθ.prod (μg.prod (μz.prod μp))) at h
  change (∫ x, F x ∂μθ.prod (μg.prod (μz.prod μp))) = _
  have hA : Integrable A (μg.prod (μz.prod μp)) := h.integral_prod_right
  rw [integral_prod_symm F h]
  change (∫ x, A x ∂μg.prod (μz.prod μp)) = _
  rw [integral_prod _ hA]
  apply integral_congr_ae
  filter_upwards [hA.prod_right_ae] with g hg
  exact integral_prod_symm _ hg

end Wigner.Opposing.Tube.Exterior
