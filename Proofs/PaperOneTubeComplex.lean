module
public import PaperOneTubeEstimate

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open scoped Real ContDiff

/-- Full tube integrability for signed cutoffs at each fixed level. -/
theorem tube_signed_integrable {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : j ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hwidth : δ ≤ 1/(16*shearB ε))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Icc (-(δ/2)) (δ/2))
    {R : ℝ} (hR : 1 ≤ R) :
    Integrable (tubeWeightedAction
      (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
      ε R⁻¹ R j χ) (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨A,f,g,hA,hf,hfs,hfb,hg,hgs,hgb,heq⟩ := split_tube_cutoff hδ hχ hs
  have hσ : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hσ1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  let T := tubeWeightedAction (globalShearFamily 4 ε hσ) ε R⁻¹ R j
  have hfi : Integrable (T f) (volume : Measure (ℝ × ℝ)) :=
    weightedPhysicalTube_integrable_four f he hσ hσ1 hwidth hj hf.continuous hfb
      (cutoff_zero_beyond_support hfs)
  have hgi : Integrable (T g) (volume : Measure (ℝ × ℝ)) :=
    weightedPhysicalTube_integrable_four g he hσ hσ1 hwidth hj hg.continuous hgb
      (cutoff_zero_beyond_support hgs)
  have hsplit : T χ = fun p => (A:ℂ) • (T f p - T g p) := by
    funext p
    simp only [T,tubeWeightedAction,heq,Complex.ofReal_mul,Complex.ofReal_sub,mul_smul]
    exact congrArg (fun X : PhysOp 4 => (A:ℂ) • X)
      (sub_smul (f (tubeCoordinate ε p):ℂ) (g (tubeCoordinate ε p):ℂ)
        (tubeWeight ε R⁻¹ p.1 p.2 R j • globalShearFamily 4 ε hσ p))
  change Integrable (T χ) _
  rw [hsplit]
  exact (hfi.sub hgi).smul (A:ℂ)

/-- The complex form of the integral in Supplement Proposition 6.1. -/
theorem tube_complex_from_two_estimates {ε : ℝ} (he : 0 < ε)
    (hMid : RowMiddleCells ε) (hExt : Exterior.Pointwise ε) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, χ (tubeCoordinate ε p) •
          (tubeWeight ε R⁻¹ p.1 p.2 R j •
           globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)) p)‖ ≤ C := by
  intro j hj
  obtain ⟨δ₀,hδ₀,hbound⟩ := tube_from_two_estimates he hMid hExt j hj
  let δ := min δ₀ (1/(16*shearB ε))
  have hβ := shearB_one_le ε
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hwidth : δ ≤ 1/(16*shearB ε) := min_le_right _ _
  have hle : δ/2 ≤ δ₀ := (half_le_self hδ.le).trans (min_le_left _ _)
  have hsub : Icc (-(δ/2)) (δ/2) ⊆ Icc (-δ₀) δ₀ :=
    Icc_subset_Icc (neg_le_neg hle) hle
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro χ hχ hs
  let f := fun u => (χ u).re
  let g := fun u => (χ u).im
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hχ
  have hg : ContDiff ℝ ∞ g := Complex.imCLM.contDiff.comp hχ
  have hfs : tsupport f ⊆ tsupport χ := by
    apply closure_mono
    intro x hx h
    exact hx (by simp [f,h])
  have hgs : tsupport g ⊆ tsupport χ := by
    apply closure_mono
    intro x hx h
    exact hx (by simp [g,h])
  obtain ⟨C,hC,hCf⟩ := hbound f hf (hfs.trans (hs.trans hsub))
  obtain ⟨D,hD,hDg⟩ := hbound g hg (hgs.trans (hs.trans hsub))
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro R hR
  have hσ : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  let T := tubeWeightedAction (globalShearFamily 4 ε hσ) ε R⁻¹ R j
  have hfi := tube_signed_integrable he hj hδ hwidth hf (hfs.trans hs) hR
  have hgi := tube_signed_integrable he hj hδ hwidth hg (hgs.trans hs) hR
  have hsplit : (fun p : ℝ × ℝ => χ (tubeCoordinate ε p) •
      (tubeWeight ε R⁻¹ p.1 p.2 R j • globalShearFamily 4 ε hσ p)) =
      fun p => T f p + Complex.I • T g p := by
    funext p
    simp only [T,tubeWeightedAction,f,g]
    rw [← mul_smul Complex.I, mul_comm Complex.I, ← add_smul, Complex.re_add_im]
  have hi : Integrable (fun p => Complex.I • T g p) (volume : Measure (ℝ × ℝ)) := hgi.smul Complex.I
  change Integrable (T f) _ at hfi
  rw [hsplit,integral_add hfi hi,integral_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add (hCf R hR) (hDg R hR)

#print axioms tube_signed_integrable
#print axioms tube_complex_from_two_estimates
end Flandrin.InverseCutoff
