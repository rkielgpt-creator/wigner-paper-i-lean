module
public import WignerOpposingTubeRetainedMiddleBoundDot
public import OpposingRadialResidual

@[expose] public section

/-! Exact positive frequency restriction and author radialBand
normalization. The original retained shell is signed on the real
line; its positive-side restriction is a smooth cutoff unchanged on
the physical positive time chart. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Complex
open scoped ContDiff Topology ComplexConjugate SchwartzMap
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)

theorem retained_middle_plateau_dot : LowPlateauDot retainedCut := by
  refine ⟨retained_cut_smooth,retained_cut_one,fun x hx => retained_cut_zero x hx.le,?_⟩
  intro x
  unfold retainedCut
  exact Flandrin.OpposingGlobal.centeredBump_even (r:=2) (by norm_num) x

def retainedPositiveMaskDot (l : ℝ) (χz : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.smoothTransition (2*z/l-1)*χz z

theorem retained_positive_mask_smooth_dot {l : ℝ} {χz : ℝ → ℝ}
    (hz : ContDiff ℝ ∞ χz) : ContDiff ℝ ∞ (retainedPositiveMaskDot l χz) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
    (fun z : ℝ => 2*z/l-1))).mul hz

theorem retained_positive_mask_eq_dot {l u z : ℝ} (hl : 0 < l)
    {χz : ℝ → ℝ} (hS : ∀ z, 0 < z → χz z ≠ 0 → z ∈ Icc l u) (hz : 0 < z) :
    retainedPositiveMaskDot l χz z = χz z := by
  by_cases h : χz z = 0
  · simp [retainedPositiveMaskDot,h]
  · have hL := (hS z hz h).1
    have hm : 1 ≤ 2*z/l-1 := by
      have hh : 2 ≤ 2*z/l := (le_div_iff₀ hl).mpr (by linarith)
      linarith
    rw [retainedPositiveMaskDot,Real.smoothTransition.one_of_one_le hm,one_mul]

theorem retained_positive_mask_support_dot {l u : ℝ} (hl : 0 < l)
    {χz : ℝ → ℝ} (hS : ∀ z, 0 < z → χz z ≠ 0 → z ∈ Icc l u) :
    tsupport (retainedPositiveMaskDot l χz) ⊆ Icc l u := by
  refine closure_minimal ?_ isClosed_Icc
  intro z hz
  have h : retainedPositiveMaskDot l χz z ≠ 0 := hz
  have hz0 : 0 < z := by
    by_contra hn
    have hA : 2*z/l-1 ≤ 0 := by
      have hh : 2*z/l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
      linarith
    exact h (by simp [retainedPositiveMaskDot,Real.smoothTransition.zero_of_nonpos hA])
  exact hS z hz0 (right_ne_zero_of_mul h)

theorem retained_high_positive_shell_guard_dot (z : ℝ) (hz : 0 < z)
    (h : retainedShell z ≠ 0) : z ∈ Icc (1/2:ℝ) 2 := by
  simpa only [mem_Icc,abs_of_pos hz] using retained_shell_support z h

theorem retained_mid_positive_shell_guard_dot {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    (n : ℕ) (z : ℝ) (hz : 0 < z) (h : retainedIntermediate l n z ≠ 0) :
    z ∈ Icc l (2*unequalQ n) :=
  retained_intermediate_support hl hl' n hz h

/-- On its actual band, the new positive-time chart is literally the
author's frequency selector. This is not a new estimate or cutoff
of the retained original mode. -/
theorem retained_original_pair_positive_mask_dot {e L R q η l u W : ℝ}
    (hq : 0 < q) (hl : 0 < l) (j k : ℕ)
    (χTube ζ χg : ℝ → ℝ) {χz : ℝ → ℝ}
    (hS : ∀ z, 0 < z → χz z ≠ 0 → z ∈ Icc l u)
    (E : ℝ × ℝ → ℝ) (v f : ℝ → ℂ) :
    retainedOriginalModePair e L j k χTube ζ χz χg E R q η l u W v f =
    retainedOriginalModePair e L j k χTube ζ (retainedPositiveMaskDot l χz)
      χg E R q η l u W v f := by
  unfold retainedOriginalModePair
  apply setIntegral_congr_fun measurableSet_Icc
  intro τ hτ
  have hτ0 := (mul_pos hq hl).trans_le hτ.1
  have hz : retainedPositiveMaskDot l χz (τ/q) = χz (τ/q) :=
    retained_positive_mask_eq_dot hl hS (div_pos hτ0 hq)
  simp only [retainedOriginalModeValue,retainedOriginalMask,hz]

/-- On a compact positive energy panel, the original fourfold
unbounded-energy band is exactly the original finite-box mode pair.
The rescaling on v and f is the author's actual physical rescaling. -/
theorem retained_middle_radialBand_pair_eq_dot
    {e L R q η l u W a b c d : ℝ} (he : 0 < e) (hR : 0 < R)
    (hq : 0 < q) (hl : 0 < l) (hbW : b < W^2) (hdW : d < W^2)
    (j k : ℕ) {χTube χz : ℝ → ℝ} (hTube : Continuous χTube)
    (hz : Continuous χz) (hTubeS : HasCompactSupport χTube)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E) (hES : tsupport E ⊆ Ioo c d ×ˢ Ioo a b)
    (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) :
    radialBand e L R q η l u j k χTube χz E v f =
    retainedOriginalModePair e L j k χTube retainedCut χz retainedShell E R q η l u W
      (fun x => conj (retainedRescale (R*q^2) v x)) (retainedRescale (R*q^2) f) := by
  let K := R*q^2
  have hK : 0 < K := by unfold K; positivity
  let v₀ := retainedRescale K v
  let f₀ := retainedRescale K f
  have hv₀ : Continuous v₀ := (retainedRescaledTest hK v hv).continuous
  have hf₀ : Continuous f₀ := (retainedRescaledTest hK f hf).continuous
  have hI := retained_joint_integrable (L:=L) (η:=η) (u:=u)
    (v:=v₀) (f:=f₀) he hR (mul_pos hq hl) j k hTube hz hTubeS hE hv₀ hf₀
    (retained_rescale_compact hK hv) (retained_rescale_compact hK hf)
  unfold radialBand
  rw [retained_joint_fubini hI]
  unfold retainedOriginalModePair
  apply setIntegral_congr_fun measurableSet_Icc
  intro τ _
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  let F := retainedOriginalModeValue e L j k χTube retainedCut χz retainedShell E
      R q η τ t (fun x => conj (v₀ x)) f₀
  have hm : Continuous (retainedOriginalMask e L χTube retainedCut χz retainedShell E
      R q η τ t) := by
    unfold retainedOriginalMask
    fun_prop
  have hG := retained_gaussian_continuous (shearB e) (1/R) τ t K k
  have hF : Continuous F := by
    unfold F retainedOriginalModeValue
    have htest : Continuous (fun p : ℝ×ℝ => conj (v₀ p.1)*f₀ p.2) :=
      (Complex.continuous_conj.comp (hv₀.comp continuous_fst)).mul (hf₀.comp continuous_snd)
    exact ((((Complex.continuous_ofReal.comp hm).mul continuous_const).mul
      continuous_const).mul hG).mul htest
  have hbox : ∀ U V : ℝ, 0 < U → 0 < V → F (U,V) ≠ 0 → U < W^2 ∧ V < W^2 := by
    intro U V _ _ h
    have hE0 : E (U,V) ≠ 0 := by
      intro hzero
      exact h (by simp [F,retainedOriginalModeValue,retainedOriginalMask,hzero])
    have hs := hES (subset_closure hE0)
    exact ⟨hs.1.2.trans hdW,hs.2.2.trans hbW⟩
  change (∫ U in Ioi (0:ℝ), ∫ V in Ioi (0:ℝ), F (U,V)) =
    ∫ p, F p ∂retainedUVMeasure W
  exact retained_uv_box hF hbox

/-- Convert the literal author radialBand to the unscaled physical
weak norm. The rescaled inputs are genuine Schwartz functions, so
their L² normalization is not an assumption. -/
theorem retained_middle_radialBand_from_mode_bound_dot
    {e L R q η l u W a b c d M : ℝ} (he : 0 < e) (hR : 0 < R)
    (hq : 0 < q) (hl : 0 < l) (hbW : b < W^2) (hdW : d < W^2)
    (j k : ℕ) {χTube χz : ℝ → ℝ} (hTube : Continuous χTube)
    (hz : Continuous χz) (hTubeS : HasCompactSupport χTube)
    (hzPos : ∀ z, 0 < z → χz z ≠ 0 → z ∈ Icc l u)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E) (hES : tsupport E ⊆ Ioo c d ×ˢ Ioo a b)
    (hB : ∀ {v f : ℝ → ℂ}, Continuous v → Continuous f →
      MemLp v 2 (volume : Measure ℝ) → MemLp f 2 (volume : Measure ℝ) →
      ‖retainedOriginalModePair e L j k χTube retainedCut (retainedPositiveMaskDot l χz)
        retainedShell E R q η l u W (fun x => conj (v x)) f‖ ≤
        M*(Real.sqrt (∫ x, ‖v x‖^2)*Real.sqrt (∫ x, ‖f x‖^2)))
    (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) :
    ‖radialBand e L R q η l u j k χTube χz E v f‖ ≤
        M*(‖v.toLp 2 volume‖*‖f.toLp 2 volume‖) := by
  have hK : 0 < R*q^2 := by positivity
  let V := retainedRescaledTest hK v hv
  let F := retainedRescaledTest hK f hf
  have hVL := V.memLp 2 two_ne_zero volume
  have hFL := F.memLp 2 two_ne_zero volume
  rw [retained_middle_radialBand_pair_eq_dot he hR hq hl hbW hdW j k hTube hz
    hTubeS hE hES v f hv hf,
    retained_original_pair_positive_mask_dot hq hl j k χTube retainedCut retainedShell hzPos E]
  change ‖retainedOriginalModePair e L j k χTube retainedCut (retainedPositiveMaskDot l χz)
        retainedShell E R q η l u W (fun x => conj (V x)) F‖ ≤ _
  have hb := hB V.continuous F.continuous hVL hFL
  have hVN : Real.sqrt (∫ x, ‖V x‖^2) = ‖V.toLp 2 volume‖ := by
    rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero]
    exact separatedEnergy_norm_toLp_dot hVL
  have hFN : Real.sqrt (∫ x, ‖F x‖^2) = ‖F.toLp 2 volume‖ := by
    rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero]
    exact separatedEnergy_norm_toLp_dot hFL
  rw [hVN,hFN] at hb
  unfold V F at hb
  rw [retained_rescale_norm,retained_rescale_norm] at hb
  exact hb

#print axioms retained_middle_plateau_dot
#print axioms retained_positive_mask_smooth_dot
#print axioms retained_positive_mask_eq_dot
#print axioms retained_positive_mask_support_dot
#print axioms retained_high_positive_shell_guard_dot
#print axioms retained_mid_positive_shell_guard_dot
#print axioms retained_original_pair_positive_mask_dot
#print axioms retained_middle_radialBand_pair_eq_dot
#print axioms retained_middle_radialBand_from_mode_bound_dot
end Wigner.Opposing.Tube
