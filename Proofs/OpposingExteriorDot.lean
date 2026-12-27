module
public import OpposingExteriorMask
public import WignerOpposingTubeExteriorPointwiseDot
public import WignerOpposingTubeRetainedPacketBridgeDot

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Exterior
open MeasureTheory Set Filter
open scoped ComplexConjugate SchwartzMap ContDiff

/-- Insert the actual time and energy weights in the normalized
fixed-g packet. The energy endpoints are chosen before L, χ and E. -/
theorem literal (e : ℝ) : Pointwise e := by
  intro high n j _ l ηmax hl hl' hηm hηl hs hs'
  let z₀ := if high then (1/2:ℝ) else l
  let z₁ := if high then (2:ℝ) else 2*unequalQ n
  let χz := if high then retainedShell else retainedIntermediate l n
  have hlz : l ≤ z₀ := by unfold z₀; split <;> first | exact hl' | exact le_rfl
  have h₀ := hl.trans_le hlz
  have hz : z₀ ≤ z₁ := by
    unfold z₀ z₁
    split <;> linarith [unequalQ_one_le n]
  have hzc : ContDiff ℝ ∞ χz := by
    unfold χz
    split
    · exact retained_shell_smooth
    · exact retained_intermediate_smooth _ _
  have hzs : ∀ z, 0 < z → χz z ≠ 0 → z ∈ Icc z₀ z₁ := by
    unfold χz z₀ z₁
    split
    · intro z hz' h
      simpa only [mem_Icc,abs_of_pos hz'] using retained_shell_support z h
    · exact fun _ => retained_intermediate_support hl hl' n
  obtain ⟨hP,hPs⟩ := positive_chart h₀ hzc hzs
  have hD := retainedEnergy_chart_mask hP retained_shell_smooth hPs retained_shell_support
  obtain ⟨a₀,a₁,ha₀,ha₁,h⟩ := tube_exterior_actual_fixedg_pointwise_dot high e (z₀/4) j
    hηm.le (show 0 < (1/2:ℝ) by norm_num) (show 0 ≤ (2:ℝ) by norm_num) h₀ hz hs hs'
  refine ⟨a₀,a₁,ha₀,ha₁,?_⟩
  intro L hL _ χ hχ hχs E hE hEn hEs
  have hχc : ContDiff ℝ ∞ (fun x => (χ x:ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hχsc : tsupport (fun x => (χ x:ℂ)) ⊆ Icc (-1/(16*shearB e)) (1/(16*shearB e)) := by
    have ht : Function.support (fun x => (χ x:ℂ)) = Function.support χ := by
      ext x; simp [Function.mem_support]
    unfold tsupport
    rw [ht]
    exact hχs
  obtain ⟨J,δ,hJ,hδ,hB⟩ := h hL hχc hχsc plateau
    (show ContDiff ℝ ∞ (fun _ : ℝ => (1:ℝ)) from contDiff_const) hD.1 hE hD.2.1 hEn hEs
  refine ⟨J,δ,hJ.le,hδ,?_⟩
  intro R q η hR hq hqR hRη hη hη' _ hhigh g hg hg' k U V hU hV
  have hR₀ := zero_lt_one.trans_le hR
  have hq₀ := zero_lt_one.trans_le hq
  have hdet : |η*g| ≤ ηmax*2 := by
    rw [abs_mul,abs_of_pos hη]
    exact mul_le_mul hη' hg' (abs_nonneg _) hηm.le
  have hdet' : |η*g| ≤ q*z₀/4 := by
    have hh : l ≤ q*z₀ := hlz.trans (le_mul_of_one_le_left h₀.le hq)
    linarith
  have hsmall : shearB e*(η*g)^2 < 1 := by
    rw [← sq_abs]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdet 2)
      (by unfold shearB; positivity)).trans_lt hs'
  have hB' : ‖retainedPacketDot high e L z₀ z₁ j k χ retainedCut (positive z₀ χz) retainedShell E
      R q η g U V‖ ≤ J/(R*q)*Real.exp (-δ*(U+V)) :=
    hB hR hq hqR hRη hη hη' hg hg' k U V hU hV
  change ‖kernel e L R q η z₀ z₁ j k χ χz E g U V‖ ≤ _
  rw [← kernel_positive h₀,kernel,
    retained_fixedg_mode_eq_dot high hhigh hL hR₀ hq hη h₀ hU hV hdet' hsmall j k χ plateau,
    one_mul,mul_one,norm_mul,norm_mul,retained_packet_prefactor_norm_dot hR₀ hq₀]
  rw [Complex.norm_exp]
  simp only [Complex.mul_I_re, Complex.ofReal_im,neg_zero,Real.exp_zero,mul_one]
  rw [mul_assoc (q^((j:ℝ)/2)/q^2)]
  exact mul_le_mul_of_nonneg_left hB' (by positivity)

/-- Exterior estimates for every retained high and intermediate cell. -/
theorem rows {e : ℝ} (he : 0 < e) : RowExteriorCells e := cells he (literal e)

end Wigner.Opposing.Tube.Exterior
