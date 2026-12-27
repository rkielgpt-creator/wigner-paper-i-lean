module
public import WignerOpposingSeparatedRootCutoffsDot

@[expose] public section

/-! Assemble the literal normalized scalar, actual smooth cutoffs,
complex Gaussian and exact reciprocal into one globally smooth
supported family. The exponential jets and fixed rectangle Fourier
expansion then apply without assuming a bound of the amplitude. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set
open scoped ContDiff

def separatedParameterOnlyGuardDot (M b z₀ g₀ : ℝ) : Set SeparatedAmplitudeChartDot :=
  Metric.closedBall 0 M ∩
    {p | z₀≤p 4 ∧ -(1/4:ℝ)≤p 2 ∧ g₀≤|p 6| ∧ |p 1*p 3|≤p 4*g₀ ∧
      |p 0*(p 5*p 6)|≤p 4/(4*b) ∧ |b*p 0*p 4*(p 5*p 6)|≤1/4}

def separatedRootBranchCutoffDot (left : Bool) (ρ ε E₀ E₁ C₁ C₀ : ℝ)
    (χparam : SeparatedAmplitudeChartDot→ℝ) (p : SeparatedAmplitudeChartDot) : ℝ :=
  χparam p*separatedEnergyShellDot E₀ E₁ C₁ C₀ (p 8) (p 9)*
    (if left then separatedLeftRatioCutoffDot ρ ε (p 8) (p 9)
      else separatedRightRatioCutoffDot ρ ε (p 8) (p 9))

set_option maxHeartbeats 1000000 in
theorem separatedRootBranchCutoff_smooth_dot (left : Bool) (ρ ε E₀ E₁ C₁ C₀ : ℝ)
    {χparam : SeparatedAmplitudeChartDot→ℝ} (hχ : ContDiff ℝ ∞ χparam) :
    ContDiff ℝ ∞ (separatedRootBranchCutoffDot left ρ ε E₀ E₁ C₁ C₀ χparam) := by
  let XY (p : SeparatedAmplitudeChartDot) := (p 8,p 9)
  have hXY : ContDiff ℝ ∞ XY := by unfold XY; fun_prop
  have hSh := (separatedEnergyShell_smooth_dot E₀ E₁ C₁ C₀).comp hXY
  obtain ⟨hL,hR⟩ := separatedRatioCutoff_smooth_dot ρ ε
  cases left
  · unfold separatedRootBranchCutoffDot
    exact (hχ.mul hSh).mul (hR.comp hXY)
  · unfold separatedRootBranchCutoffDot
    exact (hχ.mul hSh).mul (hL.comp hXY)

theorem separatedRootBranchCutoff_support_dot (left : Bool)
    {M b z₀ g₀ ρ ε E₀ E₁ C₁ C₀ : ℝ}
    (hρ : 0≤ρ) (hε : 0<ε) (hE : E₀<E₁) (hC : C₁<C₀)
    {χparam : SeparatedAmplitudeChartDot→ℝ}
    (hχ : ∀ p∉separatedParameterOnlyGuardDot M b z₀ g₀,χparam p=0) :
    ∀ p∉separatedCompactChartDot M b z₀ g₀ E₀ ρ,
      separatedRootBranchCutoffDot left ρ ε E₀ E₁ C₁ C₀ χparam p=0 := by
  intro p hp
  by_contra h
  have hχ0 : χparam p≠0 := by intro h0; apply h; simp [separatedRootBranchCutoffDot,h0]
  have hχp : p∈separatedParameterOnlyGuardDot M b z₀ g₀ := by
    by_contra h0
    exact hχ0 (hχ p h0)
  have hSh : separatedEnergyShellDot E₀ E₁ C₁ C₀ (p 8) (p 9)≠0 := by
    intro h0; apply h; simp [separatedRootBranchCutoffDot,h0]
  have hEnergy := (separatedEnergyShell_guard_dot hE hC hSh).1
  have hR : |p 9|≤ρ*|p 8| ∨ |p 8|≤ρ*|p 9| := by
    cases left
    · right
      apply separatedLeftRatio_guard_dot hρ hε
      intro h0; apply h; simp [separatedRootBranchCutoffDot,separatedRightRatioCutoffDot,h0]
    · left
      apply separatedLeftRatio_guard_dot hρ hε
      intro h0; apply h; simp [separatedRootBranchCutoffDot,h0]
  exact hp ⟨hχp.1,hχp.2.1,hχp.2.2.1,hχp.2.2.2.1,
    hχp.2.2.2.2.1,hχp.2.2.2.2.2.1,hχp.2.2.2.2.2.2,hEnergy,hR⟩

def separatedLiteralAmplitudeCoefficientDot (e L : ℝ) (j : ℕ)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ)
    (p : SeparatedAmplitudeChartDot) : ℂ :=
  (separatedNormalizedCutoffsDot (shearB e) L χTube ζ χz χg χroot p:ℂ)*
    separatedScalarChartDot e j p

/-- Exact smooth extensions: H agrees with the original Gaussian
residual on the full retained compact support; B agrees with the
actual scalar and all literal cutoff factors everywhere. -/
theorem separatedLiteralAmplitude_global_dot {e M z₀ g₀ E ρ L : ℝ}
    (hz₀ : 0<z₀) (hg₀ : 0<g₀) (hρ : 0≤ρ) (hρ' : ρ≤1/4)
    (j : ℕ) {χTube ζ χz χg : ℝ→ℝ}
    (hTube : ContDiff ℝ ∞ χTube) (hζ : ContDiff ℝ ∞ ζ)
    (hζ0 : ∀ x, 2≤|x| → ζ x=0) (hz : ContDiff ℝ ∞ χz) (hg : ContDiff ℝ ∞ χg)
    {χroot : SeparatedAmplitudeChartDot→ℝ} (hχ : ContDiff ℝ ∞ χroot)
    (hχSupp : ∀ p∉separatedCompactChartDot M (shearB e) z₀ g₀ E ρ,χroot p=0) :
    let K := separatedCompactChartDot M (shearB e) z₀ g₀ E ρ
    ∃ B H : SeparatedAmplitudeChartDot→ℂ,
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ H ∧
      (∀ p, B p=separatedLiteralAmplitudeCoefficientDot e L j χTube ζ χz χg χroot p) ∧
      (∀ p∉K,B p=0) ∧ (∀ p∈K,H p=separatedResidualChartDot (shearB e) p) ∧
      (∀ p∈K,(H p).re≤ -E/8) := by
  dsimp only
  let b := shearB e
  have hb : 1≤b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 : 0<b := zero_lt_one.trans_le hb
  let K := separatedCompactChartDot M b z₀ g₀ E ρ
  let O := separatedScalarDomainDot e ∩
    (separatedResidualDomainDot b ∩ separatedNormalizedCutoffDomainDot b)
  have hO : IsOpen O := (separatedScalarDomain_open_dot e).inter
    ((separatedResidualDomain_open_dot b).inter
      ((separatedResidualDomain_open_dot b).inter
        (isOpen_ne_fun (by fun_prop : Continuous (fun p : SeparatedAmplitudeChartDot => p 6))
          continuous_const)))
  have hK : IsCompact K := separatedCompactChart_compact_dot M b z₀ g₀ E ρ
  have hKO : K⊆O := fun p hp =>
    ⟨separatedChartGuard_scalar_dot hz₀ hg₀ hp.2,separatedChartGuard_residual_dot hb hz₀ hp.2,
      separatedChartGuard_cutoff_dot hb hz₀ hg₀ hp.2⟩
  let B0 := separatedLiteralAmplitudeCoefficientDot e L j χTube ζ χz χg (fun _=>1)
  have hB0 : ContDiffOn ℝ ∞ B0 O := by
    have hc := (separatedNormalizedCutoffs_smoothOn_dot (b:=b) (L:=L) hb0
      hTube hζ hζ0 hz hg (χroot:=fun _=>1) contDiff_const).mono
        (show O ⊆ separatedNormalizedCutoffDomainDot b from fun _ hp => hp.2.2)
    have hs := (separatedScalarChart_smoothOn_dot e j).mono (show O ⊆ separatedScalarDomainDot e from fun _ hp => hp.1)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hc).mul hs
  have hH0 := (separatedResidualChart_smoothOn_dot hb0).mono
    (show O⊆separatedResidualDomainDot b from fun _ hp => hp.2.1)
  obtain ⟨B1,hB1,U,hU,hKU,hUO,hB1eq⟩ := separated_smooth_extension_dot hO hK hKO hB0
  obtain ⟨H,hH,V,hV,hKV,hVO,hHeq⟩ := separated_smooth_extension_dot hO hK hKO hH0
  let B (p : SeparatedAmplitudeChartDot) := (χroot p:ℂ)*B1 p
  have hB : ContDiff ℝ ∞ B := (Complex.ofRealCLM.contDiff.comp hχ).mul hB1
  have hBEq (p : SeparatedAmplitudeChartDot) :
      B p=separatedLiteralAmplitudeCoefficientDot e L j χTube ζ χz χg χroot p := by
    by_cases hp : p∈K
    · unfold B
      rw [hB1eq p (hKU hp)]
      unfold B0 separatedLiteralAmplitudeCoefficientDot separatedNormalizedCutoffsDot
      push_cast
      ring
    · have h0 := hχSupp p hp
      simp [B,h0,separatedLiteralAmplitudeCoefficientDot,separatedNormalizedCutoffsDot]
  refine ⟨B,H,hB,hH,hBEq,?_,?_,?_⟩
  · intro p hp
    simp [B,hχSupp p hp]
  · exact fun p hp => hHeq p (hKV hp)
  · intro p hp
    rw [hHeq p (hKV hp)]
    exact separatedChartGuard_decay_dot hb hz₀ hρ hρ' hp.2

/-- Unit root rectangle directions; the radial integration itself is
still in energy U,V, not dX dY. -/
def separatedGVectorDot : SeparatedAmplitudeChartDot := Pi.single 6 1
def separatedXVectorDot (W : ℝ) : SeparatedAmplitudeChartDot := Pi.single 8 (2*W)
def separatedYVectorDot (W : ℝ) : SeparatedAmplitudeChartDot := Pi.single 9 (2*W)

theorem separatedRectangleX_face_guard_dot {M W b z₀ g₀ E ρ : ℝ}
    (hW : M<W) (hW0 : 0≤W) (p : SeparatedAmplitudeChartDot) (hp : p 8= -W) (y : ℝ) :
    separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) 0 y∉
      separatedCompactChartDot M b z₀ g₀ E ρ ∧
    separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) 1 y∉
      separatedCompactChartDot M b z₀ g₀ E ρ := by
  have h0 : (separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) 0 y) 8= -W := by
    simp [separatedRectangleChartDot,separatedXVectorDot,separatedYVectorDot,hp]
  have h1 : (separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) 1 y) 8=W := by
    simp [separatedRectangleChartDot,separatedXVectorDot,separatedYVectorDot,hp]
    ring
  constructor
  · intro h
    have hh : ‖separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) 0 y‖≤M := by
      simpa [Metric.mem_closedBall,dist_zero_right] using h.1
    have hh' := (norm_le_pi_norm _ 8).trans hh
    rw [h0,norm_neg,Real.norm_of_nonneg hW0] at hh'
    linarith
  · intro h
    have hh : ‖separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) 1 y‖≤M := by
      simpa [Metric.mem_closedBall,dist_zero_right] using h.1
    have hh' := (norm_le_pi_norm _ 8).trans hh
    rw [h1,Real.norm_of_nonneg hW0] at hh'
    linarith

theorem separatedRectangleY_face_guard_dot {M W b z₀ g₀ E ρ : ℝ}
    (hW : M<W) (hW0 : 0≤W) (p : SeparatedAmplitudeChartDot) (hp : p 9= -W) (x : ℝ) :
    separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) x 0∉
      separatedCompactChartDot M b z₀ g₀ E ρ ∧
    separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) x 1∉
      separatedCompactChartDot M b z₀ g₀ E ρ := by
  have h0 : (separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) x 0) 9= -W := by
    simp [separatedRectangleChartDot,separatedXVectorDot,separatedYVectorDot,hp]
  have h1 : (separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) x 1) 9=W := by
    simp [separatedRectangleChartDot,separatedXVectorDot,separatedYVectorDot,hp]
    ring
  constructor
  · intro h
    have hh : ‖separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) x 0‖≤M := by
      simpa [Metric.mem_closedBall,dist_zero_right] using h.1
    have hh' := (norm_le_pi_norm _ 9).trans hh
    rw [h0,norm_neg,Real.norm_of_nonneg hW0] at hh'
    linarith
  · intro h
    have hh : ‖separatedRectangleChartDot p (separatedXVectorDot W) (separatedYVectorDot W) x 1‖≤M := by
      simpa [Metric.mem_closedBall,dist_zero_right] using h.1
    have hh' := (norm_le_pi_norm _ 9).trans hh
    rw [h1,Real.norm_of_nonneg hW0] at hh'
    linarith

#print axioms separatedRootBranchCutoff_smooth_dot
#print axioms separatedRootBranchCutoff_support_dot
#print axioms separatedLiteralAmplitude_global_dot
#print axioms separatedRectangleX_face_guard_dot
#print axioms separatedRectangleY_face_guard_dot

end Wigner.Opposing.Tube
