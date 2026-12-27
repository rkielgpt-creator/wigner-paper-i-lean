module
public import WignerOpposingSeparatedPhysicalOutputRowDot

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube

open Set MeasureTheory
open scoped ContDiff

/-- Fixed geometric data for both retained unequal-energy bands.
The inner angular and energy cutoffs may be chosen afterwards. -/
structure UnequalGeometry (e : ℝ) where
  L : ℝ
  τ₀ : ℝ
  z₀ : ℝ
  g₀ : ℝ
  U₀ : ℝ
  G₀ : ℝ
  M₀ : ℝ
  M : ℝ
  G : ℝ
  W : ℝ
  E : ℝ
  ρ : ℝ
  hL : 0 < L
  hτ : 0 < τ₀
  hz : 0 < z₀
  hg : 0 < g₀
  hE : 0 < E
  hρ : 0 ≤ ρ
  hρ₁ : ρ ≤ 1/4
  hρ₂ : ρ ≤ separatedSlopeLowerDot τ₀/2
  hM1 : 1 ≤ M₀
  hMU : U₀ ≤ M₀
  hMG : G₀ ≤ M₀
  hMθ : 2 * Real.pi ≤ M₀
  hML : 4 * Real.sqrt (shearB e) * G₀ / L ≤ M₀
  hSmallK : 4 * Real.sqrt (shearB e) * G₀ / L ≤ z₀ * g₀
  hM : M₀ < M
  hG : M < G
  hW : M < W

variable {e : ℝ} (a : UnequalGeometry e)

/-- Literal energy shell times the left or right ratio cutoff, without
the compact extension used in the Fourier estimate. -/
def UnequalGeometry.shellRatio (left : Bool) (ε E₁ C₁ C₀ : ℝ) :
    SeparatedAmplitudeChartDot → ℝ :=
  separatedRootBranchCutoffDot left a.ρ ε a.E E₁ C₁ C₀ (fun _ => 1)

/-- At a retained physical point the parameter cutoff is redundant.
If the energy shell or either outer cutoff vanishes, no chart membership
is needed. -/
theorem unequal_original_cutoff_eq
    {ε E₁ C₁ C₀ q R η θ z g X Y : ℝ} (left : Bool)
    (hE : a.E < E₁) (hC : C₁ < C₀) (hBox : C₀ ≤ a.M₀ ^ 2)
    {χTube ζ χz χg : ℝ → ℝ}
    (hζ : ∀ x, |x| ≤ 1 → ζ x = 1)
    (hγ : ∀ x, χg x ≠ 0 → 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀)
    {χ : SeparatedAmplitudeChartDot → ℝ}
    (hχ : ∀ p ∈ separatedPhysicalParameterCoreDot a.M₀ (shearB e) a.z₀ a.g₀, χ p = 1)
    (hq : 1 ≤ q) (hR : 1 ≤ R) (hqR : q^2 ≤ R)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hγ₀ : η*a.G₀ ≤ a.z₀/(4*shearB e)) (hγ₁ : shearB e*a.U₀*(η*a.G₀) ≤ 1/8)
    (hsmall : |η*g| ≤ q*z/4)
    (hz : 2*a.z₀ ≤ z) (hzU : z ≤ a.U₀) (hθ : |θ| ≤ 2*Real.pi) :
    let p := separatedPhysicalChartPointDot (1/q) (1/(R*q)) (1/R) ((1/R)/η)
      z η g (q/R) X Y θ
    separatedOriginalPhysicalCutoffDot (shearB e) (1/R) q z η g a.L χTube ζ χz χg
      (separatedRootBranchCutoffDot left a.ρ ε a.E E₁ C₁ C₀ χ) p =
    separatedOriginalPhysicalCutoffDot (shearB e) (1/R) q z η g a.L χTube ζ χz χg
      (a.shellRatio left ε E₁ C₁ C₀) p := by
  intro p
  let b := shearB e
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 := zero_lt_one.trans_le hb
  have hq0 := zero_lt_one.trans_le hq
  have hR0 := zero_lt_one.trans_le hR
  have hz0 : 0 < z := by linarith only [hz,a.hz]
  have hRad := (separatedT_lower_dot hb (mul_pos hq0 hz0) le_rfl hsmall).2.2
  have hD : (angularT (shearB e) (q*z) (η*g)-center (shearB e) (q*z))/(a.L*(1/R)) =
      separatedDetuningFactorDot (shearB e) p/(a.L*p 3) := by
    rw [separatedDetuningFactor_actual_dot hb0 hq0 hz0 hRad p rfl rfl rfl rfl]
    change η * separatedDetuningFactorDot b p / (a.L * (1/R)) =
      separatedDetuningFactorDot b p / (a.L * ((1/R)/η))
    field_simp [a.hL.ne',hR0.ne',hη.ne']
  unfold separatedOriginalPhysicalCutoffDot UnequalGeometry.shellRatio separatedRootBranchCutoffDot
  rw [hD]
  by_cases hg : χg g = 0
  · simp [hg]
  by_cases hRet : 1 - ζ (separatedDetuningFactorDot (shearB e) p/(a.L*p 3)) = 0
  · simp [hRet]
  by_cases hSh : separatedEnergyShellDot a.E E₁ C₁ C₀ (p 8) (p 9) = 0
  · simp [hSh]
  have hXY : X^2 + Y^2 ≤ a.M₀^2 := (separatedEnergyShell_guard_dot hE hC hSh).2.trans hBox
  have hX : |X| ≤ a.M₀ := by nlinarith [a.hM1,sq_abs X,sq_nonneg Y]
  have hY : |Y| ≤ a.M₀ := by nlinarith [a.hM1,sq_abs Y,sq_nonneg X]
  obtain ⟨hg0,hg1⟩ := hγ g hg
  have hCore := separatedRetained_physical_core_dot hb0 a.hL a.hz a.hg hq hR hqR hη hη1
    hz hzU hg0 hg1 hX hY hθ a.hM1 a.hMU a.hMG le_rfl a.hMθ a.hML a.hSmallK hγ₀ hγ₁ ζ hζ hRet
  rw [hχ p hCore]

/-- Remove the auxiliary compact parameter cutoff in the literal
physical row, preserving the full angular factor and the same norm cap. -/
theorem unequal_output_unmask
    {ε E₁ C₁ C₀ q R η n l u cap : ℝ} (left : Bool) {j : ℕ}
    (hE : a.E < E₁) (hC : C₁ < C₀) (hBox : C₀ ≤ a.M₀ ^ 2)
    {χTube ζ χz χg : ℝ → ℝ}
    (hζ : ∀ x, |x| ≤ 1 → ζ x = 1)
    (hγ : ∀ x, χg x ≠ 0 → 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀)
    {χ : SeparatedAmplitudeChartDot → ℝ}
    (hχ : ∀ p ∈ separatedPhysicalParameterCoreDot a.M₀ (shearB e) a.z₀ a.g₀, χ p = 1)
    (hq : 1 ≤ q) (hR : 1 ≤ R) (hqR : q^2 ≤ R)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hγ₀ : η*a.G₀ ≤ a.z₀/(4*shearB e)) (hγ₁ : shearB e*a.U₀*(η*a.G₀) ≤ 1/8)
    (hsmall : ∀ g ∈ Icc (-a.G) a.G, |η*g| ≤ q*l/4)
    (hl : 2*a.z₀ ≤ l) (hu : u ≤ a.U₀)
    (hRow : SeparatedPhysicalOutputRowBoundDot e a.L j χTube ζ χz χg
      (separatedRootBranchCutoffDot left a.ρ ε a.E E₁ C₁ C₀ χ)
      q R η n a.G l u a.W cap) :
    SeparatedPhysicalOutputRowBoundDot e a.L j χTube ζ χz χg
      (a.shellRatio left ε E₁ C₁ C₀) q R η n a.G l u a.W cap := by
  obtain ⟨D,hout,hin,hNorm,hPair⟩ := hRow
  refine ⟨D,hout,hin,hNorm,?_⟩
  intro f v hF hV
  rw [hPair f v hF hV]
  congr 1
  unfold separatedOriginalPhysicalBandPairDot
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with g hg
  apply integral_congr_ae
  filter_upwards [separatedFiniteEnergyBox_ae_dot l u a.W] with w hw
  have hs : |η*g| ≤ q*w.1/4 :=
    (hsmall g (Ioc_subset_Icc_self hg)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw.1.1
        (zero_le_one.trans hq)) (by norm_num))
  have hc := unequal_original_cutoff_eq a (ε:=ε) (χTube:=χTube) (χz:=χz)
    (X:=Real.sqrt w.2.1) (Y:=Real.sqrt w.2.2) left hE hC hBox hζ hγ hχ hq hR hqR
    hη hη1 hγ₀ hγ₁ hs (hl.trans hw.1.1) (hw.1.2.trans hu)
    (show |θ| ≤ 2*Real.pi by rw [abs_of_nonneg hθ.1]; exact hθ.2)
  dsimp only [separatedOriginalPhysicalIntegrandDot,separatedPhysicalEnergyPointDot]
  rw [hc]

#print axioms unequal_original_cutoff_eq
#print axioms unequal_output_unmask
end Wigner.Opposing.Tube
